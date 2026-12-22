/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.AcousticOperator
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.Wave.SphericalMean
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Constant-Speed Wave Operator and Causal Distributional Uniqueness

This module defines the constant-speed wave operators `waveOpTestFunReal`, `waveOpTestFun`,
`waveOpDist`, and `waveOpClassical` representing `□_c = c⁻² ∂_t² - Δ_x` on Euclidean spacetime
`Spacetime 3 := WithLp 2 (EuclideanSpace ℝ (Fin 3) × ℝ)`, proves formal self-adjointness on real
and complex test functions, classical smooth agreement, compatibility at `c = 1` with
`acousticWaveOpDist`, and support locality, constructs a smooth compactly supported backward
Duhamel–Kirchhoff test-function approximate inverse via three-dimensional spherical means and
Darboux's identity, deduces local-in-time and global causal distributional uniqueness for
distributions vanishing on `{z | z.snd < 0}`, and exhibits a nonzero constant-function
distributional kernel witness showing that past vanishing cannot be omitted.

## Main declarations

* `LienardWiechert.waveOpTestFunReal`, `LienardWiechert.waveOpTestFun`,
  `LienardWiechert.waveOpDist`, `LienardWiechert.waveOpClassical`: constant-speed wave operators on
  real test functions, complex test functions, complex distributions, and classical spacetime
  functions.
* `LienardWiechert.waveOpTestFunReal_def`, `LienardWiechert.waveOpTestFun_def`,
  `LienardWiechert.waveOpDist_def`, `LienardWiechert.waveOpClassical_def`,
  `LienardWiechert.waveOpDist_apply`, `LienardWiechert.complexPairing_waveOpDist`,
  `LienardWiechert.waveOpDist_one_eq_acousticWaveOpDist`,
  `LienardWiechert.waveOpTestFunReal_apply_eq_waveOpClassical`,
  `LienardWiechert.dsupport_waveOpDist_subset`, `LienardWiechert.isVanishingOn_waveOpDist`:
  formal self-adjointness, operator bridges, and support locality.
* `LienardWiechert.exists_testFunReal_tsupport_subset_sub_waveOpTestFunReal`,
  `LienardWiechert.exists_testFun_tsupport_subset_sub_waveOpTestFun`: backward Duhamel–Kirchhoff
  test-function solver on `{z | z.snd < S}` pushing the wave residual into `{z | z.snd < 0}`.
* `LienardWiechert.isVanishingOn_of_waveOpDist_isVanishingOn`,
  `LienardWiechert.eq_zero_of_waveOpDist_eq_zero`, `LienardWiechert.eq_of_waveOpDist_eq`,
  `LienardWiechert.isVanishingOn_sub_of_isVanishingOn_waveOpDist_sub`:
  local-in-time and global causal distributional uniqueness.
* `LienardWiechert.exists_ne_zero_waveOpDist_eq_zero`: sharpness witness under standard Lean
  axioms `W ≠ 0` with `waveOpDist c W = 0` for all `c : ℝ`.

## References

* Hanin Al Jebawy, Abdellatif El Badia, Faouzi Triki, *Inverse moving point source problem for
  the wave equation*, arXiv:2203.07164 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Distribution Filter Function InnerProductSpace Laplacian LineDeriv
  MeasureTheory Metric PaperLib Set TauCeti TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace LienardWiechert

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### Constant-speed wave operators, formal self-adjointness, and locality -/

section WaveOperators

/-- The constant-speed wave operator `c⁻² ∂_t² - ∑_{i=1}^3 ∂_{x_i}²` as a continuous `ℝ`-linear
endomorphism of real-valued test functions `𝓓((⊤ : Opens (Spacetime 3)), ℝ)`. -/
def waveOpTestFunReal (c : ℝ) :
    𝓓((⊤ : Opens (Spacetime 3)), ℝ) →L[ℝ] 𝓓((⊤ : Opens (Spacetime 3)), ℝ) :=
  (c ^ 2)⁻¹ •
      (LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℝ) (spacetimeBasisTime (n := 3)) ∘L
        LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℝ)
          (spacetimeBasisTime (n := 3))) -
    ∑ i : Fin 3,
      LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℝ) (spacetimeBasisSpatial i) ∘L
        LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℝ) (spacetimeBasisSpatial i)

/-- Definitional unfolding of `LienardWiechert.waveOpTestFunReal`. -/
theorem waveOpTestFunReal_def (c : ℝ) :
    waveOpTestFunReal c =
      (c ^ 2)⁻¹ •
          (LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℝ)
              (spacetimeBasisTime (n := 3)) ∘L
            LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℝ)
              (spacetimeBasisTime (n := 3))) -
        ∑ i : Fin 3,
          LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℝ) (spacetimeBasisSpatial i) ∘L
            LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℝ)
              (spacetimeBasisSpatial i) :=
  rfl

/-- Evaluation of `LienardWiechert.waveOpTestFunReal` in terms of iterated directional
derivatives. -/
theorem waveOpTestFunReal_apply_lineDerivOp (c : ℝ) (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    waveOpTestFunReal c φ =
      (c ^ 2)⁻¹ • ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ) -
        ∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ) := by
  ext z; simp [waveOpTestFunReal_def]

/-- The constant-speed wave operator `c⁻² ∂_t² - ∑_{i=1}^3 ∂_{x_i}²` as a continuous `ℂ`-linear
endomorphism of complex-valued test functions `𝓓((⊤ : Opens (Spacetime 3)), ℂ)`. -/
def waveOpTestFun (c : ℝ) :
    𝓓((⊤ : Opens (Spacetime 3)), ℂ) →L[ℂ] 𝓓((⊤ : Opens (Spacetime 3)), ℂ) where
  toFun φ :=
    ((c ^ 2 : ℝ)⁻¹ : ℂ) •
        ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ) -
      ∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ)
  map_add' φ ψ := by simp only [lineDerivOp_add, smul_add, Finset.sum_add_distrib]; abel
  map_smul' a φ := by
    simp only [lineDerivOp_smul, RingHom.id_apply, smul_sub, Finset.smul_sum, smul_comm a]
  cont := by
    let L : 𝓓((⊤ : Opens (Spacetime 3)), ℂ) →L[ℝ] 𝓓((⊤ : Opens (Spacetime 3)), ℂ) :=
      (c ^ 2)⁻¹ •
          (LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℂ)
              (spacetimeBasisTime (n := 3)) ∘L
            LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℂ)
              (spacetimeBasisTime (n := 3))) -
        ∑ i : Fin 3,
          LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℂ) (spacetimeBasisSpatial i) ∘L
            LineDeriv.lineDerivOpCLM ℝ 𝓓((⊤ : Opens (Spacetime 3)), ℂ) (spacetimeBasisSpatial i)
    have heq : (fun φ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ) ↦
        ((c ^ 2 : ℝ)⁻¹ : ℂ) •
            ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ) -
          ∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ)) = L := by
      ext φ z; simp [L, Complex.real_smul]
    exact heq ▸ L.continuous

/-- Definitional unfolding of `LienardWiechert.waveOpTestFun`. -/
theorem waveOpTestFun_def (c : ℝ) (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ)) :
    waveOpTestFun c φ =
      ((c ^ 2 : ℝ)⁻¹ : ℂ) •
          ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ) -
        ∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ) := rfl

private lemma precomp_waveOpTestFunReal_apply (c : ℝ) (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ))
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    (((c ^ 2 : ℝ)⁻¹ : ℂ) •
          ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} U) -
        ∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} U)) φ =
      U (waveOpTestFunReal c φ) := by
  rw [waveOpTestFunReal_apply_lineDerivOp, map_sub, map_smul, map_sum]
  simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, lineDerivOp_apply_apply,
    map_neg, neg_neg, Complex.real_smul]
  push_cast; ring

private def lineDerivDistComplexCLM (v : Spacetime 3) :
    𝓓'((⊤ : Opens (Spacetime 3)), ℂ) →L[ℂ] 𝓓'((⊤ : Opens (Spacetime 3)), ℂ) where
  toFun U := ∂_{v} U
  map_add' U₁ U₂ := lineDerivOp_add v U₁ U₂
  map_smul' a U := by ext φ; simp [lineDerivOp_apply_apply]
  cont := (Distribution.lineDerivCLM (Ω := (⊤ : Opens (Spacetime 3))) (F := ℂ)
    (k := ⊤) (n := ⊤) v).continuous

/-- The distributional constant-speed wave operator `c⁻² ∂_t² U - ∑_{i=1}^3 ∂_{x_i}² U` as a
continuous `ℂ`-linear endomorphism of `𝓓'((⊤ : Opens (Spacetime 3)), ℂ)`. -/
def waveOpDist (c : ℝ) :
    𝓓'((⊤ : Opens (Spacetime 3)), ℂ) →L[ℂ] 𝓓'((⊤ : Opens (Spacetime 3)), ℂ) where
  toFun U :=
    ((c ^ 2 : ℝ)⁻¹ : ℂ) •
        ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} U) -
      ∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} U)
  map_add' U V := by
    ext φ; simp only [precomp_waveOpTestFunReal_apply, add_apply]
  map_smul' a U := by
    ext φ; simp only [precomp_waveOpTestFunReal_apply, smul_apply, RingHom.id_apply]
  cont := by
    exact (((c ^ 2 : ℝ)⁻¹ : ℂ) • (lineDerivDistComplexCLM (spacetimeBasisTime (n := 3)) ∘L
        lineDerivDistComplexCLM (spacetimeBasisTime (n := 3))) -
      ∑ i : Fin 3, lineDerivDistComplexCLM (spacetimeBasisSpatial i) ∘L
        lineDerivDistComplexCLM (spacetimeBasisSpatial i)).continuous

/-- Definitional unfolding of `LienardWiechert.waveOpDist`. -/
theorem waveOpDist_def (c : ℝ) (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) :
    waveOpDist c U =
      ((c ^ 2 : ℝ)⁻¹ : ℂ) •
          ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} U) -
        ∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} U) := rfl

/-- Formal self-adjointness of `waveOpDist` on real test functions: `(□_c U)(φ) = U(□_c φ)`. -/
@[simp, grind =]
theorem waveOpDist_apply (c : ℝ) (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ))
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    waveOpDist c U φ = U (waveOpTestFunReal c φ) := precomp_waveOpTestFunReal_apply c U φ

private lemma postcompCLM_waveOpTestFun (c : ℝ) (L : ℂ →L[ℝ] ℝ)
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ)) :
    TestFunction.postcompCLM (𝕜 := ℝ) L (waveOpTestFun c φ) =
      waveOpTestFunReal c (TestFunction.postcompCLM (𝕜 := ℝ) L φ) := by
  have hcomm (v : Spacetime 3) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ)) :
      TestFunction.postcompCLM (𝕜 := ℝ) L (∂_{v} ψ) =
        ∂_{v} (TestFunction.postcompCLM (𝕜 := ℝ) L ψ) := by
    simpa only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] using
      (TestFunction.lineDerivCLM_postcompCLM (𝕜 := ℝ) (n := ⊤) (k := ⊤) L v ψ).symm
  rw [waveOpTestFun_def, waveOpTestFunReal_apply_lineDerivOp, map_sub, map_sum]
  have hsmul : TestFunction.postcompCLM (𝕜 := ℝ) L
      (((c ^ 2 : ℝ)⁻¹ : ℂ) •
        ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ)) =
      (c ^ 2)⁻¹ • TestFunction.postcompCLM (𝕜 := ℝ) L
        (∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ)) := by
    ext z
    let w : ℂ := (∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ)) z
    have hw : (((c ^ 2 : ℝ)⁻¹ : ℂ) •
          ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ)) z =
        (c ^ 2)⁻¹ • w := by
      change (((c ^ 2 : ℝ)⁻¹ : ℂ) * w) = (c ^ 2)⁻¹ • w; rw [Complex.real_smul]; push_cast; rfl
    change L ((((c ^ 2 : ℝ)⁻¹ : ℂ) •
        ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ)) z) =
      (c ^ 2)⁻¹ * L w
    rw [hw, L.map_smul, smul_eq_mul]
  rw [hsmul, hcomm, hcomm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [hcomm, hcomm]

/-- Formal self-adjointness of `LienardWiechert.waveOpDist` on complex test functions via
`Distribution.complexPairing`: `(□_c U)(φ) = U(□_c φ)`. -/
@[simp, grind =]
theorem complexPairing_waveOpDist (c : ℝ) (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ))
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ)) :
    (waveOpDist c U).complexPairing φ = U.complexPairing (waveOpTestFun c φ) := by
  rw [Distribution.complexPairing_apply, Distribution.complexPairing_apply,
    waveOpDist_apply, waveOpDist_apply, postcompCLM_waveOpTestFun, postcompCLM_waveOpTestFun]

/-- Classical pointwise constant-speed wave operator
`(□_c u)(x, t) = c⁻² ∂_t² u(x, t) - Δ_x (u(·, t))(x)` on `Spacetime 3`. -/
def waveOpClassical (c : ℝ) (u : Spacetime 3 → ℝ) (z : Spacetime 3) : ℝ :=
  (c ^ 2)⁻¹ * deriv (fun t ↦ deriv (fun s ↦ u (toLp 2 (z.fst, s))) t) z.snd -
    Laplacian.laplacian (fun x ↦ u (toLp 2 (x, z.snd))) z.fst

/-- Definitional unfolding of `LienardWiechert.waveOpClassical`. -/
theorem waveOpClassical_def (c : ℝ) (u : Spacetime 3 → ℝ) (z : Spacetime 3) :
    waveOpClassical c u z =
      (c ^ 2)⁻¹ * deriv (fun t ↦ deriv (fun s ↦ u (toLp 2 (z.fst, s))) t) z.snd -
        Laplacian.laplacian (fun x ↦ u (toLp 2 (x, z.snd))) z.fst := rfl

/-- At unit wave speed `c = 1`, `LienardWiechert.waveOpDist` agrees with the Euclidean
specialization `A = 1`, `b = 0`, `c = 0` of `PaperLib.acousticWaveOpDist`. -/
theorem waveOpDist_one_eq_acousticWaveOpDist (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) :
    waveOpDist 1 U = acousticWaveOpDist (A := fun _ ↦ 1) (b := fun _ ↦ 0) (c := fun _ ↦ 0)
      (fun _ _ ↦ contDiff_const) (fun _ ↦ contDiff_const) contDiff_const U := by
  ext φ; rw [waveOpDist_def, acousticWaveOpDist_apply]
  have hsmul0 {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, f x = 0)
      (T : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) :
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
        (f ∘ WithLp.fstL 2 ℝ E3 ℝ) T φ = 0 := by
    rw [Distribution.smulLeftCLM_apply_apply]
    have h0 : TestFunction.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℝ ⊤
        (f ∘ WithLp.fstL 2 ℝ E3 ℝ) φ = 0 := by
      ext z
      simp [TestFunction.smulLeftCLM_apply_apply (hf.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff),
        hf0 z.fst]
    rw [h0, map_zero]
  have hsmul1 {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (hf1 : ∀ x, f x = 1)
      (T : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) :
      Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
        (f ∘ WithLp.fstL 2 ℝ E3 ℝ) T φ = T φ := by
    rw [Distribution.smulLeftCLM_apply_apply]
    congr 1; ext z
    simp [TestFunction.smulLeftCLM_apply_apply (hf.comp (WithLp.fstL 2 ℝ E3 ℝ).contDiff),
      hf1 z.fst]
  have hA_sum : (∑ i : Fin 3, ∑ j : Fin 3,
      (Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
        ((fun _ ↦ (1 : M3) i j) ∘ WithLp.fstL 2 ℝ E3 ℝ)
        (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial j} U))) φ) =
      ∑ i : Fin 3, (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} U)) φ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · exact hsmul1 (contDiff_const (c := (1 : M3) i i)) (fun _ ↦ Matrix.one_apply_eq i) _
    · exact fun j _ hji ↦
        hsmul0 (contDiff_const (c := (1 : M3) i j)) (fun _ ↦ Matrix.one_apply_ne' hji) _
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hb_sum : (∑ i : Fin 3,
      (Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
        ((fun _ ↦ (0 : E3) i) ∘ WithLp.fstL 2 ℝ E3 ℝ)
        (∂_{spacetimeBasisSpatial i} U)) φ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hsmul0 (contDiff_const (c := (0 : E3) i)) (fun _ ↦ rfl) _
  have hc_term : Distribution.smulLeftCLM (⊤ : Opens (Spacetime 3)) ℂ ⊤
      ((fun _ ↦ (0 : ℝ)) ∘ WithLp.fstL 2 ℝ E3 ℝ) U φ = 0 :=
    hsmul0 contDiff_const (fun _ ↦ rfl) _
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, hA_sum, hb_sum, hc_term, sub_zero]
  simp only [one_pow, inv_one, Complex.ofReal_one, one_smul]

private lemma testFun_time_lineDeriv_eq_deriv (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (x : E3) (t : ℝ) :
    (∂_{(spacetimeBasisTime (n := 3))} φ) (toLp 2 (x, t)) =
      deriv (fun s ↦ φ (toLp 2 (x, s))) t := by
  have hd := φ.contDiff.differentiable (by simp) (toLp 2 (x, t))
  rw [TestFunction.lineDerivOp_apply, hd.lineDeriv_eq_fderiv]
  have hγ : HasDerivAt (fun s : ℝ ↦ toLp 2 (x, s)) (spacetimeBasisTime (n := 3)) t :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  simpa [Function.comp_def] using (hd.hasFDerivAt.comp_hasDerivAt t hγ).deriv.symm

private lemma testFun_spatial_sum_eq_laplacian (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (x : E3) (t : ℝ) :
    (∑ i : Fin 3, (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ))
      (toLp 2 (x, t))) = Δ (fun y : E3 ↦ φ (toLp 2 (y, t))) x := by
  let ι : E3 →L[ℝ] Spacetime 3 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E3 ℝ)
  have hslice_step (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (i : Fin 3) (w : E3) :
      fderiv ℝ (fun y : E3 ↦ ψ (toLp 2 (y, t))) w (EuclideanSpace.single i 1) =
        ∂_{spacetimeBasisSpatial i} ψ (toLp 2 (w, t)) := by
    have hγ : HasFDerivAt (fun y : E3 ↦ toLp 2 (y, t)) ι w :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.hasFDerivAt.comp w
        ((hasFDerivAt_id w).prodMk (hasFDerivAt_const t w))
    have hcomp := ((ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp w hγ).fderiv
    change fderiv ℝ (ψ ∘ fun y : E3 ↦ toLp 2 (y, t)) w (EuclideanSpace.single i 1) = _
    rw [TestFunction.lineDerivOp_apply_eq_fderiv, hcomp, ContinuousLinearMap.comp_apply]; rfl
  have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun y : E3 ↦ φ (toLp 2 (y, t))) :=
    φ.contDiff.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const))
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (fun y : E3 ↦ φ (toLp 2 (y, t)))) x :=
    ((hslice.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable one_ne_zero) x
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hdiff_fd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]; simp_rw [hslice_step φ i]
  exact (hslice_step (∂_{spacetimeBasisSpatial i} φ) i x).symm

/-- Pointwise agreement of `LienardWiechert.waveOpTestFunReal` on smooth test functions with the
classical wave operator `LienardWiechert.waveOpClassical`. -/
theorem waveOpTestFunReal_apply_eq_waveOpClassical (c : ℝ)
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (z : Spacetime 3) :
    waveOpTestFunReal c φ z = waveOpClassical c φ z := by
  have hz : z = toLp 2 (z.fst, z.snd) := rfl
  rw [waveOpTestFunReal_apply_lineDerivOp, waveOpClassical_def]
  have hsum : (∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ)) z =
      ∑ i : Fin 3, (∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ)) z := by simp
  change (c ^ 2)⁻¹ * (∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ)) z -
      (∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ)) z = _
  rw [hsum]; congr 1
  · congr 1; conv_lhs => rw [hz]
    rw [testFun_time_lineDeriv_eq_deriv (∂_{(spacetimeBasisTime (n := 3))} φ) z.fst z.snd,
      funext fun s ↦ testFun_time_lineDeriv_eq_deriv φ z.fst s]
  · conv_lhs => enter [2, i]; rw [hz]
    exact testFun_spatial_sum_eq_laplacian φ z.fst z.snd

private lemma tsupport_waveOpTestFun_subset_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (a : ℝ) (φ : 𝓓((⊤ : Opens (Spacetime 3)), F)) :
    tsupport ((a • ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ) -
      ∑ i : Fin 3, ∂_{spacetimeBasisSpatial i} (∂_{spacetimeBasisSpatial i} φ)) :
        𝓓((⊤ : Opens (Spacetime 3)), F)) ⊆ tsupport φ := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport φ)
  by_contra hnot; apply hz
  have hzero_deriv (v w : Spacetime 3) : (∂_{v} (∂_{w} φ)) z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hnot
      (((TestFunction.tsupport_lineDerivOp_subset _ v).trans
        (TestFunction.tsupport_lineDerivOp_subset φ w)) h)
  simp [hzero_deriv]

/-- Support locality of `LienardWiechert.waveOpTestFunReal`: `tsupport (□_c φ) ⊆ tsupport φ`. -/
theorem tsupport_waveOpTestFunReal_subset (c : ℝ) (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    tsupport (waveOpTestFunReal c φ) ⊆ tsupport φ := by
  rw [waveOpTestFunReal_apply_lineDerivOp]
  exact tsupport_waveOpTestFun_subset_aux (c ^ 2)⁻¹ φ

/-- Support locality of `LienardWiechert.waveOpTestFun`: `tsupport (□_c φ) ⊆ tsupport φ`. -/
theorem tsupport_waveOpTestFun_subset (c : ℝ) (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ)) :
    tsupport (waveOpTestFun c φ) ⊆ tsupport φ := by
  rw [waveOpTestFun_def]
  have heq : (((c ^ 2 : ℝ)⁻¹ : ℂ) •
        ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ) :
      𝓓((⊤ : Opens (Spacetime 3)), ℂ)) =
      (c ^ 2)⁻¹ • ∂_{(spacetimeBasisTime (n := 3))} (∂_{(spacetimeBasisTime (n := 3))} φ) := by
    ext z; simp [Complex.real_smul]
  rw [heq]; exact tsupport_waveOpTestFun_subset_aux (c ^ 2)⁻¹ φ

/-- Vanishing of a distribution `U` on a set `s ⊆ Spacetime 3` implies vanishing of `waveOpDist c U`
on `s`. -/
theorem isVanishingOn_waveOpDist {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)} {s : Set (Spacetime 3)}
    (hU : IsVanishingOn U s) (c : ℝ) :
    IsVanishingOn (waveOpDist c U) s := fun φ hφ ↦ by
  rw [waveOpDist_apply]
  exact hU (waveOpTestFunReal c φ) ((tsupport_waveOpTestFunReal_subset c φ).trans hφ)

/-- Support locality of the distributional constant-speed wave operator:
`dsupport (waveOpDist c U) ⊆ dsupport U`. -/
theorem dsupport_waveOpDist_subset (c : ℝ) (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) :
    dsupport (waveOpDist c U) ⊆ dsupport U := by
  rw [← compl_subset_compl]; intro z hz
  rw [mem_compl_iff, notMem_dsupport_iff] at hz ⊢
  obtain ⟨s, hsU, hso, hzs⟩ := hz
  exact ⟨s, isVanishingOn_waveOpDist hsU c, hso, hzs⟩

end WaveOperators

/-! ### Backward Duhamel–Kirchhoff test-function solver -/

section BackwardDuhamel

private def duhamelIntegrand (c : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (p : Spacetime 3 × ℝ) : ℝ :=
  (c * p.2) * sphericalMean (fun y ↦ ψ (toLp 2 (y, p.1.snd + p.2))) (c * p.2) p.1.fst

private def duhamelRaw (c K : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (z : Spacetime 3) : ℝ :=
  ∫ u in (0 : ℝ)..K, duhamelIntegrand c ψ (z, u)

private def duhamelPotential (c K : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (z : Spacetime 3) : ℝ :=
  c * duhamelRaw c K ψ z

private lemma contDiff_duhamelIntegrand (c : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    ContDiff ℝ ∞ (duhamelIntegrand c ψ) := by
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun w : (Spacetime 3 × ℝ) × E3 ↦
      toLp 2 ((w.1.1.fst + (c * w.1.2) • w.2), w.1.1.snd + w.1.2)) := by
    have hfst : ContDiff ℝ (⊤ : ℕ∞) (fun w : (Spacetime 3 × ℝ) × E3 ↦ w.1.1.fst) :=
      (WithLp.fstL 2 ℝ E3 ℝ).contDiff.comp (contDiff_fst.comp contDiff_fst)
    have hsnd : ContDiff ℝ (⊤ : ℕ∞) (fun w : (Spacetime 3 × ℝ) × E3 ↦ w.1.1.snd) :=
      (WithLp.sndL 2 ℝ E3 ℝ).contDiff.comp (contDiff_fst.comp contDiff_fst)
    have hu : ContDiff ℝ (⊤ : ℕ∞) (fun w : (Spacetime 3 × ℝ) × E3 ↦ w.1.2) :=
      contDiff_snd.comp contDiff_fst
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      ((hfst.add ((contDiff_const.mul hu).smul contDiff_snd)).prodMk (hsnd.add hu))
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : (Spacetime 3 × ℝ) × E3 ↦
      ψ (toLp 2 (w.1.1.fst + (c * w.1.2) • w.2, w.1.1.snd + w.1.2))) univ :=
    (ψ.contDiff.comp harg).contDiffOn
  have hint := contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞))
    (μ := (volume : Measure E3).toSphere) (g := fun _ ↦ (1 : ℝ))
    (ι := (Subtype.val : sphere (0 : E3) 1 → E3)) (integrable_const (1 : ℝ))
    continuous_subtypeVal isOpen_univ hF (U := univ) (fun _ _ _ ↦ mem_univ _)
  have hmean : ContDiff ℝ (⊤ : ℕ∞) (fun p : Spacetime 3 × ℝ ↦
      sphericalMean (fun y ↦ ψ (toLp 2 (y, p.1.snd + p.2))) (c * p.2) p.1.fst) := by
    convert (contDiff_const (c := ((volume : Measure E3).toSphere.real univ)⁻¹)).smul
      (contDiffOn_univ.mp hint) using 1
    funext p; simp [sphericalMean_eq_integral]
  have htop : ContDiff ℝ (⊤ : ℕ∞) (duhamelIntegrand c ψ) :=
    (contDiff_const.mul contDiff_snd).mul hmean
  exact contDiff_infty.mpr fun n ↦ htop.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma isFiniteMeasure_comap_Icc {K : ℝ} :
    IsFiniteMeasure (Measure.comap (Subtype.val : Icc (0 : ℝ) K → ℝ) volume) :=
  ⟨by rw [(MeasurableEmbedding.subtypeVal isClosed_Icc.measurableSet).comap_apply,
        image_univ, Subtype.range_coe]; exact isCompact_Icc.measure_lt_top⟩

private lemma intervalIntegral_eq_integral_subtype_Icc {K : ℝ} (hK : 0 ≤ K) (g : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..K, g u) =
      ∫ u : Icc (0 : ℝ) K, (1 : ℝ) • g (u : ℝ) ∂(Measure.comap Subtype.val volume) := by
  simp only [one_smul]; rw [integral_subtype_comap isClosed_Icc.measurableSet,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hK]

private lemma contDiff_duhamelRaw (c : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) : ContDiff ℝ ∞ (duhamelRaw c K ψ) := by
  have : IsFiniteMeasure (Measure.comap (Subtype.val : Icc (0 : ℝ) K → ℝ) volume) :=
    isFiniteMeasure_comap_Icc
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (duhamelIntegrand c ψ) univ :=
    ((contDiff_duhamelIntegrand c ψ).of_le (by simp)).contDiffOn
  have hint := contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞))
    (μ := Measure.comap (Subtype.val : Icc (0 : ℝ) K → ℝ) volume) (g := fun _ ↦ (1 : ℝ))
    (ι := (Subtype.val : Icc (0 : ℝ) K → ℝ)) (integrable_const (1 : ℝ))
    continuous_subtypeVal isOpen_univ hF (U := univ) (fun _ _ _ ↦ mem_univ _)
  have hraw_top : ContDiff ℝ (⊤ : ℕ∞) (duhamelRaw c K ψ) := by
    convert contDiffOn_univ.mp hint using 1
    funext z; exact intervalIntegral_eq_integral_subtype_Icc hK _
  exact contDiff_infty.mpr fun n ↦ hraw_top.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma contDiff_duhamelPotential (c : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) : ContDiff ℝ ∞ (duhamelPotential c K ψ) :=
  contDiff_const.mul (contDiff_duhamelRaw c hK ψ)

private lemma laplacian_duhamelRaw (c : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (x₀ : E3) (t : ℝ) :
    Δ (fun x ↦ duhamelRaw c K ψ (toLp 2 (x, t))) x₀ =
      ∫ u in (0 : ℝ)..K, Δ (fun x ↦ duhamelIntegrand c ψ (toLp 2 (x, t), u)) x₀ := by
  have : IsFiniteMeasure (Measure.comap (Subtype.val : Icc (0 : ℝ) K → ℝ) volume) :=
    isFiniteMeasure_comap_Icc
  let G : E3 × ℝ → ℝ := fun q ↦ duhamelIntegrand c ψ (toLp 2 (q.1, t), q.2)
  have hG : ContDiffOn ℝ 2 G univ := (((contDiff_duhamelIntegrand c ψ).comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_snd)).of_le (by simp)).contDiffOn
  have heq1 : (fun x ↦ duhamelRaw c K ψ (toLp 2 (x, t))) =
      fun x ↦ ∫ u : Icc (0 : ℝ) K, (1 : ℝ) • G (x, (u : ℝ))
        ∂(Measure.comap Subtype.val volume) :=
    funext fun _ ↦ intervalIntegral_eq_integral_subtype_Icc hK _
  rw [heq1, laplacian_integral_smul_of_contDiffOn (integrable_const (1 : ℝ))
    continuous_subtypeVal isOpen_univ hG (fun _ ↦ mem_univ _),
    ← intervalIntegral_eq_integral_subtype_Icc hK (fun u ↦ Δ (fun x ↦ G (x, u)) x₀)]

private lemma deriv_deriv_duhamelRaw_time (c K : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (x : E3) (t₀ : ℝ) :
    deriv (fun t ↦ deriv (fun s ↦ duhamelRaw c K ψ (toLp 2 (x, s))) t) t₀ =
      ∫ u in (0 : ℝ)..K,
        deriv (fun t ↦ deriv (fun s ↦ duhamelIntegrand c ψ (toLp 2 (x, s), u)) t) t₀ := by
  let G : ℝ × ℝ → ℝ := fun q ↦ duhamelIntegrand c ψ (toLp 2 (x, q.1), q.2)
  have hG_sm : ContDiff ℝ ∞ G := (contDiff_duhamelIntegrand c ψ).comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd)
  let G₁ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ G q (1, 0)
  have hG₁_sm : ContDiff ℝ ∞ G₁ := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    (hG_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  let G₂ : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ G₁ q (1, 0)
  have hd1 (t : ℝ) : deriv (fun s ↦ duhamelRaw c K ψ (toLp 2 (x, s))) t =
      ∫ u in (0 : ℝ)..K, G₁ (t, u) :=
    (hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
      ((hG_sm.of_le (by simp)).contDiffOn) (fun _ _ ↦ mem_univ _)).2.deriv
  have hd2 : deriv (fun t ↦ ∫ u in (0 : ℝ)..K, G₁ (t, u)) t₀ = ∫ u in (0 : ℝ)..K, G₂ (t₀, u) :=
    (hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
      ((hG₁_sm.of_le (by simp)).contDiffOn) (fun _ _ ↦ mem_univ _)).2.deriv
  rw [funext hd1, hd2]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hslice1 (t : ℝ) : deriv (fun s ↦ G (s, u)) t = G₁ (t, u) := by
    simpa [Function.comp_def] using ((hG_sm.differentiable (by simp) (t, u)).hasFDerivAt
      |>.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t u))).deriv
  have hslice2 : deriv (fun t ↦ G₁ (t, u)) t₀ = G₂ (t₀, u) := by
    simpa [Function.comp_def] using ((hG₁_sm.differentiable (by simp) (t₀, u)).hasFDerivAt
      |>.comp_hasDerivAt t₀ (HasDerivAt.prodMk (hasDerivAt_id t₀) (hasDerivAt_const t₀ u))).deriv
  rw [funext hslice1, hslice2]

private def duhamelSlice (c : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (x : E3) (q : ℝ × ℝ) : ℝ :=
  (c * q.1) * sphericalMean (fun y ↦ ψ (toLp 2 (y, q.2))) (c * q.1) x

private lemma contDiff_duhamelSlice (c : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (x : E3) :
    ContDiff ℝ ∞ (duhamelSlice c ψ x) := by
  have heq : duhamelSlice c ψ x = fun q : ℝ × ℝ ↦
      duhamelIntegrand c ψ (toLp 2 (x, q.2 - q.1), q.1) := by
    funext q; simp [duhamelSlice, duhamelIntegrand]
  rw [heq]
  exact (contDiff_duhamelIntegrand c ψ).comp
    (((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      (contDiff_const.prodMk (contDiff_snd.sub contDiff_fst))).prodMk contDiff_fst)

private lemma duhamelSlice_space_eq_radial (c : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (x : E3) (t u : ℝ) :
    c ^ 2 * Δ (fun y ↦ duhamelIntegrand c ψ (toLp 2 (y, t), u)) x =
      fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (duhamelSlice c ψ x) q (1, 0)) (u, t + u) (1, 0) := by
  have hh_sm := contDiff_duhamelSlice c ψ x
  let h_r : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (duhamelSlice c ψ x) q (1, 0)
  have hhr_sm : ContDiff ℝ ∞ h_r := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    (hh_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  let f_u : E3 → ℝ := fun y ↦ ψ (toLp 2 (y, t + u))
  have hf_u_inf : ContDiff ℝ ∞ f_u := ψ.contDiff.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const))
  have hf_u : ContDiff ℝ 2 f_u := hf_u_inf.of_le (by simp)
  have hM_sm : ContDiff ℝ 2 (fun ρ : ℝ ↦ ρ * sphericalMean f_u ρ x) :=
    (contDiff_id.mul ((contDiff_sphericalMean hf_u_inf).comp
      (contDiff_id.prodMk contDiff_const))).of_le (by simp)
  have hhr_slice (v : ℝ) : h_r (v, t + u) =
      c * deriv (fun ρ ↦ ρ * sphericalMean f_u ρ x) (c * v) := by
    have h1 : h_r (v, t + u) = deriv (fun w ↦ duhamelSlice c ψ x (w, t + u)) v := by
      simpa [Function.comp_def] using ((hh_sm.differentiable (by simp) (v, t + u)).hasFDerivAt
        |>.comp_hasDerivAt v
          (HasDerivAt.prodMk (hasDerivAt_id v) (hasDerivAt_const v (t + u)))).deriv.symm
    have hmul_v : HasDerivAt (fun w : ℝ ↦ c * w) c v := by
      simpa using (hasDerivAt_id' v).const_mul c
    have h2 : HasDerivAt (fun w : ℝ ↦ (c * w) * sphericalMean f_u (c * w) x)
        (deriv (fun ρ ↦ ρ * sphericalMean f_u ρ x) (c * v) * c) v := by
      simpa [Function.comp_def] using
        ((hM_sm.differentiable (by norm_num) (c * v)).hasDerivAt).comp v hmul_v
    exact h1.trans (h2.deriv.trans (mul_comm _ c))
  have hhr2 : fderiv ℝ h_r (u, t + u) (1, 0) = deriv (fun v ↦ h_r (v, t + u)) u := by
    simpa [Function.comp_def] using ((hhr_sm.differentiable (by simp) (u, t + u)).hasFDerivAt
      |>.comp_hasDerivAt u
        (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u (t + u)))).deriv.symm
  change c ^ 2 * Δ (fun y ↦ duhamelIntegrand c ψ (toLp 2 (y, t), u)) x =
    fderiv ℝ h_r (u, t + u) (1, 0)
  rw [hhr2, funext hhr_slice]
  have hmul_u : HasDerivAt (fun w : ℝ ↦ c * w) c u := by simpa using (hasDerivAt_id' u).const_mul c
  have hchain2 : HasDerivAt (fun v ↦ c * deriv (fun ρ ↦ ρ * sphericalMean f_u ρ x) (c * v))
      (c * (deriv (deriv (fun ρ ↦ ρ * sphericalMean f_u ρ x)) (c * u) * c)) u := by
    simpa [Function.comp_def] using
      (((hM_sm.deriv'.differentiable one_ne_zero (c * u)).hasDerivAt).comp u hmul_u).const_mul c
  rw [hchain2.deriv]
  have hdarb := (deriv_deriv_mul_sphericalMean_three finrank_euclideanSpace_fin hf_u x (c * u)).1
  simp only [smul_eq_mul] at hdarb
  have hM_c2 : ContDiff ℝ 2 (fun y : E3 ↦ sphericalMean f_u (c * u) y) :=
    (contDiff_sphericalMean hf_u).comp (contDiff_const.prodMk contDiff_id)
  have hlap_mul : Δ (fun y ↦ duhamelIntegrand c ψ (toLp 2 (y, t), u)) x =
      (c * u) * Δ (fun y ↦ sphericalMean f_u (c * u) y) x := by
    change Δ ((c * u) • fun y ↦ sphericalMean f_u (c * u) y) x =
      (c * u) • Δ (fun y ↦ sphericalMean f_u (c * u) y) x
    exact laplacian_smul (c * u) hM_c2.contDiffAt
  rw [hlap_mul, ← hdarb]; ring

private lemma duhamel_pointwise_pde {c K S₀ M : ℝ} (hc : 0 < c) (hK_eq : K = S₀ + M + 4)
    (hK_nonneg : 0 ≤ K) {ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)}
    (hψ_time : ∀ y : E3, ∀ s : ℝ, S₀ < s → ψ (toLp 2 (y, s)) = 0)
    {z : Spacetime 3} (hz : -M - 2 ≤ z.snd) :
    waveOpClassical c (duhamelPotential c K ψ) z = ψ z := by
  set x := z.fst; set t := z.snd
  have hz_eq : z = toLp 2 (x, t) := rfl
  let h := duhamelSlice c ψ x
  have hh_sm := contDiff_duhamelSlice c ψ x
  let h_r : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ h q (1, 0)
  let h_s : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ h q (0, 1)
  have hhr_sm : ContDiff ℝ ∞ h_r := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
    (hh_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hhs_sm : ContDiff ℝ ∞ h_s := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
    (hh_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  let Φ : ℝ → ℝ := fun u ↦ h_s (u, t + u) - h_r (u, t + u)
  have hsymm (q : ℝ × ℝ) : fderiv ℝ h_s q (1, 0) = fderiv ℝ h_r q (0, 1) := by
    have hd := (hh_sm.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable one_ne_zero q
    have hr_fd : fderiv ℝ h_r q =
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ h) q) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    have hs_fd : fderiv ℝ h_s q =
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ h) q) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    rw [hs_fd, hr_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact (hh_sm.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hΦ_deriv (u : ℝ) :
      HasDerivAt Φ (fderiv ℝ h_s (u, t + u) (0, 1) - fderiv ℝ h_r (u, t + u) (1, 0)) u := by
    have hcurve := HasDerivAt.prodMk (hasDerivAt_id u) ((hasDerivAt_id u).const_add t)
    have hds := (hhs_sm.differentiable (by simp) (u, t + u)).hasFDerivAt.comp_hasDerivAt u hcurve
    have hdr := (hhr_sm.differentiable (by simp) (u, t + u)).hasFDerivAt.comp_hasDerivAt u hcurve
    refine (hds.sub hdr).congr_deriv ?_
    rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add, map_add,
      hsymm (u, t + u)]; ring
  have h_time_slice (u : ℝ) :
      deriv (fun s₁ ↦ deriv (fun s₂ ↦ duhamelIntegrand c ψ (toLp 2 (x, s₂), u)) s₁) t =
        fderiv ℝ h_s (u, t + u) (0, 1) := by
    have hd1 (s₁ : ℝ) : deriv (fun s₂ ↦ h (u, s₂ + u)) s₁ = h_s (u, s₁ + u) := by
      simpa [Function.comp_def] using ((hh_sm.differentiable (by simp) (u, s₁ + u)).hasFDerivAt
        |>.comp_hasDerivAt s₁
          (HasDerivAt.prodMk (hasDerivAt_const s₁ u) ((hasDerivAt_id s₁).add_const u))).deriv
    change deriv (fun s₁ ↦ deriv (fun s₂ ↦ h (u, s₂ + u)) s₁) t = _
    rw [funext hd1]
    simpa [Function.comp_def] using ((hhs_sm.differentiable (by simp) (u, t + u)).hasFDerivAt
      |>.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t u) ((hasDerivAt_id t).add_const u))).deriv
  have hΦ_K : Φ K = 0 := by
    have htK : S₀ < t + K := by linarith
    have hev : h =ᶠ[𝓝 (K, t + K)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds htK] with q hq
      dsimp only [h, duhamelSlice]; rw [sphericalMean_eq_integral]
      simp [fun θ : sphere (0 : E3) 1 ↦ hψ_time (x + (c * q.1) • (θ : E3)) q.2 hq]
    simp [Φ, h_s, h_r, hev.fderiv_eq]
  have hΦ_0 : Φ 0 = -c * ψ z := by
    have hs0 : h_s (0, t) = 0 := by
      have h1 : h_s (0, t) = deriv (fun s ↦ h (0, s)) t := by
        simpa [Function.comp_def] using ((hh_sm.differentiable (by simp) (0, t)).hasFDerivAt
          |>.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ))
            (hasDerivAt_id t))).deriv.symm
      rw [h1, show (fun s : ℝ ↦ h (0, s)) = fun _ ↦ 0 from funext fun _ ↦ by simp [h, duhamelSlice],
        deriv_const]
    have hr0 : h_r (0, t) = c * ψ z := by
      have h1 : h_r (0, t) = deriv (fun r ↦ h (r, t)) 0 := by
        simpa [Function.comp_def] using ((hh_sm.differentiable (by simp) (0, t)).hasFDerivAt
          |>.comp_hasDerivAt (0 : ℝ) (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ))
            (hasDerivAt_const (0 : ℝ) t))).deriv.symm
      let f_0 : E3 → ℝ := fun y ↦ ψ (toLp 2 (y, t))
      have hM_diff : DifferentiableAt ℝ (fun r : ℝ ↦ sphericalMean f_0 (c * r) x) 0 :=
        (((contDiff_sphericalMean (ψ.contDiff.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
            (contDiff_id.prodMk contDiff_const)))).comp
          ((contDiff_const.mul contDiff_id).prodMk contDiff_const)).differentiable (by simp)) 0
      have hprod : HasDerivAt (fun r : ℝ ↦ (c * r) * sphericalMean f_0 (c * r) x)
          (c * sphericalMean f_0 (c * 0) x +
            (c * 0) * deriv (fun r ↦ sphericalMean f_0 (c * r) x) 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).fun_mul hM_diff.hasDerivAt)
      rw [h1, show (fun r : ℝ ↦ h (r, t)) = fun r ↦ (c * r) * sphericalMean f_0 (c * r) x from rfl,
        hprod.deriv]
      simp [f_0, sphericalMean_zero_radius, ← hz_eq]
    simp [Φ, hs0, hr0]
  have hcs_cont : Continuous (fun u : ℝ ↦ fderiv ℝ h_s (u, t + u) (0, 1)) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hhs_sm.fderiv_right (m := 0) (by simp))).continuous).comp
      (continuous_id.prodMk (continuous_const.add continuous_id))
  have hcr_cont : Continuous (fun u : ℝ ↦ fderiv ℝ h_r (u, t + u) (1, 0)) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hhr_sm.fderiv_right (m := 0) (by simp))).continuous).comp
      (continuous_id.prodMk (continuous_const.add continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hΦ_deriv u)
    ((hcs_cont.sub hcr_cont).intervalIntegrable 0 K)
  rw [hΦ_K, hΦ_0, intervalIntegral.integral_sub (hcs_cont.intervalIntegrable 0 K)
    (hcr_cont.intervalIntegrable 0 K)] at hftc
  have hraw_t : ContDiff ℝ 2 (fun s : ℝ ↦ duhamelRaw c K ψ (toLp 2 (x, s))) :=
    ((contDiff_duhamelRaw c hK_nonneg ψ).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
        (contDiff_const.prodMk contDiff_id))).of_le (by simp)
  have hraw_x : ContDiff ℝ 2 (fun y : E3 ↦ duhamelRaw c K ψ (toLp 2 (y, t))) :=
    ((contDiff_duhamelRaw c hK_nonneg ψ).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const))).of_le (by simp)
  have hpot_time : deriv (fun t₁ ↦ deriv (fun s ↦ duhamelPotential c K ψ (toLp 2 (x, s))) t₁) t =
      c * deriv (fun t₁ ↦ deriv (fun s ↦ duhamelRaw c K ψ (toLp 2 (x, s))) t₁) t := by
    have h1 : (fun t₁ ↦ deriv (fun s ↦ duhamelPotential c K ψ (toLp 2 (x, s))) t₁) =
        fun t₁ ↦ c * deriv (fun s ↦ duhamelRaw c K ψ (toLp 2 (x, s))) t₁ :=
      funext fun t₁ ↦ deriv_const_mul c (hraw_t.differentiable (by norm_num) t₁)
    rw [h1]; exact deriv_const_mul c (hraw_t.deriv'.differentiable one_ne_zero t)
  have hpot_lap : Δ (fun y ↦ duhamelPotential c K ψ (toLp 2 (y, t))) x =
      c * Δ (fun y ↦ duhamelRaw c K ψ (toLp 2 (y, t))) x := by
    change Δ (c • fun y ↦ duhamelRaw c K ψ (toLp 2 (y, t))) x =
      c • Δ (fun y ↦ duhamelRaw c K ψ (toLp 2 (y, t))) x
    exact laplacian_smul c hraw_x.contDiffAt
  rw [waveOpClassical_def, hpot_time, hpot_lap, deriv_deriv_duhamelRaw_time,
    laplacian_duhamelRaw c hK_nonneg, intervalIntegral.integral_congr fun u _ ↦ h_time_slice u]
  have hspace_eq : c ^ 2 * (∫ u in (0 : ℝ)..K,
      Δ (fun y ↦ duhamelIntegrand c ψ (toLp 2 (y, t), u)) x) =
      ∫ u in (0 : ℝ)..K, fderiv ℝ h_r (u, t + u) (1, 0) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ duhamelSlice_space_eq_radial c ψ x t u
  apply mul_left_cancel₀ hc.ne'
  have halg (A B : ℝ) : c * ((c ^ 2)⁻¹ * (c * A) - c * B) = (c ^ 2 * (c ^ 2)⁻¹) * A - c ^ 2 * B :=
    by ring
  rw [halg, mul_inv_cancel₀ (pow_ne_zero 2 hc.ne'), one_mul, hspace_eq]
  linarith [hftc]

private lemma duhamelPotential_eq_zero_of_sphere_zero {c K : ℝ} (hK : 0 ≤ K)
    {ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)} {z : Spacetime 3}
    (h0 : ∀ u ∈ Icc (0 : ℝ) K, ∀ θ : sphere (0 : E3) 1,
      ψ (toLp 2 (z.fst + (c * u) • (θ : E3), z.snd + u)) = 0) :
    duhamelPotential c K ψ z = 0 := by
  dsimp only [duhamelPotential, duhamelRaw]
  have hint0 : ∀ u ∈ uIcc (0 : ℝ) K, duhamelIntegrand c ψ (z, u) = 0 := fun u hu ↦ by
    rw [uIcc_of_le hK] at hu; dsimp only [duhamelIntegrand]
    rw [sphericalMean_eq_integral]; simp [h0 u hu]
  rw [intervalIntegral.integral_congr hint0]; simp

private lemma contDiff_smoothTransition_infty : ContDiff ℝ ∞ Real.smoothTransition :=
  contDiff_infty.mpr fun n ↦ @Real.smoothTransition.contDiff n

private lemma exists_spacetime_support_bound_zero (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (x : E3) (t : ℝ), (R < ‖x‖ ∨ R < |t|) → φ (toLp 2 (x, t)) = 0 := by
  obtain ⟨B, hB⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Spacetime 3)
  refine ⟨max 1 B, le_max_left 1 B, fun x t hout ↦ ?_⟩
  by_contra hne
  have hmem : ‖toLp 2 (x, t)‖ ≤ B := by
    simpa only [mem_closedBall, dist_zero_right] using hB (subset_tsupport φ hne)
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 (x, t))
  have hfst : ‖(toLp 2 (x, t)).fst‖ = ‖x‖ := rfl
  have hsnd : ‖(toLp 2 (x, t)).snd‖ = |t| := by simp [Real.norm_eq_abs]
  rcases hout with hx | ht
  · nlinarith [norm_nonneg x, norm_nonneg (toLp 2 (x, t)), sq_nonneg |t|,
      hfst ▸ hsnd ▸ hsq, le_max_right 1 B, hmem]
  · nlinarith [abs_nonneg t, norm_nonneg (toLp 2 (x, t)), sq_nonneg ‖x‖,
      hfst ▸ hsnd ▸ hsq, le_max_right 1 B, hmem]

/-- **Backward Duhamel–Kirchhoff test-function solver (real-valued).**
For any wave speed `c > 0`, upper time horizon `S : ℝ`, and real test function `ψ` supported in
`{z : Spacetime 3 | z.snd < S}`, there exists a real test function `Φ` supported in
`{z : Spacetime 3 | z.snd < S}` whose wave residual `ψ - waveOpTestFunReal c Φ` is supported in the
strict past `{z : Spacetime 3 | z.snd < 0}`. -/
theorem exists_testFunReal_tsupport_subset_sub_waveOpTestFunReal {c : ℝ} (hc : 0 < c) (S : ℝ)
    (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (hψ : tsupport ψ ⊆ {z : Spacetime 3 | z.snd < S}) :
    ∃ Φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ),
      tsupport Φ ⊆ {z : Spacetime 3 | z.snd < S} ∧
        tsupport (ψ - waveOpTestFunReal c Φ) ⊆ {z : Spacetime 3 | z.snd < 0} := by
  let Kset : Set (Spacetime 3) := tsupport ψ ∪ {toLp 2 ((0 : E3), S - 1)}
  have hTset_cpt : IsCompact ((WithLp.sndL 2 ℝ E3 ℝ) '' Kset) :=
    (ψ.hasCompactSupport.isCompact.union isCompact_singleton).image
      (WithLp.sndL 2 ℝ E3 ℝ).continuous
  have hKset_ne : Kset.Nonempty := ⟨toLp 2 ((0 : E3), S - 1), Or.inr rfl⟩
  let S₀ : ℝ := sSup ((WithLp.sndL 2 ℝ E3 ℝ) '' Kset)
  have hS₀_mem : S₀ ∈ (WithLp.sndL 2 ℝ E3 ℝ) '' Kset := hTset_cpt.sSup_mem (hKset_ne.image _)
  have hS₀_lt : S₀ < S := by
    rcases hS₀_mem with ⟨z, hz | rfl, hz_snd⟩
    · have hzS : z.snd < S := hψ hz; rwa [← hz_snd]
    · have hlt : (WithLp.sndL 2 ℝ E3 ℝ) (toLp 2 ((0 : E3), S - 1)) < S := by
        change S - 1 < S; linarith
      rwa [hz_snd] at hlt
  have hψ_le_S₀ (z : Spacetime 3) (hz : z ∈ tsupport ψ) : z.snd ≤ S₀ :=
    le_csSup hTset_cpt.bddAbove ⟨z, Or.inl hz, rfl⟩
  have hψ_time_zero (y : E3) (s : ℝ) (hs : S₀ < s) : ψ (toLp 2 (y, s)) = 0 :=
    by_contra fun hne ↦ hs.not_ge (hψ_le_S₀ (toLp 2 (y, s)) (subset_tsupport ψ hne))
  obtain ⟨R, _, hψ_bound⟩ := exists_spacetime_support_bound_zero ψ
  let M : ℝ := max 2 (max (R + 1) (-S₀))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMS₀ : -S₀ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let K : ℝ := S₀ + M + 4
  have hK_pos : 0 < K := by dsimp [K]; linarith
  let η : ℝ → ℝ := fun t ↦ Real.smoothTransition (t + M + 1)
  have hη_sm : ContDiff ℝ ∞ η :=
    contDiff_smoothTransition_infty.comp ((contDiff_id.add contDiff_const).add contDiff_const)
  let fΦ : Spacetime 3 → ℝ := fun z ↦ η z.snd * duhamelPotential c K ψ z
  have hfΦ_sm : ContDiff ℝ ∞ fΦ :=
    (hη_sm.comp (WithLp.sndL 2 ℝ E3 ℝ).contDiff).mul (contDiff_duhamelPotential c hK_pos.le ψ)
  let Rtot : ℝ := R + c * max 0 (S₀ + M + 1)
  let Box : Set (Spacetime 3) := WithLp.ofLp ⁻¹' (closedBall (0 : E3) Rtot ×ˢ Icc (-M - 1) S₀)
  have hBox_closed : IsClosed Box := (isClosed_closedBall.prod isClosed_Icc).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).continuous
  have hBox_cpt : IsCompact Box :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).toHomeomorph.isCompact_preimage.mpr
      ((isCompact_closedBall (0 : E3) Rtot).prod isCompact_Icc)
  have hsupp_Box : Function.support fΦ ⊆ Box := fun z hz ↦ by
    rw [Function.mem_support] at hz
    have hη_ne : η z.snd ≠ 0 := fun h0 ↦ hz (by simp [fΦ, h0])
    have hpot_ne : duhamelPotential c K ψ z ≠ 0 := fun h0 ↦ hz (by simp [fΦ, h0])
    have ht_lo : -M - 1 ≤ z.snd := le_of_not_gt fun hlt ↦
      hη_ne (Real.smoothTransition.zero_of_nonpos (by linarith))
    have ht_hi : z.snd ≤ S₀ := le_of_not_gt fun hgt ↦ hpot_ne <|
      duhamelPotential_eq_zero_of_sphere_zero hK_pos.le fun u hu _ ↦
        hψ_time_zero _ _ (by linarith [hu.1])
    have hx_hi : ‖z.fst‖ ≤ Rtot := le_of_not_gt fun hgt ↦ hpot_ne <|
      duhamelPotential_eq_zero_of_sphere_zero hK_pos.le fun u hu θ ↦ by
        by_cases htu : S₀ < z.snd + u
        · exact hψ_time_zero _ _ htu
        · refine hψ_bound _ _ (Or.inl ?_)
          have hu_le : u ≤ max 0 (S₀ + M + 1) :=
            (by linarith [not_lt.mp htu] : u ≤ S₀ + M + 1).trans (le_max_right _ _)
          have hshift_norm : ‖(c * u) • (θ : E3)‖ ≤ c * max 0 (S₀ + M + 1) := by
            rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one,
              Real.norm_of_nonneg (mul_nonneg hc.le hu.1)]
            exact mul_le_mul_of_nonneg_left hu_le hc.le
          have htri : ‖z.fst‖ - ‖(c * u) • (θ : E3)‖ ≤ ‖z.fst + (c * u) • (θ : E3)‖ := by
            simpa [sub_eq_add_neg, neg_smul] using norm_sub_norm_le z.fst (-(c * u) • (θ : E3))
          dsimp only [Rtot] at hgt; linarith
    exact ⟨by simpa [mem_closedBall_zero_iff] using hx_hi, ⟨ht_lo, ht_hi⟩⟩
  have htsupp_Box : tsupport fΦ ⊆ Box := closure_minimal hsupp_Box hBox_closed
  let Φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) :=
    ⟨fΦ, hfΦ_sm, hBox_cpt.of_isClosed_subset (isClosed_tsupport fΦ) htsupp_Box, subset_univ _⟩
  refine ⟨Φ, fun z hz ↦ (htsupp_Box hz).2.2.trans_lt hS₀_lt, ?_⟩
  have hη_one (t : ℝ) (ht : -M ≤ t) : η t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hres_supp : Function.support (ψ - waveOpTestFunReal c Φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) ⊆
      {z : Spacetime 3 | z.snd ≤ -M} := fun z hz ↦ by
    rw [Function.mem_support] at hz; by_contra hgt; rw [Set.mem_ofPred_eq, not_le] at hgt; apply hz
    change ψ z - waveOpTestFunReal c Φ z = 0
    rw [waveOpTestFunReal_apply_eq_waveOpClassical]
    have hev_s : ∀ s ∈ Ioi (-M),
        Φ (toLp 2 (z.fst, s)) = duhamelPotential c K ψ (toLp 2 (z.fst, s)) := fun s (hs : -M < s) ↦
      by change η s * duhamelPotential c K ψ (toLp 2 (z.fst, s)) = _; rw [hη_one s hs.le, one_mul]
    have htime_eq : deriv (fun t ↦ deriv (fun s ↦ Φ (toLp 2 (z.fst, s))) t) z.snd =
        deriv (fun t ↦ deriv (fun s ↦ duhamelPotential c K ψ (toLp 2 (z.fst, s))) t) z.snd := by
      have hev_d1 : (fun t ↦ deriv (fun s ↦ Φ (toLp 2 (z.fst, s))) t) =ᶠ[𝓝 z.snd]
          fun t ↦ deriv (fun s ↦ duhamelPotential c K ψ (toLp 2 (z.fst, s))) t := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
        exact (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) hev_s).deriv_eq
      exact hev_d1.deriv_eq
    have hlap_eq : Δ (fun x ↦ Φ (toLp 2 (x, z.snd))) z.fst =
        Δ (fun x ↦ duhamelPotential c K ψ (toLp 2 (x, z.snd))) z.fst := by
      rw [show (fun x : E3 ↦ Φ (toLp 2 (x, z.snd))) =
          fun x ↦ duhamelPotential c K ψ (toLp 2 (x, z.snd)) from funext fun x ↦ by
        change η z.snd * duhamelPotential c K ψ (toLp 2 (x, z.snd)) = _
        rw [hη_one z.snd hgt.le, one_mul]]
    rw [waveOpClassical_def, htime_eq, hlap_eq, ← waveOpClassical_def,
      duhamel_pointwise_pde hc rfl hK_pos.le hψ_time_zero (by linarith), sub_self]
  refine (closure_minimal hres_supp
    (isClosed_le (WithLp.sndL 2 ℝ E3 ℝ).continuous continuous_const)).trans
    fun z (hz : z.snd ≤ -M) ↦ by change z.snd < 0; linarith

private lemma tsupport_lift_combo_subset {s : Set (Spacetime 3)}
    {η₁ η₂ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)} (h₁ : tsupport η₁ ⊆ s) (h₂ : tsupport η₂ ⊆ s) :
    tsupport (TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM η₁ +
        I • TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM η₂ :
          𝓓((⊤ : Opens (Spacetime 3)), ℂ)) ⊆ s := by
  let lift : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) →L[ℝ] 𝓓((⊤ : Opens (Spacetime 3)), ℂ) :=
    TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM
  have hlift (η : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) : tsupport (lift η) ⊆ tsupport η :=
    tsupport_comp_subset (map_zero ofRealCLM) η
  refine (closure_minimal (fun z hz ↦ ?_)
    ((isClosed_tsupport (lift η₁)).union (isClosed_tsupport (lift η₂)))).trans
    (union_subset ((hlift η₁).trans h₁) ((hlift η₂).trans h₂))
  rw [Function.mem_support] at hz; by_contra hnot; rw [mem_union, not_or] at hnot
  have hz₁ : lift η₁ z = 0 := image_eq_zero_of_notMem_tsupport hnot.1
  have hz₂ : lift η₂ z = 0 := image_eq_zero_of_notMem_tsupport hnot.2
  exact hz (by change lift η₁ z + I * lift η₂ z = 0; rw [hz₁, hz₂]; simp)

/-- **Backward Duhamel–Kirchhoff test-function solver (complex-valued).**
For any wave speed `c > 0`, upper time horizon `S : ℝ`, and complex test function `ψ` supported in
`{z : Spacetime 3 | z.snd < S}`, there exists a complex test function `Φ` supported in
`{z : Spacetime 3 | z.snd < S}` whose wave residual `ψ - waveOpTestFun c Φ` is supported in the
strict past `{z : Spacetime 3 | z.snd < 0}`. -/
theorem exists_testFun_tsupport_subset_sub_waveOpTestFun {c : ℝ} (hc : 0 < c) (S : ℝ)
    (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ)) (hψ : tsupport ψ ⊆ {z : Spacetime 3 | z.snd < S}) :
    ∃ Φ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ),
      tsupport Φ ⊆ {z : Spacetime 3 | z.snd < S} ∧
        tsupport (ψ - waveOpTestFun c Φ) ⊆ {z : Spacetime 3 | z.snd < 0} := by
  let ψ_re : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) reCLM ψ
  let ψ_im : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) imCLM ψ
  obtain ⟨Φ_re, hΦ_re_S, hΦ_re_past⟩ := exists_testFunReal_tsupport_subset_sub_waveOpTestFunReal
    hc S ψ_re ((tsupport_comp_subset (map_zero reCLM) ψ).trans hψ)
  obtain ⟨Φ_im, hΦ_im_S, hΦ_im_past⟩ := exists_testFunReal_tsupport_subset_sub_waveOpTestFunReal
    hc S ψ_im ((tsupport_comp_subset (map_zero imCLM) ψ).trans hψ)
  let lift : 𝓓((⊤ : Opens (Spacetime 3)), ℝ) →L[ℝ] 𝓓((⊤ : Opens (Spacetime 3)), ℂ) :=
    TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM
  let Φ : 𝓓((⊤ : Opens (Spacetime 3)), ℂ) := lift Φ_re + I • lift Φ_im
  have hlift_wave (η : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
      waveOpTestFun c (lift η) = lift (waveOpTestFunReal c η) := by
    ext z; apply Complex.ext
    · change TestFunction.postcompCLM (𝕜 := ℝ) reCLM (waveOpTestFun c (lift η)) z = _
      rw [postcompCLM_waveOpTestFun]
      have hre_id : TestFunction.postcompCLM (𝕜 := ℝ) reCLM (lift η) = η := by ext w; simp [lift]
      rw [hre_id]; simp [lift]
    · change TestFunction.postcompCLM (𝕜 := ℝ) imCLM (waveOpTestFun c (lift η)) z = _
      rw [postcompCLM_waveOpTestFun]
      have him_0 : TestFunction.postcompCLM (𝕜 := ℝ) imCLM (lift η) = 0 := by ext w; simp [lift]
      rw [him_0, map_zero]; simp [lift]
  have hψ_split : ψ = lift ψ_re + I • lift ψ_im := by
    ext z; change ψ z = ((ψ z).re : ℂ) + I * ((ψ z).im : ℂ)
    rw [mul_comm I]; exact (re_add_im (ψ z)).symm
  have hres_split : ψ - waveOpTestFun c Φ =
      lift (ψ_re - waveOpTestFunReal c Φ_re) + I • lift (ψ_im - waveOpTestFunReal c Φ_im) := by
    conv_lhs => rw [hψ_split]
    dsimp only [Φ]
    rw [map_add, map_smul, hlift_wave, hlift_wave, map_sub lift, map_sub lift, smul_sub]; abel
  refine ⟨Φ, tsupport_lift_combo_subset hΦ_re_S hΦ_im_S, ?_⟩
  rw [hres_split]; exact tsupport_lift_combo_subset hΦ_re_past hΦ_im_past

end BackwardDuhamel

/-! ### Local-in-time and global causal distributional uniqueness -/

section CausalUniqueness

/-- **Local-in-time causal distributional uniqueness.**
If `0 < c`, `W` vanishes on `{z : Spacetime 3 | z.snd < 0}`, and `waveOpDist c W` vanishes on
`{z : Spacetime 3 | z.snd < S}`, then `W` vanishes on `{z : Spacetime 3 | z.snd < S}`. -/
theorem isVanishingOn_of_waveOpDist_isVanishingOn {c : ℝ} (hc : 0 < c) (S : ℝ)
    {W : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hW_past : IsVanishingOn W {z : Spacetime 3 | z.snd < 0})
    (hW_wave : IsVanishingOn (waveOpDist c W) {z : Spacetime 3 | z.snd < S}) :
    IsVanishingOn W {z : Spacetime 3 | z.snd < S} := fun ψ hψ ↦ by
  obtain ⟨Φ, hΦ_S, hres_past⟩ :=
    exists_testFunReal_tsupport_subset_sub_waveOpTestFunReal hc S ψ hψ
  rw [← sub_add_cancel ψ (waveOpTestFunReal c Φ), map_add, hW_past _ hres_past,
    ← waveOpDist_apply, hW_wave Φ hΦ_S, add_zero]

/-- **Global causal distributional uniqueness (homogeneous form).**
If `0 < c`, `W` vanishes on `{z : Spacetime 3 | z.snd < 0}`, and `waveOpDist c W = 0`, then
`W = 0`. -/
theorem eq_zero_of_waveOpDist_eq_zero {c : ℝ} (hc : 0 < c) {W : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hW_past : IsVanishingOn W {z : Spacetime 3 | z.snd < 0}) (hW_wave : waveOpDist c W = 0) :
    W = 0 := by
  ext ψ; change W ψ = 0
  obtain ⟨R, _, hψ_bound⟩ := exists_spacetime_support_bound_zero ψ
  have hsupp_R : Function.support (ψ : Spacetime 3 → ℝ) ⊆ {z : Spacetime 3 | z.snd ≤ R} :=
    fun z hz ↦ le_of_not_gt fun hgt ↦
      Function.mem_support.mp hz (hψ_bound z.fst z.snd (Or.inr (hgt.trans_le (le_abs_self z.snd))))
  have hψ_S : tsupport ψ ⊆ {z : Spacetime 3 | z.snd < R + 1} :=
    (closure_minimal hsupp_R (isClosed_le (WithLp.sndL 2 ℝ E3 ℝ).continuous continuous_const)).trans
      fun z (hz : z.snd ≤ R) ↦ by change z.snd < R + 1; linarith
  have hvan_wave : IsVanishingOn (waveOpDist c W) {z : Spacetime 3 | z.snd < R + 1} := by
    rw [hW_wave]; exact fun _ _ ↦ rfl
  exact isVanishingOn_of_waveOpDist_isVanishingOn hc (R + 1) hW_past hvan_wave ψ hψ_S

/-- **Global causal distributional uniqueness (inhomogeneous form).**
Two complex distributions on `Spacetime 3` that vanish on `{z : Spacetime 3 | z.snd < 0}` and have
the same constant-speed wave image `waveOpDist c U₁ = waveOpDist c U₂` (`c > 0`) are equal. -/
theorem eq_of_waveOpDist_eq {c : ℝ} (hc : 0 < c) {U₁ U₂ : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU₁ : IsVanishingOn U₁ {z : Spacetime 3 | z.snd < 0})
    (hU₂ : IsVanishingOn U₂ {z : Spacetime 3 | z.snd < 0})
    (heq : waveOpDist c U₁ = waveOpDist c U₂) : U₁ = U₂ := by
  refine sub_eq_zero.mp (eq_zero_of_waveOpDist_eq_zero hc (fun φ hφ ↦ ?_) ?_)
  · simp [hU₁ φ hφ, hU₂ φ hφ]
  · rw [map_sub, heq, sub_self]

/-- **Local-in-time causal distributional uniqueness (inhomogeneous form).**
If `0 < c`, `U₁` and `U₂` both vanish on `{z : Spacetime 3 | z.snd < 0}`, and
`waveOpDist c U₁ - waveOpDist c U₂` vanishes on `{z : Spacetime 3 | z.snd < S}`, then `U₁ - U₂`
vanishes on `{z : Spacetime 3 | z.snd < S}`. -/
theorem isVanishingOn_sub_of_isVanishingOn_waveOpDist_sub {c : ℝ} (hc : 0 < c) (S : ℝ)
    {U₁ U₂ : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU₁ : IsVanishingOn U₁ {z : Spacetime 3 | z.snd < 0})
    (hU₂ : IsVanishingOn U₂ {z : Spacetime 3 | z.snd < 0})
    (hsub : IsVanishingOn (waveOpDist c U₁ - waveOpDist c U₂) {z : Spacetime 3 | z.snd < S}) :
    IsVanishingOn (U₁ - U₂) {z : Spacetime 3 | z.snd < S} := by
  refine isVanishingOn_of_waveOpDist_isVanishingOn hc S (fun φ hφ ↦ ?_) ?_
  · simp [hU₁ φ hφ, hU₂ φ hφ]
  · rwa [map_sub]

end CausalUniqueness

/-! ### Sharpness of the past-vanishing hypothesis -/

section SharpnessWitness

/-- **Sharpness of past vanishing for causal uniqueness.**
There exists a nonzero distribution `W : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)` satisfying
`waveOpDist c W = 0` for every `c : ℝ`; hence the causal hypothesis
`IsVanishingOn W {z : Spacetime 3 | z.snd < 0}` cannot be dropped from
`LienardWiechert.eq_zero_of_waveOpDist_eq_zero`. -/
theorem exists_ne_zero_waveOpDist_eq_zero :
    ∃ W : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ), W ≠ 0 ∧ ∀ c : ℝ, waveOpDist c W = 0 := by
  let W : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ) :=
    Distribution.ofFun (⊤ : Opens (Spacetime 3)) (fun _ ↦ (1 : ℂ)) MeasureTheory.volume ⊤
  have hloc : LocallyIntegrableOn (fun _ : Spacetime 3 ↦ (1 : ℂ))
      ((⊤ : Opens (Spacetime 3)) : Set (Spacetime 3)) MeasureTheory.volume :=
    (locallyIntegrable_const (1 : ℂ)).locallyIntegrableOn _
  have hW_apply : ∀ φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ),
      W φ = ((∫ z : Spacetime 3, φ z : ℝ) : ℂ) := fun φ ↦ by
    rw [Distribution.ofFun_apply hloc]
    have hfn : (fun z : Spacetime 3 ↦ φ z • (1 : ℂ)) = fun z ↦ ((φ z : ℝ) : ℂ) :=
      funext fun _ ↦ by simp [Complex.real_smul]
    have hcast : (∫ z : Spacetime 3, ((φ z : ℝ) : ℂ)) =
        ((∫ z : Spacetime 3, φ z : ℝ) : ℂ) := integral_ofReal
    rw [hfn, hcast]
  have hderiv_zero : ∀ v : Spacetime 3,
      (∂_{v} W : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) = 0 := fun v ↦ by
    ext φ; rw [lineDerivOp_apply_apply, map_neg, hW_apply]
    simp [TestFunction.integral_lineDeriv_eq_zero (μ := MeasureTheory.volume) φ le_top v]
  refine ⟨W, ?_, fun c ↦ by rw [waveOpDist_def]; simp [hderiv_zero]⟩
  obtain ⟨φ, -, -, hφ1⟩ := TestFunction.exists_nonneg_integral_eq_one
    (Ω := (⊤ : Opens (Spacetime 3))) (n := ⊤) (μ := MeasureTheory.volume)
    isOpen_univ ⟨0, mem_univ 0⟩ (subset_univ _)
  intro hW0
  have hval : W φ = 0 := by rw [hW0]; rfl
  rw [hW_apply, hφ1, Complex.ofReal_one] at hval
  exact one_ne_zero hval

end SharpnessWitness

end LienardWiechert
