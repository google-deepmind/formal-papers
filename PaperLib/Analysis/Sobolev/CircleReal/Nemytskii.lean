/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.CircleReal.NemytskiiRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nemytskii Composition Operators and Fréchet Calculus on `CircleRealSobolev`

For `s > 1 / 2`, the real periodic Sobolev space `Sobolev.CircleRealSobolev s` embeds into
`C(AddCircle (2 * π), ℝ)` and forms a real Banach algebra under pointwise multiplication
`CircleRealSobolev.mul`. Building on `PaperLib.Analysis.Sobolev.CircleReal.NemytskiiRegularity`,
this module develops the Fréchet differential calculus of the Nemytskii composition map
`u ↦ g ∘ u` on `CircleRealSobolev s` for `s ≥ 2`, all proved unconditionally under standard Lean
axioms:

1. Pointwise evaluation of Bochner interval integrals in `CircleRealSobolev s` (`s > 1 / 2`)
   and the Fundamental Theorem of Calculus formula
   `nemytskii hs g v - nemytskii hs g u =
     mul hs (∫ τ in 0..1, nemytskii hs g' (u + τ • (v - u))) (v - u)`.
2. Explicit norm-difference estimates and local Lipschitz continuity on closed balls for
   `g ∈ C^{⌈s⌉₊ + 1}(ℝ, ℝ)`.
3. First Fréchet differentiability `HasFDerivAt (nemytskii hs g) (nemytskiiFDeriv hs g u) u` with
   `nemytskiiFDeriv hs g u v = mul hs (nemytskii hs (deriv g) u) v`.
4. Higher `ContDiff ℝ n` regularity for `g ∈ C^{⌈s⌉₊ + n}(ℝ, ℝ)` and `ContDiff ℝ ∞` regularity
   for `g ∈ C^∞(ℝ, ℝ)`.
5. Second Fréchet differentiability `hasFDerivAt_fderiv_nemytskii` with
   `nemytskiiSecondDeriv hs g u v w = mul hs (mul hs (nemytskii hs (deriv (deriv g)) u) v) w`,
   together with local Lipschitz continuity on closed balls for `fderiv` and `D²`.

## Main definitions

* `Sobolev.CircleRealSobolev.nemytskiiFDeriv`: first Fréchet derivative operator
  `v ↦ (g' ∘ u) * v` on `CircleRealSobolev s`.
* `Sobolev.CircleRealSobolev.nemytskiiSecondDeriv`: second Fréchet derivative bilinear map
  `(v, w) ↦ (g'' ∘ u) * v * w` on `CircleRealSobolev s`.

## Main results

* `Sobolev.CircleRealSobolev.toRealContinuousMap_intervalIntegral`,
  `Sobolev.CircleRealSobolev.nemytskii_sub_eq_mul_integral`,
  `Sobolev.CircleRealSobolev.nemytskii_sub_eq_integral`: pointwise evaluation of Bochner interval
  integrals and integral difference formulas for `nemytskii`.
* `Sobolev.CircleRealSobolev.nemytskii_sub_norm_le_of_le`,
  `Sobolev.CircleRealSobolev.exists_lipschitzOnWith_nemytskii_closedBall`: closed-ball Lipschitz
  continuity of `nemytskii`.
* `Sobolev.CircleRealSobolev.hasFDerivAt_nemytskii`,
  `Sobolev.CircleRealSobolev.differentiableAt_nemytskii`,
  `Sobolev.CircleRealSobolev.fderiv_nemytskii`,
  `Sobolev.CircleRealSobolev.hasDerivAt_nemytskii_add_smul`: first Fréchet and directional
  derivatives of `nemytskii`.
* `Sobolev.CircleRealSobolev.contDiff_nemytskii`,
  `Sobolev.CircleRealSobolev.contDiff_top_nemytskii`: higher `C^n` and `C^∞` Fréchet regularity.
* `Sobolev.CircleRealSobolev.hasFDerivAt_fderiv_nemytskii`,
  `Sobolev.CircleRealSobolev.fderiv_fderiv_nemytskii`,
  `Sobolev.CircleRealSobolev.exists_lipschitzOnWith_fderiv_nemytskii_closedBall`,
  `Sobolev.CircleRealSobolev.exists_lipschitzOnWith_fderiv_fderiv_nemytskii_closedBall`: second
  Fréchet differentiability and closed-ball Lipschitz continuity of the first two derivatives.

## References

* M. E. Taylor, *Partial Differential Equations III*, Springer, New York, 2011, Chapter 13,
  Section 3, doi:10.1007/978-1-4419-7049-7, ISBN 978-1-4419-7048-0.
* T. Runst and W. Sickel, *Sobolev Spaces of Fractional Order, Nemytskij Operators, and Nonlinear
  Partial Differential Equations*, De Gruyter, 1996, doi:10.1515/9783110812411,
  ISBN 978-3-11-015113-8.
* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge University Press,
  1990, doi:10.1017/cbo9780511897450, ISBN 978-0-521-36102-6.
* G. Bourdaud and Y. Meyer, *Fonctions qui opèrent sur les espaces de Sobolev*,
  *J. Funct. Anal.* **97** (1991), no. 2, 351–360, doi:10.1016/0022-1236(91)90006-q.
* G. Bourdaud, *The Functional Calculus in Sobolev Spaces*, in *Function Spaces, Differential
  Operators and Nonlinear Analysis*, Teubner-Texte zur Mathematik **133**, 1993,
  doi:10.1007/978-3-663-11336-2_2.
* Timothy E. Faver, Hermen Jan Hupkes, J. Douglas Wright, *Small-amplitude periodic traveling
  waves in dimer Fermi-Pasta-Ulam-Tsingou lattices*, arXiv:2412.17733 (2024) (source licensed
  under CC BY 4.0).

## Tags

Sobolev space, periodic Sobolev space, Nemytskii operator, superposition operator,
Fréchet derivative, Bochner integral
-/

public section

noncomputable section

open MeasureTheory Real
open scoped ContDiff NNReal Sobolev.CircleRealSobolev

namespace Sobolev.CircleRealSobolev

variable {s : ℝ}

private lemma contDiff_deriv_of_nat_add_one {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (n + 1 : ℕ) g) : ContDiff ℝ n (deriv g) := by
  have hg_succ : ContDiff ℝ ((n : ℕ∞ω) + 1) g := by exact_mod_cast hg
  exact hg_succ.deriv'

private lemma continuous_nemytskii_line (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ⌈s⌉₊ g) (u w : CircleRealSobolev s) :
    Continuous fun τ : ℝ ↦ nemytskii (show 1 / 2 < s by linarith) g (u + τ • w) :=
  (continuous_nemytskii hs2 hg).comp
    (continuous_const.add (continuous_id.smul continuous_const))

/-! ### Bochner interval integrals and local Lipschitz bounds -/

/-- Pointwise evaluation commutes with Bochner interval integrals in `CircleRealSobolev s`
for `1 / 2 < s`. -/
theorem toRealContinuousMap_intervalIntegral (hs : 1 / 2 < s) {φ : ℝ → CircleRealSobolev s}
    (hφ : Continuous φ) (a b : ℝ) (x : AddCircle (2 * π)) :
    toRealContinuousMap hs (∫ τ in a..b, φ τ) x =
      ∫ τ in a..b, toRealContinuousMap hs (φ τ) x := by
  let L : CircleRealSobolev s →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ x).comp (toRealContinuousMap hs)
  exact (L.intervalIntegral_comp_comm (hφ.intervalIntegrable a b)).symm

/-- Bochner Fundamental Theorem of Calculus for `nemytskii` in `CircleRealSobolev s` (`s ≥ 2`,
`g ∈ C^{⌈s⌉₊ + 1}(ℝ, ℝ)`):
`nemytskii hs g v - nemytskii hs g u =
  mul hs (∫ τ in 0..1, nemytskii hs g' (u + τ • (v - u))) (v - u)`. -/
theorem nemytskii_sub_eq_mul_integral (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g) (u v : CircleRealSobolev s) :
    nemytskii (show 1 / 2 < s by linarith) g v - nemytskii (show 1 / 2 < s by linarith) g u =
      mul (show 1 / 2 < s by linarith)
        (∫ τ in (0 : ℝ)..1,
          nemytskii (show 1 / 2 < s by linarith) (deriv g) (u + τ • (v - u)))
        (v - u) := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hg_le : ContDiff ℝ ⌈s⌉₊ g :=
    hg.of_le (by exact_mod_cast Nat.le_succ ⌈s⌉₊)
  have hdg : ContDiff ℝ ⌈s⌉₊ (deriv g) := contDiff_deriv_of_nat_add_one hg
  let φ : ℝ → CircleRealSobolev s := fun τ ↦ nemytskii hs (deriv g) (u + τ • (v - u))
  have hφ : Continuous φ := continuous_nemytskii_line hs2 hdg u (v - u)
  refine toRealContinuousMap_injective hs (ContinuousMap.ext fun x ↦ ?_)
  rw [map_sub, sub_apply,
    toRealContinuousMap_nemytskii hs2 hg_le v x, toRealContinuousMap_nemytskii hs2 hg_le u x,
    toRealContinuousMap_mul, mul_apply,
    toRealContinuousMap_intervalIntegral hs hφ 0 1 x, ← intervalIntegral.integral_mul_const]
  let ux : ℝ := toRealContinuousMap hs u x
  let vx : ℝ := toRealContinuousMap hs v x
  let F : ℝ → ℝ := fun τ ↦ g (ux + τ * (vx - ux))
  have hF : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (toRealContinuousMap hs (φ τ) x * toRealContinuousMap hs (v - u) x) τ := by
    intro τ _
    have hlin : HasDerivAt (fun t : ℝ ↦ ux + t * (vx - ux)) (vx - ux) τ := by
      simpa using ((hasDerivAt_id τ).mul_const (vx - ux)).const_add ux
    have hdg_τ : HasDerivAt g (deriv g (ux + τ * (vx - ux))) (ux + τ * (vx - ux)) :=
      ((hg.differentiable (by positivity)).differentiableAt).hasDerivAt
    have hcomp := hdg_τ.comp τ hlin
    have hval : toRealContinuousMap hs (φ τ) x * toRealContinuousMap hs (v - u) x =
        deriv g (ux + τ * (vx - ux)) * (vx - ux) := by
      dsimp only [φ]
      rw [toRealContinuousMap_nemytskii hs2 hdg]
      simp [ux, vx]
    simpa only [Function.comp_def, F, hval] using hcomp
  have hint : IntervalIntegrable
      (fun τ ↦ toRealContinuousMap hs (φ τ) x * toRealContinuousMap hs (v - u) x)
      volume 0 1 :=
    (((ContinuousMap.evalCLM ℝ x).comp (toRealContinuousMap hs)).continuous.comp hφ).mul
      continuous_const |>.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have hF1 : F 1 = g vx := by simp [F, ux, vx]
  have hF0 : F 0 = g ux := by simp [F, ux]
  linarith [hftc, hF1, hF0]

/-- Integral-of-product form of the Bochner Fundamental Theorem of Calculus for `nemytskii`. -/
theorem nemytskii_sub_eq_integral (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g) (u v : CircleRealSobolev s) :
    nemytskii (show 1 / 2 < s by linarith) g v - nemytskii (show 1 / 2 < s by linarith) g u =
      ∫ τ in (0 : ℝ)..1,
        mul (show 1 / 2 < s by linarith)
          (nemytskii (show 1 / 2 < s by linarith) (deriv g) (u + τ • (v - u)))
          (v - u) := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hdg : ContDiff ℝ ⌈s⌉₊ (deriv g) := contDiff_deriv_of_nat_add_one hg
  let φ : ℝ → CircleRealSobolev s := fun τ ↦ nemytskii hs (deriv g) (u + τ • (v - u))
  have hφ : Continuous φ := continuous_nemytskii_line hs2 hdg u (v - u)
  have hcomm := ((mul hs).flip (v - u)).intervalIntegral_comp_comm
    (a := (0 : ℝ)) (b := 1) (μ := volume) (hφ.intervalIntegrable (a := 0) (b := 1))
  change ∫ τ in (0 : ℝ)..1, mul hs (φ τ) (v - u) = mul hs (∫ τ in (0 : ℝ)..1, φ τ) (v - u) at hcomm
  rw [nemytskii_sub_eq_mul_integral hs2 hg u v, hcomm]

/-- Uniform Lipschitz bound on closed balls `‖u‖ ≤ R, ‖v‖ ≤ R` for `nemytskii hs g` when
`s ≥ 2` and `g ∈ C^{⌈s⌉₊ + 1}(ℝ, ℝ)`. -/
theorem nemytskii_sub_norm_le_of_le (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : CircleRealSobolev s, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ‖nemytskii (show 1 / 2 < s by linarith) g v - nemytskii (show 1 / 2 < s by linarith) g u‖ ≤
        C * ‖v - u‖ := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hdg : ContDiff ℝ ⌈s⌉₊ (deriv g) := contDiff_deriv_of_nat_add_one hg
  obtain ⟨B, hB0, hB⟩ := exists_norm_nemytskii_le hs2 hdg R
  refine ⟨‖mul hs‖ * B, mul_nonneg (mul hs).opNorm_nonneg hB0, fun u v hu hv ↦ ?_⟩
  rw [nemytskii_sub_eq_mul_integral hs2 hg u v]
  have hint_le : ‖∫ τ in (0 : ℝ)..1, nemytskii hs (deriv g) (u + τ • (v - u))‖ ≤ B := by
    have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) 1, ‖nemytskii hs (deriv g) (u + τ • (v - u))‖ ≤ B := by
      intro τ hτ
      have hτ01 : τ ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at hτ
        exact ⟨hτ.1.le, hτ.2⟩
      have hseg : u + τ • (v - u) = (1 - τ) • u + τ • v := by
        rw [smul_sub, sub_smul, one_smul]
        abel
      have hnorm : ‖u + τ • (v - u)‖ ≤ R := by
        rw [hseg]
        calc
          ‖(1 - τ) • u + τ • v‖ ≤ ‖(1 - τ) • u‖ + ‖τ • v‖ := norm_add_le _ _
          _ = |1 - τ| * ‖u‖ + |τ| * ‖v‖ := by simp [norm_smul]
          _ = (1 - τ) * ‖u‖ + τ * ‖v‖ := by
              rw [abs_of_nonneg (sub_nonneg.2 hτ01.2), abs_of_nonneg hτ01.1]
          _ ≤ (1 - τ) * R + τ * R := by
              gcongr
              · exact sub_nonneg.2 hτ01.2
              · exact hτ01.1
          _ = R := by ring
      exact hB _ hnorm
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc
    ‖mul hs (∫ τ in (0 : ℝ)..1, nemytskii hs (deriv g) (u + τ • (v - u))) (v - u)‖
      ≤ ‖mul hs‖ * ‖∫ τ in (0 : ℝ)..1, nemytskii hs (deriv g) (u + τ • (v - u))‖ * ‖v - u‖ :=
        (mul hs).le_opNorm₂ _ _
    _ ≤ ‖mul hs‖ * B * ‖v - u‖ := by gcongr

/-- Local Lipschitz continuity of `nemytskii hs g` on any closed ball `Metric.closedBall u₀ R`
when `s ≥ 2` and `g ∈ C^{⌈s⌉₊ + 1}(ℝ, ℝ)`. -/
theorem exists_lipschitzOnWith_nemytskii_closedBall (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g) (u₀ : CircleRealSobolev s) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (nemytskii (show 1 / 2 < s by linarith) g)
      (Metric.closedBall u₀ R) := by
  obtain ⟨C, hC0, hC⟩ := nemytskii_sub_norm_le_of_le hs2 hg (‖u₀‖ + max R 0)
  have hmem_norm : ∀ {w : CircleRealSobolev s},
      w ∈ Metric.closedBall u₀ R → ‖w‖ ≤ ‖u₀‖ + max R 0 := fun {w} hw ↦
    calc ‖w‖ = ‖(w - u₀) + u₀‖ := by abel_nf
      _ ≤ ‖w - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ R + ‖u₀‖ := by gcongr; simpa [dist_eq_norm] using hw
      _ ≤ max R 0 + ‖u₀‖ := by gcongr; exact le_max_left _ _
      _ = ‖u₀‖ + max R 0 := add_comm _ _
  refine ⟨C.toNNReal, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro v hv u hu
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC0]
  exact hC u v (hmem_norm hu) (hmem_norm hv)

/-! ### First Fréchet derivative, `C^n`, and `C^∞` regularity -/

/-- The first Fréchet derivative of `nemytskii hs g` at `u : CircleRealSobolev s`, given by the
multiplication operator `v ↦ mul hs (nemytskii hs (deriv g) u) v`. -/
@[expose]
def nemytskiiFDeriv (hs : 1 / 2 < s) (g : ℝ → ℝ) (u : CircleRealSobolev s) :
    CircleRealSobolev s →L[ℝ] CircleRealSobolev s :=
  mul hs (nemytskii hs (deriv g) u)

@[simp]
theorem nemytskiiFDeriv_apply (hs : 1 / 2 < s) (g : ℝ → ℝ) (u v : CircleRealSobolev s) :
    nemytskiiFDeriv hs g u v = mul hs (nemytskii hs (deriv g) u) v :=
  rfl

/-- **First Fréchet differentiability of `nemytskii`**: for `s ≥ 2` and `g ∈ C^{⌈s⌉₊ + 1}(ℝ, ℝ)`,
`nemytskii hs g` is Fréchet differentiable at every `u : CircleRealSobolev s` with derivative
`nemytskiiFDeriv hs g u = mul hs (nemytskii hs (deriv g) u)`. -/
theorem hasFDerivAt_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g) (u : CircleRealSobolev s) :
    HasFDerivAt (nemytskii (show 1 / 2 < s by linarith) g)
      (nemytskiiFDeriv (show 1 / 2 < s by linarith) g u) u := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hdg : ContDiff ℝ ⌈s⌉₊ (deriv g) := contDiff_deriv_of_nat_add_one hg
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let ε : ℝ := c / (‖mul hs‖ + 1)
  have hε : 0 < ε := div_pos hc (by positivity)
  obtain ⟨δ, hδ, hδ_spec⟩ :=
    Metric.continuousAt_iff.1 (continuous_nemytskii hs2 hdg).continuousAt ε hε
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hsub : nemytskii hs g (u + h) - nemytskii hs g u - nemytskiiFDeriv hs g u h =
      mul hs (∫ τ in (0 : ℝ)..1,
        nemytskii hs (deriv g) (u + τ • h) - nemytskii hs (deriv g) u) h := by
    have hftc := nemytskii_sub_eq_mul_integral hs2 hg u (u + h)
    rw [add_sub_cancel_left] at hftc
    have hcont : Continuous fun τ : ℝ ↦ nemytskii hs (deriv g) (u + τ • h) :=
      continuous_nemytskii_line hs2 hdg u h
    have hint_sub : (∫ τ in (0 : ℝ)..1, nemytskii hs (deriv g) (u + τ • h)) -
          nemytskii hs (deriv g) u =
        ∫ τ in (0 : ℝ)..1, nemytskii hs (deriv g) (u + τ • h) - nemytskii hs (deriv g) u := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hftc, nemytskiiFDeriv_apply, ← sub_apply, ← map_sub, hint_sub]
  have hint_norm :
      ‖∫ τ in (0 : ℝ)..1, nemytskii hs (deriv g) (u + τ • h) - nemytskii hs (deriv g) u‖ ≤ ε := by
    have hbd : ∀ τ ∈ Set.uIoc (0 : ℝ) 1,
        ‖nemytskii hs (deriv g) (u + τ • h) - nemytskii hs (deriv g) u‖ ≤ ε := by
      intro τ hτ
      rw [Set.uIoc_of_le zero_le_one] at hτ
      have hdist : dist (u + τ • h) u < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1.le]
        calc
          τ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg h)
          _ = ‖h‖ := _root_.one_mul _
          _ < δ := hh
      rw [← dist_eq_norm]
      exact (hδ_spec hdist).le
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [hsub]
  calc
    ‖mul hs (∫ τ in (0 : ℝ)..1,
        nemytskii hs (deriv g) (u + τ • h) - nemytskii hs (deriv g) u) h‖
      ≤ ‖mul hs‖ * ‖∫ τ in (0 : ℝ)..1,
          nemytskii hs (deriv g) (u + τ • h) - nemytskii hs (deriv g) u‖ * ‖h‖ :=
        (mul hs).le_opNorm₂ _ _
    _ ≤ ‖mul hs‖ * ε * ‖h‖ := by gcongr
    _ ≤ c * ‖h‖ := by
        have hmul : ‖mul hs‖ * ε ≤ c := by
          dsimp only [ε]
          rw [mul_div_assoc', div_le_iff₀ (by positivity), _root_.mul_comm ‖mul hs‖ c]
          exact mul_le_mul_of_nonneg_left (by linarith) hc.le
        exact mul_le_mul_of_nonneg_right hmul (norm_nonneg h)

/-- Differentiability of `nemytskii hs g` at every point for `s ≥ 2` and
`g ∈ C^{⌈s⌉₊ + 1}(ℝ, ℝ)`. -/
theorem differentiableAt_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g) (u : CircleRealSobolev s) :
    DifferentiableAt ℝ (nemytskii (show 1 / 2 < s by linarith) g) u :=
  (hasFDerivAt_nemytskii hs2 hg u).differentiableAt

/-- Explicit formula for `fderiv ℝ (nemytskii hs g) u` when `s ≥ 2` and `g ∈ C^{⌈s⌉₊ + 1}(ℝ, ℝ)`. -/
theorem fderiv_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g) (u : CircleRealSobolev s) :
    fderiv ℝ (nemytskii (show 1 / 2 < s by linarith) g) u =
      nemytskiiFDeriv (show 1 / 2 < s by linarith) g u :=
  (hasFDerivAt_nemytskii hs2 hg u).fderiv

/-- Directional scalar derivative along an affine line `τ ↦ u + τ • h` in `CircleRealSobolev s`. -/
theorem hasDerivAt_nemytskii_add_smul (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g) (u h : CircleRealSobolev s) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ nemytskii (show 1 / 2 < s by linarith) g (u + t • h))
      (mul (show 1 / 2 < s by linarith)
        (nemytskii (show 1 / 2 < s by linarith) (deriv g) (u + τ • h)) h) τ := by
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • h) h τ := by
    simpa using ((hasDerivAt_id τ).smul_const h).const_add u
  exact (hasFDerivAt_nemytskii hs2 hg (u + τ • h)).comp_hasDerivAt τ hline

/-- **Higher Fréchet regularity of `nemytskii`**: for `s ≥ 2`, `n : ℕ`, and
`g ∈ C^{⌈s⌉₊ + n}(ℝ, ℝ)`, the Nemytskii map `nemytskii hs g` is `ContDiff ℝ n` on
`CircleRealSobolev s`. -/
theorem contDiff_nemytskii (hs2 : 2 ≤ s) :
    ∀ (n : ℕ) {g : ℝ → ℝ}, ContDiff ℝ (⌈s⌉₊ + n : ℕ) g →
      ContDiff ℝ n (nemytskii (show 1 / 2 < s by linarith) g)
  | 0, _, hg => contDiff_zero.2 (continuous_nemytskii hs2 (by simpa using hg))
  | n + 1, g, hg => by
    have hs : (1 / 2 : ℝ) < s := by linarith
    have hg1 : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g :=
      hg.of_le (by exact_mod_cast Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) ⌈s⌉₊)
    have hdg : ContDiff ℝ (⌈s⌉₊ + n : ℕ) (deriv g) :=
      contDiff_deriv_of_nat_add_one (n := ⌈s⌉₊ + n) hg
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨nemytskiiFDeriv hs g, ?_, fun u ↦ hasFDerivAt_nemytskii hs2 hg1 u⟩
    change ContDiff ℝ n (fun u ↦ (mul hs) (nemytskii hs (deriv g) u))
    exact (mul hs).contDiff.comp (contDiff_nemytskii hs2 n hdg)

/-- Smoothness (`C^∞`) of `nemytskii` on `CircleRealSobolev s` (`s ≥ 2`) for `g ∈ C^∞(ℝ, ℝ)`. -/
theorem contDiff_top_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (nemytskii (show 1 / 2 < s by linarith) g) :=
  contDiff_infty.2 fun n ↦ contDiff_nemytskii hs2 n (contDiff_infty.1 hg _)

/-! ### Second Fréchet derivative and local Lipschitz bounds for `fderiv` and `D²` -/

/-- The second Fréchet derivative bilinear map of `nemytskii hs g` at `u : CircleRealSobolev s`,
sending `(v, w)` to `mul hs (mul hs (nemytskii hs (deriv (deriv g)) u) v) w`. -/
@[expose]
def nemytskiiSecondDeriv (hs : 1 / 2 < s) (g : ℝ → ℝ) (u : CircleRealSobolev s) :
    CircleRealSobolev s →L[ℝ] CircleRealSobolev s →L[ℝ] CircleRealSobolev s :=
  (mul hs).comp (mul hs (nemytskii hs (deriv (deriv g)) u))

@[simp]
theorem nemytskiiSecondDeriv_apply (hs : 1 / 2 < s) (g : ℝ → ℝ)
    (u v w : CircleRealSobolev s) :
    nemytskiiSecondDeriv hs g u v w =
      mul hs (mul hs (nemytskii hs (deriv (deriv g)) u) v) w :=
  rfl

/-- **Second Fréchet differentiability of `nemytskii`**: for `s ≥ 2` and `g ∈ C^{⌈s⌉₊ + 2}(ℝ, ℝ)`,
the first Fréchet derivative `fderiv ℝ (nemytskii hs g)` is Fréchet differentiable at `u` with
derivative `nemytskiiSecondDeriv hs g u`. -/
theorem hasFDerivAt_fderiv_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g) (u : CircleRealSobolev s) :
    HasFDerivAt (fderiv ℝ (nemytskii (show 1 / 2 < s by linarith) g))
      (nemytskiiSecondDeriv (show 1 / 2 < s by linarith) g u) u := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hg1 : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g :=
    hg.of_le (by exact_mod_cast Nat.add_le_add_left (by norm_num : 1 ≤ 2) ⌈s⌉₊)
  have hdg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) (deriv g) :=
    contDiff_deriv_of_nat_add_one (n := ⌈s⌉₊ + 1) hg
  have hfeq : fderiv ℝ (nemytskii hs g) = fun v ↦ (mul hs) (nemytskii hs (deriv g) v) := by
    funext v
    exact fderiv_nemytskii hs2 hg1 v
  rw [hfeq]
  exact (mul hs).hasFDerivAt.comp u (hasFDerivAt_nemytskii hs2 hdg u)

/-- Explicit formula for the second Fréchet derivative `fderiv ℝ (fderiv ℝ (nemytskii hs g)) u`. -/
theorem fderiv_fderiv_nemytskii (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g) (u : CircleRealSobolev s) :
    fderiv ℝ (fderiv ℝ (nemytskii (show 1 / 2 < s by linarith) g)) u =
      nemytskiiSecondDeriv (show 1 / 2 < s by linarith) g u :=
  (hasFDerivAt_fderiv_nemytskii hs2 hg u).fderiv

/-- Local Lipschitz continuity of `fderiv ℝ (nemytskii hs g)` on closed balls for `s ≥ 2` and
`g ∈ C^{⌈s⌉₊ + 2}(ℝ, ℝ)`. -/
theorem exists_lipschitzOnWith_fderiv_nemytskii_closedBall (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g) (u₀ : CircleRealSobolev s) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (nemytskii (show 1 / 2 < s by linarith) g))
      (Metric.closedBall u₀ R) := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hg1 : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) g :=
    hg.of_le (by exact_mod_cast Nat.add_le_add_left (by norm_num : 1 ≤ 2) ⌈s⌉₊)
  have hdg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) (deriv g) :=
    contDiff_deriv_of_nat_add_one (n := ⌈s⌉₊ + 1) hg
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_nemytskii_closedBall hs2 hdg u₀ R
  have hfeq : fderiv ℝ (nemytskii hs g) = fun v ↦ (mul hs) (nemytskii hs (deriv g) v) := by
    funext v
    exact fderiv_nemytskii hs2 hg1 v
  rw [hfeq]
  exact ⟨_, (mul hs).lipschitzWith.comp_lipschitzOnWith hK⟩

/-- Local Lipschitz continuity of the second Fréchet derivative
`fderiv ℝ (fderiv ℝ (nemytskii hs g))` on closed balls for `s ≥ 2` and `g ∈ C^{⌈s⌉₊ + 3}(ℝ, ℝ)`. -/
theorem exists_lipschitzOnWith_fderiv_fderiv_nemytskii_closedBall (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⌈s⌉₊ + 3 : ℕ) g) (u₀ : CircleRealSobolev s) (R : ℝ) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (fderiv ℝ (fderiv ℝ (nemytskii (show 1 / 2 < s by linarith) g)))
        (Metric.closedBall u₀ R) := by
  have hs : (1 / 2 : ℝ) < s := by linarith
  have hg2 : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) g :=
    hg.of_le (by exact_mod_cast Nat.add_le_add_left (by norm_num : 2 ≤ 3) ⌈s⌉₊)
  have hdg : ContDiff ℝ (⌈s⌉₊ + 2 : ℕ) (deriv g) :=
    contDiff_deriv_of_nat_add_one (n := ⌈s⌉₊ + 2) hg
  have hddg : ContDiff ℝ (⌈s⌉₊ + 1 : ℕ) (deriv (deriv g)) :=
    contDiff_deriv_of_nat_add_one (n := ⌈s⌉₊ + 1) hdg
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_nemytskii_closedBall hs2 hddg u₀ R
  refine ⟨‖mul hs‖₊ * ‖mul hs‖₊ * K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro v hv u hu
  rw [fderiv_fderiv_nemytskii hs2 hg2 v, fderiv_fderiv_nemytskii hs2 hg2 u,
    dist_eq_norm, dist_eq_norm]
  have hsub : nemytskiiSecondDeriv hs g v - nemytskiiSecondDeriv hs g u =
      (mul hs).comp (mul hs (nemytskii hs (deriv (deriv g)) v -
        nemytskii hs (deriv (deriv g)) u)) := by
    ext x y
    simp [nemytskiiSecondDeriv, map_sub]
  rw [hsub]
  have hKuv : ‖nemytskii hs (deriv (deriv g)) v - nemytskii hs (deriv (deriv g)) u‖ ≤
      (K : ℝ) * ‖v - u‖ := by
    simpa [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.1 hK v hv u hu
  have h1 : ‖(mul hs).comp
        (mul hs (nemytskii hs (deriv (deriv g)) v - nemytskii hs (deriv (deriv g)) u))‖ ≤
      ‖mul hs‖ * ‖mul hs (nemytskii hs (deriv (deriv g)) v -
        nemytskii hs (deriv (deriv g)) u)‖ :=
    (mul hs).opNorm_comp_le _
  have h2 : ‖mul hs (nemytskii hs (deriv (deriv g)) v - nemytskii hs (deriv (deriv g)) u)‖ ≤
      ‖mul hs‖ * ‖nemytskii hs (deriv (deriv g)) v - nemytskii hs (deriv (deriv g)) u‖ :=
    (mul hs).le_opNorm _
  have hmul_nn : 0 ≤ ‖mul hs‖ := (mul hs).opNorm_nonneg
  calc
    ‖(mul hs).comp
        (mul hs (nemytskii hs (deriv (deriv g)) v - nemytskii hs (deriv (deriv g)) u))‖
      ≤ ‖mul hs‖ * (‖mul hs‖ * ((K : ℝ) * ‖v - u‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hKuv hmul_nn))
          hmul_nn)
    _ = ((‖mul hs‖₊ * ‖mul hs‖₊ * K : ℝ≥0) : ℝ) * ‖v - u‖ := by
        push_cast [coe_nnNorm]
        ring

/-! ### Convenience wrappers for `ContDiff ℝ ∞ g` -/

/-- Local Lipschitz continuity of `nemytskii hs g` on closed balls for `s ≥ 2` and
`g ∈ C^∞(ℝ, ℝ)`. -/
theorem exists_lipschitzOnWith_nemytskii_closedBall_of_contDiff_top (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (u₀ : CircleRealSobolev s) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (nemytskii (show 1 / 2 < s by linarith) g)
      (Metric.closedBall u₀ R) :=
  exists_lipschitzOnWith_nemytskii_closedBall hs2 (contDiff_infty.1 hg _) u₀ R

/-- First Fréchet differentiability of `nemytskii hs g` for `s ≥ 2` and `g ∈ C^∞(ℝ, ℝ)`. -/
theorem hasFDerivAt_nemytskii_of_contDiff_top (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (u : CircleRealSobolev s) :
    HasFDerivAt (nemytskii (show 1 / 2 < s by linarith) g)
      (nemytskiiFDeriv (show 1 / 2 < s by linarith) g u) u :=
  hasFDerivAt_nemytskii hs2 (contDiff_infty.1 hg _) u

/-- First Fréchet derivative formula for `nemytskii hs g` when `s ≥ 2` and `g ∈ C^∞(ℝ, ℝ)`. -/
theorem fderiv_nemytskii_of_contDiff_top (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (u : CircleRealSobolev s) :
    fderiv ℝ (nemytskii (show 1 / 2 < s by linarith) g) u =
      nemytskiiFDeriv (show 1 / 2 < s by linarith) g u :=
  fderiv_nemytskii hs2 (contDiff_infty.1 hg _) u

/-- Second Fréchet differentiability of `nemytskii hs g` for `s ≥ 2` and `g ∈ C^∞(ℝ, ℝ)`. -/
theorem hasFDerivAt_fderiv_nemytskii_of_contDiff_top (hs2 : 2 ≤ s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (u : CircleRealSobolev s) :
    HasFDerivAt (fderiv ℝ (nemytskii (show 1 / 2 < s by linarith) g))
      (nemytskiiSecondDeriv (show 1 / 2 < s by linarith) g u) u :=
  hasFDerivAt_fderiv_nemytskii hs2 (contDiff_infty.1 hg _) u

/-- Local Lipschitz continuity of `fderiv ℝ (nemytskii hs g)` on closed balls for `s ≥ 2` and
`g ∈ C^∞(ℝ, ℝ)`. -/
theorem exists_lipschitzOnWith_fderiv_nemytskii_closedBall_of_contDiff_top (hs2 : 2 ≤ s)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (u₀ : CircleRealSobolev s) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℝ (nemytskii (show 1 / 2 < s by linarith) g))
      (Metric.closedBall u₀ R) :=
  exists_lipschitzOnWith_fderiv_nemytskii_closedBall hs2 (contDiff_infty.1 hg _) u₀ R

/-- Local Lipschitz continuity of `fderiv ℝ (fderiv ℝ (nemytskii hs g))` on closed balls for
`s ≥ 2` and `g ∈ C^∞(ℝ, ℝ)`. -/
theorem exists_lipschitzOnWith_fderiv_fderiv_nemytskii_closedBall_of_contDiff_top (hs2 : 2 ≤ s)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (u₀ : CircleRealSobolev s) (R : ℝ) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (fderiv ℝ (fderiv ℝ (nemytskii (show 1 / 2 < s by linarith) g)))
        (Metric.closedBall u₀ R) :=
  exists_lipschitzOnWith_fderiv_fderiv_nemytskii_closedBall hs2 (contDiff_infty.1 hg _) u₀ R

end Sobolev.CircleRealSobolev
