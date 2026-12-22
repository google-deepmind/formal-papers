module

public import PaperLib.Analysis.PDE.HirotaBilinear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hirota Bilinear Identities and Soliton Potentials for KdV and MKdV Equations

This module develops the bilinear differential identities and explicit soliton solutions of the
Korteweg-de Vries (KdV) and modified Korteweg-de Vries (MKdV) equations on top of
`Hirota.hirotaD2` under standard Lean axioms:

1. The Cole-Hopf / logarithmic potential `Hirota.kdvLogPotential` (`-2 ∂_s² log F`) and the exact
   KdV bilinear differential identity relating `κ_t - κ_{sss} + 6 κ κ_s` to
   `∂_s ((D_s⁴ - D_s D_t){F · F} / F²)`.
2. The arctangent-ratio potential `Hirota.mkdvRatioPotential` (`(p_s r - p r_s) / (p² + r²)`) and
   the exact MKdV bilinear differential identity showing that `(D_s³ - D_t){p · r} = 0` and
   `D_s²{p · p} + D_s²{r · r} = 0` imply `κ_t - κ_{sss} - 24 κ² κ_s = 0`.
3. Concrete positive one-soliton solutions for both KdV and MKdV, alongside a negative
   non-solution witness.

## Main declarations

* `Hirota.kdvLogPotential`, `Hirota.kdvLogPotential_def`, `Hirota.kdvLogPotential_apply`,
  `Hirota.kdvLogPotential_eq`, `Hirota.kdv_bilinear_identity`, `Hirota.kdv_eq_of_hirotaBilinear`
* `Hirota.mkdvRatioPotential`, `Hirota.mkdvRatioPotential_def`,
  `Hirota.mkdvRatioPotential_apply`, `Hirota.mkdv_bilinear_ratio_identity`,
  `Hirota.mkdv_eq_of_hirotaBilinear`
* `Hirota.kdvOneSolitonTau`, `Hirota.kdvOneSolitonTau_def`, `Hirota.kdvOneSolitonTau_apply`,
  `Hirota.kdvOneSolitonTau_pos`, `Hirota.hirotaBilinear_kdvOneSolitonTau`,
  `Hirota.kdv_kdvOneSolitonTau`, `Hirota.mkdvOneSolitonP`, `Hirota.mkdvOneSolitonP_def`,
  `Hirota.mkdvOneSolitonP_apply`, `Hirota.hirotaBilinear_mkdvOneSoliton`,
  `Hirota.mkdv_mkdvOneSoliton`, `Hirota.not_hirotaBilinear_quad_kdv`

## References

* Metin Gürses, Asli Pekcan, *Moving null curves and integrability*, arXiv:2401.12841 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Hirota

open scoped Topology ContDiff

private lemma natCast_ne_infty_sol (k : ℕ) : (k : ℕ∞ω) ≠ ∞ :=
  fun h ↦ ENat.natCast_ne_top k (WithTop.coe_inj.mp h)

private lemma contDiffAt_deriv {f : ℝ → ℝ} {n : ℕ} {s : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f s) : ContDiffAt ℝ n (deriv f) s := by
  have hfd : ContDiffAt ℝ n (fderiv ℝ f) s := hf.fderiv_right (by push_cast; exact le_rfl)
  simpa only [fderiv_apply_one_eq_deriv] using hfd.clm_apply (contDiffAt_const (c := (1 : ℝ)))

private lemma contDiffAt_iteratedDeriv {f : ℝ → ℝ} {n k : ℕ} {s : ℝ}
    (hf : ContDiffAt ℝ (n + k : ℕ) f s) : ContDiffAt ℝ n (iteratedDeriv k f) s := by
  induction k generalizing n with
  | zero => simpa only [add_zero, iteratedDeriv_zero] using hf
  | succ k ih =>
    have hk : ContDiffAt ℝ (n + 1 + k : ℕ) f s := by
      have h : n + 1 + k = n + (k + 1) := by omega
      rwa [h]
    simpa only [iteratedDeriv_succ] using contDiffAt_deriv (ih hk)

private lemma hasDerivAt_iteratedDeriv {f : ℝ → ℝ} {k : ℕ} {n : ℕ∞ω} {s : ℝ}
    (hf : ContDiffAt ℝ n f s) (hkn : ((k + 1 : ℕ) : ℕ∞ω) ≤ n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f s) s := by
  have h1k : ((1 + k : ℕ) : ℕ∞ω) ≤ n := by
    have hcast : (1 + k : ℕ) = k + 1 := by omega
    rwa [hcast]
  have hcd : ContDiffAt ℝ 1 (iteratedDeriv k f) s :=
    contDiffAt_iteratedDeriv (n := 1) (k := k) (hf.of_le (by exact_mod_cast h1k))
  rw [iteratedDeriv_succ]
  exact (hcd.differentiableAt one_ne_zero).hasDerivAt

/-! ### 1. Korteweg-de Vries Bilinear Differential Identity -/

section KdVBilinear

/-- The KdV Cole-Hopf / logarithmic potential $\kappa(s, t) = -2 \partial_s^2 \ln F(s, t)$. -/
noncomputable def kdvLogPotential (F : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  -2 * iteratedDeriv 2 (fun u ↦ Real.log (F u t)) s

/-- Unapplied definitional equality for `Hirota.kdvLogPotential`. -/
theorem kdvLogPotential_def (F : ℝ → ℝ → ℝ) :
    kdvLogPotential F = fun s t ↦ -2 * iteratedDeriv 2 (fun u ↦ Real.log (F u t)) s := by
  rfl

/-- Pointwise evaluation of `Hirota.kdvLogPotential`. -/
@[simp, grind =]
theorem kdvLogPotential_apply (F : ℝ → ℝ → ℝ) (s t : ℝ) :
    kdvLogPotential F s t = -2 * iteratedDeriv 2 (fun u ↦ Real.log (F u t)) s := by
  rfl

private lemma iteratedDeriv_two_log_comp {f : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) (hf0 : f s ≠ 0) :
    iteratedDeriv 2 (fun u ↦ Real.log (f u)) s =
      (f s * iteratedDeriv 2 f s - deriv f s ^ 2) / f s ^ 2 := by
  have hne : ∀ᶠ u in 𝓝 s, f u ≠ 0 := hf.continuousAt.eventually_ne hf0
  have hdiff : ∀ᶠ u in 𝓝 s, DifferentiableAt ℝ f u :=
    ((hf.of_le one_le_two).eventually (natCast_ne_infty_sol 1)).mono fun u hu ↦
      hu.differentiableAt one_ne_zero
  have hev : deriv (fun u ↦ Real.log (f u)) =ᶠ[𝓝 s] fun u ↦ deriv f u / f u := by
    filter_upwards [hne, hdiff] with u hu hdu
    rw [(hdu.hasDerivAt.log hu).deriv, div_eq_mul_inv]
  have hf1 : HasDerivAt f (deriv f s) s := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hf (k := 1) (by norm_num)
  have hd := (hf2.fun_div hf1 hf0).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd]
  ring

/-- Explicit quotient formula for `Hirota.kdvLogPotential` when $F(\cdot, t)$ is $C^2$ at $s$
and $F(s, t) \neq 0$:
$\kappa(s, t) = -2 (F F_{ss} - F_s^2) / F^2$. -/
theorem kdvLogPotential_eq {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun u ↦ F u t) s) (hF0 : F s t ≠ 0) :
    kdvLogPotential F s t =
      -2 * (F s t * iteratedDeriv 2 (fun u ↦ F u t) s -
        deriv (fun u ↦ F u t) s ^ 2) / F s t ^ 2 := by
  rw [kdvLogPotential_apply, iteratedDeriv_two_log_comp hF hF0]
  ring

private lemma kdv_space_identity {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 5 f s) (hf0 : f s ≠ 0) :
    -iteratedDeriv 3 (fun u ↦ -2 * iteratedDeriv 2 (fun y ↦ Real.log (f y)) u) s +
        6 * (-2 * iteratedDeriv 2 (fun y ↦ Real.log (f y)) s) *
          deriv (fun u ↦ -2 * iteratedDeriv 2 (fun y ↦ Real.log (f y)) u) s =
      deriv (fun u ↦ hirotaD1 4 f f u / f u ^ 2) s := by
  let w : ℝ → ℝ := fun u ↦ deriv f u / f u
  have hw_cd : ContDiffAt ℝ 4 w s :=
    (contDiffAt_deriv (n := 4) hf).div (hf.of_le (by norm_num)) hf0
  have hne : ∀ᶠ u in 𝓝 s, f u ≠ 0 := hf.continuousAt.eventually_ne hf0
  have hf_ev : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 5 f u := hf.eventually (natCast_ne_infty_sol 5)
  have hw_ev : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 4 w u := hw_cd.eventually (natCast_ne_infty_sol 4)
  have hlog_ev : (fun u ↦ iteratedDeriv 2 (fun y ↦ Real.log (f y)) u) =ᶠ[𝓝 s]
      fun u ↦ deriv w u := by
    filter_upwards [hne, hf_ev] with u hu hfu
    rw [iteratedDeriv_two_log_comp (hfu.of_le (by norm_num)) hu]
    have hf1 : HasDerivAt f (deriv f u) u := (hfu.differentiableAt (by norm_num)).hasDerivAt
    have hf2 : HasDerivAt (deriv f) (iteratedDeriv 2 f u) u := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hfu (k := 1) (by norm_num)
    have hd := (hf2.fun_div hf1 hu).deriv
    change _ = deriv (fun y ↦ deriv f y / f y) u
    rw [hd]
    ring
  have hu0_ev : (fun u ↦ -2 * iteratedDeriv 2 (fun y ↦ Real.log (f y)) u) =ᶠ[𝓝 s]
      fun u ↦ -2 * deriv w u := hlog_ev.mono fun u hu ↦ by simp only [hu]
  have hu0_s : -2 * iteratedDeriv 2 (fun y ↦ Real.log (f y)) s = -2 * deriv w s :=
    congrArg (-2 * ·) hlog_ev.self_of_nhds
  have hdu0_s : deriv (fun u ↦ -2 * iteratedDeriv 2 (fun y ↦ Real.log (f y)) u) s =
      -2 * iteratedDeriv 2 w s := by
    rw [hu0_ev.deriv_eq, deriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_one]
  have hd3u0_s :
      iteratedDeriv 3 (fun u ↦ -2 * iteratedDeriv 2 (fun y ↦ Real.log (f y)) u) s =
        -2 * iteratedDeriv 4 w s := by
    rw [hu0_ev.iteratedDeriv_eq, iteratedDeriv_const_mul_field (-2 : ℝ) (deriv w),
      ← iteratedDeriv_succ' (n := 3)]
  have hf1_ev : (fun u ↦ deriv f u) =ᶠ[𝓝 s] fun u ↦ w u * f u := by
    filter_upwards [hne] with u hu
    dsimp only [w]
    field_simp
  have hf2_ev : (fun u ↦ iteratedDeriv 2 f u) =ᶠ[𝓝 s] fun u ↦ (deriv w u + w u ^ 2) * f u := by
    filter_upwards [hf1_ev.eventually_nhds, hf_ev, hw_ev] with u heq hfu hwu
    have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f u) u := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hfu (k := 1) (by norm_num)
    have hd_wf : HasDerivAt (fun y ↦ w y * f y) (deriv w u * f u + w u * deriv f u) u :=
      (hwu.differentiableAt (by norm_num)).hasDerivAt.fun_mul
        (hfu.differentiableAt (by norm_num)).hasDerivAt
    have hsame := (hd1.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)).unique hd_wf
    rw [heq.self_of_nhds] at hsame
    linear_combination hsame
  have hf3_ev : (fun u ↦ iteratedDeriv 3 f u) =ᶠ[𝓝 s]
      fun u ↦ (iteratedDeriv 2 w u + 3 * w u * deriv w u + w u ^ 3) * f u := by
    filter_upwards [hf2_ev.eventually_nhds, hf_ev, hw_ev, hf1_ev] with u heq hfu hwu hf1u
    have hd2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f u) u :=
      hasDerivAt_iteratedDeriv hfu (k := 2) (by norm_num)
    have hw1 : HasDerivAt w (deriv w u) u := (hwu.differentiableAt (by norm_num)).hasDerivAt
    have hw2 : HasDerivAt (deriv w) (iteratedDeriv 2 w u) u := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hwu (k := 1) (by norm_num)
    have hf1 : HasDerivAt f (deriv f u) u := (hfu.differentiableAt (by norm_num)).hasDerivAt
    have hd_rhs : HasDerivAt (fun y ↦ (deriv w y + w y ^ 2) * f y)
        ((iteratedDeriv 2 w u + 2 * w u ^ 1 * deriv w u) * f u +
          (deriv w u + w u ^ 2) * deriv f u) u := (hw2.fun_add (hw1.fun_pow 2)).fun_mul hf1
    have hsame := (hd2.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)).unique hd_rhs
    rw [hf1u] at hsame
    linear_combination hsame
  have hf4_ev : (fun u ↦ iteratedDeriv 4 f u) =ᶠ[𝓝 s]
      fun u ↦ (iteratedDeriv 3 w u + 4 * w u * iteratedDeriv 2 w u +
        3 * deriv w u ^ 2 + 6 * w u ^ 2 * deriv w u + w u ^ 4) * f u := by
    filter_upwards [hf3_ev.eventually_nhds, hf_ev, hw_ev, hf1_ev] with u heq hfu hwu hf1u
    have hd3 : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f u) u :=
      hasDerivAt_iteratedDeriv hfu (k := 3) (by norm_num)
    have hw1 : HasDerivAt w (deriv w u) u := (hwu.differentiableAt (by norm_num)).hasDerivAt
    have hw2 : HasDerivAt (deriv w) (iteratedDeriv 2 w u) u := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hwu (k := 1) (by norm_num)
    have hw3 : HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w u) u :=
      hasDerivAt_iteratedDeriv hwu (k := 2) (by norm_num)
    have hf1 : HasDerivAt f (deriv f u) u := (hfu.differentiableAt (by norm_num)).hasDerivAt
    have hd_rhs :
        HasDerivAt (fun y ↦ (iteratedDeriv 2 w y + 3 * w y * deriv w y + w y ^ 3) * f y)
          ((iteratedDeriv 3 w u + (3 * deriv w u * deriv w u + 3 * w u * iteratedDeriv 2 w u) +
            3 * w u ^ 2 * deriv w u) * f u +
            (iteratedDeriv 2 w u + 3 * w u * deriv w u + w u ^ 3) * deriv f u) u :=
      ((hw3.fun_add ((hw1.const_mul 3).fun_mul hw2)).fun_add (hw1.fun_pow 3)).fun_mul hf1
    have hsame := (hd3.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)).unique hd_rhs
    rw [hf1u] at hsame
    linear_combination hsame
  have hhirota_ev : (fun u ↦ hirotaD1 4 f f u / f u ^ 2) =ᶠ[𝓝 s]
      fun u ↦ 2 * (iteratedDeriv 3 w u + 6 * deriv w u ^ 2) := by
    filter_upwards [hne, hf1_ev, hf2_ev, hf3_ev, hf4_ev] with u hu hf1u hf2u hf3u hf4u
    rw [hirotaD1_four, hf1u, hf2u, hf3u, hf4u]
    field_simp
    ring
  have hw2 : HasDerivAt (deriv w) (iteratedDeriv 2 w s) s := by
    simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hw_cd (k := 1) (by norm_num)
  have hw4 : HasDerivAt (iteratedDeriv 3 w) (iteratedDeriv 4 w s) s :=
    hasDerivAt_iteratedDeriv hw_cd (k := 3) (by norm_num)
  have hd_phi : HasDerivAt (fun u ↦ 2 * (iteratedDeriv 3 w u + 6 * deriv w u ^ 2))
      (2 * (iteratedDeriv 4 w s + 6 * (2 * deriv w s ^ 1 * iteratedDeriv 2 w s))) s :=
    (hw4.fun_add ((hw2.fun_pow 2).const_mul 6)).const_mul 2
  rw [hd3u0_s, hu0_s, hdu0_s, hhirota_ev.deriv_eq, hd_phi.deriv]
  ring

private lemma kdv_time_identity {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 5 (Function.uncurry F) (s, t)) (hF0 : F s t ≠ 0) :
    deriv (fun r ↦ kdvLogPotential F s r) t =
      -deriv (fun u ↦ hirotaD2 1 1 F F u t / F u t ^ 2) s := by
  have hne_st : ∀ᶠ p in 𝓝 (s, t), F p.1 p.2 ≠ 0 := hF.continuousAt.eventually_ne hF0
  have hcd_st : ∀ᶠ p in 𝓝 (s, t), ContDiffAt ℝ 5 (Function.uncurry F) p :=
    hF.eventually (natCast_ne_infty_sol 5)
  have hev_r : (fun r ↦ kdvLogPotential F s r) =ᶠ[𝓝 t]
      fun r ↦ -2 * (F s r * partialST 2 0 F s r - partialST 1 0 F s r ^ 2) / F s r ^ 2 := by
    have hcont : ContinuousAt (fun r : ℝ ↦ (s, r)) t := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually (hne_st.and hcd_st)] with r ⟨hr0, hrcd⟩
    have hslice : ContDiffAt ℝ 2 (fun u ↦ F u r) s :=
      (hrcd.of_le (by norm_num)).comp s
        ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
    rw [kdvLogPotential_eq hslice hr0, partialST_zero_right, partialST_one_zero]
  have hdF : HasDerivAt (fun r ↦ F s r) (partialST 0 1 F s t) t := by
    simpa only [partialST_zero_zero] using
      hasDerivAt_partialST_snd (m := 0) (n := 0) (hF.of_le (by norm_num))
  have hdF1 : HasDerivAt (fun r ↦ partialST 1 0 F s r) (partialST 1 1 F s t) t :=
    hasDerivAt_partialST_snd (m := 1) (n := 0) (hF.of_le (by norm_num))
  have hdF2 : HasDerivAt (fun r ↦ partialST 2 0 F s r) (partialST 2 1 F s t) t :=
    hasDerivAt_partialST_snd (m := 2) (n := 0) (hF.of_le (by norm_num))
  have hdt := ((((hdF.fun_mul hdF2).fun_sub (hdF1.fun_pow 2)).const_mul (-2)).fun_div
    (hdF.fun_pow 2) (pow_ne_zero 2 hF0)).deriv
  have h11 : ∀ u, hirotaD2 1 1 F F u t =
      2 * (F u t * partialST 1 1 F u t - partialST 1 0 F u t * partialST 0 1 F u t) := by
    intro u
    rw [hirotaD2_one_one, partialST_one_zero, partialST_zero_one]
    ring
  have hsF : HasDerivAt (fun u ↦ F u t) (partialST 1 0 F s t) s := by
    simpa only [partialST_zero_zero] using
      hasDerivAt_partialST_fst (m := 0) (n := 0) (hF.of_le (by norm_num))
  have hsF10 : HasDerivAt (fun u ↦ partialST 1 0 F u t) (partialST 2 0 F s t) s :=
    hasDerivAt_partialST_fst (m := 1) (n := 0) (hF.of_le (by norm_num))
  have hsF01 : HasDerivAt (fun u ↦ partialST 0 1 F u t) (partialST 1 1 F s t) s :=
    hasDerivAt_partialST_fst (m := 0) (n := 1) (hF.of_le (by norm_num))
  have hsF11 : HasDerivAt (fun u ↦ partialST 1 1 F u t) (partialST 2 1 F s t) s :=
    hasDerivAt_partialST_fst (m := 1) (n := 1) (hF.of_le (by norm_num))
  have hds := ((((hsF.fun_mul hsF11).fun_sub (hsF10.fun_mul hsF01)).const_mul 2).fun_div
    (hsF.fun_pow 2) (pow_ne_zero 2 hF0)).deriv
  simp_rw [h11]
  rw [hev_r.deriv_eq, hdt, hds]
  field_simp
  ring

/-- Exact Korteweg-de Vries bilinear differential identity: for $F : \mathbb{R} \to \mathbb{R}
\to \mathbb{R}$ jointly $C^5$ at $(s, t)$ with $F(s, t) \neq 0$, setting $\kappa = -2 \partial_s^2
\ln F$ and $\Phi = (D_s^4 - D_s D_t)\{F \cdot F\} / F^2$ yields
$\kappa_t - \kappa_{sss} + 6 \kappa \kappa_s = \partial_s \Phi$. -/
theorem kdv_bilinear_identity {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 5 (Function.uncurry F) (s, t)) (hF0 : F s t ≠ 0) :
    deriv (fun r ↦ kdvLogPotential F s r) t -
        iteratedDeriv 3 (fun u ↦ kdvLogPotential F u t) s +
        6 * kdvLogPotential F s t * deriv (fun u ↦ kdvLogPotential F u t) s =
      deriv (fun u ↦ (hirotaD2 4 0 F F u t - hirotaD2 1 1 F F u t) / F u t ^ 2) s := by
  have hslice : ContDiffAt ℝ 5 (fun u ↦ F u t) s :=
    hF.comp s ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
  have htime := kdv_time_identity hF hF0
  have hspace : -iteratedDeriv 3 (fun u ↦ kdvLogPotential F u t) s +
      6 * kdvLogPotential F s t * deriv (fun u ↦ kdvLogPotential F u t) s =
      deriv (fun u ↦ hirotaD2 4 0 F F u t / F u t ^ 2) s := by
    simpa only [kdvLogPotential_apply, hirotaD2_eq_hirotaD1_left] using
      kdv_space_identity hslice hF0
  have h0 : ContDiffAt ℝ 1 (fun u ↦ F u t) s := hslice.of_le (by norm_num)
  have hd4 : DifferentiableAt ℝ (fun u ↦ hirotaD2 4 0 F F u t / F u t ^ 2) s := by
    have hcd4 : ContDiffAt ℝ 1 (fun u ↦ hirotaD2 4 0 F F u t) s := by
      simp_rw [hirotaD2_four_zero]
      have h1 := contDiffAt_iteratedDeriv (n := 1) (k := 1) (hslice.of_le (by norm_num))
      have h2 := contDiffAt_iteratedDeriv (n := 1) (k := 2) (hslice.of_le (by norm_num))
      have h3 := contDiffAt_iteratedDeriv (n := 1) (k := 3) (hslice.of_le (by norm_num))
      have h4 := contDiffAt_iteratedDeriv (n := 1) (k := 4) hslice
      simp only [iteratedDeriv_one] at h1
      exact ((((h4.mul h0).sub (((contDiffAt_const (c := (4 : ℝ))).mul h3).mul h1)).add
        (((contDiffAt_const (c := (6 : ℝ))).mul h2).mul h2)).sub
        (((contDiffAt_const (c := (4 : ℝ))).mul h1).mul h3)).add (h0.mul h4)
    exact (hcd4.div (h0.pow 2) (pow_ne_zero 2 hF0)).differentiableAt one_ne_zero
  have hd11 : DifferentiableAt ℝ (fun u ↦ hirotaD2 1 1 F F u t / F u t ^ 2) s := by
    have hcd11 : ContDiffAt ℝ 1 (fun u ↦ hirotaD2 1 1 F F u t) s := by
      have heq : (fun u ↦ hirotaD2 1 1 F F u t) = fun u ↦
          2 * (F u t * partialST 1 1 F u t - partialST 1 0 F u t * partialST 0 1 F u t) := by
        ext u
        rw [hirotaD2_one_one, partialST_one_zero, partialST_zero_one]
        ring
      rw [heq]
      have h10 := (contDiffAt_partialST (a := 1) (m := 1) (n := 0)
        (hF.of_le (by norm_num))).comp s
        ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
      have h01 := (contDiffAt_partialST (a := 1) (m := 0) (n := 1)
        (hF.of_le (by norm_num))).comp s
        ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
      have h11 := (contDiffAt_partialST (a := 1) (m := 1) (n := 1)
        (hF.of_le (by norm_num))).comp s
        ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
      exact contDiffAt_const.mul ((h0.mul h11).sub (h10.mul h01))
    exact (hcd11.div (h0.pow 2) (pow_ne_zero 2 hF0)).differentiableAt one_ne_zero
  have hfun : (fun u ↦ (hirotaD2 4 0 F F u t - hirotaD2 1 1 F F u t) / F u t ^ 2) =
      fun u ↦ hirotaD2 4 0 F F u t / F u t ^ 2 - hirotaD2 1 1 F F u t / F u t ^ 2 := by
    ext u
    ring
  rw [hfun, deriv_fun_sub hd4 hd11]
  linarith [htime, hspace]

/-- If $(D_s^4 - D_s D_t)\{F \cdot F\} = 0$ on a neighborhood of $s$ at fixed $t$, then
$\kappa = -2 \partial_s^2 \ln F$ solves the KdV equation $\kappa_t - \kappa_{sss} + 6 \kappa
\kappa_s = 0$ at $(s, t)$. -/
theorem kdv_eq_of_hirotaBilinear {F : ℝ → ℝ → ℝ} {s t : ℝ}
    (hF : ContDiffAt ℝ 5 (Function.uncurry F) (s, t)) (hF0 : F s t ≠ 0)
    (hbilin : ∀ᶠ u in 𝓝 s, hirotaD2 4 0 F F u t = hirotaD2 1 1 F F u t) :
    deriv (fun r ↦ kdvLogPotential F s r) t -
        iteratedDeriv 3 (fun u ↦ kdvLogPotential F u t) s +
        6 * kdvLogPotential F s t * deriv (fun u ↦ kdvLogPotential F u t) s = 0 := by
  rw [kdv_bilinear_identity hF hF0]
  have hev : (fun u ↦ (hirotaD2 4 0 F F u t - hirotaD2 1 1 F F u t) / F u t ^ 2) =ᶠ[𝓝 s]
      fun _ ↦ (0 : ℝ) :=
    hbilin.mono fun u hu ↦ by dsimp only; rw [hu, sub_self, zero_div]
  rw [hev.deriv_eq, deriv_const]

end KdVBilinear

/-! ### 2. Modified Korteweg-de Vries Bilinear Differential Identity -/

section MkdvBilinear

/-- The MKdV arctangent-ratio potential
$\kappa(s, t) = \frac{p_s(s, t) r(s, t) - p(s, t) r_s(s, t)}{p(s, t)^2 + r(s, t)^2}$. -/
noncomputable def mkdvRatioPotential (p r : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  (deriv (fun u ↦ p u t) s * r s t - p s t * deriv (fun u ↦ r u t) s) /
    (p s t ^ 2 + r s t ^ 2)

/-- Unapplied definitional equality for `Hirota.mkdvRatioPotential`. -/
theorem mkdvRatioPotential_def (p r : ℝ → ℝ → ℝ) :
    mkdvRatioPotential p r = fun s t ↦
      (deriv (fun u ↦ p u t) s * r s t - p s t * deriv (fun u ↦ r u t) s) /
        (p s t ^ 2 + r s t ^ 2) := by
  rfl

/-- Pointwise evaluation of `Hirota.mkdvRatioPotential`. -/
@[simp, grind =]
theorem mkdvRatioPotential_apply (p r : ℝ → ℝ → ℝ) (s t : ℝ) :
    mkdvRatioPotential p r s t =
      (deriv (fun u ↦ p u t) s * r s t - p s t * deriv (fun u ↦ r u t) s) /
        (p s t ^ 2 + r s t ^ 2) := by
  rfl

private lemma mkdv_space_identity {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 4 f s) (hg : ContDiffAt ℝ 4 g s) (hΔ : f s ^ 2 + g s ^ 2 ≠ 0) :
    let Δ : ℝ → ℝ := fun x ↦ f x ^ 2 + g x ^ 2
    let κ : ℝ → ℝ := fun x ↦ (deriv f x * g x - f x * deriv g x) / Δ x
    let ψ : ℝ → ℝ := fun x ↦ (hirotaD1 2 f f x + hirotaD1 2 g g x) / Δ x
    iteratedDeriv 3 κ s + 24 * κ s ^ 2 * deriv κ s + 3 * deriv (fun x ↦ κ x * ψ x) s =
      deriv (fun x ↦ hirotaD1 3 f g x / Δ x) s := by
  intro Δ κ ψ
  let φ : ℝ → ℝ := fun x ↦ (f x * deriv f x + g x * deriv g x) / Δ x
  have hΔ_cd : ContDiffAt ℝ 4 Δ s := (hf.pow 2).add (hg.pow 2)
  have hκ_cd : ContDiffAt ℝ 3 κ s :=
    (((contDiffAt_deriv (n := 3) hf).mul (hg.of_le (by norm_num))).sub
      ((hf.of_le (by norm_num)).mul (contDiffAt_deriv (n := 3) hg))).div
      (hΔ_cd.of_le (by norm_num)) hΔ
  have hφ_cd : ContDiffAt ℝ 3 φ s :=
    (((hf.of_le (by norm_num)).mul (contDiffAt_deriv (n := 3) hf)).add
      ((hg.of_le (by norm_num)).mul (contDiffAt_deriv (n := 3) hg))).div
      (hΔ_cd.of_le (by norm_num)) hΔ
  have hψ_cd : ContDiffAt ℝ 2 ψ s := by
    have hf1 := contDiffAt_deriv (n := 2) (hf.of_le (by norm_num))
    have hg1 := contDiffAt_deriv (n := 2) (hg.of_le (by norm_num))
    have hf2 := contDiffAt_iteratedDeriv (n := 2) (k := 2) hf
    have hg2 := contDiffAt_iteratedDeriv (n := 2) (k := 2) hg
    have hnum : ContDiffAt ℝ 2 (fun x ↦ hirotaD1 2 f f x + hirotaD1 2 g g x) s := by
      have heq : (fun x ↦ hirotaD1 2 f f x + hirotaD1 2 g g x) =
          fun x ↦ 2 * (f x * iteratedDeriv 2 f x - deriv f x ^ 2) +
            2 * (g x * iteratedDeriv 2 g x - deriv g x ^ 2) := by
        ext x
        rw [hirotaD1_two, hirotaD1_two]
        ring
      rw [heq]
      exact (contDiffAt_const.mul (((hf.of_le (by norm_num)).mul hf2).sub (hf1.pow 2))).add
        (contDiffAt_const.mul (((hg.of_le (by norm_num)).mul hg2).sub (hg1.pow 2)))
    exact hnum.div (hΔ_cd.of_le (by norm_num)) hΔ
  have hne : ∀ᶠ x in 𝓝 s, Δ x ≠ 0 := hΔ_cd.continuousAt.eventually_ne hΔ
  have hfev : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ 4 f x := hf.eventually (natCast_ne_infty_sol 4)
  have hgev : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ 4 g x := hg.eventually (natCast_ne_infty_sol 4)
  have hκev : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ 3 κ x := hκ_cd.eventually (natCast_ne_infty_sol 3)
  have hφev : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ 3 φ x := hφ_cd.eventually (natCast_ne_infty_sol 3)
  have hψev : ∀ᶠ x in 𝓝 s, ContDiffAt ℝ 2 ψ x := hψ_cd.eventually (natCast_ne_infty_sol 2)
  have h_df : ∀ᶠ x in 𝓝 s, deriv f x = φ x * f x + κ x * g x := by
    filter_upwards [hne] with x hx
    dsimp only [φ, κ, Δ] at hx ⊢
    field_simp
    ring
  have h_dg : ∀ᶠ x in 𝓝 s, deriv g x = φ x * g x - κ x * f x := by
    filter_upwards [hne] with x hx
    dsimp only [φ, κ, Δ] at hx ⊢
    field_simp
    ring
  have h_dφ : ∀ᶠ x in 𝓝 s, deriv φ x = 2 * κ x ^ 2 + ψ x / 2 := by
    filter_upwards [hne, hfev, hgev] with x hx hfx hgx
    have hf0 : HasDerivAt f (deriv f x) x := (hfx.differentiableAt (by norm_num)).hasDerivAt
    have hg0 : HasDerivAt g (deriv g x) x := (hgx.differentiableAt (by norm_num)).hasDerivAt
    have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hfx (k := 1) (by norm_num)
    have hg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hgx (k := 1) (by norm_num)
    have hd := (((hf0.fun_mul hf1).fun_add (hg0.fun_mul hg1)).fun_div
      ((hf0.fun_pow 2).fun_add (hg0.fun_pow 2)) hx).deriv
    change deriv (fun y ↦ (f y * deriv f y + g y * deriv g y) / (f y ^ 2 + g y ^ 2)) x = _
    rw [hd]
    dsimp only [κ, ψ, Δ] at hx ⊢
    rw [hirotaD1_two, hirotaD1_two]
    field_simp
    ring
  have h_d2f : ∀ᶠ x in 𝓝 s,
      iteratedDeriv 2 f x =
        (φ x ^ 2 + κ x ^ 2 + ψ x / 2) * f x + (deriv κ x + 2 * φ x * κ x) * g x := by
    filter_upwards [h_df.eventually_nhds, h_df, h_dg, h_dφ, hfev, hgev, hκev, hφev]
      with x h_df_x hfx' hgx' hφx' hfx hgx hκx hφx
    have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hfx (k := 1) (by norm_num)
    have hd_rhs : HasDerivAt (fun y ↦ φ y * f y + κ y * g y)
        ((deriv φ x * f x + φ x * deriv f x) + (deriv κ x * g x + κ x * deriv g x)) x :=
      ((hφx.differentiableAt (by norm_num)).hasDerivAt.fun_mul
        (hfx.differentiableAt (by norm_num)).hasDerivAt).fun_add
        ((hκx.differentiableAt (by norm_num)).hasDerivAt.fun_mul
          (hgx.differentiableAt (by norm_num)).hasDerivAt)
    have hsame :=
      (hd1.congr_of_eventuallyEq (Filter.EventuallyEq.symm h_df_x)).unique hd_rhs
    rw [hfx', hgx', hφx'] at hsame
    linear_combination hsame
  have h_d2g : ∀ᶠ x in 𝓝 s,
      iteratedDeriv 2 g x =
        -(deriv κ x + 2 * φ x * κ x) * f x + (φ x ^ 2 + κ x ^ 2 + ψ x / 2) * g x := by
    filter_upwards [h_dg.eventually_nhds, h_df, h_dg, h_dφ, hfev, hgev, hκev, hφev]
      with x h_dg_x hfx' hgx' hφx' hfx hgx hκx hφx
    have hd1 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hgx (k := 1) (by norm_num)
    have hd_rhs : HasDerivAt (fun y ↦ φ y * g y - κ y * f y)
        ((deriv φ x * g x + φ x * deriv g x) - (deriv κ x * f x + κ x * deriv f x)) x :=
      ((hφx.differentiableAt (by norm_num)).hasDerivAt.fun_mul
        (hgx.differentiableAt (by norm_num)).hasDerivAt).fun_sub
        ((hκx.differentiableAt (by norm_num)).hasDerivAt.fun_mul
          (hfx.differentiableAt (by norm_num)).hasDerivAt)
    have hsame :=
      (hd1.congr_of_eventuallyEq (Filter.EventuallyEq.symm h_dg_x)).unique hd_rhs
    rw [hfx', hgx', hφx'] at hsame
    linear_combination hsame
  have h_bracket : ∀ᶠ x in 𝓝 s,
      iteratedDeriv 2 f x * g x - f x * iteratedDeriv 2 g x =
        (deriv κ x + 2 * φ x * κ x) * Δ x := by
    filter_upwards [h_d2f, h_d2g] with x hf2x hg2x
    rw [hf2x, hg2x]
    dsimp only [Δ]
    ring
  have h_d3_div : (fun x ↦ hirotaD1 3 f g x / Δ x) =ᶠ[𝓝 s]
      fun x ↦ iteratedDeriv 2 κ x + 8 * κ x ^ 3 + 3 * κ x * ψ x := by
    filter_upwards [h_bracket.eventually_nhds, hne, hfev, hgev, hκev, hφev, hψev,
      h_df, h_dg, h_dφ, h_d2f, h_d2g] with
      x hbrx hx hfx hgx hκx hφx hψx hfx' hgx' hφx' hf2x hg2x
    have hf0 : HasDerivAt f (deriv f x) x := (hfx.differentiableAt (by norm_num)).hasDerivAt
    have hg0 : HasDerivAt g (deriv g x) x := (hgx.differentiableAt (by norm_num)).hasDerivAt
    have hf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x :=
      hasDerivAt_iteratedDeriv hfx (k := 2) (by norm_num)
    have hg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x :=
      hasDerivAt_iteratedDeriv hgx (k := 2) (by norm_num)
    have hκ1 : HasDerivAt κ (deriv κ x) x := (hκx.differentiableAt (by norm_num)).hasDerivAt
    have hκ2 : HasDerivAt (deriv κ) (iteratedDeriv 2 κ x) x := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hκx (k := 1) (by norm_num)
    have hφ1 : HasDerivAt φ (deriv φ x) x := (hφx.differentiableAt (by norm_num)).hasDerivAt
    have hΔ1 : HasDerivAt Δ (2 * f x ^ 1 * deriv f x + 2 * g x ^ 1 * deriv g x) x :=
      (hf0.fun_pow 2).fun_add (hg0.fun_pow 2)
    have hd_lhs : HasDerivAt (fun y ↦ iteratedDeriv 2 f y * g y - f y * iteratedDeriv 2 g y)
        ((iteratedDeriv 3 f x * g x + iteratedDeriv 2 f x * deriv g x) -
          (deriv f x * iteratedDeriv 2 g x + f x * iteratedDeriv 3 g x)) x :=
      (hf2.fun_mul hg0).fun_sub (hf0.fun_mul hg2)
    have hd_rhs : HasDerivAt (fun y ↦ (deriv κ y + 2 * φ y * κ y) * Δ y)
        ((iteratedDeriv 2 κ x + 2 * (deriv φ x * κ x + φ x * deriv κ x)) * Δ x +
          (deriv κ x + 2 * φ x * κ x) * (2 * f x ^ 1 * deriv f x + 2 * g x ^ 1 * deriv g x)) x := by
      have h2φκ : HasDerivAt (fun y ↦ 2 * φ y * κ y)
          (2 * (deriv φ x * κ x + φ x * deriv κ x)) x := by
        have h := (hφ1.fun_mul hκ1).const_mul 2
        simpa only [mul_assoc] using h
      exact (hκ2.fun_add h2φκ).fun_mul hΔ1
    have hsame :=
      (hd_lhs.congr_of_eventuallyEq (Filter.EventuallyEq.symm hbrx)).unique hd_rhs
    rw [hirotaD1_three]
    have hΔd : 2 * f x ^ 1 * deriv f x + 2 * g x ^ 1 * deriv g x = 2 * φ x * Δ x := by
      rw [hfx', hgx']
      dsimp only [Δ]
      ring
    have hcross : iteratedDeriv 2 f x * deriv g x - deriv f x * iteratedDeriv 2 g x =
        (φ x * deriv κ x + φ x ^ 2 * κ x - κ x ^ 3 - (ψ x / 2) * κ x) * Δ x := by
      rw [hf2x, hg2x, hfx', hgx']
      dsimp only [Δ]
      ring
    rw [hΔd, hφx'] at hsame
    have hnum : iteratedDeriv 3 f x * g x - 3 * iteratedDeriv 2 f x * deriv g x +
        3 * deriv f x * iteratedDeriv 2 g x - f x * iteratedDeriv 3 g x =
        (iteratedDeriv 2 κ x + 8 * κ x ^ 3 + 3 * κ x * ψ x) * Δ x := by
      linear_combination hsame - 4 * hcross
    rw [hnum]
    field_simp
  have hκ3 : HasDerivAt (iteratedDeriv 2 κ) (iteratedDeriv 3 κ s) s :=
    hasDerivAt_iteratedDeriv hκ_cd (k := 2) (by norm_num)
  have hκ1 : HasDerivAt κ (deriv κ s) s := (hκ_cd.differentiableAt (by norm_num)).hasDerivAt
  have hκψ : DifferentiableAt ℝ (fun x ↦ κ x * ψ x) s :=
    ((hκ_cd.of_le (by norm_num)).mul (hψ_cd.of_le (by norm_num))).differentiableAt one_ne_zero
  have hd_total : HasDerivAt (fun x ↦ iteratedDeriv 2 κ x + 8 * κ x ^ 3 + 3 * κ x * ψ x)
      (iteratedDeriv 3 κ s + 8 * (3 * κ s ^ 2 * deriv κ s) +
        3 * deriv (fun x ↦ κ x * ψ x) s) s := by
    have heq : (fun x ↦ iteratedDeriv 2 κ x + 8 * κ x ^ 3 + 3 * κ x * ψ x) =
        fun x ↦ iteratedDeriv 2 κ x + 8 * κ x ^ 3 + 3 * (κ x * ψ x) := by
      ext x
      ring
    rw [heq]
    exact (hκ3.fun_add ((hκ1.fun_pow 3).const_mul 8)).fun_add (hκψ.hasDerivAt.const_mul 3)
  rw [h_d3_div.deriv_eq, hd_total.deriv]
  ring

private lemma mkdv_time_identity {p r : ℝ → ℝ → ℝ} {s t : ℝ}
    (hp : ContDiffAt ℝ 3 (Function.uncurry p) (s, t))
    (hr : ContDiffAt ℝ 3 (Function.uncurry r) (s, t))
    (hΔ : p s t ^ 2 + r s t ^ 2 ≠ 0) :
    deriv (fun v ↦ mkdvRatioPotential p r s v) t =
      deriv (fun u ↦ hirotaD2 0 1 p r u t / (p u t ^ 2 + r u t ^ 2)) s := by
  have hp0 : HasDerivAt (fun v ↦ p s v) (partialST 0 1 p s t) t := by
    simpa only [partialST_zero_zero] using
      hasDerivAt_partialST_snd (m := 0) (n := 0) (hp.of_le (by norm_num))
  have hr0 : HasDerivAt (fun v ↦ r s v) (partialST 0 1 r s t) t := by
    simpa only [partialST_zero_zero] using
      hasDerivAt_partialST_snd (m := 0) (n := 0) (hr.of_le (by norm_num))
  have hp10 : HasDerivAt (fun v ↦ partialST 1 0 p s v) (partialST 1 1 p s t) t :=
    hasDerivAt_partialST_snd (m := 1) (n := 0) hp
  have hr10 : HasDerivAt (fun v ↦ partialST 1 0 r s v) (partialST 1 1 r s t) t :=
    hasDerivAt_partialST_snd (m := 1) (n := 0) hr
  have hdt := (((hp10.fun_mul hr0).fun_sub (hp0.fun_mul hr10)).fun_div
    ((hp0.fun_pow 2).fun_add (hr0.fun_pow 2)) hΔ).deriv
  have hsp : HasDerivAt (fun u ↦ p u t) (partialST 1 0 p s t) s := by
    simpa only [partialST_zero_zero] using
      hasDerivAt_partialST_fst (m := 0) (n := 0) (hp.of_le (by norm_num))
  have hsr : HasDerivAt (fun u ↦ r u t) (partialST 1 0 r s t) s := by
    simpa only [partialST_zero_zero] using
      hasDerivAt_partialST_fst (m := 0) (n := 0) (hr.of_le (by norm_num))
  have hsp01 : HasDerivAt (fun u ↦ partialST 0 1 p u t) (partialST 1 1 p s t) s :=
    hasDerivAt_partialST_fst (m := 0) (n := 1) (hp.of_le (by norm_num))
  have hsr01 : HasDerivAt (fun u ↦ partialST 0 1 r u t) (partialST 1 1 r s t) s :=
    hasDerivAt_partialST_fst (m := 0) (n := 1) (hr.of_le (by norm_num))
  have hds := (((hsp01.fun_mul hsr).fun_sub (hsp.fun_mul hsr01)).fun_div
    ((hsp.fun_pow 2).fun_add (hsr.fun_pow 2)) hΔ).deriv
  simp_rw [mkdvRatioPotential_apply, hirotaD2_zero_one, ← partialST_one_zero, ← partialST_zero_one]
  rw [hdt, hds]
  field_simp
  ring

/-- Exact modified Korteweg-de Vries bilinear ratio differential identity: for $p, r : \mathbb{R}
\to \mathbb{R} \to \mathbb{R}$ jointly $C^4$ at $(s, t)$ with $\Delta = p^2 + r^2 \neq 0$ at
$(s, t)$, setting $\kappa = (p_s r - p r_s) / \Delta$,
$\Phi_1 = (D_s^3 - D_t)\{p \cdot r\} / \Delta$, and
$\Phi_2 = (D_s^2\{p \cdot p\} + D_s^2\{r \cdot r\}) / \Delta$ gives
$\kappa_t - \kappa_{sss} - 24 \kappa^2 \kappa_s = -\partial_s \Phi_1 +
3 \partial_s (\kappa \Phi_2)$. -/
theorem mkdv_bilinear_ratio_identity {p r : ℝ → ℝ → ℝ} {s t : ℝ}
    (hp : ContDiffAt ℝ 4 (Function.uncurry p) (s, t))
    (hr : ContDiffAt ℝ 4 (Function.uncurry r) (s, t))
    (hΔ : p s t ^ 2 + r s t ^ 2 ≠ 0) :
    let Δ : ℝ → ℝ → ℝ := fun u v ↦ p u v ^ 2 + r u v ^ 2
    let κ := mkdvRatioPotential p r
    let Φ₁ : ℝ → ℝ → ℝ := fun u v ↦ (hirotaD2 3 0 p r u v - hirotaD2 0 1 p r u v) / Δ u v
    let Φ₂ : ℝ → ℝ → ℝ := fun u v ↦ (hirotaD2 2 0 p p u v + hirotaD2 2 0 r r u v) / Δ u v
    deriv (fun v ↦ κ s v) t - iteratedDeriv 3 (fun u ↦ κ u t) s -
        24 * κ s t ^ 2 * deriv (fun u ↦ κ u t) s =
      -deriv (fun u ↦ Φ₁ u t) s + 3 * deriv (fun u ↦ κ u t * Φ₂ u t) s := by
  intro Δ κ Φ₁ Φ₂
  have hp_s : ContDiffAt ℝ 4 (fun u ↦ p u t) s :=
    hp.comp s ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
  have hr_s : ContDiffAt ℝ 4 (fun u ↦ r u t) s :=
    hr.comp s ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
  have htime := mkdv_time_identity (hp.of_le (by norm_num)) (hr.of_le (by norm_num)) hΔ
  have hspace := mkdv_space_identity hp_s hr_s hΔ
  have h0p : ContDiffAt ℝ 1 (fun u ↦ p u t) s := hp_s.of_le (by norm_num)
  have h0r : ContDiffAt ℝ 1 (fun u ↦ r u t) s := hr_s.of_le (by norm_num)
  have hd3 : DifferentiableAt ℝ (fun u ↦ hirotaD2 3 0 p r u t / Δ u t) s := by
    have h1p := contDiffAt_deriv (n := 1) (hp_s.of_le (by norm_num))
    have h1r := contDiffAt_deriv (n := 1) (hr_s.of_le (by norm_num))
    have h2p := contDiffAt_iteratedDeriv (n := 1) (k := 2) (hp_s.of_le (by norm_num))
    have h2r := contDiffAt_iteratedDeriv (n := 1) (k := 2) (hr_s.of_le (by norm_num))
    have h3p := contDiffAt_iteratedDeriv (n := 1) (k := 3) hp_s
    have h3r := contDiffAt_iteratedDeriv (n := 1) (k := 3) hr_s
    have hnum : ContDiffAt ℝ 1 (fun u ↦ hirotaD2 3 0 p r u t) s := by
      simp_rw [hirotaD2_three_zero]
      exact (((h3p.mul h0r).sub (((contDiffAt_const (c := (3 : ℝ))).mul h2p).mul h1r)).add
        (((contDiffAt_const (c := (3 : ℝ))).mul h1p).mul h2r)).sub (h0p.mul h3r)
    exact (hnum.div ((h0p.pow 2).add (h0r.pow 2)) hΔ).differentiableAt one_ne_zero
  have hd01 : DifferentiableAt ℝ (fun u ↦ hirotaD2 0 1 p r u t / Δ u t) s := by
    have h01p := (contDiffAt_partialST (a := 1) (m := 0) (n := 1)
      (hp.of_le (by norm_num))).comp s
      ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
    have h01r := (contDiffAt_partialST (a := 1) (m := 0) (n := 1)
      (hr.of_le (by norm_num))).comp s
      ((contDiffAt_id (𝕜 := ℝ)).prodMk (contDiffAt_const (𝕜 := ℝ)))
    have hnum : ContDiffAt ℝ 1 (fun u ↦ hirotaD2 0 1 p r u t) s := by
      have heq : (fun u ↦ hirotaD2 0 1 p r u t) =
          fun u ↦ partialST 0 1 p u t * r u t - p u t * partialST 0 1 r u t := by
        ext u
        rw [hirotaD2_zero_one, partialST_zero_one, partialST_zero_one]
      rw [heq]
      exact (h01p.mul h0r).sub (h0p.mul h01r)
    exact (hnum.div ((h0p.pow 2).add (h0r.pow 2)) hΔ).differentiableAt one_ne_zero
  have hfun1 : (fun u ↦ Φ₁ u t) =
      fun u ↦ hirotaD2 3 0 p r u t / Δ u t - hirotaD2 0 1 p r u t / Δ u t := by
    ext u
    dsimp only [Φ₁]
    ring
  rw [hfun1, deriv_fun_sub hd3 hd01]
  dsimp only [Δ, κ, Φ₂] at *
  simp only [mkdvRatioPotential_apply, hirotaD2_eq_hirotaD1_left] at htime hspace ⊢
  linarith [htime, hspace]

/-- If $(D_s^3 - D_t)\{p \cdot r\} = 0$ and $D_s^2\{p \cdot p\} + D_s^2\{r \cdot r\} = 0$ on a
neighborhood of $s$ at fixed $t$, then $\kappa = (p_s r - p r_s) / (p^2 + r^2)$ solves the
MKdV equation $\kappa_t - \kappa_{sss} - 24 \kappa^2 \kappa_s = 0$ at $(s, t)$. -/
theorem mkdv_eq_of_hirotaBilinear {p r : ℝ → ℝ → ℝ} {s t : ℝ}
    (hp : ContDiffAt ℝ 4 (Function.uncurry p) (s, t))
    (hr : ContDiffAt ℝ 4 (Function.uncurry r) (s, t))
    (hΔ : p s t ^ 2 + r s t ^ 2 ≠ 0)
    (h1 : ∀ᶠ u in 𝓝 s, hirotaD2 3 0 p r u t = hirotaD2 0 1 p r u t)
    (h2 : ∀ᶠ u in 𝓝 s, hirotaD2 2 0 p p u t + hirotaD2 2 0 r r u t = 0) :
    deriv (fun v ↦ mkdvRatioPotential p r s v) t -
        iteratedDeriv 3 (fun u ↦ mkdvRatioPotential p r u t) s -
        24 * mkdvRatioPotential p r s t ^ 2 * deriv (fun u ↦ mkdvRatioPotential p r u t) s = 0 := by
  rw [mkdv_bilinear_ratio_identity hp hr hΔ]
  have hev1 : (fun u ↦ (hirotaD2 3 0 p r u t - hirotaD2 0 1 p r u t) /
      (p u t ^ 2 + r u t ^ 2)) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
    h1.mono fun u hu ↦ by dsimp only; rw [hu, sub_self, zero_div]
  have hev2 : (fun u ↦ mkdvRatioPotential p r u t *
      ((hirotaD2 2 0 p p u t + hirotaD2 2 0 r r u t) / (p u t ^ 2 + r u t ^ 2))) =ᶠ[𝓝 s]
      fun _ ↦ (0 : ℝ) :=
    h2.mono fun u hu ↦ by dsimp only; rw [hu, zero_div, mul_zero]
  rw [hev1.deriv_eq, hev2.deriv_eq, deriv_const]
  ring

end MkdvBilinear

/-! ### 3. Concrete Soliton Witnesses and Non-Solution Witness -/

section Witnesses

private lemma iteratedDeriv_const_add_real {a : ℕ} (ha : 0 < a) (c : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    iteratedDeriv a (fun u ↦ c + g u) s = iteratedDeriv a g s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [iteratedDeriv_succ', iteratedDeriv_succ']
  have hderiv : deriv (fun u ↦ c + g u) = deriv g := by
    ext u
    exact deriv_const_add c
  rw [hderiv]

private lemma iteratedDeriv_exp_affine_sol (a : ℕ) (k c s : ℝ) :
    iteratedDeriv a (fun y ↦ Real.exp (k * y + c)) s = k ^ a * Real.exp (k * s + c) := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ]
    have heq : (iteratedDeriv a fun y ↦ Real.exp (k * y + c)) =
        fun y ↦ k ^ a * Real.exp (k * y + c) := funext fun y ↦ ih y
    rw [heq]
    have hd : HasDerivAt (fun y ↦ k ^ a * Real.exp (k * y + c))
        (k ^ a * (Real.exp (k * s + c) * (k * 1))) s := by
      simpa only [id_eq] using
        (((hasDerivAt_id s).const_mul k).add_const c).exp.const_mul (k ^ a)
    rw [hd.deriv, pow_succ]
    ring

/-- The KdV one-soliton $\tau$-function $\tau(s, t) = 1 + \mathrm{e}^{k_1 s + \omega_1 t +
\delta_1}$. -/
noncomputable def kdvOneSolitonTau (k₁ w₁ δ₁ s t : ℝ) : ℝ :=
  1 + Real.exp (k₁ * s + w₁ * t + δ₁)

/-- Unapplied definitional equality for `Hirota.kdvOneSolitonTau`. -/
theorem kdvOneSolitonTau_def (k₁ w₁ δ₁ : ℝ) :
    kdvOneSolitonTau k₁ w₁ δ₁ = fun s t ↦ 1 + Real.exp (k₁ * s + w₁ * t + δ₁) := by
  rfl

/-- Pointwise evaluation of `Hirota.kdvOneSolitonTau`. -/
@[simp, grind =]
theorem kdvOneSolitonTau_apply (k₁ w₁ δ₁ s t : ℝ) :
    kdvOneSolitonTau k₁ w₁ δ₁ s t = 1 + Real.exp (k₁ * s + w₁ * t + δ₁) := by
  rfl

/-- Positivity of `Hirota.kdvOneSolitonTau` everywhere on $\mathbb{R}^2$. -/
theorem kdvOneSolitonTau_pos (k₁ w₁ δ₁ s t : ℝ) : 0 < kdvOneSolitonTau k₁ w₁ δ₁ s t := by
  rw [kdvOneSolitonTau_apply]
  positivity

/-- The KdV one-soliton $\tau$-function with dispersion $\omega_1 = k_1^3$ solves the
Hirota bilinear KdV equation $(D_s^4 - D_s D_t)\{\tau \cdot \tau\} = 0$ everywhere. -/
theorem hirotaBilinear_kdvOneSolitonTau (k₁ δ₁ s t : ℝ) :
    hirotaD2 4 0 (kdvOneSolitonTau k₁ (k₁ ^ 3) δ₁)
        (kdvOneSolitonTau k₁ (k₁ ^ 3) δ₁) s t =
      hirotaD2 1 1 (kdvOneSolitonTau k₁ (k₁ ^ 3) δ₁)
        (kdvOneSolitonTau k₁ (k₁ ^ 3) δ₁) s t := by
  set τ := kdvOneSolitonTau k₁ (k₁ ^ 3) δ₁
  set E := Real.exp (k₁ * s + k₁ ^ 3 * t + δ₁)
  have hder : ∀ (a : ℕ) (ha : 0 < a) (u v : ℝ),
      iteratedDeriv a (fun y ↦ τ y v) u = k₁ ^ a * Real.exp (k₁ * u + k₁ ^ 3 * v + δ₁) := by
    intro a ha u v
    have hfun : (fun y ↦ τ y v) = fun y ↦ 1 + Real.exp (k₁ * y + (k₁ ^ 3 * v + δ₁)) := by
      ext y
      simp only [τ, kdvOneSolitonTau_apply]
      ring_nf
    rw [hfun, iteratedDeriv_const_add_real ha, iteratedDeriv_exp_affine_sol]
    ring_nf
  have h1s : deriv (fun y ↦ τ y t) s = k₁ * E := by
    simpa only [iteratedDeriv_one, pow_one] using hder 1 one_pos s t
  have h2s : iteratedDeriv 2 (fun y ↦ τ y t) s = k₁ ^ 2 * E := hder 2 (by norm_num) s t
  have h3s : iteratedDeriv 3 (fun y ↦ τ y t) s = k₁ ^ 3 * E := hder 3 (by norm_num) s t
  have h4s : iteratedDeriv 4 (fun y ↦ τ y t) s = k₁ ^ 4 * E := hder 4 (by norm_num) s t
  have h1t : deriv (fun r ↦ τ s r) t = k₁ ^ 3 * E := by
    have hfun : (fun r ↦ τ s r) = fun r ↦ 1 + Real.exp (k₁ ^ 3 * r + (k₁ * s + δ₁)) := by
      ext r
      simp only [τ, kdvOneSolitonTau_apply]
      ring_nf
    rw [hfun, ← iteratedDeriv_one, iteratedDeriv_const_add_real one_pos,
      iteratedDeriv_exp_affine_sol]
    simp only [pow_one, E]
    ring_nf
  have hst : partialST 1 1 τ s t = k₁ ^ 4 * E := by
    rw [partialST_one_one]
    have hinner : (fun y ↦ deriv (fun r ↦ τ y r) t) =
        fun y ↦ k₁ ^ 3 * Real.exp (k₁ * y + (k₁ ^ 3 * t + δ₁)) := by
      ext y
      have hfun : (fun r ↦ τ y r) = fun r ↦ 1 + Real.exp (k₁ ^ 3 * r + (k₁ * y + δ₁)) := by
        ext r
        simp only [τ, kdvOneSolitonTau_apply]
        ring_nf
      rw [hfun, ← iteratedDeriv_one, iteratedDeriv_const_add_real one_pos,
        iteratedDeriv_exp_affine_sol]
      simp only [pow_one]
      ring_nf
    rw [hinner, ← iteratedDeriv_one, iteratedDeriv_const_mul_field (k₁ ^ 3),
      iteratedDeriv_exp_affine_sol]
    simp only [pow_one, E]
    ring_nf
  rw [hirotaD2_four_zero, hirotaD2_one_one, h1s, h2s, h3s, h4s, h1t, hst]
  change (k₁ ^ 4 * E) * (1 + E) - 4 * (k₁ ^ 3 * E) * (k₁ * E) +
      6 * (k₁ ^ 2 * E) * (k₁ ^ 2 * E) - 4 * (k₁ * E) * (k₁ ^ 3 * E) +
      (1 + E) * (k₁ ^ 4 * E) =
    (k₁ ^ 4 * E) * (1 + E) - (k₁ * E) * (k₁ ^ 3 * E) -
      (k₁ ^ 3 * E) * (k₁ * E) + (1 + E) * (k₁ ^ 4 * E)
  ring

/-- The KdV one-soliton potential $\kappa = \text{kdvLogPotential}\,(\tau)$ with $\omega_1 =
k_1^3$ solves the KdV equation $\kappa_t - \kappa_{sss} + 6 \kappa \kappa_s = 0$ everywhere. -/
theorem kdv_kdvOneSolitonTau (k₁ δ₁ s t : ℝ) :
    let κ := kdvLogPotential (kdvOneSolitonTau k₁ (k₁ ^ 3) δ₁)
    deriv (fun r ↦ κ s r) t - iteratedDeriv 3 (fun u ↦ κ u t) s +
        6 * κ s t * deriv (fun u ↦ κ u t) s = 0 := by
  refine kdv_eq_of_hirotaBilinear ?_ (kdvOneSolitonTau_pos k₁ (k₁ ^ 3) δ₁ s t).ne'
    (Filter.Eventually.of_forall fun u ↦ hirotaBilinear_kdvOneSolitonTau k₁ δ₁ u t)
  have hcd : ContDiff ℝ 5 (Function.uncurry (kdvOneSolitonTau k₁ (k₁ ^ 3) δ₁)) := by
    change ContDiff ℝ 5 (fun q : ℝ × ℝ ↦ 1 + Real.exp (k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁))
    fun_prop
  exact hcd.contDiffAt

/-- The MKdV one-soliton numerator $p(s, t) = \mathrm{e}^{k_1 s + \omega_1 t + \delta_1}$
(paired with $r \equiv 1$). -/
noncomputable def mkdvOneSolitonP (k₁ w₁ δ₁ s t : ℝ) : ℝ :=
  Real.exp (k₁ * s + w₁ * t + δ₁)

/-- Unapplied definitional equality for `Hirota.mkdvOneSolitonP`. -/
theorem mkdvOneSolitonP_def (k₁ w₁ δ₁ : ℝ) :
    mkdvOneSolitonP k₁ w₁ δ₁ = fun s t ↦ Real.exp (k₁ * s + w₁ * t + δ₁) := by
  rfl

/-- Pointwise evaluation of `Hirota.mkdvOneSolitonP`. -/
@[simp, grind =]
theorem mkdvOneSolitonP_apply (k₁ w₁ δ₁ s t : ℝ) :
    mkdvOneSolitonP k₁ w₁ δ₁ s t = Real.exp (k₁ * s + w₁ * t + δ₁) := by
  rfl

/-- The MKdV one-soliton pair $(p, 1)$ with dispersion $\omega_1 = k_1^3$ solves both
bilinear equations $(D_s^3 - D_t)\{p \cdot 1\} = 0$ and
$D_s^2\{p \cdot p\} + D_s^2\{1 \cdot 1\} = 0$ everywhere. -/
theorem hirotaBilinear_mkdvOneSoliton (k₁ δ₁ s t : ℝ) :
    hirotaD2 3 0 (mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ (1 : ℝ)) s t =
        hirotaD2 0 1 (mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ (1 : ℝ)) s t ∧
      hirotaD2 2 0 (mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) s t +
        hirotaD2 2 0 (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) s t = 0 := by
  have hone : (fun _ _ : ℝ ↦ (1 : ℝ)) = fun u v ↦ Real.exp (0 * u + 0 * v + 0) := by
    ext u v
    simp
  have hp : mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁ =
      fun u v ↦ Real.exp (k₁ * u + k₁ ^ 3 * v + δ₁) := rfl
  rw [hp, hone]
  constructor
  · rw [hirotaD2_exp_linear, hirotaD2_exp_linear]
    ring_nf
  · rw [hirotaD2_exp_linear, hirotaD2_exp_linear]
    ring

/-- The MKdV one-soliton ratio potential $\kappa = \text{mkdvRatioPotential}\,(p, 1)$ with
$\omega_1 = k_1^3$ solves $\kappa_t - \kappa_{sss} - 24 \kappa^2 \kappa_s = 0$ everywhere. -/
theorem mkdv_mkdvOneSoliton (k₁ δ₁ s t : ℝ) :
    let κ := mkdvRatioPotential (mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁) (fun _ _ ↦ (1 : ℝ))
    deriv (fun v ↦ κ s v) t - iteratedDeriv 3 (fun u ↦ κ u t) s -
        24 * κ s t ^ 2 * deriv (fun u ↦ κ u t) s = 0 := by
  have hp : ContDiffAt ℝ 4 (Function.uncurry (mkdvOneSolitonP k₁ (k₁ ^ 3) δ₁)) (s, t) := by
    have h : ContDiff ℝ 4 (fun q : ℝ × ℝ ↦ Real.exp (k₁ * q.1 + k₁ ^ 3 * q.2 + δ₁)) := by
      fun_prop
    exact h.contDiffAt
  have hr : ContDiffAt ℝ 4 (Function.uncurry fun _ _ : ℝ ↦ (1 : ℝ)) (s, t) := contDiffAt_const
  exact mkdv_eq_of_hirotaBilinear hp hr (by positivity)
    (Filter.Eventually.of_forall fun u ↦ (hirotaBilinear_mkdvOneSoliton k₁ δ₁ u t).1)
    (Filter.Eventually.of_forall fun u ↦ (hirotaBilinear_mkdvOneSoliton k₁ δ₁ u t).2)

/-- Non-solution witness for the KdV bilinear equation: the quadratic polynomial
$F(s, t) = 1 + s^2$ satisfies $D_s^4 \{F \cdot F\}(0, 0) = 24 \neq 0 = D_s D_t \{F \cdot F\}(0,
0)$. -/
theorem not_hirotaBilinear_quad_kdv :
    let F : ℝ → ℝ → ℝ := fun s _ ↦ 1 + s ^ 2
    hirotaD2 4 0 F F 0 0 ≠ hirotaD2 1 1 F F 0 0 := by
  intro F
  have hd1 : deriv (fun y : ℝ ↦ 1 + y ^ 2) = fun y ↦ 2 * y := by
    ext y
    have h := (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_pow 2 y)
    rw [h.deriv]
    ring
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ 1 + y ^ 2) = fun _ ↦ 2 := by
    ext y
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h := ((hasDerivAt_id y).const_mul (2 : ℝ)).deriv
    simp only [mul_one] at h
    exact h
  have hd3 : iteratedDeriv 3 (fun y : ℝ ↦ 1 + y ^ 2) = fun _ ↦ 0 := by
    ext y
    rw [iteratedDeriv_succ, hd2]
    simp
  have hd4 : iteratedDeriv 4 (fun y : ℝ ↦ 1 + y ^ 2) = fun _ ↦ 0 := by
    ext y
    rw [iteratedDeriv_succ, hd3]
    simp
  have h11 : partialST 1 1 F 0 0 = 0 := by
    rw [partialST_one_one]
    have h0 : (fun y : ℝ ↦ deriv (fun _ : ℝ ↦ 1 + y ^ 2) 0) = fun _ ↦ 0 := by
      ext y
      simp
    rw [h0]
    simp
  rw [hirotaD2_four_zero, hirotaD2_one_one, hd1, hd2, hd3, hd4, h11]
  simp [F]

end Witnesses

end Hirota
