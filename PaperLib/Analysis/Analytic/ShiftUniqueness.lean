module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.Clopen

/-!
# Analytic Shift Uniqueness and Non-Affine Translation Rigidity

This module develops derivative and Taylor-coefficient characterizations of non-affine analytic
functions on `ℝ` or `ℂ`, together with local and connected-domain translation rigidity theorems.
If a real- or complex-analytic map `f : 𝕜 → F` on `𝕜` is non-affine, then `iteratedDeriv 2 f`
vanishes nowhere identically, so `deriv f` is locally injective at some point `x₀`, forcing `0` to
be an isolated point of the shift-invariance subgroup `{δ : 𝕜 | ∀ x, deriv f (x + δ) = deriv f x}`.
Consequently, any two continuous shift maps `g, g' : E → 𝕜` on a connected set `U ⊆ E` that agree
at one point `y₀ ∈ U` and make `x ↦ f (x + g y) - f (x + g' y)` locally constant in `x` for each
`y ∈ U` must coincide identically on `U`.

## Main declarations

* `AnalyticOnNhd.exists_affine_eqOn_iff_forall_iteratedDeriv_two_eq_zero`: on an open connected
  domain `U ⊆ 𝕜`, an analytic function `f : 𝕜 → F` is affine on `U` iff `iteratedDeriv 2 f = 0` on
  `U`.
* `AnalyticOnNhd.exists_affine_eq_iff_forall_iteratedDeriv_two_eq_zero`,
  `AnalyticOnNhd.not_exists_affine_eq_iff_exists_iteratedDeriv_two_ne_zero`: global affine and
  non-affine criteria via `iteratedDeriv 2 f`.
* `AnalyticOnNhd.eqOn_affine_of_isOpen_of_forall_iteratedDeriv_eq_zero`,
  `AnalyticOnNhd.eqOn_affine_of_forall_iteratedDeriv_eq_zero`,
  `AnalyticOnNhd.exists_affine_eqOn_iff_forall_iteratedDeriv_eq_zero`,
  `AnalyticOnNhd.exists_affine_eq_iff_forall_iteratedDeriv_eq_zero`,
  `AnalyticOnNhd.not_exists_affine_eq_iff_exists_iteratedDeriv_ne_zero`: single-point higher
  derivative characterizations of affine and non-affine analytic maps.
* `AnalyticOnNhd.exists_mul_add_eq_iff_forall_iteratedDeriv_two_eq_zero`,
  `AnalyticOnNhd.not_exists_mul_add_eq_iff_exists_iteratedDeriv_two_ne_zero`,
  `AnalyticOnNhd.exists_mul_add_eq_iff_forall_iteratedDeriv_eq_zero`,
  `AnalyticOnNhd.not_exists_mul_add_eq_iff_exists_iteratedDeriv_ne_zero`,
  `AnalyticOnNhd.not_exists_mul_eq_iff_not_exists_mul_add_eq`: scalar `a * x + b` and linear
  `a * x` (`f 0 = 0`) characterizations.
* `AnalyticAt.coeff_taylorSeries_eq_zero_iff_iteratedDeriv_eq_zero`,
  `AnalyticOnNhd.exists_mul_add_eq_iff_forall_coeff_taylorSeries_eq_zero`,
  `AnalyticOnNhd.not_exists_mul_add_eq_iff_exists_coeff_taylorSeries_ne_zero`,
  `AnalyticOnNhd.not_exists_mul_eq_iff_exists_coeff_taylorSeries_ne_zero`: formal Taylor series
  (`TauCeti.taylorSeries`) non-affinity criteria.
* `AnalyticOnNhd.exists_point_eventually_deriv_add_ne`,
  `AnalyticOnNhd.exists_pos_eq_of_eventually_shift_sub_const`: local derivative separation and local
  shift rigidity for non-affine analytic functions.
* `AnalyticOnNhd.eqOn_of_eventually_shift_sub_const`,
  `AnalyticOnNhd.eqOn_of_shift_sub_const`, `AnalyticOnNhd.eqOn_of_isOpen_shift_sub_eq`,
  `AnalyticOnNhd.eq_of_shift_eq_add`, `AnalyticOnNhd.eq_and_eq_zero_of_shift_eq_add`,
  `AnalyticOnNhd.eq_of_shift_eq_add_of_not_mul_add`,
  `AnalyticOnNhd.eq_of_shift_eq_add_of_coeff_taylorSeries_ne_zero`: connected-domain and
  full-space shift uniqueness theorems.
* `AnalyticOnNhd.cubic_shift_rigidity_witness`,
  `AnalyticOnNhd.not_exists_cubic_shift_eq_add_witness`,
  `AnalyticOnNhd.affine_shift_nonunique_witness`,
  `AnalyticOnNhd.sin_shift_nonunique_without_anchor_witness`,
  `AnalyticOnNhd.sin_shift_nonunique_disconnected_witness`: positive cubic witness and negative
  sharpness witnesses for non-affinity, base-point agreement, and connectedness.

## References

* Renato Vizuete, Julien M. Hendrickx, *Nonlinear identifiability of directed acyclic graphs
  with partial excitation and measurement*, arXiv:2409.03559 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology

namespace AnalyticOnNhd

section AffineCharacterization

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma iteratedDeriv_affine_eq_zero {a b : F} {n : ℕ} (hn : 2 ≤ n) (x : 𝕜) :
    iteratedDeriv n (fun t : 𝕜 ↦ t • a + b) x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hd1 : deriv (fun t : 𝕜 ↦ t • a + b) = fun _ ↦ a := by
    ext t
    simpa using (((hasDerivAt_id t).smul_const a).add_const b).deriv
  have hd2 : deriv (deriv (fun t : 𝕜 ↦ t • a + b)) = fun _ ↦ (0 : F) := by
    rw [hd1]
    ext t
    exact deriv_const t a
  rw [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  change deriv^[k] (deriv (deriv (fun t : 𝕜 ↦ t • a + b))) x = 0
  rw [hd2, ← iteratedDeriv_eq_iterate, iteratedDeriv_fun_const_zero]

private lemma iteratedDeriv_affine_centered_eq_zero {x₀ : 𝕜} {a b : F} {n : ℕ} (hn : 2 ≤ n)
    (x : 𝕜) :
    iteratedDeriv n (fun t : 𝕜 ↦ (t - x₀) • a + b) x = 0 := by
  have hfun : (fun t : 𝕜 ↦ (t - x₀) • a + b) = fun t ↦ t • a + (b - x₀ • a) := by
    ext t
    rw [sub_smul]
    abel
  rw [hfun]
  exact iteratedDeriv_affine_eq_zero hn x

/-- On an open preconnected subset `U ⊆ 𝕜` over `ℝ` or `ℂ`, an analytic function `f : 𝕜 → F` is
affine on `U` if and only if `iteratedDeriv 2 f` vanishes everywhere on `U`. -/
theorem exists_affine_eqOn_iff_forall_iteratedDeriv_two_eq_zero
    {f : 𝕜 → F} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) :
    (∃ a b : F, ∀ x ∈ U, f x = x • a + b) ↔ ∀ x ∈ U, iteratedDeriv 2 f x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab⟩ x hxU
    have hev : f =ᶠ[𝓝 x] fun t : 𝕜 ↦ t • a + b := by
      filter_upwards [hU_open.mem_nhds hxU] with t htU
      exact hab t htU
    rw [hev.iteratedDeriv_eq 2]
    exact iteratedDeriv_affine_eq_zero le_rfl x
  · intro h2
    have hdf_an : AnalyticOnNhd 𝕜 (deriv f) U := hf.deriv_of_isOpen hU_open
    have hdf_diff : DifferentiableOn 𝕜 (deriv f) U := hdf_an.differentiableOn
    have hd2 : U.EqOn (deriv (deriv f)) 0 := fun x hxU ↦ by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using h2 x hxU
    obtain ⟨a, ha⟩ := hU_open.exists_is_const_of_deriv_eq_zero hU_conn hdf_diff hd2
    let g : 𝕜 → F := fun t ↦ f t - t • a
    have hg_diff : DifferentiableOn 𝕜 g U :=
      hf.differentiableOn.sub ((differentiable_id.smul_const a).differentiableOn)
    have hdg : U.EqOn (deriv g) 0 := fun x hxU ↦ by
      have hfx : DifferentiableAt 𝕜 f x := (hf x hxU).differentiableAt
      have hlx : HasDerivAt (fun t : 𝕜 ↦ t • a) a x := by
        simpa using (hasDerivAt_id x).smul_const a
      change deriv (fun t ↦ f t - t • a) x = 0
      rw [deriv_fun_sub hfx hlx.differentiableAt, ha x hxU, hlx.deriv, sub_self]
    obtain ⟨b, hb⟩ := hU_open.exists_is_const_of_deriv_eq_zero hU_conn hg_diff hdg
    refine ⟨a, b, fun x hxU ↦ ?_⟩
    exact sub_eq_iff_eq_add'.mp (hb x hxU)

/-- An analytic function `f : 𝕜 → F` on `𝕜 = ℝ` or `𝕜 = ℂ` is globally affine if and only if
`iteratedDeriv 2 f` vanishes everywhere. -/
theorem exists_affine_eq_iff_forall_iteratedDeriv_two_eq_zero
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) :
    (∃ a b : F, ∀ x : 𝕜, f x = x • a + b) ↔ ∀ x : 𝕜, iteratedDeriv 2 f x = 0 := by
  simpa using hf.exists_affine_eqOn_iff_forall_iteratedDeriv_two_eq_zero
    isOpen_univ isPreconnected_univ

/-- An analytic function `f : 𝕜 → F` on `𝕜 = ℝ` or `𝕜 = ℂ` is non-affine if and only if
`iteratedDeriv 2 f` is nonzero at some point. -/
theorem not_exists_affine_eq_iff_exists_iteratedDeriv_two_ne_zero
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) :
    (¬ ∃ a b : F, ∀ x : 𝕜, f x = x • a + b) ↔ ∃ x : 𝕜, iteratedDeriv 2 f x ≠ 0 := by
  rw [hf.exists_affine_eq_iff_forall_iteratedDeriv_two_eq_zero]
  push Not
  rfl

private lemma eqOn_affine_of_contDiffAt_of_forall_iteratedDeriv_eq_zero
    {f : 𝕜 → F} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U)
    {x₀ : 𝕜} (hx₀ : x₀ ∈ U) (hf_cd : ContDiffAt 𝕜 ⊤ f x₀)
    (hvan : ∀ n ≥ 2, iteratedDeriv n f x₀ = 0) :
    ∀ x ∈ U, f x = (x - x₀) • deriv f x₀ + f x₀ := by
  let g : 𝕜 → F := fun t ↦ f t - ((t - x₀) • deriv f x₀ + f x₀)
  have hlin_cd : ContDiff 𝕜 ⊤ (fun t : 𝕜 ↦ (t - x₀) • deriv f x₀ + f x₀) :=
    ((contDiff_id.sub contDiff_const).smul contDiff_const).add contDiff_const
  have hlin_an : AnalyticOnNhd 𝕜 (fun t : 𝕜 ↦ (t - x₀) • deriv f x₀ + f x₀) univ := fun t _ ↦
    ((analyticAt_id.sub analyticAt_const).smul analyticAt_const).add analyticAt_const
  have hg_an : AnalyticOnNhd 𝕜 g U := fun t htU ↦ (hf t htU).sub (hlin_an t (mem_univ t))
  have hg_cd : ContDiffAt 𝕜 ⊤ g x₀ := hf_cd.sub hlin_cd.contDiffAt
  obtain ⟨p, r, hpr⟩ := hg_an x₀ hx₀
  let ι : F →L[𝕜] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hpr_compl : HasFPowerSeriesOnBall (ι ∘ g) (ι.compFormalMultilinearSeries p) x₀ r :=
    ι.comp_hasFPowerSeriesOnBall hpr
  have hp_zero : p = 0 := by
    funext n
    rw [← p.mkPiRing_coeff_eq n]
    have hcoeff : p.coeff n = 0 := by
      have hfact := hpr_compl.factorial_smul (1 : 𝕜) n
      have hcomp : iteratedFDeriv 𝕜 n (ι ∘ g) x₀ (fun _ : Fin n ↦ (1 : 𝕜)) =
          ι (iteratedDeriv n g x₀) := by
        rw [ι.iteratedFDeriv_comp_left hg_cd le_top]
        rfl
      have hid : iteratedDeriv n g x₀ = 0 := by
        rcases n with _ | _ | k
        · rw [iteratedDeriv_zero]
          dsimp only [g]
          rw [sub_self, zero_smul, zero_add, sub_self]
        · have hfx₀ : DifferentiableAt 𝕜 f x₀ := (hf x₀ hx₀).differentiableAt
          have hlx₀ :
              HasDerivAt (fun t : 𝕜 ↦ (t - x₀) • deriv f x₀ + f x₀) (deriv f x₀) x₀ := by
            simpa using (((hasDerivAt_id x₀).sub_const x₀).smul_const (deriv f x₀)).add_const
              (f x₀)
          rw [iteratedDeriv_succ, iteratedDeriv_zero]
          change deriv (fun t ↦ f t - ((t - x₀) • deriv f x₀ + f x₀)) x₀ = 0
          rw [deriv_fun_sub hfx₀ hlx₀.differentiableAt, hlx₀.deriv, sub_self]
        · have hge : 2 ≤ k + 2 := Nat.le_add_left 2 k
          have hf_k : ContDiffAt 𝕜 (k + 2) f x₀ := hf_cd.of_le le_top
          have hl_k : ContDiffAt 𝕜 (k + 2)
              (fun t : 𝕜 ↦ (t - x₀) • deriv f x₀ + f x₀) x₀ := hlin_cd.contDiffAt.of_le le_top
          change iteratedDeriv (k + 2) (f - fun t : 𝕜 ↦ (t - x₀) • deriv f x₀ + f x₀) x₀ = 0
          rw [iteratedDeriv_sub hf_k hl_k, hvan (k + 2) hge,
            iteratedDeriv_affine_centered_eq_zero hge, sub_zero]
      have hzero_compl : n.factorial • ι (p.coeff n) = 0 := by
        change n.factorial • ((ι.compFormalMultilinearSeries p) n fun _ ↦ 1) = 0
        rw [hfact, hcomp, hid, map_zero]
      have hcast : ((n.factorial : ℕ) : 𝕜) • ι (p.coeff n) = 0 := by
        rwa [Nat.cast_smul_eq_nsmul 𝕜]
      have hι0 : ι (p.coeff n) = 0 :=
        (smul_eq_zero.mp hcast).resolve_left (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
      exact UniformSpace.Completion.coe_injective F (by simpa [ι] using hι0)
    rw [hcoeff]
    ext
    simp
  have hev_zero : g =ᶠ[𝓝 x₀] 0 := by
    rw [hp_zero] at hpr
    exact hpr.hasFPowerSeriesAt.eventually_eq_zero
  intro x hxU
  exact sub_eq_zero.mp (hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx₀ hev_zero hxU)

/-- If `f : 𝕜 → F` is analytic on an open preconnected set `U` and all derivatives of `f` of
order `n ≥ 2` vanish at a base point `x₀ ∈ U`, then `f` equals the tangent affine map
`x ↦ (x - x₀) • deriv f x₀ + f x₀` on `U` (without assuming completeness of `F`). -/
theorem eqOn_affine_of_isOpen_of_forall_iteratedDeriv_eq_zero
    {f : 𝕜 → F} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) {x₀ : 𝕜} (hx₀ : x₀ ∈ U)
    (hvan : ∀ n ≥ 2, iteratedDeriv n f x₀ = 0) :
    ∀ x ∈ U, f x = (x - x₀) • deriv f x₀ + f x₀ :=
  eqOn_affine_of_contDiffAt_of_forall_iteratedDeriv_eq_zero hf hU_conn hx₀
    ((hf.contDiffOn hU_open.uniqueDiffOn).contDiffAt (hU_open.mem_nhds hx₀)) hvan

/-- If `f : 𝕜 → F` into a Banach space `F` is analytic on a preconnected set `U` and all
derivatives of `f` of order `n ≥ 2` vanish at a base point `x₀ ∈ U`, then `f` equals the tangent
affine map `x ↦ (x - x₀) • deriv f x₀ + f x₀` on `U`. -/
theorem eqOn_affine_of_forall_iteratedDeriv_eq_zero [CompleteSpace F]
    {f : 𝕜 → F} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U)
    {x₀ : 𝕜} (hx₀ : x₀ ∈ U) (hvan : ∀ n ≥ 2, iteratedDeriv n f x₀ = 0) :
    ∀ x ∈ U, f x = (x - x₀) • deriv f x₀ + f x₀ :=
  eqOn_affine_of_contDiffAt_of_forall_iteratedDeriv_eq_zero hf hU hx₀ (hf x₀ hx₀).contDiffAt hvan

/-- On an open preconnected set `U ⊆ 𝕜` containing `x₀`, an analytic function `f : 𝕜 → F` is
affine on `U` if and only if all derivatives `iteratedDeriv n f x₀` vanish for `n ≥ 2`. -/
theorem exists_affine_eqOn_iff_forall_iteratedDeriv_eq_zero
    {f : 𝕜 → F} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) {x₀ : 𝕜} (hx₀ : x₀ ∈ U) :
    (∃ a b : F, ∀ x ∈ U, f x = x • a + b) ↔ ∀ n ≥ 2, iteratedDeriv n f x₀ = 0 := by
  refine ⟨?_, fun hvan ↦ ?_⟩
  · rintro ⟨a, b, hab⟩ n hn
    have hev : f =ᶠ[𝓝 x₀] fun t : 𝕜 ↦ t • a + b := by
      filter_upwards [hU_open.mem_nhds hx₀] with t htU
      exact hab t htU
    rw [hev.iteratedDeriv_eq n]
    exact iteratedDeriv_affine_eq_zero hn x₀
  · refine ⟨deriv f x₀, f x₀ - x₀ • deriv f x₀, fun x hxU ↦ ?_⟩
    rw [hf.eqOn_affine_of_isOpen_of_forall_iteratedDeriv_eq_zero hU_open hU_conn hx₀ hvan x hxU,
      sub_smul]
    abel

/-- An analytic function `f : 𝕜 → F` on `𝕜 = ℝ` or `𝕜 = ℂ` is globally affine if and only if
`iteratedDeriv n f x₀ = 0` for all `n ≥ 2` at a given point `x₀`. -/
theorem exists_affine_eq_iff_forall_iteratedDeriv_eq_zero
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) (x₀ : 𝕜) :
    (∃ a b : F, ∀ x : 𝕜, f x = x • a + b) ↔ ∀ n ≥ 2, iteratedDeriv n f x₀ = 0 := by
  simpa using hf.exists_affine_eqOn_iff_forall_iteratedDeriv_eq_zero
    isOpen_univ isPreconnected_univ (mem_univ x₀)

/-- An analytic function `f : 𝕜 → F` on `𝕜 = ℝ` or `𝕜 = ℂ` is non-affine if and only if some
derivative of order `n ≥ 2` is nonzero at a given point `x₀`. -/
theorem not_exists_affine_eq_iff_exists_iteratedDeriv_ne_zero
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) (x₀ : 𝕜) :
    (¬ ∃ a b : F, ∀ x : 𝕜, f x = x • a + b) ↔ ∃ n ≥ 2, iteratedDeriv n f x₀ ≠ 0 := by
  rw [hf.exists_affine_eq_iff_forall_iteratedDeriv_eq_zero x₀]
  push Not
  rfl

private lemma exists_mul_add_iff_exists_smul_add (f : 𝕜 → 𝕜) :
    (∃ a b : 𝕜, ∀ x : 𝕜, f x = a * x + b) ↔ (∃ a b : 𝕜, ∀ x : 𝕜, f x = x • a + b) := by
  simp only [smul_eq_mul, mul_comm _ (_ : 𝕜)]

/-- Scalar affine characterization on `𝕜 = ℝ` or `𝕜 = ℂ`: an analytic function `f : 𝕜 → 𝕜` has
the form `a * x + b` if and only if `iteratedDeriv 2 f` vanishes identically. -/
theorem exists_mul_add_eq_iff_forall_iteratedDeriv_two_eq_zero
    {f : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f univ) :
    (∃ a b : 𝕜, ∀ x : 𝕜, f x = a * x + b) ↔ ∀ x : 𝕜, iteratedDeriv 2 f x = 0 :=
  (exists_mul_add_iff_exists_smul_add f).trans
    hf.exists_affine_eq_iff_forall_iteratedDeriv_two_eq_zero

/-- Scalar non-affine characterization on `𝕜 = ℝ` or `𝕜 = ℂ`: an analytic function `f : 𝕜 → 𝕜`
is non-affine if and only if `iteratedDeriv 2 f x ≠ 0` at some point `x`. -/
theorem not_exists_mul_add_eq_iff_exists_iteratedDeriv_two_ne_zero
    {f : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f univ) :
    (¬ ∃ a b : 𝕜, ∀ x : 𝕜, f x = a * x + b) ↔ ∃ x : 𝕜, iteratedDeriv 2 f x ≠ 0 := by
  rw [hf.exists_mul_add_eq_iff_forall_iteratedDeriv_two_eq_zero]
  push Not
  rfl

/-- Scalar higher-derivative affine characterization at `x₀`: an analytic function `f : 𝕜 → 𝕜`
has the form `a * x + b` if and only if `iteratedDeriv n f x₀ = 0` for all `n ≥ 2`. -/
theorem exists_mul_add_eq_iff_forall_iteratedDeriv_eq_zero
    {f : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f univ) (x₀ : 𝕜) :
    (∃ a b : 𝕜, ∀ x : 𝕜, f x = a * x + b) ↔ ∀ n ≥ 2, iteratedDeriv n f x₀ = 0 :=
  (exists_mul_add_iff_exists_smul_add f).trans
    (hf.exists_affine_eq_iff_forall_iteratedDeriv_eq_zero x₀)

/-- Scalar higher-derivative non-affine characterization at `x₀`: an analytic function `f : 𝕜 → 𝕜`
is non-affine if and only if `iteratedDeriv n f x₀ ≠ 0` for some `n ≥ 2`. -/
theorem not_exists_mul_add_eq_iff_exists_iteratedDeriv_ne_zero
    {f : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f univ) (x₀ : 𝕜) :
    (¬ ∃ a b : 𝕜, ∀ x : 𝕜, f x = a * x + b) ↔ ∃ n ≥ 2, iteratedDeriv n f x₀ ≠ 0 := by
  rw [hf.exists_mul_add_eq_iff_forall_iteratedDeriv_eq_zero x₀]
  push Not
  rfl

/-- When `f 0 = 0`, failing to be linear (`x ↦ a * x`) is equivalent to failing to be affine
(`x ↦ a * x + b`). -/
theorem not_exists_mul_eq_iff_not_exists_mul_add_eq
    {f : 𝕜 → 𝕜} (hf0 : f 0 = 0) :
    (¬ ∃ a : 𝕜, ∀ x : 𝕜, f x = a * x) ↔ ¬ ∃ a b : 𝕜, ∀ x : 𝕜, f x = a * x + b := by
  refine not_congr ⟨fun ⟨a, ha⟩ ↦ ⟨a, 0, fun x ↦ by simpa using ha x⟩, fun ⟨a, b, hab⟩ ↦ ?_⟩
  have hb : b = 0 := by simpa [hf0] using (hab 0).symm
  exact ⟨a, fun x ↦ by simpa [hb] using hab x⟩

end AffineCharacterization

end AnalyticOnNhd

namespace AnalyticAt

section TaylorBridge

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- For a scalar function `f : 𝕜 → 𝕜` analytic at `x`, the `n`-th coefficient of
`TauCeti.taylorSeries f x` vanishes if and only if `iteratedDeriv n f x = 0`. -/
theorem coeff_taylorSeries_eq_zero_iff_iteratedDeriv_eq_zero {f : 𝕜 → 𝕜} {x : 𝕜}
    (hf : AnalyticAt 𝕜 f x) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries f x) = 0 ↔ iteratedDeriv n f x = 0 := by
  rw [hf.coeff_taylorSeries_eq_iteratedDeriv_div n, div_eq_zero_iff]
  simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

end TaylorBridge

end AnalyticAt

namespace AnalyticOnNhd

section TaylorCharacterization

variable {𝕜 : Type*} [RCLike 𝕜]

/-- An analytic function `f : 𝕜 → 𝕜` is globally affine if and only if all coefficients of
`TauCeti.taylorSeries f x₀` of degree `n ≥ 2` vanish. -/
theorem exists_mul_add_eq_iff_forall_coeff_taylorSeries_eq_zero
    {f : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f univ) (x₀ : 𝕜) :
    (∃ a b : 𝕜, ∀ x : 𝕜, f x = a * x + b) ↔
      ∀ n ≥ 2, PowerSeries.coeff n (TauCeti.taylorSeries f x₀) = 0 := by
  rw [hf.exists_mul_add_eq_iff_forall_iteratedDeriv_eq_zero x₀]
  refine forall₂_congr fun n _ ↦ ?_
  exact ((hf x₀ (mem_univ x₀)).coeff_taylorSeries_eq_zero_iff_iteratedDeriv_eq_zero n).symm

/-- An analytic function `f : 𝕜 → 𝕜` is non-affine if and only if `TauCeti.taylorSeries f x₀` has
a nonzero coefficient of degree `n ≥ 2`. -/
theorem not_exists_mul_add_eq_iff_exists_coeff_taylorSeries_ne_zero
    {f : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f univ) (x₀ : 𝕜) :
    (¬ ∃ a b : 𝕜, ∀ x : 𝕜, f x = a * x + b) ↔
      ∃ n ≥ 2, PowerSeries.coeff n (TauCeti.taylorSeries f x₀) ≠ 0 := by
  rw [hf.exists_mul_add_eq_iff_forall_coeff_taylorSeries_eq_zero x₀]
  push Not
  rfl

/-- An analytic function `f : 𝕜 → 𝕜` with `f 0 = 0` is non-linear if and only if its Maclaurin
series `TauCeti.taylorSeries f 0` has a nonzero coefficient of degree `n ≥ 2`. -/
theorem not_exists_mul_eq_iff_exists_coeff_taylorSeries_ne_zero
    {f : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f univ) (hf0 : f 0 = 0) :
    (¬ ∃ a : 𝕜, ∀ x : 𝕜, f x = a * x) ↔
      ∃ n ≥ 2, PowerSeries.coeff n (TauCeti.taylorSeries f 0) ≠ 0 :=
  (not_exists_mul_eq_iff_not_exists_mul_add_eq hf0).trans
    (hf.not_exists_mul_add_eq_iff_exists_coeff_taylorSeries_ne_zero 0)

end TaylorCharacterization

section ShiftRigidity

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `f : 𝕜 → F` is analytic on `𝕜` and non-affine, then at some point `x₀ : 𝕜` the first
derivative `deriv f` is locally non-returning: `deriv f (x₀ + δ) ≠ deriv f x₀` for all
sufficiently small nonzero shifts `δ`. -/
theorem exists_point_eventually_deriv_add_ne
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) (hna : ¬ ∃ a b : F, ∀ x : 𝕜, f x = x • a + b) :
    ∃ x₀ : 𝕜, ∀ᶠ δ in 𝓝 (0 : 𝕜), δ ≠ 0 → deriv f (x₀ + δ) ≠ deriv f x₀ := by
  obtain ⟨x₀, hx₀⟩ := (hf.not_exists_affine_eq_iff_exists_iteratedDeriv_two_ne_zero).mp hna
  have hdf : DifferentiableAt 𝕜 (deriv f) x₀ :=
    ((hf.deriv_of_isOpen isOpen_univ) x₀ (mem_univ x₀)).differentiableAt
  have hd2 : deriv (deriv f) x₀ ≠ 0 := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hx₀
  have hne : ∀ᶠ z in 𝓝[≠] x₀, deriv f z ≠ deriv f x₀ :=
    hdf.hasDerivAt.eventually_ne (c := deriv f x₀) hd2
  rw [eventually_nhdsWithin_iff] at hne
  have hadd : Tendsto (fun δ : 𝕜 ↦ x₀ + δ) (𝓝 (0 : 𝕜)) (𝓝 x₀) := by
    have hcont : Continuous (fun δ : 𝕜 ↦ x₀ + δ) := continuous_const.add continuous_id
    simpa using hcont.tendsto 0
  refine ⟨x₀, ?_⟩
  filter_upwards [hadd.eventually hne] with δ hδ hδ0
  exact hδ (by simpa using hδ0)

private lemma deriv_add_eq_of_shift_sub_const {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ)
    {c d : 𝕜} {C : F} (hconst : ∀ x : 𝕜, f (x + c) - f (x + d) = C) (x₀ : 𝕜) :
    deriv f (x₀ + (c - d)) = deriv f x₀ := by
  let x : 𝕜 := x₀ - d
  have hfc : HasDerivAt (fun t : 𝕜 ↦ f (t + c)) (deriv f (x + c)) x := by
    have h1 := ((hf (x + c) (mem_univ _)).differentiableAt).hasDerivAt
    simpa [Function.comp_def] using h1.scomp x ((hasDerivAt_id x).add_const c)
  have hfd : HasDerivAt (fun t : 𝕜 ↦ f (t + d)) (deriv f (x + d)) x := by
    have h1 := ((hf (x + d) (mem_univ _)).differentiableAt).hasDerivAt
    simpa [Function.comp_def] using h1.scomp x ((hasDerivAt_id x).add_const d)
  have hdiff := hfc.sub hfd
  have hfun : ((fun t : 𝕜 ↦ f (t + c)) - fun t : 𝕜 ↦ f (t + d)) = fun _ ↦ C := funext hconst
  have hzero : deriv f (x + c) - deriv f (x + d) = 0 := by
    rw [← hdiff.deriv, hfun, deriv_const]
  have hx1 : x + c = x₀ + (c - d) := by simp only [x]; ring
  have hx2 : x + d = x₀ := by simp only [x]; ring
  rw [← hx1, ← hx2]
  exact sub_eq_zero.mp hzero

private lemma forall_shift_sub_eq_const_of_eventually {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ)
    {c d x₁ : 𝕜} {C : F} (hev : ∀ᶠ x in 𝓝 x₁, f (x + c) - f (x + d) = C) :
    ∀ x : 𝕜, f (x + c) - f (x + d) = C := by
  have : PreconnectedSpace 𝕜 := ⟨convex_univ.isPreconnected⟩
  have han1 : AnalyticOnNhd 𝕜 (fun x : 𝕜 ↦ f (x + c) - f (x + d)) univ := fun x _ ↦
    ((hf (x + c) (mem_univ _)).comp (f := fun t : 𝕜 ↦ t + c)
      (analyticAt_id.add analyticAt_const)).sub
      ((hf (x + d) (mem_univ _)).comp (f := fun t : 𝕜 ↦ t + d)
        (analyticAt_id.add analyticAt_const))
  have han2 : AnalyticOnNhd 𝕜 (fun _ : 𝕜 ↦ C) univ := fun _ _ ↦ analyticAt_const
  exact fun x ↦ congrFun (han1.eq_of_eventuallyEq han2 hev) x

/-- **Local shift rigidity**: for a non-affine analytic function `f : 𝕜 → F`, there is `ε > 0`
such that whenever `‖c - d‖ < ε` and `x ↦ f (x + c) - f (x + d)` is locally constant near some
point `x₁`, necessarily `c = d`. -/
theorem exists_pos_eq_of_eventually_shift_sub_const
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) (hna : ¬ ∃ a b : F, ∀ x : 𝕜, f x = x • a + b) :
    ∃ ε > (0 : ℝ), ∀ c d : 𝕜, ‖c - d‖ < ε →
      (∃ x₁ : 𝕜, ∃ C : F, ∀ᶠ x in 𝓝 x₁, f (x + c) - f (x + d) = C) → c = d := by
  obtain ⟨x₀, hev⟩ := hf.exists_point_eventually_deriv_add_ne hna
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  refine ⟨ε, hε, fun c d hcd ⟨x₁, C, hev_c⟩ ↦ ?_⟩
  have hglobal := forall_shift_sub_eq_const_of_eventually hf hev_c
  have hderiv := deriv_add_eq_of_shift_sub_const hf hglobal x₀
  have hmem : c - d ∈ Metric.ball (0 : 𝕜) ε := by simpa [Metric.mem_ball, dist_zero_right] using hcd
  by_contra hc_ne_d
  exact hball (c - d) hmem (sub_ne_zero.mpr hc_ne_d) hderiv

/-- **Connected-domain analytic shift uniqueness (local constancy version)**: if `f : 𝕜 → F` is
analytic on `𝕜` and non-affine, `U ⊆ E` is preconnected, `g, g' : E → 𝕜` are continuous on `U`,
`g y₀ = g' y₀` for some `y₀ ∈ U`, and for each `y ∈ U` the difference
`x ↦ f (x + g y) - f (x + g' y)` is locally constant near some point `x₁ : 𝕜`, then `g = g'` on
`U`. -/
theorem eqOn_of_eventually_shift_sub_const
    {E : Type*} [TopologicalSpace E]
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) (hna : ¬ ∃ a b : F, ∀ x : 𝕜, f x = x • a + b)
    {U : Set E} (hU : IsPreconnected U) {g g' : E → 𝕜}
    (hg : ContinuousOn g U) (hg' : ContinuousOn g' U) {y₀ : E} (hy₀ : y₀ ∈ U)
    (heq₀ : g y₀ = g' y₀)
    (hconst : ∀ y ∈ U, ∃ x₁ : 𝕜, ∃ C : F, ∀ᶠ x in 𝓝 x₁, f (x + g y) - f (x + g' y) = C) :
    EqOn g g' U := by
  obtain ⟨ε, hε, hrig⟩ := hf.exists_pos_eq_of_eventually_shift_sub_const hna
  have hU_pre : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  let Z : Set U := {y : U | g y = g' y}
  have hgU : Continuous (fun y : U ↦ g y) := continuousOn_iff_continuous_domRestrict.mp hg
  have hg'U : Continuous (fun y : U ↦ g' y) := continuousOn_iff_continuous_domRestrict.mp hg'
  have hZ_closed : IsClosed Z := isClosed_eq hgU hg'U
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro y hyZ
    have hδ_cont : Continuous (fun z : U ↦ g z - g' z) := hgU.sub hg'U
    have hmem0 : (fun z : U ↦ g z - g' z) y ∈ Metric.ball (0 : 𝕜) ε := by
      have : g y = g' y := hyZ
      simp [this, hε]
    have hnhds : (fun z : U ↦ g z - g' z) ⁻¹' Metric.ball (0 : 𝕜) ε ∈ 𝓝 y :=
      hδ_cont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hmem0)
    filter_upwards [hnhds] with z hz
    have hnorm : ‖g z - g' z‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact hrig (g z) (g' z) hnorm (hconst z z.property)
  have hZ_univ : Z = univ := IsClopen.eq_univ ⟨hZ_closed, hZ_open⟩ ⟨⟨y₀, hy₀⟩, heq₀⟩
  intro y hyU
  have : (⟨y, hyU⟩ : U) ∈ Z := by simp [hZ_univ]
  exact this

/-- **Connected-domain analytic shift uniqueness (global constancy version)**: if `f : 𝕜 → F` is
analytic on `𝕜` and non-affine, `U ⊆ E` is preconnected, `g, g' : E → 𝕜` are continuous on `U` with
`g y₀ = g' y₀` at some `y₀ ∈ U`, and for each `y ∈ U` the difference
`x ↦ f (x + g y) - f (x + g' y)` is constant on `𝕜`, then `g = g'` on `U`. -/
theorem eqOn_of_shift_sub_const
    {E : Type*} [TopologicalSpace E]
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) (hna : ¬ ∃ a b : F, ∀ x : 𝕜, f x = x • a + b)
    {U : Set E} (hU : IsPreconnected U) {g g' : E → 𝕜}
    (hg : ContinuousOn g U) (hg' : ContinuousOn g' U) {y₀ : E} (hy₀ : y₀ ∈ U)
    (heq₀ : g y₀ = g' y₀)
    (hconst : ∀ y ∈ U, ∃ C : F, ∀ x : 𝕜, f (x + g y) - f (x + g' y) = C) :
    EqOn g g' U :=
  hf.eqOn_of_eventually_shift_sub_const hna hU hg hg' hy₀ heq₀ fun y hyU ↦
    let ⟨C, hC⟩ := hconst y hyU
    ⟨0, C, Eventually.of_forall hC⟩

/-- **Connected-domain analytic shift uniqueness on a nonempty open interval/set `I ⊆ 𝕜`**: if
`f (x + g y) - f (x + g' y) = h y` for all `y ∈ U` and `x ∈ I`, then `g = g'` on `U`. -/
theorem eqOn_of_isOpen_shift_sub_eq
    {E : Type*} [TopologicalSpace E]
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) (hna : ¬ ∃ a b : F, ∀ x : 𝕜, f x = x • a + b)
    {I : Set 𝕜} (hI_open : IsOpen I) (hI_ne : I.Nonempty)
    {U : Set E} (hU : IsPreconnected U) {g g' : E → 𝕜} {h : E → F}
    (hg : ContinuousOn g U) (hg' : ContinuousOn g' U) {y₀ : E} (hy₀ : y₀ ∈ U)
    (heq₀ : g y₀ = g' y₀)
    (heq : ∀ y ∈ U, ∀ x ∈ I, f (x + g y) - f (x + g' y) = h y) :
    EqOn g g' U := by
  obtain ⟨x₁, hx₁⟩ := hI_ne
  refine hf.eqOn_of_eventually_shift_sub_const hna hU hg hg' hy₀ heq₀ fun y hyU ↦ ?_
  refine ⟨x₁, h y, ?_⟩
  filter_upwards [hI_open.mem_nhds hx₁] with x hxI
  exact heq y hyU x hxI

/-- **Full-space analytic shift uniqueness**: if `f : 𝕜 → F` is analytic on `𝕜` and non-affine,
`E` is preconnected, `g, g' : E → 𝕜` are continuous with `g y₀ = g' y₀` for some `y₀ : E`, and
`f (x + g y) = f (x + g' y) + h y` for all `x : 𝕜` and `y : E`, then `g = g'`. -/
theorem eq_of_shift_eq_add
    {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) (hna : ¬ ∃ a b : F, ∀ x : 𝕜, f x = x • a + b)
    {g g' : E → 𝕜} {h : E → F} (hg : Continuous g) (hg' : Continuous g')
    (y₀ : E) (heq₀ : g y₀ = g' y₀)
    (heq : ∀ (x : 𝕜) (y : E), f (x + g y) = f (x + g' y) + h y) :
    g = g' := by
  have heqOn : EqOn g g' univ :=
    hf.eqOn_of_shift_sub_const hna isPreconnected_univ hg.continuousOn hg'.continuousOn
      (mem_univ y₀) heq₀ fun y _ ↦ ⟨h y, fun x ↦ sub_eq_iff_eq_add'.mpr (heq x y)⟩
  ext y
  exact heqOn (mem_univ y)

/-- **Full-space analytic shift uniqueness with vanishing offset**: under the hypotheses of
`AnalyticOnNhd.eq_of_shift_eq_add`, both `g = g'` and `h = 0` hold identically. -/
theorem eq_and_eq_zero_of_shift_eq_add
    {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {f : 𝕜 → F} (hf : AnalyticOnNhd 𝕜 f univ) (hna : ¬ ∃ a b : F, ∀ x : 𝕜, f x = x • a + b)
    {g g' : E → 𝕜} {h : E → F} (hg : Continuous g) (hg' : Continuous g')
    (y₀ : E) (heq₀ : g y₀ = g' y₀)
    (heq : ∀ (x : 𝕜) (y : E), f (x + g y) = f (x + g' y) + h y) :
    g = g' ∧ h = 0 := by
  have hgg : g = g' := hf.eq_of_shift_eq_add hna hg hg' y₀ heq₀ heq
  refine ⟨hgg, funext fun y ↦ ?_⟩
  have h0 := heq 0 y
  rw [hgg] at h0
  simpa using left_eq_add.mp h0

/-- Scalar non-affine formulation of `AnalyticOnNhd.eq_and_eq_zero_of_shift_eq_add` for
`f : 𝕜 → 𝕜` avoiding `a * x + b`. -/
theorem eq_of_shift_eq_add_of_not_mul_add
    {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {f : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f univ) (hna : ¬ ∃ a b : 𝕜, ∀ x : 𝕜, f x = a * x + b)
    {g g' : E → 𝕜} {h : E → 𝕜} (hg : Continuous g) (hg' : Continuous g')
    (y₀ : E) (heq₀ : g y₀ = g' y₀)
    (heq : ∀ (x : 𝕜) (y : E), f (x + g y) = f (x + g' y) + h y) :
    g = g' ∧ h = 0 := by
  have hna' : ¬ ∃ a b : 𝕜, ∀ x : 𝕜, f x = x • a + b :=
    fun ⟨a, b, hab⟩ ↦ hna ⟨a, b, fun x ↦ by simpa [smul_eq_mul, mul_comm] using hab x⟩
  exact hf.eq_and_eq_zero_of_shift_eq_add hna' hg hg' y₀ heq₀ heq

/-- Taylor-series formulation of `AnalyticOnNhd.eq_and_eq_zero_of_shift_eq_add`: for `f : 𝕜 → 𝕜`
analytic on `𝕜` whose Taylor series at `0` has a nonzero coefficient of degree `n ≥ 2`, any
continuous shift identity `f (x + g y) = f (x + g' y) + h y` on a preconnected space `E` with
`g y₀ = g' y₀` forces `g = g'` and `h = 0`. -/
theorem eq_of_shift_eq_add_of_coeff_taylorSeries_ne_zero
    {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {f : 𝕜 → 𝕜} (hf : AnalyticOnNhd 𝕜 f univ)
    (hnz : ∃ n ≥ 2, PowerSeries.coeff n (TauCeti.taylorSeries f 0) ≠ 0)
    {g g' : E → 𝕜} {h : E → 𝕜} (hg : Continuous g) (hg' : Continuous g')
    (y₀ : E) (heq₀ : g y₀ = g' y₀)
    (heq : ∀ (x : 𝕜) (y : E), f (x + g y) = f (x + g' y) + h y) :
    g = g' ∧ h = 0 :=
  hf.eq_of_shift_eq_add_of_not_mul_add
    ((hf.not_exists_mul_add_eq_iff_exists_coeff_taylorSeries_ne_zero 0).mpr hnz)
    hg hg' y₀ heq₀ heq

end ShiftRigidity

section Witnesses

private lemma analyticOnNhd_pow_three : AnalyticOnNhd ℝ (fun x : ℝ ↦ x ^ 3) univ :=
  fun _ _ ↦ analyticAt_id.pow 3

private lemma not_exists_mul_add_pow_three :
    ¬ ∃ a b : ℝ, ∀ x : ℝ, x ^ 3 = a * x + b := by
  rintro ⟨a, b, hab⟩
  have h0 : (0 : ℝ) ^ 3 = a * 0 + b := hab 0
  have h1 : (1 : ℝ) ^ 3 = a * 1 + b := hab 1
  have h2 : (2 : ℝ) ^ 3 = a * 2 + b := hab 2
  linarith

/-- Positive witness: `f x = x ^ 3` is real-analytic and non-affine on `ℝ`, so any continuous
`g, g' : ℝ → ℝ` with `g 0 = g' 0` and `(x + g y) ^ 3 = (x + g' y) ^ 3 + h y` must satisfy
`g = g'` and `h = 0`. -/
theorem cubic_shift_rigidity_witness
    {g g' h : ℝ → ℝ} (hg : Continuous g) (hg' : Continuous g') (heq₀ : g 0 = g' 0)
    (heq : ∀ x y : ℝ, (x + g y) ^ 3 = (x + g' y) ^ 3 + h y) :
    g = g' ∧ h = 0 :=
  analyticOnNhd_pow_three.eq_of_shift_eq_add_of_not_mul_add
    not_exists_mul_add_pow_three hg hg' 0 heq₀ heq

/-- Positive witness (concrete obstruction): for `f x = x ^ 3`, the shift `g y = y` and `g' y = 0`
cannot make `(x + y) ^ 3 - x ^ 3` independent of `x`. -/
theorem not_exists_cubic_shift_eq_add_witness :
    ¬ ∃ h : ℝ → ℝ, ∀ x y : ℝ, (x + y) ^ 3 = x ^ 3 + h y := by
  rintro ⟨h, hh⟩
  have hgg := (cubic_shift_rigidity_witness continuous_id continuous_const rfl
    (fun x y ↦ by simpa using hh x y)).1
  have h1 : (1 : ℝ) = 0 := congrFun hgg 1
  norm_num at h1

/-- Negative sharpness witness for the non-affinity hypothesis: for the affine function
`f x = 2 * x`, the distinct continuous shifts `g y = y` and `g' y = 0` agree at `0` and satisfy
`f (x + g y) = f (x + g' y) + 2 * y` identically. -/
theorem affine_shift_nonunique_witness :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ 2 * x) univ ∧
      Continuous (fun y : ℝ ↦ y) ∧
      Continuous (fun _ : ℝ ↦ (0 : ℝ)) ∧
      (fun y : ℝ ↦ y) (0 : ℝ) = (fun _ : ℝ ↦ (0 : ℝ)) 0 ∧
      (∀ x y : ℝ, 2 * (x + y) = 2 * (x + 0) + 2 * y) ∧
      (fun y : ℝ ↦ y) ≠ (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨fun _ _ ↦ analyticAt_const.mul analyticAt_id, continuous_id, continuous_const,
    rfl, fun x y ↦ by ring, fun h ↦ ?_⟩
  have h1 : (1 : ℝ) = 0 := congrFun h 1
  norm_num at h1

private lemma not_exists_mul_add_sin :
    ¬ ∃ a b : ℝ, ∀ x : ℝ, Real.sin x = a * x + b := by
  rintro ⟨a, b, hab⟩
  have h0 : 0 = b := by simpa using hab 0
  have hpi : 0 = a * Real.pi + b := by simpa using hab Real.pi
  have hhalf : 1 = a * (Real.pi / 2) + b := by simpa using hab (Real.pi / 2)
  linarith

/-- Negative sharpness witness for base-point agreement `g y₀ = g' y₀`: `Real.sin` is real-analytic
and non-affine on `ℝ`, yet the distinct constant shifts `g y = 2 * Real.pi` and `g' y = 0` satisfy
`Real.sin (x + g y) = Real.sin (x + g' y) + 0` identically on `ℝ`. -/
theorem sin_shift_nonunique_without_anchor_witness :
    AnalyticOnNhd ℝ Real.sin univ ∧
      (¬ ∃ a b : ℝ, ∀ x : ℝ, Real.sin x = a * x + b) ∧
      Continuous (fun _ : ℝ ↦ 2 * Real.pi) ∧
      Continuous (fun _ : ℝ ↦ (0 : ℝ)) ∧
      (∀ x _ : ℝ, Real.sin (x + 2 * Real.pi) = Real.sin (x + 0) + 0) ∧
      (fun _ : ℝ ↦ 2 * Real.pi) ≠ (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨Real.analyticOnNhd_sin, not_exists_mul_add_sin, continuous_const, continuous_const,
    fun x _ ↦ ?_, fun h ↦ ?_⟩
  · simp [Real.sin_add_two_pi]
  · have h0 : 2 * Real.pi = 0 := congrFun h 0
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith

/-- Negative sharpness witness for connectedness of `U`: on the disconnected two-point set
`U = {0, 2 * Real.pi} ⊆ ℝ`, `Real.sin` is analytic and non-affine, `g y = y` and `g' y = 0` are
continuous on `U` and agree at `0 ∈ U`, and `Real.sin (x + g y) - Real.sin (x + g' y) = 0` for all
`y ∈ U` and `x ∈ ℝ`, yet `¬ EqOn g g' U`. -/
theorem sin_shift_nonunique_disconnected_witness :
    let U : Set ℝ := {0, 2 * Real.pi}
    let g : ℝ → ℝ := fun y ↦ y
    let g' : ℝ → ℝ := fun _ ↦ 0
    AnalyticOnNhd ℝ Real.sin univ ∧
      (¬ ∃ a b : ℝ, ∀ x : ℝ, Real.sin x = a * x + b) ∧
      ContinuousOn g U ∧ ContinuousOn g' U ∧ (0 : ℝ) ∈ U ∧ g 0 = g' 0 ∧
      (∀ y ∈ U, ∀ x : ℝ, Real.sin (x + g y) - Real.sin (x + g' y) = 0) ∧
      ¬ EqOn g g' U := by
  intro U g g'
  refine ⟨Real.analyticOnNhd_sin, not_exists_mul_add_sin, continuous_id.continuousOn,
    continuous_const.continuousOn, by simp [U], rfl, fun y hy x ↦ ?_, fun heq ↦ ?_⟩
  · rcases hy with rfl | rfl
    · simp [g, g']
    · simp [g, g', Real.sin_add_two_pi]
  · have h2pi : 2 * Real.pi ∈ U := by simp [U]
    have hzero : 2 * Real.pi = 0 := heq h2pi
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    linarith

end Witnesses

end AnalyticOnNhd
