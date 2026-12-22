module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Radó's Theorem in One and Several Complex Variables

This module proves **Radó's theorem** under standard Lean axioms in one and several complex
variables and on finite-dimensional complex normed spaces: if a map `f : E → F` on an open subset
`D ⊆ E` is continuous on `D` and complex differentiable on the nonvanishing locus
`{z ∈ D | f z ≠ 0} = D \ f ⁻¹' {0}`, then `f` is complex differentiable and complex analytic
throughout `D`.

## Mathematical overview

1. **One-variable Kaufman–Poisson–Wirtinger argument**: After affine rescaling and norm
   normalization to `closedBall (0 : ℂ) 1`, let `Ω := {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}`. When `Ω`
   is nonempty, Kaufman's maximum-modulus test against `z ↦ f z * (z - a)⁻¹ ^ n` rules out points
   of `ball (0 : ℂ) 1 \ closure Ω`, showing that `Ω` is dense in `ball (0 : ℂ) 1`. Comparing `f`
   with the Herglotz–Riesz integral `G` of its boundary real part via the family
   `w ↦ f w * exp (n * (f w - G w))` on concentric subdiscs (using Schwarz boundary continuity of
   the planar Poisson integral `TauCeti.tendsto_planarPoissonIntegral`) identifies `(f w).re` and
   `(f w).im` on `ball (0 : ℂ) 1` as real parts of analytic functions. Consequently `f` is `C^∞`
   over `ℝ` on `ball (0 : ℂ) 1`; its conjugate Wirtinger derivative `TauCeti.conjWirtingerDeriv f`
   is continuous on `ball (0 : ℂ) 1` and vanishes on dense `Ω`, hence vanishes everywhere on
   `ball (0 : ℂ) 1`, yielding complex differentiability by
   `TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero`.
2. **Several variables and finite-dimensional normed spaces**: Slicing along coordinate lines in
   `ι → ℂ` (`[Fintype ι]` / `[Finite ι]`) and applying Osgood's lemma
   (`ContinuousOn.analyticOnNhd_of_differentiableAt_update`) lifts Radó's theorem to finite
   products of `ℂ`; transporting along finite-dimensional bases of `E` and `F` extends the theorem
   to arbitrary finite-dimensional complex normed spaces.
3. **Connected vanishing and sharpness**: Combining Radó's theorem with the analytic identity
   principle yields global vanishing on preconnected open domains from vanishing on a nonempty open
   subset, while explicit planar examples certify the necessity of continuity on `U` and of
   complex differentiability throughout `{z ∈ U | f z ≠ 0}`.

## Main declarations

* `Complex.differentiableOn_of_continuousOn_of_differentiableOn_ne_zero_1d`,
  `Complex.analyticOnNhd_of_continuousOn_of_differentiableOn_ne_zero_1d`,
  `Complex.differentiableOn_of_continuousOn_of_differentiableOn_compl_zero_complex`: one-variable
  Radó's theorem on an open subset `U : Set ℂ`.
* `Complex.analyticOnNhd_of_continuousOn_of_differentiableOn_ne_zero_pi`,
  `Complex.differentiableOn_of_continuousOn_of_differentiableOn_ne_zero_pi`: multivariate Radó's
  theorem on open subsets of `ι → ℂ` (`[Fintype ι]` / `[Finite ι]`).
* `Complex.differentiableOn_of_continuousOn_of_differentiableOn_ne_zero`,
  `Complex.analyticOnNhd_of_continuousOn_of_differentiableOn_ne_zero`,
  `Complex.differentiableOn_of_continuousOn_of_differentiableOn_compl_zero`,
  `Complex.analyticOnNhd_of_continuousOn_of_differentiableOn_compl_zero`,
  `Complex.differentiableOn_pi_of_continuousOn_of_differentiableOn_compl_zero`,
  `Complex.analyticOnNhd_pi_of_continuousOn_of_differentiableOn_compl_zero`: Radó's theorem between
  finite-dimensional complex normed spaces and between `Fin n → ℂ` and `Fin m → ℂ`.
* `Complex.eqOn_zero_of_continuousOn_of_differentiableOn_ne_zero`: global vanishing on open
  preconnected domains from vanishing on a nonempty open subset under Radó's hypotheses.
* `Complex.differentiableOn_ne_zero_and_not_differentiableOn_if_inv`,
  `Complex.continuous_and_differentiableOn_ball_and_not_differentiableOn_max_norm_sub`: sharpness
  of the continuity hypothesis and of off-zero holomorphicity in Radó's theorem.

## References

* Anand Chavan, *Rigidity of Kobayashi isometries of a class of 2-dimensional Lempert
  manifolds*, arXiv:2509.05480 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology ContDiff

namespace Complex

/-! ### Private helpers for the unit-disc Kaufman–Poisson–Wirtinger argument -/

/-- The nonvanishing locus `{z ∈ U | f z ≠ 0}` of a map continuous on an open set `U` is open. -/
private lemma isOpen_ne_zero_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] [Zero Y] {U : Set X} {f : X → Y}
    (hU : IsOpen U) (hcont : ContinuousOn f U) :
    IsOpen {z ∈ U | f z ≠ 0} :=
  hcont.isOpen_inter_preimage hU isOpen_compl_singleton

/-- **Kaufman's density step**: if `f : ℂ → ℂ` is continuous and bounded by `1` on
`closedBall 0 1`, complex differentiable on `Ω := {z ∈ ball 0 1 | f z ≠ 0}`, and `Ω` is nonempty,
then `ball 0 1 ⊆ closure Ω`. -/
private lemma ball_subset_closure_ne_zero_of_rado {f : ℂ → ℂ}
    (hcont : ContinuousOn f (closedBall 0 1))
    (hbdd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hholo : DifferentiableOn ℂ f {z ∈ ball (0 : ℂ) 1 | f z ≠ 0})
    (hne : {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}.Nonempty) :
    ball (0 : ℂ) 1 ⊆ closure {z ∈ ball (0 : ℂ) 1 | f z ≠ 0} := by
  set Ω : Set ℂ := {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}
  obtain ⟨z₀, hz₀⟩ := hne
  have hΩ_open : IsOpen Ω :=
    isOpen_ne_zero_of_continuousOn isOpen_ball (hcont.mono ball_subset_closedBall)
  have hΩ_cl_sub : closure Ω ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (fun _ hz ↦ ball_subset_closedBall hz.1) isClosed_closedBall
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball.subset fun _ hz ↦ hz.1
  intro a₀ ha₀_ball
  by_contra ha₀_not_cl
  let γ : ℝ → ℂ := fun t ↦ (1 - t : ℝ) • a₀ + t • z₀
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_zero : γ 0 = a₀ := by simp [γ]
  have hγ_one : γ 1 = z₀ := by simp [γ]
  have hγ_sub : ∀ t s : ℝ, γ t - γ s = (t - s : ℝ) • (z₀ - a₀) := fun t s ↦ by
    simp only [γ]
    module
  have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := by
    intro t ⟨ht₀, ht₁⟩
    have ha₀_lt : ‖a₀‖ < 1 := mem_ball_zero_iff.mp ha₀_ball
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀.1
    rw [mem_ball_zero_iff]
    calc
      ‖(1 - t : ℝ) • a₀ + t • z₀‖ ≤ ‖(1 - t : ℝ) • a₀‖ + ‖t • z₀‖ := norm_add_le _ _
      _ = |1 - t| * ‖a₀‖ + |t| * ‖z₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (1 - t) * ‖a₀‖ + t * ‖z₀‖ := by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg ht₀]
      _ < (1 - t) * 1 + t * 1 := by
        rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
        · linarith
        · nlinarith
      _ = 1 := by ring
  set S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ closure Ω}
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [hγ_one] using subset_closure hz₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_closure.preimage hγ_cont)
  set t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 ?_
    intro ht₀_eq
    exact ha₀_not_cl (by simpa [← ht₀_eq, hγ_zero] using ht₀_mem.2)
  set p : ℂ := γ t₀
  have hp_cl : p ∈ closure Ω := ht₀_mem.2
  have hp_lt : ‖p‖ < 1 := mem_ball_zero_iff.mp (hγ_ball t₀ ht₀_mem.1)
  set δ : ℝ := (1 - ‖p‖) / 3
  have hδ_pos : 0 < δ := by positivity
  set t : ℝ := max 0 (t₀ - δ / (‖z₀ - a₀‖ + 1))
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  have ht_lt_t₀ : t < t₀ := max_lt ht₀_pos (sub_lt_self t₀ (by positivity))
  have ht_le_one : t ≤ 1 := ht_lt_t₀.le.trans ht₀_mem.1.2
  set a : ℂ := γ t
  have ha_not_cl : a ∉ closure Ω := by
    intro ha_cl
    exact ht_lt_t₀.not_ge (csInf_le hS_bdd ⟨⟨ht_nonneg, ht_le_one⟩, ha_cl⟩)
  have hpa_lt : ‖p - a‖ < δ := by
    have hdiff_le : t₀ - t ≤ δ / (‖z₀ - a₀‖ + 1) := by
      have : t₀ - δ / (‖z₀ - a₀‖ + 1) ≤ t := le_max_right _ _
      linarith
    have h1 : ‖p - a‖ = (t₀ - t) * ‖z₀ - a₀‖ := by
      rw [show p - a = (t₀ - t) • (z₀ - a₀) from hγ_sub t₀ t, norm_smul, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr ht_lt_t₀)]
    have h2 : (t₀ - t) * ‖z₀ - a₀‖ ≤ (δ / (‖z₀ - a₀‖ + 1)) * ‖z₀ - a₀‖ :=
      mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg _)
    have h3 : (δ / (‖z₀ - a₀‖ + 1)) * ‖z₀ - a₀‖ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨z₁, hz₁_Ω, hz₁p⟩ := Metric.mem_closure_iff.mp hp_cl δ hδ_pos
  rw [dist_comm, dist_eq_norm] at hz₁p
  have hz₁a_lt : ‖z₁ - a‖ < 2 * δ := by
    calc
      ‖z₁ - a‖ = ‖(z₁ - p) + (p - a)‖ := by ring_nf
      _ ≤ ‖z₁ - p‖ + ‖p - a‖ := norm_add_le _ _
      _ < δ + δ := add_lt_add hz₁p hpa_lt
      _ = 2 * δ := by ring
  have ha_norm : 2 * δ < 1 - ‖a‖ := by
    have hap : ‖a‖ ≤ ‖p‖ + ‖p - a‖ := by
      calc
        ‖a‖ = ‖p - (p - a)‖ := by ring_nf
        _ ≤ ‖p‖ + ‖p - a‖ := norm_sub_le _ _
    have : 1 - ‖p‖ = 3 * δ := by ring
    linarith
  have h1a_pos : 0 < 1 - ‖a‖ := by linarith
  have hz₁a_ne : z₁ - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha_not_cl (h ▸ subset_closure hz₁_Ω)
  have hz₁a_pos : 0 < ‖z₁ - a‖ := norm_pos_iff.mpr hz₁a_ne
  set q : ℝ := ‖z₁ - a‖ / (1 - ‖a‖)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := (div_lt_one h1a_pos).mpr (hz₁a_lt.trans ha_norm)
  have hbound : ∀ n : ℕ, ‖f z₁‖ ≤ q ^ n := by
    intro n
    let g : ℂ → ℂ := fun z ↦ f z * (z - a)⁻¹ ^ n
    have hsub_ne : ∀ z ∈ closure Ω, z - a ≠ 0 :=
      fun z hz h0 ↦ ha_not_cl (sub_eq_zero.mp h0 ▸ hz)
    have hg_diff : DifferentiableOn ℂ g Ω := by
      refine hholo.mul ?_
      exact ((differentiableOn_id.sub_const a).inv
        (fun z hz ↦ hsub_ne z (subset_closure hz))).pow n
    have hg_cont : ContinuousOn g (closure Ω) := by
      refine (hcont.mono hΩ_cl_sub).mul ?_
      exact ((continuousOn_id.sub continuousOn_const).inv₀ hsub_ne).pow n
    have hg_dc : DiffContOnCl ℂ g Ω := ⟨hg_diff, hg_cont⟩
    have hg_front : ∀ ζ ∈ frontier Ω, ‖g ζ‖ ≤ (1 - ‖a‖)⁻¹ ^ n := by
      intro ζ hζ
      have hζ_cl : ζ ∈ closure Ω := hζ.1
      have hζ_not_Ω : ζ ∉ Ω := by
        simpa [hΩ_open.interior_eq] using hζ.2
      have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp (hΩ_cl_sub hζ_cl)
      rcases lt_or_eq_of_le hζ_le with hζ_lt | hζ_eq
      · have hfζ : f ζ = 0 := by
          by_contra hne0
          exact hζ_not_Ω ⟨mem_ball_zero_iff.mpr hζ_lt, hne0⟩
        simp only [g, hfζ, zero_mul, norm_zero]
        positivity
      · have hdist : 1 - ‖a‖ ≤ ‖ζ - a‖ := by
          have := norm_sub_norm_le ζ a
          linarith
        have hinv : ‖ζ - a‖⁻¹ ≤ (1 - ‖a‖)⁻¹ := inv_anti₀ h1a_pos hdist
        simp only [g, norm_mul, norm_pow, norm_inv]
        calc
          ‖f ζ‖ * ‖ζ - a‖⁻¹ ^ n ≤ 1 * (1 - ‖a‖)⁻¹ ^ n :=
            mul_le_mul (hbdd ζ (hΩ_cl_sub hζ_cl))
              (pow_le_pow_left₀ (by positivity) hinv n) (by positivity) zero_le_one
          _ = (1 - ‖a‖)⁻¹ ^ n := one_mul _
    have hmax := norm_le_of_forall_mem_frontier_norm_le hΩ_bdd hg_dc hg_front
      (subset_closure hz₁_Ω)
    simp only [g, norm_mul, norm_pow, norm_inv] at hmax
    calc
      ‖f z₁‖ = (‖f z₁‖ * ‖z₁ - a‖⁻¹ ^ n) * ‖z₁ - a‖ ^ n := by
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz₁a_pos.ne', one_pow, mul_one]
      _ ≤ (1 - ‖a‖)⁻¹ ^ n * ‖z₁ - a‖ ^ n :=
        mul_le_mul_of_nonneg_right hmax (pow_nonneg hz₁a_pos.le n)
      _ = q ^ n := by
        rw [← mul_pow]
        congr 1
        simp only [q]
        ring
  have hf_le_zero : ‖f z₁‖ ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one)
      (Eventually.of_forall hbound)
  exact hz₁_Ω.2 (norm_le_zero_iff.mp hf_le_zero)

/-- The Herglotz–Riesz integral on the unit circle of real boundary data `g : ℂ → ℝ`. -/
private noncomputable def unitHerglotz (g : ℂ → ℝ) (w : ℂ) : ℂ :=
  Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (g ζ : ℂ)) 0 1

private lemma analyticOnNhd_unitHerglotz {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall 0 1)) :
    AnalyticOnNhd ℂ (unitHerglotz g) (ball 0 1) := by
  have hgC : CircleIntegrable (fun ζ ↦ (g ζ : ℂ)) 0 1 :=
    (continuous_ofReal.comp_continuousOn (hg.mono sphere_subset_closedBall)).circleIntegrable
      zero_le_one
  refine (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgC).mono ?_
  intro w hw hws
  rw [abs_one, mem_sphere_zero_iff_norm] at hws
  exact (mem_ball_zero_iff.mp hw).ne hws

private lemma re_unitHerglotz_eq_planarPoissonIntegral {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall 0 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (unitHerglotz g w).re = TauCeti.planarPoissonIntegral g 0 1 w := by
  have hgi : CircleIntegrable g 0 1 :=
    (hg.mono sphere_subset_closedBall).circleIntegrable zero_le_one
  have hws : w ∉ sphere (0 : ℂ) |1| := by
    rw [abs_one, mem_sphere_zero_iff_norm]
    exact (mem_ball_zero_iff.mp hw).ne
  rw [unitHerglotz, re_circleAverage_herglotzRieszKernel_smul hgi hws,
    TauCeti.planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]

/-- **Schwarz boundary continuity** on the closed unit disc: extending `(unitHerglotz g w).re` by
`g w` on the unit circle produces a function continuous on `closedBall (0 : ℂ) 1`. -/
private lemma continuousOn_closedBall_poissonExtension {g : ℂ → ℝ}
    (hg : ContinuousOn g (closedBall 0 1)) :
    ContinuousOn (fun w : ℂ ↦ if ‖w‖ < 1 then (unitHerglotz g w).re else g w)
      (closedBall 0 1) := by
  set u : ℂ → ℝ := fun w ↦ if ‖w‖ < 1 then (unitHerglotz g w).re else g w
  have hG_an : AnalyticOnNhd ℂ (unitHerglotz g) (ball 0 1) := analyticOnNhd_unitHerglotz hg
  intro z hz
  have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  rcases lt_or_eq_of_le hz_le with hz_lt | hz_eq
  · have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt
    have heq : u =ᶠ[𝓝 z] fun w ↦ (unitHerglotz g w).re := by
      filter_upwards [isOpen_ball.mem_nhds hz_ball] with w hw
      simp [u, mem_ball_zero_iff.mp hw]
    exact ((continuous_re.continuousAt.comp (hG_an z hz_ball).continuousAt).congr
      heq.symm).continuousWithinAt
  · have huz : u z = g z := by simp [u, hz_eq]
    have hz_sph : z ∈ sphere (0 : ℂ) |1| := by simp [hz_eq]
    have hg_sph : ContinuousOn g (sphere 0 |1|) := by
      simpa only [abs_one] using hg.mono sphere_subset_closedBall
    have hball_lim : Tendsto u (𝓝[ball (0 : ℂ) 1] z) (𝓝 (u z)) := by
      have hp := TauCeti.tendsto_planarPoissonIntegral hg_sph hz_sph
      rw [abs_one, ← huz] at hp
      refine hp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [← re_unitHerglotz_eq_planarPoissonIntegral hg hw]
      simp [u, mem_ball_zero_iff.mp hw]
    have hsph_lim : Tendsto u (𝓝[sphere (0 : ℂ) 1] z) (𝓝 (u z)) := by
      have hg_at : Tendsto g (𝓝[sphere (0 : ℂ) 1] z) (𝓝 (u z)) := by
        rw [huz]
        exact (hg.mono sphere_subset_closedBall) z (mem_sphere_zero_iff_norm.mpr hz_eq)
      refine hg_at.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [mem_sphere_zero_iff_norm] at hw
      simp [u, hw]
    have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 ∪ sphere (0 : ℂ) 1 := by
      intro w hw
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with hlt | heq
      · exact Or.inl (mem_ball_zero_iff.mpr hlt)
      · exact Or.inr (mem_sphere_zero_iff_norm.mpr heq)
    rw [ContinuousWithinAt]
    exact (hball_lim.sup hsph_lim).mono_left
      ((nhdsWithin_mono z hsub).trans_eq (nhdsWithin_union z _ _))

/-- **Subharmonic/exponential comparison step**: on `Ω := {z ∈ ball 0 1 | f z ≠ 0}`, the real part
of `f` is bounded above by the real part of the Herglotz–Riesz integral of `(f ·).re`. -/
private lemma re_le_unitHerglotz_of_rado {f : ℂ → ℂ}
    (hcont : ContinuousOn f (closedBall 0 1))
    (hbdd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hholo : DifferentiableOn ℂ f {z ∈ ball (0 : ℂ) 1 | f z ≠ 0})
    {w₀ : ℂ} (hw₀ : w₀ ∈ {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}) :
    (f w₀).re ≤ (unitHerglotz (fun ζ ↦ (f ζ).re) w₀).re := by
  set Ω : Set ℂ := {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}
  have hΩ_open : IsOpen Ω :=
    isOpen_ne_zero_of_continuousOn isOpen_ball (hcont.mono ball_subset_closedBall)
  set u_bd : ℂ → ℝ := fun z ↦ (f z).re
  have hu_bd_cont : ContinuousOn u_bd (closedBall 0 1) := continuous_re.comp_continuousOn hcont
  set G : ℂ → ℂ := unitHerglotz u_bd
  have hG_an : AnalyticOnNhd ℂ G (ball 0 1) := analyticOnNhd_unitHerglotz hu_bd_cont
  set u : ℂ → ℝ := fun w ↦ if ‖w‖ < 1 then (G w).re else u_bd w
  have hu_cont : ContinuousOn u (closedBall 0 1) :=
    continuousOn_closedBall_poissonExtension hu_bd_cont
  by_contra h_gt
  push Not at h_gt
  set ε : ℝ := ((f w₀).re - (G w₀).re) / 2 with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; linarith
  have hdiff_cont : ContinuousOn (fun z ↦ u_bd z - u z) (closedBall 0 1) := hu_bd_cont.sub hu_cont
  have hunif := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hdiff_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη_pos, hη⟩ := hunif ε hε_pos
  have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀.1
  set r : ℝ := max ((‖w₀‖ + 1) / 2) (1 - η / 2)
  have hr_gt_w₀ : ‖w₀‖ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_pos : 0 < r := (norm_nonneg w₀).trans_lt hr_gt_w₀
  have hr_lt_one : r < 1 := max_lt (by linarith) (by linarith)
  have hr_eta : 1 - r < η := by
    have : 1 - η / 2 ≤ r := le_max_right _ _
    linarith
  have hsphere_le : ∀ ζ ∈ sphere (0 : ℂ) r, (f ζ).re - (G ζ).re ≤ ε := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    let ζ' : ℂ := (r : ℂ)⁻¹ * ζ
    have hrC_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
    have hζ'_norm : ‖ζ'‖ = 1 := by
      simp [ζ', abs_of_pos hr_pos, hζ_norm, inv_mul_cancel₀ hr_pos.ne']
    have hζ_cb : ζ ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hζ_norm]
      exact hr_lt_one.le
    have hζ'_cb : ζ' ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, hζ'_norm]
    have hdist : dist ζ ζ' < η := by
      have hsub_eq : ζ - ζ' = ((r - 1 : ℝ) : ℂ) * ζ' := by
        simp only [ζ', ofReal_sub, ofReal_one, sub_mul, one_mul]
        rw [← mul_assoc, mul_inv_cancel₀ hrC_ne, one_mul]
      rw [dist_eq_norm, hsub_eq, norm_mul, norm_real, Real.norm_eq_abs, hζ'_norm, mul_one,
        abs_of_neg (sub_neg.mpr hr_lt_one)]
      linarith
    have hclose := hη ζ hζ_cb ζ' hζ'_cb hdist
    have huζ' : u_bd ζ' - u ζ' = 0 := by
      simp [u, hζ'_norm]
    have huζ : u_bd ζ - u ζ = (f ζ).re - (G ζ).re := by
      have hlt : ‖ζ‖ < 1 := hζ_norm ▸ hr_lt_one
      simp [u, u_bd, hlt]
    rw [Real.dist_eq, huζ', sub_zero, huζ] at hclose
    exact (le_abs_self _).trans hclose.le
  set Ω_r : Set ℂ := Ω ∩ ball (0 : ℂ) r
  have hΩr_open : IsOpen Ω_r := hΩ_open.inter isOpen_ball
  have hΩr_bdd : Bornology.IsBounded Ω_r := isBounded_ball.subset inter_subset_right
  have hΩr_cl_sub : closure Ω_r ⊆ closedBall (0 : ℂ) r :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hcb_sub_ball : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr_lt_one
  have hw₀_Ωr : w₀ ∈ Ω_r := ⟨hw₀, mem_ball_zero_iff.mpr hr_gt_w₀⟩
  have hexp_bound : ∀ n : ℕ, ‖f w₀‖ * Real.exp ((n : ℝ) * ε) ≤ 1 := by
    intro n
    let k : ℂ → ℂ := fun w ↦ f w * exp ((n : ℂ) * (f w - G w))
    have hk_diff : DifferentiableOn ℂ k Ω_r := by
      have hf_d : DifferentiableOn ℂ f Ω_r := hholo.mono inter_subset_left
      have hG_d : DifferentiableOn ℂ G Ω_r :=
        (hG_an.mono (inter_subset_right.trans (ball_subset_ball hr_lt_one.le))).differentiableOn
      exact hf_d.mul (((hf_d.sub hG_d).const_mul (n : ℂ)).cexp)
    have hk_cont : ContinuousOn k (closure Ω_r) := by
      have hf_c : ContinuousOn f (closure Ω_r) :=
        hcont.mono (hΩr_cl_sub.trans (hcb_sub_ball.trans ball_subset_closedBall))
      have hG_c : ContinuousOn G (closure Ω_r) :=
        hG_an.continuousOn.mono (hΩr_cl_sub.trans hcb_sub_ball)
      exact hf_c.mul (continuous_exp.comp_continuousOn (continuousOn_const.mul (hf_c.sub hG_c)))
    have hk_dc : DiffContOnCl ℂ k Ω_r := ⟨hk_diff, hk_cont⟩
    have hk_front : ∀ ζ ∈ frontier Ω_r, ‖k ζ‖ ≤ Real.exp ((n : ℝ) * ε) := by
      intro ζ hζ
      have hζ_cl : ζ ∈ closure Ω_r := hζ.1
      have hζ_not : ζ ∉ Ω_r := by simpa [hΩr_open.interior_eq] using hζ.2
      have hζ_le : ‖ζ‖ ≤ r := mem_closedBall_zero_iff.mp (hΩr_cl_sub hζ_cl)
      rcases lt_or_eq_of_le hζ_le with hζ_lt | hζ_eq
      · have hζ_ball_r : ζ ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hζ_lt
        have hζ_ball_1 : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hζ_lt.trans hr_lt_one)
        have hfζ : f ζ = 0 := by
          by_contra hne0
          exact hζ_not ⟨⟨hζ_ball_1, hne0⟩, hζ_ball_r⟩
        simp only [k, hfζ, zero_mul, norm_zero]
        exact (Real.exp_pos _).le
      · have hζ_sph : ζ ∈ sphere (0 : ℂ) r := mem_sphere_zero_iff_norm.mpr hζ_eq
        have hζ_cb1 : ζ ∈ closedBall (0 : ℂ) 1 :=
          ball_subset_closedBall (hcb_sub_ball (hΩr_cl_sub hζ_cl))
        have hexp_re : ((n : ℂ) * (f ζ - G ζ)).re = (n : ℝ) * ((f ζ).re - (G ζ).re) := by simp
        simp only [k, norm_mul, norm_exp, hexp_re]
        calc
          ‖f ζ‖ * Real.exp ((n : ℝ) * ((f ζ).re - (G ζ).re))
              ≤ 1 * Real.exp ((n : ℝ) * ε) := by
            refine mul_le_mul (hbdd ζ hζ_cb1) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
              zero_le_one
            exact mul_le_mul_of_nonneg_left (hsphere_le ζ hζ_sph) (Nat.cast_nonneg n)
          _ = Real.exp ((n : ℝ) * ε) := one_mul _
    have hmax := norm_le_of_forall_mem_frontier_norm_le hΩr_bdd hk_dc hk_front
      (subset_closure hw₀_Ωr)
    have hexp_w₀ : ((n : ℂ) * (f w₀ - G w₀)).re = (n : ℝ) * (2 * ε) := by
      have : (f w₀).re - (G w₀).re = 2 * ε := by rw [hε_def]; ring
      simp [this]
    simp only [k, norm_mul, norm_exp, hexp_w₀] at hmax
    have hsplit : Real.exp ((n : ℝ) * (2 * ε)) =
        Real.exp ((n : ℝ) * ε) * Real.exp ((n : ℝ) * ε) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hsplit, ← mul_assoc] at hmax
    have hexp_pos : 0 < Real.exp ((n : ℝ) * ε) := Real.exp_pos _
    nlinarith
  have hfw₀_pos : 0 < ‖f w₀‖ := norm_pos_iff.mpr hw₀.2
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (‖f w₀‖ * ε))
  have h1 := hexp_bound n
  have h2 : 1 + (n : ℝ) * ε ≤ Real.exp ((n : ℝ) * ε) := by
    linarith [Real.add_one_le_exp ((n : ℝ) * ε)]
  have h3 : ‖f w₀‖ * (1 + (n : ℝ) * ε) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 hfw₀_pos.le).trans h1
  have h4 : 1 < (n : ℝ) * (‖f w₀‖ * ε) :=
    (div_lt_iff₀ (mul_pos hfw₀_pos hε_pos)).mp hn
  linarith

/-- Under the normalized unit-disc Radó hypotheses with dense nonvanishing locus `Ω`, `(f w).re`
agrees on `ball 0 1` with the real part of `unitHerglotz (fun ζ ↦ (f ζ).re)`. -/
private lemma re_eq_unitHerglotz_of_rado_dense {f : ℂ → ℂ}
    (hcont : ContinuousOn f (closedBall 0 1))
    (hbdd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hholo : DifferentiableOn ℂ f {z ∈ ball (0 : ℂ) 1 | f z ≠ 0})
    (hdense : ball (0 : ℂ) 1 ⊆ closure {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}) :
    ∀ w ∈ ball (0 : ℂ) 1, (f w).re = (unitHerglotz (fun ζ ↦ (f ζ).re) w).re := by
  set Ω : Set ℂ := {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}
  have hcont_re : ContinuousOn (fun z ↦ (f z).re) (closedBall 0 1) :=
    continuous_re.comp_continuousOn hcont
  have hG_an : AnalyticOnNhd ℂ (unitHerglotz (fun ζ ↦ (f ζ).re)) (ball 0 1) :=
    analyticOnNhd_unitHerglotz hcont_re
  have heq_Ω : Set.EqOn (fun w ↦ (f w).re)
      (fun w ↦ (unitHerglotz (fun ζ ↦ (f ζ).re) w).re) Ω := by
    intro w₀ hw₀
    have hle₁ := re_le_unitHerglotz_of_rado hcont hbdd hholo hw₀
    have hneg_cont : ContinuousOn (-f) (closedBall 0 1) := hcont.neg
    have hneg_bdd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖(-f) z‖ ≤ 1 := fun z hz ↦ by
      simpa using hbdd z hz
    have hneg_set : {z ∈ ball (0 : ℂ) 1 | (-f) z ≠ 0} = Ω := by
      ext z
      simp [Ω]
    have hneg_holo : DifferentiableOn ℂ (-f) {z ∈ ball (0 : ℂ) 1 | (-f) z ≠ 0} := by
      rw [hneg_set]
      exact hholo.neg
    have hw₀_neg : w₀ ∈ {z ∈ ball (0 : ℂ) 1 | (-f) z ≠ 0} := by rwa [hneg_set]
    have hle₂ := re_le_unitHerglotz_of_rado hneg_cont hneg_bdd hneg_holo hw₀_neg
    have hpoisson_neg :
        (unitHerglotz (fun ζ ↦ ((-f) ζ).re) w₀).re =
          -(unitHerglotz (fun ζ ↦ (f ζ).re) w₀).re := by
      have hcont_neg_re : ContinuousOn (fun ζ ↦ ((-f) ζ).re) (closedBall 0 1) :=
        continuous_re.comp_continuousOn hneg_cont
      rw [re_unitHerglotz_eq_planarPoissonIntegral hcont_neg_re hw₀.1,
        re_unitHerglotz_eq_planarPoissonIntegral hcont_re hw₀.1]
      have hsmul : (fun ζ : ℂ ↦ ((-f) ζ).re) = (-1 : ℝ) • fun ζ : ℂ ↦ (f ζ).re := by
        ext ζ
        simp
      rw [hsmul, TauCeti.planarPoissonIntegral_smul]
      simp
    rw [hpoisson_neg, Pi.neg_apply, neg_re] at hle₂
    linarith
  exact heq_Ω.of_subset_closure
    (hcont_re.mono ball_subset_closedBall)
    (continuous_re.comp_continuousOn hG_an.continuousOn)
    (fun _ hz ↦ hz.1) hdense

/-- **Normalized unit-disc Radó theorem**: if `f : ℂ → ℂ` is continuous and bounded by `1` on
`closedBall 0 1` and complex differentiable where nonzero on `ball 0 1`, then `f` is complex
differentiable on `ball 0 1`. -/
private lemma differentiableOn_ball_zero_one_of_rado {f : ℂ → ℂ}
    (hcont : ContinuousOn f (closedBall 0 1))
    (hbdd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hholo : DifferentiableOn ℂ f {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}) :
    DifferentiableOn ℂ f (ball 0 1) := by
  set Ω : Set ℂ := {z ∈ ball (0 : ℂ) 1 | f z ≠ 0}
  by_cases hne : Ω.Nonempty
  · have hdense : ball (0 : ℂ) 1 ⊆ closure Ω :=
      ball_subset_closure_ne_zero_of_rado hcont hbdd hholo hne
    have hre_eq : ∀ w ∈ ball (0 : ℂ) 1, (f w).re = (unitHerglotz (fun ζ ↦ (f ζ).re) w).re :=
      re_eq_unitHerglotz_of_rado_dense hcont hbdd hholo hdense
    let g : ℂ → ℂ := fun z ↦ -I * f z
    have hg_cont : ContinuousOn g (closedBall 0 1) := continuousOn_const.mul hcont
    have hg_bdd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
      simp only [g, norm_mul, norm_neg, norm_I, one_mul]
      exact hbdd z hz
    have hg_set : {z ∈ ball (0 : ℂ) 1 | g z ≠ 0} = Ω := by
      ext z
      simp [g, Ω, mul_eq_zero, I_ne_zero]
    have hg_holo : DifferentiableOn ℂ g {z ∈ ball (0 : ℂ) 1 | g z ≠ 0} := by
      rw [hg_set]
      exact hholo.const_mul (-I)
    have hg_dense : ball (0 : ℂ) 1 ⊆ closure {z ∈ ball (0 : ℂ) 1 | g z ≠ 0} := by
      rwa [hg_set]
    have him_eq_aux := re_eq_unitHerglotz_of_rado_dense hg_cont hg_bdd hg_holo hg_dense
    have hg_re : (fun ζ ↦ (g ζ).re) = fun ζ ↦ (f ζ).im := by
      ext ζ
      simp [g]
    have him_eq : ∀ w ∈ ball (0 : ℂ) 1, (f w).im = (unitHerglotz (fun ζ ↦ (f ζ).im) w).re := by
      intro w hw
      have hgw : (g w).re = (f w).im := by simp [g]
      rw [← hgw, ← hg_re]
      exact him_eq_aux w hw
    set G_re : ℂ → ℂ := unitHerglotz (fun ζ ↦ (f ζ).re)
    set G_im : ℂ → ℂ := unitHerglotz (fun ζ ↦ (f ζ).im)
    have hGre_smooth : ContDiffOn ℝ ∞ G_re (ball 0 1) :=
      ((analyticOnNhd_unitHerglotz
        (continuous_re.comp_continuousOn hcont)).contDiffOn_of_completeSpace).restrict_scalars ℝ
    have hGim_smooth : ContDiffOn ℝ ∞ G_im (ball 0 1) :=
      ((analyticOnNhd_unitHerglotz
        (continuous_im.comp_continuousOn hcont)).contDiffOn_of_completeSpace).restrict_scalars ℝ
    have hclm_smooth : ContDiff ℝ ∞ (fun z : ℂ ↦ ((z.re : ℝ) : ℂ)) :=
      (ofRealCLM.comp reCLM).contDiff
    have hf_smooth : ContDiffOn ℝ ∞ f (ball 0 1) := by
      refine ((hclm_smooth.comp_contDiffOn hGre_smooth).add
        ((hclm_smooth.comp_contDiffOn hGim_smooth).const_smul I)).congr ?_
      intro w hw
      simp only [Function.comp_apply, smul_eq_mul]
      rw [← hre_eq w hw, ← him_eq w hw, mul_comm I, re_add_im]
    have hcw_cont : ContinuousOn (fun y ↦ TauCeti.conjWirtingerDeriv f y 1) (ball 0 1) :=
      contDiffOn_zero.mp (hf_smooth.conjWirtingerDeriv_apply_of_isOpen isOpen_ball (by simp) 1)
    have hΩ_open : IsOpen Ω :=
      isOpen_ne_zero_of_continuousOn isOpen_ball (hcont.mono ball_subset_closedBall)
    have hcw_Ω : Set.EqOn (fun y ↦ TauCeti.conjWirtingerDeriv f y 1) (fun _ ↦ 0) Ω := by
      intro y hy
      have hd : DifferentiableAt ℂ f y := hholo.differentiableAt (hΩ_open.mem_nhds hy)
      simp [hd.conjWirtingerDeriv_eq_zero]
    have hcw_ball : ∀ w ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv f w 1 = 0 :=
      hcw_Ω.of_subset_closure hcw_cont continuousOn_const (fun _ hz ↦ hz.1) hdense
    intro w hw
    have hfR : DifferentiableAt ℝ f w :=
      (hf_smooth.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hfR).mpr
      (hcw_ball w hw)).differentiableWithinAt
  · rw [not_nonempty_iff_eq_empty] at hne
    have hzero : Set.EqOn f 0 (ball 0 1) := by
      intro w hw
      by_contra hfw
      have : w ∈ Ω := ⟨hw, hfw⟩
      rw [hne] at this
      exact this
    exact (differentiableOn_const (0 : ℂ)).congr hzero

/-! ### One-variable Radó's theorem -/

/-- **One-variable Radó's theorem** (`DifferentiableOn` form): if `U ⊆ ℂ` is open and `f : ℂ → ℂ`
is continuous on `U` and complex differentiable on `{z ∈ U | f z ≠ 0}`, then `f` is complex
differentiable on all of `U`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_ne_zero_1d
    {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hholo : DifferentiableOn ℂ f {z ∈ U | f z ≠ 0}) :
    DifferentiableOn ℂ f U := by
  have hΩU_open : IsOpen {z ∈ U | f z ≠ 0} := isOpen_ne_zero_of_continuousOn hU hcont
  intro z₀ hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz₀)
  let φ : ℂ → ℂ := fun w ↦ z₀ + (r : ℂ) * w
  have hφ_diff : Differentiable ℂ φ := (differentiable_id.const_mul (r : ℂ)).const_add z₀
  have hφ_maps : MapsTo φ (closedBall 0 1) U := by
    intro w hw
    refine hr_sub ?_
    rw [mem_closedBall_iff_norm]
    rw [mem_closedBall_zero_iff] at hw
    simp only [φ, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact mul_le_of_le_one_right hr_pos.le hw
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hcont.comp hφ_diff.continuous.continuousOn hφ_maps)
  set C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by positivity
  have hC_ne : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC_pos.ne'
  let F : ℂ → ℂ := fun w ↦ (C : ℂ)⁻¹ * f (φ w)
  have hF_cont : ContinuousOn F (closedBall 0 1) :=
    continuousOn_const.mul (hcont.comp hφ_diff.continuous.continuousOn hφ_maps)
  have hF_bdd : ∀ w ∈ closedBall (0 : ℂ) 1, ‖F w‖ ≤ 1 := by
    intro w hw
    have hwM : ‖f (φ w)‖ ≤ C := (hM w hw).trans (by linarith [le_max_left M 0])
    simp only [F, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hC_pos]
    exact (inv_mul_le_iff₀ hC_pos).mpr (by linarith)
  have hF_holo : DifferentiableOn ℂ F {w ∈ ball (0 : ℂ) 1 | F w ≠ 0} := by
    intro w hw
    have hfw_ne : f (φ w) ≠ 0 := fun h0 ↦ hw.2 (by simp [F, h0])
    have hφw_U : φ w ∈ U := hφ_maps (ball_subset_closedBall hw.1)
    have hf_at : DifferentiableAt ℂ f (φ w) :=
      hholo.differentiableAt (hΩU_open.mem_nhds ⟨hφw_U, hfw_ne⟩)
    exact ((hf_at.comp w (hφ_diff w)).const_mul (C : ℂ)⁻¹).differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    differentiableOn_ball_zero_one_of_rado hF_cont hF_bdd hF_holo
  have hF_at_zero : DifferentiableAt ℂ F 0 :=
    hF_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  let ψ : ℂ → ℂ := fun z ↦ (r : ℂ)⁻¹ * (z - z₀)
  have hψ_diff : DifferentiableAt ℂ ψ z₀ :=
    ((differentiableAt_id.sub_const z₀).const_mul (r : ℂ)⁻¹)
  have hψ_z₀ : ψ z₀ = 0 := by simp [ψ]
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  have hf_eq : (fun z ↦ (C : ℂ) * F (ψ z)) = f := by
    ext z
    simp only [F, ψ, ← mul_assoc, mul_inv_cancel₀ hC_ne, one_mul, φ]
    rw [mul_inv_cancel₀ hr_ne, one_mul, add_sub_cancel]
  have hf_at : DifferentiableAt ℂ f z₀ := by
    rw [← hf_eq]
    exact ((hψ_z₀ ▸ hF_at_zero).comp z₀ hψ_diff).const_mul (C : ℂ)
  exact hf_at.differentiableWithinAt

/-- **One-variable Radó's theorem** (`AnalyticOnNhd` form): if `U ⊆ ℂ` is open and `f : ℂ → ℂ` is
continuous on `U` and complex differentiable on `{z ∈ U | f z ≠ 0}`, then `f` is complex analytic
on `U`. -/
theorem analyticOnNhd_of_continuousOn_of_differentiableOn_ne_zero_1d
    {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hholo : DifferentiableOn ℂ f {z ∈ U | f z ≠ 0}) :
    AnalyticOnNhd ℂ f U :=
  (differentiableOn_of_continuousOn_of_differentiableOn_ne_zero_1d hU hcont hholo).analyticOnNhd hU

/-- **One-variable Radó's theorem** formulated on the complement `U \ f ⁻¹' {0}` of the zero
fiber. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_compl_zero_complex
    {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hholo : DifferentiableOn ℂ f (U \ f ⁻¹' {0})) :
    DifferentiableOn ℂ f U :=
  differentiableOn_of_continuousOn_of_differentiableOn_ne_zero_1d hU hcont hholo

/-! ### Multivariate and finite-dimensional normed-space Radó's theorem -/

/-- **Multivariate Radó's theorem on `ι → ℂ`** (`AnalyticOnNhd` form): for a finite index type `ι`,
if `D ⊆ (ι → ℂ)` is open and `f : (ι → ℂ) → ℂ` is continuous on `D` and complex differentiable on
`{z ∈ D | f z ≠ 0}`, then `f` is complex analytic on `D`. -/
theorem analyticOnNhd_of_continuousOn_of_differentiableOn_ne_zero_pi
    {ι : Type*} [Fintype ι] {D : Set (ι → ℂ)} {f : (ι → ℂ) → ℂ}
    (hD : IsOpen D) (hcont : ContinuousOn f D)
    (hholo : DifferentiableOn ℂ f {z ∈ D | f z ≠ 0}) :
    AnalyticOnNhd ℂ f D := by
  classical
  refine hcont.analyticOnNhd_of_differentiableAt_update hD fun y hy i ↦ ?_
  let φ : ℂ → (ι → ℂ) := Function.update y i
  have hφ_diff : Differentiable ℂ φ := by
    rw [differentiable_pi]
    intro j
    by_cases hji : j = i
    · subst hji
      simp [φ]
    · simp [φ, hji]
  have hUi_open : IsOpen (φ ⁻¹' D) := hD.preimage hφ_diff.continuous
  have hyi_mem : y i ∈ φ ⁻¹' D := by
    simpa [φ] using hy
  have hg_cont : ContinuousOn (fun x ↦ f (φ x)) (φ ⁻¹' D) :=
    hcont.comp hφ_diff.continuous.continuousOn (mapsTo_preimage φ D)
  have hg_holo : DifferentiableOn ℂ (fun x ↦ f (φ x))
      {x ∈ φ ⁻¹' D | f (φ x) ≠ 0} :=
    hholo.comp hφ_diff.differentiableOn fun x hx ↦ ⟨hx.1, hx.2⟩
  have hg_diff : DifferentiableOn ℂ (fun x ↦ f (φ x)) (φ ⁻¹' D) :=
    differentiableOn_of_continuousOn_of_differentiableOn_ne_zero_1d hUi_open hg_cont hg_holo
  exact hg_diff.differentiableAt (hUi_open.mem_nhds hyi_mem)

/-- **Multivariate Radó's theorem on `ι → ℂ`** (`DifferentiableOn` form): for a finite index type
`ι`, if `D ⊆ (ι → ℂ)` is open and `f : (ι → ℂ) → ℂ` is continuous on `D` and complex differentiable
on `{z ∈ D | f z ≠ 0}`, then `f` is complex differentiable on `D`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_ne_zero_pi
    {ι : Type*} [Finite ι] {D : Set (ι → ℂ)} {f : (ι → ℂ) → ℂ}
    (hD : IsOpen D) (hcont : ContinuousOn f D)
    (hholo : DifferentiableOn ℂ f {z ∈ D | f z ≠ 0}) :
    DifferentiableOn ℂ f D := by
  cases nonempty_fintype ι
  exact (analyticOnNhd_of_continuousOn_of_differentiableOn_ne_zero_pi
    hD hcont hholo).differentiableOn

section FiniteDimensional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- **Radó's theorem on finite-dimensional complex normed spaces** (`DifferentiableOn` form): if
`D ⊆ E` is open and `f : E → F` is continuous on `D` and complex differentiable on
`{z ∈ D | f z ≠ 0}`, then `f` is complex differentiable on all of `D`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_ne_zero
    {D : Set E} {f : E → F} (hD : IsOpen D) (hcont : ContinuousOn f D)
    (hholo : DifferentiableOn ℂ f {z ∈ D | f z ≠ 0}) :
    DifferentiableOn ℂ f D := by
  have hΩ_open : IsOpen {z ∈ D | f z ≠ 0} := isOpen_ne_zero_of_continuousOn hD hcont
  let eE := (Module.finBasis ℂ E).equivFunL
  let eF := (Module.finBasis ℂ F).equivFunL
  let D' : Set (Fin (Module.finrank ℂ E) → ℂ) := eE.symm ⁻¹' D
  have hD'_open : IsOpen D' := hD.preimage eE.symm.continuous
  let F_pi : (Fin (Module.finrank ℂ E) → ℂ) → (Fin (Module.finrank ℂ F) → ℂ) :=
    fun x ↦ eF (f (eE.symm x))
  have hFpi_diff : DifferentiableOn ℂ F_pi D' := by
    rw [differentiableOn_pi]
    intro j
    let Fj : (Fin (Module.finrank ℂ E) → ℂ) → ℂ := fun x ↦ F_pi x j
    have hFj_cont : ContinuousOn Fj D' :=
      (continuous_apply j).comp_continuousOn
        (eF.continuous.comp_continuousOn
          (hcont.comp eE.symm.continuous.continuousOn (mapsTo_preimage _ _)))
    have hFj_holo : DifferentiableOn ℂ Fj {x ∈ D' | Fj x ≠ 0} := by
      intro x hx
      have hfx_ne : f (eE.symm x) ≠ 0 := by
        intro h0
        exact hx.2 (by simp [Fj, F_pi, h0])
      have hf_at : DifferentiableAt ℂ f (eE.symm x) :=
        hholo.differentiableAt (hΩ_open.mem_nhds ⟨hx.1, hfx_ne⟩)
      have hFpi_at : DifferentiableAt ℂ F_pi x :=
        eF.differentiableAt.comp x (hf_at.comp x eE.symm.differentiableAt)
      exact (differentiableAt_pi.mp hFpi_at j).differentiableWithinAt
    exact differentiableOn_of_continuousOn_of_differentiableOn_ne_zero_pi
      hD'_open hFj_cont hFj_holo
  have hmaps : MapsTo eE D D' := fun z hz ↦ by
    simpa [D'] using hz
  have hcomp_diff : DifferentiableOn ℂ (fun z ↦ eF.symm (F_pi (eE z))) D :=
    eF.symm.differentiableOn.comp (hFpi_diff.comp eE.differentiableOn hmaps) (mapsTo_univ _ _)
  refine hcomp_diff.congr fun z _ ↦ ?_
  simp [F_pi]

/-- **Radó's theorem on finite-dimensional complex normed spaces** (`AnalyticOnNhd` form): if
`D ⊆ E` is open and `f : E → F` is continuous on `D` and complex differentiable on
`{z ∈ D | f z ≠ 0}`, then `f` is complex analytic on all of `D`. -/
theorem analyticOnNhd_of_continuousOn_of_differentiableOn_ne_zero
    {D : Set E} {f : E → F} (hD : IsOpen D) (hcont : ContinuousOn f D)
    (hholo : DifferentiableOn ℂ f {z ∈ D | f z ≠ 0}) :
    AnalyticOnNhd ℂ f D :=
  (differentiableOn_of_continuousOn_of_differentiableOn_ne_zero
    hD hcont hholo).analyticOnNhd_of_finiteDimensional hD

/-- **Radó's theorem on finite-dimensional complex normed spaces** (`DifferentiableOn` form on
`D \ f ⁻¹' {0}`): if `D ⊆ E` is open and `f : E → F` is continuous on `D` and complex
differentiable on `D \ f ⁻¹' {0}`, then `f` is complex differentiable on `D`. -/
theorem differentiableOn_of_continuousOn_of_differentiableOn_compl_zero
    {D : Set E} {f : E → F} (hD : IsOpen D) (hcont : ContinuousOn f D)
    (hholo : DifferentiableOn ℂ f (D \ f ⁻¹' {0})) :
    DifferentiableOn ℂ f D :=
  differentiableOn_of_continuousOn_of_differentiableOn_ne_zero hD hcont hholo

/-- **Radó's theorem on finite-dimensional complex normed spaces** (`AnalyticOnNhd` form on
`D \ f ⁻¹' {0}`): if `D ⊆ E` is open and `f : E → F` is continuous on `D` and complex
differentiable on `D \ f ⁻¹' {0}`, then `f` is complex analytic on `D`. -/
theorem analyticOnNhd_of_continuousOn_of_differentiableOn_compl_zero
    {D : Set E} {f : E → F} (hD : IsOpen D) (hcont : ContinuousOn f D)
    (hholo : DifferentiableOn ℂ f (D \ f ⁻¹' {0})) :
    AnalyticOnNhd ℂ f D :=
  analyticOnNhd_of_continuousOn_of_differentiableOn_ne_zero hD hcont hholo

/-- **Connected vanishing principle under Radó's hypotheses**: if `D ⊆ E` is open and preconnected,
`f : E → F` is continuous on `D` and complex differentiable on `{z ∈ D | f z ≠ 0}`, and `f`
vanishes on a nonempty open subset `V ⊆ D`, then `f` vanishes identically on `D`. -/
theorem eqOn_zero_of_continuousOn_of_differentiableOn_ne_zero
    {D V : Set E} {f : E → F} (hD : IsOpen D) (hconn : IsPreconnected D)
    (hcont : ContinuousOn f D) (hholo : DifferentiableOn ℂ f {z ∈ D | f z ≠ 0})
    (hV : IsOpen V) (hVne : V.Nonempty) (hVD : V ⊆ D) (hzero : Set.EqOn f 0 V) :
    Set.EqOn f 0 D := by
  obtain ⟨z₀, hz₀⟩ := hVne
  have hf_an : AnalyticOnNhd ℂ f D :=
    analyticOnNhd_of_continuousOn_of_differentiableOn_ne_zero hD hcont hholo
  have hev : f =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hV.mem_nhds hz₀] with z hz using hzero hz
  exact hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn (hVD hz₀) hev

end FiniteDimensional

/-- **Multivariate Radó's theorem between coordinate spaces** `(Fin n → ℂ) → (Fin m → ℂ)`
(`DifferentiableOn` form on `D \ f ⁻¹' {0}`). -/
theorem differentiableOn_pi_of_continuousOn_of_differentiableOn_compl_zero
    {n m : ℕ} {D : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → (Fin m → ℂ)}
    (hD : IsOpen D) (hcont : ContinuousOn f D)
    (hholo : DifferentiableOn ℂ f (D \ f ⁻¹' {0})) :
    DifferentiableOn ℂ f D :=
  differentiableOn_of_continuousOn_of_differentiableOn_compl_zero hD hcont hholo

/-- **Multivariate Radó's theorem between coordinate spaces** `(Fin n → ℂ) → (Fin m → ℂ)`
(`AnalyticOnNhd` form on `D \ f ⁻¹' {0}`). -/
theorem analyticOnNhd_pi_of_continuousOn_of_differentiableOn_compl_zero
    {n m : ℕ} {D : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → (Fin m → ℂ)}
    (hD : IsOpen D) (hcont : ContinuousOn f D)
    (hholo : DifferentiableOn ℂ f (D \ f ⁻¹' {0})) :
    AnalyticOnNhd ℂ f D :=
  analyticOnNhd_of_continuousOn_of_differentiableOn_compl_zero hD hcont hholo

/-! ### Hypothesis-sharpness witnesses -/

/-- **Sharpness of continuity in Radó's theorem**: the function
`f z := if z = 0 then 0 else z⁻¹` is complex differentiable on `{z : ℂ | f z ≠ 0}`, yet is not
complex differentiable on `Set.univ`. -/
theorem differentiableOn_ne_zero_and_not_differentiableOn_if_inv :
    DifferentiableOn ℂ (fun z : ℂ ↦ if z = 0 then (0 : ℂ) else z⁻¹)
      {z : ℂ | (if z = 0 then (0 : ℂ) else z⁻¹) ≠ 0} ∧
      ¬ DifferentiableOn ℂ (fun z : ℂ ↦ if z = 0 then (0 : ℂ) else z⁻¹) Set.univ := by
  let f : ℂ → ℂ := fun z ↦ if z = 0 then 0 else z⁻¹
  refine ⟨?_, ?_⟩
  · intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz (by simp)
    have heq : f =ᶠ[𝓝 z] Inv.inv := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp [f, hw]
    exact ((differentiableAt_inv hz0).congr_of_eventuallyEq heq).differentiableWithinAt
  · intro hdiff
    have hcont : ContinuousAt f 0 :=
      (hdiff.differentiableAt (isOpen_univ.mem_nhds (mem_univ 0))).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont 1 zero_lt_one
    set r : ℝ := min (δ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by positivity)
    let w : ℂ := (r : ℂ)
    have hw_ne : w ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
    have hw_dist : dist w 0 < δ := by
      rw [dist_zero_right, norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hlt := hδ hw_dist
    have hfw : dist (f w) (f 0) = r⁻¹ := by
      have hfw_eq : f w = w⁻¹ := by simp [f, hw_ne]
      have hf0_eq : f 0 = 0 := by simp [f]
      rw [hfw_eq, hf0_eq, dist_zero_right, norm_inv, norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]
    have hge : (2 : ℝ) ≤ r⁻¹ := by
      have hle : r ≤ 1 / 2 := min_le_right _ _
      have := inv_anti₀ hr_pos hle
      norm_num at this ⊢
      exact this
    linarith

/-- **Sharpness of off-zero holomorphicity in Radó's theorem**: the radial ramp
`f z := ((max (‖z‖ - 1) 0 : ℝ) : ℂ)` is continuous on `ℂ` and complex differentiable (identically
zero) on the nonempty open unit disc `ball 0 1`, yet is not complex differentiable on `Set.univ`. -/
theorem continuous_and_differentiableOn_ball_and_not_differentiableOn_max_norm_sub :
    Continuous (fun z : ℂ ↦ ((max (‖z‖ - 1) 0 : ℝ) : ℂ)) ∧
      DifferentiableOn ℂ (fun z : ℂ ↦ ((max (‖z‖ - 1) 0 : ℝ) : ℂ)) (ball 0 1) ∧
      ¬ DifferentiableOn ℂ (fun z : ℂ ↦ ((max (‖z‖ - 1) 0 : ℝ) : ℂ)) Set.univ := by
  let f : ℂ → ℂ := fun z ↦ ((max (‖z‖ - 1) 0 : ℝ) : ℂ)
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_ofReal.comp ((continuous_norm.sub continuous_const).max continuous_const)
  · refine (differentiableOn_const (0 : ℂ)).congr fun z hz ↦ ?_
    have hz1 : ‖z‖ - 1 ≤ 0 := by linarith [mem_ball_zero_iff.mp hz]
    simp [max_eq_right hz1]
  · intro hdiff
    have hf_an : AnalyticOnNhd ℂ f Set.univ := hdiff.analyticOnNhd isOpen_univ
    have hev : f =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      have hz1 : ‖z‖ - 1 ≤ 0 := by linarith [mem_ball_zero_iff.mp hz]
      simp [f, max_eq_right hz1]
    have hzero : Set.EqOn f 0 Set.univ :=
      hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hev
    have h2 : f 2 = 0 := hzero (mem_univ 2)
    have h2_val : f 2 = 1 := by
      simp [f]
      norm_num
    exact one_ne_zero (h2_val.symm.trans h2)

end Complex
