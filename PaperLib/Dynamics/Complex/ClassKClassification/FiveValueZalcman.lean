module

public import PaperLib.Analysis.Complex.MeromorphicNormal.Zalcman
public import PaperLib.Analysis.Nevanlinna.MeromorphicSMT

import PaperLib.Analysis.MeromorphicDifference.Valiron
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.SecondMainTheorem
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Five-Value Unramified Root Theorem and Essential-Singularity Rescaling

This module establishes two normal-family and Nevanlinna-theoretic engines for constructing
repelling periodic points of class $\mathbb{K}$ meromorphic maps:

1. **Five-value unramified root theorem** (`Dynamics.exists_unramified_root_of_card_eq_five`):
   every nonconstant holomorphic map $g : \mathbb{C} \to \widehat{\mathbb{C}}$ assumes at least one
   of any five distinct finite values $s \subset \mathbb{C}$ (`s.card = 5`) at a simple root
   ($g(\zeta_0) = a$ with $(g_{\mathrm{aff}})'(\zeta_0) \ne 0$).
2. **Essential-singularity exponential rescaling**
   (`Dynamics.exists_sphericalDeriv_away_zero_of_omits_le_two`,
   `Dynamics.exists_exponential_rescaling_of_omits_le_two`):
   for any holomorphic map $H : D(aₑ, rₑ) \setminus \{aₑ\} \to \widehat{\mathbb{C}}$ omitting at
   most two values on every punctured neighborhood of $a_0$, the logarithmic lift
   $\Psi(w) = H(aₑ + (rₑ / 2) e^w)$ cannot have spherical derivative tending to $0$ as
   $\mathrm{Re}\, w \to -\infty$, and therefore admits an exponential rescaling
   $u \mapsto H(aₑ + (rₑ / 2) \exp(w_k + \rho_k u))$ ($\mathrm{Re}\, w_k < -k$,
   $0 < \rho_k \le 1$) converging chordally locally uniformly on $\mathbb{C}$ to a nonconstant
   holomorphic map $g : \mathbb{C} \to \widehat{\mathbb{C}}$.

## Main declarations

* `Dynamics.exists_unramified_root_of_card_eq_five`
* `Dynamics.exists_sphericalDeriv_away_zero_of_omits_le_two`
* `Dynamics.exists_exponential_rescaling_of_omits_le_two`
-/

@[expose] public section

namespace Dynamics

open Complex Filter Function MeromorphicOn Metric OnePoint Real Set Topology ValueDistribution
open scoped Interval Manifold OnePoint

/-! ### Section 1: Five-Value Unramified Root Theorem -/

section FiveValueUnramified

private lemma analyticAt_affineChart_of_ne_infty {g : ℂ → OnePoint ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) {z : ℂ} (hgz : g z ≠ ∞) :
    AnalyticAt ℂ (fun w ↦ OnePoint.affineChart (g w)) z := by
  obtain ⟨r, hr, hfin⟩ := Metric.mem_nhds_iff.mp
    ((hg z).continuousAt.eventually (isOpen_ne.mem_nhds hgz))
  have hdiff : DifferentiableOn ℂ (fun w ↦ OnePoint.affineChart (g w)) (ball z r) :=
    Complex.differentiableOn_affineChart_comp isOpen_ball
      (fun w _ ↦ (hg w).mdifferentiableWithinAt) hfin
  exact hdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))

private lemma meromorphic_affineChart_comp {g : ℂ → OnePoint ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) :
    Meromorphic (fun w ↦ OnePoint.affineChart (g w)) := by
  intro z
  by_cases hgz : g z = ∞
  · have hrec_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ Complex.recipSphere (g w)) :=
      fun w ↦ (Complex.mdifferentiable_recipSphere (g w)).comp w (hg w)
    have hrec_fin : Complex.recipSphere (g z) ≠ ∞ := by
      rw [hgz, Complex.recipSphere_infty]
      exact OnePoint.coe_ne_infty 0
    have han := analyticAt_affineChart_of_ne_infty hrec_md hrec_fin
    have hinv_eq : (fun w ↦ OnePoint.affineChart (g w)) =
        (fun w ↦ (OnePoint.affineChart (Complex.recipSphere (g w)))⁻¹) := by
      funext w
      rw [Complex.affineChart_recipSphere_eq_inv, inv_inv]
    rw [hinv_eq]
    exact han.meromorphicAt.inv
  · exact (analyticAt_affineChart_of_ne_infty hg hgz).meromorphicAt

private lemma eventually_nhdsNE_ne_infty_of_nonconst {g : ℂ → OnePoint ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hnc : ∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, g w ≠ ∞ := by
  by_cases hgz : g z = ∞
  · have hrec_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ Complex.recipSphere (g w)) :=
      fun w ↦ (Complex.mdifferentiable_recipSphere (g w)).comp w (hg w)
    have hrec_fin : Complex.recipSphere (g z) ≠ ∞ := by
      rw [hgz, Complex.recipSphere_infty]
      exact OnePoint.coe_ne_infty 0
    have han := analyticAt_affineChart_of_ne_infty hrec_md hrec_fin
    rcases han.eventually_eq_zero_or_eventually_ne_zero with hev0 | hev_nz
    · exfalso
      obtain ⟨ζ₁, ζ₂, hne⟩ := hnc
      have hnear_fin : ∀ᶠ w in 𝓝 z, Complex.recipSphere (g w) ≠ ∞ :=
        (hrec_md z).continuousAt.eventually (isOpen_ne.mem_nhds hrec_fin)
      have hev_inf : g =ᶠ[𝓝 z] fun _ ↦ (∞ : OnePoint ℂ) := by
        filter_upwards [hev0, hnear_fin] with w hw0 hwfin
        induction hgw : g w using OnePoint.rec with
        | infty => rfl
        | coe u =>
          rcases eq_or_ne u 0 with rfl | hu
          · rw [hgw, Complex.recipSphere_zero] at hwfin
            exact absurd rfl hwfin
          · rw [hgw, Complex.recipSphere_coe_of_ne_zero hu, OnePoint.affineChart_coe] at hw0
            exact absurd hw0 (inv_ne_zero hu)
      have hall := Complex.eq_of_mdifferentiable_of_eventuallyEq hg mdifferentiable_const hev_inf
      exact hne (by simp [hall])
    · refine hev_nz.mono fun w hw hgw ↦ hw ?_
      rw [hgw, Complex.recipSphere_infty, OnePoint.affineChart_coe]
  · exact nhdsWithin_le_nhds ((hg z).continuousAt.eventually (isOpen_ne.mem_nhds hgz))

private lemma not_codiscrete_const_affineChart_of_nonconst {g : ℂ → OnePoint ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hnc : ∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂) :
    ¬ ∃ w₀ : ℂ, (fun z ↦ OnePoint.affineChart (g z)) =ᶠ[codiscrete ℂ] fun _ ↦ w₀ := by
  rintro ⟨w₀, hw₀⟩
  obtain ⟨ζ₁, ζ₂, hne⟩ := hnc
  have hex_fin : ∃ z₀ : ℂ, g z₀ ≠ ∞ := by
    by_contra hall
    push Not at hall
    exact hne ((hall ζ₁).trans (hall ζ₂).symm)
  obtain ⟨z₀, hz₀⟩ := hex_fin
  obtain ⟨r, hr, hfin⟩ := Metric.mem_nhds_iff.mp
    ((hg z₀).continuousAt.eventually (isOpen_ne.mem_nhds hz₀))
  have hev_ball : g =ᶠ[𝓝 z₀] fun _ ↦ (w₀ : OnePoint ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have hcont : ContinuousAt (fun w ↦ OnePoint.affineChart (g w)) z :=
      (analyticAt_affineChart_of_ne_infty hg (hfin hz)).continuousAt
    have hnhds : (fun w ↦ OnePoint.affineChart (g w)) =ᶠ[𝓝[≠] z] fun _ ↦ w₀ :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hw₀ z
    have hval : OnePoint.affineChart (g z) = w₀ :=
      tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' hnhds.symm)
    induction hgz : g z using OnePoint.rec with
    | infty => exact absurd hgz (hfin hz)
    | coe u =>
      rw [hgz, OnePoint.affineChart_coe] at hval
      rw [hval]
  have hall := Complex.eq_of_mdifferentiable_of_eventuallyEq hg mdifferentiable_const hev_ball
  exact hne (by simp [hall])

/-- **Five-value unramified root theorem**: if $g : \mathbb{C} \to \widehat{\mathbb{C}}$ is
globally holomorphic and nonconstant and $s \subset \mathbb{C}$ is a finite set of cardinality $5$,
then there exist $a \in s$ and $\zeta_0 \in \mathbb{C}$ such that $g(\zeta_0) = a$ and
$\mathrm{deriv}(\mathrm{affineChart} \circ g)(\zeta_0) \ne 0$. -/
theorem exists_unramified_root_of_card_eq_five {g : ℂ → OnePoint ℂ}
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) (hnc : ∃ ζ₁ ζ₂ : ℂ, g ζ₁ ≠ g ζ₂)
    {s : Finset ℂ} (hs : s.card = 5) :
    ∃ a ∈ s, ∃ ζ₀ : ℂ, g ζ₀ = (a : OnePoint ℂ) ∧
      deriv (fun z ↦ OnePoint.affineChart (g z)) ζ₀ ≠ 0 := by
  classical
  let f : ℂ → ℂ := fun z ↦ OnePoint.affineChart (g z)
  have hf : Meromorphic f := meromorphic_affineChart_comp hg
  have hne : ¬ ∃ w₀ : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w₀ :=
    not_codiscrete_const_affineChart_of_nonconst hg hnc
  by_contra hcon
  push Not at hcon
  -- Every `a`-point of `f` (`a ∈ s`) has multiplicity at least `2`.
  have hdiv_ge_two : ∀ a ∈ s, ∀ z : ℂ,
      0 < (divisor (fun w ↦ f w - a) univ)⁺ z →
        2 ≤ (divisor (fun w ↦ f w - a) univ)⁺ z := by
    intro a ha z hpos
    have hdiv_pos : 0 < divisor (fun w ↦ f w - a) univ z := by
      rw [posPart_def, Function.locallyFinsuppWithin.max_apply,
        Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply] at hpos
      omega
    have hmero_sub : Meromorphic (fun w ↦ f w - a) := hf.fun_sub (Meromorphic.const a)
    rw [divisor_apply hmero_sub.meromorphicOn (mem_univ z)] at hdiv_pos
    have hord_pos : 0 < meromorphicOrderAt (fun w ↦ f w - a) z := by
      by_contra hle
      push Not at hle
      have huntop : (meromorphicOrderAt (fun w ↦ f w - a) z).untop₀ ≤ 0 :=
        WithTop.untop₀_le_untop₀ WithTop.zero_ne_top hle
      omega
    have htend0 : Tendsto (fun w ↦ f w - a) (𝓝[≠] z) (𝓝 0) :=
      tendsto_zero_of_meromorphicOrderAt_pos hord_pos
    have htend_f : Tendsto f (𝓝[≠] z) (𝓝 a) := by
      simpa using htend0.add (tendsto_const_nhds (x := a))
    have htend_coe : Tendsto (fun w ↦ (f w : OnePoint ℂ)) (𝓝[≠] z) (𝓝 (a : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.continuousAt.tendsto (x := a)).comp htend_f
    have hev_eq : (fun w ↦ (f w : OnePoint ℂ)) =ᶠ[𝓝[≠] z] g := by
      filter_upwards [eventually_nhdsNE_ne_infty_of_nonconst hg hnc z] with w hw
      induction hgw : g w using OnePoint.rec with
      | infty => exact absurd hgw hw
      | coe u => simp [f, hgw]
    have htend_g : Tendsto g (𝓝[≠] z) (𝓝 (a : OnePoint ℂ)) := htend_coe.congr' hev_eq
    have hgz : g z = (a : OnePoint ℂ) :=
      tendsto_nhds_unique ((hg z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) htend_g
    have hgz_fin : g z ≠ ∞ := hgz ▸ OnePoint.coe_ne_infty a
    have han_f : AnalyticAt ℂ f z := analyticAt_affineChart_of_ne_infty hg hgz_fin
    have han_sub : AnalyticAt ℂ (fun w ↦ f w - a) z := han_f.sub analyticAt_const
    have hfz : f z = a := by simp [f, hgz]
    have hdfz : deriv f z = 0 := hcon a ha z hgz
    have han_ntop : analyticOrderAt (fun w ↦ f w - a) z ≠ ⊤ := by
      intro htop
      obtain ⟨ζ₁, ζ₂, hne_g⟩ := hnc
      have hev_sub := analyticOrderAt_eq_top.mp htop
      have hnear_fin : ∀ᶠ w in 𝓝 z, g w ≠ ∞ :=
        (hg z).continuousAt.eventually (isOpen_ne.mem_nhds hgz_fin)
      have hev_g : g =ᶠ[𝓝 z] fun _ ↦ (a : OnePoint ℂ) := by
        filter_upwards [hev_sub, hnear_fin] with w hw0 hwfin
        have hfw : f w = a := sub_eq_zero.mp hw0
        induction hgw : g w using OnePoint.rec with
        | infty => exact absurd hgw hwfin
        | coe u =>
          dsimp only [f] at hfw
          rw [hgw, OnePoint.affineChart_coe] at hfw
          rw [hfw]
      have hall := Complex.eq_of_mdifferentiable_of_eventuallyEq hg mdifferentiable_const hev_g
      exact hne_g (by simp [hall])
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp han_ntop
    have hm_ne0 : m ≠ 0 := by
      intro hm0
      rw [hm0, Nat.cast_zero] at hm
      have hnz := han_sub.analyticOrderAt_eq_zero.mp hm.symm
      exact hnz (sub_eq_zero.mpr hfz)
    have hm_ne1 : m ≠ 1 := by
      intro hm1
      rw [hm1, Nat.cast_one] at hm
      obtain ⟨ψ, hψ_an, hψ_nz, hψ_eq⟩ := han_sub.analyticOrderAt_eq_natCast.mp hm.symm
      have hd1 : HasDerivAt (fun w ↦ (w - z) ^ 1 • ψ w) (ψ z) z := by
        have hmul : HasDerivAt (fun w ↦ (w - z) * ψ w) (1 * ψ z + (z - z) * deriv ψ z) z :=
          ((hasDerivAt_id z).sub_const z).mul hψ_an.differentiableAt.hasDerivAt
        simpa [pow_one, smul_eq_mul] using hmul
      have hd_sub : deriv (fun w ↦ f w - a) z = ψ z :=
        (hd1.congr_of_eventuallyEq hψ_eq).deriv
      rw [deriv_sub_const] at hd_sub
      exact hψ_nz (hd_sub.symm.trans hdfz)
    have hm_ge2 : 2 ≤ m := by omega
    have hdiv_eq : divisor (fun w ↦ f w - a) univ z = (m : ℤ) := by
      rw [divisor_apply hmero_sub.meromorphicOn (mem_univ z), han_sub.meromorphicOrderAt_eq, ← hm]
      rfl
    rw [posPart_def, Function.locallyFinsuppWithin.max_apply,
      Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, hdiv_eq]
    omega
  -- Consequently `2 * N̄(r, f, a) ≤ N(r, f, a) ≤ T(r, f) + C_a` for every `a ∈ s` and `r ≥ 1`.
  have htrunc_bound : ∀ a ∈ s, ∃ C_a : ℝ, 0 ≤ C_a ∧ ∀ r : ℝ, 1 ≤ r →
      2 * truncatedLogCounting f (a : WithTop ℂ) r ≤ characteristic f ⊤ r + C_a := by
    intro a ha
    let g_a : ℂ → ℂ := fun w ↦ f w - a
    have hg_a : Meromorphic g_a := hf.fun_sub (Meromorphic.const a)
    let C₁ : ℝ := max |Real.log ‖g_a 0‖| |Real.log ‖meromorphicTrailingCoeffAt g_a 0‖|
    let C₂ : ℝ := posLog ‖a‖ + Real.log 2
    have hC₁_nn : 0 ≤ C₁ := le_max_of_le_left (abs_nonneg _)
    have hC₂_nn : 0 ≤ C₂ := add_nonneg posLog_nonneg (Real.log_nonneg (by norm_num))
    refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun r hr ↦ ?_⟩
    let D_a := (divisor g_a univ)⁺
    have hD_le : D_a.truncate₁ + D_a.truncate₁ ≤ D_a := by
      intro z
      have hnn : 0 ≤ D_a z := posPart_nonneg (divisor g_a univ) z
      simp only [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
        Function.locallyFinsuppWithin.truncate_apply]
      by_cases hpos : 0 < D_a z
      · have hge2 : 2 ≤ D_a z := hdiv_ge_two a ha z hpos
        omega
      · omega
    have hlog_le := Function.locallyFinsuppWithin.logCounting_le hD_le hr
    rw [map_add, Pi.add_apply] at hlog_le
    have htrunc_eq : D_a.truncate₁.logCounting r = truncatedLogCounting f (a : WithTop ℂ) r := rfl
    have hN_eq : D_a.logCounting r = logCounting g_a⁻¹ ⊤ r := by
      rw [logCounting_inv, logCounting_zero]
    have hprox_nn : 0 ≤ proximity g_a⁻¹ ⊤ r := proximity_nonneg r
    have hT_inv : characteristic g_a⁻¹ ⊤ r = proximity g_a⁻¹ ⊤ r + logCounting g_a⁻¹ ⊤ r := rfl
    have hinv_le : characteristic g_a⁻¹ ⊤ r ≤ characteristic g_a ⊤ r + C₁ := by
      linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hg_a (R := r))).1]
    have hshift_le : characteristic g_a ⊤ r ≤ characteristic f ⊤ r + C₂ := by
      linarith [(abs_le.mp (abs_characteristic_sub_characteristic_shift_le (a₀ := a) (r := r)
        hf)).1]
    linarith
  choose C_fn hC_spec using fun a : s ↦ htrunc_bound a.val a.property
  let C_tot : ℝ := ∑ a : s, C_fn a
  have hC_tot_nn : 0 ≤ C_tot := Finset.sum_nonneg fun a _ ↦ (hC_spec a).1
  let t : Finset (WithTop ℂ) := s.image (fun a : ℂ ↦ (a : WithTop ℂ))
  have ht_card : t.card = 5 := by
    rw [Finset.card_image_of_injective s fun _ _ h ↦ WithTop.coe_eq_coe.mp h, hs]
  obtain ⟨S, hS_small, hsmt⟩ := second_main_theorem_meromorphic hf hne t
  obtain ⟨E_err, hE_err, hS_est⟩ := hS_small
  have hT_big := (tendsto_characteristic_top_atTop hf hne).eventually_gt_atTop (10 * C_tot + 1)
  obtain ⟨r, hrE, ⟨hr1, hTr_gt⟩, hSr_le⟩ :=
    (hE_err.frequently_notMem.and_eventually
      (((eventually_ge_atTop (1 : ℝ)).and hT_big).and (hS_est (1 / 4) (by norm_num)))).exists
  have hSr : S r ≤ (1 / 4) * characteristic f ⊤ r :=
    (le_abs_self (S r)).trans (hSr_le hrE)
  have hb := hsmt r hr1
  rw [ht_card, Finset.sum_image fun _ _ _ _ h ↦ WithTop.coe_eq_coe.mp h] at hb
  have hsum_le : ∑ a ∈ s, truncatedLogCounting f (a : WithTop ℂ) r ≤
      (5 / 2 : ℝ) * characteristic f ⊤ r + (1 / 2 : ℝ) * C_tot := by
    have hsum2 : 2 * ∑ a ∈ s, truncatedLogCounting f (a : WithTop ℂ) r ≤
        5 * characteristic f ⊤ r + C_tot := by
      rw [Finset.mul_sum, ← Finset.sum_attach s]
      have h1 : ∑ a ∈ s.attach, 2 * truncatedLogCounting f (a.val : WithTop ℂ) r ≤
          ∑ a ∈ s.attach, (characteristic f ⊤ r + C_fn a) :=
        Finset.sum_le_sum fun a _ ↦ (hC_spec a).2 r hr1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, hs] at h1
      simpa [C_tot, nsmul_eq_mul] using h1
    linarith
  norm_num at hb
  linarith

end FiveValueUnramified

/-! ### Section 2: Essential-Singularity Exponential Rescaling -/

section EssentialExponentialRescaling

private lemma norm_sub_lt_one_div_seven_of_chordal_le {w c : ℂ} (hc : ‖c‖ ≤ 1)
    (hχ : Complex.sphericalChordalDist (w : OnePoint ℂ) (c : OnePoint ℂ) ≤ 1 / 16) :
    ‖w - c‖ < 1 / 7 := by
  rw [Complex.sphericalChordalDist_coe_coe] at hχ
  have hden_pos : 0 < Real.sqrt ((1 + ‖w‖ ^ 2) * (1 + ‖c‖ ^ 2)) := by positivity
  have hmul : 32 * ‖w - c‖ ≤ Real.sqrt ((1 + ‖w‖ ^ 2) * (1 + ‖c‖ ^ 2)) := by
    have h1 := (div_le_iff₀ hden_pos).mp hχ
    linarith
  have hsq : (32 * ‖w - c‖) ^ 2 ≤ (1 + ‖w‖ ^ 2) * (1 + ‖c‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (by positivity) hmul 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hcw : ‖w‖ ≤ 1 + ‖w - c‖ := by
    linarith [norm_le_norm_sub_add w c, hc]
  have hc2 : 1 + ‖c‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg c]
  have hw2 : 1 + ‖w‖ ^ 2 ≤ 1 + (1 + ‖w - c‖) ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg (w - c)]
  have hprod : (1 + ‖w‖ ^ 2) * (1 + ‖c‖ ^ 2) ≤ (1 + (1 + ‖w - c‖) ^ 2) * 2 :=
    mul_le_mul hw2 hc2 (by positivity) (by positivity)
  nlinarith [norm_nonneg (w - c), sq_nonneg (7 * ‖w - c‖ - 1)]

private lemma ne_infty_of_chordal_coe_le {x : OnePoint ℂ} {c : ℂ} (hc : ‖c‖ ≤ 1)
    (hχ : Complex.sphericalChordalDist x (c : OnePoint ℂ) ≤ 1 / 16) :
    x ≠ ∞ := by
  rintro rfl
  rw [Complex.sphericalChordalDist_infty_coe] at hχ
  have hden_pos : 0 < Real.sqrt (1 + ‖c‖ ^ 2) := by positivity
  have h1 : 32 ≤ Real.sqrt (1 + ‖c‖ ^ 2) := by
    have h2 := (div_le_iff₀ hden_pos).mp hχ
    linarith
  have hsq : (32 : ℝ) ^ 2 ≤ 1 + ‖c‖ ^ 2 := by
    have h3 := pow_le_pow_left₀ (by positivity) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h3
  nlinarith [norm_nonneg c]

private lemma norm_ge_seven_of_chordal_infty_lt {x : OnePoint ℂ} (hx : x ≠ ∞)
    (hχ : Complex.sphericalChordalDist x ∞ < 1 / 8) :
    7 ≤ ‖OnePoint.affineChart x‖ := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe w =>
    rw [OnePoint.affineChart_coe]
    rw [Complex.sphericalChordalDist_coe_infty] at hχ
    have hden_pos : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := by positivity
    have h1 : 16 < Real.sqrt (1 + ‖w‖ ^ 2) := by
      have h2 := (div_lt_iff₀ hden_pos).mp hχ
      linarith
    have hsq : (16 : ℝ) ^ 2 < 1 + ‖w‖ ^ 2 := by
      have h3 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h3
    nlinarith [norm_nonneg w]

private lemma norm_sub_lt_one_of_norm_eq_three_halves {w w₀ : ℂ} (hw₀ : ‖w₀‖ = 3 / 2)
    (hχ : Complex.sphericalChordalDist (w : OnePoint ℂ) (w₀ : OnePoint ℂ) ≤ 1 / 16) :
    ‖w - w₀‖ < 1 := by
  rw [Complex.sphericalChordalDist_coe_coe, hw₀] at hχ
  have hden_pos : 0 < Real.sqrt ((1 + ‖w‖ ^ 2) * (1 + (3 / 2) ^ 2)) := by positivity
  have hmul : 32 * ‖w - w₀‖ ≤ Real.sqrt ((1 + ‖w‖ ^ 2) * (1 + (3 / 2) ^ 2)) := by
    have h1 := (div_le_iff₀ hden_pos).mp hχ
    linarith
  have hsq : (32 * ‖w - w₀‖) ^ 2 ≤ (1 + ‖w‖ ^ 2) * (13 / 4) := by
    have h1 := pow_le_pow_left₀ (by positivity) hmul 2
    rw [Real.sq_sqrt (by positivity)] at h1
    linarith
  have hcw : ‖w‖ ≤ 3 / 2 + ‖w - w₀‖ := by
    linarith [norm_le_norm_sub_add w w₀]
  have hw2 : 1 + ‖w‖ ^ 2 ≤ 1 + (3 / 2 + ‖w - w₀‖) ^ 2 := by
    nlinarith [norm_nonneg w, norm_nonneg (w - w₀)]
  nlinarith [norm_nonneg (w - w₀), sq_nonneg (‖w - w₀‖ - 1)]

private lemma convex_openStrip (a b : ℝ) :
    Convex ℝ {w : ℂ | a < w.re ∧ w.re < b} := by
  intro u hu v hv s t hs ht hst
  refine ⟨?_, ?_⟩
  · calc
      a = s * a + t * a := by linear_combination -a * hst
      _ < s * u.re + t * v.re := by
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have ht1 : t = 1 := by linarith
          subst ht1
          linarith [hv.1]
        · nlinarith [hu.1, hv.1]
      _ = (s • u + t • v).re := by simp [Complex.add_re, Complex.real_smul]
  · calc
      (s • u + t • v).re = s * u.re + t * v.re := by simp [Complex.add_re, Complex.real_smul]
      _ < s * b + t * b := by
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have ht1 : t = 1 := by linarith
          subst ht1
          linarith [hv.2]
        · nlinarith [hu.2, hv.2]
      _ = b := by linear_combination b * hst

private lemma isSimplyConnected_openStrip {a b : ℝ} (hab : a < b) :
    IsSimplyConnected {w : ℂ | a < w.re ∧ w.re < b} := by
  let S : Set ℂ := {w : ℂ | a < w.re ∧ w.re < b}
  have hne : S.Nonempty := ⟨(((a + b) / 2 : ℝ) : ℂ), by
    simp only [S, mem_ofPred, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩⟩
  have _ : ContractibleSpace S := (convex_openStrip a b).contractibleSpace hne
  exact SimplyConnectedSpace.ofContractible S

private lemma exists_two_frequently_taken {aₑ : ℂ} {rₑ : ℝ} {H : ℂ → OnePoint ℂ}
    (homit : ∀ ρ, 0 < ρ → ρ ≤ rₑ →
      ∀ v₁ v₂ v₃ : OnePoint ℂ, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        ∃ z ∈ ball aₑ ρ \ {aₑ}, H z = v₁ ∨ H z = v₂ ∨ H z = v₃) :
    ∃ c₁ c₂ : ℂ, c₁ ≠ c₂ ∧ ‖c₁‖ ≤ 1 ∧ ‖c₂‖ ≤ 1 ∧ 1 ≤ ‖c₁ - c₂‖ ∧
      (∀ ρ, 0 < ρ → ρ ≤ rₑ → ∃ z ∈ ball aₑ ρ \ {aₑ}, H z = (c₁ : OnePoint ℂ)) ∧
      (∀ ρ, 0 < ρ → ρ ≤ rₑ → ∃ z ∈ ball aₑ ρ \ {aₑ}, H z = (c₂ : OnePoint ℂ)) := by
  let P (c : ℂ) : Prop := ∀ ρ, 0 < ρ → ρ ≤ rₑ →
    ∃ z ∈ ball aₑ ρ \ {aₑ}, H z = (c : OnePoint ℂ)
  let pts : Fin 4 → ℂ := ![0, 1, -1, Complex.I]
  have hnorm_le : ∀ i : Fin 4, ‖pts i‖ ≤ 1 := by
    intro i
    fin_cases i
    · simp [pts]
    · simp [pts]
    · simp [pts]
    · simp [pts]
  have hdist_ge : ∀ i j : Fin 4, i ≠ j → 1 ≤ ‖pts i - pts j‖ := by
    intro i j hij
    have hsq : 1 ≤ ‖pts i - pts j‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      fin_cases i
      · fin_cases j
        · exact absurd rfl hij
        · norm_num [pts]
        · norm_num [pts]
        · norm_num [pts]
      · fin_cases j
        · norm_num [pts]
        · exact absurd rfl hij
        · norm_num [pts]
        · norm_num [pts]
      · fin_cases j
        · norm_num [pts]
        · norm_num [pts]
        · exact absurd rfl hij
        · norm_num [pts]
      · fin_cases j
        · norm_num [pts]
        · norm_num [pts]
        · norm_num [pts]
        · exact absurd rfl hij
    nlinarith [norm_nonneg (pts i - pts j)]
  have hinj_pts : Injective pts := fun i j hij ↦ by
    by_contra hne
    have h1 := hdist_ge i j hne
    rw [hij, sub_self, norm_zero] at h1
    linarith
  have hnot_three : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      P (pts i) ∨ P (pts j) ∨ P (pts k) := by
    intro i j k hij hik hjk
    by_contra hall
    push Not at hall
    obtain ⟨hni, hnj, hnk⟩ := hall
    simp only [P, not_forall, not_exists] at hni hnj hnk
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_le, h₁⟩ := hni
    obtain ⟨ρ₂, hρ₂_pos, hρ₂_le, h₂⟩ := hnj
    obtain ⟨ρ₃, hρ₃_pos, hρ₃_le, h₃⟩ := hnk
    let ρ := min ρ₁ (min ρ₂ ρ₃)
    have hρ_pos : 0 < ρ := lt_min hρ₁_pos (lt_min hρ₂_pos hρ₃_pos)
    have hρ_le : ρ ≤ rₑ := (min_le_left _ _).trans hρ₁_le
    obtain ⟨z, hz, hhit⟩ := homit ρ hρ_pos hρ_le
      (pts i : OnePoint ℂ) (pts j : OnePoint ℂ) (pts k : OnePoint ℂ)
      (OnePoint.coe_injective.ne (hinj_pts.ne hij))
      (OnePoint.coe_injective.ne (hinj_pts.ne hik))
      (OnePoint.coe_injective.ne (hinj_pts.ne hjk))
    rcases hhit with hi | hj | hk
    · exact h₁ z ⟨⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩, hi⟩
    · exact h₂ z ⟨⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz.1, hz.2⟩, hj⟩
    · exact h₃ z ⟨⟨ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz.1, hz.2⟩, hk⟩
  have hex_pair : ∃ i j : Fin 4, i ≠ j ∧ P (pts i) ∧ P (pts j) := by
    by_cases h0 : P (pts 0)
    · rcases hnot_three 1 2 3 (by decide) (by decide) (by decide) with h1 | h2 | h3
      · exact ⟨0, 1, by decide, h0, h1⟩
      · exact ⟨0, 2, by decide, h0, h2⟩
      · exact ⟨0, 3, by decide, h0, h3⟩
    · have h12 : P (pts 1) ∨ P (pts 2) := by
        rcases hnot_three 0 1 2 (by decide) (by decide) (by decide) with h | h | h
        · exact absurd h h0
        · exact Or.inl h
        · exact Or.inr h
      rcases h12 with h1 | h2
      · rcases hnot_three 0 2 3 (by decide) (by decide) (by decide) with h | h2 | h3
        · exact absurd h h0
        · exact ⟨1, 2, by decide, h1, h2⟩
        · exact ⟨1, 3, by decide, h1, h3⟩
      · rcases hnot_three 0 1 3 (by decide) (by decide) (by decide) with h | h1 | h3
        · exact absurd h h0
        · exact ⟨2, 1, by decide, h2, h1⟩
        · exact ⟨2, 3, by decide, h2, h3⟩
  obtain ⟨i, j, hij, hi, hj⟩ := hex_pair
  exact ⟨pts i, pts j, hinj_pts.ne hij, hnorm_le i, hnorm_le j, hdist_ge i j hij, hi, hj⟩

private lemma mem_thickening_annulus {aₑ z : ℂ} {r₁ r₂ ε : ℝ}
    (hr₁₂ : r₁ ≤ r₂) (hε : 0 < ε) (hd_pos : 0 < dist z aₑ)
    (h1 : r₁ - ε < dist z aₑ) (h2 : dist z aₑ < r₂ + ε) (hr₁_pos : 0 < r₁) :
    z ∈ thickening ε (closedBall aₑ r₂ \ ball aₑ r₁) := by
  rw [mem_thickening_iff]
  by_cases hlow : dist z aₑ < r₁
  · let w_in : ℂ := aₑ + ((r₁ / dist z aₑ : ℝ) : ℂ) * (z - aₑ)
    have hw_dist : dist w_in aₑ = r₁ := by
      rw [dist_self_add_left, norm_mul, ← dist_eq_norm, Complex.norm_real,
        Real.norm_of_nonneg (div_pos hr₁_pos hd_pos).le, div_mul_cancel₀ _ hd_pos.ne']
    refine ⟨w_in, ⟨mem_closedBall.mpr (hw_dist.le.trans hr₁₂),
      fun hb ↦ not_lt.mpr hw_dist.ge (mem_ball.mp hb)⟩, ?_⟩
    have hsub : z - w_in = (((dist z aₑ - r₁) / dist z aₑ : ℝ) : ℂ) * (z - aₑ) := by
      dsimp only [w_in]
      have hd_nz : (dist z aₑ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      push_cast
      field_simp [hd_nz]
      ring
    rw [dist_eq_norm, hsub, norm_mul, ← dist_eq_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne',
      abs_of_neg (sub_neg.mpr hlow), neg_sub]
    linarith
  · by_cases hhigh : r₂ < dist z aₑ
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr₁₂
      let w_out : ℂ := aₑ + ((r₂ / dist z aₑ : ℝ) : ℂ) * (z - aₑ)
      have hw_dist : dist w_out aₑ = r₂ := by
        rw [dist_self_add_left, norm_mul, ← dist_eq_norm, Complex.norm_real,
          Real.norm_of_nonneg (div_pos hr₂_pos hd_pos).le, div_mul_cancel₀ _ hd_pos.ne']
      refine ⟨w_out, ⟨mem_closedBall.mpr hw_dist.le,
        fun hb ↦ not_lt.mpr hr₁₂ (hw_dist ▸ mem_ball.mp hb)⟩, ?_⟩
      have hsub : z - w_out = (((dist z aₑ - r₂) / dist z aₑ : ℝ) : ℂ) * (z - aₑ) := by
        dsimp only [w_out]
        have hd_nz : (dist z aₑ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
        push_cast
        field_simp [hd_nz]
        ring
      rw [dist_eq_norm, hsub, norm_mul, ← dist_eq_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hd_pos, div_mul_cancel₀ _ hd_pos.ne',
        abs_of_pos (sub_pos.mpr hhigh)]
      linarith
    · exact ⟨z, ⟨mem_closedBall.mpr (not_lt.mp hhigh), fun hb ↦ hlow (mem_ball.mp hb)⟩,
        by simp [hε]⟩

private lemma mdifferentiableOn_exp_lift {aₑ : ℂ} {rₑ : ℝ} (hrₑ : 0 < rₑ)
    {H : ℂ → OnePoint ℂ} (hH : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H (ball aₑ rₑ \ {aₑ})) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun ζ ↦ H (aₑ + ((rₑ / 2 : ℝ) : ℂ) * Complex.exp ζ)) {w : ℂ | w.re < 0} := by
  have hD_open : IsOpen (ball aₑ rₑ \ {aₑ}) := isOpen_ball.sdiff isClosed_singleton
  intro w hw
  have hexp_lt : Real.exp w.re < 1 := Real.exp_lt_one_iff.mpr hw
  have hnorm : ‖((rₑ / 2 : ℝ) : ℂ) * Complex.exp w‖ = (rₑ / 2) * Real.exp w.re := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hrₑ).le, Complex.norm_exp]
  have hpt : aₑ + ((rₑ / 2 : ℝ) : ℂ) * Complex.exp w ∈ ball aₑ rₑ \ {aₑ} := by
    refine ⟨?_, fun heq ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (half_pos hrₑ).ne')
      (Complex.exp_ne_zero w) (add_eq_left.mp (mem_singleton_iff.mp heq))⟩
    rw [mem_ball, dist_self_add_left, hnorm]
    nlinarith [Real.exp_pos w.re]
  have hinner : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun ζ : ℂ ↦ aₑ + ((rₑ / 2 : ℝ) : ℂ) * Complex.exp ζ) w :=
    mdifferentiableAt_iff_differentiableAt.mpr
      ((Complex.differentiableAt_exp.const_mul _).const_add _)
  exact (((hH _ hpt).mdifferentiableAt (hD_open.mem_nhds hpt)).comp w
    hinner).mdifferentiableWithinAt

/-- **Spherical-derivative non-vanishing near an essential singularity**: if
$H : D(aₑ, rₑ) \setminus \{aₑ\} \to \widehat{\mathbb{C}}$ is holomorphic ($rₑ > 0$) and omits
at most two values on every punctured ball $D(aₑ, \rho) \setminus \{aₑ\}$ ($0 < \rho \le rₑ$),
then $\Psi(w) = H(aₑ + (rₑ / 2) e^w)$ satisfies
$\limsup_{\mathrm{Re}\, w \to -\infty} \Psi^\sharp(w) > 0$. -/
theorem exists_sphericalDeriv_away_zero_of_omits_le_two {aₑ : ℂ} {rₑ : ℝ} (hrₑ : 0 < rₑ)
    {H : ℂ → OnePoint ℂ} (hH : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H (ball aₑ rₑ \ {aₑ}))
    (homit : ∀ ρ, 0 < ρ → ρ ≤ rₑ →
      ∀ v₁ v₂ v₃ : OnePoint ℂ, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        ∃ z ∈ ball aₑ ρ \ {aₑ}, H z = v₁ ∨ H z = v₂ ∨ H z = v₃) :
    ∃ δ₀ > 0, ∀ K > 0, ∃ w : ℂ, w.re < -K ∧
      δ₀ ≤ Complex.meromorphicSphericalDeriv
        (fun ζ ↦ H (aₑ + ((rₑ / 2 : ℝ) : ℂ) * Complex.exp ζ)) w := by
  let Ψ : ℂ → OnePoint ℂ := fun ζ ↦ H (aₑ + ((rₑ / 2 : ℝ) : ℂ) * Complex.exp ζ)
  let δ₀ : ℝ := 1 / (64 * Real.pi)
  have hδ₀_pos : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hK_pos, hΨ_small⟩ := hcon
  -- `Ψ` is holomorphic on `{w | w.re < 0}`, hence on the convex half-plane `{w | w.re < -K}`.
  have hD_open : IsOpen (ball aₑ rₑ \ {aₑ}) := isOpen_ball.sdiff isClosed_singleton
  have hΨ_md_neg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ {w : ℂ | w.re < 0} :=
    mdifferentiableOn_exp_lift hrₑ hH
  let U_K : Set ℂ := {w : ℂ | w.re < -K}
  have hUK_open : IsOpen U_K := isOpen_lt Complex.continuous_re continuous_const
  have hUK_conv : Convex ℝ U_K := by
    intro u hu v hv s t hs ht hst
    have hlin : (s • u + t • v).re = s * u.re + t * v.re := by
      simp [Complex.add_re, Complex.real_smul]
    change (s • u + t • v).re < -K
    rw [hlin]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      nlinarith [hv.out]
    · calc
        s * u.re + t * v.re < s * (-K) + t * (-K) := by nlinarith [hu.out, hv.out]
        _ = -K := by linear_combination -K * hst
  -- Chordal diameter on every circle `sphere aₑ r` (`0 < r < r_K`) is at most `1 / 16`.
  let r_K : ℝ := (rₑ / 2) * Real.exp (-K)
  have hrK_pos : 0 < r_K := mul_pos (half_pos hrₑ) (Real.exp_pos _)
  have hrK_lt : r_K < rₑ / 2 := by
    have hexp_lt : Real.exp (-K) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [r_K]
    nlinarith [half_pos hrₑ, Real.exp_pos (-K)]
  have hcircle_diam : ∀ r : ℝ, 0 < r → r < r_K →
      ∀ z₁ ∈ sphere aₑ r, ∀ z₂ ∈ sphere aₑ r,
        Complex.sphericalChordalDist (H z₁) (H z₂) ≤ 1 / 16 := by
    intro r hr_pos hr_lt z₁ hz₁ z₂ hz₂
    have hquo_pos : 0 < r / (rₑ / 2) := div_pos hr_pos (half_pos hrₑ)
    have hquo_lt : r / (rₑ / 2) < Real.exp (-K) := by
      rw [div_lt_iff₀ (half_pos hrₑ)]
      dsimp only [r_K] at hr_lt
      linarith
    let x : ℝ := Real.log (r / (rₑ / 2))
    have hx_lt : x < -K := by
      rw [← Real.log_exp (-K)]
      exact Real.log_lt_log hquo_pos hquo_lt
    let u₁ : ℂ := (z₁ - aₑ) / (r : ℂ)
    let u₂ : ℂ := (z₂ - aₑ) / (r : ℂ)
    have hΨ_eq : ∀ z ∈ sphere aₑ r,
        Ψ ((x : ℂ) + (Complex.arg ((z - aₑ) / (r : ℂ)) : ℂ) * Complex.I) = H z := by
      intro z hz
      let u : ℂ := (z - aₑ) / (r : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_div, ← dist_eq_norm, mem_sphere.mp hz, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
      have hexp_u : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
        have h1 := Complex.norm_mul_exp_arg_mul_I u
        rwa [hu_norm, Complex.ofReal_one, one_mul] at h1
      dsimp only [Ψ]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hquo_pos, hexp_u]
      have hr_nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hrₑ_nz : (rₑ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrₑ.ne'
      congr 1
      dsimp only [u]
      push_cast
      field_simp [hr_nz, hrₑ_nz]
      ring
    let θ₁ : ℝ := Complex.arg u₁
    let θ₂ : ℝ := Complex.arg u₂
    let w₁ : ℂ := (x : ℂ) + (θ₁ : ℂ) * Complex.I
    let w₂ : ℂ := (x : ℂ) + (θ₂ : ℂ) * Complex.I
    have hw₁_UK : w₁ ∈ U_K := by simpa [U_K, w₁] using hx_lt
    have hw₂_UK : w₂ ∈ U_K := by simpa [U_K, w₂] using hx_lt
    have hΨw₁ : Ψ w₁ = H z₁ := hΨ_eq z₁ hz₁
    have hΨw₂ : Ψ w₂ = H z₂ := hΨ_eq z₂ hz₂
    have hdist_w : dist w₁ w₂ ≤ 2 * Real.pi := by
      have hsub : w₁ - w₂ = ((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I := by
        dsimp only [w₁, w₂]
        push_cast
        ring
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 := Complex.neg_pi_lt_arg u₁
      have h2 := Complex.arg_le_pi u₁
      have h3 := Complex.neg_pi_lt_arg u₂
      have h4 := Complex.arg_le_pi u₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← hΨw₁, ← hΨw₂]
    have hlip := Complex.sphericalChordalDist_le_two_mul_of_convex hUK_open hUK_conv
      (hΨ_md_neg.mono fun w hw ↦ lt_trans hw (neg_lt_zero.mpr hK_pos))
      (fun w hw ↦ (hΨ_small w hw).le) hw₁_UK hw₂_UK
    calc
      Complex.sphericalChordalDist (Ψ w₁) (Ψ w₂) ≤ 2 * δ₀ * dist w₁ w₂ := hlip
      _ ≤ 2 * δ₀ * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left hdist_w (by positivity)
      _ = 1 / 16 := by
        dsimp only [δ₀]
        field_simp [Real.pi_ne_zero]
        ring
  obtain ⟨c₁, c₂, _, hc₁_norm, _, hc_diff, hc₁_freq, hc₂_freq⟩ :=
    exists_two_frequently_taken homit
  let H_aff : ℂ → ℂ := fun z ↦ OnePoint.affineChart (H z)
  -- Split according to whether `H` has poles arbitrarily close to `aₑ`.
  by_cases hpole_freq : ∀ ρ, 0 < ρ → ρ ≤ r_K → ∃ z ∈ ball aₑ ρ \ {aₑ}, H z = ∞
  · -- Subcase B: `∞` and `c₁` are both taken arbitrarily close to `aₑ`.
    obtain ⟨z_pole, hz_pole, hHz_pole⟩ := hpole_freq (r_K / 2) (half_pos hrK_pos)
      (half_lt_self hrK_pos).le
    let r_p : ℝ := dist z_pole aₑ
    have hrp_pos : 0 < r_p := dist_pos.mpr hz_pole.2
    have hrp_lt : r_p < r_K := (mem_ball.mp hz_pole.1).trans (half_lt_self hrK_pos)
    obtain ⟨z_low, hz_low, hHz_low⟩ := hc₁_freq r_p hrp_pos
      (hrp_lt.le.trans (hrK_lt.le.trans (half_lt_self hrₑ).le))
    let r_low : ℝ := dist z_low aₑ
    have hr_low_pos : 0 < r_low := dist_pos.mpr hz_low.2
    have hr_low_lt : r_low < r_p := mem_ball.mp hz_low.1
    have hlow_circle : ∀ z ∈ sphere aₑ r_low, H z ≠ ∞ ∧ ‖H_aff z‖ < 3 / 2 := by
      intro z hz
      have hχ : Complex.sphericalChordalDist (H z) (c₁ : OnePoint ℂ) ≤ 1 / 16 := by
        rw [← hHz_low]
        exact hcircle_diam r_low hr_low_pos (hr_low_lt.trans hrp_lt) z hz z_low
          (mem_sphere.mpr rfl)
      have hfin : H z ≠ ∞ := ne_infty_of_chordal_coe_le hc₁_norm hχ
      refine ⟨hfin, ?_⟩
      induction hHz : H z using OnePoint.rec with
      | infty => exact absurd hHz hfin
      | coe u =>
        rw [hHz] at hχ
        have hsub := norm_sub_lt_one_div_seven_of_chordal_le hc₁_norm hχ
        have h_aff : H_aff z = u := by simp [H_aff, hHz]
        rw [h_aff]
        linarith [norm_le_norm_sub_add u c₁, hc₁_norm]
    -- Smallest pole radius in `[r_low, r_p]`.
    let K_ann : Set ℂ := closedBall aₑ r_p \ ball aₑ r_low
    have hK_ann_cpt : IsCompact K_ann :=
      (isCompact_closedBall aₑ r_p).of_isClosed_subset
        (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
    have hK_ann_D : K_ann ⊆ ball aₑ rₑ \ {aₑ} := by
      intro z ⟨hz1, hz2⟩
      refine ⟨mem_ball.mpr ((mem_closedBall.mp hz1).trans_lt
        (hrp_lt.trans (hrK_lt.trans (half_lt_self hrₑ)))), ?_⟩
      intro heq
      rw [heq] at hz2
      exact hz2 (mem_ball_self hr_low_pos)
    let P_set : Set ℂ := {z ∈ K_ann | H z = ∞}
    have hP_closed : IsClosed P_set :=
      (hH.continuousOn.mono hK_ann_D).preimage_isClosed_of_isClosed
        (isClosed_closedBall.sdiff isOpen_ball) isClosed_singleton
    have hP_cpt : IsCompact P_set :=
      hK_ann_cpt.of_isClosed_subset hP_closed fun _ hz ↦ hz.1
    have hzp_mem : z_pole ∈ P_set :=
      ⟨⟨mem_closedBall.mpr le_rfl, fun h ↦ not_lt.mpr (mem_ball.mp h).le hr_low_lt⟩, hHz_pole⟩
    obtain ⟨z_min, hz_min, hmin_rad⟩ := hP_cpt.exists_isMinOn ⟨z_pole, hzp_mem⟩
      (continuous_id.dist continuous_const).continuousOn
    let r_min : ℝ := dist z_min aₑ
    have hr_min_gt : r_low < r_min := by
      have hge : r_low ≤ r_min := not_lt.mp fun hlt ↦ hz_min.1.2 (mem_ball.mpr hlt)
      refine lt_of_le_of_ne hge fun heq ↦ ?_
      exact (hlow_circle z_min (mem_sphere.mpr heq.symm)).1 hz_min.2
    have hr_min_le : r_min ≤ r_p := mem_closedBall.mp hz_min.1.1
    -- On `sphere aₑ r_min`, `χ(H z, ∞) ≤ 1 / 16 < 1 / 8`; step slightly inward to `ρ' < r_min`.
    have hmin_sph_lt : ∀ z ∈ sphere aₑ r_min,
        Complex.sphericalChordalDist (H z) ∞ < 1 / 8 := by
      intro z hz
      have hle : Complex.sphericalChordalDist (H z) ∞ ≤ 1 / 16 := by
        rw [← hz_min.2]
        exact hcircle_diam r_min (hr_low_pos.trans hr_min_gt) (hr_min_le.trans_lt hrp_lt)
          z hz z_min (mem_sphere.mpr rfl)
      linarith
    let V_inf : Set ℂ := {z ∈ ball aₑ rₑ \ {aₑ} | Complex.sphericalChordalDist (H z) ∞ < 1 / 8}
    have hV_inf_open : IsOpen V_inf := by
      have hcont : ContinuousOn (fun z ↦ Complex.sphericalChordalDist (H z) ∞)
          (ball aₑ rₑ \ {aₑ}) :=
        (Complex.continuous_sphericalChordalDist_right ∞).comp_continuousOn hH.continuousOn
      exact hcont.isOpen_inter_preimage hD_open (isOpen_gt' (1 / 8))
    have hsph_sub_V : sphere aₑ r_min ⊆ V_inf := by
      intro z hz
      refine ⟨hK_ann_D ⟨mem_closedBall.mpr ((mem_sphere.mp hz).le.trans hr_min_le), ?_⟩,
        hmin_sph_lt z hz⟩
      intro hb
      have hlt := mem_ball.mp hb
      rw [mem_sphere.mp hz] at hlt
      exact not_lt.mpr hr_min_gt.le hlt
    have hex_thick : ∃ ε_t : ℝ, 0 < ε_t ∧ thickening ε_t (sphere aₑ r_min) ⊆ V_inf :=
      (isCompact_sphere aₑ r_min).exists_thickening_subset_open hV_inf_open hsph_sub_V
    obtain ⟨ε_t, hε_t_pos, hthick⟩ := hex_thick
    let ρ' : ℝ := max ((r_low + r_min) / 2) (r_min - ε_t / 2)
    have hρ'_gt : r_low < ρ' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hρ'_lt : ρ' < r_min := max_lt (by linarith) (by linarith)
    have hno_poles : ∀ z ∈ closedBall aₑ ρ' \ ball aₑ r_low, H z ≠ ∞ := by
      intro z ⟨hz1, hz2⟩ hinf
      have hzP : z ∈ P_set :=
        ⟨⟨mem_closedBall.mpr ((mem_closedBall.mp hz1).trans (hρ'_lt.le.trans hr_min_le)), hz2⟩,
          hinf⟩
      have hge : r_min ≤ dist z aₑ := isMinOn_iff.mp hmin_rad z hzP
      linarith [mem_closedBall.mp hz1]
    have hρ'_seven : ∀ z ∈ sphere aₑ ρ', 7 ≤ ‖H_aff z‖ := by
      intro z hz
      have hz_th : z ∈ thickening ε_t (sphere aₑ r_min) := by
        rw [mem_thickening_iff]
        let w_proj : ℂ := aₑ + (r_min / ρ' : ℂ) * (z - aₑ)
        have hρ'_pos : 0 < ρ' := hr_low_pos.trans hρ'_gt
        have hw_sph : w_proj ∈ sphere aₑ r_min := by
          rw [mem_sphere, dist_self_add_left, norm_mul, ← dist_eq_norm, mem_sphere.mp hz,
            ← Complex.ofReal_div, Complex.norm_real,
            Real.norm_of_nonneg (div_pos (hr_low_pos.trans hr_min_gt) hρ'_pos).le,
            div_mul_cancel₀ _ hρ'_pos.ne']
        refine ⟨w_proj, hw_sph, ?_⟩
        have hdiff_zw : z - w_proj = (((ρ' - r_min) / ρ' : ℝ) : ℂ) * (z - aₑ) := by
          dsimp only [w_proj]
          have hρ'_nz : (ρ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ'_pos.ne'
          push_cast
          field_simp [hρ'_nz]
          ring
        rw [dist_eq_norm, hdiff_zw, norm_mul, ← dist_eq_norm, mem_sphere.mp hz, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_of_pos hρ'_pos, div_mul_cancel₀ _ hρ'_pos.ne',
          abs_of_neg (sub_neg.mpr hρ'_lt), neg_sub]
        linarith [le_max_right ((r_low + r_min) / 2) (r_min - ε_t / 2)]
      have hz_fin : H z ≠ ∞ :=
        hno_poles z ⟨sphere_subset_closedBall hz, fun hb ↦ by
          have hlt := mem_ball.mp hb
          rw [mem_sphere.mp hz] at hlt
          exact not_lt.mpr hρ'_gt.le hlt⟩
      exact norm_ge_seven_of_chordal_infty_lt hz_fin (hthick hz_th).2
    -- Choose a slightly larger open annulus `{r_low - η < dist z aₑ < ρ' + η}` free of poles.
    let K_closed : Set ℂ := closedBall aₑ ρ' \ ball aₑ r_low
    have hK_closed_cpt : IsCompact K_closed :=
      (isCompact_closedBall aₑ ρ').of_isClosed_subset
        (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
    let U_fin : Set ℂ := {z ∈ ball aₑ rₑ \ {aₑ} | H z ≠ ∞}
    have hU_fin_open : IsOpen U_fin :=
      hH.continuousOn.isOpen_inter_preimage hD_open isOpen_ne
    have hK_sub_Ufin : K_closed ⊆ U_fin := fun z hz ↦
      ⟨hK_ann_D ⟨mem_closedBall.mpr ((mem_closedBall.mp hz.1).trans (hρ'_lt.le.trans hr_min_le)),
        hz.2⟩, hno_poles z hz⟩
    obtain ⟨η_f, hη_f_pos, hth_fin⟩ :=
      hK_closed_cpt.exists_thickening_subset_open hU_fin_open hK_sub_Ufin
    let η : ℝ := min (r_low / 2) (η_f / 2)
    have hη_pos : 0 < η := lt_min (half_pos hr_low_pos) (half_pos hη_f_pos)
    let A_open : Set ℂ := {z : ℂ | r_low - η < dist z aₑ ∧ dist z aₑ < ρ' + η}
    have hA_open_isOpen : IsOpen A_open :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
    have hA_sub_Ufin : A_open ⊆ U_fin := fun z ⟨hz1, hz2⟩ ↦
      hth_fin (mem_thickening_annulus hρ'_gt.le hη_f_pos
        (by linarith [min_le_left (r_low / 2) (η_f / 2)])
        (by linarith [min_le_right (r_low / 2) (η_f / 2)])
        (by linarith [min_le_right (r_low / 2) (η_f / 2)]) hr_low_pos)
    have hH_aff_diff : DifferentiableOn ℂ H_aff A_open :=
      Complex.differentiableOn_affineChart_comp hA_open_isOpen
        (hH.mono fun z hz ↦ (hA_sub_Ufin hz).1) fun z hz ↦ (hA_sub_Ufin hz).2
    -- Largest radius `r_m ∈ [r_low, ρ']` where `min_{sphere aₑ r} ‖H_aff‖ ≤ 3 / 2`.
    let Z_small : Set ℂ := {z ∈ K_closed | ‖H_aff z‖ ≤ 3 / 2}
    have hZ_cpt : IsCompact Z_small := by
      have hH_aff_cont : ContinuousOn H_aff K_closed :=
        hH_aff_diff.continuousOn.mono fun z ⟨hz1, hz2⟩ ↦
          ⟨lt_of_lt_of_le (by linarith) (not_lt.mp fun h ↦ hz2 (mem_ball.mp h)),
            lt_of_le_of_lt (mem_closedBall.mp hz1) (by linarith)⟩
      exact hK_closed_cpt.of_isClosed_subset
        (hH_aff_cont.norm.preimage_isClosed_of_isClosed
          (isClosed_closedBall.sdiff isOpen_ball) isClosed_Iic)
        fun _ hz ↦ hz.1
    have hz_low_Z : z_low ∈ Z_small :=
      ⟨⟨mem_closedBall.mpr hρ'_gt.le,
          fun hb ↦ lt_irrefl _ (mem_ball.mp hb)⟩,
        (hlow_circle z_low (mem_sphere.mpr rfl)).2.le⟩
    obtain ⟨z₀, hz₀_Z, hz₀_max⟩ := hZ_cpt.exists_isMaxOn ⟨z_low, hz_low_Z⟩
      (continuous_id.dist continuous_const).continuousOn
    let r_m : ℝ := dist z₀ aₑ
    have hrm_ge : r_low ≤ r_m := isMaxOn_iff.mp hz₀_max z_low hz_low_Z
    have hrm_lt : r_m < ρ' := by
      refine lt_of_le_of_ne (mem_closedBall.mp hz₀_Z.1.1) fun heq ↦ ?_
      have h7 := hρ'_seven z₀ (mem_sphere.mpr heq)
      linarith [hz₀_Z.2]
    have hrm_pos : 0 < r_m := hr_low_pos.trans_le hrm_ge
    -- For every `z ∈ K_closed` with `r_m ≤ dist z aₑ`, `3 / 2 ≤ ‖H_aff z‖`.
    have hge_three_halves : ∀ z ∈ K_closed, r_m ≤ dist z aₑ → 3 / 2 ≤ ‖H_aff z‖ := by
      intro z hzK hge
      by_contra hlt
      push Not at hlt
      have hz_A : z ∈ A_open :=
        ⟨lt_of_lt_of_le (by linarith) (not_lt.mp fun h ↦ hzK.2 (mem_ball.mp h)),
          lt_of_le_of_lt (mem_closedBall.mp hzK.1) (by linarith)⟩
      have hcont_at : ContinuousAt (fun w ↦ ‖H_aff w‖) z :=
        (hH_aff_diff.continuousOn.continuousAt (hA_open_isOpen.mem_nhds hz_A)).norm
      obtain ⟨δ_z, hδ_z, hball_lt⟩ := Metric.mem_nhds_iff.mp
        (hcont_at.eventually (gt_mem_nhds hlt))
      have hdz_pos : 0 < dist z aₑ := hrm_pos.trans_le hge
      by_cases heq_ρ : dist z aₑ = ρ'
      · have h7 := hρ'_seven z (mem_sphere.mpr heq_ρ)
        linarith
      · have hdz_lt_ρ : dist z aₑ < ρ' := lt_of_le_of_ne (mem_closedBall.mp hzK.1) heq_ρ
        let s_step : ℝ := min (δ_z / (2 * dist z aₑ)) ((ρ' - dist z aₑ) / (2 * dist z aₑ))
        have hs_pos : 0 < s_step := lt_min (by positivity) (by positivity)
        let w_out : ℂ := aₑ + ((1 + s_step : ℝ) : ℂ) * (z - aₑ)
        have hw_dist : dist w_out aₑ = (1 + s_step) * dist z aₑ := by
          rw [dist_self_add_left, norm_mul, ← dist_eq_norm, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have hw_gt : r_m < dist w_out aₑ := by nlinarith
        have hw_le_ρ : dist w_out aₑ ≤ ρ' := by
          have hs_le : s_step * dist z aₑ ≤ (ρ' - dist z aₑ) / 2 := by
            have h1 := mul_le_mul_of_nonneg_right
              (min_le_right (δ_z / (2 * dist z aₑ)) ((ρ' - dist z aₑ) / (2 * dist z aₑ)))
              hdz_pos.le
            calc
              s_step * dist z aₑ ≤ (ρ' - dist z aₑ) / (2 * dist z aₑ) * dist z aₑ := h1
              _ = (ρ' - dist z aₑ) / 2 := by field_simp [hdz_pos.ne']
          linarith
        have hw_ball : w_out ∈ ball z δ_z := by
          have hsub_wz : w_out - z = (s_step : ℂ) * (z - aₑ) := by
            dsimp only [w_out]
            push_cast
            ring
          rw [mem_ball, dist_eq_norm, hsub_wz, norm_mul, ← dist_eq_norm, Complex.norm_real,
            Real.norm_of_nonneg hs_pos.le]
          have hs_le : s_step * dist z aₑ ≤ δ_z / 2 := by
            have h1 := mul_le_mul_of_nonneg_right
              (min_le_left (δ_z / (2 * dist z aₑ)) ((ρ' - dist z aₑ) / (2 * dist z aₑ)))
              hdz_pos.le
            calc
              s_step * dist z aₑ ≤ δ_z / (2 * dist z aₑ) * dist z aₑ := h1
              _ = δ_z / 2 := by field_simp [hdz_pos.ne']
          linarith
        have hw_Z : w_out ∈ Z_small :=
          ⟨⟨mem_closedBall.mpr hw_le_ρ, fun hb ↦ by linarith [mem_ball.mp hb]⟩,
            (hball_lt hw_ball).le⟩
        have hmax_w : dist w_out aₑ ≤ r_m := isMaxOn_iff.mp hz₀_max w_out hw_Z
        linarith
    have hz₀_norm : ‖H_aff z₀‖ = 3 / 2 :=
      le_antisymm hz₀_Z.2 (hge_three_halves z₀ hz₀_Z.1 le_rfl)
    -- On `sphere aₑ r_m`, `‖H_aff z - H_aff z₀‖ < 1` (hence `‖H_aff z‖ < 5 / 2`).
    have hrm_circle : ∀ z ∈ sphere aₑ r_m, ‖H_aff z - H_aff z₀‖ < 1 := by
      intro z hz
      have hχ : Complex.sphericalChordalDist (H z) (H z₀) ≤ 1 / 16 :=
        hcircle_diam r_m hrm_pos (hrm_lt.trans (hρ'_lt.trans (hr_min_le.trans_lt hrp_lt)))
          z hz z₀ (mem_sphere.mpr rfl)
      have hz_fin : H z ≠ ∞ :=
        hno_poles z ⟨mem_closedBall.mpr ((mem_sphere.mp hz).le.trans hrm_lt.le), fun hb ↦ by
          have hlt := mem_ball.mp hb
          rw [mem_sphere.mp hz] at hlt
          exact not_lt.mpr hrm_ge hlt⟩
      have hz₀_fin : H z₀ ≠ ∞ := hno_poles z₀ hz₀_Z.1
      induction hHz : H z using OnePoint.rec with
      | infty => exact absurd hHz hz_fin
      | coe u =>
        induction hHz₀ : H z₀ using OnePoint.rec with
        | infty => exact absurd hHz₀ hz₀_fin
        | coe u₀ =>
          rw [hHz, hHz₀] at hχ
          have hu : H_aff z = u := by simp [H_aff, hHz]
          have hu₀ : H_aff z₀ = u₀ := by simp [H_aff, hHz₀]
          rw [hu, hu₀]
          exact norm_sub_lt_one_of_norm_eq_three_halves (hu₀ ▸ hz₀_norm) hχ
    -- Thicken `{r_m ≤ dist z aₑ ≤ ρ'}` inside `A_open` so `H_aff` stays nonzero and close to
    -- `H_aff z₀` near `sphere aₑ r_m`.
    let K_sub : Set ℂ := closedBall aₑ ρ' \ ball aₑ r_m
    have hK_sub_cpt : IsCompact K_sub :=
      (isCompact_closedBall aₑ ρ').of_isClosed_subset
        (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
    let U_nz : Set ℂ := {z ∈ A_open | 1 < ‖H_aff z‖}
    have hU_nz_open : IsOpen U_nz :=
      hH_aff_diff.continuousOn.norm.isOpen_inter_preimage hA_open_isOpen isOpen_Ioi
    have hK_sub_Unz : K_sub ⊆ U_nz := by
      intro z ⟨hz1, hz2⟩
      have hge_rm : r_m ≤ dist z aₑ := not_lt.mp fun h ↦ hz2 (mem_ball.mp h)
      have hz_Kc : z ∈ K_closed :=
        ⟨hz1, fun hb ↦ not_lt.mpr (hrm_ge.trans hge_rm) (mem_ball.mp hb)⟩
      have hge_th := hge_three_halves z hz_Kc hge_rm
      exact ⟨⟨lt_of_lt_of_le (by linarith) (hrm_ge.trans hge_rm),
        lt_of_le_of_lt (mem_closedBall.mp hz1) (by linarith)⟩, by linarith⟩
    obtain ⟨η₁, hη₁_pos, hth_nz⟩ :=
      hK_sub_cpt.exists_thickening_subset_open hU_nz_open hK_sub_Unz
    let U_left_z : Set ℂ := {z ∈ U_nz | ‖H_aff z - H_aff z₀‖ < 1}
    have hU_left_open : IsOpen U_left_z :=
      ((hH_aff_diff.continuousOn.mono fun _ (hz : _ ∈ U_nz) ↦ hz.1).sub continuousOn_const)
        |>.norm.isOpen_inter_preimage hU_nz_open isOpen_Iio
    have hsph_rm_sub : sphere aₑ r_m ⊆ U_left_z := fun z hz ↦
      ⟨hK_sub_Unz ⟨mem_closedBall.mpr ((mem_sphere.mp hz).le.trans hrm_lt.le),
        fun hb ↦ lt_irrefl _ ((mem_sphere.mp hz) ▸ mem_ball.mp hb)⟩, hrm_circle z hz⟩
    obtain ⟨η₂, hη₂_pos, hth_left⟩ :=
      (isCompact_sphere aₑ r_m).exists_thickening_subset_open hU_left_open hsph_rm_sub
    -- Lift to logarithmic coordinates `w ↦ H_aff (aₑ + exp w)` on `{x₁ - δ < w.re < x₂ + δ}`.
    let x₁ : ℝ := Real.log r_m
    let x₂ : ℝ := Real.log ρ'
    have hρ'_pos : 0 < ρ' := hrm_pos.trans hrm_lt
    have hx₁₂ : x₁ < x₂ := Real.log_lt_log hrm_pos hrm_lt
    let r_lo : ℝ := max (r_m / 2) (r_m - min η₁ η₂ / 2)
    let r_hi : ℝ := ρ' + η₁ / 2
    let r_mid : ℝ := r_m + min η₁ η₂ / 2
    have hr_lo_pos : 0 < r_lo := lt_of_lt_of_le (half_pos hrm_pos) (le_max_left _ _)
    have hr_lo_lt : r_lo < r_m :=
      max_lt (half_lt_self hrm_pos) (sub_lt_self r_m (half_pos (lt_min hη₁_pos hη₂_pos)))
    have hr_hi_gt : ρ' < r_hi := lt_add_of_pos_right ρ' (half_pos hη₁_pos)
    have hr_mid_gt : r_m < r_mid := lt_add_of_pos_right r_m (half_pos (lt_min hη₁_pos hη₂_pos))
    let a_st : ℝ := Real.log r_lo
    let b_st : ℝ := Real.log r_hi
    let c_st : ℝ := min b_st (Real.log r_mid)
    have ha_lt_x₁ : a_st < x₁ := Real.log_lt_log hr_lo_pos hr_lo_lt
    have hx₂_lt_b : x₂ < b_st := Real.log_lt_log hρ'_pos hr_hi_gt
    have hx₁_lt_c : x₁ < c_st :=
      lt_min (hx₁₂.trans hx₂_lt_b) (Real.log_lt_log hrm_pos hr_mid_gt)
    let U_strip : Set ℂ := {w : ℂ | a_st < w.re ∧ w.re < b_st}
    let V_left : Set ℂ := {w : ℂ | a_st < w.re ∧ w.re < c_st}
    have hU_strip_open : IsOpen U_strip :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hV_sub_U : V_left ⊆ U_strip := fun w hw ↦ ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
    let F_w : ℂ → ℂ := fun w ↦ H_aff (aₑ + Complex.exp w)
    have hmap_U : ∀ w ∈ U_strip, aₑ + Complex.exp w ∈ U_nz := by
      intro w ⟨hw1, hw2⟩
      have hexp_gt : r_lo < Real.exp w.re := by
        rw [← Real.exp_log hr_lo_pos]
        exact Real.exp_lt_exp.mpr hw1
      have hexp_lt : Real.exp w.re < r_hi := by
        rw [← Real.exp_log (hρ'_pos.trans hr_hi_gt)]
        exact Real.exp_lt_exp.mpr hw2
      have hdist_w : dist (aₑ + Complex.exp w) aₑ = Real.exp w.re := by
        rw [dist_self_add_left, Complex.norm_exp]
      have hlo_bound : r_m - min η₁ η₂ / 2 ≤ r_lo := le_max_right _ _
      dsimp only [r_hi] at hexp_lt
      exact hth_nz (mem_thickening_annulus hrm_lt.le hη₁_pos
        (hdist_w ▸ Real.exp_pos w.re)
        (by linarith [min_le_left η₁ η₂]) (by linarith) hrm_pos)
    have hmap_V : ∀ w ∈ V_left, aₑ + Complex.exp w ∈ U_left_z := by
      intro w ⟨hw1, hw2⟩
      have hexp_gt : r_lo < Real.exp w.re := by
        rw [← Real.exp_log hr_lo_pos]
        exact Real.exp_lt_exp.mpr hw1
      have hexp_lt : Real.exp w.re < r_mid := by
        rw [← Real.exp_log (hrm_pos.trans hr_mid_gt)]
        exact Real.exp_lt_exp.mpr (hw2.trans_le (min_le_right _ _))
      apply hth_left
      rw [mem_thickening_iff]
      let r_w : ℝ := Real.exp w.re
      have hrw_pos : 0 < r_w := Real.exp_pos w.re
      let p_sph : ℂ := aₑ + ((r_m / r_w : ℝ) : ℂ) * Complex.exp w
      have hp_sph : p_sph ∈ sphere aₑ r_m := by
        rw [mem_sphere, dist_self_add_left, norm_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (div_pos hrm_pos hrw_pos).le, div_mul_cancel₀ _ hrw_pos.ne']
      refine ⟨p_sph, hp_sph, ?_⟩
      have hsub_p : (aₑ + Complex.exp w) - p_sph =
          (((r_w - r_m) / r_w : ℝ) : ℂ) * Complex.exp w := by
        dsimp only [p_sph]
        have hrw_nz : (r_w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrw_pos.ne'
        push_cast
        field_simp [hrw_nz]
        ring
      rw [dist_eq_norm, hsub_p, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hrw_pos, div_mul_cancel₀ _ hrw_pos.ne', abs_lt]
      have hlo_bound : r_m - min η₁ η₂ / 2 ≤ r_lo := le_max_right _ _
      dsimp only [r_w, r_mid] at *
      exact ⟨by linarith [min_le_right η₁ η₂], by linarith [min_le_right η₁ η₂]⟩
    have hFw_diff : DifferentiableOn ℂ F_w U_strip := fun w hw ↦
      ((hH_aff_diff _ (hmap_U w hw).1).differentiableAt
        (hA_open_isOpen.mem_nhds (hmap_U w hw).1)
        |>.comp w (Complex.differentiableAt_exp.const_add aₑ)).differentiableWithinAt
    have hFw_nz : (0 : ℂ) ∉ F_w '' U_strip := by
      rintro ⟨w, hw, hw0⟩
      have hgt1 := (hmap_U w hw).2
      change 1 < ‖F_w w‖ at hgt1
      rw [hw0, norm_zero] at hgt1
      linarith
    obtain ⟨L, hL_diff, hL_exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp
      (isSimplyConnected_openStrip (ha_lt_x₁.trans (hx₁₂.trans hx₂_lt_b)))
      hU_strip_open hFw_diff hFw_nz
    -- Show `L (w + 2 * π * I) = L w` on `U_strip` using `L_std` on `V_left`.
    have hz₀_nz : H_aff z₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hz₀_norm
      linarith
    have hslit_V : ∀ w ∈ V_left, F_w w / H_aff z₀ ∈ Complex.slitPlane := by
      intro w hw
      have hlt1 : ‖F_w w - H_aff z₀‖ < 1 := (hmap_V w hw).2
      have hquot : ‖F_w w / H_aff z₀ - 1‖ < 2 / 3 := by
        have heq : F_w w / H_aff z₀ - 1 = (F_w w - H_aff z₀) / H_aff z₀ := by
          field_simp [hz₀_nz]
        rw [heq, norm_div, hz₀_norm]
        linarith
      rw [Complex.mem_slitPlane_iff]
      refine Or.inl ?_
      have habs := (Complex.abs_re_le_norm (F_w w / H_aff z₀ - 1)).trans_lt hquot
      rw [Complex.sub_re, Complex.one_re, abs_lt] at habs
      linarith
    let L_std : ℂ → ℂ := fun w ↦ Complex.log (H_aff z₀) + Complex.log (F_w w / H_aff z₀)
    have hL_std_diff : DifferentiableOn ℂ L_std V_left := fun w hw ↦ by
      have hfw_at : DifferentiableAt ℂ F_w w :=
        (hFw_diff w (hV_sub_U hw)).differentiableAt (hU_strip_open.mem_nhds (hV_sub_U hw))
      exact (differentiableAt_const _ |>.add
        ((Complex.differentiableAt_log (hslit_V w hw)).comp w
          (hfw_at.div_const _))).differentiableWithinAt
    have hL_std_exp : EqOn (Complex.exp ∘ L_std) F_w V_left := by
      intro w _
      dsimp only [Function.comp_apply, L_std]
      rw [Complex.exp_add, Complex.exp_log hz₀_nz,
        Complex.exp_log (div_ne_zero (fun h0 ↦ by
          have hgt := (hmap_U w (hV_sub_U ‹w ∈ V_left›)).2
          change 1 < ‖F_w w‖ at hgt
          rw [h0, norm_zero] at hgt
          linarith) hz₀_nz),
        mul_div_cancel₀ _ hz₀_nz]
    have hx₁_V : (x₁ : ℂ) ∈ V_left := ⟨by simp [ha_lt_x₁], by simp [hx₁_lt_c]⟩
    have hx₁_2pi_V : (x₁ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I ∈ V_left := by
      have h0 : ((2 * (Real.pi : ℂ)).im) = 0 := by simp
      simp [V_left, h0, ha_lt_x₁, hx₁_lt_c]
    let c_shift : ℂ := L (x₁ : ℂ) - L_std (x₁ : ℂ)
    have hexp_shift : Complex.exp c_shift = 1 := by
      dsimp only [c_shift]
      have h1 : Complex.exp (L (x₁ : ℂ)) = F_w (x₁ : ℂ) := hL_exp (hV_sub_U hx₁_V)
      have h2 : Complex.exp (L_std (x₁ : ℂ)) = F_w (x₁ : ℂ) := hL_std_exp hx₁_V
      rw [Complex.exp_sub, h1, h2,
        div_self (fun h0 ↦ hFw_nz ⟨(x₁ : ℂ), hV_sub_U hx₁_V, h0⟩)]
    have hV_preconn : IsPreconnected V_left := (convex_openStrip a_st c_st).isPreconnected
    have hL_eq_V : EqOn L (fun w ↦ L_std w + c_shift) V_left :=
      ContinuousOn.eqOn_of_eqOn_exp_comp (hL_diff.mono hV_sub_U).continuousOn
        (hL_std_diff.continuousOn.add continuousOn_const) hV_preconn
        (fun w hw ↦ by
          dsimp only [Function.comp_apply]
          have h1 : Complex.exp (L w) = F_w w := hL_exp (hV_sub_U hw)
          have h2 : Complex.exp (L_std w) = F_w w := hL_std_exp hw
          rw [h1, Complex.exp_add, hexp_shift, mul_one, h2])
        hx₁_V (by simp [c_shift])
    have hFw_per : ∀ w : ℂ, F_w (w + 2 * (Real.pi : ℂ) * Complex.I) = F_w w := fun w ↦ by
      simp [F_w, Complex.exp_add, Complex.exp_two_pi_mul_I]
    have hL_x₁_per : L ((x₁ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) = L (x₁ : ℂ) := by
      simp [hL_eq_V hx₁_2pi_V, hL_eq_V hx₁_V, L_std, hFw_per]
    have hU_shift_maps : ∀ w ∈ U_strip, w + 2 * (Real.pi : ℂ) * Complex.I ∈ U_strip := by
      intro w ⟨hw1, hw2⟩
      have hre : (w + 2 * (Real.pi : ℂ) * Complex.I).re = w.re := by simp
      exact ⟨hre ▸ hw1, hre ▸ hw2⟩
    have hU_preconn : IsPreconnected U_strip := (convex_openStrip a_st b_st).isPreconnected
    have hL_per : ∀ w ∈ U_strip, L (w + 2 * (Real.pi : ℂ) * Complex.I) = L w :=
      ContinuousOn.eqOn_of_eqOn_exp_comp
        (hL_diff.continuousOn.comp (continuous_id.add_const _).continuousOn hU_shift_maps)
        hL_diff.continuousOn hU_preconn
        (fun w hw ↦ by
          dsimp only [Function.comp_apply]
          have h1 : Complex.exp (L (w + 2 * (Real.pi : ℂ) * Complex.I)) =
              F_w (w + 2 * (Real.pi : ℂ) * Complex.I) := hL_exp (hU_shift_maps w hw)
          have h2 : Complex.exp (L w) = F_w w := hL_exp hw
          rw [h1, hFw_per, h2])
        (hV_sub_U hx₁_V) hL_x₁_per
    -- Apply Cauchy-Goursat on the rectangle `[x₁, x₂] × [0, 2π]`.
    let z_rect : ℂ := ⟨x₁, 0⟩
    let w_rect : ℂ := ⟨x₂, 2 * Real.pi⟩
    have hrect_sub : ([[z_rect.re, w_rect.re]] ×ℂ [[z_rect.im, w_rect.im]]) ⊆ U_strip := by
      intro w hw
      have hre_mem : w.re ∈ Icc x₁ x₂ := by
        simpa [z_rect, w_rect, uIcc_of_le hx₁₂.le] using hw.1
      exact ⟨lt_of_lt_of_le ha_lt_x₁ hre_mem.1, lt_of_le_of_lt hre_mem.2 hx₂_lt_b⟩
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      L z_rect w_rect (hL_diff.mono hrect_sub)
    simp only [z_rect, w_rect, Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] at hcauchy
    have hhoriz_eq : (∫ x : ℝ in x₁..x₂, L (x : ℂ)) =
        ∫ x : ℝ in x₁..x₂, L ((x : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hx_mem : x ∈ Icc x₁ x₂ := by rwa [uIcc_of_le hx₁₂.le] at hx
      have hx_U : (x : ℂ) ∈ U_strip :=
        ⟨lt_of_lt_of_le ha_lt_x₁ hx_mem.1, lt_of_le_of_lt hx_mem.2 hx₂_lt_b⟩
      simpa [Complex.ofReal_mul] using (hL_per (x : ℂ) hx_U).symm
    rw [hhoriz_eq, sub_self, zero_add, sub_eq_zero] at hcauchy
    have hvert_eq : (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), L ((x₂ : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), L ((x₁ : ℂ) + (y : ℂ) * Complex.I) :=
      mul_left_cancel₀ Complex.I_ne_zero hcauchy
    have hre_int_eq :
        (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), (L ((x₂ : ℂ) + (y : ℂ) * Complex.I)).re) =
          ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), (L ((x₁ : ℂ) + (y : ℂ) * Complex.I)).re := by
      have hcont₂ : ContinuousOn (fun y : ℝ ↦ L ((x₂ : ℂ) + (y : ℂ) * Complex.I))
          (Icc 0 (2 * Real.pi)) := by
        refine (hL_diff.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_)
        intro y _
        exact ⟨by simp [ha_lt_x₁.trans hx₁₂], by simp [hx₂_lt_b]⟩
      have hcont₁ : ContinuousOn (fun y : ℝ ↦ L ((x₁ : ℂ) + (y : ℂ) * Complex.I))
          (Icc 0 (2 * Real.pi)) := by
        refine (hL_diff.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_)
        intro y _
        exact ⟨by simp [ha_lt_x₁], by simp [hx₁₂.trans hx₂_lt_b]⟩
      have h2 := Complex.reCLM.intervalIntegral_comp_comm
        (hcont₂.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (by positivity))
      have h1 := Complex.reCLM.intervalIntegral_comp_comm
        (hcont₁.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (by positivity))
      simp only [Complex.reCLM_apply] at h1 h2
      exact h2.trans ((congrArg Complex.re hvert_eq).trans h1.symm)
    -- Pointwise real-part bounds: `(L w).re = log ‖F_w w‖`.
    have hre_L_eq : ∀ w ∈ U_strip, (L w).re = Real.log ‖F_w w‖ := by
      intro w hw
      have hexp := congrArg norm (hL_exp hw)
      dsimp only [Function.comp_apply] at hexp
      rw [Complex.norm_exp] at hexp
      rw [← hexp, Real.log_exp]
    have hupper_x₁ : ∀ y : ℝ,
        (L ((x₁ : ℂ) + (y : ℂ) * Complex.I)).re ≤ Real.log (5 / 2) := by
      intro y
      have hw_U : (x₁ : ℂ) + (y : ℂ) * Complex.I ∈ U_strip :=
        ⟨by simp [ha_lt_x₁], by simp [hx₁₂.trans hx₂_lt_b]⟩
      rw [hre_L_eq _ hw_U]
      have hsph : aₑ + Complex.exp ((x₁ : ℂ) + (y : ℂ) * Complex.I) ∈ sphere aₑ r_m := by
        rw [mem_sphere, dist_self_add_left, Complex.norm_exp]
        simp [x₁, Real.exp_log hrm_pos]
      have hlt1 := hrm_circle _ hsph
      have hnorm_lt : ‖F_w ((x₁ : ℂ) + (y : ℂ) * Complex.I)‖ < 5 / 2 := by
        dsimp only [F_w]
        linarith [norm_le_norm_sub_add
          (H_aff (aₑ + Complex.exp ((x₁ : ℂ) + (y : ℂ) * Complex.I))) (H_aff z₀), hz₀_norm]
      have hgt1 := (hmap_U _ hw_U).2
      change 1 < ‖F_w ((x₁ : ℂ) + (y : ℂ) * Complex.I)‖ at hgt1
      exact Real.log_le_log (by linarith) hnorm_lt.le
    have hlower_x₂ : ∀ y : ℝ,
        Real.log 7 ≤ (L ((x₂ : ℂ) + (y : ℂ) * Complex.I)).re := by
      intro y
      have hw_U : (x₂ : ℂ) + (y : ℂ) * Complex.I ∈ U_strip :=
        ⟨by simp [ha_lt_x₁.trans hx₁₂], by simp [hx₂_lt_b]⟩
      rw [hre_L_eq _ hw_U]
      have hsph : aₑ + Complex.exp ((x₂ : ℂ) + (y : ℂ) * Complex.I) ∈ sphere aₑ ρ' := by
        rw [mem_sphere, dist_self_add_left, Complex.norm_exp]
        simp [x₂, Real.exp_log hρ'_pos]
      exact Real.log_le_log (by norm_num) (hρ'_seven _ hsph)
    have hint₂ : IntervalIntegrable
        (fun y : ℝ ↦ (L ((x₂ : ℂ) + (y : ℂ) * Complex.I)).re) MeasureTheory.volume 0
        (2 * Real.pi) := by
      refine ((Complex.continuous_re.comp_continuousOn (hL_diff.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_))
        |>.intervalIntegrable_of_Icc (by positivity))
      intro y _
      exact ⟨by simp [ha_lt_x₁.trans hx₁₂], by simp [hx₂_lt_b]⟩
    have hint₁ : IntervalIntegrable
        (fun y : ℝ ↦ (L ((x₁ : ℂ) + (y : ℂ) * Complex.I)).re) MeasureTheory.volume 0
        (2 * Real.pi) := by
      refine ((Complex.continuous_re.comp_continuousOn (hL_diff.continuousOn.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_))
        |>.intervalIntegrable_of_Icc (by positivity))
      intro y _
      exact ⟨by simp [ha_lt_x₁], by simp [hx₁₂.trans hx₂_lt_b]⟩
    have hge_int : (2 * Real.pi) * Real.log 7 ≤
        ∫ y : ℝ in (0 : ℝ)..(2 * Real.pi), (L ((x₂ : ℂ) + (y : ℂ) * Complex.I)).re := by
      have h1 := intervalIntegral.integral_mono_on (by positivity)
        intervalIntegrable_const hint₂ fun y _ ↦ hlower_x₂ y
      simpa using h1
    have hle_int : (∫ y : ℝ in (0 : ℝ)..(2 * Real.pi),
        (L ((x₁ : ℂ) + (y : ℂ) * Complex.I)).re) ≤ (2 * Real.pi) * Real.log (5 / 2) := by
      have h1 := intervalIntegral.integral_mono_on (by positivity)
        hint₁ intervalIntegrable_const fun y _ ↦ hupper_x₁ y
      simpa using h1
    have hlog_lt : Real.log (5 / 2) < Real.log 7 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    nlinarith [Real.pi_pos, hre_int_eq]
  · -- Subcase A: `H` has no poles on some punctured ball `ball aₑ ρ₀ \ {aₑ}` (`0 < ρ₀ ≤ r_K`).
    push Not at hpole_freq
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_le, hno_poles⟩ := hpole_freq
    have hρ₀_lt_r : ρ₀ < rₑ :=
      (hρ₀_le.trans_lt hrK_lt).trans (half_lt_self hrₑ)
    have hH_aff_diff : DifferentiableOn ℂ H_aff (ball aₑ ρ₀ \ {aₑ}) :=
      Complex.differentiableOn_affineChart_comp (isOpen_ball.sdiff isClosed_singleton)
        (hH.mono fun z ⟨hz1, hz2⟩ ↦ ⟨ball_subset_ball hρ₀_lt_r.le hz1, hz2⟩) hno_poles
    obtain ⟨z₁, hz₁, hHz₁⟩ := hc₁_freq (ρ₀ / 2) (half_pos hρ₀_pos)
      ((half_lt_self hρ₀_pos).le.trans hρ₀_lt_r.le)
    let r₁ : ℝ := dist z₁ aₑ
    have hr₁_pos : 0 < r₁ := dist_pos.mpr hz₁.2
    have hr₁_lt_ρ₀ : r₁ < ρ₀ := (mem_ball.mp hz₁.1).trans (half_lt_self hρ₀_pos)
    obtain ⟨z_B, hz_B, hHz_B⟩ := hc₂_freq r₁ hr₁_pos (hr₁_lt_ρ₀.le.trans hρ₀_lt_r.le)
    let r_B : ℝ := dist z_B aₑ
    have hrB_pos : 0 < r_B := dist_pos.mpr hz_B.2
    have hrB_lt_r₁ : r_B < r₁ := mem_ball.mp hz_B.1
    obtain ⟨z₂, hz₂, hHz₂⟩ := hc₁_freq r_B hrB_pos
      ((hrB_lt_r₁.trans hr₁_lt_ρ₀).le.trans hρ₀_lt_r.le)
    let r₂ : ℝ := dist z₂ aₑ
    have hr₂_pos : 0 < r₂ := dist_pos.mpr hz₂.2
    have hr₂_lt_rB : r₂ < r_B := mem_ball.mp hz₂.1
    -- Maximum modulus on `U_ann := ball aₑ r₁ \ closedBall aₑ r₂` for `z ↦ H_aff z - c₁`.
    let U_ann : Set ℂ := ball aₑ r₁ \ closedBall aₑ r₂
    have hU_ann_bdd : Bornology.IsBounded U_ann :=
      (Metric.isBounded_ball (x := aₑ) (r := r₁)).subset sdiff_subset
    have hcl_sub : closure U_ann ⊆ closedBall aₑ r₁ \ ball aₑ r₂ :=
      closure_minimal (fun z ⟨hz1, hz2⟩ ↦ ⟨ball_subset_closedBall hz1,
        fun hb ↦ hz2 (ball_subset_closedBall hb)⟩)
        (isClosed_closedBall.sdiff isOpen_ball)
    have hcl_in_punc : closure U_ann ⊆ ball aₑ ρ₀ \ {aₑ} := by
      intro z hz
      have ⟨hz1, hz2⟩ := hcl_sub hz
      refine ⟨mem_ball.mpr ((mem_closedBall.mp hz1).trans_lt hr₁_lt_ρ₀), ?_⟩
      intro heq
      rw [heq] at hz2
      exact hz2 (mem_ball_self hr₂_pos)
    have hd_sub : DiffContOnCl ℂ (fun z ↦ H_aff z - c₁) U_ann :=
      ⟨(hH_aff_diff.sub (differentiableOn_const c₁)).mono (subset_closure.trans hcl_in_punc),
        ((hH_aff_diff.sub (differentiableOn_const c₁)).mono hcl_in_punc).continuousOn⟩
    have hfront_le : ∀ z ∈ frontier U_ann, ‖H_aff z - c₁‖ ≤ 1 / 7 := by
      intro z ⟨hz_cl, hz_nint⟩
      have hU_open : IsOpen U_ann := isOpen_ball.sdiff isClosed_closedBall
      rw [hU_open.interior_eq] at hz_nint
      have ⟨hz1, hz2⟩ := hcl_sub hz_cl
      have hd_le : dist z aₑ ≤ r₁ := mem_closedBall.mp hz1
      have hd_ge : r₂ ≤ dist z aₑ := not_lt.mp fun h ↦ hz2 (mem_ball.mp h)
      have hsph_or : z ∈ sphere aₑ r₁ ∨ z ∈ sphere aₑ r₂ := by
        rcases eq_or_lt_of_le hd_le with heq1 | hlt1
        · exact Or.inl (mem_sphere.mpr heq1)
        · rcases eq_or_lt_of_le hd_ge with heq2 | hlt2
          · exact Or.inr (mem_sphere.mpr heq2.symm)
          · exact absurd ⟨mem_ball.mpr hlt1, fun hc ↦ not_lt.mpr (mem_closedBall.mp hc) hlt2⟩
              hz_nint
      rcases hsph_or with hs1 | hs2
      · have hχ : Complex.sphericalChordalDist (H z) (c₁ : OnePoint ℂ) ≤ 1 / 16 := by
          rw [← hHz₁]
          exact hcircle_diam r₁ hr₁_pos (hr₁_lt_ρ₀.trans_le hρ₀_le) z hs1 z₁ (mem_sphere.mpr rfl)
        have hz_fin : H z ≠ ∞ :=
          hno_poles z (hcl_in_punc hz_cl)
        induction hHz : H z using OnePoint.rec with
        | infty => exact absurd hHz hz_fin
        | coe u =>
          rw [hHz] at hχ
          have hu : H_aff z = u := by simp [H_aff, hHz]
          rw [hu]
          exact (norm_sub_lt_one_div_seven_of_chordal_le hc₁_norm hχ).le
      · have hχ : Complex.sphericalChordalDist (H z) (c₁ : OnePoint ℂ) ≤ 1 / 16 := by
          rw [← hHz₂]
          exact hcircle_diam r₂ hr₂_pos
            ((hr₂_lt_rB.trans (hrB_lt_r₁.trans hr₁_lt_ρ₀)).trans_le hρ₀_le)
            z hs2 z₂ (mem_sphere.mpr rfl)
        have hz_fin : H z ≠ ∞ :=
          hno_poles z (hcl_in_punc hz_cl)
        induction hHz : H z using OnePoint.rec with
        | infty => exact absurd hHz hz_fin
        | coe u =>
          rw [hHz] at hχ
          have hu : H_aff z = u := by simp [H_aff, hHz]
          rw [hu]
          exact (norm_sub_lt_one_div_seven_of_chordal_le hc₁_norm hχ).le
    have hzB_U : z_B ∈ U_ann :=
      ⟨mem_ball.mpr hrB_lt_r₁, fun hc ↦ not_lt.mpr (mem_closedBall.mp hc) hr₂_lt_rB⟩
    have hzB_le := Complex.norm_le_of_forall_mem_frontier_norm_le hU_ann_bdd hd_sub hfront_le
      (subset_closure hzB_U)
    have hHzB_aff : H_aff z_B = c₂ := by simp [H_aff, hHz_B]
    rw [hHzB_aff, norm_sub_rev] at hzB_le
    linarith [hc_diff]

/-- **Exponential rescaling near an isolated essential singularity**: if
$H : D(aₑ, rₑ) \setminus \{aₑ\} \to \widehat{\mathbb{C}}$ is holomorphic ($rₑ > 0$) and omits
at most two values on every punctured ball $D(aₑ, \rho) \setminus \{aₑ\}$ ($0 < \rho \le rₑ$),
then there exist $w_k \in \mathbb{C}$ with $\mathrm{Re}\, w_k < -k$, scales
$0 < \rho_k \le 1$, and a nonconstant holomorphic map $g : \mathbb{C} \to \widehat{\mathbb{C}}$
such that $u \mapsto H(aₑ + (rₑ / 2) \exp(w_k + \rho_k u))$ converges chordally locally uniformly
on $\mathbb{C}$ to $g$. -/
theorem exists_exponential_rescaling_of_omits_le_two {aₑ : ℂ} {rₑ : ℝ} (hrₑ : 0 < rₑ)
    {H : ℂ → OnePoint ℂ} (hH : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) H (ball aₑ rₑ \ {aₑ}))
    (homit : ∀ ρ, 0 < ρ → ρ ≤ rₑ →
      ∀ v₁ v₂ v₃ : OnePoint ℂ, v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
        ∃ z ∈ ball aₑ ρ \ {aₑ}, H z = v₁ ∨ H z = v₂ ∨ H z = v₃) :
    ∃ (w_seq : ℕ → ℂ) (ρ_seq : ℕ → ℝ) (g : ℂ → OnePoint ℂ),
      (∀ k : ℕ, (w_seq k).re < -(k : ℝ)) ∧
      (∀ k : ℕ, 0 < ρ_seq k ∧ ρ_seq k ≤ 1) ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      (∃ u₁ u₂ : ℂ, g u₁ ≠ g u₂) ∧
      Complex.TendstoChordallyOn
        (fun k u ↦ H (aₑ + ((rₑ / 2 : ℝ) : ℂ) * Complex.exp (w_seq k + (ρ_seq k : ℂ) * u)))
        g atTop univ := by
  classical
  let Ψ : ℂ → OnePoint ℂ := fun ζ ↦ H (aₑ + ((rₑ / 2 : ℝ) : ℂ) * Complex.exp ζ)
  have hΨ_md_neg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ {w : ℂ | w.re < 0} :=
    mdifferentiableOn_exp_lift hrₑ hH
  obtain ⟨δ₀, hδ₀_pos, hex_w⟩ := exists_sphericalDeriv_away_zero_of_omits_le_two hrₑ hH homit
  choose w₀ hw₀_re hw₀_sph using fun k : ℕ ↦ hex_w ((k : ℝ) + 1) (by positivity)
  let G : ℕ → ℂ → OnePoint ℂ := fun k ζ ↦ Ψ (w₀ k + ζ)
  have hG_md : ∀ (m k : ℕ), MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G (k + (m + 1))) (ball 0 (m + 1)) := by
    intro m k ζ hζ
    have hζ_re : ζ.re < (m : ℝ) + 1 :=
      (Complex.re_le_norm ζ).trans_lt (by simpa [mem_ball_zero_iff] using hζ)
    have hw_re : (w₀ (k + (m + 1))).re < -(((k + (m + 1) : ℕ) : ℝ) + 1) := hw₀_re (k + (m + 1))
    have hsum_neg : (w₀ (k + (m + 1)) + ζ).re < 0 := by
      rw [Complex.add_re]
      push_cast at hw_re
      linarith
    have hopen_neg : IsOpen {w : ℂ | w.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    exact (((hΨ_md_neg _ hsum_neg).mdifferentiableAt (hopen_neg.mem_nhds hsum_neg)).comp ζ
      (mdifferentiableAt_iff_differentiableAt.mpr
        (differentiableAt_id.const_add _))).mdifferentiableWithinAt
  by_cases hnorm_all : ∀ m : ℕ,
      Complex.IsNormalMeromorphicSeqOn (fun k ↦ G (k + (m + 1))) (ball 0 (m + 1))
  · -- Normal on every disc `ball 0 (m + 1)`: extract global limit with `g^♯(0) ≥ δ₀ > 0`.
    have hexh : ∀ R > 0, ∃ M : ℝ, ∀ᶠ k in atTop,
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G k) (ball 0 R) ∧
          ∀ z ∈ ball 0 R, Complex.meromorphicSphericalDeriv (G k) z ≤ M := by
      intro R hR
      let m : ℕ := Nat.ceil R
      have hcb_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) (m + 1) :=
        closedBall_subset_ball (lt_of_le_of_lt (Nat.le_ceil R) (by linarith))
      obtain ⟨M, hM⟩ := (Complex.isNormalMeromorphicSeqOn_iff_locallyBounded_sphericalDeriv
        isOpen_ball (hG_md m)).mp (hnorm_all m) (closedBall 0 R) hcb_sub (isCompact_closedBall 0 R)
      refine ⟨M, eventually_atTop.mpr ⟨m + 1, fun k hk ↦ ?_⟩⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_comm (m + 1) j]
      exact ⟨(hG_md m j).mono (ball_subset_closedBall.trans hcb_sub),
        fun z hz ↦ hM j z (ball_subset_closedBall hz)⟩
    obtain ⟨τ, g, hτ, hg, hconv⟩ :=
      Complex.exists_subseq_tendstoChordallyOn_univ_of_eventually_bounded_sphericalDeriv hexh
    have hg0_ge : δ₀ ≤ Complex.meromorphicSphericalDeriv g 0 := by
      have hev_md1 : ∀ᶠ k in atTop, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G (τ k)) (ball 0 1) := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        have htk : 1 ≤ τ k := hk.trans (hτ.id_le k)
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le htk
        rw [hj, Nat.add_comm 1 j]
        simpa using hG_md 0 j
      have hlim := (hconv.mono (subset_univ (ball 0 1))).tendsto_meromorphicSphericalDeriv
        isOpen_ball hev_md1 (mem_ball_self one_pos)
      refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
      have heq_G : G (τ k) = fun ζ ↦ Ψ (w₀ (τ k) + (1 : ℂ) * ζ) := by
        funext ζ
        simp [G]
      rw [heq_G, Complex.meromorphicSphericalDeriv_comp_affine, norm_one, one_mul, mul_zero,
        add_zero]
      exact hw₀_sph (τ k)
    have hnc : ∃ u₁ u₂ : ℂ, g u₁ ≠ g u₂ := by
      by_contra hall
      push Not at hall
      have hconst : g = fun _ ↦ g 0 := funext fun u ↦ hall u 0
      rw [hconst, Complex.meromorphicSphericalDeriv_const] at hg0_ge
      linarith
    refine ⟨fun k ↦ w₀ (τ k), fun _ ↦ 1, g, ?_, fun _ ↦ ⟨one_pos, le_rfl⟩, hg, hnc, ?_⟩
    · intro k
      have htk : (k : ℝ) ≤ (τ k : ℝ) := Nat.cast_le.mpr (hτ.id_le k)
      linarith [hw₀_re (τ k)]
    · simpa [G, Ψ] using hconv
  · -- Non-normal on some disc `ball 0 (m + 1)`: apply Zalcman rescaling.
    push Not at hnorm_all
    obtain ⟨m, hnot_m⟩ := hnorm_all
    obtain ⟨_, _, φ, z_z, ρ_z, g, hφ, hz_ball, _, hρ_pos, hρ_lim, hg, _, _, hnc, hconv⟩ :=
      Complex.exists_zalcman_rescaling_of_not_isNormalMeromorphicSeqOn isOpen_ball (hG_md m) hnot_m
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hρ_lim.eventually (gt_mem_nhds one_pos))
    let w_seq : ℕ → ℂ := fun k ↦ w₀ (φ (k + N₁) + (m + 1)) + z_z (k + N₁)
    let ρ_seq : ℕ → ℝ := fun k ↦ ρ_z (k + N₁)
    refine ⟨w_seq, ρ_seq, g, ?_,
      fun k ↦ ⟨hρ_pos (k + N₁), (hN₁ (k + N₁) (Nat.le_add_left N₁ k)).le⟩, hg, hnc, ?_⟩
    · intro k
      have hre_z : (z_z (k + N₁)).re < (m : ℝ) + 1 :=
        (Complex.re_le_norm _).trans_lt (by simpa [mem_ball_zero_iff] using hz_ball (k + N₁))
      have hφ_ge : k + N₁ ≤ φ (k + N₁) := hφ.id_le (k + N₁)
      have hre_w : (w₀ (φ (k + N₁) + (m + 1))).re <
          -(((φ (k + N₁) + (m + 1) : ℕ) : ℝ) + 1) := hw₀_re _
      dsimp only [w_seq]
      rw [Complex.add_re]
      push_cast at hre_w
      have hφ_cast : (k : ℝ) + (N₁ : ℝ) ≤ (φ (k + N₁) : ℝ) := by exact_mod_cast hφ_ge
      linarith [Nat.cast_nonneg (α := ℝ) N₁]
    · have hshift := hconv.comp_tendsto_index (tendsto_add_atTop_nat N₁)
      refine hshift.congr (Eventually.of_forall fun k u _ ↦ ?_)
      dsimp only [G, Ψ, w_seq, ρ_seq]
      rw [add_assoc]

end EssentialExponentialRescaling

end Dynamics
