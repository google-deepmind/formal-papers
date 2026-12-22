module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Dougall's Non-Terminating Very-Well-Poised `₅F₄(1)` Summation

This module establishes Dougall's non-terminating very-well-poised `₅F₄(1)` summation formula
for complex parameters `a, b, c, d : ℂ` satisfying `Re(1 + a - b - c - d) > 0`, proved entirely
under standard Lean axioms.

## Main Results

- `Complex.eq_zero_of_bounded_rightHalfPlane_nat`:
  Carlson-type uniqueness on `{z : ℂ | 0 ≤ z.re}` for bounded holomorphic functions vanishing
  at all positive integers `n ≥ 1`.
- `Hypergeometric.dougallFiveFourRegularizedTerm`,
  `Hypergeometric.summable_norm_dougallFiveFourRegularized`,
  `Hypergeometric.hasSum_dougallFiveFourRegularized`,
  `Hypergeometric.tsum_dougallFiveFourRegularized`:
  entire regularized summand, absolute convergence, and regularized Dougall `₅F₄(1)` summation.
- `Hypergeometric.hasSum_dougall_five_four_alt`, `Hypergeometric.tsum_dougall_five_four_alt`,
  `Hypergeometric.hasSum_dougall_five_four`, `Hypergeometric.tsum_dougall_five_four`:
  standard unregularized Dougall `₅F₄(1)` summation formulas.
- `Hypergeometric.tsum_dougall_five_four_odd_sq_witness`:
  concrete non-terminating witness at `(1, 1/2, 1/2, 1/2)` recovering `∑' k, ((2k + 1)²)⁻¹ = π²/8`.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology Finset

namespace Complex

/-! ### 1. Half-Plane Identity Principle and Bounded Uniqueness via Blaschke Products -/

private lemma differentiable_ascPochhammer_eval (n : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ (ascPochhammer ℂ n).eval s) := by
  induction n with
  | zero => simp [ascPochhammer_zero]
  | succ n ih =>
    have heq : (fun s : ℂ ↦ (ascPochhammer ℂ (n + 1)).eval s) =
        fun s : ℂ ↦ (ascPochhammer ℂ n).eval s * (s + (n : ℂ)) := by
      ext s; exact ascPochhammer_succ_eval n s
    rw [heq]; exact ih.mul (differentiable_id.add (differentiable_const _))

private lemma differentiable_inv_Gamma_aux : Differentiable ℂ (fun s : ℂ ↦ (Gamma s)⁻¹) := by
  simpa only [one_div] using Complex.differentiable_one_div_Gamma

private lemma eq_zero_of_diff_affine_real_Ioo {f : ℂ → ℂ} {L₀ L₁ : ℂ}
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < (L₀ + L₁ * z).re})
    {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    (hsub : ∀ x : ℝ, r₁ < x → x < r₂ → 0 < (L₀ + L₁ * (x : ℂ)).re)
    (hzero : ∀ x : ℝ, r₁ < x → x < r₂ → f (x : ℂ) = 0)
    {z : ℂ} (hz : 0 < (L₀ + L₁ * z).re) : f z = 0 := by
  set U : Set ℂ := {w : ℂ | 0 < (L₀ + L₁ * w).re}
  have hopen : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))
  have hconv : Convex ℝ U := fun u (hu : 0 < (L₀ + L₁ * u).re) v (hv : 0 < (L₀ + L₁ * v).re)
      t s ht hs hts ↦ by
    change 0 < (L₀ + L₁ * (t • u + s • v)).re
    have htsC : (t : ℂ) + (s : ℂ) = 1 := by exact_mod_cast hts
    rw [show L₀ + L₁ * (t • u + s • v) = (t : ℂ) * (L₀ + L₁ * u) + (s : ℂ) * (L₀ + L₁ * v) by
      simp only [Complex.real_smul]
      calc _ = ((t : ℂ) + (s : ℂ)) * L₀ + L₁ * ((t : ℂ) * u + (s : ℂ) * v) := by rw [htsC, one_mul]
        _ = _ := by ring]
    rw [add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · nlinarith
    · nlinarith
  set m : ℝ := (r₁ + r₂) / 2 with hm_def
  have hfreq : ∃ᶠ w in 𝓝[≠] (m : ℂ), f w = 0 := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) ((r₂ - r₁) / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    have hδ_le : δ ≤ (r₂ - r₁) / 4 := min_le_right _ _
    refine ⟨((m + δ : ℝ) : ℂ), ?_, hzero _ (by linarith [hm_def]) (by linarith [hm_def]), ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs,
        show m + δ - m = δ by ring, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · intro heq; have hre := congrArg Complex.re heq; simp at hre; linarith
  exact (hdiff.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconv.isPreconnected (hsub m (by linarith [hm_def]) (by linarith [hm_def])) hfreq hz
private lemma blaschke_step {g : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hcont : ContinuousOn g {z : ℂ | 0 ≤ z.re})
    (hdiff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re}) (hgk : g (k : ℂ) = 0) :
    let h : ℂ → ℂ := fun z ↦ (z + (k : ℂ)) * dslope g (k : ℂ) z
    ContinuousOn h {z : ℂ | 0 ≤ z.re} ∧ DifferentiableOn ℂ h {z : ℂ | 0 < z.re} ∧
    (∀ z : ℂ, 0 ≤ z.re → g z = ((z - (k : ℂ)) / (z + (k : ℂ))) * h z) ∧
    (∀ m : ℕ, k < m → g (m : ℂ) = 0 → h (m : ℂ) = 0) := by
  intro h
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | 0 < z.re} :=
    (differentiableOn_id.add (differentiableOn_const _)).mul
      ((Complex.differentiableOn_dslope (hopen.mem_nhds (by simp [hk_pos]))).mpr hdiff)
  have hadd_ne : ∀ z : ℂ, 0 ≤ z.re → z + (k : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre; linarith
  have hh_cont : ContinuousOn h {z : ℂ | 0 ≤ z.re} := fun z (hz : 0 ≤ z.re) ↦ by
    rcases lt_or_eq_of_le hz with hpos | hzero
    · exact (hh_diff.differentiableAt (hopen.mem_nhds hpos)).continuousAt.continuousWithinAt
    · have hzk : z ≠ (k : ℂ) := fun heq ↦ by
        have hre := congrArg Complex.re heq; simp at hre; linarith
      have hev : h =ᶠ[𝓝[{w : ℂ | 0 ≤ w.re}] z]
          fun w ↦ (w + (k : ℂ)) * ((w - (k : ℂ))⁻¹ * g w) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzk)] with w hw
        simp only [h, dslope_of_ne _ hw, slope_def_field, hgk, sub_zero, div_eq_inv_mul]
      exact ((continuousWithinAt_id.add continuousWithinAt_const).mul
        (((continuousWithinAt_id.sub continuousWithinAt_const).inv₀
          (sub_ne_zero.mpr hzk)).mul (hcont z hz))).congr_of_eventuallyEq hev
        (by simp only [h, dslope_of_ne _ hzk, slope_def_field, hgk, sub_zero, div_eq_inv_mul]; rfl)
  refine ⟨hh_cont, hh_diff, fun z hz ↦ ?_, fun m hm hgm ↦ ?_⟩
  · by_cases hzk : z = (k : ℂ)
    · subst hzk; simp [hgk]
    · simp only [h, dslope_of_ne _ hzk, slope_def_field, hgk, sub_zero]
      field_simp [sub_ne_zero.mpr hzk, hadd_ne z hz]
  · have hmk : (m : ℂ) ≠ (k : ℂ) := by exact_mod_cast hm.ne'
    simp [h, dslope_of_ne _ hmk, slope_def_field, hgm, hgk]
private lemma exists_blaschke_quotient {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.re}) (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hzero : ∀ n : ℕ, 1 ≤ n → f (n : ℂ) = 0) (N : ℕ) :
    ∃ g : ℂ → ℂ, ContinuousOn g {z : ℂ | 0 ≤ z.re} ∧ DifferentiableOn ℂ g {z : ℂ | 0 < z.re} ∧
      (∀ z : ℂ, 0 ≤ z.re → f z = (∏ k ∈ Icc 1 N, (z - (k : ℂ)) / (z + (k : ℂ))) * g z) ∧
      (∀ m : ℕ, N < m → g (m : ℂ) = 0) := by
  induction N with
  | zero => exact ⟨f, hcont, hdiff, fun _ _ ↦ by simp, fun m hm ↦ hzero m hm⟩
  | succ N ih =>
    obtain ⟨g, hg_cont, hg_diff, hg_eq, hg_zero⟩ := ih
    have hstep := blaschke_step (Nat.succ_pos N) hg_cont hg_diff
      (hg_zero (N + 1) (Nat.lt_succ_self N))
    refine ⟨_, hstep.1, hstep.2.1, fun z hz ↦ ?_,
      fun m hm ↦ hstep.2.2.2 m hm (hg_zero m (Nat.lt_of_succ_lt hm))⟩
    rw [hg_eq z hz, hstep.2.2.1 z hz,
      show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by ext k; simp; omega,
      Finset.prod_insert (by simp)]; ring
private lemma norm_blaschke_factor_imag {z : ℂ} (hz : z.re = 0) {k : ℕ} (hk : 1 ≤ k) :
    ‖(z - (k : ℂ)) / (z + (k : ℂ))‖ = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hne : z + (k : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [hz] at hre; linarith
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hne)]
  have hsq : ‖z - (k : ℂ)‖ ^ 2 = ‖z + (k : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, add_re, natCast_re, sub_im, add_im,
      natCast_im, hz]; ring
  nlinarith [norm_nonneg (z - (k : ℂ)), norm_nonneg (z + (k : ℂ))]
private lemma norm_blaschke_factor_ge {z : ℂ} {N k : ℕ} {R : ℝ}
    (hR : (N : ℝ) < R) (hzR : ‖z‖ = R) (hk : k ≤ N) :
    (R - (N : ℝ)) / (R + (N : ℝ)) ≤ ‖(z - (k : ℂ)) / (z + (k : ℂ))‖ := by
  have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  have hnum : R - (N : ℝ) ≤ ‖z - (k : ℂ)‖ := by
    have h1 := norm_sub_norm_le z (k : ℂ); rw [hzR, Complex.norm_natCast] at h1; linarith
  have hden : ‖z + (k : ℂ)‖ ≤ R + (N : ℝ) := by
    have h1 := norm_add_le z (k : ℂ); rw [hzR, Complex.norm_natCast] at h1; linarith
  have hden_pos : 0 < ‖z + (k : ℂ)‖ := by
    have h1 := norm_sub_norm_le z (-(k : ℂ))
    simp only [sub_neg_eq_add, norm_neg, hzR, Complex.norm_natCast] at h1; linarith
  rw [norm_div, div_le_div_iff₀ (by linarith [norm_nonneg z]) hden_pos]; nlinarith
private lemma prod_blaschke_real_le_exp {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (N : ℕ) :
    ∏ k ∈ Icc 1 N, ‖((x : ℂ) - (k : ℂ)) / ((x : ℂ) + (k : ℂ))‖ ≤
      Real.exp (-2 * x * ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) + 1)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hkx_pos : 0 < (k : ℝ) + x := by linarith
  have hnorm : ‖((x : ℂ) - (k : ℂ)) / ((x : ℂ) + (k : ℂ))‖ = ((k : ℝ) - x) / ((k : ℝ) + x) := by
    rw [norm_div, ← ofReal_natCast, ← ofReal_sub, ← ofReal_add, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith : x - (k : ℝ) < 0),
      abs_of_pos (by linarith : 0 < x + (k : ℝ))]; ring
  have hle1 : ((k : ℝ) - x) / ((k : ℝ) + x) = 1 + (-2 * x / ((k : ℝ) + x)) := by
    field_simp [hkx_pos.ne']; ring
  have hle2 : -2 * x / ((k : ℝ) + x) ≤ -2 * x * (1 / ((k : ℝ) + 1)) := by
    rw [mul_one_div, neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hkx_pos (by linarith)
  rw [hnorm]; exact le_trans (by linarith) (Real.add_one_le_exp _)

/-- **Bounded right-half-plane uniqueness theorem**: if `f : ℂ → ℂ` is continuous on the closed
right half-plane `{z | 0 ≤ z.re}`, holomorphic on `{z | 0 < z.re}`, uniformly bounded on
`{z | 0 ≤ z.re}`, and vanishes at every positive integer `n ≥ 1`, then `f` vanishes identically
on `{z | 0 ≤ z.re}`. -/
theorem eq_zero_of_bounded_rightHalfPlane_nat {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | 0 ≤ z.re}) (hdiff : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (hbdd : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M) (hzero : ∀ n : ℕ, 1 ≤ n → f (n : ℂ) = 0) :
    ∀ z : ℂ, 0 ≤ z.re → f z = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (by simp))
  have hbound : ∀ N : ℕ, ∀ z : ℂ, 0 < z.re →
      ‖f z‖ ≤ M * ∏ k ∈ Icc 1 N, ‖(z - (k : ℂ)) / (z + (k : ℂ))‖ := fun N z hz ↦ by
    obtain ⟨g, hg_cont, hg_diff, hg_eq, _⟩ := exists_blaschke_quotient hcont hdiff hzero N
    have hgz_le : ‖g z‖ ≤ M := by
      have hle_R : ∀ᶠ R : ℝ in atTop, ‖g z‖ ≤ M * ((R + (N : ℝ)) / (R - (N : ℝ))) ^ N := by
        filter_upwards [eventually_gt_atTop (max (2 * (N : ℝ) + 1) (‖z‖ + 1))] with R hR
        have hRN : (N : ℝ) < R := by linarith [le_max_left (2 * (N : ℝ) + 1) (‖z‖ + 1)]
        have hzR : ‖z‖ < R := by linarith [le_max_right (2 * (N : ℝ) + 1) (‖z‖ + 1)]
        set U : Set ℂ := {w : ℂ | 0 < w.re ∧ ‖w‖ < R}
        have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt continuous_norm continuous_const)
        have hU_bdd : Bornology.IsBounded U :=
          (Metric.isBounded_ball (x := (0 : ℂ)) (r := R)).subset fun w hw ↦ by
            simpa [Metric.mem_ball, dist_zero_right] using hw.2
        have hcl_sub : closure U ⊆ {w : ℂ | 0 ≤ w.re ∧ ‖w‖ ≤ R} :=
          closure_minimal (fun w hw ↦ ⟨hw.1.le, hw.2.le⟩)
            ((isClosed_le continuous_const Complex.continuous_re).inter
              (isClosed_le continuous_norm continuous_const))
        refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd
          ⟨hg_diff.mono fun w hw ↦ hw.1, hg_cont.mono fun w hw ↦ (hcl_sub hw).1⟩
          (fun w hw ↦ ?_) (subset_closure ⟨hz, hzR⟩)
        have hw_cl : 0 ≤ w.re ∧ ‖w‖ ≤ R := hcl_sub hw.1
        have hw_notU : ¬ (0 < w.re ∧ ‖w‖ < R) := by
          have hw2 := hw.2; rwa [hU_open.interior_eq] at hw2
        have hfeq := congrArg norm (hg_eq w hw_cl.1); rw [norm_mul, norm_prod] at hfeq
        rcases eq_or_lt_of_le hw_cl.1 with hre0 | hre_pos
        · rw [Finset.prod_eq_one fun k hk ↦ norm_blaschke_factor_imag hre0.symm (mem_Icc.mp hk).1,
            one_mul] at hfeq
          exact le_trans (hfeq ▸ hM w hw_cl.1) (le_mul_of_one_le_right hM_nonneg
            (one_le_pow₀ ((one_le_div (by linarith)).mpr (by linarith))))
        · have hnormR : ‖w‖ = R :=
            (lt_or_eq_of_le hw_cl.2).resolve_left fun hlt ↦ hw_notU ⟨hre_pos, hlt⟩
          set ρ : ℝ := (R - (N : ℝ)) / (R + (N : ℝ))
          have hρ_pos : 0 < ρ := div_pos (sub_pos.mpr hRN) (by linarith)
          have hB_ge : ρ ^ N ≤ ∏ k ∈ Icc 1 N, ‖(w - (k : ℂ)) / (w + (k : ℂ))‖ := by
            calc _ = ∏ _k ∈ Icc 1 N, ρ := by rw [Finset.prod_const]; simp
              _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ hρ_pos.le)
                  fun k hk ↦ norm_blaschke_factor_ge hRN hnormR (mem_Icc.mp hk).2
          have hmul := le_trans (mul_le_mul_of_nonneg_right hB_ge (norm_nonneg _))
            (hfeq ▸ hM w hw_cl.1)
          calc ‖g w‖ = (ρ ^ N)⁻¹ * (ρ ^ N * ‖g w‖) := by rw [inv_mul_cancel_left₀ (by positivity)]
            _ ≤ (ρ ^ N)⁻¹ * M := mul_le_mul_of_nonneg_left hmul (by positivity)
            _ = M * ((R + (N : ℝ)) / (R - (N : ℝ))) ^ N := by rw [← inv_pow, inv_div, mul_comm]
      have hdiv : Tendsto (fun R : ℝ ↦ (R + (N : ℝ)) / (R - (N : ℝ))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun R : ℝ ↦ (N : ℝ) / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        have h1 : Tendsto (fun R : ℝ ↦ (1 + (N : ℝ) / R) / (1 - (N : ℝ) / R)) atTop (𝓝 1) := by
          have h := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).div
            ((tendsto_const_nhds (x := (1 : ℝ))).sub h0) (by norm_num)
          rw [show ((1 : ℝ) + 0) / (1 - 0) = 1 by norm_num] at h
          exact h
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (N : ℝ)] with R hR
        have hR0 : R ≠ 0 := (lt_of_le_of_lt (Nat.cast_nonneg N) hR).ne'
        have hRN : R - (N : ℝ) ≠ 0 := sub_ne_zero.mpr hR.ne'
        have h1N : 1 - (N : ℝ) / R ≠ 0 := fun h ↦ by
          have := (div_eq_iff hR0).mp (sub_eq_zero.mp h).symm; linarith
        field_simp [hR0, hRN, h1N]
      simpa using ge_of_tendsto (tendsto_const_nhds.mul (hdiv.pow N)) hle_R
    have hfeq := congrArg norm (hg_eq z hz.le); rw [norm_mul, norm_prod] at hfeq
    rw [hfeq, mul_comm M]
    exact mul_le_mul_of_nonneg_left hgz_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hreal_zero : ∀ x : ℝ, 0 < x → x < 1 → f (x : ℂ) = 0 := fun x hx0 hx1 ↦ by
    have hharm : Tendsto (fun N : ℕ ↦ ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) + 1)) atTop atTop := by
      have hshift : ∀ N : ℕ, ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) + 1) =
          (∑ k ∈ range (N + 1), (1 : ℝ) / ((k : ℝ) + 1)) - 1 := fun N ↦ by
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
        simp [show Ico 1 (N + 1) = Icc 1 N from rfl]
      simp_rw [hshift]
      exact (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
        (tendsto_add_atTop_nat 1)).atTop_add tendsto_const_nhds
    have hexp_zero : Tendsto (fun N : ℕ ↦
        M * Real.exp (-2 * x * ∑ k ∈ Icc 1 N, (1 : ℝ) / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (show -2 * x < 0 by linarith) hharm))
    exact norm_le_zero_iff.mp (ge_of_tendsto hexp_zero (Eventually.of_forall fun N ↦
      le_trans (hbound N (x : ℂ) (by simpa using hx0))
        (mul_le_mul_of_nonneg_left (prod_blaschke_real_le_exp hx0 hx1 N) hM_nonneg)))
  have hzero_open : ∀ z : ℂ, 0 < z.re → f z = 0 := fun z hz ↦
    eq_zero_of_diff_affine_real_Ioo (L₀ := 0) (L₁ := 1) (by simpa using hdiff)
      zero_lt_one (fun x hx0 _ ↦ by simpa using hx0) hreal_zero (by simpa using hz)
  intro z hz
  rcases lt_or_eq_of_le hz with hpos | _
  · exact hzero_open z hpos
  · set seq : ℕ → ℂ := fun n ↦ z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hre_pos : ∀ n : ℕ, 0 < (seq n).re := fun n ↦ by
      simp only [seq, add_re, ofReal_re]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have htend : Tendsto seq atTop (𝓝[{w : ℂ | 0 ≤ w.re}] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [seq] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat))
        (Eventually.of_forall fun n ↦ le_of_lt (hre_pos n))
    have hf_tend := (hcont z hz).tendsto.comp htend
    rw [show f ∘ seq = fun _ ↦ 0 from funext fun n ↦ hzero_open _ (hre_pos n)] at hf_tend
    exact tendsto_nhds_unique hf_tend tendsto_const_nhds

end Complex

namespace Hypergeometric

open Polynomial
open scoped Nat

/-! ### 3. Self-Contained Terminating Dougall `₅F₄(1)` Summation -/
section TerminatingDougall

private noncomputable def poch {R : Type*} [Semiring R] (a : R) (n : ℕ) : R :=
  (ascPochhammer R n).eval a
private lemma poch_zero {R : Type*} [Semiring R] (a : R) : poch a 0 = 1 := by
  simp [poch, ascPochhammer_zero]
private lemma poch_succ {R : Type*} [Semiring R] (a : R) (n : ℕ) :
    poch a (n + 1) = poch a n * (a + n) := ascPochhammer_succ_eval n a
private lemma poch_add {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    poch a (m + n) = poch a m * poch (a + m) n := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  simp only [poch]; rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp
private lemma poch_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    poch a (n + 1) = a * poch (a + 1) n := by
  simpa [Nat.add_comm, poch, ascPochhammer_one] using poch_add 1 n a
private lemma poch_refl {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    poch (1 - a - n) n = (-1 : R) ^ n * poch a n := by
  simp only [poch]
  have h1 := ascPochhammer_eval_neg_eq_descPochhammer R (-(1 - a - n)) n
  rw [neg_neg] at h1; rw [h1, descPochhammer_eval_eq_ascPochhammer]; congr 2; ring
private lemma poch_neg_div_fac {K : Type*} [Field K] [CharZero K] (m k : ℕ) :
    poch (-(m : K)) k / (k ! : K) = (-1 : K) ^ k * (m.choose k : K) := by
  simp only [poch]
  rw [ascPochhammer_eval_neg_eq_descPochhammer K (m : K) k,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
private lemma poch_ne_zero_of_le {R : Type*} [CommSemiring R] {m n : ℕ} {a : R}
    (hmn : m ≤ n) (hn : poch a n ≠ 0) : poch a m ≠ 0 := by
  have h := poch_add m (n - m) a
  rw [Nat.add_sub_of_le hmn] at h; exact left_ne_zero_of_mul (h ▸ hn)
private lemma poch_shift_ne_zero_of_le {R : Type*} [CommSemiring R] {m n : ℕ} {a : R}
    (hmn : m ≤ n) (hn : poch a n ≠ 0) : poch (a + m) (n - m) ≠ 0 := by
  have h := poch_add m (n - m) a
  rw [Nat.add_sub_of_le hmn] at h; exact right_ne_zero_of_mul (h ▸ hn)
private lemma poch_one_sub_sub_mul {R : Type*} [CommRing R] {k n : ℕ} (hkn : k ≤ n) (u : R) :
    poch (1 - u - n) k * poch u (n - k) = (-1 : R) ^ k * poch u n := by
  have h1 := poch_refl k (u + ((n - k : ℕ) : R))
  rw [show 1 - (u + ((n - k : ℕ) : R)) - (k : R) = 1 - u - n by rw [Nat.cast_sub hkn]; ring] at h1
  rw [h1, mul_comm _ (poch u (n - k)), ← mul_assoc, mul_comm _ ((-1 : R) ^ k),
    mul_assoc, ← poch_add (n - k) k u, Nat.sub_add_cancel hkn]
private lemma sum_choose_mul_aux {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (n + 2), (n + 1).choose k • f k =
      (∑ k ∈ range (n + 1), n.choose k • f k) + ∑ k ∈ range (n + 1), n.choose k • f (k + 1) := by
  rw [sum_range_succ' (fun k ↦ (n + 1).choose k • f k) (n + 1)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, add_smul, sum_add_distrib, one_smul]
  rw [sum_range_succ (fun k ↦ n.choose (k + 1) • f (k + 1)) n]
  simp only [Nat.choose_succ_self, zero_smul, add_zero]
  rw [sum_range_succ' (fun k ↦ n.choose k • f k) n]; simp only [Nat.choose_zero_right, one_smul]
  ac_rfl
private lemma poch_add_eq_sum {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    poch (a + b) n = ∑ k ∈ range (n + 1), (n.choose k : R) * poch a k * poch b (n - k) := by
  induction n generalizing a b with
  | zero => simp [poch_zero]
  | succ n ih =>
    have hsplit := sum_choose_mul_aux n (fun k ↦ poch a k * poch b (n + 1 - k))
    simp only [nsmul_eq_mul, mul_assoc] at hsplit ⊢; rw [hsplit]
    have h1 : ∑ k ∈ range (n + 1), (n.choose k : R) * (poch a k * poch b (n + 1 - k)) =
        b * poch (a + (b + 1)) n := by
      rw [ih a (b + 1), mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      have := mem_range.mp hk; rw [show n + 1 - k = (n - k) + 1 by omega, poch_succ_left]; ring
    have h2 : ∑ k ∈ range (n + 1), (n.choose k : R) * (poch a (k + 1) * poch b (n + 1 - (k + 1))) =
        a * poch ((a + 1) + b) n := by
      rw [ih (a + 1) b, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, poch_succ_left]; ring
    rw [h1, h2, show (a + 1) + b = a + b + 1 by ring, show a + (b + 1) = a + b + 1 by ring,
      poch_succ_left]; ring
private lemma sum_choose_neg_one_pow_poch {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k * poch (b - a) k * poch (b + k) (n - k) =
      poch a n := by
  induction n generalizing a b with
  | zero => simp [poch_zero]
  | succ n ih =>
    have hsplit := sum_choose_mul_aux n
      (fun k ↦ (-1 : R) ^ k * poch (b - a) k * poch (b + k) (n + 1 - k))
    simp only [nsmul_eq_mul, mul_assoc] at hsplit ⊢; rw [hsplit]
    have h1 : ∑ k ∈ range (n + 1), (n.choose k : R) *
        ((-1 : R) ^ k * (poch (b - a) k * poch (b + k) (n + 1 - k))) = (b + n) * poch a n := by
      rw [← ih a b, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, poch_succ,
        show b + (k : R) + ((n - k : ℕ) : R) = b + n by rw [Nat.cast_sub hkn]; ring]; ring
    have h2 : ∑ k ∈ range (n + 1), (n.choose k : R) *
        ((-1 : R) ^ (k + 1) *
          (poch (b - a) (k + 1) * poch (b + ((k + 1 : ℕ) : R)) (n + 1 - (k + 1)))) =
        -(b - a) * poch a n := by
      rw [← ih a (b + 1), mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_add_right, pow_succ, poch_succ_left, show b + 1 - a = b - a + 1 by ring,
        show b + ((k + 1 : ℕ) : R) = b + 1 + k by push_cast; ring]; ring
    rw [h1, h2, poch_succ]; ring
private lemma sum_choose_pfaffSaalschutz_poly {R : Type*} [CommRing R] (a b c : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * poch (a + b - c) (n - k) * poch (c + k) (n - k) *
      poch (c - a) k * poch (c - b) k = poch a n * poch b n := by
  let g : ℕ → ℕ → R := fun i k ↦ (n.choose i : R) * ((n - i).choose (k - i) : R) *
    poch (a + b - c) (n - i) * poch (1 - a - n) i * (-1 : R) ^ k * poch (c - a) k *
    poch (c + k) (n - k)
  calc _ = ∑ k ∈ range (n + 1), ∑ i ∈ range (k + 1), g i k := sum_congr rfl fun k hk ↦ by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hcb : poch (c - b) k = (-1 : R) ^ k * ∑ i ∈ range (k + 1), (k.choose i : R) *
            poch (1 - a - n) i * poch (a + b - c + ((n - k : ℕ) : R)) (k - i) := by
          rw [← show (-1 : R) ^ k * poch (1 - (c - b) - k) k = poch (c - b) k by
              rw [poch_refl, ← mul_assoc, ← mul_pow]; simp,
            show 1 - (c - b) - (k : R) = (1 - a - n) + (a + b - c + ((n - k : ℕ) : R)) by
              rw [Nat.cast_sub hkn]; ring, poch_add_eq_sum]
        rw [hcb, ← mul_assoc, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hcomb : (n.choose k : R) * (k.choose i : R) =
            (n.choose i : R) * ((n - i).choose (k - i) : R) := by
          simpa only [Nat.cast_mul] using
            congrArg (Nat.cast : ℕ → R) (Nat.choose_mul (n := n) (k := k) (s := i) hik)
        have hpoch : poch (a + b - c) (n - k) * poch (a + b - c + ((n - k : ℕ) : R)) (k - i) =
            poch (a + b - c) (n - i) := by
          rw [← poch_add, show (n - k) + (k - i) = n - i by omega]
        dsimp only [g]
        calc _ = ((n.choose k : R) * (k.choose i : R)) *
                (poch (a + b - c) (n - k) * poch (a + b - c + ((n - k : ℕ) : R)) (k - i)) *
                (poch (1 - a - n) i * (-1 : R) ^ k * poch (c - a) k * poch (c + k) (n - k)) := by
              ring
          _ = _ := by rw [hcomb, hpoch]; ring
    _ = ∑ i ∈ range (n + 1), ∑ k ∈ Ico i (n + 1), g i k := by
        simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
    _ = ∑ i ∈ range (n + 1), poch a n * ((n.choose i : R) * poch (c - a) i *
          poch (a + b - c) (n - i)) := sum_congr rfl fun i hi ↦ by
        have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [sum_Ico_eq_sum_range, show n + 1 - i = (n - i) + 1 by omega]
        have ha : ((-1 : R) ^ i * poch (1 - a - n) i) * poch a (n - i) = poch a n := by
          rw [mul_assoc, poch_one_sub_sub_mul hin a, ← mul_assoc, ← mul_pow]; simp
        calc _ = (n.choose i : R) * poch (a + b - c) (n - i) * ((-1 : R) ^ i * poch (1 - a - n) i) *
                poch (c - a) i * ∑ m ∈ range (n - i + 1), ((n - i).choose m : R) * (-1 : R) ^ m *
                  poch ((c + i) - a) m * poch ((c + i) + m) (n - i - m) := by
              rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_; dsimp only [g]
              rw [Nat.add_sub_cancel_left, show n - (i + m) = n - i - m by omega, pow_add,
                poch_add i m (c - a), show c - a + (i : R) = (c + i) - a by ring,
                Nat.cast_add, show c + ((i : R) + m) = (c + i) + m by ring]; ring
          _ = (n.choose i : R) * poch (c - a) i * poch (a + b - c) (n - i) *
                (((-1 : R) ^ i * poch (1 - a - n) i) * poch a (n - i)) := by
              rw [sum_choose_neg_one_pow_poch a (c + i) (n - i)]; ring
          _ = _ := by rw [ha]; ring
    _ = poch a n * poch b n := by
        rw [← mul_sum, ← poch_add_eq_sum (c - a) (a + b - c) n,
          show (c - a) + (a + b - c) = b by ring]
private lemma pfaffSaalschutz_pair {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (a b c : K) (hab : poch (1 + a - b) m ≠ 0) (hac : poch (1 + a - c) m ≠ 0) :
    (poch b m * poch c m) / (poch (1 + a - b) m * poch (1 + a - c) m) =
      ∑ k ∈ range (m + 1), (poch (-(m : K)) k * poch (1 + a - b - c) k * poch (a + m) k) /
        ((k ! : K) * poch (1 + a - b) k * poch (1 + a - c) k) := by
  symm; rw [eq_div_iff (mul_ne_zero hab hac), sum_mul]
  have hpoly := sum_choose_pfaffSaalschutz_poly (R := K) c (1 - b - m) (1 + a - b) m
  rw [show c + (1 - b - (m : K)) - (1 + a - b) = 1 - (1 + a - c) - m by ring,
    show (1 + a - b) - c = 1 + a - b - c by ring,
    show (1 + a - b) - (1 - b - (m : K)) = a + m by ring, poch_refl m b] at hpoly
  have hsq : ((-1 : K) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [show poch b m * poch c m = (-1 : K) ^ m * (poch c m * ((-1 : K) ^ m * poch b m)) by
      calc _ = ((-1 : K) ^ m) ^ 2 * (poch b m * poch c m) := by rw [hsq, one_mul]
        _ = _ := by ring, ← hpoly, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hneg := (div_eq_iff hkf).mp (poch_neg_div_fac (K := K) m k)
  have hsplit_b : poch (1 + a - b) m = poch (1 + a - b) k * poch (1 + a - b + k) (m - k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkm, poch_add]
  have hsplit_c : (-1 : K) ^ m * poch (1 - (1 + a - c) - m) (m - k) * poch (1 + a - c) k =
      (-1 : K) ^ k * poch (1 + a - c) m := by
    have h1 := poch_one_sub_sub_mul (show m - k ≤ m by omega) (1 + a - c)
    rw [Nat.sub_sub_self hkm] at h1
    have hp : (-1 : K) ^ m * (-1 : K) ^ (m - k) = (-1 : K) ^ k := by
      rw [← pow_add, show m + (m - k) = 2 * (m - k) + k by omega, pow_add, pow_mul]; norm_num
    rw [mul_assoc, h1, ← mul_assoc, hp]
  rw [hneg, hsplit_b, div_mul_eq_mul_div, div_eq_iff
    (mul_ne_zero (mul_ne_zero hkf (poch_ne_zero_of_le hkm hab)) (poch_ne_zero_of_le hkm hac))]
  symm; calc _ = (m.choose k : K) * (k ! : K) * poch (1 + a - b) k * poch (1 + a - b + k) (m - k) *
          poch (1 + a - b - c) k * poch (a + m) k *
          ((-1 : K) ^ m * poch (1 - (1 + a - c) - m) (m - k) * poch (1 + a - c) k) := by ring
    _ = _ := by rw [hsplit_c]; ring
private lemma sum_veryWellPoised_three_two_num {K : Type*} [Field K] [CharZero K]
    (M N : ℕ) (A : K) (hNM : N ≤ M) (hAM : poch (1 + A + M) M ≠ 0) :
    ∑ k ∈ range (N + 1), (A + 2 * (k : K)) * poch A k * poch (-(M : K)) k /
        ((k ! : K) * poch (1 + A + M) k) =
      A * (poch (A + 1) N * poch (1 - (M : K)) N) / ((N ! : K) * poch (1 + A + M) N) := by
  induction N with
  | zero => simp [poch_zero]
  | succ N ih =>
    rw [sum_range_succ, ih (Nat.le_of_succ_le hNM)]
    have hAM_N1 := poch_ne_zero_of_le hNM hAM
    have hAM_N := poch_ne_zero_of_le (Nat.le_succ N) hAM_N1
    have hAM_s : 1 + A + M + (N : K) ≠ 0 := right_ne_zero_of_mul (poch_succ (1 + A + M) N ▸ hAM_N1)
    rw [poch_succ_left N A, show poch (-(M : K)) (N + 1) = -(M : K) * poch (1 - (M : K)) N by
        rw [poch_succ_left, show -(M : K) + 1 = 1 - (M : K) by ring],
      poch_succ (A + 1) N, poch_succ (1 - (M : K)) N, poch_succ (1 + A + M) N,
      show (((N + 1)! : ℕ) : K) = (N + 1 : K) * (N ! : K) by
        rw [Nat.factorial_succ]; push_cast; ring]
    push_cast; field_simp [hAM_N, hAM_s, Nat.cast_ne_zero.mpr N.factorial_ne_zero,
      (by exact_mod_cast Nat.succ_ne_zero N : (N + 1 : K) ≠ 0)]; ring
private lemma sum_veryWellPoised_three_two_full {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (A : K) (hAM : poch (1 + A + M) M ≠ 0) :
    ∑ k ∈ range (M + 1), (A + 2 * (k : K)) * poch A k * poch (-(M : K)) k /
        ((k ! : K) * poch (1 + A + M) k) = if M = 0 then A else 0 := by
  cases M with
  | zero => simp [poch_zero]
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      sum_veryWellPoised_three_two_num (m + 1) (m + 1) A le_rfl hAM,
      show poch (1 - ((m + 1 : ℕ) : K)) (m + 1) = 0 by
        simp only [poch, show (1 : K) - ((m + 1 : ℕ) : K) = -(m : K) by push_cast; ring,
          ascPochhammer_eval_eq_zero_iff]; exact ⟨m, Nat.lt_succ_self m, (neg_neg _).symm⟩,
      mul_zero, mul_zero, zero_div]
private lemma sum_terminating_dougall_five_four {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a b c : K) (ha : a ≠ 0) (hab : poch (1 + a - b) n ≠ 0)
    (hac : poch (1 + a - c) n ≠ 0) (han : poch (1 + a + n) n ≠ 0) :
    ∑ m ∈ range (n + 1), ((a + 2 * (m : K)) / a) *
        (poch a m * poch b m * poch c m * poch (-(n : K)) m) /
        ((m ! : K) * poch (1 + a - b) m * poch (1 + a - c) m * poch (1 + a + n) m) =
      (poch (a + 1) n * poch (1 + a - b - c) n) / (poch (1 + a - b) n * poch (1 + a - c) n) := by
  let D : ℕ → ℕ → K := fun m k ↦
    ((a + 2 * (m : K)) * poch a m * poch (-(n : K)) m / (a * (m ! : K) * poch (1 + a + n) m)) *
    ((poch (-(m : K)) k * poch (1 + a - b - c) k * poch (a + m) k) /
      ((k ! : K) * poch (1 + a - b) k * poch (1 + a - c) k))
  let outer : ℕ → K := fun k ↦
    ((-1 : K) ^ k * poch a (2 * k) * poch (1 + a - b - c) k * poch (-(n : K)) k) /
    (a * (k ! : K) * poch (1 + a - b) k * poch (1 + a - c) k * poch (1 + a + n) k)
  let inner : ℕ → ℕ → K := fun k j ↦
    ((a + 2 * (k : K) + 2 * (j : K)) * poch (a + 2 * k) j * poch (-((n - k : ℕ) : K)) j) /
    ((j ! : K) * poch (1 + (a + 2 * k) + ((n - k : ℕ) : K)) j)
  rw [sum_congr rfl fun (m : ℕ) hm ↦ show ((a + 2 * (m : K)) / a) *
      (poch a m * poch b m * poch c m * poch (-(n : K)) m) /
      ((m ! : K) * poch (1 + a - b) m * poch (1 + a - c) m * poch (1 + a + n) m) =
      ∑ k ∈ range (m + 1), D m k by
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have habm := poch_ne_zero_of_le hmn hab; have hacm := poch_ne_zero_of_le hmn hac
    calc _ = ((a + 2 * (m : K)) * poch a m * poch (-(n : K)) m /
            (a * (m ! : K) * poch (1 + a + n) m)) *
          ((poch b m * poch c m) / (poch (1 + a - b) m * poch (1 + a - c) m)) := by
          field_simp [ha, Nat.cast_ne_zero.mpr m.factorial_ne_zero, habm, hacm,
            poch_ne_zero_of_le hmn han]
      _ = _ := by rw [pfaffSaalschutz_pair m a b c habm hacm, mul_sum]]
  have hswap : ∑ m ∈ range (n + 1), ∑ k ∈ range (m + 1), D m k =
      ∑ k ∈ range (n + 1), outer k * ∑ j ∈ range (n - k + 1), inner k j := by
    calc _ = ∑ k ∈ range (n + 1), ∑ m ∈ Ico k (n + 1), D m k := by
            simp_rw [range_eq_Ico]; rw [← sum_Ico_Ico_comm]
      _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n - k + 1), D (k + j) k := sum_congr rfl fun k hk ↦ by
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
            rw [sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
      _ = _ := sum_congr rfl fun k hk ↦ by
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
            rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
            have hkj : k + j ≤ n := by have := Nat.lt_succ_iff.mp (mem_range.mp hj); omega
            have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
            have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
            have hkjf : (((k + j)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (k + j).factorial_ne_zero
            have habk := poch_ne_zero_of_le hkn hab; have hack := poch_ne_zero_of_le hkn hac
            have hank := poch_ne_zero_of_le hkn han
            have han_kj : poch (1 + a + n) (k + j) =
                poch (1 + a + n) k * poch (1 + (a + 2 * k) + ((n - k : ℕ) : K)) j := by
              rw [poch_add]; congr 2; rw [Nat.cast_sub hkn]; ring
            have han_j := right_ne_zero_of_mul (han_kj ▸ poch_ne_zero_of_le hkj han)
            have hneg_kj : poch (-(n : K)) (k + j) =
                poch (-(n : K)) k * poch (-((n - k : ℕ) : K)) j := by
              rw [poch_add]; congr 2; rw [Nat.cast_sub hkn]; ring
            have ha_kj : poch a (k + j) * poch (a + ((k + j : ℕ) : K)) k =
                poch a (2 * k) * poch (a + 2 * k) j := by
              rw [← poch_add, show k + j + k = 2 * k + j by omega, poch_add]; push_cast; rfl
            have hfn : poch (-((k + j : ℕ) : K)) k / (((k + j)! : ℕ) : K) =
                (-1 : K) ^ k / (j ! : K) := by
              have hch : (((k + j).choose k : ℕ) : K) * (k ! : K) * (j ! : K) =
                  (((k + j)! : ℕ) : K) := by
                have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
                rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
              rw [(div_eq_iff hkf).mp (poch_neg_div_fac (K := K) (k + j) k),
                div_eq_div_iff hkjf hjf, ← hch]; ring
            dsimp only [D, outer, inner]
            rw [han_kj, hneg_kj, show a + 2 * ((k + j : ℕ) : K) = a + 2 * (k : K) + 2 * (j : K) by
              push_cast; ring]
            set R := ((a + 2 * (k : K) + 2 * (j : K)) * poch (1 + a - b - c) k * poch (-(n : K)) k *
              poch (-((n - k : ℕ) : K)) j) / (a * (k ! : K) * poch (1 + a - b) k *
                poch (1 + a - c) k * poch (1 + a + n) k *
                poch (1 + (a + 2 * k) + ((n - k : ℕ) : K)) j)
            calc _ = (poch a (k + j) * poch (a + ((k + j : ℕ) : K)) k) *
                  (poch (-((k + j : ℕ) : K)) k / (((k + j)! : ℕ) : K)) * R := by
                  simp only [R]; field_simp [ha, hkjf, hank, han_j, hkf, habk, hack]
              _ = (poch a (2 * k) * poch (a + 2 * k) j) * ((-1 : K) ^ k / (j ! : K)) * R := by
                  rw [ha_kj, hfn]
              _ = _ := by simp only [R]; field_simp [ha, hkf, hjf, habk, hack, hank, han_j]
  rw [hswap, sum_congr rfl fun k hk ↦ congrArg (outer k * ·) (by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      refine sum_veryWellPoised_three_two_full (n - k) (a + 2 * k) ?_
      rw [show 1 + (a + 2 * (k : K)) + ((n - k : ℕ) : K) = 1 + a + n + k by
        rw [Nat.cast_sub hkn]; ring]
      exact poch_shift_ne_zero_of_le hkn han),
    sum_eq_single n (fun k hk hne ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero])
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_self n)) hnot),
    Nat.sub_self, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have h2n : poch a (2 * n) * (a + 2 * (n : K)) = a * poch (a + 1) n * poch (1 + a + n) n := by
    rw [← show poch a (2 * n + 1) = poch a (2 * n) * (a + 2 * (n : K)) by
        rw [poch_succ]; push_cast; rfl, poch_succ_left (2 * n) a,
      show poch (a + 1) (2 * n) = poch (a + 1) n * poch (1 + a + n) n by
        rw [two_mul, poch_add]; congr 2; ring, mul_assoc]
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hneg_mul := (div_eq_iff hnf).mp (by simpa using poch_neg_div_fac (K := K) n n)
  have hsq : ((-1 : K) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  dsimp only [outer]; rw [hneg_mul]
  calc _ = (((-1 : K) ^ n) ^ 2 * (poch a (2 * n) * (a + 2 * (n : K))) * poch (1 + a - b - c) n *
          (n ! : K)) / (a * (n ! : K) * poch (1 + a - b) n * poch (1 + a - c) n *
            poch (1 + a + n) n) := by ring
    _ = _ := by rw [hsq, one_mul, h2n]; field_simp [ha, hnf, hab, hac, han]

end TerminatingDougall

/-! ### 4. Regularized Summand, Uniform Stirling Bounds, and Analyticity -/
section RegularizedBounds

/-- The entire regularized `k`-th summand of Dougall's very-well-poised `₅F₄(1)` series. -/
noncomputable def dougallFiveFourRegularizedTerm (a b c d : ℂ) (k : ℕ) : ℂ :=
  (a + 2 * (k : ℂ)) * ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
    (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval d) * ((k.factorial : ℂ)⁻¹ *
    (Complex.Gamma (1 + a - b + (k : ℂ)))⁻¹ * (Complex.Gamma (1 + a - c + (k : ℂ)))⁻¹ *
    (Complex.Gamma (1 + a - d + (k : ℂ)))⁻¹)

/-- Definitional expansion of `Hypergeometric.dougallFiveFourRegularizedTerm`. -/
theorem dougallFiveFourRegularizedTerm_def (a b c d : ℂ) :
    dougallFiveFourRegularizedTerm a b c d = fun k : ℕ ↦
      (a + 2 * (k : ℂ)) * ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval d) * ((k.factorial : ℂ)⁻¹ *
        (Complex.Gamma (1 + a - b + (k : ℂ)))⁻¹ * (Complex.Gamma (1 + a - c + (k : ℂ)))⁻¹ *
        (Complex.Gamma (1 + a - d + (k : ℂ)))⁻¹) := by rfl

/-- Evaluation of `Hypergeometric.dougallFiveFourRegularizedTerm` at index `k`. -/
@[simp] theorem dougallFiveFourRegularizedTerm_apply (a b c d : ℂ) (k : ℕ) :
    dougallFiveFourRegularizedTerm a b c d k =
      (a + 2 * (k : ℂ)) * ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval d) * ((k.factorial : ℂ)⁻¹ *
        (Complex.Gamma (1 + a - b + (k : ℂ)))⁻¹ * (Complex.Gamma (1 + a - c + (k : ℂ)))⁻¹ *
        (Complex.Gamma (1 + a - d + (k : ℂ)))⁻¹) := by rfl
private noncomputable def dougallRegRhs (a b c d : ℂ) : ℂ :=
  Complex.Gamma (1 + a - b - c - d) * (Complex.Gamma a)⁻¹ *
    (Complex.Gamma (1 + a - b - c))⁻¹ * (Complex.Gamma (1 + a - b - d))⁻¹ *
    (Complex.Gamma (1 + a - c - d))⁻¹
private lemma inv_Gamma_add_eq_of_ne_zero {u : ℂ} (hu : ∀ k : ℕ, u + (k : ℂ) ≠ 0) (k : ℕ) :
    (Complex.Gamma (u + (k : ℂ)))⁻¹ = (Complex.Gamma u)⁻¹ * ((ascPochhammer ℂ k).eval u)⁻¹ := by
  have hne : (ascPochhammer ℂ k).eval u ≠ 0 := fun h0 ↦ by
    rw [ascPochhammer_eval_eq_zero_iff] at h0
    rcases h0 with ⟨j, _, hj⟩
    exact hu j (by rw [hj, add_neg_cancel])
  rw [Complex.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add u k,
    mul_comm ((ascPochhammer ℂ k).eval u), mul_assoc, mul_inv_cancel₀ hne, mul_one]
private lemma abs_log_norm_Gamma_sub_stirling_halfPlane {s : ℂ} (hs : 1 ≤ s.re) :
    |Real.log ‖Complex.Gamma s‖ - ((s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re +
      Real.log (2 * Real.pi) / 2)| ≤ 2 := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hnorm : 1 ≤ ‖s‖ := le_trans hs (Complex.re_le_norm s)
  rw [← TauCeti.stirlingRemainder_re (Or.inl (by linarith))]
  calc |(TauCeti.stirlingRemainder s).re|
      ≤ ‖TauCeti.stirlingRemainder s‖ := Complex.abs_re_le_norm _
    _ ≤ 1 / (6 * ‖s‖) := (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg (by linarith) hs0).le
    _ ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
private lemma abs_log_norm_Gamma_add_nat_le (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, ‖u‖ ≤ R → ∀ k : ℕ, 2 * R + 2 ≤ (k : ℝ) →
      |Real.log ‖Complex.Gamma (u + (k : ℂ))‖ -
        ((u.re + (k : ℝ) - 1 / 2) * Real.log (k : ℝ) - (k : ℝ))| ≤ C := by
  refine ⟨2 + R * (Real.pi / 2) + R + |Real.log (2 * Real.pi) / 2| + 2 * R * (R + 2),
    by positivity, fun u hu k hk ↦ ?_⟩
  have hure : |u.re| ≤ R := le_trans (Complex.abs_re_le_norm u) hu
  have huim : |u.im| ≤ R := le_trans (Complex.abs_im_le_norm u) hu
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsre : 1 ≤ (u + (k : ℂ)).re := by
    rw [Complex.add_re, Complex.natCast_re]; linarith [neg_le_of_abs_le hure]
  have hst := abs_log_norm_Gamma_sub_stirling_halfPlane hsre
  simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im,
    add_zero] at hst
  have hnorm_lo : (k : ℝ) - R ≤ ‖u + (k : ℂ)‖ := by
    have h1 := norm_sub_norm_le (k : ℂ) (-u)
    simp only [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at h1; rw [add_comm] at h1; linarith
  have hnorm_hi : ‖u + (k : ℂ)‖ ≤ (k : ℝ) + R := by
    have h1 := norm_add_le u (k : ℂ); rw [Complex.norm_natCast] at h1; linarith
  have hnorm_pos : (0 : ℝ) < ‖u + (k : ℂ)‖ := by linarith
  have hlog_diff : |Real.log ‖u + (k : ℂ)‖ - Real.log (k : ℝ)| ≤ 2 * R / (k : ℝ) := by
    rw [← Real.log_div hnorm_pos.ne' hk_pos.ne', abs_le]; refine ⟨?_, ?_⟩
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hnorm_pos)
      rw [Real.log_div hk_pos.ne' hnorm_pos.ne', ← neg_sub,
        ← Real.log_div hnorm_pos.ne' hk_pos.ne'] at h1
      have : (k : ℝ) / ‖u + (k : ℂ)‖ - 1 ≤ 2 * R / (k : ℝ) := by
        rw [div_sub_one hnorm_pos.ne', div_le_div_iff₀ hnorm_pos hk_pos]; nlinarith
      linarith
    · have h1 := Real.log_le_sub_one_of_pos (div_pos hnorm_pos hk_pos)
      have : ‖u + (k : ℂ)‖ / (k : ℝ) - 1 ≤ 2 * R / (k : ℝ) := by
        rw [div_sub_one hk_pos.ne', div_le_div_iff₀ hk_pos hk_pos]; nlinarith
      linarith
  have hprod : |(u.re + (k : ℝ) - 1 / 2) * (Real.log ‖u + (k : ℂ)‖ - Real.log (k : ℝ))| ≤
      2 * R * (R + 2) := by
    rw [abs_mul]
    calc _ ≤ ((k : ℝ) + R + 1) * (2 * R / (k : ℝ)) := mul_le_mul
          (abs_le.mpr ⟨by linarith [neg_le_of_abs_le hure], by linarith [le_of_abs_le hure]⟩)
          hlog_diff (abs_nonneg _) (by positivity)
      _ = 2 * R + 2 * R * (R + 1) / (k : ℝ) := by field_simp [hk_pos.ne']; ring
      _ ≤ 2 * R * (R + 2) := by
        have h1 : 2 * R * (R + 1) / (k : ℝ) ≤ 2 * R * (R + 1) :=
          div_le_self (by positivity) (by linarith)
        linarith
  have harg : |u.im * (u + (k : ℂ)).arg| ≤ R * (Real.pi / 2) := by
    rw [abs_mul]; exact mul_le_mul huim (Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith))
      (abs_nonneg _) hR
  set E₁ := Real.log ‖Complex.Gamma (u + (k : ℂ))‖ -
    ((u.re + (k : ℝ) - 1 / 2) * Real.log ‖u + (k : ℂ)‖ - u.im * (u + (k : ℂ)).arg -
      (u.re + (k : ℝ)) + Real.log (2 * Real.pi) / 2)
  set E₂ := (u.re + (k : ℝ) - 1 / 2) * (Real.log ‖u + (k : ℂ)‖ - Real.log (k : ℝ))
  rw [show Real.log ‖Complex.Gamma (u + (k : ℂ))‖ -
      ((u.re + (k : ℝ) - 1 / 2) * Real.log (k : ℝ) - (k : ℝ)) =
      E₁ + E₂ - u.im * (u + (k : ℂ)).arg - u.re + Real.log (2 * Real.pi) / 2 by
    simp only [E₁, E₂]; ring]
  linarith [abs_add_le (E₁ + E₂ - u.im * (u + (k : ℂ)).arg - u.re) (Real.log (2 * Real.pi) / 2),
    abs_sub (E₁ + E₂ - u.im * (u + (k : ℂ)).arg) u.re,
    abs_sub (E₁ + E₂) (u.im * (u + (k : ℂ)).arg), abs_add_le E₁ E₂]
private lemma norm_ascPochhammer_le_exp_stirling (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ u : ℂ, ‖u‖ ≤ R → ∀ k : ℕ, 2 * R + 2 ≤ (k : ℝ) →
      ‖(ascPochhammer ℂ k).eval u‖ ≤
        Real.exp (C + (u.re + (k : ℝ) - 1 / 2) * Real.log (k : ℝ) - (k : ℝ)) := by
  obtain ⟨C₀, _, hC₀⟩ := abs_log_norm_Gamma_add_nat_le R hR
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    Complex.differentiable_inv_Gamma_aux.continuous.continuousOn
  set K : ℝ := max 1 M; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.log K + C₀, fun u hu k hk ↦ ?_⟩
  have hGuk_ne := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.add_re, Complex.natCast_re]
    linarith [neg_le_of_abs_le (le_trans (Complex.abs_re_le_norm u) hu)] : 0 < (u + (k : ℂ)).re)
  have hpoch_eq : (ascPochhammer ℂ k).eval u =
      (Complex.Gamma u)⁻¹ * Complex.Gamma (u + (k : ℂ)) := by
    simpa [mul_assoc, inv_mul_cancel₀ hGuk_ne] using (congrArg (· * Complex.Gamma (u + (k : ℂ)))
      (Complex.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add u k)).symm
  have hGuk_le : ‖Complex.Gamma (u + (k : ℂ))‖ ≤
      Real.exp (C₀ + (u.re + (k : ℝ) - 1 / 2) * Real.log (k : ℝ) - (k : ℝ)) := by
    rw [← Real.exp_log (norm_pos_iff.mpr hGuk_ne)]
    exact Real.exp_le_exp.mpr (by linarith [le_of_abs_le (hC₀ u hu k hk)])
  have hpref : ‖(Complex.Gamma u)⁻¹‖ ≤ K :=
    le_trans (hM u (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)) (le_max_right _ _)
  rw [hpoch_eq, norm_mul]
  calc _ ≤ K * Real.exp (C₀ + (u.re + (k : ℝ) - 1 / 2) * Real.log (k : ℝ) - (k : ℝ)) :=
        mul_le_mul hpref hGuk_le (norm_nonneg _) hK_pos.le
    _ = Real.exp (Real.log K + C₀ + (u.re + (k : ℝ) - 1 / 2) * Real.log (k : ℝ) - (k : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hK_pos]
        rw [← Real.exp_add]; congr 1; ring
private lemma norm_dougallFiveFourRegularizedTerm_tail_le (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ (K₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a b c d : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R → ‖c‖ ≤ R → ‖d‖ ≤ R →
      δ ≤ (1 + a - b - c - d).re → ∀ k : ℕ, K₀ ≤ k →
        ‖dougallFiveFourRegularizedTerm a b c d k‖ ≤ C * ((k : ℝ) + 1) ^ (-(1 + 2 * δ)) := by
  set R' : ℝ := 1 + 2 * R
  obtain ⟨Cp, hCp⟩ := norm_ascPochhammer_le_exp_stirling R' (by positivity)
  obtain ⟨Cg, _, hCg⟩ := abs_log_norm_Gamma_add_nat_le R' (by positivity)
  set K₀ : ℕ := ⌈2 * R' + 2⌉₊; have hK₀_ge : 2 * R' + 2 ≤ (K₀ : ℝ) := Nat.le_ceil _
  set Ctail : ℝ := Real.exp (Real.log (R + 2) + 4 * Cp + 4 * Cg) * (2 : ℝ) ^ (1 + 2 * δ)
  refine ⟨K₀, Ctail, by positivity, fun a b c d ha hb hc hd hre k hk ↦ ?_⟩
  have hsubR : ∀ u : ℂ, ‖u‖ ≤ R → ‖1 + a - u‖ ≤ R' := fun u hu ↦ by
    have := norm_sub_le ((1 : ℂ) + a) u; have h2 := norm_add_le (1 : ℂ) a
    rw [norm_one] at h2; linarith
  have hk_ge : 2 * R' + 2 ≤ (k : ℝ) := le_trans hK₀_ge (by exact_mod_cast hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlin : ‖a + 2 * (k : ℂ)‖ ≤ Real.exp (Real.log (R + 2) + Real.log (k : ℝ)) := by
    have htri := norm_add_le a (2 * (k : ℂ))
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at htri
    rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log hk_pos]; nlinarith
  set S : ℂ → ℝ := fun u ↦ (u.re + (k : ℝ) - 1 / 2) * Real.log (k : ℝ) - (k : ℝ)
  have hinv_le : ∀ v : ℂ, ‖v‖ ≤ R' → ‖(Complex.Gamma (v + (k : ℂ)))⁻¹‖ ≤ Real.exp (Cg - S v) :=
    fun v hv ↦ by
      have hvre : 0 < (v + (k : ℂ)).re := by
        rw [Complex.add_re, Complex.natCast_re]
        linarith [neg_le_of_abs_le (le_trans (Complex.abs_re_le_norm v) hv)]
      have hst := neg_le_of_abs_le (hCg v hv k hk_ge)
      rw [norm_inv, ← Real.exp_log (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hvre)),
        ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by simp only [S]; linarith)
  have hp_le : ∀ u : ℂ, ‖u‖ ≤ R' → ‖(ascPochhammer ℂ k).eval u‖ ≤ Real.exp (Cp + S u) :=
    fun u hu ↦ by simpa [S, add_sub_assoc] using hCp u hu k hk_ge
  rw [dougallFiveFourRegularizedTerm_apply,
    show (k.factorial : ℂ)⁻¹ = (Complex.Gamma ((1 : ℂ) + (k : ℂ)))⁻¹ by
      rw [add_comm, Complex.Gamma_nat_eq_factorial]]
  simp only [norm_mul]
  have hpow_step : (k : ℝ) ^ (-(1 + 2 * δ)) ≤
      (2 : ℝ) ^ (1 + 2 * δ) * ((k : ℝ) + 1) ^ (-(1 + 2 * δ)) := by
    rw [Real.rpow_neg hk_pos.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1),
      ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact le_trans (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
      (Real.mul_rpow (by positivity) hk_pos.le).le
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have := hp_le a (by linarith); have := hp_le b (by linarith)
  have := hp_le c (by linarith); have := hp_le d (by linarith)
  have := hinv_le 1 (by rw [norm_one]; linarith); have := hinv_le (1 + a - b) (hsubR b hb)
  have := hinv_le (1 + a - c) (hsubR c hc); have := hinv_le (1 + a - d) (hsubR d hd)
  calc _ ≤ Real.exp (Real.log (R + 2) + Real.log (k : ℝ)) *
        (Real.exp (Cp + S a) * Real.exp (Cp + S b) * Real.exp (Cp + S c) * Real.exp (Cp + S d)) *
        (Real.exp (Cg - S 1) * Real.exp (Cg - S (1 + a - b)) *
          Real.exp (Cg - S (1 + a - c)) * Real.exp (Cg - S (1 + a - d))) := by gcongr
    _ = Real.exp (Real.log (R + 2) + 4 * Cp + 4 * Cg +
          (-(1 + 2 * (1 + a - b - c - d).re)) * Real.log (k : ℝ)) := by
        simp only [← Real.exp_add, S, Complex.add_re, Complex.sub_re, Complex.one_re]; congr 1; ring
    _ ≤ Real.exp (Real.log (R + 2) + 4 * Cp + 4 * Cg + (-(1 + 2 * δ)) * Real.log (k : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp (Real.log (R + 2) + 4 * Cp + 4 * Cg) * (k : ℝ) ^ (-(1 + 2 * δ)) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hk_pos, mul_comm (Real.log (k : ℝ))]
    _ ≤ Ctail * ((k : ℝ) + 1) ^ (-(1 + 2 * δ)) := by
        simpa only [Ctail, mul_assoc] using mul_le_mul_of_nonneg_left hpow_step (Real.exp_pos _).le
private lemma summable_tail_rpow (K₀ : ℕ) {C δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ ↦ C * (((k + K₀ : ℕ) : ℝ) + 1) ^ (-(1 + 2 * δ))) := by
  have hbase : Summable (fun k : ℕ ↦ (((k + (K₀ + 1) : ℕ) : ℝ) ^ (1 + 2 * δ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).comp_injective (add_left_injective (K₀ + 1))
  refine (hbase.mul_left C).congr fun k ↦ ?_
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ ((k + K₀ : ℕ) : ℝ) + 1)]; push_cast; ring_nf

/-- Absolute convergence of the regularized Dougall `₅F₄(1)` series for all `a, b, c, d : ℂ`
with `0 < (1 + a - b - c - d).re`. -/
theorem summable_norm_dougallFiveFourRegularized {a b c d : ℂ}
    (hre : 0 < (1 + a - b - c - d).re) :
    Summable (fun k : ℕ ↦ ‖dougallFiveFourRegularizedTerm a b c d k‖) := by
  set R : ℝ := max (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖)
  obtain ⟨K₀, C, _, hC⟩ := norm_dougallFiveFourRegularizedTerm_tail_le R (1 + a - b - c - d).re
    (le_trans (norm_nonneg a) (le_trans (le_max_left _ _) (le_max_left _ _))) hre
  rw [← summable_nat_add_iff K₀]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hC a b c d
    (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
    le_rfl (k + K₀) (Nat.le_add_left K₀ k)) (summable_tail_rpow K₀ hre)
private lemma differentiableOn_tsum_dougallFiveFour_affine (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' k : ℕ, dougallFiveFourRegularizedTerm
        (a₀ + a₁ * z) (b₀ + b₁ * z) (c₀ + c₁ * z) (d₀ + d₁ * z) k)
      {z : ℂ | 0 < (1 + (a₀ + a₁ * z) - (b₀ + b₁ * z) - (c₀ + c₁ * z) - (d₀ + d₁ * z)).re} := by
  set L : ℂ → ℂ := fun z ↦ 1 + (a₀ + a₁ * z) - (b₀ + b₁ * z) - (c₀ + c₁ * z) - (d₀ + d₁ * z)
  set F : ℕ → ℂ → ℂ := fun k z ↦
    dougallFiveFourRegularizedTerm (a₀ + a₁ * z) (b₀ + b₁ * z) (c₀ + c₁ * z) (d₀ + d₁ * z) k
  have hterm : ∀ k : ℕ, Differentiable ℂ (F k) := fun k ↦ by
    have haff : ∀ u₀ u₁ : ℂ, Differentiable ℂ (fun z : ℂ ↦ u₀ + u₁ * z) := fun u₀ u₁ ↦
      (differentiable_const u₀).add ((differentiable_const u₁).mul differentiable_id)
    have hpoch : ∀ u₀ u₁ : ℂ,
        Differentiable ℂ (fun z : ℂ ↦ (ascPochhammer ℂ k).eval (u₀ + u₁ * z)) :=
      fun u₀ u₁ ↦ (Complex.differentiable_ascPochhammer_eval k).comp (haff u₀ u₁)
    have hgam : ∀ u₀ u₁ : ℂ, Differentiable ℂ (fun z : ℂ ↦
        (Complex.Gamma (1 + (a₀ + a₁ * z) - (u₀ + u₁ * z) + (k : ℂ)))⁻¹) := fun u₀ u₁ ↦
      Complex.differentiable_inv_Gamma_aux.comp
        ((((differentiable_const 1).add (haff a₀ a₁)).sub (haff u₀ u₁)).add
          (differentiable_const _))
    simp only [F, dougallFiveFourRegularizedTerm_apply]
    exact (((haff a₀ a₁).add (differentiable_const _)).mul
      ((((hpoch a₀ a₁).mul (hpoch b₀ b₁)).mul (hpoch c₀ c₁)).mul (hpoch d₀ d₁))).mul
      ((((differentiable_const _).mul (hgam b₀ b₁)).mul (hgam c₀ c₁)).mul (hgam d₀ d₁))
  intro z₀ hz₀
  have hre₀ : 0 < (L z₀).re := hz₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop : Continuous L)))
    z₀ (by change (L z₀).re / 2 < (L z₀).re; linarith)
  set R : ℝ := max (max (‖a₀‖ + ‖a₁‖ * (‖z₀‖ + r)) (‖b₀‖ + ‖b₁‖ * (‖z₀‖ + r)))
    (max (‖c₀‖ + ‖c₁‖ * (‖z₀‖ + r)) (‖d₀‖ + ‖d₁‖ * (‖z₀‖ + r)))
  obtain ⟨K₀, C, _, hC⟩ := norm_dougallFiveFourRegularizedTerm_tail_le R ((L z₀).re / 2)
    (le_trans (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))) (by linarith)
  have hunif : TendstoUniformlyOn (fun N z ↦ ∑ k ∈ range N, F (k + K₀) z)
      (fun z ↦ ∑' k : ℕ, F (k + K₀) z) atTop (Metric.ball z₀ r) := by
    refine tendstoUniformlyOn_tsum_nat
      (summable_tail_rpow K₀ (C := C) (δ := (L z₀).re / 2) (by linarith)) fun k z hz ↦ ?_
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 := norm_add_le (z - z₀) z₀; simp only [sub_add_cancel] at h1; linarith
    have haff_le : ∀ u₀ u₁ : ℂ, ‖u₀ + u₁ * z‖ ≤ ‖u₀‖ + ‖u₁‖ * (‖z₀‖ + r) := fun u₀ u₁ ↦
      le_trans (norm_add_le _ _) (by rw [norm_mul]; gcongr)
    exact hC _ _ _ _
      (le_trans (haff_le a₀ a₁) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (le_trans (haff_le b₀ b₁) (le_trans (le_max_right _ _) (le_max_left _ _)))
      (le_trans (haff_le c₀ c₁) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (le_trans (haff_le d₀ d₁) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_of_lt (hr_sub hz)) (k + K₀) (Nat.le_add_left K₀ k)
  have htail_diff := hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun N ↦
      (Differentiable.fun_sum fun k _ ↦ hterm (k + K₀)).differentiableOn) Metric.isOpen_ball
  have hhead_diff : DifferentiableOn ℂ (fun z ↦ ∑ k ∈ range K₀, F k z) (Metric.ball z₀ r) :=
    (Differentiable.fun_sum fun k _ ↦ hterm k).differentiableOn
  have heq_ball : Set.EqOn (fun z ↦ ∑' k : ℕ, F k z)
      (fun z ↦ (∑ k ∈ range K₀, F k z) + ∑' k : ℕ, F (k + K₀) z) (Metric.ball z₀ r) :=
    fun z hz ↦ ((summable_norm_dougallFiveFourRegularized
      (lt_trans (by linarith) (hr_sub hz))).of_norm.sum_add_tsum_nat_add K₀).symm
  exact (((hhead_diff.add htail_diff).congr heq_ball).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).differentiableWithinAt
private lemma differentiableOn_rhs_dougallFiveFour_affine (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ dougallRegRhs
        (a₀ + a₁ * z) (b₀ + b₁ * z) (c₀ + c₁ * z) (d₀ + d₁ * z))
      {z : ℂ | 0 < (1 + (a₀ + a₁ * z) - (b₀ + b₁ * z) - (c₀ + c₁ * z) - (d₀ + d₁ * z)).re} := by
  have haff : ∀ u₀ u₁ : ℂ, Differentiable ℂ (fun z : ℂ ↦ u₀ + u₁ * z) := fun u₀ u₁ ↦
    (differentiable_const u₀).add ((differentiable_const u₁).mul differentiable_id)
  have hgam : ∀ u₀ u₁ v₀ v₁ : ℂ, Differentiable ℂ (fun z : ℂ ↦
      (Complex.Gamma (1 + (a₀ + a₁ * z) - (u₀ + u₁ * z) - (v₀ + v₁ * z)))⁻¹) := fun u₀ u₁ v₀ v₁ ↦
    Complex.differentiable_inv_Gamma_aux.comp
      ((((differentiable_const 1).add (haff a₀ a₁)).sub (haff u₀ u₁)).sub (haff v₀ v₁))
  intro z hz
  have hL_diff := (((((differentiable_const 1).add (haff a₀ a₁)).sub (haff b₀ b₁)).sub
    (haff c₀ c₁)).sub (haff d₀ d₁)) z
  have hG_diff := Complex.differentiableAt_Gamma
    (1 + (a₀ + a₁ * z) - (b₀ + b₁ * z) - (c₀ + c₁ * z) - (d₀ + d₁ * z))
    (fun m ↦ Complex.ne_neg_natCast_of_re_pos hz m)
  exact (((((hG_diff.comp z hL_diff).mul
    ((Complex.differentiable_inv_Gamma_aux.comp (haff a₀ a₁)) z)).mul
    (hgam b₀ b₁ c₀ c₁ z)).mul (hgam b₀ b₁ d₀ d₁ z)).mul
    (hgam c₀ c₁ d₀ d₁ z)).differentiableWithinAt

end RegularizedBounds

/-! ### 5. Carlson Uniqueness on the Real Parameter Box -/
section CarlsonStep

private lemma arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    w.arg = Real.arctan (w.im / w.re) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hcos : 0 < Real.cos w.arg := by
    rw [Complex.cos_arg hw0]; exact div_pos hw (norm_pos_iff.mpr hw0)
  have habs := Complex.abs_arg_le_pi_div_two_iff.mpr hw.le
  have hlt1 : -(Real.pi / 2) < w.arg := (lt_or_eq_of_le (neg_le_of_abs_le habs)).resolve_right
    fun h ↦ by rw [← h, Real.cos_neg, Real.cos_pi_div_two] at hcos; exact lt_irrefl _ hcos
  have hlt2 : w.arg < Real.pi / 2 := (lt_or_eq_of_le (le_of_abs_le habs)).resolve_right
    fun h ↦ by rw [h, Real.cos_pi_div_two] at hcos; exact lt_irrefl _ hcos
  rw [← show Real.tan w.arg = w.im / w.re by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hw0,
      div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hw0)], Real.arctan_tan hlt1 hlt2]
private lemma abs_mul_arctan_div_sub_le {x₁ x₂ y : ℝ} (hx₂ : 0 < x₂) (hx : x₂ ≤ x₁) :
    |y * (Real.arctan (y / x₁) - Real.arctan (y / x₂))| ≤ (x₁ / x₂) * (x₁ - x₂) := by
  have hpos : ∀ z : ℝ, 0 < z →
      |z * (Real.arctan (z / x₁) - Real.arctan (z / x₂))| ≤ (x₁ / x₂) * (x₁ - x₂) := fun z hz ↦ by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · simp
    · have hu : z / x₁ < z / x₂ := div_lt_div_of_pos_left hz hx₂ hlt
      obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
        (fun s ↦ 1 / (1 + s ^ 2)) hu Real.continuous_arctan.continuousOn
        (fun s _ ↦ Real.hasDerivAt_arctan s)
      have hdiff_pos : 0 < z / x₂ - z / x₁ := sub_pos.mpr hu
      have hsub_eq : Real.arctan (z / x₂) - Real.arctan (z / x₁) =
          (1 / (1 + t ^ 2)) * (z / x₂ - z / x₁) := by rw [hslope, div_mul_cancel₀ _ hdiff_pos.ne']
      have h1t : (z / x₁) ^ 2 ≤ 1 + t ^ 2 := by
        have : 0 < z / x₁ := div_pos hz (lt_trans hx₂ hlt); nlinarith [ht.1]
      have hinv : 1 / (1 + t ^ 2) ≤ x₁ ^ 2 / z ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (z / x₁) ^ 2 * x₁ ^ 2 = z ^ 2 := by field_simp [(lt_trans hx₂ hlt).ne']
        nlinarith
      rw [abs_mul, abs_of_pos hz, abs_sub_comm, abs_of_nonneg (by rw [hsub_eq]; positivity),
        hsub_eq]
      calc z * (1 / (1 + t ^ 2) * (z / x₂ - z / x₁))
          ≤ z * (x₁ ^ 2 / z ^ 2 * (z / x₂ - z / x₁)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hdiff_pos.le) hz.le
        _ = (x₁ / x₂) * (x₁ - x₂) := by field_simp [hz.ne', hx₂.ne', (lt_trans hx₂ hlt).ne']
  rcases lt_trichotomy y 0 with hneg | rfl | hgt
  · have h := hpos (-y) (neg_pos.mpr hneg)
    rwa [show (-y) * (Real.arctan (-y / x₁) - Real.arctan (-y / x₂)) =
      y * (Real.arctan (y / x₁) - Real.arctan (y / x₂)) by
      simp only [neg_div, Real.arctan_neg]; ring] at h
  · simpa using mul_nonneg (div_nonneg (by linarith) hx₂.le) (sub_nonneg.mpr hx)
  · exact hpos y hgt
private lemma log_norm_sub_bounds {s₁ s₂ : ℂ} (h2 : 2 ≤ s₂.re) (hle : s₂.re ≤ s₁.re)
    (hdiff : s₁.re ≤ s₂.re + 1) (him : s₁.im = s₂.im) :
    0 ≤ Real.log ‖s₁‖ - Real.log ‖s₂‖ ∧ Real.log ‖s₁‖ - Real.log ‖s₂‖ ≤ 1 / ‖s₂‖ := by
  have hnorm2 : 2 ≤ ‖s₂‖ := le_trans h2 (Complex.re_le_norm s₂)
  have hns_ge : ‖s₂‖ ≤ ‖s₁‖ := by
    have : ‖s₂‖ ^ 2 ≤ ‖s₁‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, him]; nlinarith
    nlinarith [norm_nonneg s₂, norm_nonneg s₁]
  have hns_le : ‖s₁‖ ≤ ‖s₂‖ + 1 := by
    have : ‖s₁ - s₂‖ ^ 2 = (s₁.re - s₂.re) ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, him]; ring
    have hd : ‖s₁ - s₂‖ ≤ 1 := by nlinarith [norm_nonneg (s₁ - s₂)]
    have := norm_add_le (s₁ - s₂) s₂; simp only [sub_add_cancel] at this; linarith
  refine ⟨sub_nonneg.mpr (Real.log_le_log (by linarith) hns_ge), ?_⟩
  rw [← Real.log_div (by linarith) (by linarith)]
  have hA := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < ‖s₁‖) (by linarith : 0 < ‖s₂‖))
  have hB : ‖s₁‖ / ‖s₂‖ - 1 ≤ 1 / ‖s₂‖ := by
    rw [div_sub_one (by linarith : ‖s₂‖ ≠ 0), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  linarith
private lemma abs_log_norm_Gamma_pair_le {s₁ s₂ : ℂ} (h2 : 2 ≤ s₂.re) (hle : s₂.re ≤ s₁.re)
    (hdiff : s₁.re ≤ s₂.re + 1) (him : s₁.im = s₂.im) :
    |Real.log ‖Complex.Gamma s₁‖ - Real.log ‖Complex.Gamma s₂‖ -
      (s₁.re - s₂.re) * Real.log ‖s₂‖| ≤ 10 := by
  have hs2_le : s₂.re ≤ ‖s₂‖ := Complex.re_le_norm s₂; have hnorm2 : 2 ≤ ‖s₂‖ := le_trans h2 hs2_le
  obtain ⟨hlog_nn, hlog_ub⟩ := log_norm_sub_bounds h2 hle hdiff him
  have hL : |(s₁.re - 1 / 2) * (Real.log ‖s₁‖ - Real.log ‖s₂‖)| ≤ 2 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < s₁.re - 1 / 2), abs_of_nonneg hlog_nn]
    calc _ ≤ (2 * ‖s₂‖) * (1 / ‖s₂‖) := mul_le_mul (by linarith) hlog_ub hlog_nn (by linarith)
      _ = 2 := by field_simp [(by linarith : ‖s₂‖ ≠ 0)]
  have hA : |s₂.im * (s₁.arg - s₂.arg)| ≤ 2 := by
    rw [arg_eq_arctan_of_re_pos (by linarith), arg_eq_arctan_of_re_pos (by linarith), him]
    refine le_trans (abs_mul_arctan_div_sub_le (by linarith) hle) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < s₂.re)]; nlinarith
  set S : ℂ → ℝ := fun s ↦
    (s.re - 1 / 2) * Real.log ‖s‖ - s.im * s.arg - s.re + Real.log (2 * Real.pi) / 2
  have hs1 := abs_log_norm_Gamma_sub_stirling_halfPlane (s := s₁) (by linarith)
  have hs2 := abs_log_norm_Gamma_sub_stirling_halfPlane (s := s₂) (by linarith)
  set E₁ := Real.log ‖Complex.Gamma s₁‖ - S s₁; set E₂ := Real.log ‖Complex.Gamma s₂‖ - S s₂
  set E₃ := (s₁.re - 1 / 2) * (Real.log ‖s₁‖ - Real.log ‖s₂‖); set E₄ := s₂.im * (s₁.arg - s₂.arg)
  rw [show Real.log ‖Complex.Gamma s₁‖ - Real.log ‖Complex.Gamma s₂‖ -
      (s₁.re - s₂.re) * Real.log ‖s₂‖ = E₁ - E₂ + E₃ - E₄ - (s₁.re - s₂.re) by
    simp only [E₁, E₂, E₃, E₄, S, him]; ring]
  have habs_d : |s₁.re - s₂.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [abs_sub (E₁ - E₂ + E₃ - E₄) (s₁.re - s₂.re), abs_sub (E₁ - E₂ + E₃) E₄,
    abs_add_le (E₁ - E₂) E₃, abs_sub E₁ E₂]
private lemma norm_gamma_quad_ratio_bdd {a b c : ℝ} (ha4 : 4 < a)
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ w : ℂ, 0 ≤ w.re →
      ‖(Complex.Gamma (1 + (a : ℂ) + w) * Complex.Gamma (1 + (a : ℂ) - (b : ℂ) - (c : ℂ) + w)) /
        (Complex.Gamma (1 + (a : ℂ) - (b : ℂ) + w) *
          Complex.Gamma (1 + (a : ℂ) - (c : ℂ) + w))‖ ≤ Real.exp 21 := by
  intro w hw
  set s₁ : ℂ := 1 + (a : ℂ) + w; set s₂ : ℂ := 1 + (a : ℂ) - (b : ℂ) + w
  set s₃ : ℂ := 1 + (a : ℂ) - (b : ℂ) - (c : ℂ) + w; set s₄ : ℂ := 1 + (a : ℂ) - (c : ℂ) + w
  have hr : s₁.re = 1 + a + w.re ∧ s₂.re = 1 + a - b + w.re ∧
      s₃.re = 1 + a - b - c + w.re ∧ s₄.re = 1 + a - c + w.re := by simp [s₁, s₂, s₃, s₄]
  have hi : s₁.im = s₂.im ∧ s₄.im = s₃.im ∧ s₂.im = s₃.im := by simp [s₁, s₂, s₃, s₄]
  have hp1 := abs_log_norm_Gamma_pair_le (by linarith) (by linarith) (by linarith) hi.1
  have hp2 := abs_log_norm_Gamma_pair_le (by linarith) (by linarith) (by linarith) hi.2.1
  have hnorm3 : 3 ≤ ‖s₃‖ := le_trans (by linarith : 3 ≤ s₃.re) (Complex.re_le_norm s₃)
  have hlog23 : Real.log ‖s₂‖ - Real.log ‖s₃‖ ≤ 1 :=
    le_trans (log_norm_sub_bounds (by linarith) (by linarith) (by linarith) hi.2.2).2
      (div_le_one_of_le₀ (by linarith) (by linarith))
  have hG_pos : ∀ s : ℂ, 1 ≤ s.re → 0 < ‖Complex.Gamma s‖ := fun s hs ↦
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hG1 := hG_pos s₁ (by linarith); have hG2 := hG_pos s₂ (by linarith)
  have hG3 := hG_pos s₃ (by linarith); have hG4 := hG_pos s₄ (by linarith)
  rw [norm_div, norm_mul, norm_mul, ← Real.exp_log (div_pos (mul_pos hG1 hG3) (mul_pos hG2 hG4))]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_div (mul_pos hG1 hG3).ne' (mul_pos hG2 hG4).ne',
    Real.log_mul hG1.ne' hG3.ne', Real.log_mul hG2.ne' hG4.ne']
  rw [show s₁.re - s₂.re = b by linarith] at hp1; rw [show s₄.re - s₃.re = b by linarith] at hp2
  linarith [le_of_abs_le hp1, neg_le_of_abs_le hp2,
    show b * (Real.log ‖s₂‖ - Real.log ‖s₃‖) ≤ 1 by nlinarith]
private lemma norm_poch_neg_div_add_le_one {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 ≤ w.re) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval (-w) / (ascPochhammer ℂ k).eval (1 + (a : ℂ) + w)‖ ≤ 1 := by
  induction k with
  | zero => simp [ascPochhammer_zero]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, norm_mul]
    have hstep : ‖(-w + (k : ℂ)) / (1 + (a : ℂ) + w + (k : ℂ))‖ ≤ 1 := by
      rw [norm_div, div_le_one (lt_of_lt_of_le (by simp; linarith) (Complex.re_le_norm _))]
      have : ‖-w + (k : ℂ)‖ ^ 2 ≤ ‖1 + (a : ℂ) + w + (k : ℂ)‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.neg_re,
          Complex.one_re, Complex.ofReal_re, Complex.natCast_re, Complex.add_im, Complex.neg_im,
          Complex.one_im, Complex.ofReal_im, Complex.natCast_im]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [norm_nonneg (-w + (k : ℂ)), norm_nonneg (1 + (a : ℂ) + w + (k : ℂ))]
    simpa using mul_le_mul ih hstep (norm_nonneg _) zero_le_one
private noncomputable def carlsonTerm (a b c : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  (((a : ℂ) + 2 * (k : ℂ)) / (a : ℂ)) *
    ((ascPochhammer ℂ k).eval (a : ℂ) * (ascPochhammer ℂ k).eval (b : ℂ) *
      (ascPochhammer ℂ k).eval (c : ℂ) * (ascPochhammer ℂ k).eval (-w)) /
    ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval (1 + (a : ℂ) - (b : ℂ)) *
      (ascPochhammer ℂ k).eval (1 + (a : ℂ) - (c : ℂ)) *
      (ascPochhammer ℂ k).eval (1 + (a : ℂ) + w))
private noncomputable def carlsonRhs (a b c : ℝ) (w : ℂ) : ℂ :=
  ((Complex.Gamma (1 + (a : ℂ) - (b : ℂ)) * Complex.Gamma (1 + (a : ℂ) - (c : ℂ))) /
    (Complex.Gamma (1 + (a : ℂ)) * Complex.Gamma (1 + (a : ℂ) - (b : ℂ) - (c : ℂ)))) *
  ((Complex.Gamma (1 + (a : ℂ) + w) * Complex.Gamma (1 + (a : ℂ) - (b : ℂ) - (c : ℂ) + w)) /
    (Complex.Gamma (1 + (a : ℂ) - (b : ℂ) + w) * Complex.Gamma (1 + (a : ℂ) - (c : ℂ) + w)))
private lemma re_pos_add_nat_ne {u : ℂ} (hu : 0 < u.re) (k : ℕ) : u + (k : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp at hre; linarith
private lemma re_pos_poch_ne {u : ℂ} (hu : 0 < u.re) (k : ℕ) : (ascPochhammer ℂ k).eval u ≠ 0 :=
  fun h0 ↦ by
    rw [ascPochhammer_eval_eq_zero_iff] at h0
    rcases h0 with ⟨j, _, hj⟩; have hre := congrArg Complex.re hj; simp at hre; linarith
private lemma carlson_lhs_reg {a b c : ℝ} (ha4 : 4 < a) (hb1 : b < 1) (hc1 : c < 1) :
    ContinuousOn (fun w ↦ ∑' k : ℕ, carlsonTerm a b c k w) {w : ℂ | 0 ≤ w.re} ∧
    DifferentiableOn ℂ (fun w ↦ ∑' k : ℕ, carlsonTerm a b c k w) {w : ℂ | 0 < w.re} ∧
    ∃ M : ℝ, ∀ w : ℂ, 0 ≤ w.re → ‖∑' k : ℕ, carlsonTerm a b c k w‖ ≤ M := by
  set d₀ : ℂ := (1 + (a : ℂ)) / 2
  have hd₀_re : d₀.re = (1 + a) / 2 := by
    simp only [d₀, Complex.div_ofNat_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
  have hre_d₀ : 0 < (1 + (a : ℂ) - (b : ℂ) - (c : ℂ) - d₀).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]; linarith
  have hha : (a : ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
  set S₀ : ℂ := (a : ℂ)⁻¹ * Complex.Gamma (1 + (a : ℂ) - (b : ℂ)) *
    Complex.Gamma (1 + (a : ℂ) - (c : ℂ)) * Complex.Gamma d₀
  have hterm_bd : ∀ k : ℕ, ∀ w ∈ {w : ℂ | 0 ≤ w.re},
      ‖carlsonTerm a b c k w‖ ≤
        ‖S₀‖ * ‖dougallFiveFourRegularizedTerm (a : ℂ) (b : ℂ) (c : ℂ) d₀ k‖ := fun k w hw ↦ by
    have hcore : S₀ * dougallFiveFourRegularizedTerm (a : ℂ) (b : ℂ) (c : ℂ) d₀ k =
        (((a : ℂ) + 2 * (k : ℂ)) / (a : ℂ)) * ((ascPochhammer ℂ k).eval (a : ℂ) *
          (ascPochhammer ℂ k).eval (b : ℂ) * (ascPochhammer ℂ k).eval (c : ℂ)) /
          ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval (1 + (a : ℂ) - (b : ℂ)) *
            (ascPochhammer ℂ k).eval (1 + (a : ℂ) - (c : ℂ))) := by
      rw [dougallFiveFourRegularizedTerm_apply, show 1 + (a : ℂ) - d₀ = d₀ by simp only [d₀]; ring,
        inv_Gamma_add_eq_of_ne_zero (re_pos_add_nat_ne (by simp; linarith)) k,
        inv_Gamma_add_eq_of_ne_zero (re_pos_add_nat_ne (by simp; linarith)) k,
        inv_Gamma_add_eq_of_ne_zero (re_pos_add_nat_ne (by linarith)) k]
      simp only [S₀]
      field_simp [hha, re_pos_poch_ne (by linarith : 0 < d₀.re) k,
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith : 0 < (1 + (a : ℂ) - b).re),
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith : 0 < (1 + (a : ℂ) - c).re),
        Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < d₀.re)]
    rw [show carlsonTerm a b c k w =
        (S₀ * dougallFiveFourRegularizedTerm (a : ℂ) (b : ℂ) (c : ℂ) d₀ k) *
          ((ascPochhammer ℂ k).eval (-w) / (ascPochhammer ℂ k).eval (1 + (a : ℂ) + w)) by
        rw [hcore]; simp only [carlsonTerm]; ring, norm_mul, norm_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (norm_poch_neg_div_add_le_one (show 0 < a by linarith) hw k) (by positivity)
  have hu_sum := (summable_norm_dougallFiveFourRegularized hre_d₀).mul_left ‖S₀‖
  have hunif := tendstoUniformlyOn_tsum_nat hu_sum hterm_bd
  have hsum_diff : ∀ N : ℕ, DifferentiableOn ℂ
      (fun w ↦ ∑ k ∈ range N, carlsonTerm a b c k w) {w : ℂ | -1 < w.re} := fun N ↦
    DifferentiableOn.fun_sum fun k _ w (hw : -1 < w.re) ↦ by
      have h1 := (Complex.differentiable_ascPochhammer_eval k).comp differentiable_neg w
      have h2 := (Complex.differentiable_ascPochhammer_eval k).comp
        ((differentiable_const (1 + (a : ℂ))).add differentiable_id) w
      have hden_ne := mul_ne_zero (mul_ne_zero (mul_ne_zero
        (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
        (re_pos_poch_ne (by simp; linarith : 0 < (1 + (a : ℂ) - b).re) k))
        (re_pos_poch_ne (by simp; linarith : 0 < (1 + (a : ℂ) - c).re) k))
        (re_pos_poch_ne (by simp; linarith : 0 < (1 + (a : ℂ) + w).re) k)
      exact (((differentiableAt_const _).mul ((differentiableAt_const _).mul h1)).div
        ((differentiableAt_const _).mul h2) hden_ne).differentiableWithinAt
  have hsub0 : {w : ℂ | 0 ≤ w.re} ⊆ {w : ℂ | -1 < w.re} := fun _ (hw : 0 ≤ _) ↦ by
    change -1 < _; linarith
  have hsub1 : {w : ℂ | 0 < w.re} ⊆ {w : ℂ | 0 ≤ w.re} := fun _ (hw : 0 < _) ↦ le_of_lt hw
  refine ⟨hunif.continuousOn (Eventually.of_forall fun N ↦
      (hsum_diff N).continuousOn.mono hsub0).frequently,
    (hunif.mono hsub1).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun N ↦ (hsum_diff N).mono (hsub1.trans hsub0))
      (isOpen_lt continuous_const Complex.continuous_re),
    ∑' k : ℕ, ‖S₀‖ * ‖dougallFiveFourRegularizedTerm (a : ℂ) (b : ℂ) (c : ℂ) d₀ k‖, fun w hw ↦ ?_⟩
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hterm_bd k w hw) hu_sum
  exact le_trans (norm_tsum_le_tsum_norm hs) (hs.tsum_le_tsum (fun k ↦ hterm_bd k w hw) hu_sum)
private lemma carlson_rhs_diff {a b c : ℝ} (ha4 : 4 < a) (hb1 : b < 1) (hc1 : c < 1) :
    DifferentiableOn ℂ (carlsonRhs a b c) {w : ℂ | -1 < w.re} := fun w (hw : -1 < w.re) ↦ by
  have hG : ∀ r : ℂ, 2 < r.re → DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (r + z)) w :=
    fun r hr ↦ (Complex.differentiableAt_Gamma _ fun m ↦ Complex.ne_neg_natCast_of_re_pos
      (by simp; linarith) m).comp w ((differentiableAt_const r).add differentiableAt_id)
  have hden_ne := mul_ne_zero
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith : 0 < (1 + (a : ℂ) - b + w).re))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith : 0 < (1 + (a : ℂ) - c + w).re))
  exact ((differentiableAt_const _).mul
    (((hG (1 + (a : ℂ)) (by simp; linarith)).mul
      (hG (1 + (a : ℂ) - (b : ℂ) - (c : ℂ)) (by simp; linarith))).div
    ((hG (1 + (a : ℂ) - (b : ℂ)) (by simp; linarith)).mul
      (hG (1 + (a : ℂ) - (c : ℂ)) (by simp; linarith))) hden_ne)).differentiableWithinAt
private lemma carlson_eval_nat {a b c : ℝ} (ha4 : 4 < a) (hb1 : b < 1) (hc1 : c < 1) (n : ℕ) :
    (∑' k : ℕ, carlsonTerm a b c k (n : ℂ)) = carlsonRhs a b c (n : ℂ) := by
  have hfin : (∑' k : ℕ, carlsonTerm a b c k (n : ℂ)) =
      ∑ k ∈ range (n + 1), carlsonTerm a b c k (n : ℂ) := tsum_eq_sum fun k hk ↦ by
    have hgt : n < k := Nat.lt_of_not_le (Nat.lt_succ_iff.not.mp (mem_range.not.mp hk))
    have h0 : (ascPochhammer ℂ k).eval (-(n : ℂ)) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨n, hgt, (neg_neg _).symm⟩
    simp [carlsonTerm, h0]
  have hha : (a : ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
  rw [hfin, show ∑ k ∈ range (n + 1), carlsonTerm a b c k (n : ℂ) = _ from
    sum_terminating_dougall_five_four n (a : ℂ) (b : ℂ) (c : ℂ) hha
      (re_pos_poch_ne (by simp; linarith) n) (re_pos_poch_ne (by simp; linarith) n)
      (re_pos_poch_ne (by simp; linarith) n)]
  have hgam_poch : ∀ u : ℂ, 0 < u.re →
      poch u n = Complex.Gamma (u + (n : ℂ)) / Complex.Gamma u := fun u hu ↦ by
    have hne1 := Complex.Gamma_ne_zero_of_re_pos hu
    have hne2 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith : 0 < (u + (n : ℂ)).re)
    have h1 := congrArg (· * Complex.Gamma u * Complex.Gamma (u + (n : ℂ)))
      (Complex.inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add u n)
    rw [inv_mul_cancel₀ hne1, one_mul] at h1; rw [eq_div_iff hne1, h1, poch]; field_simp [hne2]
  rw [show (a : ℂ) + 1 = 1 + (a : ℂ) by ring, hgam_poch (1 + (a : ℂ)) (by simp; linarith),
    hgam_poch (1 + (a : ℂ) - (b : ℂ) - (c : ℂ)) (by simp; linarith),
    hgam_poch (1 + (a : ℂ) - (b : ℂ)) (by simp; linarith),
    hgam_poch (1 + (a : ℂ) - (c : ℂ)) (by simp; linarith)]
  simp only [carlsonRhs]
  have hG : ∀ u : ℂ, 0 < u.re → Complex.Gamma u ≠ 0 := fun _ ↦ Complex.Gamma_ne_zero_of_re_pos
  have h1 := hG (1 + (a : ℂ)) (by simp; linarith)
  have h2 := hG (1 + (a : ℂ) - (b : ℂ) - (c : ℂ)) (by simp; linarith)
  have h3 := hG (1 + (a : ℂ) - (b : ℂ)) (by simp; linarith)
  have h4 := hG (1 + (a : ℂ) - (c : ℂ)) (by simp; linarith)
  have h5 := hG (1 + (a : ℂ) - (b : ℂ) + (n : ℂ)) (by simp; linarith)
  have h6 := hG (1 + (a : ℂ) - (c : ℂ) + (n : ℂ)) (by simp; linarith)
  field_simp [h1, h2, h3, h4, h5, h6]
private lemma carlson_rhs_rescale {a b c d : ℝ} (ha4 : 4 < a) (hb1 : b < 1) (hc1 : c < 1)
    (hd : d ≤ 0) :
    ((a : ℂ) * (Complex.Gamma (1 + (a : ℂ) - (b : ℂ)))⁻¹ *
      (Complex.Gamma (1 + (a : ℂ) - (c : ℂ)))⁻¹ *
      (Complex.Gamma (1 + (a : ℂ) - (d : ℂ)))⁻¹) * carlsonRhs a b c (-(d : ℂ)) =
      dougallRegRhs (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) := by
  have hha : (a : ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
  have hGa : Complex.Gamma (1 + (a : ℂ)) = (a : ℂ) * Complex.Gamma (a : ℂ) := by
    rw [add_comm, Complex.Gamma_add_one (a : ℂ) hha]
  simp only [carlsonRhs, dougallRegRhs, hGa,
    show 1 + (a : ℂ) + -(d : ℂ) = 1 + (a : ℂ) - (d : ℂ) by ring,
    show 1 + (a : ℂ) - (b : ℂ) - (c : ℂ) + -(d : ℂ) =
      1 + (a : ℂ) - (b : ℂ) - (c : ℂ) - (d : ℂ) by ring,
    show 1 + (a : ℂ) - (b : ℂ) + -(d : ℂ) = 1 + (a : ℂ) - (b : ℂ) - (d : ℂ) by ring,
    show 1 + (a : ℂ) - (c : ℂ) + -(d : ℂ) = 1 + (a : ℂ) - (c : ℂ) - (d : ℂ) by ring]
  have hG : ∀ u : ℂ, 0 < u.re → Complex.Gamma u ≠ 0 := fun _ ↦ Complex.Gamma_ne_zero_of_re_pos
  have h1 := hG (a : ℂ) (by simp; linarith)
  have h2 := hG (1 + (a : ℂ) - (b : ℂ)) (by simp; linarith)
  have h3 := hG (1 + (a : ℂ) - (c : ℂ)) (by simp; linarith)
  have h4 := hG (1 + (a : ℂ) - (d : ℂ)) (by simp; linarith)
  have h5 := hG (1 + (a : ℂ) - (b : ℂ) - (c : ℂ)) (by simp; linarith)
  have h6 := hG (1 + (a : ℂ) - (b : ℂ) - (d : ℂ)) (by simp; linarith)
  have h7 := hG (1 + (a : ℂ) - (c : ℂ) - (d : ℂ)) (by simp; linarith)
  field_simp [hha, h1, h2, h3, h4, h5, h6, h7]
private lemma tsum_dougallFiveFourRegularized_real_box
    {a b c d : ℝ} (ha4 : 4 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hd : d ≤ 0) :
    (∑' k : ℕ, dougallFiveFourRegularizedTerm (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) k) =
      dougallRegRhs (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) := by
  obtain ⟨hlhs_cont, hlhs_diff, M₁, hlhs_bdd⟩ := carlson_lhs_reg ha4 hb1 hc1
  have hrhs_diff := carlson_rhs_diff ha4 hb1 hc1
  set C₀ : ℂ := (Complex.Gamma (1 + (a : ℂ) - (b : ℂ)) * Complex.Gamma (1 + (a : ℂ) - (c : ℂ))) /
    (Complex.Gamma (1 + (a : ℂ)) * Complex.Gamma (1 + (a : ℂ) - (b : ℂ) - (c : ℂ)))
  have hf_bdd : ∃ M : ℝ, ∀ w : ℂ, 0 ≤ w.re →
      ‖(∑' k : ℕ, carlsonTerm a b c k w) - carlsonRhs a b c w‖ ≤ M :=
    ⟨M₁ + ‖C₀‖ * Real.exp 21, fun w hw ↦ le_trans (norm_sub_le _ _) (add_le_add (hlhs_bdd w hw) (by
      rw [show carlsonRhs a b c w = C₀ * _ from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_gamma_quad_ratio_bdd ha4 hb0 hb1 hc0 hc1 w hw)
        (norm_nonneg C₀)))⟩
  have heq_w : (∑' k : ℕ, carlsonTerm a b c k (-(d : ℂ))) = carlsonRhs a b c (-(d : ℂ)) :=
    sub_eq_zero.mp (Complex.eq_zero_of_bounded_rightHalfPlane_nat
      (hlhs_cont.sub (hrhs_diff.continuousOn.mono fun _ (hw : 0 ≤ _) ↦ by change -1 < _; linarith))
      (hlhs_diff.sub (hrhs_diff.mono fun _ (hw : 0 < _) ↦ by change -1 < _; linarith))
      hf_bdd (fun n _ ↦ sub_eq_zero.mpr (carlson_eval_nat ha4 hb1 hc1 n)) (-(d : ℂ))
      (by simp; linarith))
  set pref : ℂ := (a : ℂ) * (Complex.Gamma (1 + (a : ℂ) - (b : ℂ)))⁻¹ *
    (Complex.Gamma (1 + (a : ℂ) - (c : ℂ)))⁻¹ * (Complex.Gamma (1 + (a : ℂ) - (d : ℂ)))⁻¹
  have hha : (a : ℂ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
  have hterm_eq : ∀ k : ℕ, dougallFiveFourRegularizedTerm (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) k =
      pref * carlsonTerm a b c k (-(d : ℂ)) := fun k ↦ by
    rw [dougallFiveFourRegularizedTerm_apply,
      inv_Gamma_add_eq_of_ne_zero (re_pos_add_nat_ne (by simp; linarith)) k,
      inv_Gamma_add_eq_of_ne_zero (re_pos_add_nat_ne (by simp; linarith)) k,
      inv_Gamma_add_eq_of_ne_zero (re_pos_add_nat_ne (by simp; linarith)) k]
    simp only [pref, carlsonTerm, neg_neg,
      show 1 + (a : ℂ) + -(d : ℂ) = 1 + (a : ℂ) - (d : ℂ) by ring, div_eq_mul_inv, mul_inv_rev]
    conv_lhs => rw [← show (a : ℂ) * (((a : ℂ) + 2 * (k : ℂ)) * (a : ℂ)⁻¹) = (a : ℂ) + 2 * (k : ℂ)
      by rw [← div_eq_mul_inv, mul_div_cancel₀ _ hha]]
    ring
  calc (∑' k : ℕ, dougallFiveFourRegularizedTerm (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) k)
      = ∑' k : ℕ, pref * carlsonTerm a b c k (-(d : ℂ)) := by congr 1; ext k; exact hterm_eq k
    _ = pref * carlsonRhs a b c (-(d : ℂ)) := by rw [tsum_mul_left, heq_w]
    _ = dougallRegRhs (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) := carlson_rhs_rescale ha4 hb1 hc1 hd

end CarlsonStep

/-! ### 6. Full Complex Regularized Dougall `₅F₄(1)` Summation -/
section RegularizedDougall

private lemma dougall_regularized_eq_of_affine (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℂ)
    {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    (hsub : ∀ x : ℝ, r₁ < x → x < r₂ → 0 < (1 + (a₀ + a₁ * (x : ℂ)) - (b₀ + b₁ * (x : ℂ)) -
      (c₀ + c₁ * (x : ℂ)) - (d₀ + d₁ * (x : ℂ))).re)
    (hzero : ∀ x : ℝ, r₁ < x → x < r₂ →
      (∑' k : ℕ, dougallFiveFourRegularizedTerm (a₀ + a₁ * (x : ℂ)) (b₀ + b₁ * (x : ℂ))
          (c₀ + c₁ * (x : ℂ)) (d₀ + d₁ * (x : ℂ)) k) =
        dougallRegRhs (a₀ + a₁ * (x : ℂ)) (b₀ + b₁ * (x : ℂ))
          (c₀ + c₁ * (x : ℂ)) (d₀ + d₁ * (x : ℂ)))
    {z : ℂ} (hz : 0 < (1 + (a₀ + a₁ * z) - (b₀ + b₁ * z) - (c₀ + c₁ * z) - (d₀ + d₁ * z)).re) :
    (∑' k : ℕ, dougallFiveFourRegularizedTerm (a₀ + a₁ * z) (b₀ + b₁ * z)
        (c₀ + c₁ * z) (d₀ + d₁ * z) k) =
      dougallRegRhs (a₀ + a₁ * z) (b₀ + b₁ * z) (c₀ + c₁ * z) (d₀ + d₁ * z) := by
  have hdiff := (differentiableOn_tsum_dougallFiveFour_affine a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁).sub
    (differentiableOn_rhs_dougallFiveFour_affine a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁)
  set L₀ : ℂ := 1 + a₀ - b₀ - c₀ - d₀; set L₁ : ℂ := a₁ - b₁ - c₁ - d₁
  have hL : ∀ w : ℂ, 1 + (a₀ + a₁ * w) - (b₀ + b₁ * w) - (c₀ + c₁ * w) - (d₀ + d₁ * w) =
      L₀ + L₁ * w := fun w ↦ by simp only [L₀, L₁]; ring
  rw [show {w : ℂ | 0 < (1 + (a₀ + a₁ * w) - (b₀ + b₁ * w) - (c₀ + c₁ * w) - (d₀ + d₁ * w)).re} =
      {w : ℂ | 0 < (L₀ + L₁ * w).re} by ext w; simp only [Set.mem_ofPred_eq, hL]] at hdiff
  exact sub_eq_zero.mp (Complex.eq_zero_of_diff_affine_real_Ioo hdiff hr
    (fun x hx1 hx2 ↦ hL (x : ℂ) ▸ hsub x hx1 hx2)
    (fun x hx1 hx2 ↦ sub_eq_zero.mpr (hzero x hx1 hx2)) (hL z ▸ hz))

/-- **Regularized Dougall `₅F₄(1)` summation (`tsum` form)**: for all complex parameters
`a, b, c, d : ℂ` with `0 < (1 + a - b - c - d).re`,
`∑' k, dougallFiveFourRegularizedTerm a b c d k =`
`Γ(1 + a - b - c - d) / (Γ(a) * Γ(1 + a - b - c) * Γ(1 + a - b - d) * Γ(1 + a - c - d))`. -/
theorem tsum_dougallFiveFourRegularized {a b c d : ℂ} (hre : 0 < (1 + a - b - c - d).re) :
    (∑' k : ℕ, dougallFiveFourRegularizedTerm a b c d k) =
      Complex.Gamma (1 + a - b - c - d) * (Complex.Gamma a)⁻¹ *
        (Complex.Gamma (1 + a - b - c))⁻¹ * (Complex.Gamma (1 + a - b - d))⁻¹ *
        (Complex.Gamma (1 + a - c - d))⁻¹ := by
  change _ = dougallRegRhs a b c d
  set M : ℝ := |a.re| + |b.re| + |c.re| + |d.re| + 10
  have h0a := abs_nonneg a.re; have h0b := abs_nonneg b.re
  have h0c := abs_nonneg c.re; have h0d := abs_nonneg d.re
  have hM : 10 ≤ M := by linarith
  have ha_ge : -M ≤ a.re := by linarith [neg_abs_le a.re]
  have hb_le : b.re ≤ M := by linarith [le_abs_self b.re]
  have hc_le : c.re ≤ M := by linarith [le_abs_self c.re]
  have h1 : ∀ b' c' d' : ℝ, 0 < b' → b' < 1 → 0 < c' → c' < 1 → -3 * M - 1 < d' → d' < -3 * M →
      (∑' k : ℕ, dougallFiveFourRegularizedTerm a (b' : ℂ) (c' : ℂ) (d' : ℂ) k) =
        dougallRegRhs a (b' : ℂ) (c' : ℂ) (d' : ℂ) := fun b' c' d' hb0 hb1 hc0 hc1 _ hd2 ↦ by
    simpa using dougall_regularized_eq_of_affine 0 1 (b' : ℂ) 0 (c' : ℂ) 0 (d' : ℂ) 0
      (r₁ := 4) (r₂ := 5) (by norm_num) (fun x hx4 _ ↦ by simp; linarith)
      (fun x hx4 _ ↦ by
        simpa using tsum_dougallFiveFourRegularized_real_box hx4 hb0 hb1 hc0 hc1 (by linarith))
      (z := a) (by simp; linarith)
  have h2 : ∀ c' d' : ℝ, 0 < c' → c' < 1 → -3 * M - 1 < d' → d' < -3 * M →
      (∑' k : ℕ, dougallFiveFourRegularizedTerm a b (c' : ℂ) (d' : ℂ) k) =
        dougallRegRhs a b (c' : ℂ) (d' : ℂ) := fun c' d' hc0 hc1 hd1 hd2 ↦ by
    simpa using dougall_regularized_eq_of_affine a 0 0 1 (c' : ℂ) 0 (d' : ℂ) 0
      (r₁ := 0) (r₂ := 1) (by norm_num) (fun x _ hx1 ↦ by simp; linarith)
      (fun x hx0 hx1 ↦ by simpa using h1 x c' d' hx0 hx1 hc0 hc1 hd1 hd2)
      (z := b) (by simp; linarith)
  have h3 : ∀ d' : ℝ, -3 * M - 1 < d' → d' < -3 * M →
      (∑' k : ℕ, dougallFiveFourRegularizedTerm a b c (d' : ℂ) k) =
        dougallRegRhs a b c (d' : ℂ) := fun d' hd1 hd2 ↦ by
    simpa using dougall_regularized_eq_of_affine a 0 b 0 0 1 (d' : ℂ) 0
      (r₁ := 0) (r₂ := 1) (by norm_num) (fun x _ hx1 ↦ by simp; linarith)
      (fun x hx0 hx1 ↦ by simpa using h2 x d' hx0 hx1 hd1 hd2)
      (z := c) (by simp; linarith)
  simpa using dougall_regularized_eq_of_affine a 0 b 0 c 0 0 1
    (r₁ := -3 * M - 1) (r₂ := -3 * M) (by linarith) (fun x _ hx2 ↦ by simp; linarith)
    (fun x hx1 hx2 ↦ by simpa using h3 x hx1 hx2) (z := d) (by simpa using hre)

/-- **Regularized Dougall `₅F₄(1)` summation (`HasSum` form)**: for all complex parameters
`a, b, c, d : ℂ` with `0 < (1 + a - b - c - d).re`, the regularized Dougall `₅F₄(1)` series
converges to the closed-form Gamma product. -/
theorem hasSum_dougallFiveFourRegularized {a b c d : ℂ} (hre : 0 < (1 + a - b - c - d).re) :
    HasSum (dougallFiveFourRegularizedTerm a b c d)
      (Complex.Gamma (1 + a - b - c - d) * (Complex.Gamma a)⁻¹ *
        (Complex.Gamma (1 + a - b - c))⁻¹ * (Complex.Gamma (1 + a - b - d))⁻¹ *
        (Complex.Gamma (1 + a - c - d))⁻¹) :=
  (tsum_dougallFiveFourRegularized hre) ▸
    (summable_norm_dougallFiveFourRegularized hre).of_norm.hasSum

end RegularizedDougall

/-! ### 7. Standard Unregularized Dougall `₅F₄(1)` Summation and Witness -/
section UnregularizedDougall

/-- **Dougall's non-terminating `₅F₄(1)` summation (alternative `(a + 2k) / a` form, `HasSum`)**:
valid for all `a, b, c, d : ℂ` with `0 < (1 + a - b - c - d).re`, `a ≠ 0`, and non-pole lower
parameters `1 + a - b, 1 + a - c, 1 + a - d ∉ -ℕ`. -/
theorem hasSum_dougall_five_four_alt {a b c d : ℂ} (hre : 0 < (1 + a - b - c - d).re)
    (ha : a ≠ 0) (hab : ∀ k : ℕ, 1 + a - b + (k : ℂ) ≠ 0)
    (hac : ∀ k : ℕ, 1 + a - c + (k : ℂ) ≠ 0) (had : ∀ k : ℕ, 1 + a - d + (k : ℂ) ≠ 0) :
    HasSum (fun k : ℕ ↦ ((a + 2 * (k : ℂ)) / a) * ((ascPochhammer ℂ k).eval a *
        (ascPochhammer ℂ k).eval b * (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval d) /
        ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval (1 + a - b) *
          (ascPochhammer ℂ k).eval (1 + a - c) * (ascPochhammer ℂ k).eval (1 + a - d)))
      ((Complex.Gamma (1 + a - b) * Complex.Gamma (1 + a - c) * Complex.Gamma (1 + a - d) *
          Complex.Gamma (1 + a - b - c - d)) / (Complex.Gamma (1 + a) *
          Complex.Gamma (1 + a - b - c) * Complex.Gamma (1 + a - b - d) *
          Complex.Gamma (1 + a - c - d))) := by
  have hGne : ∀ u : ℂ, (∀ k : ℕ, u + (k : ℂ) ≠ 0) → Complex.Gamma u ≠ 0 := fun u hu ↦
    Complex.Gamma_ne_zero fun m ↦ by simpa [add_eq_zero_iff_eq_neg] using hu m
  set scale : ℂ := a⁻¹ * Complex.Gamma (1 + a - b) *
    Complex.Gamma (1 + a - c) * Complex.Gamma (1 + a - d)
  have hsum := (hasSum_dougallFiveFourRegularized hre).mul_left scale
  rw [show scale * (Complex.Gamma (1 + a - b - c - d) * (Complex.Gamma a)⁻¹ *
        (Complex.Gamma (1 + a - b - c))⁻¹ * (Complex.Gamma (1 + a - b - d))⁻¹ *
        (Complex.Gamma (1 + a - c - d))⁻¹) =
      (Complex.Gamma (1 + a - b) * Complex.Gamma (1 + a - c) * Complex.Gamma (1 + a - d) *
        Complex.Gamma (1 + a - b - c - d)) / (Complex.Gamma (1 + a) * Complex.Gamma (1 + a - b - c)
        * Complex.Gamma (1 + a - b - d) * Complex.Gamma (1 + a - c - d)) by
    simp only [scale, show 1 + a = a + 1 by ring, Complex.Gamma_add_one a ha]; ring] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [dougallFiveFourRegularizedTerm_apply, inv_Gamma_add_eq_of_ne_zero hab k,
    inv_Gamma_add_eq_of_ne_zero hac k, inv_Gamma_add_eq_of_ne_zero had k]
  simp only [scale]; field_simp [ha, hGne _ hab, hGne _ hac, hGne _ had]

/-- **Dougall's non-terminating `₅F₄(1)` summation (alternative `(a + 2k) / a` form, `tsum`)**. -/
theorem tsum_dougall_five_four_alt {a b c d : ℂ} (hre : 0 < (1 + a - b - c - d).re)
    (ha : a ≠ 0) (hab : ∀ k : ℕ, 1 + a - b + (k : ℂ) ≠ 0)
    (hac : ∀ k : ℕ, 1 + a - c + (k : ℂ) ≠ 0) (had : ∀ k : ℕ, 1 + a - d + (k : ℂ) ≠ 0) :
    (∑' k : ℕ, ((a + 2 * (k : ℂ)) / a) * ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval d) / ((k.factorial : ℂ) *
        (ascPochhammer ℂ k).eval (1 + a - b) * (ascPochhammer ℂ k).eval (1 + a - c) *
        (ascPochhammer ℂ k).eval (1 + a - d))) =
      (Complex.Gamma (1 + a - b) * Complex.Gamma (1 + a - c) * Complex.Gamma (1 + a - d) *
          Complex.Gamma (1 + a - b - c - d)) / (Complex.Gamma (1 + a) *
          Complex.Gamma (1 + a - b - c) * Complex.Gamma (1 + a - b - d) *
          Complex.Gamma (1 + a - c - d)) :=
  (hasSum_dougall_five_four_alt hre ha hab hac had).tsum_eq

/-- **Dougall's non-terminating very-well-poised `₅F₄(1)` summation (`HasSum` form)**:
for all `a, b, c, d : ℂ` with `0 < (1 + a - b - c - d).re` and non-pole lower parameters
`a / 2, 1 + a - b, 1 + a - c, 1 + a - d ∉ -ℕ`. -/
theorem hasSum_dougall_five_four {a b c d : ℂ} (hre : 0 < (1 + a - b - c - d).re)
    (ha2 : ∀ k : ℕ, a / 2 + (k : ℂ) ≠ 0) (hab : ∀ k : ℕ, 1 + a - b + (k : ℂ) ≠ 0)
    (hac : ∀ k : ℕ, 1 + a - c + (k : ℂ) ≠ 0) (had : ∀ k : ℕ, 1 + a - d + (k : ℂ) ≠ 0) :
    HasSum (fun k : ℕ ↦ ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (1 + a / 2) *
        (ascPochhammer ℂ k).eval b * (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval d) /
        ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval (a / 2) *
          (ascPochhammer ℂ k).eval (1 + a - b) * (ascPochhammer ℂ k).eval (1 + a - c) *
          (ascPochhammer ℂ k).eval (1 + a - d)))
      ((Complex.Gamma (1 + a - b) * Complex.Gamma (1 + a - c) * Complex.Gamma (1 + a - d) *
          Complex.Gamma (1 + a - b - c - d)) / (Complex.Gamma (1 + a) *
          Complex.Gamma (1 + a - b - c) * Complex.Gamma (1 + a - b - d) *
          Complex.Gamma (1 + a - c - d))) := by
  have ha : a ≠ 0 := fun h0 ↦ (by simpa using ha2 0 : a / 2 ≠ 0) (by simp [h0])
  refine (hasSum_dougall_five_four_alt hre ha hab hac had).congr_fun fun k ↦ ?_
  have hpoch_ne : (ascPochhammer ℂ k).eval (a / 2) ≠ 0 := fun h0 ↦ by
    rw [ascPochhammer_eval_eq_zero_iff] at h0
    rcases h0 with ⟨j, _, hj⟩; exact ha2 j (by rw [hj, add_neg_cancel])
  have hrel : (ascPochhammer ℂ k).eval (1 + a / 2) =
      ((a + 2 * (k : ℂ)) / a) * (ascPochhammer ℂ k).eval (a / 2) := by
    have h1 : (a / 2) * poch (1 + a / 2) k = poch (a / 2) k * (a / 2 + (k : ℂ)) := by
      rw [add_comm (1 : ℂ), ← poch_succ_left, poch_succ]
    simp only [poch] at h1; rw [eq_comm, div_mul_eq_mul_div, div_eq_iff ha]
    linear_combination -2 * h1
  rw [hrel]
  set p := (ascPochhammer ℂ k).eval (a / 2)
  set num := (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
    (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval d
  set den := (k.factorial : ℂ) * (ascPochhammer ℂ k).eval (1 + a - b) *
    (ascPochhammer ℂ k).eval (1 + a - c) * (ascPochhammer ℂ k).eval (1 + a - d)
  rw [show (ascPochhammer ℂ k).eval a * (((a + 2 * (k : ℂ)) / a) * p) *
        (ascPochhammer ℂ k).eval b * (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval d =
      ((a + 2 * (k : ℂ)) / a) * num * p by simp only [num]; ring,
    show (k.factorial : ℂ) * p * (ascPochhammer ℂ k).eval (1 + a - b) *
        (ascPochhammer ℂ k).eval (1 + a - c) * (ascPochhammer ℂ k).eval (1 + a - d) = den * p by
      simp only [den]; ring, mul_div_mul_right _ _ hpoch_ne]

/-- **Dougall's non-terminating very-well-poised `₅F₄(1)` summation (`tsum` form)**. -/
theorem tsum_dougall_five_four {a b c d : ℂ} (hre : 0 < (1 + a - b - c - d).re)
    (ha2 : ∀ k : ℕ, a / 2 + (k : ℂ) ≠ 0) (hab : ∀ k : ℕ, 1 + a - b + (k : ℂ) ≠ 0)
    (hac : ∀ k : ℕ, 1 + a - c + (k : ℂ) ≠ 0) (had : ∀ k : ℕ, 1 + a - d + (k : ℂ) ≠ 0) :
    (∑' k : ℕ, ((ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval (1 + a / 2) *
        (ascPochhammer ℂ k).eval b * (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval d) /
        ((k.factorial : ℂ) * (ascPochhammer ℂ k).eval (a / 2) *
          (ascPochhammer ℂ k).eval (1 + a - b) * (ascPochhammer ℂ k).eval (1 + a - c) *
          (ascPochhammer ℂ k).eval (1 + a - d))) =
      (Complex.Gamma (1 + a - b) * Complex.Gamma (1 + a - c) * Complex.Gamma (1 + a - d) *
          Complex.Gamma (1 + a - b - c - d)) / (Complex.Gamma (1 + a) *
          Complex.Gamma (1 + a - b - c) * Complex.Gamma (1 + a - b - d) *
          Complex.Gamma (1 + a - c - d)) :=
  (hasSum_dougall_five_four hre ha2 hab hac had).tsum_eq

/-- Concrete non-terminating witness for Dougall's `₅F₄(1)` summation at
`(a, b, c, d) = (1, 1/2, 1/2, 1/2)`, recovering `∑' k, ((2k + 1)^2)⁻¹ = π^2 / 8`. -/
theorem tsum_dougall_five_four_odd_sq_witness :
    (∑' k : ℕ, ((2 * (k : ℂ) + 1) ^ 2)⁻¹) = (Real.pi : ℂ) ^ 2 / 8 := by
  have h32 : ∀ k : ℕ, (1 : ℂ) + 1 - 1 / 2 + (k : ℂ) ≠ 0 := re_pos_add_nat_ne (by norm_num)
  have h := tsum_dougall_five_four_alt (a := 1) (b := 1 / 2) (c := 1 / 2) (d := 1 / 2)
    (by norm_num) one_ne_zero h32 h32 h32
  have hpoch1 : ∀ k : ℕ, (ascPochhammer ℂ k).eval (1 : ℂ) = (k.factorial : ℂ) := fun k ↦ by
    induction k with
    | zero => simp [ascPochhammer_zero]
    | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring
  have hterm : ∀ k : ℕ, ((1 + 2 * (k : ℂ)) / 1) * ((ascPochhammer ℂ k).eval 1 *
      (ascPochhammer ℂ k).eval (1 / 2) * (ascPochhammer ℂ k).eval (1 / 2) *
      (ascPochhammer ℂ k).eval (1 / 2)) / ((k.factorial : ℂ) *
      (ascPochhammer ℂ k).eval (1 + 1 - 1 / 2) * (ascPochhammer ℂ k).eval (1 + 1 - 1 / 2) *
      (ascPochhammer ℂ k).eval (1 + 1 - 1 / 2)) = ((2 * (k : ℂ) + 1) ^ 2)⁻¹ := fun k ↦ by
    have hrel : (ascPochhammer ℂ k).eval (3 / 2 : ℂ) =
        (2 * (k : ℂ) + 1) * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) := by
      have hsucc : (1 / 2 : ℂ) * poch ((1 / 2 : ℂ) + 1) k = poch (1 / 2 : ℂ) k * ((1 / 2) + k) := by
        rw [← poch_succ_left, poch_succ]
      simp only [poch] at hsucc
      rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num]; linear_combination 2 * hsucc
    have h2k_ne : (2 * (k : ℂ) + 1) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith
    have hp_ne : (ascPochhammer ℂ k).eval (1 / 2 : ℂ) ≠ 0 := re_pos_poch_ne (by norm_num) k
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [hpoch1 k, show (1 : ℂ) + 1 - 1 / 2 = 3 / 2 by norm_num, hrel]
    field_simp [hkf, hp_ne, h2k_ne]; ring
  have hrhs : (Complex.Gamma (1 + 1 - 1 / 2) * Complex.Gamma (1 + 1 - 1 / 2) *
      Complex.Gamma (1 + 1 - 1 / 2) * Complex.Gamma (1 + 1 - 1 / 2 - 1 / 2 - 1 / 2)) /
      (Complex.Gamma (1 + 1) * Complex.Gamma (1 + 1 - 1 / 2 - 1 / 2) *
      Complex.Gamma (1 + 1 - 1 / 2 - 1 / 2) * Complex.Gamma (1 + 1 - 1 / 2 - 1 / 2)) =
      (Real.pi : ℂ) ^ 2 / 8 := by
    rw [show (1 : ℂ) + 1 - 1 / 2 - 1 / 2 - 1 / 2 = (1 / 2 : ℂ) by norm_num,
      show (1 : ℂ) + 1 - 1 / 2 - 1 / 2 = (1 : ℂ) by norm_num,
      show (1 : ℂ) + 1 - 1 / 2 = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 / 2) (by norm_num), Complex.Gamma_add_one 1 one_ne_zero,
      Complex.Gamma_one, Complex.Gamma_one_half_eq]
    calc _ = (((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 / 8 := by ring
      _ = (Real.pi : ℂ) ^ 2 / 8 := by rw [← Complex.cpow_nat_mul]; norm_num
  simpa only [hterm, hrhs] using h

end UnregularizedDougall

end Hypergeometric
