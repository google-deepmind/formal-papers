/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.CasoratiWeierstrass
public import PaperLib.Analysis.SeveralComplexVariables.Zalcman

import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

/-!
# Two-Value Montel Normality Criterion and Great Picard Theorem at Infinity

This module establishes two classical cornerstones connecting value omission and complex-analytic
normality:

1. **Two-value Montel criterion**:
   - `Complex.isNormalFamilyOn_of_omits_two_values`: a sequence of holomorphic functions
     `f : ℕ → E → ℂ` on an open preconnected subset `U` of a proper complex normed space `E` that
     uniformly omits two distinct complex values `a ≠ b` on `U` is a normal family on `U` (via
     Zalcman's rescaling lemma, Hurwitz's theorem, complex-line slicing, and Little Picard).
   - `Complex.isNormalFamilyAt_of_omits_two_values`: local version at any point `ζ₀ ∈ U` of an
     open set `U ⊆ E` without connectivity hypotheses on `U`.
2. **Great Picard theorem at infinity for transcendental entire functions**:
   - `Complex.IsTranscendentalEntire.exists_norm_gt_eq_or_eq`: every transcendental entire function
     `f : ℂ → ℂ` takes at least one of any two distinct values `a ≠ b` outside every ball
     `{z : ℂ | R < ‖z‖}`.
   - `Complex.IsTranscendentalEntire.subsingleton_compl_image_exterior`,
     `Complex.IsTranscendentalEntire.not_isBounded_preimage_pair`, and
     `Complex.exists_eq_polynomial_eval_of_omits_two_exterior`.
3. **Sharpness witnesses**:
   - `Complex.not_isNormalFamilyOn_exp_nat_mul`: `z ↦ Complex.exp (n * z)` omits `0` on `ℂ` yet
     fails to be normal on `Metric.ball 0 1`, demonstrating sharpness of omitting *two* values.
   - `Complex.exists_polynomial_omits_two_exterior`: the non-transcendental polynomial
     `z ↦ z ^ 2` omits `0` and `1` on `{z : ℂ | 1 < ‖z‖}`.

## Main declarations

* `Complex.isNormalFamilyOn_of_omits_two_values`,
  `Complex.isNormalFamilyAt_of_omits_two_values`: two-value Montel normality criteria.
* `Complex.IsTranscendentalEntire.exists_norm_gt_eq_or_eq`,
  `Complex.IsTranscendentalEntire.subsingleton_compl_image_exterior`,
  `Complex.IsTranscendentalEntire.not_isBounded_preimage_pair`,
  `Complex.exists_eq_polynomial_eval_of_omits_two_exterior`: Great Picard theorem at infinity.
* `Complex.not_isNormalFamilyOn_exp_nat_mul`,
  `Complex.exists_polynomial_omits_two_exterior`: base-case and sharpness witnesses.

## References

* Dinesh Kumar, Soumyajeet Das, *Results on Dynamics of Bungee set of Composite Entire Functions
  in the Eremenko-Lyubich Class*, arXiv:2405.11217 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Metric Polynomial Set Topology

namespace Complex

section MontelTwoValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma zalcman_limit_omits_value {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    {φ : ℕ → ℕ} {ζ : ℕ → E} {ρ : ℕ → ℝ} {g : E → ℂ}
    (hmaps : ∀ R > 0, ∀ᶠ k in atTop, ∀ z ∈ ball (0 : E) R, ζ k + (ρ k : ℂ) • z ∈ U)
    (hg_diff : Differentiable ℂ g) (hg_nc : ¬ ∃ c : ℂ, ∀ z, g z = c)
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)) g atTop univ)
    {v : ℂ} (hfv : ∀ n, ∀ z ∈ U, f n z ≠ v) :
    ∀ w : E, g w ≠ v := by
  intro w
  let R : ℝ := ‖w‖ + 1
  have hR : 0 < R := by positivity
  let G : ℕ → E → ℂ := fun k z ↦ f (φ k) (ζ k + (ρ k : ℂ) • z)
  have hG_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (G k) (ball (0 : E) R) := by
    filter_upwards [hmaps R hR] with k hk z hz
    have hzU : ζ k + (ρ k : ℂ) • z ∈ U := hk z hz
    have hf_at : DifferentiableAt ℂ (f (φ k)) (ζ k + (ρ k : ℂ) • z) :=
      (hf (φ k) _ hzU).differentiableAt (hU.mem_nhds hzU)
    have haff : DifferentiableAt ℂ (fun y : E ↦ ζ k + (ρ k : ℂ) • y) z :=
      (differentiableAt_id.const_smul (ρ k : ℂ)).const_add (ζ k)
    exact (hf_at.comp z haff).differentiableWithinAt
  have hne : ∃ᶠ k in atTop, ∀ z ∈ ball (0 : E) R, G k z ≠ v :=
    ((hmaps R hR).mono fun k hk z hz ↦ hfv (φ k) _ (hk z hz)).frequently
  have hnc_ball : ¬ ∀ z ∈ ball (0 : E) R, g z = v := fun hconst ↦ hg_nc ⟨v, fun z ↦
    forall_eq_of_eventuallyEq_nhds_of_differentiableOn isOpen_univ isPreconnected_univ
      hg_diff.differentiableOn (mem_univ (0 : E))
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hR)) hconst) z (mem_univ z)⟩
  exact hurwitz_forall_ne isOpen_ball (convex_ball (0 : E) R).isPreconnected hG_diff
    (hconv.mono (subset_univ _)) hne hnc_ball w (mem_ball_zero_iff.mpr (by linarith))

/-- **Two-Value Montel Normality Criterion**: on an open preconnected subset `U` of a proper complex
normed space `E`, any sequence `f : ℕ → E → ℂ` of holomorphic maps omitting two distinct values
`a ≠ b` everywhere on `U` is a normal family on `U`. -/
theorem isNormalFamilyOn_of_omits_two_values [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hconn : IsPreconnected U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {a b : ℂ} (hab : a ≠ b)
    (hfa : ∀ n, ∀ z ∈ U, f n z ≠ a) (hfb : ∀ n, ∀ z ∈ U, f n z ≠ b) :
    IsNormalFamilyOn f U := by
  by_contra hnot
  obtain ⟨_, φ, ζ, ρ, g, _, _, _, _, _, hmaps, hg_diff, hg_nc, hconv, _⟩ :=
    zalcman_lemma hU hconn hf hnot
  have hga : ∀ w : E, g w ≠ a :=
    zalcman_limit_omits_value hU hf hmaps hg_diff hg_nc hconv hfa
  have hgb : ∀ w : E, g w ≠ b :=
    zalcman_limit_omits_value hU hf hmaps hg_diff hg_nc hconv hfb
  have hdiff_pt : ∃ w₁ : E, g w₁ ≠ g 0 := by
    by_contra hall
    push Not at hall
    exact hg_nc ⟨g 0, hall⟩
  obtain ⟨w₁, hw₁⟩ := hdiff_pt
  let h : ℂ → ℂ := fun t ↦ g (t • w₁)
  have hh_diff : Differentiable ℂ h := hg_diff.comp (differentiable_id.smul_const w₁)
  have hh_nc : ∃ t₀ t₁ : ℂ, h t₀ ≠ h t₁ := ⟨1, 0, by simpa [h] using hw₁⟩
  have hsub := subsingleton_compl_range_of_differentiable hh_diff hh_nc
  have ha_compl : a ∈ (Set.range h)ᶜ := by
    rintro ⟨t, ht⟩
    exact hga (t • w₁) ht
  have hb_compl : b ∈ (Set.range h)ᶜ := by
    rintro ⟨t, ht⟩
    exact hgb (t • w₁) ht
  exact hab (hsub ha_compl hb_compl)

/-- **Local Two-Value Montel Normality Criterion**: if `f : ℕ → E → ℂ` is holomorphic on an open
subset `U` of a proper complex normed space `E` and omits two distinct values `a ≠ b` on `U`, then
`f` is normal at every point `ζ₀ ∈ U` (even without assuming `U` is connected). -/
theorem isNormalFamilyAt_of_omits_two_values [ProperSpace E] {U : Set E}
    (hU : IsOpen U) {ζ₀ : E} (hz₀ : ζ₀ ∈ U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) {a b : ℂ} (hab : a ≠ b)
    (hfa : ∀ n, ∀ z ∈ U, f n z ≠ a) (hfb : ∀ n, ∀ z ∈ U, f n z ≠ b) :
    IsNormalFamilyAt f U ζ₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU ζ₀ hz₀
  refine ⟨r, hr, hball, isNormalFamilyOn_of_omits_two_values isOpen_ball
    (convex_ball ζ₀ r).isPreconnected (fun n ↦ (hf n).mono hball) hab
    (fun n z hz ↦ hfa n z (hball hz)) (fun n z hz ↦ hfb n z (hball hz))⟩

end MontelTwoValues

section GreatPicardAtInfinity

private lemma isPreconnected_annulus {r R : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
  by_cases hlt : r < R
  · let γ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hγ : Continuous γ :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    let S : Set (ℝ × ℝ) := Set.Ioo r R ×ˢ Set.univ
    have hS_conn : IsPreconnected S := ((convex_Ioo r R).prod convex_univ).isPreconnected
    have himg : γ '' S = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
      ext z
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro ⟨⟨t, θ⟩, ⟨⟨htr, htR⟩, _⟩, rfl⟩
        have hpos : 0 ≤ t := hr.trans htr.le
        simpa [γ, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hpos] using And.intro htr htR
      · refine ⟨(‖z‖, Complex.arg z), ⟨⟨hz.1, hz.2⟩, mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I z
    rw [← himg]
    exact hS_conn.image γ hγ.continuousOn
  · have hemp : {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hrz
      linarith
    rw [hemp]
    exact isPreconnected_empty

private lemma frontier_sdiff_subset {X : Type*} [TopologicalSpace X] (s t : Set X) :
    frontier (s \ t) ⊆ frontier s ∪ frontier t :=
  (frontier_inter_subset s tᶜ).trans (by simp [frontier_compl])

/-- **Great Picard Theorem at Infinity**: if `f : ℂ → ℂ` is transcendental entire and `a ≠ b` are
distinct complex numbers, then for every radius `R : ℝ`, there exists `z : ℂ` with `R < ‖z‖` such
that `f z = a` or `f z = b`. -/
theorem IsTranscendentalEntire.exists_norm_gt_eq_or_eq {f : ℂ → ℂ}
    (hf : IsTranscendentalEntire f) {a b : ℂ} (hab : a ≠ b) (R : ℝ) :
    ∃ z : ℂ, R < ‖z‖ ∧ (f z = a ∨ f z = b) := by
  by_contra hnone
  push Not at hnone
  have hmiss : ∀ z : ℂ, R < ‖z‖ → f z ≠ a ∧ f z ≠ b := fun z hz ↦ hnone z hz
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * max R 0)
  have hN_pow : 2 * max R 0 < (2 : ℝ) ^ N := by
    have hlt : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
    exact hN_gt.trans hlt
  let A : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < ‖z‖ ∧ ‖z‖ < 4}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_conn : IsPreconnected A := isPreconnected_annulus (by norm_num)
  let F : ℕ → ℂ → ℂ := fun k z ↦ f (((2 : ℝ) ^ (k + N) : ℝ) * z)
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) A := fun k ↦
    (hf.differentiable.comp ((differentiable_id.const_mul _))).differentiableOn
  have hnorm_gt : ∀ k : ℕ, ∀ z ∈ A, R < ‖(((2 : ℝ) ^ (k + N) : ℝ) : ℂ) * z‖ := by
    intro k z hz
    have hpow_ge : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (k + N) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left N k)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + N) := by positivity
    have hmul_norm :
        ‖(((2 : ℝ) ^ (k + N) : ℝ) : ℂ) * z‖ = (2 : ℝ) ^ (k + N) * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpow_pos]
    rw [hmul_norm]
    have h1 : max R 0 < (2 : ℝ) ^ N * (1 / 2) := by linarith
    have h2 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (k + N) * (1 / 2) := by gcongr
    have h3 : (2 : ℝ) ^ (k + N) * (1 / 2 : ℝ) < (2 : ℝ) ^ (k + N) * ‖z‖ :=
      mul_lt_mul_of_pos_left hz.1 hpow_pos
    exact (le_max_left R 0).trans_lt (h1.trans (h2.trans_lt h3))
  have hnorm : IsNormalFamilyOn F A := isNormalFamilyOn_of_omits_two_values hA_open hA_conn hF_diff
    hab (fun k z hz ↦ (hmiss _ (hnorm_gt k z hz)).1)
    (fun k z hz ↦ (hmiss _ (hnorm_gt k z hz)).2)
  let K : Set ℂ := sphere (0 : ℂ) 2
  have hKA : K ⊆ A := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨by norm_num [hz], by norm_num [hz]⟩
  have hK : IsCompact K := isCompact_sphere 0 2
  obtain ⟨φ, hφ, ⟨h, hh_diff, hh_conv⟩ | hdiv⟩ := hnorm id strictMono_id
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hh_diff.continuousOn.mono hKA)
    have hunif : TendstoUniformlyOn (fun k ↦ F (φ k)) h atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hA_open).mp hh_conv K hKA hK
    obtain ⟨k₀, hk₀⟩ :=
      eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one)
    let C₀ : ℝ := max (C + 1) 0
    have hf_bdd : ∀ w : ℂ, ‖f w‖ ≤ C₀ := by
      intro w
      obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
      let k : ℕ := max k₀ m
      have hk_ge : k₀ ≤ k := le_max_left k₀ m
      let r : ℝ := (2 : ℝ) ^ (φ k + N + 1)
      have hr_pos : 0 < r := by positivity
      have hw_lt : ‖w‖ < r := by
        have hkm : m ≤ φ k := (le_max_right k₀ m).trans (hφ.id_le k)
        have hlt2 : (φ k + N + 1 : ℝ) < (2 : ℝ) ^ (φ k + N + 1) := by
          exact_mod_cast Nat.lt_two_pow_self (n := φ k + N + 1)
        have hm_le : (m : ℝ) ≤ φ k + N + 1 := by exact_mod_cast (hkm.trans (by omega))
        exact hm.trans (hm_le.trans_lt hlt2)
      refine norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) r) isBounded_ball
        hf.differentiable.diffContOnCl (fun u hu ↦ ?_)
        (subset_closure (by simpa [mem_ball_zero_iff] using hw_lt))
      have hu_norm : ‖u‖ = r := by
        simpa [mem_sphere_zero_iff_norm] using frontier_ball_subset_sphere hu
      let scale : ℝ := (2 : ℝ) ^ (φ k + N)
      have hscale_pos : 0 < scale := by positivity
      let z : ℂ := ((scale⁻¹ : ℝ) : ℂ) * u
      have hzK : z ∈ K := by
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hscale_pos), hu_norm]
        dsimp [r, scale]
        rw [pow_succ']
        field_simp [hscale_pos.ne']
      have hfu_eq : f u = F (φ k) z := by
        dsimp [F, z]
        congr 1
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hscale_pos.ne',
          Complex.ofReal_one, one_mul]
      have hdist : dist (h z) (F (φ k) z) < 1 := hk₀ k hk_ge z hzK
      have hle_h : ‖h z‖ ≤ C := hC z hzK
      have htri : ‖F (φ k) z‖ ≤ ‖h z‖ + dist (h z) (F (φ k) z) := by
        calc ‖F (φ k) z‖ = ‖h z + (F (φ k) z - h z)‖ := by ring_nf
          _ ≤ ‖h z‖ + ‖F (φ k) z - h z‖ := norm_add_le _ _
          _ = ‖h z‖ + dist (h z) (F (φ k) z) := by rw [dist_comm, dist_eq_norm]
      rw [hfu_eq]
      exact (by linarith : ‖F (φ k) z‖ ≤ C + 1).trans (le_max_left _ _)
    obtain ⟨c, hc⟩ := hf.differentiable.exists_eq_const_of_bounded
      (isBounded_iff_forall_norm_le.mpr ⟨C₀, by rintro _ ⟨w, rfl⟩; exact hf_bdd w⟩)
    exact hf.ne_polynomial_eval (Polynomial.C c) (by ext w; simp [hc])
  · obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hdiv (‖a‖ + 1) K hKA hK)
    let r₀ : ℝ := (2 : ℝ) ^ (φ k₀ + N + 1)
    have hr₀_pos : 0 < r₀ := by positivity
    have hR_lt_r₀ : R < r₀ := by
      have h1 : max R 0 < (2 : ℝ) ^ N * (1 / 2) := by linarith
      have h2 : (2 : ℝ) ^ N * (1 / 2 : ℝ) ≤ (2 : ℝ) ^ N := by
        linarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      have h3 : (2 : ℝ) ^ N < r₀ := by
        refine pow_lt_pow_right₀ (by norm_num) ?_
        omega
      linarith [le_max_left R 0]
    have h_sphere_ge : ∀ k ≥ k₀, ∀ u ∈ sphere (0 : ℂ) ((2 : ℝ) ^ (φ k + N + 1)),
        1 ≤ ‖f u - a‖ := by
      intro k hk u hu
      have hu_norm : ‖u‖ = (2 : ℝ) ^ (φ k + N + 1) := mem_sphere_zero_iff_norm.mp hu
      let scale : ℝ := (2 : ℝ) ^ (φ k + N)
      have hscale_pos : 0 < scale := by positivity
      let z : ℂ := ((scale⁻¹ : ℝ) : ℂ) * u
      have hzK : z ∈ K := by
        rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hscale_pos), hu_norm]
        dsimp [scale]
        rw [pow_succ']
        field_simp [hscale_pos.ne']
      have hfu_eq : f u = F (φ k) z := by
        dsimp [F, z]
        congr 1
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hscale_pos.ne',
          Complex.ofReal_one, one_mul]
      have hbig : ‖a‖ + 1 ≤ ‖f u‖ := by simpa [hfu_eq] using hk₀ k hk z hzK
      have htri : ‖f u‖ ≤ ‖f u - a‖ + ‖a‖ := by
        calc ‖f u‖ = ‖(f u - a) + a‖ := by ring_nf
          _ ≤ ‖f u - a‖ + ‖a‖ := norm_add_le _ _
      linarith
    have h_ext_ge : ∀ w : ℂ, r₀ < ‖w‖ → 1 ≤ ‖f w - a‖ := by
      intro w hw
      obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
      let k : ℕ := max k₀ m
      have hk_ge : k₀ ≤ k := le_max_left k₀ m
      let rk : ℝ := (2 : ℝ) ^ (φ k + N + 1)
      have hw_lt : ‖w‖ < rk := by
        have hkm : m ≤ φ k := (le_max_right k₀ m).trans (hφ.id_le k)
        have hlt2 : (φ k + N + 1 : ℝ) < (2 : ℝ) ^ (φ k + N + 1) := by
          exact_mod_cast Nat.lt_two_pow_self (n := φ k + N + 1)
        have hm_le : (m : ℝ) ≤ φ k + N + 1 := by exact_mod_cast (hkm.trans (by omega))
        exact hm.trans (hm_le.trans_lt hlt2)
      let U : Set ℂ := ball (0 : ℂ) rk \ closedBall (0 : ℂ) r₀
      have hwU : w ∈ U := ⟨by simpa [mem_ball_zero_iff] using hw_lt,
        by simpa [mem_closedBall_zero_iff, not_le] using hw⟩
      let V : Set ℂ := {z : ℂ | R < ‖z‖}
      have hV_open : IsOpen V := isOpen_lt continuous_const continuous_norm
      have hclU_V : closure U ⊆ V := by
        have hU_cl : U ⊆ closedBall (0 : ℂ) rk ∩ (ball (0 : ℂ) r₀)ᶜ := fun z hz ↦
          ⟨ball_subset_closedBall hz.1, fun hzb ↦ hz.2 (ball_subset_closedBall hzb)⟩
        have hcl_sub : closure U ⊆ closedBall (0 : ℂ) rk ∩ (ball (0 : ℂ) r₀)ᶜ :=
          closure_minimal hU_cl (isClosed_closedBall.inter isOpen_ball.isClosed_compl)
        intro z hz
        have hz_nball : z ∉ ball (0 : ℂ) r₀ := (hcl_sub hz).2
        rw [mem_ball_zero_iff, not_lt] at hz_nball
        exact hR_lt_r₀.trans_le hz_nball
      let g : ℂ → ℂ := fun z ↦ (f z - a)⁻¹
      have hg_V : DifferentiableOn ℂ g V := fun z hz ↦
        ((hf.differentiable z).sub_const a).inv
          (sub_ne_zero.mpr (hmiss z hz).1) |>.differentiableWithinAt
      have hg_dc : DiffContOnCl ℂ g U :=
        ⟨hg_V.mono (subset_closure.trans hclU_V), hg_V.continuousOn.mono hclU_V⟩
      have hg_bd : ‖g w‖ ≤ 1 := by
        refine norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset sdiff_subset) hg_dc
          (fun u hu ↦ ?_) (subset_closure hwU)
        rw [norm_inv]
        rcases frontier_sdiff_subset _ _ hu with hu_rk | hu_r₀
        · exact inv_le_one_of_one_le₀ (h_sphere_ge k hk_ge u (frontier_ball_subset_sphere hu_rk))
        · exact inv_le_one_of_one_le₀
            (h_sphere_ge k₀ le_rfl u (frontier_closedBall_subset_sphere hu_r₀))
      have hne0 : f w - a ≠ 0 := sub_ne_zero.mpr (hmiss w (hR_lt_r₀.trans hw)).1
      rw [norm_inv] at hg_bd
      exact (inv_le_one_iff₀.mp hg_bd).resolve_left (norm_pos_iff.mpr hne0).not_ge
    obtain ⟨w, hw_gt, hw_lt⟩ := hf.exists_norm_gt_norm_sub_lt a one_pos r₀
    linarith [h_ext_ge w hw_gt]

/-- **Great Picard Theorem at Infinity (complement-subsingleton form)**: for any transcendental
entire function `f : ℂ → ℂ` and any radius `R : ℝ`, the exterior image `f '' {z : ℂ | R < ‖z‖}`
omits at most one complex number. -/
theorem IsTranscendentalEntire.subsingleton_compl_image_exterior {f : ℂ → ℂ}
    (hf : IsTranscendentalEntire f) (R : ℝ) :
    (f '' {z : ℂ | R < ‖z‖})ᶜ.Subsingleton := by
  intro a ha b hb
  by_contra hab
  obtain ⟨z, hzR, hfz | hfz⟩ := hf.exists_norm_gt_eq_or_eq hab R
  · exact ha ⟨z, hzR, hfz⟩
  · exact hb ⟨z, hzR, hfz⟩

/-- For any transcendental entire function `f : ℂ → ℂ` and distinct complex values `a ≠ b`, the
preimage `{z : ℂ | f z = a ∨ f z = b}` is unbounded in `ℂ`. -/
theorem IsTranscendentalEntire.not_isBounded_preimage_pair {f : ℂ → ℂ}
    (hf : IsTranscendentalEntire f) {a b : ℂ} (hab : a ≠ b) :
    ¬ Bornology.IsBounded {z : ℂ | f z = a ∨ f z = b} := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨z, hzR, hz_eq⟩ := hf.exists_norm_gt_eq_or_eq hab R
  have hz_le : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp (hR hz_eq)
  exact hzR.not_ge hz_le

/-- **Polynomial converse of Great Picard**: an entire function `f : ℂ → ℂ` that omits two distinct
complex values `a ≠ b` on an exterior region `{z : ℂ | R < ‖z‖}` must be a polynomial. -/
theorem exists_eq_polynomial_eval_of_omits_two_exterior {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {a b : ℂ} (hab : a ≠ b) {R : ℝ}
    (hmiss : ∀ z : ℂ, R < ‖z‖ → f z ≠ a ∧ f z ≠ b) :
    ∃ p : ℂ[X], f = p.eval := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z, hzR, ha | hb⟩ :=
    (isTranscendentalEntire_iff.mpr ⟨hf, hnot⟩).exists_norm_gt_eq_or_eq hab R
  · exact (hmiss z hzR).1 ha
  · exact (hmiss z hzR).2 hb

end GreatPicardAtInfinity

section SharpnessWitnesses

/-- **Sharpness of two omitted values in Montel's theorem**: the sequence
`f n z = Complex.exp ((n : ℂ) * z)` omits `0` everywhere on `ℂ`, yet is not a normal family on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_isNormalFamilyOn_exp_nat_mul :
    let f : ℕ → ℂ → ℂ := fun n z ↦ Complex.exp ((n : ℂ) * z)
    (∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1)) ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, f n z ≠ 0) ∧
      ¬ IsNormalFamilyOn f (ball (0 : ℂ) 1) := by
  let f : ℕ → ℂ → ℂ := fun n z ↦ Complex.exp ((n : ℂ) * z)
  refine ⟨fun n ↦ (Complex.differentiable_exp.comp
      (differentiable_id.const_mul (n : ℂ))).differentiableOn,
    fun n z _ ↦ Complex.exp_ne_zero _, fun hnorm ↦ ?_⟩
  obtain ⟨φ, hφ, ⟨h, _, hconv⟩ | hdiv⟩ :=
    (isNormalFamilyOn_iff f (ball (0 : ℂ) 1)).mp hnorm id strictMono_id
  · have hz_half : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    have heq_norm : (fun k ↦ ‖f (φ k) (1 / 2 : ℂ)‖) =
        fun k ↦ Real.exp ((φ k : ℝ) * (1 / 2)) := by
      ext k
      rw [Complex.norm_exp]
      congr 1
      simp
    have htend : Tendsto (fun k ↦ ‖f (φ k) (1 / 2 : ℂ)‖) atTop atTop := by
      rw [heq_norm]
      refine Real.tendsto_exp_atTop.comp ?_
      exact (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_mul_const (by norm_num)
    exact not_tendsto_nhds_of_tendsto_atTop htend ‖h (1 / 2 : ℂ)‖ (hconv.tendsto_at hz_half).norm
  · have hz_neg : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hdiv 2 {(-1 / 2 : ℂ)}
      (singleton_subset_iff.mpr hz_neg) isCompact_singleton)
    have hle := hk k le_rfl (-1 / 2 : ℂ) (mem_singleton _)
    have hre_neg : (((φ k : ℂ) * (-1 / 2 : ℂ)).re) ≤ 0 := by
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      have hre : (-1 / 2 : ℂ).re = -1 / 2 := by simp
      rw [hre]
      nlinarith [Nat.cast_nonneg (α := ℝ) (φ k)]
    have hnorm_le : ‖f (φ k) (-1 / 2 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hre_neg
    dsimp only [id_eq] at hle
    linarith

/-- **Sharpness of transcendence in Great Picard's theorem**: the polynomial `z ↦ z ^ 2` omits
both `0` and `1` on `{z : ℂ | 1 < ‖z‖}`. -/
theorem exists_polynomial_omits_two_exterior :
    ∃ p : ℂ[X], ∀ z : ℂ, 1 < ‖z‖ → p.eval z ≠ 0 ∧ p.eval z ≠ 1 := by
  refine ⟨Polynomial.X ^ 2, fun z hz ↦ ?_⟩
  simp only [Polynomial.eval_pow, Polynomial.eval_X, ne_eq, sq_eq_zero_iff]
  refine ⟨fun hz0 ↦ by rw [hz0, norm_zero] at hz; linarith, fun hz1 ↦ ?_⟩
  have hnorm1 : ‖z‖ ^ 2 = 1 := by
    rw [← norm_pow, hz1, norm_one]
  nlinarith

end SharpnessWitnesses

end Complex
