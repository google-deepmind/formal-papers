module

public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.UnivalentFunctions.ConvexDistortion
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.Subordination

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import PaperLib.Analysis.HarmonicMapping.RadoCovering
import PaperLib.Analysis.HarmonicMapping.ShearTheorem
import PaperLib.Analysis.UnivalentFunctions.Convexity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Normalized, Stable Univalent, and Stable Convex Planar Harmonic Mappings

This module formalizes normalized harmonic mappings $\mathcal{H}_0$, stable harmonic univalent
mappings (SHU), and stable harmonic convex mappings (SHC) on the open unit disc
`Metric.ball (0 : ℂ) 1`, proving the main structural, coefficient, growth, and covering theorems of
Hernández and Martín (2013) under standard Lean axioms.

## Main declarations

* `Complex.IsNormalizedHarmonic`: canonical $\mathcal{H}_0$ normalization $f = h + \overline{g}$ on
  `Metric.ball (0 : ℂ) 1` with $h, g$ analytic, $h(0) = g(0) = 0$, $h'(0) = 1$, and $g'(0) = 0$.
* `Complex.IsStableHarmonicUnivalent`: normalized sense-preserving harmonic maps
  $f = h + \overline{g}$ such that $h + \mu\overline{g}$ is univalent on
  `Metric.ball (0 : ℂ) 1` for every $|\mu| = 1$.
* `Complex.IsStableHarmonicConvex`: normalized sense-preserving harmonic maps
  $f = h + \overline{g}$ such that $h + \mu\overline{g}$ is univalent with convex image on
  `Metric.ball (0 : ℂ) 1` for every $|\mu| = 1$.
* `Complex.isStableHarmonicUnivalent_add_conj_iff_forall_ball`,
  `Complex.isStableHarmonicUnivalent_add_conj_iff_forall_sphere`,
  `Complex.IsStableHarmonicUnivalent.isSchlicht_add_smul`: Hernández–Martín Theorem 3.1.
* `Complex.isStableHarmonicConvex_add_conj_iff_forall_sphere`,
  `Complex.isStableHarmonicConvex_add_conj_iff_forall_ball`,
  `Complex.IsStableHarmonicConvex.isConvexAnalytic_add_smul`: Hernández–Martín Theorem 5.1.
* `Complex.IsStableHarmonicConvex.taylorCoeff_norm_add_norm_le_one`,
  `Complex.IsStableHarmonicConvex.coeff_bounds`: Hernández–Martín Proposition 8.2.
* `Complex.IsStableHarmonicUnivalent.norm_bounds`,
  `Complex.IsStableHarmonicUnivalent.ball_quarter_subset_image`,
  `Complex.IsStableHarmonicUnivalent.quarter_le_koebeRadius`,
  `Complex.IsStableHarmonicConvex.norm_bounds`,
  `Complex.IsStableHarmonicConvex.ball_half_subset_image`,
  `Complex.IsStableHarmonicConvex.half_le_koebeRadius`: Hernández–Martín Proposition 8.3.

## References

* Sujoy Majumder, Nabadwip Sarkar, Molla Basir Ahamed, *Differential Operators, Multiple Schwarz
  Functions, and the Bohr Radius of Stable Harmonic Maps*, arXiv:2511.11064 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Normalized harmonic mappings $\mathcal{H}_0$ -/

section NormalizedHarmonic

/-- A complex-valued map `f : ℂ → ℂ` belongs to the normalized harmonic class $\mathcal{H}_0$ if on
`Metric.ball (0 : ℂ) 1` it admits a representation `h + \overline{g}` with `h, g` analytic on
`Metric.ball 0 1`, `h 0 = 0`, `deriv h 0 = 1`, `g 0 = 0`, and `deriv g 0 = 0`. -/
def IsNormalizedHarmonic (f : ℂ → ℂ) : Prop :=
  ∃ h g : ℂ → ℂ,
    AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
    h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
    Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)

/-- Definitional formula for `Complex.IsNormalizedHarmonic`. -/
theorem isNormalizedHarmonic_def (f : ℂ → ℂ) :
    IsNormalizedHarmonic f ↔
      ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := Iff.rfl

/-- Characterization of `Complex.IsNormalizedHarmonic`. -/
@[simp, grind =]
lemma isNormalizedHarmonic_iff {f : ℂ → ℂ} :
    IsNormalizedHarmonic f ↔
      ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := Iff.rfl

/-- Canonical uniqueness on `Metric.ball (0 : ℂ) 1`: any decomposition `f = h + \overline{g}` on
`Metric.ball 0 1` with `g 0 = 0` of a normalized harmonic map satisfies `h 0 = 0`, `deriv h 0 = 1`,
and `deriv g 0 = 0`. -/
theorem IsNormalizedHarmonic.eqOn_canonical {f h g : ℂ → ℂ} (hf : IsNormalizedHarmonic f)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg0 : g 0 = 0) (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    (∃ h₀ g₀ : ℂ → ℂ,
      AnalyticOnNhd ℂ h₀ (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g₀ (ball (0 : ℂ) 1) ∧
      h₀ 0 = 0 ∧ deriv h₀ 0 = 1 ∧ g₀ 0 = 0 ∧ deriv g₀ 0 = 0 ∧
      Set.EqOn h h₀ (ball (0 : ℂ) 1) ∧ Set.EqOn g g₀ (ball (0 : ℂ) 1)) ∧
    h 0 = 0 ∧ deriv h 0 = 1 ∧ deriv g 0 = 0 := by
  obtain ⟨h₀, g₀, hh₀, hg₀, h₀0, dh₀, g₀0, dg₀, hfg₀⟩ := hf
  have heq : Set.EqOn (fun z ↦ h z + conj (g z)) (fun z ↦ h₀ z + conj (g₀ z)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hfg hz).symm.trans (hfg₀ hz)
  obtain ⟨eh, eg⟩ := eqOn_of_add_conj_eqOn_ball one_pos hh hg hh₀ hg₀ (hg0.trans g₀0.symm) heq
  have eh_nhds : h =ᶠ[𝓝 (0 : ℂ)] h₀ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), eh⟩
  have eg_nhds : g =ᶠ[𝓝 (0 : ℂ)] g₀ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), eg⟩
  refine ⟨⟨h₀, g₀, hh₀, hg₀, h₀0, dh₀, g₀0, dg₀, eh, eg⟩, ?_, ?_, ?_⟩
  · rw [eh (mem_ball_self one_pos), h₀0]
  · rw [eh_nhds.deriv_eq, dh₀]
  · rw [eg_nhds.deriv_eq, dg₀]

/-- Any `IsNormalizedHarmonic` function is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedHarmonic.harmonicOnNhd {f : ℂ → ℂ} (hf : IsNormalizedHarmonic f) :
    InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) := by
  obtain ⟨h, g, hh, hg, _, _, _, _, hfg⟩ := hf
  have hharm := harmonicOnNhd_add_conj_of_analyticOnNhd hh hg
  intro z hz
  exact (InnerProductSpace.harmonicAt_congr_nhds
    (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, hfg.symm⟩)).mp (hharm z hz)

/-- Any `IsNormalizedHarmonic` function vanishes at `0`. -/
theorem IsNormalizedHarmonic.map_zero {f : ℂ → ℂ} (hf : IsNormalizedHarmonic f) : f 0 = 0 := by
  obtain ⟨h, g, _, _, h0, _, g0, _, hfg⟩ := hf
  have h0_eq := hfg (mem_ball_self one_pos)
  dsimp only at h0_eq
  rw [h0_eq, h0, g0, (starRingEnd ℂ).map_zero, add_zero]

/-- Congruence of `Complex.IsNormalizedHarmonic` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNormalizedHarmonic.congr {f₁ f₂ : ℂ → ℂ} (hf : IsNormalizedHarmonic f₁)
    (heq : Set.EqOn f₁ f₂ (ball (0 : ℂ) 1)) : IsNormalizedHarmonic f₂ := by
  obtain ⟨h, g, hh, hg, h0, dh, g0, dg, hfg⟩ := hf
  exact ⟨h, g, hh, hg, h0, dh, g0, dg, fun z hz ↦ (heq hz).symm.trans (hfg hz)⟩

/-- Every normalized analytic function on `Metric.ball (0 : ℂ) 1` belongs to
`Complex.IsNormalizedHarmonic`. -/
theorem isNormalizedHarmonic_of_isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedHarmonic f :=
  ⟨f, 0, hf.differentiableOn.analyticOnNhd isOpen_ball, analyticOnNhd_const,
    hf.map_zero, hf.deriv_zero, rfl, deriv_const 0 0, fun z _ ↦ by simp⟩

/-- Positive witness: the identity map belongs to `Complex.IsNormalizedHarmonic`. -/
theorem isNormalizedHarmonic_id : IsNormalizedHarmonic id :=
  isNormalizedHarmonic_of_isNormalizedAnalytic isNormalizedAnalytic_id

/-- Negative witness: constant functions are not in `Complex.IsNormalizedHarmonic`. -/
theorem not_isNormalizedHarmonic_const (c : ℂ) : ¬ IsNormalizedHarmonic (fun _ ↦ c) := by
  rintro ⟨h, g, hh, hg, _, dh0, hg0, _, hfg⟩
  have h1 : Set.EqOn (fun _ ↦ c) (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) := hfg
  have hconst : AnalyticOnNhd ℂ (fun _ : ℂ ↦ c) (ball (0 : ℂ) 1) := analyticOnNhd_const
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) := analyticOnNhd_const
  obtain ⟨eh, _⟩ := eqOn_of_add_conj_eqOn_ball one_pos hconst hzero
    hh hg (by simp [hg0]) (fun z hz ↦ by simpa using (h1 hz))
  have eh_nhds : (fun _ : ℂ ↦ c) =ᶠ[𝓝 (0 : ℂ)] h :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), eh⟩
  have hd : deriv (fun _ : ℂ ↦ c) 0 = deriv h 0 := eh_nhds.deriv_eq
  rw [deriv_const, dh0] at hd
  exact zero_ne_one hd

end NormalizedHarmonic

/-! ### Punctured-disc connectedness and Hernández–Martín Theorem 3.1 -/

section StableUnivalent

private lemma joinedIn_of_segment_subset {s : Set ℂ} {a b : ℂ} (hseg : segment ℝ a b ⊆ s) :
    JoinedIn s a b := by
  refine ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩, by simp, by simp⟩,
    fun t ↦ ?_⟩
  exact hseg ⟨1 - t, t, sub_nonneg.mpr t.property.2, t.property.1, sub_add_cancel 1 (t : ℝ), rfl⟩

private lemma not_mem_segment_of_perp {z₁ a q : ℂ} (hne : a ≠ z₁) (_hq : q ≠ z₁)
    (horth : ∃ t₀ : ℝ, 0 < t₀ ∧ ∃ w : ℂ, w ≠ 0 ∧ a - z₁ = (-t₀ : ℂ) * w ∧
      ∃ r₁ : ℝ, r₁ ≠ 0 ∧ q - z₁ = (r₁ : ℂ) * I * w) :
    z₁ ∉ segment ℝ a q := by
  rintro ⟨s, u, _, _, hsu, hcomb⟩
  have hs1 : s = 1 - u := by linarith
  obtain ⟨t₀, _, w, hw0, ha_eq, r₁, hr₁, hq_eq⟩ := horth
  have hsum : (1 - u : ℝ) • a + u • q = z₁ := hs1 ▸ hcomb
  have hzero : (1 - u : ℝ) • (a - z₁) + u • (q - z₁) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] at hsum ⊢
    linear_combination hsum
  have hmul : ((((1 - u) * (-t₀) : ℝ) : ℂ) + ((u * r₁ : ℝ) : ℂ) * I) * w = 0 := by
    calc
      ((((1 - u) * (-t₀) : ℝ) : ℂ) + ((u * r₁ : ℝ) : ℂ) * I) * w
          = ((1 - u : ℝ) : ℂ) * ((-t₀ : ℂ) * w) + (u : ℂ) * ((r₁ : ℂ) * I * w) := by
              push_cast; ring
      _ = (1 - u : ℝ) • (a - z₁) + u • (q - z₁) := by
            rw [← ha_eq, ← hq_eq, Complex.real_smul, Complex.real_smul]
      _ = 0 := hzero
  have hcoeff := (mul_eq_zero.mp hmul).resolve_right hw0
  have him : u * r₁ = 0 := by
    have := congrArg Complex.im hcoeff
    simpa using this
  have hu_eq : u = 0 := (mul_eq_zero.mp him).resolve_right hr₁
  rw [hs1, hu_eq, sub_zero, one_smul, zero_smul, add_zero] at hcomb
  exact hne hcomb

private lemma isConnected_ball_sdiff_mem {z₁ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) 1) :
    IsConnected (ball (0 : ℂ) 1 \ {z₁}) := by
  have hpath : IsPathConnected (ball (0 : ℂ) 1 \ {z₁}) := by
    let p₀ : ℂ := if z₁ = 0 then (1 / 2 : ℂ) else 0
    have hp₀ : p₀ ∈ ball (0 : ℂ) 1 \ {z₁} := by
      refine ⟨?_, ?_⟩
      · dsimp [p₀]; split_ifs <;> rw [mem_ball_zero_iff] <;> norm_num
      · dsimp [p₀]; split_ifs with h0
        · intro heq; rw [h0] at heq; exact absurd (congrArg Complex.re heq) (by norm_num)
        · exact fun heq ↦ h0 heq.symm
    refine ⟨p₀, hp₀, fun y hy ↦ ?_⟩
    by_cases hseg_mem : z₁ ∈ segment ℝ p₀ y
    · obtain ⟨s, t, hs0, ht0, hst, hcomb⟩ := hseg_mem
      have hs_eq : s = 1 - t := by linarith
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun ht ↦ by
        rw [hs_eq, ← ht, sub_zero, one_smul, zero_smul, add_zero] at hcomb
        exact hp₀.2 hcomb
      have ht_lt1 : t < 1 := lt_of_le_of_ne (by linarith) fun ht ↦ by
        rw [hs_eq, ht, sub_self, zero_smul, one_smul, zero_add] at hcomb
        exact hy.2 hcomb
      have hne_py : y ≠ p₀ := fun heq ↦ by
        subst heq
        simp only [Complex.real_smul, hs_eq] at hcomb
        have : ((1 - t : ℝ) : ℂ) * p₀ + (t : ℂ) * p₀ = p₀ := by push_cast; ring
        rw [this] at hcomb
        exact hp₀.2 hcomb
      let r₁ : ℝ := (1 - ‖z₁‖) / 2
      have hr₁_pos : 0 < r₁ := by
        have hlt : ‖z₁‖ < 1 := mem_ball_zero_iff.mp hz₁
        dsimp [r₁]; linarith
      let w : ℂ := (y - p₀) / (‖y - p₀‖ : ℂ)
      have hnorm_y : ‖y - p₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_py)
      have hw0 : w ≠ 0 := by
        dsimp [w]
        exact div_ne_zero (sub_ne_zero.mpr hne_py) (Complex.ofReal_ne_zero.mpr hnorm_y)
      have hnw : ‖w‖ = 1 := by
        dsimp [w]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self hnorm_y]
      let q : ℂ := z₁ + (r₁ : ℂ) * I * w
      have hq_mem : q ∈ ball (0 : ℂ) 1 \ {z₁} := by
        refine ⟨mem_ball_zero_iff.mpr ?_, fun heq ↦ ?_⟩
        · calc
            ‖q‖ ≤ ‖z₁‖ + ‖(r₁ : ℂ) * I * w‖ := norm_add_le _ _
            _ = ‖z₁‖ + r₁ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le,
                    Complex.norm_I, mul_one, hnw, mul_one]
            _ < 1 := by dsimp [r₁]; linarith [mem_ball_zero_iff.mp hz₁]
        · rw [mem_singleton_iff] at heq
          dsimp only [q] at heq
          have hzero : (r₁ : ℂ) * I * w = 0 := add_eq_left.mp heq
          rcases mul_eq_zero.mp hzero with h1 | h2
          · rcases mul_eq_zero.mp h1 with h3 | h4
            · exact hr₁_pos.ne' (Complex.ofReal_eq_zero.mp h3)
            · exact Complex.I_ne_zero h4
          · exact hw0 h2
      have hp₀_sub : p₀ - z₁ = (-(t * ‖y - p₀‖ : ℝ) : ℂ) * w := by
        have hdiff : p₀ - z₁ = (-t : ℝ) • (y - p₀) := by
          rw [← hcomb, hs_eq]
          simp only [Complex.real_smul]
          push_cast
          ring
        rw [hdiff, Complex.real_smul]
        dsimp [w]
        have hnorm_c : (‖y - p₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_y
        field_simp [hnorm_c]; push_cast; ring
      have hy_sub : y - z₁ = (((1 - t) * ‖y - p₀‖ : ℝ) : ℂ) * w := by
        have hdiff : y - z₁ = (1 - t : ℝ) • (y - p₀) := by
          rw [← hcomb, hs_eq]
          simp only [Complex.real_smul]
          push_cast
          ring
        rw [hdiff, Complex.real_smul]
        dsimp [w]
        have hnorm_c : (‖y - p₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_y
        field_simp [hnorm_c]; push_cast; ring
      have hseg1 : segment ℝ p₀ q ⊆ ball (0 : ℂ) 1 \ {z₁} := fun x hx ↦
        ⟨(convex_ball (0 : ℂ) 1).segment_subset hp₀.1 hq_mem.1 hx, fun heq ↦
          not_mem_segment_of_perp hp₀.2 hq_mem.2
            ⟨t * ‖y - p₀‖, mul_pos ht_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_py)),
              w, hw0, by simpa using hp₀_sub, r₁, hr₁_pos.ne', by simp [q]⟩
            (heq ▸ hx)⟩
      have hseg2 : segment ℝ q y ⊆ ball (0 : ℂ) 1 \ {z₁} := fun x hx ↦
        ⟨(convex_ball (0 : ℂ) 1).segment_subset hq_mem.1 hy.1 hx, fun heq ↦ by
          rw [segment_symm] at hx
          exact not_mem_segment_of_perp hy.2 hq_mem.2
            ⟨(1 - t) * ‖y - p₀‖,
              mul_pos (sub_pos.mpr ht_lt1) (norm_pos_iff.mpr (sub_ne_zero.mpr hne_py)),
              -w, neg_ne_zero.mpr hw0, by simpa [mul_neg] using hy_sub,
              -r₁, neg_ne_zero.mpr hr₁_pos.ne', by simp [q, mul_neg]⟩
            (heq ▸ hx)⟩
      exact (joinedIn_of_segment_subset hseg1).trans (joinedIn_of_segment_subset hseg2)
    · refine joinedIn_of_segment_subset fun x hx ↦
        ⟨(convex_ball (0 : ℂ) 1).segment_subset hp₀.1 hy.1 hx, fun heq ↦ hseg_mem (heq ▸ hx)⟩
  exact hpath.isConnected

/-- A normalized harmonic map `f : ℂ → ℂ` is *stable harmonic univalent (SHU)* on
`Metric.ball (0 : ℂ) 1` if it is sense-preserving on `Metric.ball 0 1` and for every unit-modulus
`μ : ℂ` (`‖μ‖ = 1`), the perturbed harmonic map `z ↦ h z + μ * \overline{g z}` is injective on
`Metric.ball 0 1`. -/
def IsStableHarmonicUnivalent (f : ℂ → ℂ) : Prop :=
  ∃ h g : ℂ → ℂ,
    AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
    h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
    Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
    IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
    ∀ μ : ℂ, ‖μ‖ = 1 → Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1)

/-- Definitional formula for `Complex.IsStableHarmonicUnivalent`. -/
theorem isStableHarmonicUnivalent_def (f : ℂ → ℂ) :
    IsStableHarmonicUnivalent f ↔
      ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        ∀ μ : ℂ, ‖μ‖ = 1 → Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) := Iff.rfl

/-- Characterization of `Complex.IsStableHarmonicUnivalent`. -/
@[simp, grind =]
lemma isStableHarmonicUnivalent_iff {f : ℂ → ℂ} :
    IsStableHarmonicUnivalent f ↔
      ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        ∀ μ : ℂ, ‖μ‖ = 1 → Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) := Iff.rfl

/-- Every `IsStableHarmonicUnivalent` map belongs to `IsNormalizedHarmonic`. -/
theorem IsStableHarmonicUnivalent.isNormalizedHarmonic {f : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) : IsNormalizedHarmonic f := by
  obtain ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, _⟩ := hf
  exact ⟨h, g, hh, hg, h0, dh, g0, dg, hfg⟩

/-- Every `IsStableHarmonicUnivalent` map is sense-preserving on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicUnivalent.isSensePreservingOn {f : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) : IsSensePreservingOn f (ball (0 : ℂ) 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsp, _⟩ := hf
  exact hsp

/-- Every `IsStableHarmonicUnivalent` map is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicUnivalent.injOn {f : ℂ → ℂ} (hf : IsStableHarmonicUnivalent f) :
    Set.InjOn f (ball (0 : ℂ) 1) := by
  obtain ⟨h, g, _, _, _, _, _, _, hfg, _, hμ⟩ := hf
  have hinj1 := hμ 1 norm_one
  intro z₁ hz₁ z₂ hz₂ heq
  apply hinj1 hz₁ hz₂
  simpa only [one_mul, ← hfg hz₁, ← hfg hz₂] using heq

/-- Every `IsStableHarmonicUnivalent` map is harmonic on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicUnivalent.harmonicOnNhd {f : ℂ → ℂ} (hf : IsStableHarmonicUnivalent f) :
    InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1) :=
  hf.isNormalizedHarmonic.harmonicOnNhd

/-- Congruence of `Complex.IsStableHarmonicUnivalent` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicUnivalent.congr {f₁ f₂ : ℂ → ℂ} (hf : IsStableHarmonicUnivalent f₁)
    (heq : Set.EqOn f₁ f₂ (ball (0 : ℂ) 1)) : IsStableHarmonicUnivalent f₂ := by
  obtain ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, hsp, hμ⟩ := hf
  have hsp₂ : IsSensePreservingOn f₂ (ball (0 : ℂ) 1) := by
    intro z hz
    have hev : f₁ =ᶠ[𝓝 z] f₂ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, heq⟩
    simpa [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar] using hsp z hz
  exact ⟨h, g, hh, hg, h0, dh, g0, dg, fun z hz ↦ (heq hz).symm.trans (hfg hz), hsp₂, hμ⟩

/-- Transferring stability properties of `IsStableHarmonicUnivalent` to any canonical decomposition
`f = h + \overline{g}` with `g 0 = 0`. -/
theorem IsStableHarmonicUnivalent.unpack_of_add_conj {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    h 0 = 0 ∧ deriv h 0 = 1 ∧ deriv g 0 = 0 ∧
      IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      ∀ μ : ℂ, ‖μ‖ = 1 → Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) := by
  obtain ⟨h₀, g₀, hh₀, hg₀, h₀0, dh₀, g₀0, dg₀, hfg₀, hsp, hμ₀⟩ := hf
  have heq : Set.EqOn (fun z ↦ h z + conj (g z)) (fun z ↦ h₀ z + conj (g₀ z)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hfg hz).symm.trans (hfg₀ hz)
  obtain ⟨eh, eg⟩ := eqOn_of_add_conj_eqOn_ball one_pos hh hg hh₀ hg₀ (hg0.trans g₀0.symm) heq
  have eh_nhds : h =ᶠ[𝓝 (0 : ℂ)] h₀ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), eh⟩
  have eg_nhds : g =ᶠ[𝓝 (0 : ℂ)] g₀ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), eg⟩
  refine ⟨by rw [eh (mem_ball_self one_pos), h₀0],
    by rw [eh_nhds.deriv_eq, dh₀],
    by rw [eg_nhds.deriv_eq, dg₀], ?_, ?_⟩
  · intro z hz
    have hev : f =ᶠ[𝓝 z] (fun w ↦ h w + conj (g w)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, hfg⟩
    simpa [hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar] using hsp z hz
  · intro μ hμ z₁ hz₁ z₂ hz₂ hEq
    exact hμ₀ μ hμ hz₁ hz₂ (by simpa [eh hz₁, eg hz₁, eh hz₂, eg hz₂] using hEq)

/-- **Hernández–Martín Theorem 3.1 (closed unit disc equivalence):** for analytic `h, g` on
`Metric.ball (0 : ℂ) 1` such that `h + \overline{g}` is sense-preserving on `Metric.ball 0 1`, all
perturbations `h + μ * \overline{g}` (`‖μ‖ = 1`) are univalent on `Metric.ball 0 1` if and only if
all analytic combinations `h + lam * g` (`‖lam‖ ≤ 1`) are univalent on `Metric.ball 0 1`. -/
theorem isStableHarmonicUnivalent_add_conj_iff_forall_ball {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    (∀ μ : ℂ, ‖μ‖ = 1 → Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1)) ↔
      (∀ lam : ℂ, ‖lam‖ ≤ 1 → Set.InjOn (fun z ↦ h z + lam * g z) (ball (0 : ℂ) 1)) := by
  constructor
  · intro hμ lam hlam z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hdiff_eq : h z₂ - h z₁ = -lam * (g z₂ - g z₁) := by
      have : h z₁ + lam * g z₁ = h z₂ + lam * g z₂ := heq
      linear_combination -this
    have hnorm_le : ‖h z₂ - h z₁‖ ≤ ‖g z₂ - g z₁‖ := by
      calc
        ‖h z₂ - h z₁‖ = ‖-lam * (g z₂ - g z₁)‖ := by rw [hdiff_eq]
        _ = ‖lam‖ * ‖g z₂ - g z₁‖ := by rw [norm_mul, norm_neg]
        _ ≤ 1 * ‖g z₂ - g z₁‖ := by gcongr
        _ = ‖g z₂ - g z₁‖ := one_mul _
    let F : ℂ → ℝ := fun z ↦ ‖h z - h z₁‖ - ‖g z - g z₁‖
    have hF_ne_zero : ∀ z ∈ ball (0 : ℂ) 1 \ {z₁}, F z ≠ 0 := by
      intro z ⟨hz_ball, hz_ne⟩ hF0
      have hnorm_eq : ‖h z - h z₁‖ = ‖g z - g z₁‖ := sub_eq_zero.mp hF0
      by_cases hg0 : g z - g z₁ = 0
      · have hh0 : h z - h z₁ = 0 := norm_eq_zero.mp (hnorm_eq.trans (norm_eq_zero.mpr hg0))
        have hfeq : h z + 1 * conj (g z) = h z₁ + 1 * conj (g z₁) := by
          have hh' : h z = h z₁ := sub_eq_zero.mp hh0
          have hg' : g z = g z₁ := sub_eq_zero.mp hg0
          rw [hh', hg']
        exact hz_ne (hμ 1 norm_one hz_ball hz₁ hfeq)
      · let μ : ℂ := -(h z - h z₁) / conj (g z - g z₁)
        have hμ_norm : ‖μ‖ = 1 := by
          dsimp [μ]
          rw [norm_div, norm_neg, Complex.norm_conj, hnorm_eq,
            div_self (norm_ne_zero_iff.mpr hg0)]
        have hfeq : h z + μ * conj (g z) = h z₁ + μ * conj (g z₁) := by
          have hconj_ne : conj (g z - g z₁) ≠ 0 := (map_ne_zero _).mpr hg0
          have hzero : (h z - h z₁) + μ * conj (g z - g z₁) = 0 := by
            dsimp [μ]
            field_simp [hconj_ne]
            ring
          have hsub : (h z + μ * conj (g z)) - (h z₁ + μ * conj (g z₁)) = 0 := by
            rw [← hzero, map_sub]
            ring
          exact sub_eq_zero.mp hsub
        exact hz_ne (hμ μ hμ_norm hz_ball hz₁ hfeq)
    have hsp' : ‖deriv g z₁‖ < ‖deriv h z₁‖ :=
      (isSensePreservingOn_add_conj_iff
        (fun z hz ↦ (hh z hz).differentiableAt)
        (fun z hz ↦ (hg z hz).differentiableAt)).mp hsp z₁ hz₁
    have hF_near : ∃ z₀ ∈ ball (0 : ℂ) 1 \ {z₁}, 0 < F z₀ := by
      have hdh : Tendsto (fun z ↦ (h z - h z₁) / (z - z₁)) (𝓝[≠] z₁) (𝓝 (deriv h z₁)) := by
        rw [show (fun z ↦ (h z - h z₁) / (z - z₁)) = slope h z₁ from
          funext fun z ↦ (slope_def_field h z₁ z).symm]
        exact hasDerivAt_iff_tendsto_slope.mp (hh z₁ hz₁).differentiableAt.hasDerivAt
      have hdg : Tendsto (fun z ↦ (g z - g z₁) / (z - z₁)) (𝓝[≠] z₁) (𝓝 (deriv g z₁)) := by
        rw [show (fun z ↦ (g z - g z₁) / (z - z₁)) = slope g z₁ from
          funext fun z ↦ (slope_def_field g z₁ z).symm]
        exact hasDerivAt_iff_tendsto_slope.mp (hg z₁ hz₁).differentiableAt.hasDerivAt
      have hlim : Tendsto
          (fun z ↦ ‖(h z - h z₁) / (z - z₁)‖ - ‖(g z - g z₁) / (z - z₁)‖)
          (𝓝[≠] z₁) (𝓝 (‖deriv h z₁‖ - ‖deriv g z₁‖)) :=
        hdh.norm.sub hdg.norm
      have hev_pos : ∀ᶠ z in 𝓝[≠] z₁,
          0 < ‖(h z - h z₁) / (z - z₁)‖ - ‖(g z - g z₁) / (z - z₁)‖ :=
        hlim.eventually (Ioi_mem_nhds (sub_pos.mpr hsp'))
      have hev_mem : ∀ᶠ z in 𝓝[≠] z₁, z ∈ ball (0 : ℂ) 1 \ {z₁} := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz₁), self_mem_nhdsWithin]
          with z hz hzne
        exact ⟨hz, hzne⟩
      obtain ⟨z₀, hz₀_mem, hz₀_pos⟩ := (hev_mem.and hev_pos).exists
      have hzne : z₀ - z₁ ≠ 0 := sub_ne_zero.mpr hz₀_mem.2
      have hnorm_pos : 0 < ‖z₀ - z₁‖ := norm_pos_iff.mpr hzne
      have hmul : 0 < (‖(h z₀ - h z₁) / (z₀ - z₁)‖ - ‖(g z₀ - g z₁) / (z₀ - z₁)‖) * ‖z₀ - z₁‖ :=
        mul_pos hz₀_pos hnorm_pos
      have hF_eq : F z₀ =
          (‖(h z₀ - h z₁) / (z₀ - z₁)‖ - ‖(g z₀ - g z₁) / (z₀ - z₁)‖) * ‖z₀ - z₁‖ := by
        dsimp [F]
        rw [sub_mul, norm_div, norm_div, div_mul_cancel₀ _ hnorm_pos.ne',
          div_mul_cancel₀ _ hnorm_pos.ne']
      exact ⟨z₀, hz₀_mem, hF_eq ▸ hmul⟩
    obtain ⟨z₀, hz₀_mem, hz₀_pos⟩ := hF_near
    have hF_cont : ContinuousOn F (ball (0 : ℂ) 1 \ {z₁}) :=
      ((hh.continuousOn.sub continuousOn_const).norm.sub
        ((hg.continuousOn.sub continuousOn_const).norm)).mono Set.sdiff_subset
    have hconn := (isConnected_ball_sdiff_mem hz₁).isPreconnected.image F hF_cont
    have hF_neg_absurd : ∀ z ∈ ball (0 : ℂ) 1 \ {z₁}, 0 < F z := by
      intro z hz
      by_contra hle
      have hlt : F z < 0 := lt_of_le_of_ne (not_lt.mp hle) (hF_ne_zero z hz)
      have hsub := hconn.subset_or_subset isOpen_Ioi isOpen_Iio
        (disjoint_left.mpr fun _ hx hy ↦ not_lt.mpr hx.le hy)
        fun y hy ↦ by
          obtain ⟨w, hw, rfl⟩ := hy
          exact lt_or_gt_of_ne (hF_ne_zero w hw).symm
      rcases hsub with hpos | hneg
      · exact not_lt.mpr hlt.le (hpos ⟨z, hz, rfl⟩)
      · exact not_lt.mpr hz₀_pos.le (hneg ⟨z₀, hz₀_mem, rfl⟩)
    have hFz₂ : 0 < F z₂ := hF_neg_absurd z₂ ⟨hz₂, Ne.symm hne⟩
    dsimp [F] at hFz₂
    linarith
  · intro hlam μ hμ z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hdiff_eq : h z₂ - h z₁ = -μ * conj (g z₂ - g z₁) := by
      have : h z₁ + μ * conj (g z₁) = h z₂ + μ * conj (g z₂) := heq
      rw [map_sub]
      linear_combination -this
    have hnorm_eq : ‖h z₂ - h z₁‖ = ‖g z₂ - g z₁‖ := by
      calc
        ‖h z₂ - h z₁‖ = ‖-μ * conj (g z₂ - g z₁)‖ := by rw [hdiff_eq]
        _ = ‖μ‖ * ‖g z₂ - g z₁‖ := by rw [norm_mul, norm_neg, Complex.norm_conj]
        _ = ‖g z₂ - g z₁‖ := by rw [hμ, one_mul]
    by_cases hg0 : g z₂ - g z₁ = 0
    · have hh0 : h z₂ - h z₁ = 0 := norm_eq_zero.mp (hnorm_eq.trans (norm_eq_zero.mpr hg0))
      have heq1 : h z₂ + 1 * g z₂ = h z₁ + 1 * g z₁ := by
        rw [sub_eq_zero.mp hh0, sub_eq_zero.mp hg0]
      exact hne (hlam 1 norm_one.le hz₁ hz₂ heq1.symm)
    · let lam : ℂ := -(h z₂ - h z₁) / (g z₂ - g z₁)
      have hlam_norm : ‖lam‖ = 1 := by
        dsimp [lam]
        rw [norm_div, norm_neg, hnorm_eq, div_self (norm_ne_zero_iff.mpr hg0)]
      have heq_lam : h z₂ + lam * g z₂ = h z₁ + lam * g z₁ := by
        have hzero : (h z₂ - h z₁) + lam * (g z₂ - g z₁) = 0 := by
          dsimp [lam]
          field_simp [hg0]
          ring
        have hsub : (h z₂ + lam * g z₂) - (h z₁ + lam * g z₁) = 0 := by
          rw [← hzero]
          ring
        exact sub_eq_zero.mp hsub
      exact hne (hlam lam hlam_norm.le hz₁ hz₂ heq_lam.symm)

/-- **Hernández–Martín Theorem 3.1 (unit circle equivalence):** `h + μ * \overline{g}` is
univalent for all `‖μ‖ = 1` if and only if `h + lam * g` is univalent for all `‖lam‖ = 1`. -/
theorem isStableHarmonicUnivalent_add_conj_iff_forall_sphere {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    (∀ μ : ℂ, ‖μ‖ = 1 → Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1)) ↔
      (∀ lam : ℂ, ‖lam‖ = 1 → Set.InjOn (fun z ↦ h z + lam * g z) (ball (0 : ℂ) 1)) := by
  constructor
  · intro hμ lam hlam
    exact (isStableHarmonicUnivalent_add_conj_iff_forall_ball hh hg hsp).mp hμ lam hlam.le
  · intro hlam μ hμ z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have hdiff_eq : h z₂ - h z₁ = -μ * conj (g z₂ - g z₁) := by
      have : h z₁ + μ * conj (g z₁) = h z₂ + μ * conj (g z₂) := heq
      rw [map_sub]
      linear_combination -this
    have hnorm_eq : ‖h z₂ - h z₁‖ = ‖g z₂ - g z₁‖ := by
      calc
        ‖h z₂ - h z₁‖ = ‖-μ * conj (g z₂ - g z₁)‖ := by rw [hdiff_eq]
        _ = ‖μ‖ * ‖g z₂ - g z₁‖ := by rw [norm_mul, norm_neg, Complex.norm_conj]
        _ = ‖g z₂ - g z₁‖ := by rw [hμ, one_mul]
    by_cases hg0 : g z₂ - g z₁ = 0
    · have hh0 : h z₂ - h z₁ = 0 := norm_eq_zero.mp (hnorm_eq.trans (norm_eq_zero.mpr hg0))
      exact hne (hlam 1 norm_one hz₁ hz₂ (by
        dsimp only
        rw [one_mul, one_mul, sub_eq_zero.mp hh0, sub_eq_zero.mp hg0]))
    · let lam : ℂ := -(h z₂ - h z₁) / (g z₂ - g z₁)
      have hlam_norm : ‖lam‖ = 1 := by
        dsimp [lam]; rw [norm_div, norm_neg, hnorm_eq, div_self (norm_ne_zero_iff.mpr hg0)]
      have heq_lam : h z₂ + lam * g z₂ = h z₁ + lam * g z₁ := by
        have hzero : (h z₂ - h z₁) + lam * (g z₂ - g z₁) = 0 := by
          dsimp [lam]; field_simp [hg0]; ring
        exact sub_eq_zero.mp (by rw [← hzero]; ring)
      exact hne (hlam lam hlam_norm hz₁ hz₂ heq_lam.symm)

/-- For `IsStableHarmonicUnivalent f` with decomposition `f = h + \overline{g}` (`g 0 = 0`) and
any `lam : ℂ` with `‖lam‖ ≤ 1`, the analytic combination `z ↦ h z + lam * g z` belongs to
`Complex.IsSchlicht`. -/
theorem IsStableHarmonicUnivalent.isSchlicht_add_smul {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    IsSchlicht (fun z ↦ h z + lam * g z) := by
  obtain ⟨hh0, dh0, dg0, hsp, hμ⟩ := hf.unpack_of_add_conj hh hg hg0 hfg
  have hinj := (isStableHarmonicUnivalent_add_conj_iff_forall_ball hh hg hsp).mp hμ lam hlam
  rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn, isNormalizedAnalytic_iff]
  refine ⟨⟨(hh.add (analyticOnNhd_const.mul hg)).differentiableOn, ?_, ?_⟩, hinj⟩
  · simp [hh0, hg0]
  · have hderiv : deriv (fun z ↦ h z + lam * g z) 0 = deriv h 0 + lam * deriv g 0 := by
      have hh' := (hh 0 (mem_ball_self one_pos)).differentiableAt
      have hg' := (hg 0 (mem_ball_self one_pos)).differentiableAt
      exact (hh'.hasDerivAt.add (hg'.hasDerivAt.const_mul lam)).deriv
    rw [hderiv, dh0, dg0, mul_zero, add_zero]

/-- For `IsStableHarmonicUnivalent f` with canonical decomposition `f = h + \overline{g}`, the
analytic part `h` is in `Complex.IsSchlicht`. -/
theorem IsStableHarmonicUnivalent.isSchlicht_left {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    IsSchlicht h := by
  simpa using hf.isSchlicht_add_smul hh hg hg0 hfg (lam := 0) (by norm_num)

end StableUnivalent

/-! ### Stable harmonic convex mappings and Hernández–Martín Theorem 5.1 -/

section StableConvex

/-- A normalized harmonic map `f : ℂ → ℂ` is *stable harmonic convex (SHC)* on
`Metric.ball (0 : ℂ) 1` if it is sense-preserving on `Metric.ball 0 1` and for every unit-modulus
`μ : ℂ` (`‖μ‖ = 1`), `z ↦ h z + μ * \overline{g z}` is injective on `Metric.ball 0 1` with
`ℝ`-convex image. -/
def IsStableHarmonicConvex (f : ℂ → ℂ) : Prop :=
  ∃ h g : ℂ → ℂ,
    AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
    h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
    Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
    IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
    ∀ μ : ℂ, ‖μ‖ = 1 →
      Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) ∧
      Convex ℝ ((fun z ↦ h z + μ * conj (g z)) '' ball (0 : ℂ) 1)

/-- Definitional formula for `Complex.IsStableHarmonicConvex`. -/
theorem isStableHarmonicConvex_def (f : ℂ → ℂ) :
    IsStableHarmonicConvex f ↔
      ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        ∀ μ : ℂ, ‖μ‖ = 1 →
          Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) ∧
          Convex ℝ ((fun z ↦ h z + μ * conj (g z)) '' ball (0 : ℂ) 1) := Iff.rfl

/-- Characterization of `Complex.IsStableHarmonicConvex`. -/
@[simp, grind =]
lemma isStableHarmonicConvex_iff {f : ℂ → ℂ} :
    IsStableHarmonicConvex f ↔
      ∃ h g : ℂ → ℂ,
        AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
        h 0 = 0 ∧ deriv h 0 = 1 ∧ g 0 = 0 ∧ deriv g 0 = 0 ∧
        Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
        IsSensePreservingOn f (ball (0 : ℂ) 1) ∧
        ∀ μ : ℂ, ‖μ‖ = 1 →
          Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) ∧
          Convex ℝ ((fun z ↦ h z + μ * conj (g z)) '' ball (0 : ℂ) 1) := Iff.rfl

/-- Every `IsStableHarmonicConvex` map is `IsStableHarmonicUnivalent`. -/
theorem IsStableHarmonicConvex.isStableHarmonicUnivalent {f : ℂ → ℂ}
    (hf : IsStableHarmonicConvex f) : IsStableHarmonicUnivalent f := by
  obtain ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, hsp, hμ⟩ := hf
  exact ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, hsp, fun μ hμ_norm ↦ (hμ μ hμ_norm).1⟩

/-- Every `IsStableHarmonicConvex` map has `ℝ`-convex image `f '' Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicConvex.convex_image {f : ℂ → ℂ} (hf : IsStableHarmonicConvex f) :
    Convex ℝ (f '' ball (0 : ℂ) 1) := by
  obtain ⟨h, g, _, _, _, _, _, _, hfg, _, hμ⟩ := hf
  have hconv := (hμ 1 norm_one).2
  have himg : f '' ball (0 : ℂ) 1 = (fun z ↦ h z + 1 * conj (g z)) '' ball (0 : ℂ) 1 :=
    Set.image_congr fun z hz ↦ by simp [hfg hz]
  rwa [himg]

/-- Congruence of `Complex.IsStableHarmonicConvex` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicConvex.congr {f₁ f₂ : ℂ → ℂ} (hf : IsStableHarmonicConvex f₁)
    (heq : Set.EqOn f₁ f₂ (ball (0 : ℂ) 1)) : IsStableHarmonicConvex f₂ := by
  have hshu := hf.isStableHarmonicUnivalent
  obtain ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, hsp, hμ⟩ := hf
  have hsp₂ : IsSensePreservingOn f₂ (ball (0 : ℂ) 1) :=
    (hshu.congr heq).isSensePreservingOn
  exact ⟨h, g, hh, hg, h0, dh, g0, dg, fun z hz ↦ (heq hz).symm.trans (hfg hz), hsp₂, hμ⟩

/-- Transferring `IsStableHarmonicConvex` properties to any canonical decomposition
`f = h + \overline{g}` with `g 0 = 0`. -/
theorem IsStableHarmonicConvex.unpack_of_add_conj {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicConvex f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    h 0 = 0 ∧ deriv h 0 = 1 ∧ deriv g 0 = 0 ∧
      IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1) ∧
      ∀ μ : ℂ, ‖μ‖ = 1 →
        Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) ∧
        Convex ℝ ((fun z ↦ h z + μ * conj (g z)) '' ball (0 : ℂ) 1) := by
  obtain ⟨hh0, dh0, dg0, hsp, hμ_inj⟩ :=
    hf.isStableHarmonicUnivalent.unpack_of_add_conj hh hg hg0 hfg
  obtain ⟨h₀, g₀, hh₀_an, hg₀_an, _, _, g₀0, _, hfg₀, _, hμ₀⟩ := hf
  have heq : Set.EqOn (fun z ↦ h z + conj (g z)) (fun z ↦ h₀ z + conj (g₀ z)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hfg hz).symm.trans (hfg₀ hz)
  obtain ⟨eh, eg⟩ := eqOn_of_add_conj_eqOn_ball one_pos hh hg hh₀_an hg₀_an
    (hg0.trans g₀0.symm) heq
  refine ⟨hh0, dh0, dg0, hsp, fun μ hμ ↦ ⟨hμ_inj μ hμ, ?_⟩⟩
  have himg : (fun z ↦ h z + μ * conj (g z)) '' ball (0 : ℂ) 1 =
      (fun z ↦ h₀ z + μ * conj (g₀ z)) '' ball (0 : ℂ) 1 :=
    Set.image_congr fun z hz ↦ by simp [eh hz, eg hz]
  rw [himg]
  exact (hμ₀ μ hμ).2

/-- **Hernández–Martín Theorem 5.1 (unit circle equivalence):** for normalized analytic `h, g` on
`Metric.ball (0 : ℂ) 1` (`h 0 = 0`, `deriv h 0 = 1`, `g 0 = 0`, `deriv g 0 = 0`) with
`h + \overline{g}` sense-preserving on `Metric.ball 0 1`, every `h + μ * \overline{g}` (`‖μ‖ = 1`)
is univalent with convex image if and only if every `h + lam * g` (`‖lam‖ = 1`) belongs to
`Complex.IsConvexAnalytic`. -/
theorem isStableHarmonicConvex_add_conj_iff_forall_sphere {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hh0 : h 0 = 0) (dh0 : deriv h 0 = 1) (hg0 : g 0 = 0) (dg0 : deriv g 0 = 0)
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    (∀ μ : ℂ, ‖μ‖ = 1 →
        Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) ∧
        Convex ℝ ((fun z ↦ h z + μ * conj (g z)) '' ball (0 : ℂ) 1)) ↔
      (∀ lam : ℂ, ‖lam‖ = 1 → IsConvexAnalytic (fun z ↦ h z + lam * g z)) := by
  have hsp_conj : ∀ c : ℂ, ‖c‖ = 1 →
      IsSensePreservingOn (fun z ↦ h z + conj (c * g z)) (ball (0 : ℂ) 1) := by
    intro c hc
    rw [isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh z hz).differentiableAt)
      (fun z hz ↦ ((analyticOnNhd_const.mul hg) z hz).differentiableAt)]
    have hsp' := (isSensePreservingOn_add_conj_iff
      (fun z hz ↦ (hh z hz).differentiableAt)
      (fun z hz ↦ (hg z hz).differentiableAt)).mp hsp
    intro z hz
    rw [deriv_const_mul _ (hg z hz).differentiableAt, norm_mul, hc, one_mul]
    exact hsp' z hz
  constructor
  · intro hμ lam hlam
    have hsch : IsSchlicht (fun z ↦ h z + lam * g z) := by
      have hinj := (isStableHarmonicUnivalent_add_conj_iff_forall_sphere hh hg hsp).mp
        (fun μ hμ_norm ↦ (hμ μ hμ_norm).1) lam hlam
      rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn, isNormalizedAnalytic_iff]
      refine ⟨⟨(hh.add (analyticOnNhd_const.mul hg)).differentiableOn, ?_, ?_⟩, hinj⟩
      · simp [hh0, hg0]
      · have hd := ((hh 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt.fun_add
          ((hg 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt.const_mul lam)).deriv
        simpa [dh0, dg0] using hd
    rw [hsch.isConvexAnalytic_iff_convex_image, convex_iff_forall_sphere_isConvexInDirection]
    intro u hu
    let μ : ℂ := -(u ^ 2 * conj lam)
    have hμ_norm : ‖μ‖ = 1 := by
      dsimp [μ]
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_conj, hu, hlam, one_pow, one_mul]
    let g₁ : ℂ → ℂ := fun z ↦ conj μ * g z
    have hg₁ : AnalyticOnNhd ℂ g₁ (ball (0 : ℂ) 1) := analyticOnNhd_const.mul hg
    have hsp₁ : IsSensePreservingOn (fun z ↦ h z + conj (g₁ z)) (ball (0 : ℂ) 1) :=
      hsp_conj (conj μ) (by simpa [Complex.norm_conj] using hμ_norm)
    have hf₁_eq : (fun z ↦ h z + conj (g₁ z)) = fun z ↦ h z + μ * conj (g z) := by
      ext z; dsimp [g₁]; rw [map_mul, Complex.conj_conj]
    have hΦ_eq : (fun z ↦ h z - u ^ 2 * g₁ z) = fun z ↦ h z + lam * g z := by
      ext z
      dsimp [g₁, μ]
      have hu_sq : u * conj u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
      have hu2 : u ^ 2 * (conj u) ^ 2 = 1 := by
        calc u ^ 2 * (conj u) ^ 2 = (u * conj u) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [hu_sq]
          _ = 1 := one_pow 2
      rw [map_neg, map_mul, Complex.conj_conj, map_pow]
      calc h z - u ^ 2 * (-(conj u ^ 2 * lam) * g z)
          = h z + (u ^ 2 * conj u ^ 2) * lam * g z := by ring
        _ = h z + lam * g z := by rw [hu2, one_mul]
    have hpair := hμ μ hμ_norm
    have hshear := (shearTheorem hu hh hg₁ hsp₁).mp
      ⟨by simpa [hf₁_eq] using hpair.1,
        (convex_iff_forall_sphere_isConvexInDirection.mp
          (by simpa [hf₁_eq] using hpair.2)) u hu⟩
    simpa [hΦ_eq] using hshear.2
  · intro hlam μ hμ
    have hinj : Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) :=
      (isStableHarmonicUnivalent_add_conj_iff_forall_sphere hh hg hsp).mpr
        (fun lam hlam_norm ↦ (hlam lam hlam_norm).isSchlicht.injOn) μ hμ
    refine ⟨hinj, ?_⟩
    rw [convex_iff_forall_sphere_isConvexInDirection]
    intro u hu
    let g₁ : ℂ → ℂ := fun z ↦ conj μ * g z
    have hg₁ : AnalyticOnNhd ℂ g₁ (ball (0 : ℂ) 1) := analyticOnNhd_const.mul hg
    have hsp₁ : IsSensePreservingOn (fun z ↦ h z + conj (g₁ z)) (ball (0 : ℂ) 1) :=
      hsp_conj (conj μ) (by simpa [Complex.norm_conj] using hμ)
    let lam : ℂ := -(u ^ 2 * conj μ)
    have hlam_norm : ‖lam‖ = 1 := by
      dsimp [lam]
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_conj, hu, hμ, one_pow, one_mul]
    have hf₁_eq : (fun z ↦ h z + conj (g₁ z)) = fun z ↦ h z + μ * conj (g z) := by
      ext z; dsimp [g₁]; rw [map_mul, Complex.conj_conj]
    have hΦ_eq : (fun z ↦ h z - u ^ 2 * g₁ z) = fun z ↦ h z + lam * g z := by
      ext z; dsimp [g₁, lam]; ring
    have hconv_lam := hlam lam hlam_norm
    have hshear := (shearTheorem hu hh hg₁ hsp₁).mpr
      ⟨by simpa [hΦ_eq] using hconv_lam.isSchlicht.injOn,
        (convex_iff_forall_sphere_isConvexInDirection.mp
          (by simpa [hΦ_eq] using hconv_lam.convex_image_ball)) u hu⟩
    simpa [hf₁_eq] using hshear.2

private lemma re_one_add_mul_deriv_div_pos_ball_of_sphere {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    (hlam : ∀ lam : ℂ, ‖lam‖ = 1 → IsConvexAnalytic (fun z ↦ h z + lam * g z))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {lam : ℂ} (hlam_le : ‖lam‖ ≤ 1) :
    0 < (1 + z * deriv (deriv (fun w ↦ h w + lam * g w)) z /
      deriv (fun w ↦ h w + lam * g w) z).re := by
  have hsp' : ‖deriv g z‖ < ‖deriv h z‖ :=
    (isSensePreservingOn_add_conj_iff
      (fun w hw ↦ (hh w hw).differentiableAt)
      (fun w hw ↦ (hg w hw).differentiableAt)).mp hsp z hz
  have hden_ne : ∀ μ ∈ closedBall (0 : ℂ) 1, deriv h z + μ * deriv g z ≠ 0 := fun μ hμ h0 ↦ by
    have hle : ‖μ * deriv g z‖ ≤ ‖deriv g z‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hμ)
    have hnorm : ‖deriv h z‖ = ‖μ * deriv g z‖ := by
      have : deriv h z = -(μ * deriv g z) := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg]
    linarith
  let φ : ℂ → ℂ := fun μ ↦ 1 + z * (deriv (deriv h) z + μ * deriv (deriv g) z) /
    (deriv h z + μ * deriv g z)
  have hderiv_eq : ∀ μ : ℂ, deriv (fun w ↦ h w + μ * g w) z = deriv h z + μ * deriv g z := fun μ ↦
    (((hh z hz).differentiableAt.hasDerivAt).add
      (((hg z hz).differentiableAt.hasDerivAt).const_mul μ)).deriv
  have hderiv2_eq : ∀ μ : ℂ,
      deriv (deriv (fun w ↦ h w + μ * g w)) z =
        deriv (deriv h) z + μ * deriv (deriv g) z := fun μ ↦ by
    have hev : deriv (fun w ↦ h w + μ * g w) =ᶠ[𝓝 z] fun w ↦ deriv h w + μ * deriv g w :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun w hw ↦
          (((hh w hw).differentiableAt.hasDerivAt).add
            (((hg w hw).differentiableAt.hasDerivAt).const_mul μ)).deriv⟩
    rw [hev.deriv_eq]
    exact (((hh.deriv z hz).differentiableAt.hasDerivAt).add
      (((hg.deriv z hz).differentiableAt.hasDerivAt).const_mul μ)).deriv
  have hφ_pos_sphere : ∀ μ ∈ sphere (0 : ℂ) 1, 0 < (φ μ).re := fun μ hμ ↦ by
    have hconv := (isConvexAnalytic_iff.mp (hlam μ (mem_sphere_zero_iff_norm.mp hμ))).2.2 z hz
    simpa [φ, hderiv_eq μ, hderiv2_eq μ] using hconv
  have hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) 1) := by
    refine continuousOn_const.add (ContinuousOn.div ?_ ?_ hden_ne)
    · exact continuousOn_const.mul (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
    · exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  have hre_cont : ContinuousOn (fun μ ↦ (φ μ).re) (sphere (0 : ℂ) 1) :=
    Complex.continuous_re.comp_continuousOn (hφ_cont.mono sphere_subset_closedBall)
  obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩ hre_cont
  set m : ℝ := (φ μ₀).re
  have hm_pos : 0 < m := hφ_pos_sphere μ₀ hμ₀_mem
  let F : ℂ → ℂ := fun μ ↦ Complex.exp (-φ μ)
  have hF_diff : DiffContOnCl ℂ F (ball (0 : ℂ) 1) := by
    have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := by
      refine (differentiableOn_const _).add (DifferentiableOn.div ?_ ?_ fun μ hμ ↦
        hden_ne μ (ball_subset_closedBall hμ))
      · exact (differentiableOn_const _).mul
          ((differentiableOn_const _).add (differentiableOn_id.mul (differentiableOn_const _)))
      · exact (differentiableOn_const _).add (differentiableOn_id.mul (differentiableOn_const _))
    refine ⟨hφ_diff.neg.cexp, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact Complex.continuous_exp.comp_continuousOn hφ_cont.neg
  have hF_fr : ∀ μ ∈ frontier (ball (0 : ℂ) 1), ‖F μ‖ ≤ Real.exp (-m) := fun μ hμ ↦ by
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hμ
    have hle : m ≤ (φ μ).re := hμ₀_min hμ
    dsimp [F]
    rw [Complex.norm_exp, neg_re]
    exact Real.exp_le_exp.mpr (neg_le_neg hle)
  have hF_bd := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF_diff hF_fr
    (by rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_zero_iff.mpr hlam_le)
  dsimp [F] at hF_bd
  rw [Complex.norm_exp, neg_re, Real.exp_le_exp, neg_le_neg_iff] at hF_bd
  have hpos : 0 < (φ lam).re := hm_pos.trans_le hF_bd
  simpa [φ, hderiv_eq lam, hderiv2_eq lam] using hpos

/-- **Hernández–Martín Theorem 5.1 (closed unit disc equivalence):** under the hypotheses of
`isStableHarmonicConvex_add_conj_iff_forall_sphere`, stability of convexity for
`h + μ * \overline{g}` (`‖μ‖ = 1`) is equivalent to `IsConvexAnalytic (h + lam * g)` for all
`‖lam‖ ≤ 1`. -/
theorem isStableHarmonicConvex_add_conj_iff_forall_ball {h g : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1)) (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hh0 : h 0 = 0) (dh0 : deriv h 0 = 1) (hg0 : g 0 = 0) (dg0 : deriv g 0 = 0)
    (hsp : IsSensePreservingOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    (∀ μ : ℂ, ‖μ‖ = 1 →
        Set.InjOn (fun z ↦ h z + μ * conj (g z)) (ball (0 : ℂ) 1) ∧
        Convex ℝ ((fun z ↦ h z + μ * conj (g z)) '' ball (0 : ℂ) 1)) ↔
      (∀ lam : ℂ, ‖lam‖ ≤ 1 → IsConvexAnalytic (fun z ↦ h z + lam * g z)) := by
  rw [isStableHarmonicConvex_add_conj_iff_forall_sphere hh hg hh0 dh0 hg0 dg0 hsp]
  constructor
  · intro hlam lam hlam_le
    have hinj := (isStableHarmonicUnivalent_add_conj_iff_forall_ball hh hg hsp).mp
      ((isStableHarmonicUnivalent_add_conj_iff_forall_sphere hh hg hsp).mpr
        (fun μ hμ ↦ (hlam μ hμ).isSchlicht.injOn)) lam hlam_le
    have hdiff : DifferentiableOn ℂ (fun z ↦ h z + lam * g z) (ball (0 : ℂ) 1) :=
      (hh.add (analyticOnNhd_const.mul hg)).differentiableOn
    have hsch : IsSchlicht (fun z ↦ h z + lam * g z) := by
      rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn, isNormalizedAnalytic_iff]
      refine ⟨⟨hdiff, by simp [hh0, hg0], ?_⟩, hinj⟩
      have hd := ((hh 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt.fun_add
        ((hg 0 (mem_ball_self one_pos)).differentiableAt.hasDerivAt.const_mul lam)).deriv
      simpa [dh0, dg0] using hd
    rw [hsch.isConvexAnalytic_iff_convex_image]
    exact convex_image_ball_of_re_one_add_mul_deriv_div_pos hdiff hinj
      fun z hz ↦ re_one_add_mul_deriv_div_pos_ball_of_sphere hh hg hsp hlam hz hlam_le
  · exact fun h lam hlam ↦ h lam hlam.le

/-- For `IsStableHarmonicConvex f` with decomposition `f = h + \overline{g}` (`g 0 = 0`) and any
`lam : ℂ` with `‖lam‖ ≤ 1`, `z ↦ h z + lam * g z` belongs to `Complex.IsConvexAnalytic`. -/
theorem IsStableHarmonicConvex.isConvexAnalytic_add_smul {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicConvex f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1))
    {lam : ℂ} (hlam : ‖lam‖ ≤ 1) :
    IsConvexAnalytic (fun z ↦ h z + lam * g z) := by
  obtain ⟨hh0, dh0, dg0, hsp, hμ⟩ := hf.unpack_of_add_conj hh hg hg0 hfg
  exact (isStableHarmonicConvex_add_conj_iff_forall_ball hh hg hh0 dh0 hg0 dg0 hsp).mp hμ lam hlam

/-- For `IsStableHarmonicConvex f` with canonical decomposition `f = h + \overline{g}`, `h` belongs
to `Complex.IsConvexAnalytic`. -/
theorem IsStableHarmonicConvex.isConvexAnalytic_left {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicConvex f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) :
    IsConvexAnalytic h := by
  simpa using hf.isConvexAnalytic_add_smul hh hg hg0 hfg (lam := 0) (by norm_num)

end StableConvex

/-! ### Hernández–Martín Propositions 8.2 and 8.3 (Coefficient, Growth, and Covering Bounds) -/

section CoefficientGrowthCovering

private lemma exists_unit_norm_add_mul_eq_norm_add_norm (a b : ℂ) :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ ‖a + lam * b‖ = ‖a‖ + ‖b‖ := by
  by_cases ha : a = 0
  · exact ⟨1, norm_one, by simp [ha]⟩
  · by_cases hb : b = 0
    · exact ⟨1, norm_one, by simp [hb]⟩
    · refine ⟨(a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b), ?_, ?_⟩
      · have h1 : ‖a / (‖a‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr ha)]
        have h2 : ‖(‖b‖ : ℂ) / b‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hb)]
        rw [norm_mul, h1, h2, mul_one]
      · have ha0 : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
        have heq : a + ((a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) / b)) * b =
            ((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ) * a := by
          push_cast
          field_simp [ha0, hb]
        rw [heq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖b‖ / ‖a‖)]
        have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
        field_simp [hna]

/-- **Hernández–Martín Proposition 8.2 (coefficient sum bound):** for any stable harmonic convex
map `f = h + \overline{g}` (`g 0 = 0`), the Taylor coefficients satisfy
`‖h^{(n)}(0) / n!‖ + ‖g^{(n)}(0) / n!‖ ≤ 1` for all `n : ℕ`. -/
theorem IsStableHarmonicConvex.taylorCoeff_norm_add_norm_le_one {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicConvex f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) (n : ℕ) :
    ‖iteratedDeriv n h 0 / (n.factorial : ℂ)‖ +
        ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤ 1 := by
  obtain ⟨lam, hlam, hnorm⟩ :=
    exists_unit_norm_add_mul_eq_norm_add_norm
      (iteratedDeriv n h 0 / (n.factorial : ℂ)) (iteratedDeriv n g 0 / (n.factorial : ℂ))
  have hconv := hf.isConvexAnalytic_add_smul hh hg hg0 hfg hlam.le
  have hbd := hconv.norm_iteratedDeriv_zero_div_factorial_le_one n
  have hlin : iteratedDeriv n (fun z ↦ h z + lam * g z) 0 =
      iteratedDeriv n h 0 + lam * iteratedDeriv n g 0 := by
    have hadd : (fun z ↦ h z + lam * g z) = h + (fun z ↦ lam * g z) := rfl
    rw [hadd, iteratedDeriv_add (hh 0 (mem_ball_self one_pos)).contDiffAt
      ((analyticOnNhd_const.mul hg) 0 (mem_ball_self one_pos)).contDiffAt,
      iteratedDeriv_const_mul_field]
  have hdiv : iteratedDeriv n (fun z ↦ h z + lam * g z) 0 / (n.factorial : ℂ) =
      iteratedDeriv n h 0 / (n.factorial : ℂ) +
        lam * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
    rw [hlin]; ring
  rw [hdiv, hnorm] at hbd
  exact hbd

/-- **Hernández–Martín Proposition 8.2 (full coefficient chain):** for any stable harmonic convex
map `f = h + \overline{g}` (`g 0 = 0`), setting `a_n = h^{(n)}(0) / n!` and
`b_n = g^{(n)}(0) / n!`, we have
`|‖a_n‖ - ‖b_n‖| ≤ max ‖a_n‖ ‖b_n‖ ≤ ‖a_n‖ + ‖b_n‖ ≤ 1`. -/
theorem IsStableHarmonicConvex.coeff_bounds {f h g : ℂ → ℂ}
    (hf : IsStableHarmonicConvex f) (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0)
    (hfg : Set.EqOn f (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) 1)) (n : ℕ) :
    let a := iteratedDeriv n h 0 / (n.factorial : ℂ)
    let b := iteratedDeriv n g 0 / (n.factorial : ℂ)
    |‖a‖ - ‖b‖| ≤ max ‖a‖ ‖b‖ ∧ max ‖a‖ ‖b‖ ≤ ‖a‖ + ‖b‖ ∧ ‖a‖ + ‖b‖ ≤ 1 := by
  intro a b
  have hsum := hf.taylorCoeff_norm_add_norm_le_one hh hg hg0 hfg n
  refine ⟨?_, ?_, hsum⟩
  · rw [abs_sub_le_iff]
    constructor <;> linarith [norm_nonneg a, norm_nonneg b, le_max_left ‖a‖ ‖b‖,
      le_max_right ‖a‖ ‖b‖]
  · exact max_le (le_add_of_nonneg_right (norm_nonneg b)) (le_add_of_nonneg_left (norm_nonneg a))

/-- **Hernández–Martín Proposition 8.3(i) (growth and distortion):** for any stable harmonic
univalent map `f`, `‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicUnivalent.norm_bounds {f : ℂ → ℂ} (hf : IsStableHarmonicUnivalent f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 := by
  have hunpack : ∀ {h g : ℂ → ℂ}, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) → g 0 = 0 →
      Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) →
      IsSensePreservingOn (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) :=
    fun hh hg hg0 hfg ↦ (hf.unpack_of_add_conj hh hg hg0 hfg).2.2.2.1
  obtain ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, hsp, hμ⟩ := hf
  have hsh : IsStableHarmonicUnivalent (fun w ↦ h w + conj (g w)) :=
    ⟨h, g, hh, hg, h0, dh, g0, dg, fun _ _ ↦ rfl, hunpack hh hg g0 hfg, hμ⟩
  by_cases hgz : g z = 0
  · have hsch := hsh.isSchlicht_left hh hg g0 (fun _ _ ↦ rfl)
    simpa [hfg hz, hgz] using norm_bounds_of_isSchlicht hsch hz
  · let lam : ℂ := conj (g z) / g z
    have hlam : ‖lam‖ = 1 := by
      dsimp [lam]; rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hgz)]
    have hsch := hsh.isSchlicht_add_smul hh hg g0 (fun _ _ ↦ rfl) hlam.le
    have hval : (fun w ↦ h w + lam * g w) z = f z := by
      rw [hfg hz]
      dsimp [lam]
      field_simp [hgz]
    simpa only [hval] using norm_bounds_of_isSchlicht hsch hz

/-- **Hernández–Martín Proposition 8.3(i) (quarter-disc covering):** every stable harmonic
univalent map contains `Metric.ball (0 : ℂ) (1 / 4)` in its image `f '' Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicUnivalent.ball_quarter_subset_image {f : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) :
    ball (0 : ℂ) (1 / 4) ⊆ f '' ball (0 : ℂ) 1 := by
  have hcont : ContinuousOn f (ball (0 : ℂ) 1) := hf.harmonicOnNhd.continuousOn
  have hinj : Set.InjOn f (ball (0 : ℂ) 1) := hf.injOn
  have hf0 : f 0 = 0 := hf.isNormalizedHarmonic.map_zero
  intro w hw
  rw [mem_ball_zero_iff] at hw
  have hlim : Tendsto (fun r : ℝ ↦ r / (1 + r) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 4)) := by
    have hnum : Tendsto (fun r : ℝ ↦ r) (𝓝[<] (1 : ℝ)) (𝓝 1) := continuousAt_id.continuousWithinAt
    have hden : Tendsto (fun r : ℝ ↦ (1 + r) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 ((1 + 1) ^ 2)) :=
      ((continuous_const.add continuous_id).pow 2).continuousAt.continuousWithinAt
    simpa [Pi.div_def, show (1 : ℝ) / (1 + 1) ^ 2 = 1 / 4 by norm_num] using
      hnum.div hden (by norm_num)
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧ ‖w‖ < r / (1 + r) ^ 2 :=
    Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one) (hlim.eventually (Ioi_mem_nhds hw))
  obtain ⟨r, ⟨hr0, hr1⟩, hwr⟩ := hev.exists
  have hball_sub := ball_subset_image_ball_of_continuousOn_of_injOn (E := ℂ) hr0
    (hcont.mono (closedBall_subset_ball hr1)) (hinj.mono (ball_subset_ball hr1.le))
    (fun z hz ↦ by
      have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 (sphere_subset_closedBall hz)
      have hz_norm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      simpa [hf0, hz_norm] using (hf.norm_bounds hz_ball).1)
  rw [hf0] at hball_sub
  exact image_mono (ball_subset_ball hr1.le) (hball_sub (mem_ball_zero_iff.mpr hwr))

/-- **Hernández–Martín Proposition 8.3(i) (Koebe radius):** the Koebe radius of the image of any
stable harmonic univalent map is at least `1 / 4`. -/
theorem IsStableHarmonicUnivalent.quarter_le_koebeRadius {f : ℂ → ℂ}
    (hf : IsStableHarmonicUnivalent f) :
    (1 / 4 : ℝ) ≤ koebeRadius (f '' ball (0 : ℂ) 1) := by
  have hne : f '' ball (0 : ℂ) 1 ≠ Set.univ :=
    ne_univ_image_ball_of_harmonicOnNhd_injOn hf.harmonicOnNhd hf.injOn
  have hcompl : (f '' ball (0 : ℂ) 1)ᶜ.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty, Ne, Set.compl_empty_iff]
    exact hne
  exact le_koebeRadius_of_ball_subset hcompl hf.ball_quarter_subset_image

/-- **Hernández–Martín Proposition 8.3(ii) (growth and distortion):** for any stable harmonic
convex map `f`, `‖z‖ / (1 + ‖z‖) ≤ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖)` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicConvex.norm_bounds {f : ℂ → ℂ} (hf : IsStableHarmonicConvex f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ / (1 + ‖z‖) ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have hunpack : ∀ {h g : ℂ → ℂ}, AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) →
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) → g 0 = 0 →
      Set.EqOn f (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) →
      IsSensePreservingOn (fun w ↦ h w + conj (g w)) (ball (0 : ℂ) 1) :=
    fun hh hg hg0 hfg ↦ (hf.unpack_of_add_conj hh hg hg0 hfg).2.2.2.1
  obtain ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, hsp, hμ⟩ := hf
  have hsc : IsStableHarmonicConvex (fun w ↦ h w + conj (g w)) :=
    ⟨h, g, hh, hg, h0, dh, g0, dg, fun _ _ ↦ rfl, hunpack hh hg g0 hfg, hμ⟩
  by_cases hgz : g z = 0
  · have hconv := hsc.isConvexAnalytic_left hh hg g0 (fun _ _ ↦ rfl)
    simpa [hfg hz, hgz] using hconv.norm_bounds hz
  · let lam : ℂ := conj (g z) / g z
    have hlam : ‖lam‖ = 1 := by
      dsimp [lam]; rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hgz)]
    have hconv := hsc.isConvexAnalytic_add_smul hh hg g0 (fun _ _ ↦ rfl) hlam.le
    have hval : (fun w ↦ h w + lam * g w) z = f z := by
      rw [hfg hz]; dsimp [lam]; field_simp [hgz]
    simpa only [hval] using hconv.norm_bounds hz

/-- **Hernández–Martín Proposition 8.3(ii) (half-disc covering):** every stable harmonic convex map
contains `Metric.ball (0 : ℂ) (1 / 2)` in its image `f '' Metric.ball (0 : ℂ) 1`. -/
theorem IsStableHarmonicConvex.ball_half_subset_image {f : ℂ → ℂ}
    (hf : IsStableHarmonicConvex f) :
    ball (0 : ℂ) (1 / 2) ⊆ f '' ball (0 : ℂ) 1 := by
  have hcont : ContinuousOn f (ball (0 : ℂ) 1) :=
    hf.isStableHarmonicUnivalent.harmonicOnNhd.continuousOn
  have hinj : Set.InjOn f (ball (0 : ℂ) 1) := hf.isStableHarmonicUnivalent.injOn
  have hf0 : f 0 = 0 := hf.isStableHarmonicUnivalent.isNormalizedHarmonic.map_zero
  intro w hw
  rw [mem_ball_zero_iff] at hw
  have hlim : Tendsto (fun r : ℝ ↦ r / (1 + r)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2)) := by
    have hnum : Tendsto (fun r : ℝ ↦ r) (𝓝[<] (1 : ℝ)) (𝓝 1) := continuousAt_id.continuousWithinAt
    have hden : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] (1 : ℝ)) (𝓝 (1 + 1)) :=
      (continuous_const.add continuous_id).continuousAt.continuousWithinAt
    simpa [Pi.div_def, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] using hnum.div hden (by norm_num)
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧ ‖w‖ < r / (1 + r) :=
    Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one) (hlim.eventually (Ioi_mem_nhds hw))
  obtain ⟨r, ⟨hr0, hr1⟩, hwr⟩ := hev.exists
  have hball_sub := ball_subset_image_ball_of_continuousOn_of_injOn (E := ℂ) hr0
    (hcont.mono (closedBall_subset_ball hr1)) (hinj.mono (ball_subset_ball hr1.le))
    (fun z hz ↦ by
      have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 (sphere_subset_closedBall hz)
      have hz_norm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
      simpa [hf0, hz_norm] using (hf.norm_bounds hz_ball).1)
  rw [hf0] at hball_sub
  exact image_mono (ball_subset_ball hr1.le) (hball_sub (mem_ball_zero_iff.mpr hwr))

/-- **Hernández–Martín Proposition 8.3(ii) (Koebe radius):** the Koebe radius of the image of any
stable harmonic convex map is at least `1 / 2`. -/
theorem IsStableHarmonicConvex.half_le_koebeRadius {f : ℂ → ℂ}
    (hf : IsStableHarmonicConvex f) :
    (1 / 2 : ℝ) ≤ koebeRadius (f '' ball (0 : ℂ) 1) := by
  have hne : f '' ball (0 : ℂ) 1 ≠ Set.univ :=
    ne_univ_image_ball_of_harmonicOnNhd_injOn hf.isStableHarmonicUnivalent.harmonicOnNhd
      hf.isStableHarmonicUnivalent.injOn
  have hcompl : (f '' ball (0 : ℂ) 1)ᶜ.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty, Ne, Set.compl_empty_iff]
    exact hne
  exact le_koebeRadius_of_ball_subset hcompl hf.ball_half_subset_image

end CoefficientGrowthCovering

/-! ### Sharpness examples and negative witnesses -/

section Witnesses

/-- Every analytic schlicht function `f : ℂ → ℂ` (`IsSchlicht f`) is stable harmonic univalent. -/
theorem isStableHarmonicUnivalent_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsStableHarmonicUnivalent f := by
  have hh : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := hf.differentiableOn.analyticOnNhd isOpen_ball
  have hsp : IsSensePreservingOn f (ball (0 : ℂ) 1) := by
    have hsp0 : IsSensePreservingOn (fun z ↦ f z + conj (0 : ℂ)) (ball (0 : ℂ) 1) := by
      rw [isSensePreservingOn_add_conj_iff
        (fun z hz ↦ (hh z hz).differentiableAt)
        (fun _ _ ↦ differentiableAt_const 0)]
      intro z hz
      simp only [deriv_const, norm_zero]
      have hbd := (norm_deriv_bounds_of_isSchlicht hf hz).1
      have hpos : 0 < (1 - ‖z‖) / (1 + ‖z‖) ^ 3 := by
        have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        positivity
      exact hpos.trans_le hbd
    intro z hz
    have hev : (fun w ↦ f w + conj (0 : ℂ)) =ᶠ[𝓝 z] f :=
      Filter.Eventually.of_forall fun w ↦ by simp
    simpa [isSensePreservingOn_iff, hev.planarWirtingerDeriv, hev.planarWirtingerDerivBar] using
      hsp0 z hz
  exact ⟨f, 0, hh, analyticOnNhd_const, hf.map_zero, hf.deriv_zero, rfl, deriv_const 0 0,
    fun _ _ ↦ by simp, hsp, fun _ _ ↦ by simpa using hf.injOn⟩

/-- Positive sharpness witness: `Complex.koebeFun` is stable harmonic univalent. -/
theorem isStableHarmonicUnivalent_koebeFun : IsStableHarmonicUnivalent koebeFun :=
  isStableHarmonicUnivalent_of_isSchlicht isSchlicht_koebeFun

/-- Every analytic convex function `f : ℂ → ℂ` (`IsConvexAnalytic f`) is stable harmonic convex. -/
theorem isStableHarmonicConvex_of_isConvexAnalytic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) :
    IsStableHarmonicConvex f := by
  have hshu := isStableHarmonicUnivalent_of_isSchlicht hf.isSchlicht
  obtain ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, hsp, hμ⟩ := hshu
  have hconv : Convex ℝ (f '' ball (0 : ℂ) 1) := hf.convex_image_ball
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) := analyticOnNhd_const
  obtain ⟨eh, _⟩ := eqOn_of_add_conj_eqOn_ball one_pos hh hg
    (hf.isSchlicht.differentiableOn.analyticOnNhd isOpen_ball) hzero
    (g0.trans rfl) (fun z hz ↦ by simpa using (hfg hz).symm)
  refine ⟨h, g, hh, hg, h0, dh, g0, dg, hfg, hsp, fun μ hμ_norm ↦ ⟨hμ μ hμ_norm, ?_⟩⟩
  have hfg_μ : (fun z ↦ h z + μ * conj (g z)) '' ball (0 : ℂ) 1 = f '' ball (0 : ℂ) 1 := by
    refine Set.image_congr fun z hz ↦ ?_
    have hz1 := hfg hz
    dsimp only at hz1
    rw [eh hz] at hz1 ⊢
    have hgz : conj (g z) = 0 := by
      have : f z + conj (g z) = f z := hz1.symm
      exact add_eq_left.mp this
    rw [hgz, mul_zero, add_zero]
  rwa [hfg_μ]

/-- Positive sharpness witness: `Complex.convexHalfPlaneFun` is stable harmonic convex. -/
theorem isStableHarmonicConvex_convexHalfPlaneFun :
    IsStableHarmonicConvex convexHalfPlaneFun :=
  isStableHarmonicConvex_of_isConvexAnalytic isConvexAnalytic_convexHalfPlaneFun

/-- Negative witness: constant functions are not stable harmonic univalent. -/
theorem not_isStableHarmonicUnivalent_const (c : ℂ) :
    ¬ IsStableHarmonicUnivalent (fun _ ↦ c) :=
  fun h ↦ not_isNormalizedHarmonic_const c h.isNormalizedHarmonic

/-- Negative witness: `Complex.koebeFun` is not stable harmonic convex. -/
theorem not_isStableHarmonicConvex_koebeFun : ¬ IsStableHarmonicConvex koebeFun := by
  intro hf
  have hconv : Convex ℝ (koebeFun '' ball (0 : ℂ) 1) := hf.convex_image
  exact not_isConvexAnalytic_koebeFun
    ((isSchlicht_koebeFun.isConvexAnalytic_iff_convex_image).mpr hconv)

end Witnesses

end Complex
