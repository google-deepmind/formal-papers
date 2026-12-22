module

public import PaperLib.Analysis.Complex.AlgebraicSchwarzFunction.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Slits, Simply Connected Slit Complements, and Global Algebraic Continuation

This module develops slits (proper continuous injective rays `[0, ∞) → ℂ`), proves that every slit
range is closed with dense complement, constructs a slit containing any finite set of branch points
while avoiding a prescribed basepoint with simply connected complement, and uses covering-space
lifting on the separable locus of a bivariate algebraic equation `Q(z, w) = 0` to establish global
single-valued analytic continuation on slit complements together with the coincidence principle.

## Main declarations

* `Complex.IsSlit`, `Complex.isSlit_def`, `Complex.slitRange`, `Complex.slitRange_def`,
  `Complex.mem_slitRange`: proper continuous injective rays `[0, ∞) → ℂ` and their ranges.
* `Complex.IsSlit.isClosed_slitRange`, `Complex.IsSlit.isOpen_compl_slitRange`,
  `Complex.IsSlit.dense_compl_slitRange`: closedness of a slit range and density of its open
  complement.
* `Complex.exists_isSlit_containing_finset`: for any finite set `F : Finset ℂ` and `z₀ ∉ F`, there
  exists a slit `γ` with `F ⊆ slitRange γ`, `z₀ ∉ slitRange γ`, and `IsSimplyConnected` open
  connected complement `(slitRange γ)ᶜ`.
* `Complex.exists_global_algebraic_branch_on_slit_compl`: global single-valued analytic continuation
  of a local algebraic branch of an irreducible bivariate polynomial `Q(z, w) = 0` to the simply
  connected complement of a slit passing through the leading-coefficient and discriminant zeros.
* `Complex.eqOn_of_eqOn_open_of_isConnected`: coincidence of two analytic branches on a connected
  open domain agreeing on a nonempty open subset.

## References

* Tuen-Wai Ng, Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in
  the plane*, arXiv:2204.06753 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Metric MvPolynomial Polynomial Set Topology

section Slits

/-- A slit in `ℂ` is a map `γ : ℝ → ℂ` that is continuous and injective on `[0, ∞)` and tends to
infinity in norm as `t → +∞`. -/
def IsSlit (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Set.Ici 0) ∧ Set.InjOn γ (Set.Ici 0) ∧
    Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop

/-- Unfolded characterization of `IsSlit`. -/
theorem isSlit_def (γ : ℝ → ℂ) :
    IsSlit γ ↔
      ContinuousOn γ (Set.Ici 0) ∧ Set.InjOn γ (Set.Ici 0) ∧
        Filter.Tendsto (fun t ↦ ‖γ t‖) Filter.atTop Filter.atTop :=
  Iff.rfl

/-- The image `γ([0, ∞))` of a slit `γ`. -/
def slitRange (γ : ℝ → ℂ) : Set ℂ :=
  γ '' Set.Ici 0

/-- Unfolded characterization of `slitRange`. -/
theorem slitRange_def (γ : ℝ → ℂ) : slitRange γ = γ '' Set.Ici 0 :=
  rfl

@[simp, grind =]
theorem mem_slitRange {γ : ℝ → ℂ} {z : ℂ} :
    z ∈ slitRange γ ↔ ∃ t ≥ (0 : ℝ), γ t = z :=
  Iff.rfl

/-- The range of a slit is closed in `ℂ`. -/
theorem IsSlit.isClosed_slitRange {γ : ℝ → ℂ} (hγ : IsSlit γ) : IsClosed (slitRange γ) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hlim
  choose t ht0 htu using hu
  have hnorm_lim : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖z‖) :=
    continuous_norm.continuousAt.tendsto.comp hlim
  obtain ⟨M, hM⟩ := hnorm_lim.bddAbove_range
  have htend : ∀ᶠ s : ℝ in atTop, M + 1 ≤ ‖γ s‖ :=
    Filter.tendsto_atTop.mp hγ.2.2 (M + 1)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp htend
  set T : ℝ := max T₀ 0
  have ht_mem : ∀ n, t n ∈ Set.Icc 0 T := by
    intro n
    refine ⟨ht0 n, ?_⟩
    by_contra hgt
    have hgt' : T₀ ≤ t n := (le_max_left T₀ 0).trans (le_of_not_ge hgt)
    have h1 : M + 1 ≤ ‖u n‖ := by
      rw [← htu n]
      exact hT₀ (t n) hgt'
    have h2 : ‖u n‖ ≤ M := hM ⟨n, rfl⟩
    linarith
  obtain ⟨t_star, ht_star, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq ht_mem
  have ht_star0 : 0 ≤ t_star := ht_star.1
  have hγ_lim : Tendsto (fun k ↦ γ (t (φ k))) atTop (𝓝 (γ t_star)) := by
    refine (hγ.1 t_star ht_star0).tendsto.comp ?_
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
      (Eventually.of_forall fun k ↦ ht0 (φ k))
  have hu_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 z) := hlim.comp hφ_mono.tendsto_atTop
  have heq : γ t_star = z := tendsto_nhds_unique hγ_lim (by simpa only [htu] using hu_lim)
  exact ⟨t_star, ht_star0, heq⟩

/-- The complement of a slit range is open in `ℂ`. -/
theorem IsSlit.isOpen_compl_slitRange {γ : ℝ → ℂ} (hγ : IsSlit γ) :
    IsOpen (slitRange γ)ᶜ :=
  hγ.isClosed_slitRange.isOpen_compl

/-- A punctured open disc `Metric.ball c r \ {p}` in `ℂ` is path-connected. -/
private lemma isPathConnected_ball_diff_singleton (c p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (Metric.ball c r \ {p}) := by
  have hne : (Metric.ball c r \ {p}).Nonempty := by
    by_cases hcp : c = p
    · subst hcp
      refine ⟨c + (r / 2 : ℝ), ⟨?_, ?_⟩⟩
      · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
          Real.norm_of_nonneg (half_pos hr).le]
        exact half_lt_self hr
      · intro heq
        rw [Set.mem_singleton_iff] at heq
        have : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
        linarith [Complex.ofReal_eq_zero.mp this]
    · exact ⟨c, Metric.mem_ball_self hr, hcp⟩
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  by_cases hseg : segment ℝ x₀ y ⊆ Metric.ball c r \ {p}
  · exact JoinedIn.of_segment_subset hseg
  · have hx₀_ne : x₀ ≠ p := hx₀.2
    have hy_ne : y ≠ p := hy.2
    have hp_ball : p ∈ Metric.ball c r := by
      by_contra hp_not
      apply hseg
      intro z hz
      exact ⟨(convex_ball c r).segment_subset hx₀.1 hy.1 hz,
        fun hzp ↦ hp_not (hzp ▸ (convex_ball c r).segment_subset hx₀.1 hy.1 hz)⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball p hp_ball
    set u : ℂ := x₀ - p
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr hx₀_ne
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set α : ℝ := δ / (2 * ‖u‖)
    have hα_pos : 0 < α := div_pos hδ_pos (mul_pos zero_lt_two hu_norm_pos)
    set v : ℂ := (α : ℂ) * (Complex.I * u)
    have hv_ne : v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne')
      (mul_ne_zero Complex.I_ne_zero hu_ne)
    have hv_norm : ‖v‖ = δ / 2 := by
      simp only [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, Complex.norm_I,
        one_mul, α]
      field_simp [hu_norm_pos.ne']
    have hw_plus_mem : p + v ∈ Metric.ball c r :=
      hδ_sub (by rw [Metric.mem_ball, dist_self_add_left, hv_norm]; exact half_lt_self hδ_pos)
    have hw_minus_mem : p - v ∈ Metric.ball c r :=
      hδ_sub (by rw [Metric.mem_ball, sub_eq_add_neg, dist_self_add_left, norm_neg, hv_norm]
                 exact half_lt_self hδ_pos)
    have hnot_x₀_plus : p ∉ segment ℝ x₀ (p + v) := by
      rintro ⟨a, b, ha, hb, hab, heq⟩
      have hlin : ((a : ℂ) + (b * α : ℝ) * Complex.I) * u = 0 := by
        have h1 : (a : ℂ) * x₀ + ((b : ℂ) * p + (b : ℂ) * v) = p := by
          simpa [Complex.real_smul, mul_add] using heq
        have h2 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        have h3 : p = ((a : ℂ) + (b : ℂ)) * p := by rw [h2, one_mul]
        calc ((a : ℂ) + (b * α : ℝ) * Complex.I) * u
            = (a : ℂ) * (x₀ - p) + (b : ℂ) * v := by simp [u, v]; ring
          _ = ((a : ℂ) * x₀ + ((b : ℂ) * p + (b : ℂ) * v)) - ((a : ℂ) + (b : ℂ)) * p := by ring
          _ = p - p := by rw [h1, ← h3]
          _ = 0 := sub_self p
      have hc0 := (mul_eq_zero.mp hlin).resolve_right hu_ne
      have ha0 : a = 0 := by simpa using congrArg Complex.re hc0
      have hbα0 : b * α = 0 := by simpa using congrArg Complex.im hc0
      have hb0 : b = 0 := (mul_eq_zero.mp hbα0).resolve_right hα_pos.ne'
      linarith
    have hnot_x₀_minus : p ∉ segment ℝ x₀ (p - v) := by
      rintro ⟨a, b, ha, hb, hab, heq⟩
      have hlin : ((a : ℂ) - (b * α : ℝ) * Complex.I) * u = 0 := by
        have h1 : (a : ℂ) * x₀ + ((b : ℂ) * p - (b : ℂ) * v) = p := by
          simpa [Complex.real_smul, mul_sub] using heq
        have h2 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        have h3 : p = ((a : ℂ) + (b : ℂ)) * p := by rw [h2, one_mul]
        calc ((a : ℂ) - (b * α : ℝ) * Complex.I) * u
            = (a : ℂ) * (x₀ - p) - (b : ℂ) * v := by simp [u, v]; ring
          _ = ((a : ℂ) * x₀ + ((b : ℂ) * p - (b : ℂ) * v)) - ((a : ℂ) + (b : ℂ)) * p := by ring
          _ = p - p := by rw [h1, ← h3]
          _ = 0 := sub_self p
      have hc0 := (mul_eq_zero.mp hlin).resolve_right hu_ne
      have ha0 : a = 0 := by simpa using congrArg Complex.re hc0
      have hbα0 : -(b * α) = 0 := by simpa using congrArg Complex.im hc0
      have hb0 : b = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hbα0)).resolve_right hα_pos.ne'
      linarith
    by_cases hy_plus : p ∉ segment ℝ (p + v) y
    · have hJ1 : JoinedIn (Metric.ball c r \ {p}) x₀ (p + v) :=
        JoinedIn.of_segment_subset fun z hz ↦
          ⟨(convex_ball c r).segment_subset hx₀.1 hw_plus_mem hz,
            fun hzp ↦ hnot_x₀_plus (hzp ▸ hz)⟩
      have hJ2 : JoinedIn (Metric.ball c r \ {p}) (p + v) y :=
        JoinedIn.of_segment_subset fun z hz ↦
          ⟨(convex_ball c r).segment_subset hw_plus_mem hy.1 hz,
            fun hzp ↦ hy_plus (hzp ▸ hz)⟩
      exact hJ1.trans hJ2
    · push Not at hy_plus
      have hy_minus : p ∉ segment ℝ (p - v) y := by
        obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, heq₁⟩ := hy_plus
        rintro ⟨a₂, b₂, ha₂, hb₂, hab₂, heq₂⟩
        have h1 : (a₁ : ℝ) • v + b₁ • (y - p) = 0 := by
          have h1' : (a₁ : ℂ) * p + (a₁ : ℂ) * v + (b₁ : ℂ) * y = p := by
            simpa [Complex.real_smul, mul_add] using heq₁
          have hsum : (a₁ : ℂ) + (b₁ : ℂ) = 1 := by exact_mod_cast hab₁
          simp only [Complex.real_smul]
          linear_combination h1' - p * hsum
        have h2 : -((a₂ : ℝ) • v) + b₂ • (y - p) = 0 := by
          have h2' : (a₂ : ℂ) * p - (a₂ : ℂ) * v + (b₂ : ℂ) * y = p := by
            simpa [Complex.real_smul, mul_sub] using heq₂
          have hsum : (a₂ : ℂ) + (b₂ : ℂ) = 1 := by exact_mod_cast hab₂
          simp only [Complex.real_smul]
          linear_combination h2' - p * hsum
        have hb₁_pos : 0 < b₁ := by
          rcases eq_or_lt_of_le hb₁ with rfl | hpos
          · simp only [zero_smul, add_zero] at h1
            have ha₁1 : a₁ = 1 := by linarith
            rw [ha₁1, one_smul] at h1
            exact absurd h1 hv_ne
          · exact hpos
        have hb₂_pos : 0 < b₂ := by
          rcases eq_or_lt_of_le hb₂ with rfl | hpos
          · simp only [zero_smul, add_zero, neg_eq_zero] at h2
            have ha₂1 : a₂ = 1 := by linarith
            rw [ha₂1, one_smul] at h2
            exact absurd h2 hv_ne
          · exact hpos
        have hcomb : (a₁ * b₂ + a₂ * b₁) • v = 0 := by
          calc (a₁ * b₂ + a₂ * b₁) • v
              = b₂ • ((a₁ : ℝ) • v + b₁ • (y - p)) -
                b₁ • (-((a₂ : ℝ) • v) + b₂ • (y - p)) := by
                simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
                ring
            _ = 0 := by rw [h1, h2, smul_zero, smul_zero, sub_self]
        have hcoef0 : a₁ * b₂ + a₂ * b₁ = 0 := (smul_eq_zero.mp hcomb).resolve_right hv_ne
        have ha₁0 : a₁ = 0 := by nlinarith
        rw [ha₁0, zero_smul, zero_add] at h1
        exact sub_ne_zero.mpr hy_ne ((smul_eq_zero.mp h1).resolve_left hb₁_pos.ne')
      have hJ1 : JoinedIn (Metric.ball c r \ {p}) x₀ (p - v) :=
        JoinedIn.of_segment_subset fun z hz ↦
          ⟨(convex_ball c r).segment_subset hx₀.1 hw_minus_mem hz,
            fun hzp ↦ hnot_x₀_minus (hzp ▸ hz)⟩
      have hJ2 : JoinedIn (Metric.ball c r \ {p}) (p - v) y :=
        JoinedIn.of_segment_subset fun z hz ↦
          ⟨(convex_ball c r).segment_subset hw_minus_mem hy.1 hz,
            fun hzp ↦ hy_minus (hzp ▸ hz)⟩
      exact hJ1.trans hJ2

/-- An injective continuous image of a compact interval `[0, T]` in `ℂ` has empty interior. -/
private lemma interior_image_Icc_eq_empty {γ : ℝ → ℂ} {T : ℝ}
    (hcont : ContinuousOn γ (Set.Icc 0 T)) (hinj : Set.InjOn γ (Set.Icc 0 T)) :
    interior (γ '' Set.Icc 0 T) = ∅ := by
  classical
  by_contra hne
  obtain ⟨z₀, hz₀⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀)
  have hex_mid : ∃ w ∈ Metric.ball z₀ r, w ≠ γ 0 ∧ w ≠ γ T := by
    let p₁ : ℂ := z₀
    let p₂ : ℂ := z₀ + (r / 3 : ℝ)
    let p₃ : ℂ := z₀ - (r / 3 : ℝ)
    have hp₁ : p₁ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr_pos
    have hp₂ : p₂ ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hp₃ : p₃ ∈ Metric.ball z₀ r := by
      change dist (z₀ - (r / 3 : ℝ)) z₀ < r
      rw [sub_eq_add_neg, dist_self_add_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have h12 : p₁ ≠ p₂ := by
      intro h
      have : ((r / 3 : ℝ) : ℂ) = 0 := by linear_combination -h
      linarith [Complex.ofReal_eq_zero.mp this]
    have h13 : p₁ ≠ p₃ := by
      intro h
      have : ((r / 3 : ℝ) : ℂ) = 0 := by linear_combination h
      linarith [Complex.ofReal_eq_zero.mp this]
    have h23 : p₂ ≠ p₃ := by
      intro h
      have : (2 : ℂ) * ((r / 3 : ℝ) : ℂ) = 0 := by linear_combination h
      have hr0 : ((r / 3 : ℝ) : ℂ) = 0 := (mul_eq_zero.mp this).resolve_left two_ne_zero
      linarith [Complex.ofReal_eq_zero.mp hr0]
    by_cases hc1 : p₁ ≠ γ 0 ∧ p₁ ≠ γ T
    · exact ⟨p₁, hp₁, hc1⟩
    by_cases hc2 : p₂ ≠ γ 0 ∧ p₂ ≠ γ T
    · exact ⟨p₂, hp₂, hc2⟩
    refine ⟨p₃, hp₃, ?_, ?_⟩
    · intro h30
      rcases not_and_or.mp hc1 with h10 | h1T <;> rcases not_and_or.mp hc2 with h20 | h2T
      · push Not at h10 h20; exact h12 (h10.trans h20.symm)
      · push Not at h10; exact h13 (h10.trans h30.symm)
      · push Not at h20; exact h23 (h20.trans h30.symm)
      · push Not at h1T h2T; exact h12 (h1T.trans h2T.symm)
    · intro h3T
      rcases not_and_or.mp hc1 with h10 | h1T <;> rcases not_and_or.mp hc2 with h20 | h2T
      · push Not at h10 h20; exact h12 (h10.trans h20.symm)
      · push Not at h2T; exact h23 (h2T.trans h3T.symm)
      · push Not at h1T; exact h13 (h1T.trans h3T.symm)
      · push Not at h1T h2T; exact h12 (h1T.trans h2T.symm)
  obtain ⟨w, hw_ball, hw0, hwT⟩ := hex_mid
  obtain ⟨t₀, ht₀_Icc, rfl⟩ := hball hw_ball
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 (fun h ↦ hw0 (h ▸ rfl))
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_Icc.2 (fun h ↦ hwT (h ▸ rfl))
  have : CompactSpace ↥(Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f_eq : ↥(Set.Icc (0 : ℝ) T) ≃ ↥(γ '' Set.Icc 0 T) :=
    Equiv.Set.imageOfInjOn γ (Set.Icc 0 T) hinj
  have hf_cont : Continuous f_eq := by
    refine Continuous.subtype_mk ?_ (fun x ↦ ⟨x.val, x.property, rfl⟩)
    exact continuousOn_iff_continuous_domRestrict.mp hcont
  let e : ↥(Set.Icc (0 : ℝ) T) ≃ₜ ↥(γ '' Set.Icc 0 T) :=
    hf_cont.homeoOfEquivCompactToT2
  have hsub : Metric.ball z₀ r \ {γ t₀} ⊆ γ '' Set.Icc 0 T :=
    Set.sdiff_subset.trans hball
  let ψ : ℂ → ℝ := fun z ↦ if hz : z ∈ γ '' Set.Icc 0 T then (e.symm ⟨z, hz⟩ : ℝ) else 0
  have hψ_cont : ContinuousOn ψ (Metric.ball z₀ r \ {γ t₀}) := by
    have hcont_sub : Continuous (fun x : ↥(Metric.ball z₀ r \ {γ t₀}) ↦
        (e.symm ⟨x.val, hsub x.property⟩ : ℝ)) :=
      continuous_subtypeVal.comp (e.symm.continuous.comp
        (Continuous.subtype_mk continuous_subtypeVal (fun x ↦ hsub x.property)))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcont_sub.congr fun x ↦ ?_
    simp only [Set.domRestrict_apply, ψ, dite_eq_left (hsub x.property)]
  have hψ_val : ∀ t ∈ Set.Icc 0 T, ψ (γ t) = t := by
    intro t ht
    have hmem : γ t ∈ γ '' Set.Icc 0 T := ⟨t, ht, rfl⟩
    have he : e ⟨t, ht⟩ = ⟨γ t, hmem⟩ := Subtype.ext rfl
    simp only [ψ, dite_eq_left hmem, ← he, Homeomorph.symm_apply_apply]
  have hγ_cont_t₀ : ContinuousWithinAt γ (Set.Icc 0 T) t₀ := hcont t₀ ht₀_Icc
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp hγ_cont_t₀
    (r - dist (γ t₀) z₀) (sub_pos.mpr hw_ball)
  set t₁ : ℝ := max (t₀ - min (δ / 2) (t₀ / 2)) (t₀ / 2)
  set t₂ : ℝ := min (t₀ + min (δ / 2) ((T - t₀) / 2)) ((t₀ + T) / 2)
  have ht₁_lt : t₁ < t₀ := max_lt
    (sub_lt_self t₀ (lt_min (half_pos hδ_pos) (half_pos ht₀_pos)))
    (half_lt_self ht₀_pos)
  have ht₁_Icc : t₁ ∈ Set.Icc 0 T :=
    ⟨(half_pos ht₀_pos).le.trans (le_max_right _ _), ht₁_lt.le.trans ht₀_lt.le⟩
  have ht₂_gt : t₀ < t₂ := lt_min
    (lt_add_of_pos_right t₀ (lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ht₀_lt))))
    (by linarith)
  have ht₂_Icc : t₂ ∈ Set.Icc 0 T :=
    ⟨ht₀_pos.le.trans ht₂_gt.le, (min_le_right _ _).trans (by linarith)⟩
  have hγt₁_mem : γ t₁ ∈ Metric.ball z₀ r \ {γ t₀} := by
    refine ⟨?_, fun h ↦ ht₁_lt.ne (hinj ht₁_Icc ht₀_Icc h)⟩
    have hd1 : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
      have h1 : t₀ - min (δ / 2) (t₀ / 2) ≤ t₁ := le_max_left _ _
      have h2 : min (δ / 2) (t₀ / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    have hd2 := hδ_ball ht₁_Icc hd1
    rw [Metric.mem_ball]
    linarith [dist_triangle (γ t₁) (γ t₀) z₀]
  have hγt₂_mem : γ t₂ ∈ Metric.ball z₀ r \ {γ t₀} := by
    refine ⟨?_, fun h ↦ ht₂_gt.ne' (hinj ht₂_Icc ht₀_Icc h)⟩
    have hd1 : dist t₂ t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_gt)]
      have h1 : t₂ ≤ t₀ + min (δ / 2) ((T - t₀) / 2) := min_le_left _ _
      have h2 : min (δ / 2) ((T - t₀) / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    have hd2 := hδ_ball ht₂_Icc hd1
    rw [Metric.mem_ball]
    linarith [dist_triangle (γ t₂) (γ t₀) z₀]
  have hconn := (isPathConnected_ball_diff_singleton z₀ (γ t₀) hr_pos).isConnected.isPreconnected
  have ht₀_in : t₀ ∈ Set.Icc (ψ (γ t₁)) (ψ (γ t₂)) := by
    rw [hψ_val t₁ ht₁_Icc, hψ_val t₂ ht₂_Icc]
    exact ⟨ht₁_lt.le, ht₂_gt.le⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := hconn.intermediate_value hγt₁_mem hγt₂_mem hψ_cont ht₀_in
  obtain ⟨t, ht_Icc, rfl⟩ := hsub hz_mem
  rw [hψ_val t ht_Icc] at hz_eq
  exact hz_mem.2 (congrArg γ hz_eq)

/-- The complement of any slit range is dense in `ℂ`. -/
theorem IsSlit.dense_compl_slitRange {γ : ℝ → ℂ} (hγ : IsSlit γ) :
    Dense (slitRange γ)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  have hunion : slitRange γ = ⋃ n : ℕ, γ '' Set.Icc 0 ((n : ℝ) + 1) := by
    ext z
    simp only [mem_slitRange, Set.mem_iUnion, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ht0, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, t, ⟨ht0, by linarith⟩, rfl⟩
    · rintro ⟨n, t, ⟨ht0, _⟩, rfl⟩
      exact ⟨t, ht0, rfl⟩
  rw [hunion]
  refine interior_iUnion_of_isClosed (fun n ↦ ?_) (fun n ↦ ?_)
  · exact (isCompact_Icc.image_of_continuousOn
      (hγ.1.mono (fun t ht ↦ ht.1))).isClosed
  · rw [IsNowhereDense, ((isCompact_Icc.image_of_continuousOn
      (hγ.1.mono (fun t ht ↦ ht.1))).isClosed).closure_eq]
    exact interior_image_Icc_eq_empty
      (hγ.1.mono (fun t ht ↦ ht.1)) (hγ.2.1.mono (fun t ht ↦ ht.1))

/-- The complement of the positive imaginary half-axis `{i * v | v ≥ 0}` is star-convex at `-i`,
hence contractible, connected, and simply connected. -/
private lemma isSimplyConnected_compl_posImaginaryAxis :
    let R_pos : Set ℂ := {w : ℂ | w.re = 0 ∧ 0 ≤ w.im}
    IsConnected R_posᶜ ∧ IsSimplyConnected R_posᶜ := by
  intro R_pos
  have hmem_negI : -Complex.I ∈ R_posᶜ := by
    simp [R_pos]
  have hstar : StarConvex ℝ (-Complex.I) R_posᶜ := by
    intro w hw a b ha hb hab
    rintro ⟨hre0, him0⟩
    have hre_eq : ((a : ℝ) • (-Complex.I) + b • w).re = b * w.re := by
      simp [Complex.real_smul]
    have him_eq : ((a : ℝ) • (-Complex.I) + b • w).im = -a + b * w.im := by
      simp [Complex.real_smul]
    rw [hre_eq] at hre0
    rw [him_eq] at him0
    have hb_pos : 0 < b := by
      rcases eq_or_lt_of_le hb with rfl | hpos
      · simp only [zero_mul, add_zero] at him0 hab
        linarith
      · exact hpos
    have hw_re : w.re = 0 := (mul_eq_zero.mp hre0).resolve_left hb_pos.ne'
    have hw_im : 0 ≤ w.im := by
      have hbw : 0 ≤ b * w.im := by linarith
      exact nonneg_of_mul_nonneg_right hbw hb_pos
    exact hw ⟨hw_re, hw_im⟩
  have : ContractibleSpace ↥R_posᶜ := hstar.contractibleSpace ⟨-Complex.I, hmem_negI⟩
  have : SimplyConnectedSpace ↥R_posᶜ := SimplyConnectedSpace.ofContractible ↥R_posᶜ
  have hisc : IsSimplyConnected R_posᶜ := ‹SimplyConnectedSpace ↥R_posᶜ›
  exact ⟨hisc.isPathConnected.isConnected, hisc⟩

/-- Existence of a nonzero multiplier `u` making `z ↦ (u * z).im` injective on any finite
set `S : Finset ℂ`. -/
private lemma exists_unit_mul_im_injOn (S : Finset ℂ) :
    ∃ u : ℂ, u ≠ 0 ∧ Set.InjOn (fun z : ℂ ↦ (u * z).im) (S : Set ℂ) := by
  classical
  let bad : Set ℝ :=
    ⋃ p ∈ (S ×ˢ S).filter (fun p : ℂ × ℂ ↦ p.1 ≠ p.2),
      {s : ℝ | ((1 + (s : ℂ) * Complex.I) * (p.1 - p.2)).im = 0}
  have hbad_fin : bad.Finite := by
    refine Finite.biUnion (Finset.finite_toSet _) fun p hp ↦ ?_
    have hne : p.1 - p.2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hp).2
    set d : ℂ := p.1 - p.2
    by_cases hd_re : d.re = 0
    · have hd_im : d.im ≠ 0 := by
        intro him
        apply hne
        exact Complex.ext hd_re him
      have hempty : {s : ℝ | ((1 + (s : ℂ) * Complex.I) * d).im = 0} = ∅ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        simp [hd_re, hd_im]
      rw [hempty]
      exact Set.finite_empty
    · refine (Set.finite_singleton (-d.im / d.re)).subset fun s hs ↦ ?_
      simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.add_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_zero, add_zero, one_mul, Complex.add_im, Complex.one_im,
        zero_add] at hs
      rw [Set.mem_singleton_iff, eq_div_iff hd_re]
      linarith
  obtain ⟨s, -, hs_not⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ hbad_fin
  set u : ℂ := 1 + (s : ℂ) * Complex.I
  have hu_ne : u ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [u] at hre
  refine ⟨u, hu_ne, fun z₁ hz₁ z₂ hz₂ him_eq ↦ ?_⟩
  by_contra hne
  apply hs_not
  have hp_mem : (z₁, z₂) ∈ (S ×ˢ S).filter (fun p : ℂ × ℂ ↦ p.1 ≠ p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩
  refine Set.mem_biUnion hp_mem ?_
  simp only [Set.mem_ofPred_eq, mul_sub, Complex.sub_im]
  exact sub_eq_zero.mpr him_eq

/-- For every finite set `F : Finset ℂ` and every basepoint `z₀ ∉ F`, there exists a slit `γ`
whose range contains `F` and avoids `z₀`, and whose complement `(slitRange γ)ᶜ` is open,
connected, and simply connected. -/
theorem exists_isSlit_containing_finset (F : Finset ℂ) {z₀ : ℂ} (hz₀ : z₀ ∉ F) :
    ∃ γ : ℝ → ℂ, IsSlit γ ∧ (F : Set ℂ) ⊆ slitRange γ ∧ z₀ ∉ slitRange γ ∧
      IsOpen (slitRange γ)ᶜ ∧ IsConnected (slitRange γ)ᶜ ∧ IsSimplyConnected (slitRange γ)ᶜ := by
  classical
  obtain ⟨u, hu_ne, hinj_im⟩ := exists_unit_mul_im_injOn (insert z₀ F)
  let F' : Finset ℂ := F.image (fun z ↦ u * z)
  let w₀ : ℂ := u * z₀
  have hw₀_not : w₀ ∉ F' := by
    simp only [F', Finset.mem_image, w₀]
    rintro ⟨z, hzF, huz⟩
    exact hz₀ ((mul_left_cancel₀ hu_ne huz) ▸ hzF)
  let S' : Finset ℂ := insert w₀ F'
  have hinj_F' : Set.InjOn Complex.im (S' : Set ℂ) := by
    intro a ha b hb hab
    have hsub : (S' : Set ℂ) ⊆ (fun z ↦ u * z) '' ((insert z₀ F : Finset ℂ) : Set ℂ) := by
      intro x hx
      have hx' : x = w₀ ∨ x ∈ F' := Finset.mem_insert.mp hx
      rcases hx' with rfl | hxF'
      · exact ⟨z₀, Finset.mem_insert_self z₀ F, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxF'
        exact ⟨z, Finset.mem_insert_of_mem hz, rfl⟩
    obtain ⟨z₁, hz₁, rfl⟩ := hsub ha
    obtain ⟨z₂, hz₂, rfl⟩ := hsub hb
    exact congrArg (u * ·) (hinj_im hz₁ hz₂ hab)
  set y₀ : ℝ := if hF' : F'.Nonempty then (F'.image Complex.im).min' (hF'.image _) else w₀.im + 1
  have hy₀_le : ∀ w ∈ F', y₀ ≤ w.im := by
    intro w hw
    have hne : F'.Nonempty := ⟨w, hw⟩
    simp only [y₀, dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
  let x_node : ↥S' → ℝ := fun w ↦ w.val.im
  let y_val : ↥S' → ℝ := fun w ↦ if w.val = w₀ then w₀.re + 1 else w.val.re
  have hwd : ∀ i j : ↥S', x_node i = x_node j → y_val i = y_val j := by
    intro i j hij
    have heq : i.val = j.val := hinj_F' i.property j.property hij
    exact congrArg (fun z : ℂ ↦ if z = w₀ then w₀.re + 1 else z.re) heq
  obtain ⟨q, hq⟩ := (Polynomial.exists_eval_eq_iff x_node y_val).mpr hwd
  let γ' : ℝ → ℂ := fun t ↦
    ((Polynomial.eval (y₀ + t) q : ℝ) : ℂ) + ((y₀ + t : ℝ) : ℂ) * Complex.I
  let γ : ℝ → ℂ := fun t ↦ u⁻¹ * γ' t
  have hγ'_re : ∀ t, (γ' t).re = Polynomial.eval (y₀ + t) q := fun t ↦ by simp [γ']
  have hγ'_im : ∀ t, (γ' t).im = y₀ + t := fun t ↦ by simp [γ']
  have hγ'_cont : Continuous γ' := by
    refine Continuous.add (Complex.continuous_ofReal.comp (q.continuous.comp ?_))
      ((Complex.continuous_ofReal.comp ?_).mul continuous_const) <;> fun_prop
  have hγ_slit : IsSlit γ := by
    refine ⟨(continuous_const.mul hγ'_cont).continuousOn, ?_, ?_⟩
    · intro t₁ _ t₂ _ heq
      have heq' : γ' t₁ = γ' t₂ := mul_left_cancel₀ (inv_ne_zero hu_ne) heq
      have him := congrArg Complex.im heq'
      rw [hγ'_im, hγ'_im] at him
      linarith
    · rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [Filter.eventually_ge_atTop (max 0 (B * ‖u‖ - y₀))] with t ht
      have ht_im : B * ‖u‖ ≤ y₀ + t := by
        have := (le_max_right 0 (B * ‖u‖ - y₀)).trans ht
        linarith
      have hnorm_γ' : y₀ + t ≤ ‖γ' t‖ := by
        calc y₀ + t = (γ' t).im := (hγ'_im t).symm
          _ ≤ |(γ' t).im| := le_abs_self _
          _ ≤ ‖γ' t‖ := Complex.abs_im_le_norm _
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      calc B = (B * ‖u‖) / ‖u‖ := by field_simp [hu_pos.ne']
        _ ≤ ‖γ' t‖ / ‖u‖ := div_le_div_of_nonneg_right (ht_im.trans hnorm_γ') hu_pos.le
        _ = ‖γ t‖ := by simp [γ, div_eq_inv_mul]
  have hF_sub : (F : Set ℂ) ⊆ slitRange γ := by
    intro z hz
    set w : ℂ := u * z
    have hwF' : w ∈ F' := Finset.mem_image_of_mem _ hz
    have hmemS' : w ∈ S' := Finset.mem_insert_of_mem hwF'
    have hne_w₀ : w ≠ w₀ := fun h ↦ hw₀_not (h ▸ hwF')
    have hq_uz : Polynomial.eval w.im q = w.re := by
      have h1 := hq ⟨w, hmemS'⟩
      simpa only [x_node, y_val, ite_eq_right hne_w₀] using h1
    refine ⟨w.im - y₀, sub_nonneg.mpr (hy₀_le _ hwF'), ?_⟩
    have hγ'_eq : γ' (w.im - y₀) = w := by
      apply Complex.ext
      · rw [hγ'_re, add_sub_cancel, hq_uz]
      · rw [hγ'_im, add_sub_cancel]
    change u⁻¹ * γ' (w.im - y₀) = z
    rw [hγ'_eq]
    exact inv_mul_cancel_left₀ hu_ne z
  have hz₀_not : z₀ ∉ slitRange γ := by
    rintro ⟨t, _, ht⟩
    have hγ'_eq : γ' t = w₀ := by
      calc γ' t = u * (u⁻¹ * γ' t) := (mul_inv_cancel_left₀ hu_ne _).symm
        _ = u * γ t := rfl
        _ = w₀ := by rw [ht]
    have him : y₀ + t = w₀.im := by rw [← hγ'_im t, hγ'_eq]
    have hre : Polynomial.eval (y₀ + t) q = w₀.re := by rw [← hγ'_re t, hγ'_eq]
    have hq_w₀ : Polynomial.eval w₀.im q = w₀.re + 1 := by
      have h1 := hq ⟨w₀, Finset.mem_insert_self w₀ F'⟩
      simpa [x_node, y_val] using h1
    rw [him, hq_w₀] at hre
    linarith
  let R_pos : Set ℂ := {w : ℂ | w.re = 0 ∧ 0 ≤ w.im}
  let Φ_to : ℂ → ℂ := fun z ↦
    let w := u * z
    ((w.re - Polynomial.eval w.im q : ℝ) : ℂ) + ((w.im - y₀ : ℝ) : ℂ) * Complex.I
  let Φ_inv : ℂ → ℂ := fun ζ ↦
    u⁻¹ * (((ζ.re + Polynomial.eval (ζ.im + y₀) q : ℝ) : ℂ) +
      ((ζ.im + y₀ : ℝ) : ℂ) * Complex.I)
  let hΦ_homeo : ℂ ≃ₜ ℂ :=
    { toFun := Φ_to
      invFun := Φ_inv
      left_inv := fun z ↦ by
        dsimp only [Φ_to, Φ_inv]
        have h1 : (((u * z).re - Polynomial.eval (u * z).im q : ℝ) : ℂ) +
            (((u * z).im - y₀ : ℝ) : ℂ) * Complex.I =
            Complex.mk ((u * z).re - Polynomial.eval (u * z).im q) ((u * z).im - y₀) := by
          apply Complex.ext <;> simp
        rw [h1]
        simp only [sub_add_cancel]
        rw [Complex.re_add_im (u * z), inv_mul_cancel_left₀ hu_ne]
      right_inv := fun ζ ↦ by
        dsimp only [Φ_to, Φ_inv]
        rw [mul_inv_cancel_left₀ hu_ne]
        have h1 : (((ζ.re + Polynomial.eval (ζ.im + y₀) q : ℝ) : ℂ) +
            ((ζ.im + y₀ : ℝ) : ℂ) * Complex.I) =
            Complex.mk (ζ.re + Polynomial.eval (ζ.im + y₀) q) (ζ.im + y₀) := by
          apply Complex.ext <;> simp
        rw [h1]
        apply Complex.ext <;> simp
      continuous_toFun := by
        have hre : Continuous (fun z : ℂ ↦ (u * z).re) :=
          Complex.continuous_re.comp (continuous_const.mul continuous_id)
        have him : Continuous (fun z : ℂ ↦ (u * z).im) :=
          Complex.continuous_im.comp (continuous_const.mul continuous_id)
        exact (Complex.continuous_ofReal.comp (hre.sub (q.continuous.comp him))).add
          ((Complex.continuous_ofReal.comp (him.sub continuous_const)).mul continuous_const)
      continuous_invFun := by
        have hre : Continuous Complex.re := Complex.continuous_re
        have him : Continuous Complex.im := Complex.continuous_im
        exact continuous_const.mul ((Complex.continuous_ofReal.comp
          (hre.add (q.continuous.comp (him.add continuous_const)))).add
          ((Complex.continuous_ofReal.comp (him.add continuous_const)).mul continuous_const)) }
  have hΦ_slit : hΦ_homeo.symm '' R_posᶜ = (slitRange γ)ᶜ := by
    ext z
    have hiff : z ∈ hΦ_homeo.symm '' R_posᶜ ↔ hΦ_homeo z ∈ R_posᶜ := by
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        simpa only [Homeomorph.apply_symm_apply] using hζ
      · intro hz
        exact ⟨hΦ_homeo z, hz, hΦ_homeo.symm_apply_apply z⟩
    rw [hiff]
    change Φ_to z ∈ R_posᶜ ↔ z ∈ (slitRange γ)ᶜ
    simp only [Set.mem_compl_iff, mem_slitRange, R_pos, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨hre, him⟩
      set w : ℂ := u * z
      refine ⟨w.im - y₀, ?_, ?_⟩
      · have : 0 ≤ (Φ_to z).im := him
        simpa [Φ_to, w] using this
      · have hre' : w.re - Polynomial.eval w.im q = 0 := by
          simpa [Φ_to, w] using hre
        have hγ'_eq : γ' (w.im - y₀) = w := by
          apply Complex.ext
          · rw [hγ'_re, add_sub_cancel]; linarith
          · rw [hγ'_im, add_sub_cancel]
        change u⁻¹ * γ' (w.im - y₀) = z
        rw [hγ'_eq]
        exact inv_mul_cancel_left₀ hu_ne z
    · rintro ⟨t, ht0, rfl⟩
      have hmul : u * γ t = γ' t := mul_inv_cancel_left₀ hu_ne _
      have hΦ_eq : Φ_to (γ t) = ((t : ℝ) : ℂ) * Complex.I := by
        dsimp only [Φ_to]
        rw [hmul, hγ'_re, hγ'_im, sub_self, add_sub_cancel_left]
        simp
      change (Φ_to (γ t)).re = 0 ∧ 0 ≤ (Φ_to (γ t)).im
      rw [hΦ_eq]
      simp [ht0]
  obtain ⟨hR_conn, hR_sc⟩ := isSimplyConnected_compl_posImaginaryAxis
  have hconn : IsConnected (slitRange γ)ᶜ := by
    rw [← hΦ_slit]
    exact hR_conn.image _ hΦ_homeo.symm.continuous.continuousOn
  have hsc : IsSimplyConnected (slitRange γ)ᶜ := by
    rw [← hΦ_slit, hΦ_homeo.symm.isSimplyConnected_image]
    exact hR_sc
  exact ⟨γ, hγ_slit, hF_sub, hz₀_not, hγ_slit.isOpen_compl_slitRange, hconn, hsc⟩

end Slits

section GlobalAlgebraicContinuation

/-- An irreducible polynomial `Q ∈ ℂ[z, w]` has nonzero `w`-discriminant. -/
theorem discr_toPolyInSecond_ne_zero_of_irreducible {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) :
    (toPolyInSecond Q).discr ≠ 0 := by
  have hPirr : Irreducible (toPolyInSecond Q) :=
    (MulEquiv.irreducible_iff toPolyInSecond.toMulEquiv).mpr hQ
  exact hPirr.squarefree.discr_ne_zero

/-- **Global algebraic continuation on a slit complement**: given an irreducible bivariate
polynomial `Q ∈ ℂ[z, w]` with positive `w`-degree `d = (toPolyInSecond Q).natDegree > 0`, a point
`z₀ ∈ ℂ` at which neither the leading `w`-coefficient nor the `w`-discriminant vanishes, and a
local analytic root `S₀` of `Q(z, S₀ z) = 0` near `z₀`, there exist a slit `γ` avoiding `z₀` with
open, connected, simply connected complement `(slitRange γ)ᶜ` and an analytic function `S` on
`(slitRange γ)ᶜ` agreeing with `S₀` near `z₀` and satisfying `Q(z, S z) = 0` everywhere on
`(slitRange γ)ᶜ`. -/
theorem exists_global_algebraic_branch_on_slit_compl {Q : MvPolynomial (Fin 2) ℂ}
    (hQ : Irreducible Q) (hdeg : 0 < (toPolyInSecond Q).natDegree)
    {z₀ : ℂ} (hlc₀ : ((toPolyInSecond Q).leadingCoeff).eval z₀ ≠ 0)
    (hdiscr₀ : ((toPolyInSecond Q).discr).eval z₀ ≠ 0)
    {S₀ : ℂ → ℂ} (hS₀_an : AnalyticAt ℂ S₀ z₀)
    (hS₀_root : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval ![z, S₀ z] Q = 0) :
    ∃ (γ : ℝ → ℂ) (S : ℂ → ℂ),
      IsSlit γ ∧ z₀ ∉ slitRange γ ∧
      IsOpen (slitRange γ)ᶜ ∧ IsConnected (slitRange γ)ᶜ ∧ IsSimplyConnected (slitRange γ)ᶜ ∧
      (∀ z ∈ (slitRange γ)ᶜ,
        ((toPolyInSecond Q).leadingCoeff).eval z ≠ 0 ∧
        ((toPolyInSecond Q).discr).eval z ≠ 0) ∧
      AnalyticOnNhd ℂ S (slitRange γ)ᶜ ∧
      S =ᶠ[𝓝 z₀] S₀ ∧
      ∀ z ∈ (slitRange γ)ᶜ, MvPolynomial.eval ![z, S z] Q = 0 := by
  classical
  let P := toPolyInSecond Q
  let d := P.natDegree
  have hP_ne : P ≠ 0 := by
    intro h
    have hd0 : P.natDegree = 0 := by rw [h, Polynomial.natDegree_zero]
    exact hdeg.ne' hd0
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  have hdiscr_ne : P.discr ≠ 0 := discr_toPolyInSecond_ne_zero_of_irreducible hQ
  let B_poly : Polynomial ℂ := P.leadingCoeff * P.discr
  have hB_ne : B_poly ≠ 0 := mul_ne_zero hlc_ne hdiscr_ne
  let F_bad : Finset ℂ := B_poly.roots.toFinset
  have hz₀_not_bad : z₀ ∉ F_bad := by
    simp only [F_bad, Multiset.mem_toFinset, Polynomial.mem_roots hB_ne, Polynomial.IsRoot, B_poly,
      Polynomial.eval_mul]
    exact mul_ne_zero hlc₀ hdiscr₀
  obtain ⟨γ, hγ_slit, hF_sub, hz₀_not, hUo, hUconn, hUsc⟩ :=
    exists_isSlit_containing_finset F_bad hz₀_not_bad
  set U : Set ℂ := (slitRange γ)ᶜ
  have hz₀U : z₀ ∈ U := hz₀_not
  have hU_good : ∀ z ∈ U, P.leadingCoeff.eval z ≠ 0 ∧ P.discr.eval z ≠ 0 := by
    intro z hzU
    have hz_not_bad : z ∉ F_bad := fun h ↦ hzU (hF_sub h)
    simp only [F_bad, Multiset.mem_toFinset, Polynomial.mem_roots hB_ne, Polynomial.IsRoot, B_poly,
      Polynomial.eval_mul] at hz_not_bad
    exact mul_ne_zero_iff.mp hz_not_bad
  let Fz : ℂ → Polynomial ℂ := fun z ↦ P.map (Polynomial.evalRingHom z)
  have hFz_eval : ∀ z w, (Fz z).eval w = MvPolynomial.eval ![z, w] Q :=
    fun z w ↦ eval_map_toPolyInSecond Q z w
  have hFz_deg : ∀ z ∈ U, (Fz z).natDegree = d := by
    intro z hzU
    exact Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom z)
      (hU_good z hzU).1
  have hFz_sep : ∀ z ∈ U, (Fz z).Separable := by
    intro z hzU
    exact (P.separable_map_iff_map_discr_ne_zero (Polynomial.evalRingHom z)
      (hU_good z hzU).1).mpr (hU_good z hzU).2
  have hFz_coeff_an : ∀ i ≤ d, AnalyticOnNhd ℂ (fun z ↦ (Fz z).coeff i) U := by
    intro i _ z _
    simp only [Fz, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact AnalyticOnNhd.eval_polynomial (P.coeff i) z trivial
  let Fu : ↥U → Polynomial ℂ := fun b ↦ Fz b.val
  have hFu_cont : ∀ i ≤ d, Continuous (fun b : ↥U ↦ (Fu b).coeff i) := by
    intro i _
    simp only [Fu, Fz, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact (P.coeff i).continuous.comp continuous_subtypeVal
  have hFu_deg : ∀ b : ↥U, (Fu b).natDegree = d := fun b ↦ hFz_deg b.val b.property
  have hFu_sep : ∀ b : ↥U, (Fu b).Separable := fun b ↦ hFz_sep b.val b.property
  have hcov : IsCoveringMap (fun q : {q : ↥U × ℂ // (Fu q.1).IsRoot q.2} ↦ q.val.1) :=
    TauCeti.Polynomial.isCoveringMap_fst_isRoot hFu_cont hFu_deg hFu_sep
  have hroot₀ : (Fu ⟨z₀, hz₀U⟩).IsRoot (S₀ z₀) := by
    change (Fz z₀).eval (S₀ z₀) = 0
    rw [hFz_eval]
    exact hS₀_root.self_of_nhds
  let a₀ : ↥U := ⟨z₀, hz₀U⟩
  let e₀ : {q : ↥U × ℂ // (Fu q.1).IsRoot q.2} := ⟨(a₀, S₀ z₀), hroot₀⟩
  have : SimplyConnectedSpace ↥U := hUsc
  have : LocallyPathConnectedSpace ↥U := hUo.locallyPathConnectedSpace
  obtain ⟨L, ⟨hLa₀, hLproj⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id ↥U) a₀ e₀ rfl
  have hL_fst : ∀ b : ↥U, (L b).val.1 = b := fun b ↦ congrFun hLproj b
  let S : ℂ → ℂ := fun z ↦ if hz : z ∈ U then (L ⟨z, hz⟩).val.2 else 0
  have hS_cont : ContinuousOn S U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcont_sub : Continuous (fun b : ↥U ↦ (L b).val.2) :=
      continuous_snd.comp (continuous_subtypeVal.comp L.continuous)
    refine hcont_sub.congr fun b ↦ ?_
    simp [S, b.property]
  have hS_root : ∀ z ∈ U, (Fz z).IsRoot (S z) := by
    intro z hzU
    simp only [S, dite_eq_left hzU]
    have h1 := (L ⟨z, hzU⟩).property
    rw [hL_fst ⟨z, hzU⟩] at h1
    exact h1
  have hS_simple : ∀ z ∈ U, (Polynomial.derivative (Fz z)).eval (S z) ≠ 0 := by
    intro z hzU
    simpa using (hFz_sep z hzU).eval₂_derivative_ne_zero (RingHom.id ℂ) (hS_root z hzU)
  have hS_an : AnalyticOnNhd ℂ S U :=
    TauCeti.Polynomial.analyticOnNhd_of_continuousOn_isRoot hUo hFz_coeff_an
      (fun z hz ↦ (hFz_deg z hz).le) hS_cont hS_root hS_simple
  have hS_z₀ : S z₀ = S₀ z₀ := by
    simp only [S, dite_eq_left hz₀U]
    exact congrArg (fun x ↦ x.val.2) hLa₀
  have hS_ev : S =ᶠ[𝓝 z₀] S₀ := by
    have hf_an : AnalyticAt ℂ (fun v : ℂ × ℂ ↦ (Fz v.1).eval v.2) (z₀, S₀ z₀) :=
      TauCeti.Polynomial.analyticAt_eval_of_analyticAt_coeff
        (fun i hi ↦ hFz_coeff_an i hi z₀ hz₀U)
        (Filter.mem_of_superset (hUo.mem_nhds hz₀U) (fun z hz ↦ (hFz_deg z hz).le)) (S₀ z₀)
    have hf0 : (Fz z₀).eval (S₀ z₀) = 0 := hroot₀
    have hderiv_ne : deriv (fun w ↦ (Fz z₀).eval w) (S₀ z₀) ≠ 0 := by
      rw [Polynomial.deriv, ← hS_z₀]
      exact hS_simple z₀ hz₀U
    obtain ⟨g, -, -, -, hg_iff⟩ :=
      hf_an.exists_analyticAt_eventually_eq_zero_iff hf0 hderiv_ne
    have hS_tend : Tendsto (fun z ↦ (z, S z)) (𝓝 z₀) (𝓝 (z₀, S₀ z₀)) := by
      have h1 : Tendsto S (𝓝 z₀) (𝓝 (S₀ z₀)) := hS_z₀ ▸ (hS_an z₀ hz₀U).continuousAt.tendsto
      exact tendsto_id.prodMk_nhds h1
    have hS₀_tend : Tendsto (fun z ↦ (z, S₀ z)) (𝓝 z₀) (𝓝 (z₀, S₀ z₀)) :=
      tendsto_id.prodMk_nhds hS₀_an.continuousAt.tendsto
    filter_upwards [hUo.mem_nhds hz₀U, hS₀_root, hS_tend.eventually hg_iff,
      hS₀_tend.eventually hg_iff] with z hzU h0z hS_iff hS₀_iff
    have hSz : g z = S z := hS_iff.mp (hS_root z hzU)
    have hS₀z : g z = S₀ z := hS₀_iff.mp (by rw [hFz_eval]; exact h0z)
    exact hSz.symm.trans hS₀z
  refine ⟨γ, S, hγ_slit, hz₀_not, hUo, hUconn, hUsc, hU_good, hS_an, hS_ev, fun z hzU ↦ ?_⟩
  rw [← hFz_eval]
  exact hS_root z hzU

/-- **Coincidence of analytic branches**: if two analytic functions `S₁, S₂` on a connected open
domain `D ⊆ ℂ` agree on a nonempty open subset `N ⊆ D`, then `S₁` and `S₂` agree on all of `D`. -/
theorem eqOn_of_eqOn_open_of_isConnected {D N : Set ℂ} (hDc : IsConnected D)
    (hNo : IsOpen N) (hNne : N.Nonempty) (hND : N ⊆ D)
    {S₁ S₂ : ℂ → ℂ} (hS₁ : AnalyticOnNhd ℂ S₁ D) (hS₂ : AnalyticOnNhd ℂ S₂ D)
    (heq : Set.EqOn S₁ S₂ N) :
    Set.EqOn S₁ S₂ D := by
  obtain ⟨z₀, hz₀N⟩ := hNne
  have hev : S₁ =ᶠ[𝓝 z₀] S₂ := Filter.mem_of_superset (hNo.mem_nhds hz₀N) heq
  exact hS₁.eqOn_of_preconnected_of_eventuallyEq hS₂ hDc.isPreconnected (hND hz₀N) hev

end GlobalAlgebraicContinuation

end Complex
