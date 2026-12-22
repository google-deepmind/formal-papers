module

public import PaperLib.Geometry.GeometricFlowsMinMax.MinMaxWidth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Mountain Pass Theorem on Real Banach Spaces via Path-Localized Pseudogradients

This module extends the Hilbert-space Ambrosetti--Rabinowitz mountain pass theory of
`PaperLib.Geometry.GeometricFlowsMinMax.MinMaxWidth` to arbitrary complete real normed vector
spaces (real Banach spaces) without any inner-product structure or global pseudogradient vector
field, following Willem's path-localized Ekeland deformation method:

- **1D path-localized pseudogradient and Ekeland deformation**: Given a `C¹` functional
  `φ : X → ℝ` on a real Banach space `X` and an Ekeland near-minimizing path
  `γ ∈ TauCeti.mountainPassPaths x₀ x₁`, any uniform lower bound `2 * δ < ‖fderiv ℝ φ (γ t)‖` on
  the high-energy compact set `{t | sweepoutSup φ γ - δ ^ 2 ≤ φ (γ t)}` yields finitely many
  localized descent directions patched together by an elementary one-dimensional tent partition of
  unity supported away from the endpoints `0` and `1`. Perturbing `γ` along this continuous descent
  field contradicts Ekeland minimality.
- **Banach-space mountain pass and Palais--Smale theorems
  (`TauCeti.exists_approx_critical_of_lt_mountainPassLevel_banach`,
  `TauCeti.exists_isPalaisSmaleSeqAt_mountainPassLevel_banach`,
  `TauCeti.exists_isPalaisSmaleSeqAt_of_sphere_barrier_banach`,
  `TauCeti.exists_critical_mountainPassLevel_of_isPalaisSmaleAt_banach`,
  `TauCeti.ambrosetti_rabinowitz_mountain_pass_banach`,
  `TauCeti.IsPalaisSmale.ambrosetti_rabinowitz_mountain_pass_banach`)**: quantitative
  `ε`-critical localization, Palais--Smale sequence existence under strict min-max separation or a
  sphere barrier, and critical-point attainment under levelwise or global Palais--Smale compactness.
- **Non-Hilbert Banach-space witnesses (`TauCeti.doubleWellPotentialLInf`,
  `TauCeti.brezisNirenbergPotentialLInf`)**: concrete positive and negative witnesses on the
  non-Hilbert Banach space `WithLp ⊤ (Fin 2 → ℝ)` (whose norm violates the parallelogram identity),
  contrasting coercive double-well saddle attainment against Palais--Smale failure for the
  Brezis--Nirenberg polynomial potential.

## Main declarations

- `TauCeti.exists_approx_critical_of_lt_mountainPassLevel_banach`
- `TauCeti.exists_isPalaisSmaleSeqAt_mountainPassLevel_banach`
- `TauCeti.exists_isPalaisSmaleSeqAt_of_sphere_barrier_banach`
- `TauCeti.exists_critical_mountainPassLevel_of_isPalaisSmaleAt_banach`
- `TauCeti.ambrosetti_rabinowitz_mountain_pass_banach`
- `TauCeti.IsPalaisSmale.ambrosetti_rabinowitz_mountain_pass_banach`
- `TauCeti.doubleWellPotentialLInf`, `TauCeti.brezisNirenbergPotentialLInf`

## References

* Jean-Baptiste Casteras, Juraj Foldes, *Existence of traveling waves for a fourth order Schr\"
  odinger equation with mixed dispersion in the Helmholtz regime*, arXiv:2103.11440 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff ENNReal

namespace TauCeti

/-! ### Path-localized pseudogradient deformation on real Banach spaces -/

section BanachMountainPass

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_unit_fderiv_lt_neg {L : X →L[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c) (hL : c < ‖L‖) :
    ∃ v : X, ‖v‖ ≤ 1 ∧ L v < -c := by
  have hex : ∃ u : X, c * ‖u‖ < ‖L u‖ := by
    by_contra! hle
    exact hL.not_ge (ContinuousLinearMap.opNorm_le_bound L hc hle)
  obtain ⟨u, hu⟩ := hex
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hu
  let u' : X := ‖u‖⁻¹ • u
  have hu'_norm : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have hu'_val : c < |L u'| := by
    have h1 : |L u'| = ‖u‖⁻¹ * ‖L u‖ := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hu_pos), Real.norm_eq_abs]
    rw [h1, lt_inv_mul_iff₀ hu_pos]; linarith
  by_cases hneg : L u' < 0
  · refine ⟨u', hu'_norm.le, ?_⟩
    rw [abs_of_neg hneg] at hu'_val; linarith
  · push Not at hneg
    refine ⟨-u', by rw [norm_neg, hu'_norm], ?_⟩
    rw [abs_of_nonneg hneg] at hu'_val
    rw [map_neg]; linarith

private lemma exists_sub_eq_mul_fderiv {φ : X → ℝ} (hφ : Differentiable ℝ φ)
    (x w : X) {h : ℝ} (hh : 0 < h) :
    ∃ s ∈ Ioo (0 : ℝ) h, φ (x + h • w) - φ x = h * fderiv ℝ φ (x + s • w) w := by
  let f : ℝ → ℝ := fun s ↦ φ (x + s • w)
  let f' : ℝ → ℝ := fun s ↦ fderiv ℝ φ (x + s • w) w
  have hf_deriv (s : ℝ) : HasDerivAt f (f' s) s := by
    refine (hφ (x + s • w)).hasFDerivAt.comp_hasDerivAt s ?_
    convert (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const w) using 1 <;> [rfl; simp]
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope f f' hh
    (fun r _ ↦ (hf_deriv r).continuousAt.continuousWithinAt) (fun r _ ↦ hf_deriv r)
  rw [sub_zero] at hslope
  have hmul : f' s * h = f h - f 0 := (eq_div_iff hh.ne').mp hslope
  have hf0 : f 0 = φ x := by simp [f]
  rw [hf0] at hmul
  exact ⟨s, hs, by change f h - φ x = _; linarith⟩

private lemma continuous_sum_finset {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) {f : β → α → M}
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous fun a ↦ ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    simp_rw [Finset.sum_insert hbs]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma exists_path_pseudogradient {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {γ : C(Icc (0 : ℝ) 1, X)} {K : Set (Icc (0 : ℝ) 1)} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) (hK_int : ∀ t ∈ K, 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    {δ : ℝ} (hδ : 0 < δ) (hK_grad : ∀ t ∈ K, 2 * δ < ‖fderiv ℝ φ (γ t)‖) :
    ∃ w : C(Icc (0 : ℝ) 1, X),
      w ⟨0, by simp⟩ = 0 ∧ w ⟨1, by simp⟩ = 0 ∧ (∀ s : Icc (0 : ℝ) 1, ‖w s‖ ≤ 1) ∧
        ∀ s ∈ K, fderiv ℝ φ (γ s) (w s) < -2 * δ := by
  classical
  have hloc (t : Icc (0 : ℝ) 1) : ∃ (r : ℝ) (v : X), t ∈ K →
      0 < r ∧ r ≤ (t : ℝ) ∧ r ≤ 1 - (t : ℝ) ∧ ‖v‖ ≤ 1 ∧
        ∀ s : Icc (0 : ℝ) 1, dist s t < r → fderiv ℝ φ (γ s) v < -2 * δ := by
    by_cases ht : t ∈ K
    · obtain ⟨v, hv_norm, hv_lt⟩ := exists_unit_fderiv_lt_neg (by positivity) (hK_grad t ht)
      have hcont : Continuous fun s : Icc (0 : ℝ) 1 ↦ fderiv ℝ φ (γ s) v :=
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          (hφ.continuous_fderiv one_ne_zero)).comp γ.continuous
      have hopen : IsOpen {s : Icc (0 : ℝ) 1 | fderiv ℝ φ (γ s) v < -2 * δ} :=
        isOpen_lt hcont continuous_const
      obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
        Metric.isOpen_iff.mp hopen t (show fderiv ℝ φ (γ t) v < -2 * δ by linarith)
      obtain ⟨ht₀, ht₁⟩ := hK_int t ht
      refine ⟨min r₀ (min (t : ℝ) (1 - (t : ℝ))), v, fun _ ↦
        ⟨lt_min hr₀_pos (lt_min ht₀ (sub_pos.mpr ht₁)),
          (min_le_right _ _).trans (min_le_left _ _),
          (min_le_right _ _).trans (min_le_right _ _), hv_norm,
          fun s hs ↦ hr₀_sub (hs.trans_le (min_le_left _ _))⟩⟩
    · exact ⟨0, 0, fun h ↦ (ht h).elim⟩
  choose r v hrv using hloc
  obtain ⟨F₀, hF₀K, hF₀_fin, hF₀_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun t _ ↦ Metric.isOpen_ball (x := t) (ε := r t)) fun t ht ↦
      mem_biUnion ht (Metric.mem_ball_self (hrv t ht).1)
  let F : Finset (Icc (0 : ℝ) 1) := hF₀_fin.toFinset
  have hFK {t : Icc (0 : ℝ) 1} (htF : t ∈ F) : t ∈ K := hF₀K (hF₀_fin.mem_toFinset.mp htF)
  have hcov {s : Icc (0 : ℝ) 1} (hs : s ∈ K) : ∃ t ∈ F, s ∈ Metric.ball t (r t) := by
    obtain ⟨t, htF₀, hst⟩ := mem_iUnion₂.mp (hF₀_cov hs)
    exact ⟨t, hF₀_fin.mem_toFinset.mpr htF₀, hst⟩
  let ψ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → ℝ := fun t s ↦ max 0 (r t - dist s t)
  have hψ_cont (t : Icc (0 : ℝ) 1) : Continuous (ψ t) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hψ_nonneg (t s : Icc (0 : ℝ) 1) : 0 ≤ ψ t s := le_max_left _ _
  have hψ_zero {t : Icc (0 : ℝ) 1} (ht : t ∈ K) : ψ t ⟨0, by simp⟩ = 0 := by
    have hrt := (hrv t ht).2.1
    have hd : dist (⟨0, by simp⟩ : Icc (0 : ℝ) 1) t = (t : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg t.property.1]
    simp only [ψ, hd]; exact max_eq_left (by linarith)
  have hψ_one {t : Icc (0 : ℝ) 1} (ht : t ∈ K) : ψ t ⟨1, by simp⟩ = 0 := by
    have hrt := (hrv t ht).2.2.1
    have hd : dist (⟨1, by simp⟩ : Icc (0 : ℝ) 1) t = 1 - (t : ℝ) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    simp only [ψ, hd]; exact max_eq_left (by linarith)
  let S : Icc (0 : ℝ) 1 → ℝ := fun s ↦ ∑ t ∈ F, ψ t s
  have hS_cont : Continuous S := continuous_sum_finset F fun t _ ↦ hψ_cont t
  have hS_pos {s : Icc (0 : ℝ) 1} (hs : s ∈ K) : 0 < S s := by
    obtain ⟨t, htF, hst⟩ := hcov hs
    have hψ_pos : 0 < ψ t s := lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp hst))
    exact Finset.sum_pos' (fun i _ ↦ hψ_nonneg i s) ⟨t, htF, hψ_pos⟩
  obtain ⟨s₀, hs₀K, hs₀_min⟩ := hK_comp.exists_isMinOn hK_ne hS_cont.continuousOn
  let m : ℝ := S s₀
  have hm_pos : 0 < m := hS_pos hs₀K
  let denom : Icc (0 : ℝ) 1 → ℝ := fun s ↦ max m (S s)
  have hdenom_pos (s : Icc (0 : ℝ) 1) : 0 < denom s := hm_pos.trans_le (le_max_left _ _)
  have hdenom_cont : Continuous denom := continuous_const.max hS_cont
  let α : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → ℝ := fun t s ↦ ψ t s / denom s
  have hα_cont (t : Icc (0 : ℝ) 1) : Continuous (α t) :=
    (hψ_cont t).div hdenom_cont fun s ↦ (hdenom_pos s).ne'
  have hα_nonneg (t s : Icc (0 : ℝ) 1) : 0 ≤ α t s :=
    div_nonneg (hψ_nonneg t s) (hdenom_pos s).le
  have hα_sum_le (s : Icc (0 : ℝ) 1) : ∑ t ∈ F, α t s ≤ 1 := by
    rw [← Finset.sum_div]; exact (div_le_one (hdenom_pos s)).mpr (le_max_right m (S s))
  have hα_sum_eq {s : Icc (0 : ℝ) 1} (hs : s ∈ K) : ∑ t ∈ F, α t s = 1 := by
    have hden : denom s = S s := max_eq_right (hs₀_min hs)
    rw [← Finset.sum_div, hden, div_self (hS_pos hs).ne']
  let w : C(Icc (0 : ℝ) 1, X) :=
    ⟨fun s ↦ ∑ t ∈ F, α t s • v t,
      continuous_sum_finset F fun t _ ↦ (hα_cont t).smul continuous_const⟩
  refine ⟨w, ?_, ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · change ∑ t ∈ F, α t ⟨0, by simp⟩ • v t = 0
    refine Finset.sum_eq_zero fun t htF ↦ ?_
    simp only [α, hψ_zero (hFK htF), zero_div, zero_smul]
  · change ∑ t ∈ F, α t ⟨1, by simp⟩ • v t = 0
    refine Finset.sum_eq_zero fun t htF ↦ ?_
    simp only [α, hψ_one (hFK htF), zero_div, zero_smul]
  · calc ‖w s‖ = ‖∑ t ∈ F, α t s • v t‖ := rfl
      _ ≤ ∑ t ∈ F, ‖α t s • v t‖ := norm_sum_le F _
      _ = ∑ t ∈ F, α t s * ‖v t‖ := Finset.sum_congr rfl fun t _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nonneg t s)]
      _ ≤ ∑ t ∈ F, α t s := Finset.sum_le_sum fun t htF ↦ by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (hrv t (hFK htF)).2.2.2.1 (hα_nonneg t s)
      _ ≤ 1 := hα_sum_le s
  · have hmap : fderiv ℝ φ (γ s) (w s) = ∑ t ∈ F, α t s * fderiv ℝ φ (γ s) (v t) := by
      change fderiv ℝ φ (γ s) (∑ t ∈ F, α t s • v t) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, smul_eq_mul]
    obtain ⟨t₀, ht₀F, hst₀⟩ := hcov hs
    have hα_pos : 0 < α t₀ s :=
      div_pos (lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp hst₀))) (hdenom_pos s)
    have hlt : ∑ t ∈ F, α t s * fderiv ℝ φ (γ s) (v t) < ∑ t ∈ F, α t s * (-2 * δ) := by
      refine Finset.sum_lt_sum (fun t htF ↦ ?_) ⟨t₀, ht₀F, ?_⟩
      · rcases (hα_nonneg t s).eq_or_lt with h0 | hpos
        · simp [← h0]
        · have hψ_pos : 0 < ψ t s := (div_pos_iff_of_pos_right (hdenom_pos s)).mp hpos
          have hd : dist s t < r t := by
            have hlt' : 0 < r t - dist s t := by
              by_contra! hle
              exact hψ_pos.ne' (max_eq_left hle)
            linarith
          exact mul_le_mul_of_nonneg_left ((hrv t (hFK htF)).2.2.2.2 s hd).le hpos.le
      · exact mul_lt_mul_of_pos_left
          ((hrv t₀ (hFK ht₀F)).2.2.2.2 s (Metric.mem_ball.mp hst₀)) hα_pos
    rw [hmap]
    calc ∑ t ∈ F, α t s * fderiv ℝ φ (γ s) (v t)
        < ∑ t ∈ F, α t s * (-2 * δ) := hlt
      _ = (∑ t ∈ F, α t s) * (-2 * δ) := (Finset.sum_mul F (fun t ↦ α t s) (-2 * δ)).symm
      _ = -2 * δ := by rw [hα_sum_eq hs, one_mul]

private lemma exists_high_slice_small_fderiv_of_ekeland {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : X} {δ : ℝ} (hδ : 0 < δ) {γ : C(Icc (0 : ℝ) 1, X)}
    (hγ_mem : γ ∈ mountainPassPaths x₀ x₁) (hend : max (φ x₀) (φ x₁) < sweepoutSup φ γ - δ ^ 2)
    (hek : ∀ γ' ∈ mountainPassPaths x₀ x₁, sweepoutSup φ γ ≤ sweepoutSup φ γ' + δ * dist γ' γ) :
    ∃ t : Icc (0 : ℝ) 1, sweepoutSup φ γ - δ ^ 2 ≤ φ (γ t) ∧ ‖fderiv ℝ φ (γ t)‖ ≤ 2 * δ := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hφ_cont : Continuous φ := hφ.continuous
  by_contra! hgt
  let K : Set (Icc (0 : ℝ) 1) := {t | sweepoutSup φ γ - δ ^ 2 ≤ φ (γ t)}
  have hK_comp : IsCompact K :=
    (isClosed_le continuous_const (hφ_cont.comp γ.continuous)).isCompact
  have hK_ne : K.Nonempty := by
    obtain ⟨t_max, -, ht_max⟩ := exists_eq_sweepoutSup_of_compact hφ_cont γ
    exact ⟨t_max, by change sweepoutSup φ γ - δ ^ 2 ≤ φ (γ t_max); rw [ht_max]; nlinarith⟩
  rw [mem_mountainPassPaths_iff] at hγ_mem
  have hK_int (t : Icc (0 : ℝ) 1) (ht : t ∈ K) : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
    refine ⟨lt_of_le_of_ne t.property.1 fun h0 ↦ ?_, lt_of_le_of_ne t.property.2 fun h1 ↦ ?_⟩
    · have ht0 : t = ⟨0, by simp⟩ := Subtype.ext h0.symm
      have hφt : φ (γ t) = φ x₀ := by rw [ht0, hγ_mem.1]
      linarith [show sweepoutSup φ γ - δ ^ 2 ≤ φ (γ t) from ht, le_max_left (φ x₀) (φ x₁)]
    · have ht1 : t = ⟨1, by simp⟩ := Subtype.ext h1
      have hφt : φ (γ t) = φ x₁ := by rw [ht1, hγ_mem.2]
      linarith [show sweepoutSup φ γ - δ ^ 2 ≤ φ (γ t) from ht, le_max_right (φ x₀) (φ x₁)]
  obtain ⟨w, hw₀, hw₁, hw_norm, hw_desc⟩ :=
    exists_path_pseudogradient hφ hK_comp hK_ne hK_int hδ hgt
  let F : C(Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, X →L[ℝ] ℝ) :=
    ⟨fun p ↦ fderiv ℝ φ (γ p.1 + (p.2 : ℝ) • w p.1),
      (hφ.continuous_fderiv one_ne_zero).comp
        ((γ.continuous.comp continuous_fst).add
          ((continuous_subtypeVal.comp continuous_snd).smul (w.continuous.comp continuous_fst)))⟩
  let M : ℝ := max 1 ‖F‖
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨η_uc, hη_uc, huc⟩ := F.uniform_continuity (δ / 2) (half_pos hδ)
  let h : ℝ := min 1 (min (η_uc / 2) (min (δ ^ 2 / (4 * M)) (δ / 6)))
  have hh_pos : 0 < h :=
    lt_min zero_lt_one (lt_min (half_pos hη_uc) (lt_min (by positivity) (by positivity)))
  have hh_le_one : h ≤ 1 := min_le_left _ _
  have hh_lt_uc : h < η_uc :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη_uc))
  have hMh : M * h ≤ δ ^ 2 / 4 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hM_pos.le).trans_eq
    (by field_simp)
  have hδh : (3 / 2) * δ * h ≤ δ ^ 2 / 4 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (by positivity)).trans_eq (by ring)
  let γ_h : C(Icc (0 : ℝ) 1, X) :=
    ⟨fun t ↦ γ t + h • w t, γ.continuous.add (continuous_const.smul w.continuous)⟩
  have hγh_mem : γ_h ∈ mountainPassPaths x₀ x₁ := by
    rw [mem_mountainPassPaths_iff]; refine ⟨?_, ?_⟩
    · change γ ⟨0, by simp⟩ + h • w ⟨0, by simp⟩ = x₀; rw [hw₀, hγ_mem.1, smul_zero, add_zero]
    · change γ ⟨1, by simp⟩ + h • w ⟨1, by simp⟩ = x₁; rw [hw₁, hγ_mem.2, smul_zero, add_zero]
  have hγh_dist : dist γ_h γ ≤ h := (ContinuousMap.dist_le hh_pos.le).mpr fun t ↦ by
    rw [dist_eq_norm]
    calc ‖γ_h t - γ t‖ = ‖h • w t‖ := by
          change ‖(γ t + h • w t) - γ t‖ = _; rw [add_sub_cancel_left]
      _ = h * ‖w t‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
      _ ≤ h := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw_norm t) hh_pos.le
  have hslice (t : Icc (0 : ℝ) 1) : φ (γ_h t) ≤ sweepoutSup φ γ - (3 / 2) * δ * h := by
    obtain ⟨s, hs, hmvt⟩ := exists_sub_eq_mul_fderiv hφ_diff (γ t) (w t) hh_pos
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans hh_le_one⟩
    by_cases ht : t ∈ K
    · have hp_dist : dist ((t, ⟨s, hs_mem⟩) : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1)
          (t, ⟨0, by simp⟩) < η_uc := by
        rw [Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq, sub_zero,
          abs_of_pos hs.1, max_eq_right hs.1.le]
        exact hs.2.trans hh_lt_uc
      have hdiff_df : ‖fderiv ℝ φ (γ t + s • w t) - fderiv ℝ φ (γ t)‖ < δ / 2 := by
        simpa only [F, ContinuousMap.coe_mk, zero_smul, add_zero, dist_eq_norm] using huc hp_dist
      have herr : |(fderiv ℝ φ (γ t + s • w t) - fderiv ℝ φ (γ t)) (w t)| ≤ δ / 2 := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (by simpa only [mul_one] using
            mul_le_mul hdiff_df.le (hw_norm t) (norm_nonneg _) (by positivity))
      have hdesc_s : fderiv ℝ φ (γ t + s • w t) (w t) ≤ -(3 / 2) * δ := by
        have hsub : fderiv ℝ φ (γ t + s • w t) (w t) =
            fderiv ℝ φ (γ t) (w t) + (fderiv ℝ φ (γ t + s • w t) - fderiv ℝ φ (γ t)) (w t) := by
          simp
        linarith [hw_desc t ht, (abs_le.mp herr).2]
      have hφ_le := le_sweepoutSup (bddAbove_range_comp_of_compact hφ_cont γ) t
      have hstep := mul_le_mul_of_nonneg_left hdesc_s hh_pos.le
      change φ (γ t + h • w t) ≤ _; linarith
    · have hlt : φ (γ t) < sweepoutSup φ γ - δ ^ 2 := not_le.mp ht
      have hF_norm : ‖fderiv ℝ φ (γ t + s • w t)‖ ≤ M :=
        (F.norm_coe_le_norm (t, ⟨s, hs_mem⟩)).trans (le_max_right 1 ‖F‖)
      have hbd : |fderiv ℝ φ (γ t + s • w t) (w t)| ≤ M := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (by simpa only [mul_one] using
            mul_le_mul hF_norm (hw_norm t) (norm_nonneg _) hM_pos.le)
      have hstep : h * fderiv ℝ φ (γ t + s • w t) (w t) ≤ M * h :=
        (mul_le_mul_of_nonneg_left (abs_le.mp hbd).2 hh_pos.le).trans_eq (mul_comm h M)
      change φ (γ t + h • w t) ≤ _; linarith [sq_pos_of_pos hδ]
  have hsup_le : sweepoutSup φ γ_h ≤ sweepoutSup φ γ - (3 / 2) * δ * h := sweepoutSup_le hslice
  nlinarith [hek γ_h hγh_mem, mul_le_mul_of_nonneg_left hγh_dist hδ.le]

variable [CompleteSpace X]

/-- **Banach-space quantitative strict min-max `ε`-critical theorem.** Let `X` be a real Banach
space and `φ : X → ℝ` be `C¹`. If `max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁`, then for every
`ε > 0` there exists `x : X` with `|φ x - mountainPassLevel φ x₀ x₁| ≤ ε` and
`‖fderiv ℝ φ x‖ ≤ ε`. -/
theorem exists_approx_critical_of_lt_mountainPassLevel_banach {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : X} (hc : max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X, |φ x - mountainPassLevel φ x₀ x₁| ≤ ε ∧ ‖fderiv ℝ φ x‖ ≤ ε := by
  set c := mountainPassLevel φ x₀ x₁
  set Γ := mountainPassPaths x₀ x₁
  let S : C(Icc (0 : ℝ) 1, X) → ℝ := fun γ ↦ sweepoutSup φ γ
  have hgap : 0 < c - max (φ x₀) (φ x₁) := sub_pos.mpr hc
  let δ : ℝ := min (1 / 2) (min (ε / 2) ((c - max (φ x₀) (φ x₁)) / 4))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hε) (by positivity))
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have h2δ_le : 2 * δ ≤ ε := by
    linarith [(min_le_right (1 / 2) (min (ε / 2) ((c - max (φ x₀) (φ x₁)) / 4))).trans
      (min_le_left _ _)]
  have hδ_gap : δ ≤ (c - max (φ x₀) (φ x₁)) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδ2_le_ε : δ ^ 2 ≤ ε := by nlinarith
  have hδ2_lt : δ ^ 2 < c - max (φ x₀) (φ x₁) := by nlinarith
  have hbdd : BddBelow (S '' Γ) := bddBelow_image_sweepoutSup_mountainPassPaths hφ.continuous x₀ x₁
  obtain ⟨γ₀, hγ₀_approx, -⟩ := exists_isApproxMinOn (mountainPassPaths_nonempty x₀ x₁) hbdd hδ2_pos
  obtain ⟨γ, hγ_mem, hγ_le, -, hγ_strict⟩ := ekeland_on_isClosed
    (isClosed_mountainPassPaths x₀ x₁)
    ((continuous_sweepoutSup hφ.continuous).lowerSemicontinuous.lowerSemicontinuousOn Γ)
    hbdd hδ2_pos hδ hγ₀_approx.mem hγ₀_approx.le_sInf_add
  have hdiv : δ ^ 2 / δ = δ := by rw [sq, mul_div_cancel_right₀ δ hδ.ne']
  have hSγ_upper : S γ ≤ c + δ ^ 2 := by
    have h₁ : S γ₀ ≤ c + δ ^ 2 := hγ₀_approx.le_sInf_add
    linarith [mul_nonneg (show 0 ≤ δ ^ 2 / δ by positivity) (dist_nonneg (x := γ) (y := γ₀))]
  have hSγ_lower : c ≤ S γ := mountainPassLevel_le_sweepoutSup hφ.continuous hγ_mem
  have hek : ∀ γ' ∈ Γ, S γ ≤ S γ' + δ * dist γ' γ := fun γ' hγ' ↦ by
    rcases eq_or_ne γ' γ with rfl | hne
    · simp
    · have hst := hγ_strict γ' hγ' hne; rw [hdiv] at hst; exact hst.le
  obtain ⟨t, ht_high, ht_grad⟩ :=
    exists_high_slice_small_fderiv_of_ekeland hφ hδ hγ_mem (by linarith) hek
  have ht_upper : φ (γ t) ≤ S γ := le_sweepoutSup (bddAbove_range_comp_of_compact hφ.continuous γ) t
  exact ⟨γ t, abs_le.mpr ⟨by linarith, by linarith⟩, ht_grad.trans h2δ_le⟩

/-- **Banach-space strict min-max Palais--Smale existence theorem.** Every `C¹` functional
`φ : X → ℝ` on a real Banach space `X` satisfying `max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁`
admits a Palais--Smale sequence at level `mountainPassLevel φ x₀ x₁`. -/
theorem exists_isPalaisSmaleSeqAt_mountainPassLevel_banach {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : X} (hc : max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁) :
    ∃ u : ℕ → X, IsPalaisSmaleSeqAt φ (mountainPassLevel φ x₀ x₁) u := by
  choose u hu_val hu_df using fun n : ℕ ↦
    exists_approx_critical_of_lt_mountainPassLevel_banach hφ hc (ε := ((n : ℝ) + 1)⁻¹)
      (inv_pos.mpr (by positivity))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  refine ⟨u, isPalaisSmaleSeqAt_iff.mpr ⟨?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) hu_df⟩⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ norm_nonneg _)
    (fun n ↦ by simpa only [Function.comp_apply, Real.norm_eq_abs] using hu_val n)

/-- **Banach-space sphere-barrier Palais--Smale existence theorem.** On a real Banach space `X`,
under a strict sphere barrier `max (φ x₀) (φ x₁) < α ≤ φ` on `{x | ‖x - x₀‖ = r}` with
`0 < r < ‖x₁ - x₀‖`, `φ` satisfies `α ≤ mountainPassLevel φ x₀ x₁` and admits a Palais--Smale
sequence at `mountainPassLevel φ x₀ x₁`. -/
theorem exists_isPalaisSmaleSeqAt_of_sphere_barrier_banach {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : X} {r α : ℝ} (hr₀ : 0 < r) (hr₁ : r < ‖x₁ - x₀‖)
    (hα : max (φ x₀) (φ x₁) < α) (hsphere : ∀ x : X, ‖x - x₀‖ = r → α ≤ φ x) :
    α ≤ mountainPassLevel φ x₀ x₁ ∧
      ∃ u : ℕ → X, IsPalaisSmaleSeqAt φ (mountainPassLevel φ x₀ x₁) u := by
  have hle := le_mountainPassLevel_of_sphere_le hφ.continuous hr₀.le hr₁.le hsphere
  exact ⟨hle, exists_isPalaisSmaleSeqAt_mountainPassLevel_banach hφ (hα.trans_le hle)⟩

/-- **Banach-space critical-point attainment under levelwise Palais--Smale.** On a real Banach
space `X`, if `max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁` and `φ` satisfies `IsPalaisSmaleAt`
at `mountainPassLevel φ x₀ x₁`, then `φ` attains a critical point distinct from `x₀` and `x₁` at
that level. -/
theorem exists_critical_mountainPassLevel_of_isPalaisSmaleAt_banach {φ : X → ℝ}
    (hφ : ContDiff ℝ 1 φ) {x₀ x₁ : X} (hc : max (φ x₀) (φ x₁) < mountainPassLevel φ x₀ x₁)
    (hps : IsPalaisSmaleAt φ (mountainPassLevel φ x₀ x₁)) :
    ∃ x_star : X, φ x_star = mountainPassLevel φ x₀ x₁ ∧ fderiv ℝ φ x_star = 0 ∧
      x_star ≠ x₀ ∧ x_star ≠ x₁ := by
  obtain ⟨u, hu⟩ := exists_isPalaisSmaleSeqAt_mountainPassLevel_banach hφ hc
  obtain ⟨x_star, σ, hσ, hlim⟩ := isPalaisSmaleAt_iff.mp hps u hu
  have hval : φ x_star = mountainPassLevel φ x₀ x₁ :=
    tendsto_nhds_unique ((hφ.continuous.tendsto x_star).comp hlim)
      (hu.tendsto_apply.comp hσ.tendsto_atTop)
  have hdf : fderiv ℝ φ x_star = 0 :=
    tendsto_nhds_unique (((hφ.continuous_fderiv one_ne_zero).tendsto x_star).comp hlim)
      (hu.tendsto_fderiv.comp hσ.tendsto_atTop)
  exact ⟨x_star, hval, hdf,
    fun h ↦ by subst h; linarith [le_max_left (φ x_star) (φ x₁)],
    fun h ↦ by subst h; linarith [le_max_right (φ x₀) (φ x_star)]⟩

/-- **Ambrosetti--Rabinowitz mountain pass theorem on real Banach spaces.** Let `X` be a real
Banach space and `φ : X → ℝ` be `C¹`. Suppose `0 < r < ‖x₁ - x₀‖`, `max (φ x₀) (φ x₁) < α`,
`∀ x, ‖x - x₀‖ = r → α ≤ φ x`, and `IsPalaisSmaleAt φ (mountainPassLevel φ x₀ x₁)`. Then
`α ≤ mountainPassLevel φ x₀ x₁` and `φ` attains a critical point `x_star` at
`mountainPassLevel φ x₀ x₁` with `x_star ≠ x₀` and `x_star ≠ x₁`. -/
theorem ambrosetti_rabinowitz_mountain_pass_banach {φ : X → ℝ} (hφ : ContDiff ℝ 1 φ)
    {x₀ x₁ : X} {r α : ℝ} (hr₀ : 0 < r) (hr₁ : r < ‖x₁ - x₀‖) (hα : max (φ x₀) (φ x₁) < α)
    (hsphere : ∀ x : X, ‖x - x₀‖ = r → α ≤ φ x)
    (hps : IsPalaisSmaleAt φ (mountainPassLevel φ x₀ x₁)) :
    α ≤ mountainPassLevel φ x₀ x₁ ∧
      ∃ x_star : X, φ x_star = mountainPassLevel φ x₀ x₁ ∧ fderiv ℝ φ x_star = 0 ∧
        x_star ≠ x₀ ∧ x_star ≠ x₁ := by
  have hle := le_mountainPassLevel_of_sphere_le hφ.continuous hr₀.le hr₁.le hsphere
  exact ⟨hle, exists_critical_mountainPassLevel_of_isPalaisSmaleAt_banach hφ (hα.trans_le hle) hps⟩

/-- Global `TauCeti.IsPalaisSmale` specialization of
`TauCeti.ambrosetti_rabinowitz_mountain_pass_banach`. -/
theorem IsPalaisSmale.ambrosetti_rabinowitz_mountain_pass_banach {φ : X → ℝ}
    (hps : IsPalaisSmale φ) (hφ : ContDiff ℝ 1 φ) {x₀ x₁ : X} {r α : ℝ} (hr₀ : 0 < r)
    (hr₁ : r < ‖x₁ - x₀‖) (hα : max (φ x₀) (φ x₁) < α)
    (hsphere : ∀ x : X, ‖x - x₀‖ = r → α ≤ φ x) :
    α ≤ mountainPassLevel φ x₀ x₁ ∧
      ∃ x_star : X, φ x_star = mountainPassLevel φ x₀ x₁ ∧ fderiv ℝ φ x_star = 0 ∧
        x_star ≠ x₀ ∧ x_star ≠ x₁ :=
  TauCeti.ambrosetti_rabinowitz_mountain_pass_banach hφ hr₀ hr₁ hα hsphere
    (hps.isPalaisSmaleAt (mountainPassLevel φ x₀ x₁))

end BanachMountainPass

/-! ### Non-Hilbert Banach-space positive and negative witnesses -/

section NonHilbertWitnesses

private lemma norm_lInf_fin_two (x : WithLp ∞ (Fin 2 → ℝ)) :
    ‖x‖ = max |x 0| |x 1| := by
  rw [PiLp.norm_eq_ciSup]
  simp only [Real.norm_eq_abs]
  apply le_antisymm
  · refine ciSup_le fun i ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_ciSup (f := fun i : Fin 2 ↦ |x i|) (Set.finite_range _).bddAbove (0 : Fin 2))
      (le_ciSup (f := fun i : Fin 2 ↦ |x i|) (Set.finite_range _).bddAbove (1 : Fin 2))

private noncomputable def lInfProj (i : Fin 2) : WithLp ∞ (Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma lInfProj_apply (i : Fin 2) (x : WithLp ∞ (Fin 2 → ℝ)) : lInfProj i x = x i := rfl

/-- The Banach space `WithLp ∞ (Fin 2 → ℝ)` fails the parallelogram identity and therefore does not
arise from any inner product space structure compatible with its norm. -/
theorem not_parallelogram_law_lInf_fin_two :
    ∃ x y : WithLp ∞ (Fin 2 → ℝ),
      ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≠ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine ⟨WithLp.toLp ∞ ![1, 0], WithLp.toLp ∞ ![0, 1], ?_⟩
  have h1 : ‖(WithLp.toLp ∞ ![1, 0] : WithLp ∞ (Fin 2 → ℝ))‖ = 1 := by
    rw [norm_lInf_fin_two]; norm_num
  have h2 : ‖(WithLp.toLp ∞ ![0, 1] : WithLp ∞ (Fin 2 → ℝ))‖ = 1 := by
    rw [norm_lInf_fin_two]; norm_num
  have hadd : ‖(WithLp.toLp ∞ ![1, 0] + WithLp.toLp ∞ ![0, 1] : WithLp ∞ (Fin 2 → ℝ))‖ = 1 := by
    rw [norm_lInf_fin_two]; norm_num
  have hsub : ‖(WithLp.toLp ∞ ![1, 0] - WithLp.toLp ∞ ![0, 1] : WithLp ∞ (Fin 2 → ℝ))‖ = 1 := by
    rw [norm_lInf_fin_two]; norm_num
  rw [h1, h2, hadd, hsub]; norm_num

/-- Planar double-well potential `φ(x, y) = (x² - 1)² + y²` on the non-Hilbert Banach space
`WithLp ∞ (Fin 2 → ℝ)`. -/
def doubleWellPotentialLInf (x : WithLp ∞ (Fin 2 → ℝ)) : ℝ := (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2

/-- Definitional equality expanding `TauCeti.doubleWellPotentialLInf`. -/
theorem doubleWellPotentialLInf_def (x : WithLp ∞ (Fin 2 → ℝ)) :
    doubleWellPotentialLInf x = (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2 := rfl

@[simp, grind =] theorem doubleWellPotentialLInf_apply (x : WithLp ∞ (Fin 2 → ℝ)) :
    doubleWellPotentialLInf x = (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2 := rfl

/-- Left global-minimum well `(-1, 0)` of `TauCeti.doubleWellPotentialLInf`. -/
noncomputable def doubleWellLeftLInf : WithLp ∞ (Fin 2 → ℝ) := WithLp.toLp ∞ ![-1, 0]

/-- Definitional equality expanding `TauCeti.doubleWellLeftLInf`. -/
theorem doubleWellLeftLInf_def : doubleWellLeftLInf = WithLp.toLp ∞ ![-1, 0] := rfl

@[simp, grind =] theorem doubleWellLeftLInf_zero : doubleWellLeftLInf 0 = -1 := rfl

@[simp, grind =] theorem doubleWellLeftLInf_one : doubleWellLeftLInf 1 = 0 := rfl

/-- Right global-minimum well `(1, 0)` of `TauCeti.doubleWellPotentialLInf`. -/
noncomputable def doubleWellRightLInf : WithLp ∞ (Fin 2 → ℝ) := WithLp.toLp ∞ ![1, 0]

/-- Definitional equality expanding `TauCeti.doubleWellRightLInf`. -/
theorem doubleWellRightLInf_def : doubleWellRightLInf = WithLp.toLp ∞ ![1, 0] := rfl

@[simp, grind =] theorem doubleWellRightLInf_zero : doubleWellRightLInf 0 = 1 := rfl

@[simp, grind =] theorem doubleWellRightLInf_one : doubleWellRightLInf 1 = 0 := rfl

/-- `TauCeti.doubleWellPotentialLInf` is smooth (`C^∞`) on `WithLp ∞ (Fin 2 → ℝ)`. -/
theorem contDiff_doubleWellPotentialLInf : ContDiff ℝ ∞ doubleWellPotentialLInf :=
  ((((lInfProj 0).contDiff.pow 2).sub contDiff_const).pow 2).add ((lInfProj 1).contDiff.pow 2)

/-- `TauCeti.doubleWellPotentialLInf` satisfies the global Palais--Smale condition on
`WithLp ∞ (Fin 2 → ℝ)`. -/
theorem isPalaisSmale_doubleWellPotentialLInf : IsPalaisSmale doubleWellPotentialLInf := by
  refine isPalaisSmale_of_bounded_sublevels fun c ↦ ⟨max 0 c + 2, fun x hx ↦ ?_⟩
  let C : ℝ := max 0 c
  have hC₀ : 0 ≤ C := le_max_left 0 c
  have hleC : (x 0 ^ 2 - 1) ^ 2 + x 1 ^ 2 ≤ C := hx.trans (le_max_right 0 c)
  have hx0_sq : x 0 ^ 2 ≤ (C + 2) ^ 2 := by
    nlinarith [sq_nonneg (x 0 ^ 2 - 1 - 1 / 2), sq_nonneg (x 1)]
  have hx1_sq : x 1 ^ 2 ≤ (C + 2) ^ 2 := by nlinarith [sq_nonneg (x 0 ^ 2 - 1)]
  rw [norm_lInf_fin_two]
  refine max_le ?_ ?_
  · rw [← sq_abs] at hx0_sq; nlinarith [abs_nonneg (x 0)]
  · rw [← sq_abs] at hx1_sq; nlinarith [abs_nonneg (x 1)]

/-- The `ℓ^∞` distance between `doubleWellRightLInf` and `doubleWellLeftLInf` equals `2`. -/
theorem norm_doubleWellRightLInf_sub_doubleWellLeftLInf :
    ‖doubleWellRightLInf - doubleWellLeftLInf‖ = 2 := by
  rw [norm_lInf_fin_two]; norm_num

/-- Sharp `ℓ^∞` sphere barrier: `1 ≤ doubleWellPotentialLInf x` whenever
`‖x - doubleWellLeftLInf‖ = 1`. -/
theorem one_le_doubleWellPotentialLInf_of_norm_sub_eq_one {x : WithLp ∞ (Fin 2 → ℝ)}
    (hx : ‖x - doubleWellLeftLInf‖ = 1) : 1 ≤ doubleWellPotentialLInf x := by
  rw [norm_lInf_fin_two] at hx
  have hcoord : max |x 0 + 1| |x 1| = 1 := by
    simpa only [PiLp.sub_apply, doubleWellLeftLInf_zero, doubleWellLeftLInf_one, sub_neg_eq_add,
      sub_zero] using hx
  rw [doubleWellPotentialLInf_apply]
  rcases max_choice |x 0 + 1| |x 1| with h0 | h1
  · rw [h0] at hcoord
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hcoord with hx0 | hx0
    · have : x 0 = 0 := by linarith
      rw [this]; nlinarith [sq_nonneg (x 1)]
    · have : x 0 = -2 := by linarith
      rw [this]; nlinarith [sq_nonneg (x 1)]
  · rw [h1] at hcoord
    have hx1 : x 1 ^ 2 = 1 := by rw [← sq_abs, hcoord]; norm_num
    nlinarith [sq_nonneg (x 0 ^ 2 - 1)]

/-- Exact mountain-pass value on `WithLp ∞ (Fin 2 → ℝ)`:
`mountainPassLevel doubleWellPotentialLInf doubleWellLeftLInf doubleWellRightLInf = 1`. -/
theorem mountainPassLevel_doubleWellPotentialLInf :
    mountainPassLevel doubleWellPotentialLInf doubleWellLeftLInf doubleWellRightLInf = 1 := by
  refine le_antisymm ?_
    (le_mountainPassLevel_of_sphere_le contDiff_doubleWellPotentialLInf.continuous
      zero_le_one (by rw [norm_doubleWellRightLInf_sub_doubleWellLeftLInf]; norm_num)
      fun _ hx ↦ one_le_doubleWellPotentialLInf_of_norm_sub_eq_one hx)
  refine (mountainPassLevel_le_sweepoutSup_segment contDiff_doubleWellPotentialLInf.continuous
    doubleWellLeftLInf doubleWellRightLInf).trans (sweepoutSup_le fun t ↦ ?_)
  have ht₀ : 0 ≤ (t : ℝ) := t.property.1
  have ht₁ : (t : ℝ) ≤ 1 := t.property.2
  have hcoord₀ : (mountainPassSegment doubleWellLeftLInf doubleWellRightLInf t) 0 =
      2 * (t : ℝ) - 1 := by
    simp [mountainPassSegment_apply]; ring
  have hcoord₁ : (mountainPassSegment doubleWellLeftLInf doubleWellRightLInf t) 1 = 0 := by
    simp [mountainPassSegment_apply]
  change doubleWellPotentialLInf (mountainPassSegment doubleWellLeftLInf doubleWellRightLInf t) ≤ 1
  simp only [doubleWellPotentialLInf_apply, hcoord₀, hcoord₁]
  set u : ℝ := (2 * (t : ℝ) - 1) ^ 2
  have hu₀ : 0 ≤ u := sq_nonneg _
  have hu₁ : u ≤ 1 := by simp only [u]; nlinarith
  nlinarith

/-- Positive non-Hilbert Banach-space mountain-pass witness: `TauCeti.doubleWellPotentialLInf` on
`WithLp ∞ (Fin 2 → ℝ)` attains a saddle critical point at level `1` distinct from both wells,
obtained directly via `TauCeti.IsPalaisSmale.ambrosetti_rabinowitz_mountain_pass_banach`. -/
theorem exists_mountainPass_critical_doubleWellPotentialLInf :
    ∃ x_star : WithLp ∞ (Fin 2 → ℝ),
      doubleWellPotentialLInf x_star = 1 ∧ fderiv ℝ doubleWellPotentialLInf x_star = 0 ∧
        x_star ≠ doubleWellLeftLInf ∧ x_star ≠ doubleWellRightLInf := by
  obtain ⟨-, x_star, hval, hdf, hne₀, hne₁⟩ :=
    isPalaisSmale_doubleWellPotentialLInf.ambrosetti_rabinowitz_mountain_pass_banach
      (contDiff_doubleWellPotentialLInf.of_le (by simp)) (r := 1) (α := 1) zero_lt_one
      (by rw [norm_doubleWellRightLInf_sub_doubleWellLeftLInf]; norm_num)
      (by simp [doubleWellPotentialLInf_apply])
      (fun _ hx ↦ one_le_doubleWellPotentialLInf_of_norm_sub_eq_one hx)
  exact ⟨x_star, hval.trans mountainPassLevel_doubleWellPotentialLInf, hdf, hne₀, hne₁⟩

/-- **Brezis--Nirenberg polynomial potential** `ψ(x, y) = x² + (1 - x)³ y²` on the non-Hilbert
Banach space `WithLp ∞ (Fin 2 → ℝ)`. -/
def brezisNirenbergPotentialLInf (x : WithLp ∞ (Fin 2 → ℝ)) : ℝ :=
  x 0 ^ 2 + (1 - x 0) ^ 3 * x 1 ^ 2

/-- Definitional equality expanding `TauCeti.brezisNirenbergPotentialLInf`. -/
theorem brezisNirenbergPotentialLInf_def (x : WithLp ∞ (Fin 2 → ℝ)) :
    brezisNirenbergPotentialLInf x = x 0 ^ 2 + (1 - x 0) ^ 3 * x 1 ^ 2 := rfl

@[simp, grind =] theorem brezisNirenbergPotentialLInf_apply (x : WithLp ∞ (Fin 2 → ℝ)) :
    brezisNirenbergPotentialLInf x = x 0 ^ 2 + (1 - x 0) ^ 3 * x 1 ^ 2 := rfl

/-- Second mountain-pass endpoint `z₁ = (2, 2)` for `TauCeti.brezisNirenbergPotentialLInf`. -/
noncomputable def brezisNirenbergEndpointLInf : WithLp ∞ (Fin 2 → ℝ) := WithLp.toLp ∞ ![2, 2]

/-- Definitional equality expanding `TauCeti.brezisNirenbergEndpointLInf`. -/
theorem brezisNirenbergEndpointLInf_def :
    brezisNirenbergEndpointLInf = WithLp.toLp ∞ ![2, 2] := rfl

@[simp, grind =] theorem brezisNirenbergEndpointLInf_zero : brezisNirenbergEndpointLInf 0 = 2 := rfl

@[simp, grind =] theorem brezisNirenbergEndpointLInf_one : brezisNirenbergEndpointLInf 1 = 2 := rfl

/-- `TauCeti.brezisNirenbergPotentialLInf` is smooth (`C^∞`) on `WithLp ∞ (Fin 2 → ℝ)`. -/
theorem contDiff_brezisNirenbergPotentialLInf : ContDiff ℝ ∞ brezisNirenbergPotentialLInf :=
  ((lInfProj 0).contDiff.pow 2).add
    (((contDiff_const.sub (lInfProj 0).contDiff).pow 3).mul ((lInfProj 1).contDiff.pow 2))

/-- `ℓ^∞` sphere barrier `1 / 32 ≤ brezisNirenbergPotentialLInf x` whenever `‖x - 0‖ = 1 / 2`. -/
theorem one_div_thirty_two_le_brezisNirenbergPotentialLInf_of_norm_sub_eq_half
    {x : WithLp ∞ (Fin 2 → ℝ)} (hx : ‖x - 0‖ = 1 / 2) :
    1 / 32 ≤ brezisNirenbergPotentialLInf x := by
  rw [sub_zero, norm_lInf_fin_two] at hx
  have hx0_le : |x 0| ≤ 1 / 2 := (le_max_left _ _).trans_eq hx
  have hsub : 1 / 2 ≤ 1 - x 0 := by linarith [(abs_le.mp hx0_le).2]
  have hcube : (1 / 8 : ℝ) ≤ (1 - x 0) ^ 3 :=
    (by norm_num : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3).trans_le
      (pow_le_pow_left₀ (by norm_num) hsub 3)
  rw [brezisNirenbergPotentialLInf_apply]
  rcases max_choice |x 0| |x 1| with h0 | h1
  · rw [h0] at hx
    have hx0_sq : x 0 ^ 2 = 1 / 4 := by rw [← sq_abs, hx]; norm_num
    nlinarith [sq_nonneg (x 1)]
  · rw [h1] at hx
    have hx1_sq : x 1 ^ 2 = 1 / 4 := by rw [← sq_abs, hx]; norm_num
    nlinarith [sq_nonneg (x 0)]

private lemma hasFDerivAt_brezisNirenbergPotentialLInf (x : WithLp ∞ (Fin 2 → ℝ)) :
    HasFDerivAt brezisNirenbergPotentialLInf
      ((2 * x 0 - 3 * (1 - x 0) ^ 2 * x 1 ^ 2) • lInfProj 0 +
        (2 * (1 - x 0) ^ 3 * x 1) • lInfProj 1) x := by
  have hp₀ := (lInfProj 0).hasFDerivAt (x := x)
  have hp₁ := (lInfProj 1).hasFDerivAt (x := x)
  convert (hp₀.pow 2).add ((((hasFDerivAt_const 1 x).sub hp₀).pow 3).mul (hp₁.pow 2)) using 1
  · ext v; simp [lInfProj_apply]
  · ext v; simp [lInfProj_apply, smul_eq_mul]; ring

/-- The origin `0` is the unique critical point of `TauCeti.brezisNirenbergPotentialLInf`. -/
@[simp] theorem fderiv_brezisNirenbergPotentialLInf_eq_zero_iff {x : WithLp ∞ (Fin 2 → ℝ)} :
    fderiv ℝ brezisNirenbergPotentialLInf x = 0 ↔ x = 0 := by
  rw [(hasFDerivAt_brezisNirenbergPotentialLInf x).fderiv]
  refine ⟨fun h ↦ ?_, fun hx ↦ by subst hx; ext v; simp⟩
  have h₀ := DFunLike.congr_fun h (WithLp.toLp ∞ ![1, 0])
  have h₁ := DFunLike.congr_fun h (WithLp.toLp ∞ ![0, 1])
  simp only [add_apply, smul_apply, zero_apply, lInfProj_apply, smul_eq_mul] at h₀ h₁
  change (2 * x 0 - 3 * (1 - x 0) ^ 2 * x 1 ^ 2) * 1 + 2 * (1 - x 0) ^ 3 * x 1 * 0 = 0 at h₀
  change (2 * x 0 - 3 * (1 - x 0) ^ 2 * x 1 ^ 2) * 0 + 2 * (1 - x 0) ^ 3 * x 1 * 1 = 0 at h₁
  have hprod : (1 - x 0) ^ 3 * x 1 = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hcube | hx1
  · have hx0_eq : x 0 = 1 := by linarith [eq_zero_of_pow_eq_zero hcube]
    rw [hx0_eq] at h₀; norm_num at h₀
  · rw [hx1] at h₀
    have hx0 : x 0 = 0 := by linarith
    ext i; fin_cases i <;> simp [hx0, hx1]

/-- Negative non-Hilbert Banach-space witness: `TauCeti.brezisNirenbergPotentialLInf` satisfies the
strict sphere barrier on `WithLp ∞ (Fin 2 → ℝ)` (hence admits a Palais--Smale sequence at its
mountain-pass level) yet fails `IsPalaisSmaleAt` at that level because its unique critical point is
`0` with value `0 < 1 / 32`. -/
theorem not_isPalaisSmaleAt_brezisNirenbergPotentialLInf :
    (∃ u : ℕ → WithLp ∞ (Fin 2 → ℝ),
      IsPalaisSmaleSeqAt brezisNirenbergPotentialLInf
        (mountainPassLevel brezisNirenbergPotentialLInf 0 brezisNirenbergEndpointLInf) u) ∧
    ¬ IsPalaisSmaleAt brezisNirenbergPotentialLInf
      (mountainPassLevel brezisNirenbergPotentialLInf 0 brezisNirenbergEndpointLInf) := by
  have hdist : (1 / 2 : ℝ) < ‖brezisNirenbergEndpointLInf - 0‖ := by
    rw [sub_zero, norm_lInf_fin_two]; norm_num
  have hα : max (brezisNirenbergPotentialLInf 0)
      (brezisNirenbergPotentialLInf brezisNirenbergEndpointLInf) < 1 / 32 := by
    norm_num [brezisNirenbergPotentialLInf_apply]
  obtain ⟨hle, hps_seq⟩ := exists_isPalaisSmaleSeqAt_of_sphere_barrier_banach
    (contDiff_brezisNirenbergPotentialLInf.of_le (by simp)) (r := 1 / 2) (α := 1 / 32)
    (by norm_num) hdist hα
    (fun _ hx ↦ one_div_thirty_two_le_brezisNirenbergPotentialLInf_of_norm_sub_eq_half hx)
  refine ⟨hps_seq, fun hps ↦ ?_⟩
  obtain ⟨-, x_star, hval, hdf, -, -⟩ := ambrosetti_rabinowitz_mountain_pass_banach
    (contDiff_brezisNirenbergPotentialLInf.of_le (by simp)) (r := 1 / 2) (α := 1 / 32)
    (by norm_num) hdist hα
    (fun _ hx ↦ one_div_thirty_two_le_brezisNirenbergPotentialLInf_of_norm_sub_eq_half hx) hps
  rw [fderiv_brezisNirenbergPotentialLInf_eq_zero_iff.mp hdf] at hval
  simp only [brezisNirenbergPotentialLInf_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, one_pow, mul_zero, add_zero] at hval
  linarith

end NonHilbertWitnesses

end TauCeti
