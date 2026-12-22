/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WolffDenjoy.KoenigsSector

import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Extremal Hyperbolic Rates: UHP and Disk Koenigs Criteria

Builds on `PaperLib.Analysis.Complex.WolffDenjoy.ConformalChart`,
`PaperLib.Analysis.Complex.WolffDenjoy.HerglotzRate`, and
`PaperLib.Analysis.Complex.WolffDenjoy.KoenigsSector` to establish the Koenigs linearization
characterization of extremal hyperbolic rates (Cruz-Zamorano–Zarvalis):

1. **Cruz-Zamorano–Zarvalis UHP Koenigs Criterion**
   (`Complex.uhp_extremalRate_iff_koenigs_nontangentialLimit`):
   via local inversion of the canonical Koenigs map `Ψ` in sectors `uhpSector M` and Nevanlinna
   rigidity (`λ`-commuting Pick functions are `z ↦ b * z` for `b > 0`), *any* holomorphic Koenigs
   linearizer `H : {w | 0 < w.im} → {w | 0 < w.im}` (`H (f w) = lam * H w`) satisfies
   `∃ L ≠ 0, ∀ c > 0, Tendsto (fun w ↦ H w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 L)`
   if and only if `f` has an extremal hyperbolic rate.
2. **Unit-disc Koenigs transfer and concrete witnesses**:
   `Complex.disk_koenigs_extremalRate_iff_nontangentialLimit`,
   `Complex.witness_isHyperbolicDiskMap_and_extremalRate`,
   `Complex.uhp_extremalRate_witness_two_mul`, and `Complex.uhp_not_extremalRate_witness_add_one`.

## Main declarations

- `Complex.uhp_extremalRate_iff_koenigs_nontangentialLimit`.
- `Complex.disk_koenigs_extremalRate_iff_nontangentialLimit`.
- `Complex.witness_isHyperbolicDiskMap_and_extremalRate`,
  `Complex.uhp_extremalRate_witness_two_mul`,
  `Complex.uhp_not_extremalRate_witness_add_one`.

## References

* Rahim Kargar, *Characterizations of extremal hyperbolic rates via Herglotz measures and
  Koenigs linearization*, arXiv:2608.18781 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal UpperHalfPlane

namespace Complex

/-! ### Section 1: Nevanlinna Rigidity and the UHP Koenigs Criterion -/

section UhpKoenigsCriterion

private lemma uhp_intertwiner_eq_const_mul {G : ℂ → ℂ} {lam : ℝ} (hlam : 1 < lam)
    (hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im})
    (hG_maps : MapsTo G {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im})
    (hG_eq : ∀ z : ℂ, 0 < z.im → G ((lam : ℂ) * z) = (lam : ℂ) * G z) :
    ∃ b : ℝ, 0 < b ∧ ∀ z : ℂ, 0 < z.im → G z = (b : ℂ) * z := by
  obtain ⟨a, b, ρ, _, hρ, ha_eq, hb_lim, hrep⟩ :=
    ProbabilityTheory.exists_nevanlinna_of_pick hG_diff fun z hz ↦ (hG_maps hz).le
  have hG_pow : ∀ k : ℕ, G (((lam ^ k : ℝ) : ℂ) * I) = ((lam ^ k : ℝ) : ℂ) * G I := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', show ((lam * lam ^ k : ℝ) : ℂ) * I =
          (lam : ℂ) * (((lam ^ k : ℝ) : ℂ) * I) by push_cast; ring,
        hG_eq _ (by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
            Complex.I_re, mul_zero, add_zero]
          exact pow_pos (by linarith) k), ih]
      push_cast; ring
  have hsub : Tendsto (fun k : ℕ ↦ G (((lam ^ k : ℝ) : ℂ) * I) / (((lam ^ k : ℝ) : ℂ) * I))
      atTop (𝓝 (b : ℂ)) :=
    hb_lim.comp (tendsto_pow_atTop_atTop_of_one_lt hlam)
  have hconst : (fun k : ℕ ↦ G (((lam ^ k : ℝ) : ℂ) * I) / (((lam ^ k : ℝ) : ℂ) * I)) =
      fun _ ↦ G I / I := by
    ext k
    have hlamk : ((lam ^ k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_pos (by linarith) k).ne'
    rw [hG_pow k, mul_div_mul_left _ _ hlamk]
  rw [hconst] at hsub
  have hGI_eq : G I = (b : ℂ) * I := by
    have hdiv := tendsto_nhds_unique hsub tendsto_const_nhds
    exact (div_eq_iff Complex.I_ne_zero).mp hdiv.symm
  have ha0 : a = 0 := by rw [ha_eq, hGI_eq]; simp
  have hb_pos : 0 < b := by
    have him := hG_maps (show (0 : ℝ) < I.im by simp)
    rw [hGI_eq] at him
    simpa using him
  have hker_I : ∀ t : ℝ, TauCeti.nevanlinnaKernel I t = I := fun t ↦ by
    have htI : (t : ℂ) - I ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp at this
    rw [TauCeti.nevanlinnaKernel_def, div_eq_iff htI, mul_sub, Complex.I_mul_I]; ring
  have hGI_rep := hrep I (show (0 : ℝ) < I.im by simp)
  have hint_I : ∫ t : ℝ, TauCeti.nevanlinnaKernel I t ∂ρ = (ρ.real Set.univ : ℂ) * I := by
    simp_rw [hker_I]
    rw [integral_const, Complex.real_smul]
  rw [hGI_eq, ha0, Complex.ofReal_zero, zero_add, hint_I] at hGI_rep
  have him_rep := congrArg Complex.im hGI_rep
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, Complex.add_im] at him_rep
  have hρ_real0 : ρ.real Set.univ = 0 := by linarith
  have hρ_univ0 : ρ Set.univ = 0 := by
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hρ_real0
    exact hρ_real0.elim id fun htop ↦ absurd htop (measure_ne_top ρ Set.univ)
  have hρ0 : ρ = 0 := Measure.measure_univ_eq_zero.mp hρ_univ0
  refine ⟨b, hb_pos, fun z hz ↦ ?_⟩
  have hrep_z := hrep z hz
  rw [ha0, hρ0] at hrep_z
  simpa using hrep_z

/-- **Cruz-Zamorano–Zarvalis UHP Koenigs Criterion**: for a holomorphic self-map `f` of
`{w : ℂ | 0 < w.im}` with `1 < lam` and non-tangential slope `f w / w → lam` in every `uhpSector c`,
and *any* holomorphic Koenigs linearizer `H : {w | 0 < w.im} → {w | 0 < w.im}` satisfying
`H (f w) = lam * H w`, `f` has the extremal hyperbolic rate on `ℍ` if and only if
`∃ L ≠ 0, ∀ c > 0, Tendsto (fun w ↦ H w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 L)`. -/
theorem uhp_extremalRate_iff_koenigs_nontangentialLimit {f H : ℂ → ℂ} {lam : ℝ}
    (hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hlam : 1 < lam)
    (hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (lam : ℂ)))
    (hH_diff : DifferentiableOn ℂ H {w : ℂ | 0 < w.im})
    (hH_maps : MapsTo H {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im})
    (hH_eq : ∀ w : ℂ, 0 < w.im → H (f w) = (lam : ℂ) * H w) :
    (∃ w₀ w₁ : ℍ, ∃ C : ℝ, ∀ n : ℕ,
      |dist (⟨f^[n] (w₀ : ℂ), hf_maps.iterate n w₀.im_pos⟩ : ℍ) w₁ - n * Real.log lam| ≤ C) ↔
    ∃ L : ℂ, L ≠ 0 ∧ ∀ c > 0,
      Tendsto (fun w ↦ H w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 L) := by
  obtain ⟨a, μ, hμ, hf_rep⟩ := uhp_exists_nevanlinna_of_tendsto_slope hf_diff hf_maps hslope
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  constructor
  · intro hext
    obtain ⟨Ψ, hΨ_diff, hΨ_maps, hΨ_eq, hΨ_lim⟩ :=
      uhp_exists_koenigs_of_extremalRate hf_diff hf_maps hlam hslope hext
    have hM_spec : ∀ m : ℕ, ∃ R_m > 0, ∃ R'_m ≥ max (2 * R_m) 1,
        let M : ℝ := (m + 1 : ℝ)
        let U_m : Set ℂ := uhpSector (2 * M) ∩ {w : ℂ | R_m < w.im}
        let V'_m : Set ℂ := uhpSector M ∩ {z : ℂ | R'_m < z.im}
        IsOpen U_m ∧ InjOn Ψ U_m ∧ V'_m ⊆ Ψ '' U_m ∧
          DifferentiableOn ℂ (Function.invFunOn Ψ U_m) V'_m ∧
          (∀ z ∈ V'_m, Function.invFunOn Ψ U_m z ∈ closedBall z ((1 / 4) * z.im) ∩ U_m ∧
            Function.invFunOn Ψ U_m ((lam : ℂ) * z) = f (Function.invFunOn Ψ U_m z)) := by
      intro m
      obtain ⟨R_m, hR_m, hderiv_bd⟩ := uhp_koenigs_deriv_close_one hΨ_diff hΨ_lim
        (by positivity : 0 < (m + 1 : ℝ))
      obtain ⟨hU_open, hU_inj, R'_m, hR'_m, hsub_img, hinv_diff, hinv_props⟩ :=
        uhp_koenigs_local_inv hlam hslope (fun w hw ↦ uhp_mul_im_le_im hf_rep hw) hΨ_diff hΨ_eq
          hΨ_lim (by positivity : 0 < (m + 1 : ℝ)) hR_m hderiv_bd
      exact ⟨R_m, hR_m, R'_m, hR'_m, hU_open, hU_inj, hsub_img, hinv_diff,
        fun z hz ↦ ⟨(hinv_props z hz).1, (hinv_props z hz).2.2⟩⟩
    choose R_m hR_m R'_m hR'_m hspec_m using hM_spec
    let U_m : ℕ → Set ℂ := fun m ↦ uhpSector (2 * (m + 1 : ℝ)) ∩ {w : ℂ | R_m m < w.im}
    let V'_m : ℕ → Set ℂ := fun m ↦ uhpSector (m + 1 : ℝ) ∩ {z : ℂ | R'_m m < z.im}
    have hex_pow : ∀ (m : ℕ) {y : ℝ}, 0 < y → ∃ n : ℕ, R'_m m < lam ^ n * y := fun m y hy ↦ by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R'_m m / y) hlam
      exact ⟨n, by rw [div_lt_iff₀ hy] at hn; exact hn⟩
    let n_of : ℕ → ℂ → ℕ := fun m z ↦
      if hz : 0 < z.im then Classical.choose (hex_pow m hz) else 0
    have hn_of : ∀ (m : ℕ) {z : ℂ}, 0 < z.im → R'_m m < lam ^ (n_of m z) * z.im :=
      fun m z hz ↦ by simpa [n_of, hz] using Classical.choose_spec (hex_pow m hz)
    let G_at : ℕ → ℂ → ℂ := fun m z ↦
      (lam : ℂ)⁻¹ ^ (n_of m z) * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ (n_of m z) * z))
    have hpow_sec : ∀ (k : ℕ) {c : ℝ} {ζ : ℂ}, ζ ∈ uhpSector c →
        ((lam : ℂ) ^ k * ζ) ∈ uhpSector c := fun k c ζ hζ ↦ by
      rw [← Complex.ofReal_pow]
      exact pos_mul_mem_uhpSector (pow_pos hlam_pos k) hζ
    have him_lam_eq : ∀ (k : ℕ) (ζ : ℂ), ((lam : ℂ) ^ k * ζ).im = lam ^ k * ζ.im := fun k ζ ↦ by
      rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]
    have hG_at_eq : ∀ (m : ℕ) {z : ℂ} (hz : z ∈ uhpSector (m + 1 : ℝ)) {n : ℕ}
        (hn : R'_m m < lam ^ n * z.im),
        G_at m z = (lam : ℂ)⁻¹ ^ n * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ n * z)) := by
      intro m z hz n hn
      have hstep : ∀ k : ℕ, R'_m m < lam ^ k * z.im →
          (lam : ℂ)⁻¹ ^ (k + 1) * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ (k + 1) * z)) =
          (lam : ℂ)⁻¹ ^ k * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ k * z)) := fun k hk ↦ by
        have hzk_V : (lam : ℂ) ^ k * z ∈ V'_m m :=
          ⟨hpow_sec k hz, by change R'_m m < ((lam : ℂ) ^ k * z).im; rw [him_lam_eq]; exact hk⟩
        have hprops := (hspec_m m).2.2.2.2 ((lam : ℂ) ^ k * z) hzk_V
        have hU_uhp : (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ k * z)).im > 0 :=
          (mem_uhpSector_iff.mp hprops.1.2.1).1
        rw [show (lam : ℂ) ^ (k + 1) * z = (lam : ℂ) * ((lam : ℂ) ^ k * z) by
            rw [pow_succ']; ring,
          hprops.2, hH_eq _ hU_uhp,
          show (lam : ℂ)⁻¹ ^ (k + 1) *
              ((lam : ℂ) * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ k * z))) =
            (lam : ℂ)⁻¹ ^ k * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ k * z)) by
            rw [pow_succ']; field_simp [hlam_ne]]
      have hge_const : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → R'_m m < lam ^ k₁ * z.im →
          (lam : ℂ)⁻¹ ^ k₂ * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ k₂ * z)) =
          (lam : ℂ)⁻¹ ^ k₁ * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ k₁ * z)) :=
        fun k₁ k₂ h12 hk₁ ↦ by
          induction k₂, h12 using Nat.le_induction with
          | base => rfl
          | succ k₂ h12 ih =>
            have hk₂ : R'_m m < lam ^ k₂ * z.im := hk₁.trans_le
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam.le h12)
                (mem_uhpSector_iff.mp hz).1.le)
            rw [hstep k₂ hk₂, ih]
      have hn0 := hn_of m (mem_uhpSector_iff.mp hz).1
      rcases le_or_gt (n_of m z) n with hle | hlt
      · exact (hge_const (n_of m z) n hle hn0).symm
      · exact hge_const n (n_of m z) hlt.le hn
    have hG_at_diff : ∀ m : ℕ, DifferentiableOn ℂ (G_at m) (uhpSector (m + 1 : ℝ)) :=
        fun m z₀ hz₀ ↦ by
      have hz₀_im : 0 < z₀.im := (mem_uhpSector_iff.mp hz₀).1
      obtain ⟨n, hn⟩ := hex_pow m (half_pos hz₀_im)
      let B : Set ℂ := ball z₀ (z₀.im / 2) ∩ uhpSector (m + 1 : ℝ)
      have hB_open : IsOpen B := isOpen_ball.inter (isOpen_uhpSector (m + 1 : ℝ))
      have hz₀_B : z₀ ∈ B := ⟨mem_ball_self (half_pos hz₀_im), hz₀⟩
      have hB_maps : MapsTo (fun z : ℂ ↦ (lam : ℂ) ^ n * z) B (V'_m m) := fun z hz ↦ by
        have h1 := Complex.abs_im_le_norm (z - z₀)
        rw [Complex.sub_im] at h1
        have hzw : |z.im - z₀.im| < z₀.im / 2 := h1.trans_lt (mem_ball_iff_norm.mp hz.1)
        have hzim : z₀.im / 2 < z.im := by linarith [(abs_lt.mp hzw).1]
        have him : R'_m m < ((lam : ℂ) ^ n * z).im := by
          rw [him_lam_eq]
          exact hn.trans (mul_lt_mul_of_pos_left hzim (pow_pos hlam_pos n))
        exact ⟨hpow_sec n hz.2, him⟩
      have hB_eq : ∀ z ∈ B, G_at m z =
          (lam : ℂ)⁻¹ ^ n * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ n * z)) :=
        fun z hz ↦ hG_at_eq m hz.2 (by
          have h1 := Complex.abs_im_le_norm (z - z₀)
          rw [Complex.sub_im] at h1
          have hzw : |z.im - z₀.im| < z₀.im / 2 := h1.trans_lt (mem_ball_iff_norm.mp hz.1)
          have hzim : z₀.im / 2 < z.im := by linarith [(abs_lt.mp hzw).1]
          exact hn.trans (mul_lt_mul_of_pos_left hzim (pow_pos hlam_pos n)))
      have hcomp_diff : DifferentiableOn ℂ
          (fun z : ℂ ↦
            (lam : ℂ)⁻¹ ^ n * H (Function.invFunOn Ψ (U_m m) ((lam : ℂ) ^ n * z))) B := by
        refine ((hH_diff.comp ((hspec_m m).2.2.2.1.comp (differentiableOn_id.const_mul _) hB_maps)
          ?_).const_mul _)
        intro z hz
        exact (mem_uhpSector_iff.mp ((hspec_m m).2.2.2.2 _ (hB_maps hz)).1.2.1).1
      exact ((hcomp_diff.congr hB_eq).differentiableAt
        (hB_open.mem_nhds hz₀_B)).differentiableWithinAt
    have hG_at_agree : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → ∀ z ∈ uhpSector (m₁ + 1 : ℝ),
        G_at m₁ z = G_at m₂ z := fun m₁ m₂ hm z hz ↦ by
      have hz_im : 0 < z.im := (mem_uhpSector_iff.mp hz).1
      have hz2 : z ∈ uhpSector (m₂ + 1 : ℝ) :=
        uhpSector_mono (by exact_mod_cast Nat.add_le_add_right hm 1) hz
      obtain ⟨n, hn⟩ := hex_pow m₁ hz_im
      obtain ⟨n₂, hn₂⟩ := hex_pow m₂ hz_im
      obtain ⟨n₃, hn₃⟩ := pow_unbounded_of_one_lt ((2 * R_m m₂) / z.im) hlam
      set N : ℕ := max n (max n₂ n₃)
      have him_eq : lam ^ N * z.im = ((lam : ℂ) ^ N * z).im := by
        rw [show (lam : ℂ) ^ N = ((lam ^ N : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul]
      have hN1 : R'_m m₁ < lam ^ N * z.im :=
        hn.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam.le (le_max_left _ _))
          hz_im.le)
      have hN2 : R'_m m₂ < lam ^ N * z.im :=
        hn₂.trans_le (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hlam.le ((le_max_left _ _).trans (le_max_right _ _))) hz_im.le)
      have hN3 : 2 * R_m m₂ < lam ^ N * z.im := by
        rw [div_lt_iff₀ hz_im] at hn₃
        exact hn₃.trans_le (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hlam.le ((le_max_right _ _).trans (le_max_right _ _))) hz_im.le)
      rw [hG_at_eq m₁ hz hN1, hG_at_eq m₂ hz2 hN2]
      have hV1 : (lam : ℂ) ^ N * z ∈ V'_m m₁ :=
        ⟨hpow_sec N hz, by change R'_m m₁ < ((lam : ℂ) ^ N * z).im; rw [← him_eq]; exact hN1⟩
      have hw1_props := (hspec_m m₁).2.2.2.2 _ hV1
      set w₁ := Function.invFunOn Ψ (U_m m₁) ((lam : ℂ) ^ N * z)
      have hw1_U2 : w₁ ∈ U_m m₂ := by
        refine ⟨uhpSector_mono (by linarith [show (m₁ : ℝ) ≤ m₂ by exact_mod_cast hm])
            hw1_props.1.2.1, ?_⟩
        have hzw' : |w₁.im - ((lam : ℂ) ^ N * z).im| ≤ (1 / 4) * ((lam : ℂ) ^ N * z).im := by
          have h1 := Complex.abs_im_le_norm (w₁ - (lam : ℂ) ^ N * z)
          rw [Complex.sub_im] at h1
          exact h1.trans (mem_closedBall_iff_norm.mp hw1_props.1.1)
        change R_m m₂ < w₁.im
        linarith [(abs_le.mp hzw').1, him_eq, hN3, hR_m m₂]
      have hV2 : (lam : ℂ) ^ N * z ∈ V'_m m₂ :=
        ⟨hpow_sec N hz2, by change R'_m m₂ < ((lam : ℂ) ^ N * z).im; rw [← him_eq]; exact hN2⟩
      have hw1_Ψ : Ψ w₁ = (lam : ℂ) ^ N * z :=
        Function.invFunOn_eq ((hspec_m m₁).2.2.1 hV1)
      have hw1_eq_w2 : w₁ = Function.invFunOn Ψ (U_m m₂) ((lam : ℂ) ^ N * z) := by
        conv_rhs => rw [← hw1_Ψ]
        exact ((hspec_m m₂).2.1.leftInvOn_invFunOn hw1_U2).symm
      rw [hw1_eq_w2]
    let m_of : ℂ → ℕ := fun z ↦ Nat.floor (|z.re| / z.im)
    have hz_mem_m : ∀ z : ℂ, 0 < z.im → z ∈ uhpSector (m_of z + 1 : ℝ) := fun z hz ↦ by
      rw [mem_uhpSector_iff]; refine ⟨hz, ?_⟩
      have hlt : |z.re| / z.im < (m_of z : ℝ) + 1 := Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hz).mp hlt
    let G : ℂ → ℂ := fun z ↦ G_at (m_of z) z
    have hG_eq_m : ∀ (m : ℕ) {z : ℂ}, z ∈ uhpSector (m + 1 : ℝ) → G z = G_at m z := by
      intro m z hz
      have hz_im : 0 < z.im := (mem_uhpSector_iff.mp hz).1
      rcases le_or_gt (m_of z) m with hle | hgt
      · exact hG_at_agree (m_of z) m hle z (hz_mem_m z hz_im)
      · exact (hG_at_agree m (m_of z) hgt.le z hz).symm
    have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} := fun z hz ↦ by
      have hm := hz_mem_m z hz
      have hloc := (hG_at_diff (m_of z)).congr fun ζ hζ ↦ hG_eq_m (m_of z) hζ
      exact ((hloc.differentiableAt ((isOpen_uhpSector _).mem_nhds hm))).differentiableWithinAt
    have hG_maps : MapsTo G {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z hz ↦ by
      have hm := hz_mem_m z hz
      rw [hG_eq_m (m_of z) hm]
      dsimp only [G_at]
      have hn0 := hn_of (m_of z) hz
      have hV : (lam : ℂ) ^ (n_of (m_of z) z) * z ∈ V'_m (m_of z) :=
        ⟨hpow_sec (n_of (m_of z) z) hm,
          by change R'_m (m_of z) < ((lam : ℂ) ^ (n_of (m_of z) z) * z).im
             rw [him_lam_eq]; exact hn0⟩
      have hw_uhp : 0 < (Function.invFunOn Ψ (U_m (m_of z))
          ((lam : ℂ) ^ (n_of (m_of z) z) * z)).im :=
        (mem_uhpSector_iff.mp ((hspec_m (m_of z)).2.2.2.2 _ hV).1.2.1).1
      have hH_im : 0 < (H (Function.invFunOn Ψ (U_m (m_of z))
          ((lam : ℂ) ^ (n_of (m_of z) z) * z))).im := hH_maps hw_uhp
      change 0 < ((lam : ℂ)⁻¹ ^ (n_of (m_of z) z) * _).im
      rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
      exact mul_pos (pow_pos (inv_pos.mpr hlam_pos) _) hH_im
    have hG_mul : ∀ z : ℂ, 0 < z.im → G ((lam : ℂ) * z) = (lam : ℂ) * G z := fun z hz ↦ by
      have hm := hz_mem_m z hz
      have hm_lam : (lam : ℂ) * z ∈ uhpSector (m_of z + 1 : ℝ) :=
        pos_mul_mem_uhpSector hlam_pos hm
      rw [hG_eq_m (m_of z) hm, hG_eq_m (m_of z) hm_lam]
      obtain ⟨n, hn⟩ := hex_pow (m_of z) hz
      have hn1 : R'_m (m_of z) < lam ^ n * ((lam : ℂ) * z).im := by
        rw [Complex.im_ofReal_mul]
        exact hn.trans ((lt_mul_of_one_lt_right (mul_pos (pow_pos hlam_pos n) hz) hlam).trans_eq
          (by ring))
      rw [hG_at_eq (m_of z) hm hn, hG_at_eq (m_of z) hm_lam hn1,
        show (lam : ℂ) ^ n * ((lam : ℂ) * z) = (lam : ℂ) ^ (n + 1) * z by
          rw [pow_succ']; ring]
      have hV : (lam : ℂ) ^ n * z ∈ V'_m (m_of z) :=
        ⟨hpow_sec n hm, by change R'_m (m_of z) < ((lam : ℂ) ^ n * z).im; rw [him_lam_eq]; exact hn⟩
      have hprops : Function.invFunOn Ψ (U_m (m_of z)) ((lam : ℂ) ^ n * z) ∈
            closedBall ((lam : ℂ) ^ n * z) ((1 / 4) * ((lam : ℂ) ^ n * z).im) ∩ U_m (m_of z) ∧
          Function.invFunOn Ψ (U_m (m_of z)) ((lam : ℂ) * ((lam : ℂ) ^ n * z)) =
            f (Function.invFunOn Ψ (U_m (m_of z)) ((lam : ℂ) ^ n * z)) :=
        (hspec_m (m_of z)).2.2.2.2 _ hV
      rw [show (lam : ℂ) ^ (n + 1) * z = (lam : ℂ) * ((lam : ℂ) ^ n * z) by rw [pow_succ']; ring,
        hprops.2, hH_eq _ (mem_uhpSector_iff.mp hprops.1.2.1).1]
      ring
    obtain ⟨b, hb_pos, hG_eq_b⟩ := uhp_intertwiner_eq_const_mul hlam hG_diff hG_maps hG_mul
    refine ⟨(b : ℂ), Complex.ofReal_ne_zero.mpr hb_pos.ne', fun c hc ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt c
    have hc_le : c ≤ (m + 1 : ℝ) := by linarith
    have h_ev_im : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (uhpSector c),
        max (R_m m + 1) 1 ≤ w.im :=
      (tendsto_im_atTop_of_cobounded_uhpSector c).eventually_ge_atTop _
    have h_ev_sec : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (uhpSector c), w ∈ uhpSector c :=
      mem_inf_of_right (mem_principal_self _)
    have h_ev_Ψim : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (uhpSector c),
        R'_m m < (Ψ w).im := by
      have hΨ_c : Tendsto (fun w ↦ Ψ w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 1) := hΨ_lim c hc
      obtain ⟨R_im, hR_im, hΨ_close⟩ := exists_im_ge_of_eventually_cobounded_uhpSector
        (hΨ_c.eventually (Metric.ball_mem_nhds 1 (by positivity : 0 < (2 * (1 + c))⁻¹)))
      filter_upwards [h_ev_sec,
        (tendsto_im_atTop_of_cobounded_uhpSector c).eventually_ge_atTop (max R_im (2 * R'_m m + 2))]
        with w hw_sec hw_im
      have hw_pos := (mem_uhpSector_iff.mp hw_sec).1
      have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
      have hball : ‖Ψ w / w - 1‖ < (2 * (1 + c))⁻¹ := by
        simpa [Metric.mem_ball, dist_eq_norm] using
          hΨ_close w hw_sec ((le_max_left _ _).trans hw_im)
      set η : ℂ := Ψ w / w - 1
      have hΨw : Ψ w = (1 + η) * w := by dsimp only [η]; field_simp [hw0]; ring
      have him_Ψ : (Ψ w).im = (1 + η.re) * w.im + η.im * w.re := by
        rw [hΨw, Complex.mul_im]; simp
      have hη_re : |η.re| ≤ ‖η‖ := Complex.abs_re_le_norm η
      have hη_im : |η.im| ≤ ‖η‖ := Complex.abs_im_le_norm η
      have h1 : (1 / 2 : ℝ) * w.im ≤ (Ψ w).im := by
        have hre_w := (mem_uhpSector_iff.mp hw_sec).2
        have h_1 : -‖η‖ * w.im ≤ η.re * w.im := by nlinarith [(abs_le.mp hη_re).1, hw_pos]
        have h_2 : -(‖η‖ * (c * w.im)) ≤ η.im * w.re := by
          have hle : |η.im * w.re| ≤ ‖η‖ * (c * w.im) := by
            rw [abs_mul]; exact mul_le_mul hη_im hre_w.le (abs_nonneg _) (norm_nonneg _)
          linarith [(abs_le.mp hle).1]
        have hη_bd : (1 + c) * ‖η‖ < 1 / 2 := by
          have hmul := mul_lt_mul_of_pos_left hball (by positivity : 0 < 1 + c)
          have hsimp : (1 + c) * (2 * (1 + c))⁻¹ = 1 / 2 := by
            field_simp [(by positivity : 0 < 1 + c).ne']
          linarith
        rw [him_Ψ]; nlinarith
      linarith [le_max_right R_im (2 * R'_m m + 2) |>.trans hw_im]
    have h_ev_Ψsec : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (uhpSector c),
        Ψ w ∈ uhpSector (m + 1 : ℝ) := by
      have hΨ_c : Tendsto (fun w ↦ Ψ w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 1) := hΨ_lim c hc
      have hmc : 0 < (m : ℝ) + 1 - c := by linarith
      set ε_s : ℝ := (m + 1 - c) / (2 * (1 + c) * (m + 2))
      have hε_s : 0 < ε_s := by positivity
      obtain ⟨R_s, _, hΨ_close⟩ := exists_im_ge_of_eventually_cobounded_uhpSector
        (hΨ_c.eventually (Metric.ball_mem_nhds 1 hε_s))
      filter_upwards [h_ev_sec,
        (tendsto_im_atTop_of_cobounded_uhpSector c).eventually_ge_atTop R_s] with w hw_sec hw_im
      have hw_pos := (mem_uhpSector_iff.mp hw_sec).1
      have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
      have hball : ‖Ψ w / w - 1‖ < ε_s := by
        simpa [Metric.mem_ball, dist_eq_norm] using hΨ_close w hw_sec hw_im
      set η : ℂ := Ψ w / w - 1
      have hΨw : Ψ w = (1 + η) * w := by dsimp only [η]; field_simp [hw0]; ring
      have him_Ψ : (Ψ w).im = (1 + η.re) * w.im + η.im * w.re := by
        rw [hΨw, Complex.mul_im]; simp
      have hre_Ψ : (Ψ w).re = (1 + η.re) * w.re - η.im * w.im := by
        rw [hΨw, Complex.mul_re]; simp
      have hη_re : |η.re| ≤ ‖η‖ := Complex.abs_re_le_norm η
      have hη_im : |η.im| ≤ ‖η‖ := Complex.abs_im_le_norm η
      have him_lb : (1 - ‖η‖ * (1 + c)) * w.im ≤ (Ψ w).im := by
        have h1 : -‖η‖ * w.im ≤ η.re * w.im := by nlinarith [(abs_le.mp hη_re).1, hw_pos]
        have h2 : -(‖η‖ * (c * w.im)) ≤ η.im * w.re := by
          have hle : |η.im * w.re| ≤ ‖η‖ * (c * w.im) := by
            rw [abs_mul]; exact mul_le_mul hη_im (mem_uhpSector_iff.mp hw_sec).2.le
              (abs_nonneg _) (norm_nonneg _)
          linarith [(abs_le.mp hle).1]
        rw [him_Ψ]; linarith
      have hre_ub : |(Ψ w).re| ≤ ((1 + ‖η‖) * c + ‖η‖) * w.im := by
        rw [hre_Ψ]
        have h1 : |(1 + η.re) * w.re| ≤ (1 + ‖η‖) * (c * w.im) := by
          rw [abs_mul]
          refine mul_le_mul ?_ (mem_uhpSector_iff.mp hw_sec).2.le (abs_nonneg _) (by positivity)
          exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hη_re])
        have h2 : |η.im * w.im| ≤ ‖η‖ * w.im := by
          rw [abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_right hη_im hw_pos.le
        exact (abs_sub _ _).trans (by linarith)
      have hcoef : (1 + c + (m + 1) * (1 + c)) * ‖η‖ < (m + 1 - c) := by
        have h1 : 1 + c + (m + 1) * (1 + c) = (1 + c) * (m + 2) := by ring
        rw [h1]
        calc (1 + c) * (m + 2) * ‖η‖ < (1 + c) * (m + 2) * ε_s :=
              mul_lt_mul_of_pos_left hball (by positivity)
          _ = (m + 1 - c) / 2 := by
              dsimp only [ε_s]; field_simp [(by positivity : 0 < 1 + c).ne',
                (by positivity : 0 < (m : ℝ) + 2).ne']
          _ < m + 1 - c := by linarith
      rw [mem_uhpSector_iff]
      refine ⟨hΨ_maps hw_pos, ?_⟩
      nlinarith [hw_pos]
    have hH_eq_bΨ : ∀ᶠ w in cobounded ℂ ⊓ 𝓟 (uhpSector c), H w = (b : ℂ) * Ψ w := by
      filter_upwards [h_ev_sec, h_ev_im, h_ev_Ψim, h_ev_Ψsec] with w hw_sec hw_im hΨ_im hΨ_sec
      have hw_U : w ∈ U_m m := ⟨uhpSector_mono (by linarith) hw_sec, by
        change R_m m < w.im; linarith [le_max_left (R_m m + 1) 1]⟩
      have hΨ_V : Ψ w ∈ V'_m m := ⟨hΨ_sec, hΨ_im⟩
      have hinv_w : Function.invFunOn Ψ (U_m m) (Ψ w) = w := (hspec_m m).2.1.leftInvOn_invFunOn hw_U
      have hG_Ψ : G (Ψ w) = (b : ℂ) * Ψ w := hG_eq_b (Ψ w) (hΨ_maps (mem_uhpSector_iff.mp hw_sec).1)
      have hG_at_Ψ : G (Ψ w) = H w := by
        rw [hG_eq_m m hΨ_sec, hG_at_eq m hΨ_sec (n := 0) (by simpa using hΨ_im)]
        simp [hinv_w]
      exact hG_at_Ψ.symm.trans hG_Ψ
    have h_ratio_lim : Tendsto (fun w ↦ (b : ℂ) * (Ψ w / w))
        (cobounded ℂ ⊓ 𝓟 (uhpSector c)) (𝓝 (b : ℂ)) := by
      simpa using (hΨ_lim c hc).const_mul (b : ℂ)
    refine h_ratio_lim.congr' ?_
    filter_upwards [hH_eq_bΨ] with w hw_eq
    rw [hw_eq, mul_div_assoc]
  · rintro ⟨L, hL0, hH_lim⟩
    have hH_orbit : ∀ (w₀ : ℂ), 0 < w₀.im →
        ∀ n : ℕ, H (f^[n] w₀) = (lam : ℂ) ^ n * H w₀ := fun w₀ hw₀ n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', hH_eq _ (hf_maps.iterate n hw₀), ih, pow_succ']
        ring
    let w : ℕ → ℍ := fun n ↦ ⟨f^[n] I, hf_maps.iterate n (by simp)⟩
    have hfw : ∀ n : ℕ, (w (n + 1) : ℂ) = f (w n : ℂ) := fun n ↦
      Function.iterate_succ_apply' f n I
    have hw_ge_lam : ∀ n : ℕ, lam ^ n ≤ (w n).im := fun n ↦ by
      induction n with
      | zero => simp [w]
      | succ n ih =>
        rw [pow_succ']
        have h1 : lam * (w n).im ≤ (w (n + 1)).im := by
          have := uhp_mul_im_le_im hf_rep (w n).im_pos
          rwa [← hfw n] at this
        exact (mul_le_mul_of_nonneg_left ih hlam_pos.le).trans h1
    obtain ⟨C₀, hC₀, hsec⟩ := uhp_orbit_sector_uniform hf_diff hf_maps hlam
      (fun z hz ↦ uhp_mul_im_le_im hf_rep hz) (S := {I}) (singleton_subset_iff.mpr (by simp))
      one_pos (singleton_subset_iff.mpr I_mem_uhpSector_one)
      (D := dist (⟨f I, hf_maps (by simp)⟩ : ℍ) ⟨I, by simp⟩)
      (fun z hz ↦ by obtain rfl := mem_singleton_iff.mp hz; rfl)
    have hsec_w : ∀ n : ℕ, (w n : ℂ) ∈ uhpSector C₀ := fun n ↦ hsec I (mem_singleton I) n
    have htend_w : Tendsto (fun n : ℕ ↦ (w n : ℂ)) atTop (cobounded ℂ) :=
      tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono
        (fun n ↦ (hw_ge_lam n).trans ((le_abs_self _).trans (Complex.abs_im_le_norm (w n : ℂ))))
        (tendsto_pow_atTop_atTop_of_one_lt hlam))
    have hH_ratio : Tendsto (fun n : ℕ ↦ H (w n : ℂ) / (w n : ℂ)) atTop (𝓝 L) :=
      (hH_lim C₀ hC₀).comp
        (tendsto_inf.mpr ⟨htend_w, tendsto_principal.mpr (Eventually.of_forall hsec_w)⟩)
    have hH_norm : Tendsto (fun n : ℕ ↦ ‖H (w n : ℂ) / (w n : ℂ)‖) atTop (𝓝 ‖L‖) :=
      hH_ratio.norm
    have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr hL0
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hH_norm.eventually
      (Icc_mem_nhds (half_lt_self hL_pos) (lt_two_mul_self hL_pos)))
    have hHI_ne : H I ≠ 0 := fun h ↦ by
      have him := hH_maps (show (0 : ℝ) < I.im by simp); simp [h] at him
    have hHI_pos : 0 < ‖H I‖ := norm_pos_iff.mpr hHI_ne
    have hnorm_w_eq : ∀ n : ℕ, ‖H (w n : ℂ)‖ = lam ^ n * ‖H I‖ := fun n ↦ by
      change ‖H (f^[n] I)‖ = _
      rw [hH_orbit I (by simp) n, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hlam_pos.le]
    have hlog_wn : ∀ n ≥ N, |Real.log ‖(w n : ℂ)‖ - (n : ℝ) * Real.log lam| ≤
        max |Real.log (2 * ‖L‖)| |Real.log (‖L‖ / 2)| + |Real.log ‖H I‖| := fun n hn ↦ by
      have hbd := hN n hn
      have hw0 : (w n : ℂ) ≠ 0 := fun h ↦ by
        have h0 := (w n).im_pos; rw [← UpperHalfPlane.coe_im, h, Complex.zero_im] at h0
        exact lt_irrefl 0 h0
      have hdiv_pos : 0 < ‖H (w n : ℂ) / (w n : ℂ)‖ := lt_of_lt_of_le (half_pos hL_pos) hbd.1
      have hlog_bd : |Real.log ‖H (w n : ℂ) / (w n : ℂ)‖| ≤
          max |Real.log (2 * ‖L‖)| |Real.log (‖L‖ / 2)| := by
        rw [abs_le]
        have h1 : Real.log (‖L‖ / 2) ≤ Real.log ‖H (w n : ℂ) / (w n : ℂ)‖ :=
          Real.log_le_log (half_pos hL_pos) hbd.1
        have h2 : Real.log ‖H (w n : ℂ) / (w n : ℂ)‖ ≤ Real.log (2 * ‖L‖) :=
          Real.log_le_log hdiv_pos hbd.2
        constructor
        · exact le_trans (neg_le_neg (le_max_right _ _))
            (by linarith [neg_le_abs (Real.log (‖L‖ / 2))])
        · exact h2.trans ((le_abs_self _).trans (le_max_left _ _))
      have hlog_eq : Real.log ‖(w n : ℂ)‖ - (n : ℝ) * Real.log lam =
          Real.log ‖H I‖ - Real.log ‖H (w n : ℂ) / (w n : ℂ)‖ := by
        rw [norm_div, Real.log_div (by rw [hnorm_w_eq n]; positivity) (norm_pos_iff.mpr hw0).ne',
          hnorm_w_eq n, Real.log_mul (pow_pos hlam_pos n).ne' hHI_pos.ne', Real.log_pow]
        ring
      rw [hlog_eq]
      exact (abs_sub _ _).trans (by linarith)
    have hlog_im_wn : ∀ n : ℕ, |Real.log (w n).im - Real.log ‖(w n : ℂ)‖| ≤
        Real.log √(1 + C₀ ^ 2) := fun n ↦ by
      have hw0 : (w n : ℂ) ≠ 0 := fun h ↦ by
        have h0 := (w n).im_pos; rw [← UpperHalfPlane.coe_im, h, Complex.zero_im] at h0
        exact lt_irrefl 0 h0
      have h1 : (w n).im ≤ ‖(w n : ℂ)‖ := (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have h2 : ‖(w n : ℂ)‖ ≤ √(1 + C₀ ^ 2) * (w n).im := by
        have hsq : ‖(w n : ℂ)‖ ^ 2 ≤ (√(1 + C₀ ^ 2) * (w n).im) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by positivity),
            UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
          have hsec_n := mem_uhpSector_iff.mp (hsec_w n)
          rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hsec_n
          have hre2 : (w n).re ^ 2 ≤ (C₀ * (w n).im) ^ 2 := by
            rw [← sq_abs (w n).re]
            exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsec_n.2.le
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hlog1 : Real.log (w n).im ≤ Real.log ‖(w n : ℂ)‖ :=
        Real.log_le_log (w n).im_pos h1
      have hlog2 : Real.log ‖(w n : ℂ)‖ ≤ Real.log √(1 + C₀ ^ 2) + Real.log (w n).im := by
        rw [← Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (w n).im_pos.ne']
        exact Real.log_le_log (norm_pos_iff.mpr hw0) h2
      have hC0_nn : 0 ≤ Real.log √(1 + C₀ ^ 2) :=
        Real.log_nonneg (Real.one_le_sqrt.mpr (by linarith [sq_nonneg C₀]))
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨K_dist, hK_dist⟩ :=
      uhp_abs_dist_sub_log_im_le (C₀ := C₀) (y_min := 1) one_pos ⟨I, by simp⟩
    set B₀ : ℝ := max |Real.log (2 * ‖L‖)| |Real.log (‖L‖ / 2)| + |Real.log ‖H I‖| +
      Real.log √(1 + C₀ ^ 2) + K_dist
    let M_fin : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      fun k ↦ |dist (w k) ⟨I, by simp⟩ - (k : ℝ) * Real.log lam|
    refine ⟨⟨I, by simp⟩, ⟨I, by simp⟩, max B₀ M_fin, fun n ↦ ?_⟩
    rcases le_or_gt N n with hle | hlt
    · have h1 := hK_dist (w n) (hsec_w n) ((one_le_pow₀ hlam.le).trans (hw_ge_lam n))
      have h2 := hlog_im_wn n
      have h3 := hlog_wn n hle
      have htri : |dist (w n) ⟨I, by simp⟩ - (n : ℝ) * Real.log lam| ≤ B₀ := by
        rw [abs_le] at h1 h2 h3 ⊢
        constructor <;> linarith
      exact htri.trans (le_max_left B₀ M_fin)
    · exact (Finset.le_sup' (f := fun k ↦ |dist (w k) ⟨I, by simp⟩ - (k : ℝ) * Real.log lam|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))).trans (le_max_right B₀ M_fin)

end UhpKoenigsCriterion

/-! ### Section 3: Unit-Disc Koenigs Criterion and Concrete Witnesses -/

section DiskAndWitnesses

/-- **Unit-disc Koenigs characterization of extremal hyperbolic rate**: for a hyperbolic disk map
`g` (`IsHyperbolicDiskMap g τ α`) and any holomorphic Koenigs linearizer
`h : ball 0 1 → {w | 0 < w.im}` satisfying `h (g z) = α⁻¹ * h z`, `g` has an extremal hyperbolic
rate iff `h z / (I * (τ + z) / (τ - z))` has a finite nonzero nontangential limit at `τ`. -/
theorem disk_koenigs_extremalRate_iff_nontangentialLimit {g h : ℂ → ℂ} {τ : ℂ} {α : ℝ}
    (hg : IsHyperbolicDiskMap g τ α)
    (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hh_maps : MapsTo h (ball 0 1) {w : ℂ | 0 < w.im})
    (hh_eq : ∀ z ∈ ball (0 : ℂ) 1, h (g z) = (α⁻¹ : ℂ) * h z) :
    HasExtremalHyperbolicRate g α ↔
      ∃ L : ℂ, L ≠ 0 ∧ ∀ M > 1,
        Tendsto (fun z : ℂ ↦ h z / (I * (τ + z) / (τ - z))) (𝓝[stolzRegion τ M] τ) (𝓝 L) := by
  have hτ : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hg.mem_sphere
  let φ : ℂ → ℂ := fun z ↦ I * (τ + z) / (τ - z)
  let φinv : ℂ → ℂ := fun w ↦ τ * ((w - I) / (w + I))
  have hφ_maps : MapsTo φ (ball 0 1) {w : ℂ | 0 < w.im} := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hτz : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by linarith [h ▸ hτ]
    have h_rot : starRingEnd ℂ τ * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hτ, one_mul]; exact hz1
    have hmul : τ * starRingEnd ℂ τ = 1 := by rw [Complex.mul_conj', hτ]; norm_num
    have h_eq : φ z = I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) := by
      dsimp only [φ]
      rw [← show τ * (1 + starRingEnd ℂ τ * z) = τ + z by linear_combination z * hmul,
        ← show τ * (1 - starRingEnd ℂ τ * z) = τ - z by linear_combination -z * hmul]
      field_simp [norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)]
    rw [h_eq]; exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo h_rot
  have hφinv_maps : MapsTo φinv {w : ℂ | 0 < w.im} (ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, hτ, one_mul]
    exact mem_ball_zero_iff.mp (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hw)
  have hφ_left : ∀ z ∈ ball (0 : ℂ) 1, φinv (φ z) = z := fun z hz ↦ by
    have hmul : τ * starRingEnd ℂ τ = 1 := by rw [Complex.mul_conj', hτ]; norm_num
    have h_rot : starRingEnd ℂ τ * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hτ, one_mul]
      exact mem_ball_zero_iff.mp hz
    have h1z : 1 - starRingEnd ℂ τ * z ≠ 0 := fun h ↦ by
      have : starRingEnd ℂ τ * z = 1 := (sub_eq_zero.mp h).symm; simp [this] at h_rot
    have h_eq : φ z = I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) := by
      dsimp only [φ]
      rw [← show τ * (1 + starRingEnd ℂ τ * z) = τ + z by linear_combination z * hmul,
        ← show τ * (1 - starRingEnd ℂ τ * z) = τ - z by linear_combination -z * hmul]
      field_simp [norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)]
    have him : 0 < (φ z).im := hφ_maps hz
    have hden : φ z + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg him.le
    dsimp only [φinv]; rw [h_eq] at hden ⊢
    have hcalc : (I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) - I) /
        (I * (1 + starRingEnd ℂ τ * z) / (1 - starRingEnd ℂ τ * z) + I) =
        starRingEnd ℂ τ * z := by rw [div_eq_iff hden]; field_simp [h1z]; ring
    rw [hcalc, ← mul_assoc, hmul, one_mul]
  have hφ_right : ∀ w : ℂ, 0 < w.im → φ (φinv w) = w := fun w hw ↦ by
    have hτ0 : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
    have hwI : w + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hw.le
    have hsub : τ - τ * ((w - I) / (w + I)) ≠ 0 := by
      rw [show τ - τ * ((w - I) / (w + I)) = τ * (2 * I / (w + I)) by field_simp [hwI]; ring]
      exact mul_ne_zero hτ0 (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hwI)
    dsimp only [φ, φinv]; rw [div_eq_iff hsub]; field_simp [hwI]; ring
  have hφ_bij : BijOn φ (ball 0 1) {w : ℂ | 0 < w.im} :=
    ⟨hφ_maps, fun z₁ hz₁ z₂ hz₂ heq ↦ by
      have := congrArg φinv heq; rwa [hφ_left z₁ hz₁, hφ_left z₂ hz₂] at this,
      fun w hw ↦ ⟨φinv w, hφinv_maps hw, hφ_right w hw⟩⟩
  have hφ_diff : DifferentiableOn ℂ φ (ball 0 1) := fun z hz ↦ by
    have hτz : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ (mem_ball_zero_iff.mp hz).ne (by rw [← h, hτ])
    exact (((differentiableAt_const τ).add differentiableAt_id).const_mul I |>.div
      ((differentiableAt_const τ).sub differentiableAt_id) hτz).differentiableWithinAt
  have hφinv_diff : DifferentiableOn ℂ φinv {w : ℂ | 0 < w.im} :=
    (differentiableOn_const τ).mul
      (TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun _ (hw : 0 < _) ↦ hw.le)
  let f : ℂ → ℂ := φ ∘ g ∘ φinv
  let H : ℂ → ℂ := h ∘ φinv
  have hf_maps : MapsTo f {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := fun w hw ↦
    hφ_maps (hg.mapsTo (hφinv_maps hw))
  have hf_diff : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} :=
    hφ_diff.comp (hg.differentiableOn.comp hφinv_diff hφinv_maps) (hg.mapsTo.comp hφinv_maps)
  have hH_maps : MapsTo H {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} := fun w hw ↦
    hh_maps (hφinv_maps hw)
  have hH_diff : DifferentiableOn ℂ H {w : ℂ | 0 < w.im} :=
    hh_diff.comp hφinv_diff hφinv_maps
  have hH_eq : ∀ w : ℂ, 0 < w.im → H (f w) = (α⁻¹ : ℂ) * H w := fun w hw ↦ by
    dsimp only [H, f, Function.comp_apply]
    rw [hφ_left _ (hg.mapsTo (hφinv_maps hw))]
    exact hh_eq _ (hφinv_maps hw)
  have hα_inv : 1 < α⁻¹ := one_lt_inv₀ hg.alpha_pos |>.mpr hg.alpha_lt_one
  have hslope : ∀ c > 0, Tendsto (fun w ↦ f w / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c))
      (𝓝 ((α⁻¹ : ℝ) : ℂ)) := by
    rw [tendsto_cayley_uhpSector_iff_tendsto_stolzRegion hτ]
    intro M hM
    have hang := (hasAngularDerivAt_iff.mp hg.hasAngularDerivAt).2.2
    have hnt := hg.hasAngularDerivAt.hasNontangentialLimit
    have hg_lim := (hasNontangentialLimit_iff.mp hnt) M hM
    have hd_lim := (hasNontangentialLimit_iff.mp hang) M hM
    have hnum_lim : Tendsto (fun z : ℂ ↦ (τ + g z) / (τ + z)) (𝓝[stolzRegion τ M] τ) (𝓝 1) := by
      have h2τ : τ + τ ≠ 0 := fun h0 ↦ by
        have h1 : (2 : ℂ) * τ = 0 := by linear_combination h0
        rcases mul_eq_zero.mp h1 with h2 | hτ0
        · norm_num at h2
        · simp [hτ0] at hτ
      have h := ((tendsto_const_nhds (x := τ)).add hg_lim).div ((tendsto_const_nhds (x := τ)).add
        (continuous_id.tendsto τ |>.mono_left nhdsWithin_le_nhds)) h2τ
      simpa only [Pi.div_def, id_eq, div_self h2τ] using h
    have hden_lim : Tendsto (fun z : ℂ ↦ (τ - z) / (τ - g z)) (𝓝[stolzRegion τ M] τ)
        (𝓝 ((α⁻¹ : ℝ) : ℂ)) := by
      have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.alpha_pos.ne'
      simpa only [inv_div, Complex.ofReal_inv] using hd_lim.inv₀ hαC
    have hprod := hnum_lim.mul hden_lim
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := (mem_stolzRegion_iff.mp hz).1
    have hτz : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      linarith [mem_ball_zero_iff.mp hz_ball, h ▸ hτ]
    have hτgz : τ - g z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      linarith [mem_ball_zero_iff.mp (hg.mapsTo hz_ball), h ▸ hτ]
    have hτpz : τ + z ≠ 0 := fun h0 ↦ by
      have h1 : z = -τ := eq_neg_of_add_eq_zero_right h0
      have := mem_ball_zero_iff.mp hz_ball
      rw [h1, norm_neg, hτ] at this; linarith
    dsimp only [f, Function.comp_apply]
    rw [show φinv (I * (τ + z) / (τ - z)) = z from hφ_left z hz_ball]
    dsimp only [φ]
    field_simp [hτz, hτgz, hτpz, Complex.I_ne_zero]
  have hconj : ∀ z ∈ ball (0 : ℂ) 1, φ (g z) = f (φ z) := fun z hz ↦ by
    dsimp only [f, Function.comp_apply]; rw [hφ_left z hz]
  have hrate_iff : HasExtremalHyperbolicRate g α ↔
      (∃ w₀ w₁ : ℍ, ∃ C : ℝ, ∀ n : ℕ,
        |dist (⟨f^[n] (w₀ : ℂ), hf_maps.iterate n w₀.im_pos⟩ : ℍ) w₁ - n * Real.log α⁻¹| ≤ C) := by
    rw [hasExtremalHyperbolicRate_iff, hasExtremalHyperbolicRateOn_iff_of_biholomorph
      isHyperbolicDomain_ball_zero_one isHyperbolicDomain_upperHalfPlane hφ_diff hφ_bij
      hg.mapsTo hconj, hasExtremalHyperbolicRateOn_iff]
    constructor
    · rintro ⟨w₀, hw₀, w₁, hw₁, C, hC⟩
      refine ⟨⟨w₀, hw₀⟩, ⟨w₁, hw₁⟩, C, fun n ↦ ?_⟩
      have h1 := hC n
      rw [domainHyperbolicDist_upperHalfPlane_eq ⟨f^[n] w₀, hf_maps.iterate n hw₀⟩ ⟨w₁, hw₁⟩,
        ENNReal.toReal_ofReal dist_nonneg, one_div] at h1
      exact h1
    · rintro ⟨w₀, w₁, C, hC⟩
      refine ⟨(w₀ : ℂ), w₀.im_pos, (w₁ : ℂ), w₁.im_pos, C, fun n ↦ ?_⟩
      rw [domainHyperbolicDist_upperHalfPlane_eq ⟨f^[n] (w₀ : ℂ), hf_maps.iterate n w₀.im_pos⟩ w₁,
        ENNReal.toReal_ofReal dist_nonneg, one_div]
      exact hC n
  rw [hrate_iff, uhp_extremalRate_iff_koenigs_nontangentialLimit hf_diff hf_maps hα_inv hslope
    hH_diff hH_maps (by simpa only [Complex.ofReal_inv] using hH_eq)]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ ?_
  rw [tendsto_cayley_uhpSector_iff_tendsto_stolzRegion hτ]
  refine forall₂_congr fun M _ ↦ tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  dsimp only [H, Function.comp_apply]
  rw [hφ_left z (mem_stolzRegion_iff.mp hz).1]

/-- Positive witness for `IsHyperbolicDiskMap` and `HasExtremalHyperbolicRate`: the hyperbolic
Möbius automorphism `z ↦ (1 + 3 * z) / (3 + z)` (`α = 1 / 2`) is a hyperbolic disk map at `τ = 1`
with multiplier `1 / 2` and has an extremal hyperbolic rate. -/
theorem witness_isHyperbolicDiskMap_and_extremalRate :
    let g : ℂ → ℂ := fun z ↦ (1 + 3 * z) / (3 + z)
    IsHyperbolicDiskMap g 1 (1 / 2) ∧ HasExtremalHyperbolicRate g (1 / 2) := by
  intro g
  refine ⟨witness_isHyperbolicDiskMap, ?_⟩
  let h : ℂ → ℂ := fun z ↦ I * (1 + z) / (1 - z)
  have hh_maps : MapsTo h (ball 0 1) {w : ℂ | 0 < w.im} := fun z hz ↦
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hz
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) := fun z hz ↦ by
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
      have := mem_ball_zero_iff.mp hz; simp [← h0] at this
    exact (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).const_mul I |>.div
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id) h1z).differentiableWithinAt
  have hh_eq : ∀ z ∈ ball (0 : ℂ) 1, h (g z) = (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) * h z := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by simp [← h0] at hz1
    have h3z : (3 : ℂ) + z ≠ 0 := fun h0 ↦ by
      rw [eq_neg_of_add_eq_zero_right h0] at hz1; norm_num at hz1
    dsimp only [h, g]
    rw [show (1 : ℂ) + (1 + 3 * z) / (3 + z) = (4 + 4 * z) / (3 + z) by field_simp [h3z]; ring,
      show (1 : ℂ) - (1 + 3 * z) / (3 + z) = (2 - 2 * z) / (3 + z) by field_simp [h3z]; ring]
    push_cast; field_simp [h1z, h3z]; ring
  rw [disk_koenigs_extremalRate_iff_nontangentialLimit witness_isHyperbolicDiskMap hh_diff hh_maps
    (by simpa [g, Complex.ofReal_inv] using hh_eq)]
  refine ⟨1, one_ne_zero, fun M _ ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (mem_stolzRegion_iff.mp hz).1
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by simp [← h0] at hz1
  have h1pz : 1 + z ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_right h0] at hz1; norm_num at hz1
  dsimp only [h]
  rw [div_self (div_ne_zero (mul_ne_zero I_ne_zero h1pz) h1z)]

/-- Positive witness for `uhp_extremalRate_iff_koenigs_nontangentialLimit`: `w ↦ 2 * w` on
`{w : ℂ | 0 < w.im}` has slope `2 > 1` and extremal hyperbolic rate via `H = id`. -/
theorem uhp_extremalRate_witness_two_mul :
    ∃ w₀ w₁ : ℍ, ∃ C : ℝ, ∀ n : ℕ,
      |dist (⟨((2 : ℂ) * ·)^[n] (w₀ : ℂ), by
        have him : ∀ m : ℕ, ((2 : ℂ) * ·)^[m] (w₀ : ℂ) = (2 : ℂ) ^ m * (w₀ : ℂ) := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ']; ring
        rw [him n, show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl,
          Complex.im_ofReal_mul]
        exact mul_pos (pow_pos two_pos n) w₀.im_pos⟩ : ℍ) w₁ - n * Real.log 2| ≤ C := by
  have hf_maps : MapsTo (fun w : ℂ ↦ 2 * w) {w : ℂ | 0 < w.im} {w : ℂ | 0 < w.im} :=
    fun w hw ↦ by
      change 0 < ((2 : ℂ) * w).im
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by rfl, Complex.im_ofReal_mul]
      exact mul_pos two_pos hw
  have hf_diff : DifferentiableOn ℂ (fun w : ℂ ↦ 2 * w) {w : ℂ | 0 < w.im} :=
    (differentiable_const (2 : ℂ) |>.mul differentiable_id).differentiableOn
  have hslope : ∀ c > 0, Tendsto (fun w : ℂ ↦ (2 * w) / w) (cobounded ℂ ⊓ 𝓟 (uhpSector c))
      (𝓝 ((2 : ℝ) : ℂ)) := fun c _ ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    have hw0 : w ≠ 0 := fun h ↦ by have := (mem_uhpSector_iff.mp hw).1; simp [h] at this
    exact (mul_div_cancel_right₀ (2 : ℂ) hw0).symm
  rw [uhp_extremalRate_iff_koenigs_nontangentialLimit hf_diff hf_maps one_lt_two hslope
    differentiableOn_id (fun _ hw ↦ hw) (fun _ _ ↦ rfl)]
  refine ⟨1, one_ne_zero, fun c _ ↦ tendsto_const_nhds.congr' ?_⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
  have hw0 : w ≠ 0 := fun h ↦ by have := (mem_uhpSector_iff.mp hw).1; simp [h] at this
  exact (div_self hw0).symm

/-- Negative witness on `{w : ℂ | 0 < w.im}`: the parabolic translation `w ↦ w + 1` does not
satisfy the hyperbolic extremal rate growth `n * Real.log 2 + O(1)`. -/
theorem uhp_not_extremalRate_witness_add_one :
    ¬ ∃ w₀ w₁ : ℍ, ∃ C : ℝ, ∀ n : ℕ,
      |dist (⟨(· + (1 : ℂ))^[n] (w₀ : ℂ), by
        have him : ∀ m : ℕ, (· + (1 : ℂ))^[m] (w₀ : ℂ) = (w₀ : ℂ) + m := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
        rw [him n]; simpa using w₀.im_pos⟩ : ℍ) w₁ - n * Real.log 2| ≤ C := by
  rintro ⟨w₀, w₁, C, hC⟩
  have hit : ∀ n : ℕ, (· + (1 : ℂ))^[n] (w₀ : ℂ) = (w₀ : ℂ) + n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a : ℝ := Real.log 2 / 4
  have ha : 0 < a := by positivity
  set c : ℝ := 1 / w₀.im + 2
  have hc : 0 < c := by positivity
  set K : ℝ := dist w₀ w₁ + 2 * (Real.log c - Real.log a)
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + K + 1) / (Real.log 2 / 2))
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, Nat.cast_zero, div_lt_iff₀ (by positivity)] at hn
    have hC0 := (abs_le.mp (hC 0)).2
    simp only [Nat.cast_zero, zero_mul, sub_zero, Function.iterate_zero, id_eq] at hC0
    have hK_nn : 0 ≤ dist w₀ w₁ := dist_nonneg
    have hca : Real.log a ≤ Real.log c := by
      refine Real.log_le_log ha ?_
      have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
      have hinv : 0 < 1 / w₀.im := one_div_pos.mpr w₀.im_pos
      dsimp only [a, c]; linarith
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let wn : ℍ := ⟨(w₀ : ℂ) + n, by simpa using w₀.im_pos⟩
  have hwn_dist : dist wn w₀ ≤ (Real.log 2 / 2) * n + 2 * (Real.log c - Real.log a) := by
    rw [UpperHalfPlane.dist_eq]
    have hcoe : dist (wn : ℂ) (w₀ : ℂ) = n := by
      rw [Complex.dist_eq, show (wn : ℂ) - (w₀ : ℂ) = ((n : ℝ) : ℂ) by
        dsimp only [wn]; push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have hsqrt : √(wn.im * w₀.im) = w₀.im := by
      have him : wn.im = w₀.im := by simp [wn]
      rw [him, ← sq, Real.sqrt_sq w₀.im_pos.le]
    rw [hcoe, hsqrt, ← Real.log_exp (Real.arsinh _), Real.exp_arsinh]
    set x : ℝ := (n : ℝ) / (2 * w₀.im)
    have hx : 0 < x := by positivity
    have hsq_le : x + √(1 + x ^ 2) ≤ (c : ℝ) * n := by
      have h1 : √(1 + x ^ 2) ≤ 1 + x := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have h2x : 2 * x = (n : ℝ) / w₀.im := by dsimp only [x]; ring
      have hcn : (c : ℝ) * n = (n : ℝ) / w₀.im + 2 * n := by dsimp only [c]; ring
      linarith
    have hlog1 : Real.log (x + √(1 + x ^ 2)) ≤ Real.log (c * n) :=
      Real.log_le_log (by positivity) hsq_le
    have hlog2_le : Real.log (a * n) ≤ a * n - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos ha hn_pos)
    rw [Real.log_mul hc.ne' hn_pos.ne'] at hlog1
    rw [Real.log_mul ha.ne' hn_pos.ne'] at hlog2_le
    have hgoal : Real.log (n : ℝ) ≤ a * n - Real.log a := by linarith
    calc 2 * Real.log (x + √(1 + x ^ 2))
        ≤ 2 * (Real.log c + Real.log (n : ℝ)) := by linarith
      _ ≤ 2 * (Real.log c + (a * n - Real.log a)) := by linarith
      _ = (Real.log 2 / 2) * n + 2 * (Real.log c - Real.log a) := by dsimp only [a]; ring
  have hCn := (abs_le.mp (hC n)).1
  have htri : dist (⟨(· + (1 : ℂ))^[n] (w₀ : ℂ), by rw [hit n]; simpa using w₀.im_pos⟩ : ℍ) w₁ ≤
      dist wn w₀ + dist w₀ w₁ := by
    have heq : (⟨(· + (1 : ℂ))^[n] (w₀ : ℂ), by rw [hit n]; simpa using w₀.im_pos⟩ : ℍ) = wn :=
      UpperHalfPlane.ext (hit n)
    rw [heq]
    exact dist_triangle wn w₀ w₁
  have hlt := (div_lt_iff₀ (by positivity : 0 < Real.log 2 / 2)).mp hn
  linarith [hwn_dist, htri, hCn]

end DiskAndWitnesses

end Complex
