module

public import PaperLib.Analysis.Sobolev.SharpStability.TalentiVariational

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local Orthogonal Projection onto the Talenti Bubble Manifold

This module establishes strong continuity of `D1p0.dilate` at `talentiProfileD1p0` and local
orthogonal projection onto the `(n + 2)`-dimensional Talenti bubble manifold in
`D1p0 volume ⊤ (ENNReal.ofReal p)` on `EuclideanSpace ℝ (Fin n)` for `1 < p < n` with
`2 < sobolevConjugate n p` (equivalently `2 * n / (n + 2) < p < n`), via variational minimization
of `Φ_u(c, lam, y₀) = c ^ p* / p* - c ^ (p* - 1) / (p* - 1) * ∫ U_{1,lam,y₀}^{p*-1} u`.

## Main declarations

* `tendsto_dilate_talentiProfileD1p0_at_one`:
  strong continuity of
  `lam ↦ D1p0.dilate volume (ENNReal.ofReal p) lam _ (talentiProfileD1p0 n p)` at `lam = 1`
  in `D^{1,p}_0(ℝⁿ)`.
* `talentiRescaledRemainder`:
  the rescaled remainder `c⁻¹ • dilate lam⁻¹ (translate y₀ u) - talentiProfileD1p0 n p` in
  `D^{1,p}_0(ℝⁿ)`.
* `exists_talenti_orthogonal_projection`:
  local orthogonal selection of `(c, lam, y₀)` near `(1, 1, 0)` for `u ∈ D^{1,p}_0(ℝⁿ)` near
  `talentiProfileD1p0` (`2 < sobolevConjugate n p`) such that the rescaled remainder
  `v := talentiRescaledRemainder p c lam y₀ u` is small, satisfies
  `‖u - talentiBubbleD1p0 n p c lam y₀‖ = c * ‖v‖`, and is orthogonal in `L²(V^{p*-2})` to all
  `n + 2` Talenti tangent modes `talentiAmpMode`, `talentiDilMode`, and `talentiTransMode p i`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace

namespace TauCeti

section OrthogonalProjection

/-- Continuity of `lam ↦ D1p0.dilate volume (ENNReal.ofReal p) lam _ (talentiProfileD1p0 n p)`
at `lam = 1` in `D^{1,p}_0(ℝⁿ)`. -/
theorem tendsto_dilate_talentiProfileD1p0_at_one {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    Tendsto (fun lam : ℝ ↦
        if h : 0 < lam then
          D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) lam h
            (talentiProfileD1p0 n p)
        else talentiProfileD1p0 n p)
      (𝓝 (1 : ℝ)) (𝓝 (talentiProfileD1p0 n p)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let pE := ENNReal.ofReal p
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hneg_np : -(n : ℝ) / p ≤ 0 := by
    rw [neg_div]; exact neg_nonpos.mpr (div_nonneg (hp0.trans hpn).le hp0.le)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let G : ℝ → E → E := fun s y ↦ s ^ (-(n : ℝ) / p) • gradient (talentiProfile p) (s⁻¹ • y)
  have hG_bound : ∃ C > 0, ∀ s ∈ Icc (1 / 2 : ℝ) 2, ∀ y : E,
      ‖G s y‖ ≤ C * ‖gradient (talentiProfile p) y‖ := by
    let C : ℝ := (1 / 2 : ℝ) ^ (-(n : ℝ) / p) * (2 : ℝ) ^ (1 / (p - 1)) *
      ((2 : ℝ) ^ (p / (p - 1))) ^ ((n : ℝ) / p)
    refine ⟨C, by positivity, fun s hs y ↦ ?_⟩
    have hs0 : 0 < s := by linarith [hs.1]
    have hq : 0 < p / (p - 1) := div_pos hp0 hp1
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _),
      norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv,
      norm_fderiv_talentiProfile hp hpn, norm_fderiv_talentiProfile hp hpn]
    have hnorm_sy : ‖s⁻¹ • y‖ = s⁻¹ * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
    rw [hnorm_sy]
    have h1 : s ^ (-(n : ℝ) / p) ≤ (1 / 2 : ℝ) ^ (-(n : ℝ) / p) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hs.1 hneg_np
    have h2 : (s⁻¹ * ‖y‖) ^ (1 / (p - 1)) ≤ (2 : ℝ) ^ (1 / (p - 1)) * ‖y‖ ^ (1 / (p - 1)) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hs0.le) (norm_nonneg y)]
      have hsinv : s⁻¹ ≤ 2 := by rw [inv_le_comm₀ hs0 two_pos]; linarith [hs.1]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (inv_nonneg.mpr hs0.le) hsinv (div_nonneg zero_le_one hp1.le))
        (Real.rpow_nonneg (norm_nonneg y) _)
    have h3 : (1 + (s⁻¹ * ‖y‖) ^ (p / (p - 1))) ^ (-(n : ℝ) / p) ≤
        ((2 : ℝ) ^ (p / (p - 1))) ^ ((n : ℝ) / p) *
          (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by
      have hsinv_ge : (2 : ℝ)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 hs.2
      have hbase_le : (2 : ℝ) ^ (-(p / (p - 1))) * (1 + ‖y‖ ^ (p / (p - 1))) ≤
          1 + (s⁻¹ * ‖y‖) ^ (p / (p - 1)) := by
        rw [Real.mul_rpow (inv_nonneg.mpr hs0.le) (norm_nonneg y)]
        have h2neg : (2 : ℝ) ^ (-(p / (p - 1))) ≤ (s⁻¹) ^ (p / (p - 1)) := by
          rw [Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two]
          exact Real.rpow_le_rpow (by norm_num) hsinv_ge hq.le
        have h2le1 : (2 : ℝ) ^ (-(p / (p - 1))) ≤ 1 := by
          rw [Real.rpow_neg zero_le_two, inv_le_one_iff₀]
          exact Or.inr (Real.one_le_rpow one_le_two hq.le)
        nlinarith [Real.rpow_nonneg (norm_nonneg y) (p / (p - 1))]
      have hbase_pos : 0 < (2 : ℝ) ^ (-(p / (p - 1))) * (1 + ‖y‖ ^ (p / (p - 1))) :=
        mul_pos (Real.rpow_pos_of_pos two_pos _)
          (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (norm_nonneg y) _))
      have hrp := Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le hneg_np
      rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _)
        (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg y) _))] at hrp
      have hsimp : ((2 : ℝ) ^ (-(p / (p - 1)))) ^ (-(n : ℝ) / p) =
          ((2 : ℝ) ^ (p / (p - 1))) ^ ((n : ℝ) / p) := by
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      rwa [hsimp] at hrp
    have hκ : 0 ≤ talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) :=
      mul_nonneg (talentiNormConst_pos hp hpn).le (div_nonneg hnp.le hp1.le)
    calc s ^ (-(n : ℝ) / p) * (talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) *
            (s⁻¹ * ‖y‖) ^ (1 / (p - 1)) * (1 + (s⁻¹ * ‖y‖) ^ (p / (p - 1))) ^ (-(n : ℝ) / p))
        ≤ (1 / 2 : ℝ) ^ (-(n : ℝ) / p) * (talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) *
            ((2 : ℝ) ^ (1 / (p - 1)) * ‖y‖ ^ (1 / (p - 1))) *
            (((2 : ℝ) ^ (p / (p - 1))) ^ ((n : ℝ) / p) *
              (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p))) := by gcongr
      _ = C * (talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ‖y‖ ^ (1 / (p - 1)) *
            (1 + ‖y‖ ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) := by dsimp only [C]; ring
  obtain ⟨C, hC_pos, hC⟩ := hG_bound
  have hgrad_cont : Continuous (gradient (talentiProfile p : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)
  have hG_cont (s : ℝ) : Continuous (fun y : E ↦ ‖G s y - gradient (talentiProfile p) y‖ ^ p) := by
    have hsmul_c : Continuous (fun y : E ↦ s⁻¹ • y) := continuous_const_smul s⁻¹
    have hGs_c : Continuous (G s) := (hgrad_cont.comp hsmul_c).const_smul (s ^ (-(n : ℝ) / p))
    exact (hGs_c.sub hgrad_cont).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hlim_int : Tendsto (fun s : ℝ ↦
      ∫ y : E, ‖G s y - gradient (talentiProfile p) y‖ ^ p) (𝓝 (1 : ℝ)) (𝓝 0) := by
    have h0 : ∫ y : E, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : E ↦ ((C + 1) ^ p) * ‖gradient (talentiProfile p) y‖ ^ p)
      (Eventually.of_forall fun s ↦ (hG_cont s).aestronglyMeasurable) ?_ ?_ ?_
    · filter_upwards [Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with s hs
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.mul_rpow (by positivity) (norm_nonneg _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      calc ‖G s y - gradient (talentiProfile p) y‖
          ≤ ‖G s y‖ + ‖gradient (talentiProfile p) y‖ := norm_sub_le _ _
        _ ≤ C * ‖gradient (talentiProfile p) y‖ + ‖gradient (talentiProfile p) y‖ :=
            add_le_add (hC s hs y) le_rfl
        _ = (C + 1) * ‖gradient (talentiProfile p) y‖ := by ring
    · refine ((integrable_norm_fderiv_talentiProfile_rpow (n := n) hp hpn).congr
        (ae_of_all _ fun y ↦ by dsimp only; rw [norm_gradient_eq_norm_fderiv])).const_mul _
    · refine ae_of_all _ fun y ↦ ?_
      have hG_at1 : Tendsto (fun s : ℝ ↦ G s y) (𝓝 (1 : ℝ))
          (𝓝 (gradient (talentiProfile p) y)) := by
        have h1 : Tendsto (fun s : ℝ ↦ s ^ (-(n : ℝ) / p)) (𝓝 (1 : ℝ)) (𝓝 1) := by
          simpa using
            (Real.continuousAt_rpow_const (1 : ℝ) (-(n : ℝ) / p) (Or.inl one_ne_zero)).tendsto
        have h2 : Tendsto (fun s : ℝ ↦ gradient (talentiProfile p) (s⁻¹ • y)) (𝓝 (1 : ℝ))
            (𝓝 (gradient (talentiProfile p) y)) := by
          have hcont_at : ContinuousAt (fun s : ℝ ↦ s⁻¹ • y) (1 : ℝ) :=
            (continuousAt_inv₀ one_ne_zero).smul continuousAt_const
          simpa [Function.comp_def] using (hgrad_cont.continuousAt.comp hcont_at).tendsto
        simpa using h1.smul h2
      have hsub : Tendsto (fun s : ℝ ↦ ‖G s y - gradient (talentiProfile p) y‖)
          (𝓝 (1 : ℝ)) (𝓝 0) := by
        simpa [sub_self] using
          (hG_at1.sub (tendsto_const_nhds (x := gradient (talentiProfile p) y))).norm
      simpa [Function.comp_def, Real.zero_rpow hp0.ne'] using
        (Real.continuousAt_rpow_const (0 : ℝ) p (Or.inr hp0.le)).tendsto.comp hsub
  filter_upwards [Ioi_mem_nhds one_pos,
      hlim_int.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε p))]
    with lam (hlam : 0 < lam) hlt
  rw [dite_eq_left hlam, dist_eq_norm]
  have hnorm_pow : ‖D1p0.dilate volume pE lam hlam (talentiProfileD1p0 n p) -
      talentiProfileD1p0 n p‖ ^ p =
      ∫ y : E, ‖G lam y - gradient (talentiProfile p) y‖ ^ p := by
    rw [← D1p0.integral_norm_rpow_eq_norm_rpow hp]
    refine integral_congr_ae ?_
    have hnu_haar : nu.IsAddHaarMeasure := by
      dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
    have hae_of_nu {P : E → Prop} (h : ∀ᵐ x ∂nu, P x) : ∀ᵐ x ∂(volume : Measure E), P x :=
      (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
    set gV : Lp E pE nu := (talentiProfileD1p0 n p : Lp E pE nu)
    have hsub_ae := hae_of_nu (Lp.coeFn_sub (nu.dilateLp ℝ pE lam hlam gV) gV)
    have hdil_ae := hae_of_nu (Measure.coeFn_dilateLp (μ := nu) (𝕜 := ℝ) hlam gV)
    have hV_ae := coe_talentiProfileD1p0_ae (n := n) hp hpn
    have hVs_ae :=
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hlam.ne')).ae_eq_comp hV_ae
    filter_upwards [hsub_ae, hdil_ae, hV_ae, hVs_ae] with y h1 h2 h3 h4
    have hcoe : ((D1p0.dilate volume pE lam hlam (talentiProfileD1p0 n p) -
        talentiProfileD1p0 n p : D1p0 volume ⊤ pE) : Lp E pE nu) =
        nu.dilateLp ℝ pE lam hlam gV - gV := by
      rw [Submodule.coe_sub, D1p0.coe_dilate]
    rw [hcoe, h1, Pi.sub_apply, h2, h3, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal hp0.le]
    dsimp only [G, gV, Function.comp_apply] at h4 ⊢
    rw [show -((n : ℝ) / p) = -(n : ℝ) / p by ring, h4]
  have hrpow_lt : ‖D1p0.dilate volume pE lam hlam (talentiProfileD1p0 n p) -
      talentiProfileD1p0 n p‖ ^ p < ε ^ p := by rwa [hnorm_pow]
  by_contra hge
  exact not_le.mpr hrpow_lt (Real.rpow_le_rpow hε.le (le_of_not_gt hge) hp0.le)

private lemma talentiBubble_rpow_pairing_le {n : ℕ} {p lam : ℝ} (hp : 1 < p) (hpn : p < n)
    (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
    let fu := D1p0.sobolevEmbeddingL hexp u
    Integrable (fun y ↦ talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1) *
      (fu : EuclideanSpace ℝ (Fin n) → ℝ) y) volume ∧
    Integrable (fun y ↦ talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1) *
      talentiProfile p y) volume ∧
    |∫ y : EuclideanSpace ℝ (Fin n), talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1) *
        ((fu : EuclideanSpace ℝ (Fin n) → ℝ) y - talentiProfile p y)| ≤
      ‖D1p0.sobolevEmbeddingL
        (mu := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (Omega := ⊤)
        (p := ENNReal.ofReal p) hexp‖ * ‖u - talentiProfileD1p0 n p‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let pE := ENNReal.ofReal p
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_eq : nu = volume := Measure.restrict_univ
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hps1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  have hps0 : 0 < sobolevConjugate n p := zero_lt_one.trans hps1
  have hps_sub : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) := ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  let fu : Lp ℝ psE nu := D1p0.sobolevEmbeddingL hexp u
  have hfu_mem : MemLp (fu : E → ℝ) psE volume := by rw [← hnu_eq]; exact Lp.memLp fu
  let qsE := ENNReal.ofReal (sobolevConjugate n p / (sobolevConjugate n p - 1))
  have hqs_fact : Fact ((1 : ℝ≥0∞) ≤ qsE) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by
      rw [le_div_iff₀ hps_sub]; linarith)⟩
  have hconj : qsE.HolderConjugate psE := (holderConjugate_ofReal_div_sub_one hps1).symm
  have hU_mem : MemLp (fun y : E ↦
      talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1)) qsE volume := by
    have hq0 : 0 < sobolevConjugate n p / (sobolevConjugate n p - 1) := div_pos hps0 hps_sub
    have hcont : Continuous (fun y : E ↦
        talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1)) :=
      (contDiff_talentiBubble hp 1 lam y₀).continuous.rpow_const fun _ ↦ Or.inr hps_sub.le
    rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
    obtain ⟨C, _, hC⟩ := exists_talentiBubble_le_mul_talentiProfile (n := n) (p := p)
      (lam₁ := lam) (lam₂ := lam) (R₀ := ‖y₀‖) hp hpn hlam
    refine ((integrable_talentiProfile_rpow_sobolevConjugate (n := n) hp hpn).const_mul
      (C ^ sobolevConjugate n p)).mono'
      (hcont.norm.rpow_const (fun _ ↦ Or.inr hq0.le)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hU_nn := talentiBubble_nonneg hp hpn zero_le_one hlam y₀ y
    have hV_nn := talentiProfile_nonneg hp hpn y
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hU_nn _),
      ← Real.rpow_mul hU_nn, mul_div_cancel₀ _ hps_sub.ne',
      ← Real.mul_rpow (by positivity) hV_nn]
    exact Real.rpow_le_rpow hU_nn (hC lam y₀ y le_rfl le_rfl le_rfl) hps0.le
  let B := ContinuousLinearMap.mul ℝ ℝ
  have hU_int_mul {g : E → ℝ} (hg : MemLp g psE volume) :
      Integrable (fun y : E ↦
        talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1) * g y) volume := by
    have h1 : Integrable (fun y : E ↦ B ((hU_mem.toLp _) y) ((hg.toLp g) y)) volume :=
      L1.integrable_coeFn (B.holderL volume qsE psE 1 (hU_mem.toLp _) (hg.toLp g))
        |>.congr (B.coeFn_holder (hU_mem.toLp _) (hg.toLp g))
    refine h1.congr ?_
    filter_upwards [hU_mem.coeFn_toLp, hg.coeFn_toLp] with y hy1 hy2
    dsimp only [B]; rw [ContinuousLinearMap.mul_apply', hy1, hy2]
  refine ⟨hU_int_mul hfu_mem, hU_int_mul (memLp_talentiProfile hp hpn), ?_⟩
  have hdiff_mem : MemLp (fun y : E ↦ (fu : E → ℝ) y - talentiProfile p y) psE volume :=
    hfu_mem.sub (memLp_talentiProfile hp hpn)
  have hU_lp_norm : (eLpNorm (fun y : E ↦
      talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1)) qsE volume).toReal = 1 := by
    rw [← Lp.norm_toLp _ hU_mem]
    have hq0 : 0 < sobolevConjugate n p / (sobolevConjugate n p - 1) := div_pos hps0 hps_sub
    have hrpow := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top (hU_mem.toLp _)
    rw [ENNReal.toReal_ofReal hq0.le] at hrpow
    have h1 : ∫ y : E, ‖(hU_mem.toLp _ : E → ℝ) y‖ ^
        (sobolevConjugate n p / (sobolevConjugate n p - 1)) = 1 := by
      have hintU : ∫ y : E, talentiBubble p 1 lam y₀ y ^ sobolevConjugate n p = 1 := by
        simpa [Real.one_rpow] using
          integral_talentiBubble_rpow_sobolevConjugate (n := n) hp hpn zero_le_one hlam y₀
      refine (integral_congr_ae ?_).trans hintU
      filter_upwards [hU_mem.coeFn_toLp] with y hy
      have hU_nn := talentiBubble_nonneg hp hpn zero_le_one hlam y₀ y
      rw [hy, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hU_nn _),
        ← Real.rpow_mul hU_nn, mul_div_cancel₀ _ hps_sub.ne']
    rw [h1] at hrpow
    exact (Real.rpow_left_inj (norm_nonneg _) zero_le_one hq0.ne').mp (by simpa using hrpow.symm)
  have hdiff_lp_norm : (eLpNorm (fun y : E ↦ (fu : E → ℝ) y - talentiProfile p y) psE
      volume).toReal = ‖D1p0.sobolevEmbeddingL hexp (u - talentiProfileD1p0 n p)‖ := by
    rw [← Lp.norm_toLp _ hdiff_mem]
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.mpr hps0).ne'
      ENNReal.ofReal_ne_top (hdiff_mem.toLp _)
    have h2 := Lp.integral_abs_rpow_sobolevConjugate_eq_norm_rpow hp hpn
      (D1p0.sobolevEmbeddingL hexp (u - talentiProfileD1p0 n p))
    rw [ENNReal.toReal_ofReal hps0.le] at h1
    have heq_int : ∫ y : E, ‖(hdiff_mem.toLp _ : E → ℝ) y‖ ^ sobolevConjugate n p =
        ∫ y : E, |(D1p0.sobolevEmbeddingL hexp (u - talentiProfileD1p0 n p) : E → ℝ) y| ^
          sobolevConjugate n p := by
      refine integral_congr_ae ?_
      have hsub_ae : (D1p0.sobolevEmbeddingL hexp (u - talentiProfileD1p0 n p) : E → ℝ) =ᵐ[volume]
          fun y ↦ (fu : E → ℝ) y - talentiProfile p y := by
        rw [map_sub]
        have hLp_sub := (ae_restrict_iff' MeasurableSet.univ).mp
          (Lp.coeFn_sub fu (D1p0.sobolevEmbeddingL hexp (talentiProfileD1p0 n p))) |>.mono
            fun _ hx ↦ hx trivial
        filter_upwards [hLp_sub, sobolevEmbeddingL_talentiProfileD1p0_ae hp hpn] with y h1 h2
        rw [h1, Pi.sub_apply, h2]
      filter_upwards [hdiff_mem.coeFn_toLp, hsub_ae] with y hy1 hy2
      rw [hy1, hy2, Real.norm_eq_abs]
    rw [heq_int, h2] at h1
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hps0.ne').mp h1.symm
  have hen := enorm_integral_smul_le (𝕜 := ℝ) (F := ℝ) (μ := volume) (p := qsE) (q := psE)
    (a := fun y : E ↦ talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1))
    (f := fun y : E ↦ (fu : E → ℝ) y - talentiProfile p y)
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hU_mem.eLpNorm_ne_top hdiff_mem.eLpNorm_ne_top) hen
  rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, hU_lp_norm, hdiff_lp_norm, one_mul]
    at htoReal
  simp only [smul_eq_mul] at htoReal
  exact htoReal.trans
    ((D1p0.sobolevEmbeddingL (mu := (volume : Measure E)) (Omega := ⊤) (p := pE) hexp).le_opNorm _)

private lemma rescaled_remainder_sobolevEmbeddingL_ae {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hlam_pos : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
    let fu := D1p0.sobolevEmbeddingL hexp u
    let v := c⁻¹ • D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (ENNReal.ofReal p) lam⁻¹ (inv_pos.mpr hlam_pos)
        (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) y₀ u) -
      talentiProfileD1p0 n p
    (D1p0.sobolevEmbeddingL hexp v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] fun z ↦
      c⁻¹ * lam ^ (((n : ℝ) - p) / p) *
        (fu : EuclideanSpace ℝ (Fin n) → ℝ) (lam • z + y₀) - talentiProfile p z := by
  intro hexp fu v
  let E := EuclideanSpace ℝ (Fin n)
  let pE := ENNReal.ofReal p
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_haar : nu.IsAddHaarMeasure := by dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) := ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  have hae_of_nu {P : E → Prop} (h : ∀ᵐ x ∂nu, P x) : ∀ᵐ x ∂(volume : Measure E), P x :=
    (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
  let g1 := nu.translateLp psE y₀ fu
  let g2 := nu.dilateLp ℝ psE lam⁻¹ (inv_pos.mpr hlam_pos) g1
  have hmap : D1p0.sobolevEmbeddingL hexp v =
      c⁻¹ • g2 - D1p0.sobolevEmbeddingL hexp (talentiProfileD1p0 n p) := by
    dsimp only [v, g2, g1, fu, hexp, psE, pE, nu]
    rw [map_sub, map_smul, D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top hexp,
      D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top hexp]
  have hsub := hae_of_nu (Lp.coeFn_sub (c⁻¹ • g2)
    (D1p0.sobolevEmbeddingL hexp (talentiProfileD1p0 n p)))
  have hsm := hae_of_nu (Lp.coeFn_smul c⁻¹ g2)
  have hdil := hae_of_nu (Measure.coeFn_dilateLp (μ := nu) (𝕜 := ℝ) (inv_pos.mpr hlam_pos) g1)
  have htr := hae_of_nu (Measure.coeFn_translateLp (mu := nu) y₀ fu)
  have htr_comp := (Measure.quasiMeasurePreserving_smul volume hlam_pos.ne').ae_eq_comp htr
  filter_upwards [hsub, hsm, hdil, htr_comp, sobolevEmbeddingL_talentiProfileD1p0_ae hp hpn]
    with z h1 h2 h3 h4 h5
  rw [hmap]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, inv_inv, h4, h5, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (sobolevConjugate_pos hp0 hpn).le]
  have hexp_eq : (lam⁻¹) ^ (-((n : ℝ) / sobolevConjugate n p)) = lam ^ (((n : ℝ) - p) / p) := by
    have h1' : (n : ℝ) / sobolevConjugate n p = ((n : ℝ) - p) / p := by
      rw [sobolevConjugate_def]
      have hn0 : (n : ℝ) ≠ 0 := (hp0.trans hpn).ne'
      have hnp : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
      field_simp [hp0.ne', hn0, hnp]
    rw [h1', Real.inv_rpow hlam_pos.le, Real.rpow_neg hlam_pos.le, inv_inv]
  rw [hexp_eq, mul_assoc]

private lemma talentiBubble_mode_change_of_var {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hc_pos : 0 < c) (hlam_pos : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) (M f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin n),
        talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
          (lam ^ (-((n : ℝ) - p) / p) * M (lam⁻¹ • (y - y₀))) * f y =
      c * ∫ z : EuclideanSpace ℝ (Fin n),
        talentiProfile p z ^ (sobolevConjugate n p - 2) * M z *
          (c⁻¹ * lam ^ (((n : ℝ) - p) / p) * f (lam • z + y₀)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hchg := integral_comp_inv_smul_sub (n := n) hlam_pos y₀
    (fun z : EuclideanSpace ℝ (Fin n) ↦ talentiProfile p z ^ (sobolevConjugate n p - 2) * M z *
      f (lam • z + y₀))
  have hlam_exp : lam ^ (n : ℝ) * (lam ^ (-((n : ℝ) - p) / p)) ^ (sobolevConjugate n p - 2) *
      lam ^ (-((n : ℝ) - p) / p) = lam ^ (((n : ℝ) - p) / p) := by
    rw [← Real.rpow_mul hlam_pos.le, ← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos]
    congr 1
    have hsub := sub_div_mul_sobolevConjugate hp0.ne' hpn
    calc (n : ℝ) + -((n : ℝ) - p) / p * (sobolevConjugate n p - 2) + -((n : ℝ) - p) / p
        = (n : ℝ) - (((n : ℝ) - p) / p * sobolevConjugate n p) + ((n : ℝ) - p) / p := by ring
      _ = (n : ℝ) - (n : ℝ) + ((n : ℝ) - p) / p := by rw [hsub]
      _ = ((n : ℝ) - p) / p := by ring
  have hlhs : (fun y : EuclideanSpace ℝ (Fin n) ↦
        talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
          (lam ^ (-((n : ℝ) - p) / p) * M (lam⁻¹ • (y - y₀))) * f y) =
      fun y ↦ ((lam ^ (-((n : ℝ) - p) / p)) ^ (sobolevConjugate n p - 2) *
        lam ^ (-((n : ℝ) - p) / p)) *
        (talentiProfile p (lam⁻¹ • (y - y₀)) ^ (sobolevConjugate n p - 2) *
          M (lam⁻¹ • (y - y₀)) * f (lam • (lam⁻¹ • (y - y₀)) + y₀)) := by
    ext y
    have hy : lam • (lam⁻¹ • (y - y₀)) + y₀ = y := by
      rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul, sub_add_cancel]
    rw [hy, talentiBubble_def, one_mul,
      Real.mul_rpow (Real.rpow_nonneg hlam_pos.le _) (talentiProfile_nonneg hp hpn _)]
    ring
  rw [hlhs, integral_const_mul, hchg, ← integral_const_mul,
    ← integral_const_mul c, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have : c * (talentiProfile p z ^ (sobolevConjugate n p - 2) * M z *
        (c⁻¹ * lam ^ (((n : ℝ) - p) / p) * f (lam • z + y₀))) =
      lam ^ (((n : ℝ) - p) / p) *
        (talentiProfile p z ^ (sobolevConjugate n p - 2) * M z * f (lam • z + y₀)) := by
    field_simp [hc_pos.ne']
  rw [this, ← hlam_exp]; ring

private lemma integrable_talentiProfile_rpow_sub_two_mode_mul {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    {M : EuclideanSpace ℝ (Fin n) → ℝ} (hM_meas : AEStronglyMeasurable M volume)
    {K_M : ℝ} (hM_le : ∀ y, |M y| ≤ K_M * talentiProfile p y)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : MemLp g (ENNReal.ofReal (sobolevConjugate n p)) volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      talentiProfile p y ^ (sobolevConjugate n p - 2) * M y * g y) volume := by
  have hVf := integrable_talentiProfile_rpow_sub_one_mul hp hpn hg.abs
  refine (hVf.const_mul K_M).mono'
    ((((contDiff_talentiProfile hp).continuous.rpow_const fun _ ↦
      Or.inr (sub_nonneg.mpr hps2.le)).aestronglyMeasurable.mul hM_meas).mul
      hg.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  have hV_pos := talentiProfile_pos hp hpn y
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hV_pos.le _)]
  calc talentiProfile p y ^ (sobolevConjugate n p - 2) * |M y| * |g y|
      ≤ talentiProfile p y ^ (sobolevConjugate n p - 2) *
          (K_M * talentiProfile p y) * |g y| := by
        gcongr; exact hM_le y
    _ = K_M * ((talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiProfile p y) *
          |g y|) := by ring
    _ = K_M * (talentiProfile p y ^ (sobolevConjugate n p - 1) * |g y|) := by
        rw [← Real.rpow_add_one hV_pos.ne']; congr 3; ring

private lemma rescaled_memLp_of_remainder_ae {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) {fv g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfv : MemLp fv (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hae : fv =ᵐ[volume] fun z ↦ g z - talentiProfile p z) :
    MemLp g (ENNReal.ofReal (sobolevConjugate n p)) volume := by
  refine (hfv.add (memLp_talentiProfile hp hpn)).ae_eq ?_
  filter_upwards [hae] with z hz
  rw [Pi.add_apply, hz, sub_add_cancel]

private lemma integral_mode_mul_remainder_eq_sub {n : ℕ} {p K_M : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    {M fv g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM_meas : AEStronglyMeasurable M volume)
    (hM_le : ∀ y, |M y| ≤ K_M * talentiProfile p y)
    (hfv_mem : MemLp fv (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hae : fv =ᵐ[volume] fun z ↦ g z - talentiProfile p z) :
    ∫ z : EuclideanSpace ℝ (Fin n),
        talentiProfile p z ^ (sobolevConjugate n p - 2) * M z * fv z =
      (∫ z : EuclideanSpace ℝ (Fin n),
        talentiProfile p z ^ (sobolevConjugate n p - 2) * M z * g z) -
      (∫ z : EuclideanSpace ℝ (Fin n),
        talentiProfile p z ^ (sobolevConjugate n p - 2) * M z * talentiProfile p z) := by
  have hg_mem := rescaled_memLp_of_remainder_ae hp hpn hfv_mem hae
  have hint_a := integrable_talentiProfile_rpow_sub_two_mode_mul hp hpn hps2 hM_meas hM_le hg_mem
  have hint_b := integrable_talentiProfile_rpow_sub_two_mode_mul hp hpn hps2 hM_meas hM_le
    (memLp_talentiProfile hp hpn)
  rw [← integral_sub hint_a hint_b]
  refine integral_congr_ae ?_
  filter_upwards [hae] with z hz
  rw [hz]; ring

private lemma localMin_amp_orthogonality {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    (hc_pos : 0 < c) (hlam_pos : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    {fu fv : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfv_mem : MemLp fv (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hfv_ae : fv =ᵐ[volume] fun z ↦
      c⁻¹ * lam ^ (((n : ℝ) - p) / p) * fu (lam • z + y₀) - talentiProfile p z)
    (hloc_c : IsLocalMin (fun s : ℝ ↦
      s ^ sobolevConjugate n p / sobolevConjugate n p -
        s ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
          ∫ y : EuclideanSpace ℝ (Fin n),
            talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1) * fu y) c) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0 := by
  have hps1 : 1 < sobolevConjugate n p := by linarith
  have hps0 : 0 < sobolevConjugate n p := zero_lt_one.trans hps1
  have hps_sub : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  set I0 := ∫ y : EuclideanSpace ℝ (Fin n),
    talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 1) * fu y
  have hd_c : HasDerivAt (fun s : ℝ ↦
        s ^ sobolevConjugate n p / sobolevConjugate n p -
          s ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) * I0)
      (c ^ (sobolevConjugate n p - 1) - c ^ (sobolevConjugate n p - 2) * I0) c := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ sobolevConjugate n p / sobolevConjugate n p)
        (c ^ (sobolevConjugate n p - 1)) c := by
      refine ((Real.hasDerivAt_rpow_const (Or.inl hc_pos.ne')).div_const _).congr_deriv ?_
      field_simp [hps0.ne']
    have h2 : HasDerivAt
        (fun s : ℝ ↦ s ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) * I0)
        (c ^ (sobolevConjugate n p - 2) * I0) c := by
      refine (((Real.hasDerivAt_rpow_const (p := sobolevConjugate n p - 1)
        (Or.inl hc_pos.ne')).div_const _).mul_const I0).congr_deriv ?_
      have hsub : sobolevConjugate n p - 1 - 1 = sobolevConjugate n p - 2 := by ring
      rw [hsub]; field_simp [hps_sub.ne']
    exact h1.sub h2
  have hzero_c := hloc_c.hasDerivAt_eq_zero hd_c
  have hI0_eq_c : I0 = c := by
    have hpow : c ^ (sobolevConjugate n p - 1) = c ^ (sobolevConjugate n p - 2) * c := by
      rw [← Real.rpow_add_one hc_pos.ne']; congr 1; ring
    rw [hpow] at hzero_c
    have hc2 : c ^ (sobolevConjugate n p - 2) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
    have : c ^ (sobolevConjugate n p - 2) * (c - I0) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hc2]
  have hI0_cov : I0 = c * ∫ z : EuclideanSpace ℝ (Fin n),
      talentiProfile p z ^ (sobolevConjugate n p - 2) * talentiAmpMode p z *
        (c⁻¹ * lam ^ (((n : ℝ) - p) / p) * fu (lam • z + y₀)) := by
    rw [← talentiBubble_mode_change_of_var hp hpn hc_pos hlam_pos y₀ (talentiAmpMode p)]
    dsimp only [I0]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have hU_pos := talentiBubble_pos hp hpn one_pos hlam_pos y₀ y
    have hU_eq : lam ^ (-((n : ℝ) - p) / p) * talentiAmpMode p (lam⁻¹ • (y - y₀)) =
        talentiBubble p 1 lam y₀ y := by simp [talentiAmpMode_def, talentiBubble_def]
    rw [hU_eq, ← Real.rpow_add_one hU_pos.ne']; congr 2; ring
  have h1_int : ∫ z : EuclideanSpace ℝ (Fin n),
      talentiProfile p z ^ (sobolevConjugate n p - 2) * talentiAmpMode p z *
        (c⁻¹ * lam ^ (((n : ℝ) - p) / p) * fu (lam • z + y₀)) = 1 := by
    have : c * ∫ z : EuclideanSpace ℝ (Fin n),
        talentiProfile p z ^ (sobolevConjugate n p - 2) * talentiAmpMode p z *
          (c⁻¹ * lam ^ (((n : ℝ) - p) / p) * fu (lam • z + y₀)) = c * 1 := by
      rw [← hI0_cov, hI0_eq_c, mul_one]
    exact mul_left_cancel₀ hc_pos.ne' this
  have hV_int : ∫ z : EuclideanSpace ℝ (Fin n),
      talentiProfile p z ^ (sobolevConjugate n p - 2) * talentiAmpMode p z *
        talentiProfile p z = 1 := by
    rw [← integral_talentiProfile_rpow_sobolevConjugate (n := n) hp hpn]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hV_pos := talentiProfile_pos hp hpn z
    rw [talentiAmpMode_def, mul_assoc, ← sq, ← Real.rpow_natCast (talentiProfile p z) 2,
      ← Real.rpow_add hV_pos]; congr 1; push_cast; ring
  have hamp_le : ∀ y : EuclideanSpace ℝ (Fin n), |talentiAmpMode p y| ≤ 1 * talentiProfile p y :=
    fun y ↦ by rw [talentiAmpMode_def, abs_of_nonneg (talentiProfile_nonneg hp hpn y), one_mul]
  rw [integral_mode_mul_remainder_eq_sub (M := talentiAmpMode p) hp hpn hps2
    (contDiff_talentiProfile hp).continuous.aestronglyMeasurable hamp_le hfv_mem hfv_ae,
    h1_int, hV_int, sub_self]

private lemma localMin_dil_orthogonality {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    (hc_pos : 0 < c) (hlam_pos : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    {fu fv : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfu_mem : MemLp fu (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hfv_mem : MemLp fv (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hfv_ae : fv =ᵐ[volume] fun z ↦
      c⁻¹ * lam ^ (((n : ℝ) - p) / p) * fu (lam • z + y₀) - talentiProfile p z)
    (hloc_lam : IsLocalMin (fun s : ℝ ↦
      c ^ sobolevConjugate n p / sobolevConjugate n p -
        c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
          ∫ y : EuclideanSpace ℝ (Fin n),
            talentiBubble p 1 s y₀ y ^ (sobolevConjugate n p - 1) * fu y) lam) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y * fv y = 0 := by
  have hps_sub : 0 < sobolevConjugate n p - 1 := by linarith
  have hd_I := hasDerivAt_integral_talentiBubble_lam hp hpn hps2 hlam_pos y₀ hfu_mem
  have hd_lam := ((hasDerivAt_const lam (c ^ sobolevConjugate n p / sobolevConjugate n p)).sub
    (hd_I.const_mul (c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1)))).congr_deriv
    (zero_sub _)
  have hzero_lam : -(c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
      (-(sobolevConjugate n p - 1) * lam⁻¹ * ∫ y : EuclideanSpace ℝ (Fin n),
        talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
          (lam ^ (-((n : ℝ) - p) / p) * talentiDilMode p (lam⁻¹ • (y - y₀))) *
          fu y)) = 0 := hloc_lam.hasDerivAt_eq_zero hd_lam
  have hcoeff_ne : c ^ (sobolevConjugate n p - 1) * lam⁻¹ ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos hc_pos _).ne' (inv_ne_zero hlam_pos.ne')
  have hI_zero : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
        (lam ^ (-((n : ℝ) - p) / p) * talentiDilMode p (lam⁻¹ • (y - y₀))) * fu y = 0 := by
    set J := ∫ y : EuclideanSpace ℝ (Fin n),
      talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
        (lam ^ (-((n : ℝ) - p) / p) * talentiDilMode p (lam⁻¹ • (y - y₀))) * fu y
    have hsimp : -(c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
        (-(sobolevConjugate n p - 1) * lam⁻¹ * J)) =
        (c ^ (sobolevConjugate n p - 1) * lam⁻¹) * J := by
      field_simp [hps_sub.ne']
    change -(c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
      (-(sobolevConjugate n p - 1) * lam⁻¹ * J)) = 0 at hzero_lam
    rw [hsimp] at hzero_lam
    exact (mul_eq_zero.mp hzero_lam).resolve_left hcoeff_ne
  rw [talentiBubble_mode_change_of_var hp hpn hc_pos hlam_pos y₀ (talentiDilMode p)] at hI_zero
  have hres_zero := (mul_eq_zero.mp hI_zero).resolve_left hc_pos.ne'
  have hV_zero : ∫ z : EuclideanSpace ℝ (Fin n),
      talentiProfile p z ^ (sobolevConjugate n p - 2) * talentiDilMode p z *
        talentiProfile p z = 0 := by
    rw [← integral_talentiProfile_rpow_mul_talentiDilMode (n := n) hp hpn]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hV_pos := talentiProfile_pos hp hpn z
    have : talentiProfile p z ^ (sobolevConjugate n p - 2) * talentiDilMode p z *
        talentiProfile p z =
        (talentiProfile p z ^ (sobolevConjugate n p - 2) * talentiProfile p z) *
          talentiDilMode p z := by ring
    rw [this, ← Real.rpow_add_one hV_pos.ne']; congr 2; ring
  have hdil_c : Continuous (talentiDilMode (n := n) p) := by
    have hV' : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ talentiRadialDeriv n p ‖y‖) := by
      have : (fun y : EuclideanSpace ℝ (Fin n) ↦ talentiRadialDeriv n p ‖y‖) =
          fun y ↦ -‖gradient (talentiProfile p) y‖ := by
        ext y; rw [norm_gradient_talentiProfile hp hpn y]
        by_cases hy : y = 0
        · simp [hy, talentiRadialDeriv_zero n hp]
        · rw [abs_of_neg (talentiRadialDeriv_neg hp hpn (norm_pos_iff.mpr hy)), neg_neg]
      rw [this]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)).norm.neg
    rw [show (talentiDilMode (n := n) p) = fun y ↦
      (((n : ℝ) - p) / p) * talentiProfile p y + ‖y‖ * talentiRadialDeriv n p ‖y‖ from
      funext (talentiDilMode_def p)]
    exact (continuous_const.mul (contDiff_talentiProfile hp).continuous).add
      (continuous_norm.mul hV')
  rw [integral_mode_mul_remainder_eq_sub hp hpn hps2 hdil_c.aestronglyMeasurable
    (abs_talentiDilMode_le_mul_talentiProfile hp hpn) hfv_mem hfv_ae,
    hres_zero, hV_zero, sub_self]

private lemma localMin_trans_orthogonality {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    (hc_pos : 0 < c) (hlam_pos : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    {fu fv : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfu_mem : MemLp fu (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hfv_mem : MemLp fv (ENNReal.ofReal (sobolevConjugate n p)) volume)
    (hfv_ae : fv =ᵐ[volume] fun z ↦
      c⁻¹ * lam ^ (((n : ℝ) - p) / p) * fu (lam • z + y₀) - talentiProfile p z)
    (hloc_i : IsLocalMin (fun t : ℝ ↦
      c ^ sobolevConjugate n p / sobolevConjugate n p -
        c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
          ∫ y : EuclideanSpace ℝ (Fin n),
            talentiBubble p 1 lam (y₀ + t • EuclideanSpace.single i 1) y ^
              (sobolevConjugate n p - 1) * fu y) 0) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y * fv y = 0 := by
  have hps_sub : 0 < sobolevConjugate n p - 1 := by linarith
  have hd_I := hasDerivAt_integral_talentiBubble_coord hp hpn hps2 hlam_pos y₀ i hfu_mem
  have hd_i := ((hasDerivAt_const (0 : ℝ) (c ^ sobolevConjugate n p / sobolevConjugate n p)).sub
    (hd_I.const_mul (c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1)))).congr_deriv
    (zero_sub _)
  have hzero_i : -(c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
      ((sobolevConjugate n p - 1) * lam⁻¹ * ∫ y : EuclideanSpace ℝ (Fin n),
        talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
          (lam ^ (-((n : ℝ) - p) / p) * talentiTransMode p i (lam⁻¹ • (y - y₀))) *
          fu y)) = 0 := hloc_i.hasDerivAt_eq_zero hd_i
  have hcoeff_ne : -(c ^ (sobolevConjugate n p - 1) * lam⁻¹) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (Real.rpow_pos_of_pos hc_pos _).ne' (inv_ne_zero hlam_pos.ne'))
  have hI_zero : ∫ y : EuclideanSpace ℝ (Fin n),
      talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
        (lam ^ (-((n : ℝ) - p) / p) * talentiTransMode p i (lam⁻¹ • (y - y₀))) * fu y = 0 := by
    set J := ∫ y : EuclideanSpace ℝ (Fin n),
      talentiBubble p 1 lam y₀ y ^ (sobolevConjugate n p - 2) *
        (lam ^ (-((n : ℝ) - p) / p) * talentiTransMode p i (lam⁻¹ • (y - y₀))) * fu y
    have hsimp : -(c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
        ((sobolevConjugate n p - 1) * lam⁻¹ * J)) =
        (-(c ^ (sobolevConjugate n p - 1) * lam⁻¹)) * J := by
      field_simp [hps_sub.ne']
    change -(c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
      ((sobolevConjugate n p - 1) * lam⁻¹ * J)) = 0 at hzero_i
    rw [hsimp] at hzero_i
    exact (mul_eq_zero.mp hzero_i).resolve_left hcoeff_ne
  rw [talentiBubble_mode_change_of_var hp hpn hc_pos hlam_pos y₀
    (talentiTransMode p i)] at hI_zero
  have hres_zero := (mul_eq_zero.mp hI_zero).resolve_left hc_pos.ne'
  have hV_zero : ∫ z : EuclideanSpace ℝ (Fin n),
      talentiProfile p z ^ (sobolevConjugate n p - 2) *
        talentiTransMode p i z * talentiProfile p z = 0 := by
    rw [← integral_talentiProfile_rpow_mul_talentiTransMode (n := n) p i]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hV_pos := talentiProfile_pos hp hpn z
    have : talentiProfile p z ^ (sobolevConjugate n p - 2) * talentiTransMode p i z *
        talentiProfile p z =
        (talentiProfile p z ^ (sobolevConjugate n p - 2) * talentiProfile p z) *
          talentiTransMode p i z := by ring
    rw [this, ← Real.rpow_add_one hV_pos.ne']; congr 2; ring
  have htr_c : Continuous (talentiTransMode (n := n) p i) := by
    have : talentiTransMode (n := n) p i = fun y : EuclideanSpace ℝ (Fin n) ↦
        -⟪gradient (talentiProfile p) y, EuclideanSpace.single i 1⟫ :=
      funext fun y ↦ talentiTransMode_eq_neg_inner_gradient hp i y
    rw [this]
    exact (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      ((contDiff_talentiProfile hp).continuous_fderiv one_ne_zero)).inner continuous_const).neg
  rw [integral_mode_mul_remainder_eq_sub hp hpn hps2 htr_c.aestronglyMeasurable
    (abs_talentiTransMode_le_mul_talentiProfile hp hpn i) hfv_mem hfv_ae,
    hres_zero, hV_zero, sub_self]

/-- Rescaled remainder `c⁻¹ • dilate lam⁻¹ (translate y₀ u) - talentiProfileD1p0 n p` in
`D^{1,p}_0(ℝⁿ)` (`0 < lam`), defined as `0` off `{0 < lam}`. -/
def talentiRescaledRemainder {n : ℕ} (p c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p) :=
  if hlam : 0 < lam then
    c⁻¹ • D1p0.dilate volume (ENNReal.ofReal p) lam⁻¹ (inv_pos.mpr hlam)
      (D1p0.translate volume (ENNReal.ofReal p) y₀ u) - talentiProfileD1p0 n p
  else 0

/-- Unfolding lemma for `talentiRescaledRemainder` when `0 < lam`. -/
theorem talentiRescaledRemainder_of_pos {n : ℕ} {p c lam : ℝ} (hlam : 0 < lam)
    (y₀ : EuclideanSpace ℝ (Fin n)) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    talentiRescaledRemainder p c lam y₀ u =
      c⁻¹ • D1p0.dilate volume (ENNReal.ofReal p) lam⁻¹ (inv_pos.mpr hlam)
        (D1p0.translate volume (ENNReal.ofReal p) y₀ u) - talentiProfileD1p0 n p := by
  dsimp only [talentiRescaledRemainder]
  exact dite_eq_left hlam

private lemma talentiVariational_localMin_orthogonality {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hps2 : 2 < sobolevConjugate n p)
    (hc_pos : 0 < c) (hlam_pos : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p))
    (hloc_min :
      let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
      let fu := D1p0.sobolevEmbeddingL hexp u
      IsLocalMin (fun θ : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
        θ.1 ^ sobolevConjugate n p / sobolevConjugate n p -
          θ.1 ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
            ∫ y : EuclideanSpace ℝ (Fin n),
              talentiBubble p 1 θ.2.1 θ.2.2 y ^ (sobolevConjugate n p - 1) *
                (fu : EuclideanSpace ℝ (Fin n) → ℝ) y) (c, lam, y₀)) :
    let fv := D1p0.sobolevEmbeddingL
      (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
      (talentiRescaledRemainder p c lam y₀ u)
    (∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y *
        (fv : EuclideanSpace ℝ (Fin n) → ℝ) y = 0) ∧
    (∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y *
        (fv : EuclideanSpace ℝ (Fin n) → ℝ) y = 0) ∧
    (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
      talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y *
        (fv : EuclideanSpace ℝ (Fin n) → ℝ) y = 0) := by
  intro fv
  let E := EuclideanSpace ℝ (Fin n)
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) := ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
  let fu : Lp ℝ psE nu := D1p0.sobolevEmbeddingL hexp u
  have hmem_of_lp (g : Lp ℝ psE nu) : MemLp (g : E → ℝ) psE volume :=
    (Lp.memLp g).mono_measure (Measure.le_iff.mpr fun s _ ↦ by
      dsimp [nu]; rw [Measure.restrict_univ])
  have hfv_ae : (fv : E → ℝ) =ᵐ[volume] fun z ↦
      c⁻¹ * lam ^ (((n : ℝ) - p) / p) * (fu : E → ℝ) (lam • z + y₀) - talentiProfile p z := by
    have hv_eq : fv = D1p0.sobolevEmbeddingL hexp
        (c⁻¹ • D1p0.dilate volume (ENNReal.ofReal p) lam⁻¹ (inv_pos.mpr hlam_pos)
          (D1p0.translate volume (ENNReal.ofReal p) y₀ u) - talentiProfileD1p0 n p) :=
      congrArg (D1p0.sobolevEmbeddingL hexp) (talentiRescaledRemainder_of_pos hlam_pos y₀ u)
    exact (Filter.EventuallyEq.of_eq (congrArg (fun g : Lp ℝ psE nu ↦ (g : E → ℝ)) hv_eq)).trans
      (rescaled_remainder_sobolevEmbeddingL_ae (c := c) hp hpn hlam_pos y₀ u)
  have hloc_c := hloc_min.comp_continuous (g := fun s : ℝ ↦ (s, lam, y₀))
    (continuous_id.prodMk continuous_const).continuousAt
  have hloc_lam := hloc_min.comp_continuous (g := fun s : ℝ ↦ (c, s, y₀))
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
  refine ⟨localMin_amp_orthogonality hp hpn hps2 hc_pos hlam_pos y₀ (hmem_of_lp fv) hfv_ae hloc_c,
    localMin_dil_orthogonality hp hpn hps2 hc_pos hlam_pos y₀
      (hmem_of_lp fu) (hmem_of_lp fv) hfv_ae hloc_lam, fun i ↦ ?_⟩
  have hγ_tendsto : Tendsto (fun t : ℝ ↦ (c, lam, y₀ + t • EuclideanSpace.single i (1 : ℝ)))
      (𝓝 0) (𝓝 (c, lam, y₀)) := by
    have hc : Continuous (fun t : ℝ ↦ (c, lam, y₀ + t • EuclideanSpace.single i (1 : ℝ))) :=
      continuous_const.prodMk (continuous_const.prodMk
        (continuous_const.add (continuous_id.smul continuous_const)))
    simpa using hc.continuousAt.tendsto (x := (0 : ℝ))
  have hloc_i : IsLocalMin (fun t : ℝ ↦
      c ^ sobolevConjugate n p / sobolevConjugate n p -
        c ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
          ∫ y : E, talentiBubble p 1 lam (y₀ + t • EuclideanSpace.single i 1) y ^
            (sobolevConjugate n p - 1) * (fu : E → ℝ) y) 0 := by
    refine (hγ_tendsto.eventually hloc_min).mono fun t ht ↦ ?_
    simpa only [zero_smul, add_zero] using ht
  exact localMin_trans_orthogonality hp hpn hps2 hc_pos hlam_pos y₀ i
    (hmem_of_lp fu) (hmem_of_lp fv) hfv_ae hloc_i

private lemma d1p0_dilate_inv_cancel {n : ℕ} {p lam : ℝ} (hlam : 0 < lam)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) lam hlam
      (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p)
        lam⁻¹ (inv_pos.mpr hlam) u) = u := by
  apply Subtype.ext
  rw [D1p0.coe_dilate, D1p0.coe_dilate, ← Measure.dilateLp_symm hlam]
  exact LinearIsometryEquiv.apply_symm_apply _ _

private lemma d1p0_translate_neg_cancel {n : ℕ} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (y₀ : EuclideanSpace ℝ (Fin n))
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) (-y₀)
      (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n)))
        (ENNReal.ofReal p) y₀ u) = u := by
  apply Subtype.ext
  rw [D1p0.coe_translate, D1p0.coe_translate, ← Measure.translateLp_symm]
  exact LinearIsometryEquiv.symm_apply_apply _ _

private lemma norm_and_recon_of_lie {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c ε : ℝ} (hc_ge : 1 / 2 ≤ c)
    (T_pos T_neg D_pos D_inv : X ≃ₗᵢ[ℝ] X)
    (hD_cancel : ∀ w, D_pos (D_inv w) = w)
    (hT_cancel : ∀ w, T_neg (T_pos w) = w)
    (u V₀ v B : X)
    (hv_eq : v = c⁻¹ • D_inv (T_pos u) - V₀)
    (hB_eq : B = c • T_neg (D_pos V₀))
    (hu_small : ‖u - V₀‖ < ε / 4)
    (hd1 : ‖T_pos V₀ - V₀‖ < ε / 12)
    (hd2 : ‖D_inv V₀ - V₀‖ < ε / 12)
    (hd3 : ‖c⁻¹ • V₀ - V₀‖ < ε / 6) :
    ‖v‖ < ε ∧ u - B = c • T_neg (D_pos v) ∧ ‖u - B‖ = c * ‖v‖ := by
  have hc_pos : 0 < c := by linarith
  have hcinv_le : c⁻¹ ≤ 2 := by rw [inv_le_comm₀ hc_pos two_pos]; linarith
  let u₁ := T_pos u
  let w₁ := T_pos V₀
  let u₂ := D_inv u₁
  let w₂ := D_inv w₁
  let w₃ := D_inv V₀
  have hstep1 : ‖u₁ - w₁‖ < ε / 4 := by
    rw [show u₁ - w₁ = T_pos (u - V₀) from (map_sub T_pos u V₀).symm, T_pos.norm_map]
    exact hu_small
  have hstep2 : ‖u₂ - w₂‖ < ε / 4 := by
    rw [show u₂ - w₂ = D_inv (u₁ - w₁) from (map_sub D_inv u₁ w₁).symm, D_inv.norm_map]
    exact hstep1
  have hstep3 : ‖w₂ - w₃‖ < ε / 12 := by
    rw [show w₂ - w₃ = D_inv (w₁ - V₀) from (map_sub D_inv w₁ V₀).symm, D_inv.norm_map]
    exact hd1
  have hstep4 : ‖u₂ - V₀‖ < 5 * ε / 12 := by
    have hsum : u₂ - V₀ = (u₂ - w₂) + ((w₂ - w₃) + (w₃ - V₀)) := by abel
    rw [hsum]
    calc ‖(u₂ - w₂) + ((w₂ - w₃) + (w₃ - V₀))‖
        ≤ ‖u₂ - w₂‖ + (‖w₂ - w₃‖ + ‖w₃ - V₀‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ < ε / 4 + (ε / 12 + ε / 12) := add_lt_add hstep2 (add_lt_add hstep3 hd2)
      _ = 5 * ε / 12 := by ring
  have hv_lt_eps : ‖v‖ < ε := by
    rw [hv_eq]
    have hv_split : c⁻¹ • u₂ - V₀ = c⁻¹ • (u₂ - V₀) + (c⁻¹ • V₀ - V₀) := by
      rw [smul_sub, sub_add_sub_cancel]
    rw [hv_split]
    have hsm : ‖c⁻¹ • (u₂ - V₀)‖ < 5 * ε / 6 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      nlinarith [norm_nonneg (u₂ - V₀)]
    calc ‖c⁻¹ • (u₂ - V₀) + (c⁻¹ • V₀ - V₀)‖
        ≤ ‖c⁻¹ • (u₂ - V₀)‖ + ‖c⁻¹ • V₀ - V₀‖ := norm_add_le _ _
      _ < 5 * ε / 6 + ε / 6 := add_lt_add hsm hd3
      _ = ε := by ring
  have hrec : u - B = c • T_neg (D_pos v) := by
    rw [hB_eq, hv_eq, map_sub D_pos, map_smul D_pos, hD_cancel u₁,
      map_sub T_neg, map_smul T_neg, hT_cancel u, smul_sub, smul_smul,
      mul_inv_cancel₀ hc_pos.ne', one_smul]
  refine ⟨hv_lt_eps, hrec, ?_⟩
  rw [hrec, norm_smul, Real.norm_of_nonneg hc_pos.le, T_neg.norm_map, D_pos.norm_map]

/-- Existence of an interior local minimizer `(c, lam, y₀) ∈ B_r(1, 1, 0)` of the Talenti
variational functional `Φ_u` when `‖u - talentiProfileD1p0 n p‖` is small. -/
private lemma exists_talentiVariational_interior_localMin {n : ℕ} {p r : ℝ}
    (hp : 1 < p) (hpn : p < n) (hr_pos : 0 < r) (hr_half : r ≤ 1 / 2)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ∃ δ₀ > 0, ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
      ‖u - talentiProfileD1p0 n p‖ < δ₀ →
      ∃ (c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)),
        |c - 1| < r ∧ |lam - 1| < r ∧ ‖y₀‖ < r ∧
        IsLocalMin (fun θ : ℝ × ℝ × EuclideanSpace ℝ (Fin n) ↦
          θ.1 ^ sobolevConjugate n p / sobolevConjugate n p -
            θ.1 ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
              ∫ y : EuclideanSpace ℝ (Fin n),
                talentiBubble p 1 θ.2.1 θ.2.2 y ^ (sobolevConjugate n p - 1) *
                  (D1p0.sobolevEmbeddingL
                    (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) u :
                      EuclideanSpace ℝ (Fin n) → ℝ) y) (c, lam, y₀) := by
  have hps1 : 1 < sobolevConjugate n p := one_lt_sobolevConjugate hp hpn
  have hps0 : 0 < sobolevConjugate n p := zero_lt_one.trans hps1
  have hps_sub : 0 < sobolevConjugate n p - 1 := sub_pos.mpr hps1
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
  let K : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin n)) :=
    closedBall (1 : ℝ) r ×ˢ
      (closedBall (1 : ℝ) r ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
  let K_int : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin n)) :=
    ball (1 : ℝ) r ×ˢ (ball (1 : ℝ) r ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) r)
  let K_bd : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin n)) := K \ K_int
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall 1 r).prod ((isCompact_closedBall 1 r).prod (isCompact_closedBall 0 r))
  have hK_int_open : IsOpen K_int := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  have hK_bd_cpt : IsCompact K_bd := hK_cpt.diff hK_int_open
  have hK_bd_nonempty : K_bd.Nonempty :=
    ⟨(1 + r, 1, 0), by simp [K, hr_pos.le, abs_of_pos hr_pos],
      by simp [K_int, abs_of_pos hr_pos]⟩
  let Φ : (EuclideanSpace ℝ (Fin n) → ℝ) → (ℝ × ℝ × EuclideanSpace ℝ (Fin n)) → ℝ := fun f θ ↦
    θ.1 ^ sobolevConjugate n p / sobolevConjugate n p -
      θ.1 ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          talentiBubble p 1 θ.2.1 θ.2.2 y ^ (sobolevConjugate n p - 1) * f y
  let m₀ : ℝ := -(1 / (sobolevConjugate n p * (sobolevConjugate n p - 1)))
  have hΦV_0 : Φ (talentiProfile p) (1, 1, 0) = m₀ := by
    dsimp only [Φ, m₀]
    simp only [Real.one_rpow, talentiBubble_one_one_zero]
    have hpow : (fun y : EuclideanSpace ℝ (Fin n) ↦
          talentiProfile p y ^ (sobolevConjugate n p - 1) * talentiProfile p y) =
        fun y : EuclideanSpace ℝ (Fin n) ↦ talentiProfile p y ^ sobolevConjugate n p := by
      ext y; rw [← Real.rpow_add_one (talentiProfile_pos hp hpn y).ne']; congr 1; ring
    rw [hpow, integral_talentiProfile_rpow_sobolevConjugate hp hpn, mul_one]
    field_simp [hps0.ne', hps_sub.ne']; ring
  have hK_pos : ∀ θ ∈ K, 0 < θ.1 ∧ 0 < θ.2.1 := fun θ hθ ↦ by
    have h1 : |θ.1 - 1| ≤ r := by simpa [Real.dist_eq] using hθ.1
    have h2 : |θ.2.1 - 1| ≤ r := by simpa [Real.dist_eq] using hθ.2.1
    rw [abs_le] at h1 h2; constructor <;> linarith
  have hΦ_cont : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
      MemLp f (ENNReal.ofReal (sobolevConjugate n p)) volume → ContinuousOn (Φ f) K := fun hf ↦
    ((continuousOn_fst.rpow_const fun _ _ ↦ Or.inr hps0.le).div_const _).sub
      (((continuousOn_fst.rpow_const fun _ _ ↦ Or.inr hps_sub.le).div_const _).mul
        ((continuousOn_integral_talentiBubble_mul hp hpn hf).comp continuous_snd.continuousOn
          fun θ hθ ↦ ⟨(hK_pos θ hθ).2, trivial⟩))
  obtain ⟨θ_bd, hθ_bd_mem, hθ_bd_min⟩ := hK_bd_cpt.exists_isMinOn hK_bd_nonempty
    ((hΦ_cont (memLp_talentiProfile hp hpn)).mono sdiff_subset)
  have hθ_bd_ne : θ_bd ≠ (1, 1, 0) := fun hEq ↦
    hθ_bd_mem.2 (by rw [hEq]; simp [K_int, hr_pos])
  have hgap_pos : 0 < Φ (talentiProfile p) θ_bd - m₀ := by
    have hpos := hK_pos θ_bd hθ_bd_mem.1
    linarith [talentiVariational_profile_strict_min hp hpn hpos.1 hpos.2 θ_bd.2.2 hθ_bd_ne]
  let m_gap : ℝ := Φ (talentiProfile p) θ_bd - m₀
  let C_sobolev : ℝ :=
    ‖D1p0.sobolevEmbeddingL (mu := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (Omega := ⊤) (p := ENNReal.ofReal p) hexp‖
  let C_lip : ℝ :=
    (3 / 2 : ℝ) ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) * C_sobolev
  have hC_lip_nn : 0 ≤ C_lip := by dsimp [C_lip, C_sobolev]; positivity
  let δ₀ : ℝ := m_gap / (3 * (C_lip + 1))
  refine ⟨δ₀, div_pos hgap_pos (by positivity), fun u hu ↦ ?_⟩
  let fu := D1p0.sobolevEmbeddingL hexp u
  have hfu_mem : MemLp (fu : EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal (sobolevConjugate n p)) volume :=
    (Lp.memLp fu).mono_measure (Measure.le_iff.mpr fun s _ ↦ by
      rw [Opens.coe_top, Measure.restrict_univ])
  have hΦ_diff : ∀ θ ∈ K,
      |Φ (fu : EuclideanSpace ℝ (Fin n) → ℝ) θ - Φ (talentiProfile p) θ| ≤
        C_lip * ‖u - talentiProfileD1p0 n p‖ := by
    intro θ hθ
    have hpos := hK_pos θ hθ
    have hc_le : θ.1 ≤ 3 / 2 := by
      have h1 : |θ.1 - 1| ≤ r := by simpa [Real.dist_eq] using hθ.1
      rw [abs_le] at h1; linarith
    obtain ⟨hint1, hint2, hHolder⟩ := talentiBubble_rpow_pairing_le hp hpn hpos.2 θ.2.2 u
    have hsub_eq : Φ (fu : EuclideanSpace ℝ (Fin n) → ℝ) θ - Φ (talentiProfile p) θ =
        -(θ.1 ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1)) *
          ∫ y : EuclideanSpace ℝ (Fin n),
            talentiBubble p 1 θ.2.1 θ.2.2 y ^ (sobolevConjugate n p - 1) *
              ((fu : EuclideanSpace ℝ (Fin n) → ℝ) y - talentiProfile p y) := by
      dsimp only [Φ]
      have : ∫ y : EuclideanSpace ℝ (Fin n),
            talentiBubble p 1 θ.2.1 θ.2.2 y ^ (sobolevConjugate n p - 1) *
              ((fu : EuclideanSpace ℝ (Fin n) → ℝ) y - talentiProfile p y) =
          (∫ y : EuclideanSpace ℝ (Fin n),
            talentiBubble p 1 θ.2.1 θ.2.2 y ^ (sobolevConjugate n p - 1) *
              (fu : EuclideanSpace ℝ (Fin n) → ℝ) y) -
          (∫ y : EuclideanSpace ℝ (Fin n),
            talentiBubble p 1 θ.2.1 θ.2.2 y ^ (sobolevConjugate n p - 1) *
              talentiProfile p y) := by
        rw [← integral_sub hint1 hint2]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [this]; ring
    rw [hsub_eq, abs_mul, abs_neg, abs_of_pos (div_pos (Real.rpow_pos_of_pos hpos.1 _) hps_sub)]
    have hpow_le : θ.1 ^ (sobolevConjugate n p - 1) ≤ (3 / 2 : ℝ) ^ (sobolevConjugate n p - 1) :=
      Real.rpow_le_rpow hpos.1.le hc_le hps_sub.le
    calc θ.1 ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1) *
            |∫ y : EuclideanSpace ℝ (Fin n),
              talentiBubble p 1 θ.2.1 θ.2.2 y ^ (sobolevConjugate n p - 1) *
                ((fu : EuclideanSpace ℝ (Fin n) → ℝ) y - talentiProfile p y)|
        ≤ ((3 / 2 : ℝ) ^ (sobolevConjugate n p - 1) / (sobolevConjugate n p - 1)) *
            (C_sobolev * ‖u - talentiProfileD1p0 n p‖) :=
          mul_le_mul (div_le_div_of_nonneg_right hpow_le hps_sub.le) hHolder (abs_nonneg _)
            (by positivity)
      _ = C_lip * ‖u - talentiProfileD1p0 n p‖ := by dsimp only [C_lip]; ring
  obtain ⟨θ, hθ_mem, hθ_min⟩ :=
    hK_cpt.exists_isMinOn ⟨(1, 1, 0), by simp [K, hr_pos.le]⟩ (hΦ_cont hfu_mem)
  have hpert_small : C_lip * ‖u - talentiProfileD1p0 n p‖ < m_gap / 3 := by
    have h1 : C_lip * ‖u - talentiProfileD1p0 n p‖ ≤ C_lip * δ₀ :=
      mul_le_mul_of_nonneg_left hu.le hC_lip_nn
    have h2 : C_lip * δ₀ < m_gap / 3 := by
      have hdiv : C_lip / (C_lip + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hmul_eq : C_lip * δ₀ = (C_lip / (C_lip + 1)) * (m_gap / 3) := by
        dsimp only [δ₀]; field_simp [show C_lip + 1 ≠ 0 by linarith]
      calc C_lip * δ₀ = (C_lip / (C_lip + 1)) * (m_gap / 3) := hmul_eq
        _ < 1 * (m_gap / 3) := mul_lt_mul_of_pos_right hdiv (by positivity)
        _ = m_gap / 3 := one_mul _
    exact h1.trans_lt h2
  have hθ_int : θ ∈ K_int := by
    by_contra hnot
    have hbd : θ ∈ K_bd := ⟨hθ_mem, hnot⟩
    have h0_mem : ((1 : ℝ), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) ∈ K := by
      simp [K, hr_pos.le]
    have hle_0 : Φ (fu : EuclideanSpace ℝ (Fin n) → ℝ) θ ≤
        Φ (fu : EuclideanSpace ℝ (Fin n) → ℝ) (1, 1, 0) := hθ_min h0_mem
    have hd_θ := (abs_le.mp (hΦ_diff θ hθ_mem)).1
    have hd_0 := (abs_le.mp (hΦ_diff (1, 1, 0) h0_mem)).2
    have hV_bd : Φ (talentiProfile p) θ_bd ≤ Φ (talentiProfile p) θ := hθ_bd_min hbd
    rw [hΦV_0] at hd_0
    dsimp only [m_gap] at hpert_small
    linarith
  rcases θ with ⟨c, lam, y₀⟩
  exact ⟨c, lam, y₀,
    by simpa [K_int, Real.dist_eq] using hθ_int.1,
    by simpa [K_int, Real.dist_eq] using hθ_int.2.1,
    by simpa [K_int, dist_zero_right] using hθ_int.2.2,
    hθ_min.isLocalMin (Filter.mem_of_superset (hK_int_open.mem_nhds hθ_int)
      (fun x hx ↦ ⟨ball_subset_closedBall hx.1, ball_subset_closedBall hx.2.1,
        ball_subset_closedBall hx.2.2⟩))⟩

private lemma exists_orthogonal_projection_abstract
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    (V₀ : X) (T : Y → X ≃ₗᵢ[ℝ] X) (D : ∀ r : ℝ, 0 < r → X ≃ₗᵢ[ℝ] X)
    (R : ℝ → ℝ → Y → X → X) (B : ℝ → ℝ → Y → X)
    (P : ℝ → ℝ → Y → X → Prop)
    (hT_cont : Continuous (fun y : Y ↦ T y V₀))
    (hT0 : T 0 V₀ = V₀)
    (hD_lim : Tendsto (fun lam : ℝ ↦ if h : 0 < lam then D lam h V₀ else V₀) (𝓝 1) (𝓝 V₀))
    (hD_cancel : ∀ (lam : ℝ) (hlam : 0 < lam) (w : X),
      D lam hlam (D lam⁻¹ (inv_pos.mpr hlam) w) = w)
    (hT_cancel : ∀ (y₀ : Y) (w : X), T (-y₀) (T y₀ w) = w)
    (hR_eq : ∀ {c lam : ℝ} (hlam : 0 < lam) (y₀ : Y) (u : X),
      R c lam y₀ u = c⁻¹ • D lam⁻¹ (inv_pos.mpr hlam) (T y₀ u) - V₀)
    (hB_eq : ∀ {c lam : ℝ} (hlam : 0 < lam) (y₀ : Y),
      B c lam y₀ = c • T (-y₀) (D lam hlam V₀))
    (hmin : ∀ {r : ℝ}, 0 < r → r ≤ 1 / 2 →
      ∃ δ₀ > 0, ∀ u : X, ‖u - V₀‖ < δ₀ →
        ∃ (c lam : ℝ) (y₀ : Y), |c - 1| < r ∧ |lam - 1| < r ∧ ‖y₀‖ < r ∧ P c lam y₀ u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : X, ‖u - V₀‖ < δ →
      ∃ (c lam : ℝ) (_ : 0 < c) (hlam : 0 < lam) (y₀ : Y),
        |c - 1| < ε ∧ |lam - 1| < ε ∧ ‖y₀‖ < ε ∧
        ‖R c lam y₀ u‖ < ε ∧
        u - B c lam y₀ = c • T (-y₀) (D lam hlam (R c lam y₀ u)) ∧
        ‖u - B c lam y₀‖ = c * ‖R c lam y₀ u‖ ∧
        P c lam y₀ u := by
  have htr_lim : Tendsto (fun y₀ : Y ↦ T y₀ V₀) (𝓝 0) (𝓝 V₀) := by
    have ht := hT_cont.continuousAt (x := 0) |>.tendsto
    rwa [hT0] at ht
  have hdil_lim : Tendsto (fun lam : ℝ ↦
      if h : 0 < lam then D lam⁻¹ (inv_pos.mpr h) V₀ else V₀) (𝓝 1) (𝓝 V₀) := by
    have hinv : Tendsto (fun lam : ℝ ↦ lam⁻¹) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa only [inv_one] using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto
    refine (hD_lim.comp hinv).congr' ?_
    filter_upwards [Ioi_mem_nhds one_pos] with lam (hlam : 0 < lam)
    dsimp only [Function.comp_def]
    rw [dite_eq_left (inv_pos.mpr hlam), dite_eq_left hlam]
  have hcinv_lim : Tendsto (fun c : ℝ ↦ c⁻¹ • V₀) (𝓝 (1 : ℝ)) (𝓝 V₀) := by
    have hinv : Tendsto (fun c : ℝ ↦ c⁻¹) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa only [inv_one] using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto
    simpa only [one_smul] using hinv.smul_const V₀
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp htr_lim (ε / 12) (by positivity))
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hdil_lim (ε / 12) (by positivity))
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hcinv_lim (ε / 6) (by positivity))
  let r₀ : ℝ := min r₁ (min r₂ r₃)
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  let r : ℝ := min (min (1 / 2) (ε / 2)) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (lt_min (by norm_num) (half_pos hε)) (half_pos hr₀_pos)
  have hr_half : r ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr_eps : r < ε :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hε)
  have hr_r0 : r < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀_pos)
  obtain ⟨δ₀, hδ₀_pos, hmin_r⟩ := hmin hr_pos hr_half
  refine ⟨min (ε / 4) δ₀, lt_min (by positivity) hδ₀_pos, fun u hu ↦ ?_⟩
  obtain ⟨c, lam, y₀, hc_ball, hlam_ball, hy₀_ball, hP⟩ :=
    hmin_r u (hu.trans_le (min_le_right _ _))
  have hc_pos : 0 < c := by linarith [(abs_lt.mp hc_ball).1, hr_half]
  have hc_ge : 1 / 2 ≤ c := by linarith [(abs_lt.mp hc_ball).1, hr_half]
  have hlam_pos : 0 < lam := by linarith [(abs_lt.mp hlam_ball).1, hr_half]
  have hd1 : ‖T y₀ V₀ - V₀‖ < ε / 12 := by
    have hlt := hr₁ (by
      rw [dist_zero_right]; exact hy₀_ball.trans (hr_r0.trans_le (min_le_left _ _)))
    rwa [dist_eq_norm] at hlt
  have hd2 : ‖D lam⁻¹ (inv_pos.mpr hlam_pos) V₀ - V₀‖ < ε / 12 := by
    have hlt := hr₂ (by
      rw [Real.dist_eq]
      exact hlam_ball.trans (hr_r0.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    rw [dite_eq_left hlam_pos, dist_eq_norm] at hlt
    exact hlt
  have hd3 : ‖c⁻¹ • V₀ - V₀‖ < ε / 6 := by
    have hlt := hr₃ (by
      rw [Real.dist_eq]
      exact hc_ball.trans (hr_r0.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    rwa [dist_eq_norm] at hlt
  obtain ⟨hv_lt_eps, hrecon, hnorm_recon⟩ := norm_and_recon_of_lie hc_ge
    (T y₀) (T (-y₀)) (D lam hlam_pos) (D lam⁻¹ (inv_pos.mpr hlam_pos))
    (hD_cancel lam hlam_pos) (hT_cancel y₀)
    u V₀ (R c lam y₀ u) (B c lam y₀)
    (hR_eq hlam_pos y₀ u) (hB_eq hlam_pos y₀)
    (hu.trans_le (min_le_left _ _)) hd1 hd2 hd3
  exact ⟨c, lam, hc_pos, hlam_pos, y₀, hc_ball.trans hr_eps, hlam_ball.trans hr_eps,
    hy₀_ball.trans hr_eps, hv_lt_eps, hrecon, hnorm_recon, hP⟩

/-- **Local orthogonal projection onto the `(n + 2)`-dimensional Talenti bubble manifold**
for `1 < p < n` with `2 < sobolevConjugate n p` (equivalently `2n / (n + 2) < p < n`):
for every `ε > 0`, there exists `δ > 0` such that every `u ∈ D^{1,p}_0(ℝⁿ)` with
`‖u - talentiProfileD1p0 n p‖ < δ` admits parameters `c > 0`, `lam > 0`, `y₀ : ℝⁿ` within `ε`
of `(1, 1, 0)` such that the rescaled remainder
`v := talentiRescaledRemainder p c lam y₀ u` satisfies `‖v‖ < ε`,
`‖u - talentiBubbleD1p0 n p c lam y₀‖ = c * ‖v‖`, and is orthogonal in `L²(V^{p*-2})` to all
`n + 2` Talenti tangent modes `talentiAmpMode`, `talentiDilMode`, and `talentiTransMode p i`. -/
theorem exists_talenti_orthogonal_projection {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (hps2 : 2 < sobolevConjugate n p)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
      ‖u - talentiProfileD1p0 n p‖ < δ →
      ∃ (c lam : ℝ) (_ : 0 < c) (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n)),
        |c - 1| < ε ∧ |lam - 1| < ε ∧ ‖y₀‖ < ε ∧
        ‖talentiRescaledRemainder p c lam y₀ u‖ < ε ∧
        u - talentiBubbleD1p0 n p c lam y₀ =
          c • D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n)))
            (ENNReal.ofReal p) (-y₀)
            (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n)))
              (ENNReal.ofReal p) lam hlam
              (talentiRescaledRemainder p c lam y₀ u)) ∧
        ‖u - talentiBubbleD1p0 n p c lam y₀‖ = c * ‖talentiRescaledRemainder p c lam y₀ u‖ ∧
        (∫ y : EuclideanSpace ℝ (Fin n),
          talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y *
            (D1p0.sobolevEmbeddingL
              (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
              (talentiRescaledRemainder p c lam y₀ u) : EuclideanSpace ℝ (Fin n) → ℝ) y = 0) ∧
        (∫ y : EuclideanSpace ℝ (Fin n),
          talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y *
            (D1p0.sobolevEmbeddingL
              (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
              (talentiRescaledRemainder p c lam y₀ u) : EuclideanSpace ℝ (Fin n) → ℝ) y = 0) ∧
        (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
          talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y *
            (D1p0.sobolevEmbeddingL
              (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
              (talentiRescaledRemainder p c lam y₀ u) : EuclideanSpace ℝ (Fin n) → ℝ) y = 0) :=
  exists_orthogonal_projection_abstract
    (talentiProfileD1p0 n p)
    (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p))
    (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p))
    (fun c lam y₀ u ↦ talentiRescaledRemainder p c lam y₀ u)
    (fun c lam y₀ ↦ talentiBubbleD1p0 n p c lam y₀)
    (fun c lam y₀ u ↦
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y *
          (D1p0.sobolevEmbeddingL
            (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
            (talentiRescaledRemainder p c lam y₀ u) : EuclideanSpace ℝ (Fin n) → ℝ) y = 0) ∧
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiDilMode p y *
          (D1p0.sobolevEmbeddingL
            (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
            (talentiRescaledRemainder p c lam y₀ u) : EuclideanSpace ℝ (Fin n) → ℝ) y = 0) ∧
      (∀ i : Fin n, ∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiTransMode p i y *
          (D1p0.sobolevEmbeddingL
            (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
            (talentiRescaledRemainder p c lam y₀ u) : EuclideanSpace ℝ (Fin n) → ℝ) y = 0))
    (D1p0.continuous_translate ENNReal.ofReal_ne_top _)
    (D1p0.translate_zero _)
    (tendsto_dilate_talentiProfileD1p0_at_one hp hpn)
    (fun _ hlam w ↦ d1p0_dilate_inv_cancel hlam w)
    (fun y₀ w ↦ d1p0_translate_neg_cancel y₀ w)
    (fun hlam y₀ u ↦ talentiRescaledRemainder_of_pos hlam y₀ u)
    (fun hlam y₀ ↦ (talentiBubbleD1p0_def n p _ _ y₀).trans (dite_eq_left hlam))
    (fun {r} hr_pos hr_half ↦ by
      obtain ⟨δ₀, hδ₀, hmin⟩ := exists_talentiVariational_interior_localMin hp hpn hr_pos hr_half
      refine ⟨δ₀, hδ₀, fun u hu ↦ ?_⟩
      obtain ⟨c, lam, y₀, hc_b, hlam_b, hy₀_b, hloc⟩ := hmin u hu
      have hc_pos : 0 < c := by linarith [(abs_lt.mp hc_b).1, hr_half]
      have hlam_pos : 0 < lam := by linarith [(abs_lt.mp hlam_b).1, hr_half]
      exact ⟨c, lam, y₀, hc_b, hlam_b, hy₀_b,
        talentiVariational_localMin_orthogonality hp hpn hps2 hc_pos hlam_pos y₀ u hloc⟩)
    hε

end OrthogonalProjection

end TauCeti
