module

public import PaperLib.Geometry.Finsler.NeedleComparison

import PaperLib.Geometry.Finsler.NeedleIsoperimetry
import PaperLib.Geometry.Finsler.NeedleVolume

/-!
# Finsler Bakry–Ledoux Isoperimetric Inequality via Needle Decomposition

Unconditional reduction of Ohta's Finsler Bakry–Ledoux isoperimetric inequality from the existence
of Klartag–Ohta balanced needle decompositions on forward-complete smooth Finsler measure spaces
`(M, F, 𝔪)` satisfying `Ric_∞ ≥ K > 0`, proved entirely under standard Lean axioms.

## Main results

- `PaperLib.FinslerGeometry.bakry_ledoux_of_needle_decomposition`: deduces the Finsler
  Bakry–Ledoux inequality `√K * I(𝔪(E)) ≤ 𝔪⁺(E)` for every measurable set `E ⊆ M` from balanced
  needle decompositions of compactly supported bounded zero-mean functions.

## References

- D. Bakry and M. Ledoux, *Lévy–Gromov's isoperimetric inequality for an infinite-dimensional
  diffusion generator*, Invent. Math. 123 (1996), no. 2, 259–281, DOI `10.1007/s002220050026`.
- B. Klartag, *Needle decompositions in Riemannian geometry*, Mem. Amer. Math. Soc. 249 (2017),
  no. 1180, DOI `10.1090/memo/1180`.
- S. Ohta, *Needle decompositions and isoperimetric inequalities in Finsler geometry*, J. Math.
  Soc. Japan 70 (2018), no. 2, 651–693, DOI `10.2969/jmsj/07027604`.
- S. Ohta, *Comparison Finsler Geometry*, Springer Monographs in Mathematics, Springer, 2021,
  Chapter 15, DOI `10.1007/978-3-030-80650-7`.
-
.

Proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology
open FinslerGeometry

namespace PaperLib.FinslerGeometry

/-! ### 1. Manifold-Level Finsler Bakry–Ledoux Inequality via Needle Decomposition -/

section BakryLedouxReduction

/-- Pointwise lower bound on a single good needle `N` with `N.measure Bᶜ ≤ θ * N.measure univ`
along any sequence `ε_k → 0⁺`. -/
private lemma bakry_ledoux_good_needle_liminf_ge {n : ℕ} (hn : 1 ≤ n) {M : Type*}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} {K : ℝ} (hK : 0 < K)
    {E B : Set M} (hE : MeasurableSet E) (hB : MeasurableSet B)
    {q_R θ m_q : ℝ} (hθ_pos : 0 < θ) (hθ_le_quarter : θ ≤ 1 / 4)
    (hm_q_pos : 0 < m_q) (hθ_le_quad : θ ≤ (m_q / 4) * (m_q / 4) / 4)
    (hqR_ge : m_q / 2 < q_R) (hqR_le : q_R < 1 - m_q / 2)
    (hqR_mem : q_R ∈ Set.Ioo (0 : ℝ) 1)
    (hqR_left_mem : q_R * (1 - θ) ∈ Set.Ioo (0 : ℝ) 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_tend : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (N : FinslerNeedle n F 𝔪 K)
    (hp_fin : N.measure Set.univ ≠ ⊤)
    (hp_good : N.measure Bᶜ ≤ ENNReal.ofReal θ * N.measure Set.univ)
    (hp0 : ∫ t, ((E ∩ B).indicator (fun _ ↦ (1 : ℝ)) (N.curve t) -
      B.indicator (fun _ ↦ q_R) (N.curve t)) ∂N.paramMeasure = 0)
    (hpIic : ∀ s ∈ N.domain, 0 ≤ ∫ t in Set.Iic s,
      ((E ∩ B).indicator (fun _ ↦ (1 : ℝ)) (N.curve t) -
        B.indicator (fun _ ↦ q_R) (N.curve t)) ∂N.paramMeasure) :
    ENNReal.ofReal (Real.sqrt K * (1 - θ / (q_R * (1 - θ) * (1 - q_R))) *
        min (gaussianIsoperimetricProfile (q_R * (1 - θ)))
          (gaussianIsoperimetricProfile q_R)) * N.measure Set.univ ≤
      Filter.liminf (fun k ↦
        N.measure (finslerForwardThickening n F (E ∩ B) (ε k) \ (E ∩ B)) /
          ENNReal.ofReal (ε k)) atTop := by
  set c_θ : ℝ := Real.sqrt K * (1 - θ / (q_R * (1 - θ) * (1 - q_R))) *
    min (gaussianIsoperimetricProfile (q_R * (1 - θ))) (gaussianIsoperimetricProfile q_R)
  have hden_ge : (m_q / 4) * (m_q / 4) ≤ q_R * (1 - θ) * (1 - q_R) := by
    have h1 : m_q / 4 ≤ q_R * (1 - θ) := by nlinarith [hqR_ge, hθ_le_quarter]
    have h2 : m_q / 4 ≤ 1 - q_R := by linarith
    nlinarith [hm_q_pos]
  have hden_pos : 0 < q_R * (1 - θ) * (1 - q_R) := lt_of_lt_of_le (by positivity) hden_ge
  have hfac_pos : 0 < 1 - θ / (q_R * (1 - θ) * (1 - q_R)) := by
    rw [sub_pos, div_lt_one hden_pos]; linarith
  have hmin_pos : 0 < min (gaussianIsoperimetricProfile (q_R * (1 - θ)))
      (gaussianIsoperimetricProfile q_R) :=
    lt_min (gaussianIsoperimetricProfile_pos hqR_left_mem)
      (gaussianIsoperimetricProfile_pos hqR_mem)
  have hcθ_pos : 0 < c_θ := mul_pos (mul_pos (Real.sqrt_pos.mpr hK) hfac_pos) hmin_pos
  have hN_fin : N.paramMeasure Set.univ ≠ ⊤ := by rwa [← N.measure_univ]
  have hZ_pos : 0 < (N.paramMeasure Set.univ).toReal :=
    ENNReal.toReal_pos N.paramMeasure_univ_pos.ne' hN_fin
  set Z : ℝ := (N.paramMeasure Set.univ).toReal
  set Ap : Set ℝ := N.domain ∩ N.curve ⁻¹' (E ∩ B)
  have hAp_meas : MeasurableSet Ap :=
    N.isOpen_domain.measurableSet.inter ((hE.inter hB).preimage N.measurable_curve)
  have hAp_eq : N.paramMeasure Ap = N.measure (E ∩ B) := by
    rw [N.measure_apply (hE.inter hB)]
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    calc N.paramMeasure (N.curve ⁻¹' (E ∩ B))
        ≤ N.paramMeasure (Ap ∪ N.domainᶜ) := measure_mono fun t ht ↦ by
            by_cases hd : t ∈ N.domain
            · exact Or.inl ⟨hd, ht⟩
            · exact Or.inr hd
      _ ≤ N.paramMeasure Ap + N.paramMeasure N.domainᶜ := measure_union_le _ _
      _ = N.paramMeasure Ap := by rw [N.paramMeasure_compl_domain, add_zero]
  have hcomp_eq : (fun t ↦ (E ∩ B).indicator (fun _ ↦ (1 : ℝ)) (N.curve t) -
        B.indicator (fun _ ↦ q_R) (N.curve t)) =
      fun t ↦ (N.curve ⁻¹' (E ∩ B)).indicator (fun _ ↦ (1 : ℝ)) t -
        (N.curve ⁻¹' B).indicator (fun _ ↦ q_R) t := by
    ext t
    by_cases hE' : N.curve t ∈ E <;> by_cases hB' : N.curve t ∈ B <;> simp [hE', hB']
  have hpreEB_meas : MeasurableSet (N.curve ⁻¹' (E ∩ B)) :=
    (hE.inter hB).preimage N.measurable_curve
  have hpreB_meas : MeasurableSet (N.curve ⁻¹' B) := hB.preimage N.measurable_curve
  have hfin_preEB : N.paramMeasure (N.curve ⁻¹' (E ∩ B)) ≠ ⊤ :=
    ne_top_of_le_ne_top hN_fin (measure_mono (subset_univ _))
  have hfin_preB : N.paramMeasure (N.curve ⁻¹' B) ≠ ⊤ :=
    ne_top_of_le_ne_top hN_fin (measure_mono (subset_univ _))
  have hiEB :
      Integrable ((N.curve ⁻¹' (E ∩ B)).indicator (fun _ : ℝ ↦ (1 : ℝ))) N.paramMeasure :=
    (integrableOn_const hfin_preEB).integrable_indicator hpreEB_meas
  have hiB : Integrable ((N.curve ⁻¹' B).indicator (fun _ : ℝ ↦ q_R)) N.paramMeasure :=
    (integrableOn_const hfin_preB).integrable_indicator hpreB_meas
  have hmean_eq : (N.measure (E ∩ B)).toReal = q_R * (N.measure B).toReal := by
    rw [hcomp_eq, integral_sub hiEB hiB, integral_indicator_const _ hpreEB_meas,
      integral_indicator_const _ hpreB_meas, smul_eq_mul, smul_eq_mul, mul_one,
      measureReal_def, measureReal_def, ← N.measure_apply (hE.inter hB),
      ← N.measure_apply hB] at hp0
    linarith
  have hB_split_N : (N.measure B).toReal + (N.measure Bᶜ).toReal = Z := by
    have h1 : N.measure B + N.measure Bᶜ = N.measure Set.univ := by
      rw [← measure_union disjoint_compl_right hB.compl, Set.union_compl_self]
    have h2 := congr_arg ENNReal.toReal h1
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top hp_fin (measure_mono (subset_univ _)))
      (ne_top_of_le_ne_top hp_fin (measure_mono (subset_univ _))), N.measure_univ] at h2
    exact h2
  set lam : ℝ := (N.measure Bᶜ).toReal / Z
  have hlam_nn : 0 ≤ lam := div_nonneg ENNReal.toReal_nonneg hZ_pos.le
  have hlam_le : lam ≤ θ := by
    have h1 : (N.measure Bᶜ).toReal ≤ θ * Z := by
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_fin) hp_good
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ_pos.le, N.measure_univ] at h2
    exact (div_le_iff₀ hZ_pos).mpr h1
  set q₀ : ℝ := (N.paramMeasure Ap).toReal / Z
  have hq₀_eq : q₀ = q_R * (1 - lam) := by
    dsimp only [q₀, lam]
    rw [hAp_eq, hmean_eq]
    have hB_eq : (N.measure B).toReal = Z - (N.measure Bᶜ).toReal := by linarith
    rw [hB_eq]
    field_simp [hZ_pos.ne']
  have hq₀_ge : q_R * (1 - θ) ≤ q₀ := by rw [hq₀_eq]; nlinarith [hqR_mem.1]
  have hq₀_le : q₀ ≤ q_R := by rw [hq₀_eq]; nlinarith [hqR_mem.1, hlam_nn]
  have hq₀_mem : q₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hqR_left_mem.1 hq₀_ge, lt_of_le_of_lt hq₀_le hqR_mem.2⟩
  have hbal_p : ∀ s ∈ N.domain,
      q₀ * N.cdf s - θ ≤ (N.paramMeasure (Ap ∩ Set.Iic s)).toReal / Z := by
    intro s hs_dom
    have hIic_s := hpIic s hs_dom
    rw [hcomp_eq, integral_sub hiEB.integrableOn hiB.integrableOn] at hIic_s
    have hI1 : ∫ t in Set.Iic s,
        (N.curve ⁻¹' (E ∩ B)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂N.paramMeasure =
        (N.paramMeasure (Ap ∩ Set.Iic s)).toReal := by
      rw [setIntegral_indicator hpreEB_meas, integral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.restrict_apply_univ, Set.inter_comm]
      congr 1
      refine le_antisymm ?_ (measure_mono fun t ⟨ht1, ht2⟩ ↦ ⟨ht1.2, ht2⟩)
      calc N.paramMeasure (N.curve ⁻¹' (E ∩ B) ∩ Set.Iic s)
          ≤ N.paramMeasure ((Ap ∩ Set.Iic s) ∪ N.domainᶜ) :=
              measure_mono fun t ⟨ht1, ht2⟩ ↦ by
                by_cases hd : t ∈ N.domain
                · exact Or.inl ⟨⟨hd, ht1⟩, ht2⟩
                · exact Or.inr hd
        _ ≤ N.paramMeasure (Ap ∩ Set.Iic s) + N.paramMeasure N.domainᶜ := measure_union_le _ _
        _ = N.paramMeasure (Ap ∩ Set.Iic s) := by rw [N.paramMeasure_compl_domain, add_zero]
    have hI2 : ∫ t in Set.Iic s,
        (N.curve ⁻¹' B).indicator (fun _ : ℝ ↦ q_R) t ∂N.paramMeasure =
        (N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic s)).toReal * q_R := by
      rw [setIntegral_indicator hpreB_meas, integral_const, smul_eq_mul,
        measureReal_def, Measure.restrict_apply_univ, Set.inter_comm]
    rw [hI1, hI2] at hIic_s
    have hIic_cov : (N.paramMeasure (Set.Iic s)).toReal ≤
        (N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic s)).toReal + (N.measure Bᶜ).toReal := by
      have h1 : N.paramMeasure (Set.Iic s) ≤
          N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic s) + N.measure Bᶜ := by
        rw [N.measure_apply hB.compl]
        calc N.paramMeasure (Set.Iic s)
            ≤ N.paramMeasure ((N.curve ⁻¹' B ∩ Set.Iic s) ∪ N.curve ⁻¹' Bᶜ) :=
                measure_mono fun t ht ↦ by
                  by_cases hb : N.curve t ∈ B
                  · exact Or.inl ⟨hb, ht⟩
                  · exact Or.inr hb
          _ ≤ N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic s) +
                N.paramMeasure (N.curve ⁻¹' Bᶜ) := measure_union_le _ _
      have hfin1 : N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic s) ≠ ⊤ :=
        ne_top_of_le_ne_top hN_fin (measure_mono (subset_univ _))
      have hfin2 : N.measure Bᶜ ≠ ⊤ := ne_top_of_le_ne_top hp_fin (measure_mono (subset_univ _))
      rw [← ENNReal.toReal_add hfin1 hfin2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
    have hcdf_nn : 0 ≤ N.cdf s := by rw [FinslerNeedle.cdf_def]; positivity
    have hdiv := div_le_div_of_nonneg_right hIic_cov hZ_pos.le
    rw [add_div] at hdiv
    have hdiv_cdf : N.cdf s ≤ (N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic s)).toReal / Z + lam := by
      rw [FinslerNeedle.cdf_def]; exact hdiv
    have hdiv2 : (N.paramMeasure (N.curve ⁻¹' B ∩ Set.Iic s)).toReal / Z * q_R ≤
        (N.paramMeasure (Ap ∩ Set.Iic s)).toReal / Z := by
      rw [mul_comm, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hZ_pos.le
    nlinarith [hqR_mem.1, hqR_mem.2, hq₀_le, hlam_le, hcdf_nn, hdiv_cdf]
  have h1d := N.one_sided_balanced_isoperimetric hn hK hN_fin hAp_meas Set.inter_subset_left
    hq₀_mem hθ_pos.le hbal_p
  have hI_ge : min (gaussianIsoperimetricProfile (q_R * (1 - θ)))
      (gaussianIsoperimetricProfile q_R) ≤ gaussianIsoperimetricProfile q₀ := by
    rcases eq_or_lt_of_le hq₀_ge with heq | hgt
    · rw [← heq]; exact min_le_left _ _
    rcases eq_or_lt_of_le hq₀_le with heq | hlt
    · rw [heq]; exact min_le_right _ _
    set t : ℝ := (q_R - q₀) / (q_R - q_R * (1 - θ))
    have hden : 0 < q_R - q_R * (1 - θ) := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      linarith
    have hcomb : t * (q_R * (1 - θ)) + (1 - t) * q_R = q₀ := by
      have hden_eq : q_R - q_R * (1 - θ) = q_R * θ := by ring
      dsimp only [t]; rw [hden_eq]
      field_simp [hqR_mem.1.ne', hθ_pos.ne']
      ring
    have hconc :=
      concaveOn_gaussianIsoperimetricProfile.2 (Set.Ioo_subset_Icc_self hqR_left_mem)
        (Set.Ioo_subset_Icc_self hqR_mem) ht0 ht1 (by ring)
    simp only [smul_eq_mul, hcomb] at hconc
    nlinarith [min_le_left (gaussianIsoperimetricProfile (q_R * (1 - θ)))
      (gaussianIsoperimetricProfile q_R),
      min_le_right (gaussianIsoperimetricProfile (q_R * (1 - θ)))
      (gaussianIsoperimetricProfile q_R)]
  have hfac_ge : 1 - θ / (q_R * (1 - θ) * (1 - q_R)) ≤ 1 - θ / (q₀ * (1 - q₀)) := by
    refine sub_le_sub_left ?_ 1
    refine div_le_div_of_nonneg_left hθ_pos.le
      (mul_pos (mul_pos hqR_mem.1 (by linarith)) (sub_pos.mpr hqR_mem.2)) ?_
    exact mul_le_mul hq₀_ge (by linarith : 1 - q_R ≤ 1 - q₀)
      (sub_pos.mpr hqR_mem.2).le hq₀_mem.1.le
  have hcZ_le : ENNReal.ofReal c_θ * N.measure Set.univ ≤
      ENNReal.ofReal (Real.sqrt K * Z * max 0 (1 - θ / (q₀ * (1 - q₀))) *
        gaussianIsoperimetricProfile q₀) := by
    rw [max_eq_right (hfac_pos.le.trans hfac_ge), N.measure_univ,
      ← ENNReal.ofReal_toReal hN_fin, ← ENNReal.ofReal_mul hcθ_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod : (1 - θ / (q_R * (1 - θ) * (1 - q_R))) *
        min (gaussianIsoperimetricProfile (q_R * (1 - θ))) (gaussianIsoperimetricProfile q_R) ≤
        (1 - θ / (q₀ * (1 - q₀))) * gaussianIsoperimetricProfile q₀ :=
      mul_le_mul hfac_ge hI_ge hmin_pos.le (hfac_pos.le.trans hfac_ge)
    have h1 := mul_le_mul_of_nonneg_left hprod (mul_pos (Real.sqrt_pos.mpr hK) hZ_pos).le
    dsimp only [c_θ]; linarith
  have hthick_le : ∀ e : ℝ, 0 < e →
      (N.paramMeasure (needleRightThickening N.domain Ap e) - N.paramMeasure Ap) /
          ENNReal.ofReal e ≤
        N.measure (finslerForwardThickening n F (E ∩ B) e \ (E ∩ B)) / ENNReal.ofReal e := by
    intro e he
    refine ENNReal.div_le_div_right ?_ _
    have hsub_th : needleRightThickening N.domain Ap e ⊆
        N.curve ⁻¹' finslerForwardThickening n F (E ∩ B) e := by
      intro t ht
      rw [needleRightThickening_def] at ht
      obtain ⟨ht_dom, s, ⟨hs_dom, hs_EB⟩, h0, hlt_e⟩ := ht
      rw [Set.mem_preimage, mem_finslerForwardThickening_iff]
      refine ⟨N.curve s, hs_EB, ?_⟩
      rw [N.dist_eq hs_dom ht_dom (by linarith)]
      exact hlt_e
    have h1 : N.paramMeasure (needleRightThickening N.domain Ap e) ≤
        N.measure (finslerForwardThickening n F (E ∩ B) e) := by
      rw [N.measure_apply (isOpen_finslerForwardThickening hF (E ∩ B) e).measurableSet]
      exact measure_mono hsub_th
    have h2 : N.measure (finslerForwardThickening n F (E ∩ B) e) - N.measure (E ∩ B) =
        N.measure (finslerForwardThickening n F (E ∩ B) e \ (E ∩ B)) := by
      rw [measure_sdiff (subset_finslerForwardThickening hF (E ∩ B) he)
        (hE.inter hB).nullMeasurableSet
        (ne_top_of_le_ne_top hp_fin (measure_mono (subset_univ _)))]
    rw [hAp_eq, ← h2]
    exact tsub_le_tsub_right h1 _
  refine (hcZ_le.trans h1d).trans ?_
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  have hev_nhds := eventually_lt_of_lt_liminf hb
  have hev_seq : ∀ᶠ k in atTop,
      b ≤ N.measure (finslerForwardThickening n F (E ∩ B) (ε k) \ (E ∩ B)) /
        ENNReal.ofReal (ε k) := by
    filter_upwards [hε_tend.eventually hev_nhds] with k hk
    exact hk.le.trans (hthick_le (ε k) (hε_pos k))
  exact Filter.le_liminf_of_le ⟨(⊤ : ℝ≥0∞), fun _ _ ↦ le_top⟩ hev_seq

/-- Fatou aggregation over good needles of an explicit needle decomposition for
`f = 1_{E ∩ B} - q_R * 1_B`. -/
private lemma bakry_ledoux_fatou_contradiction {n : ℕ} (hn : 1 ≤ n) {M : Type*}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} [IsProbabilityMeasure 𝔪] {K : ℝ} (hK : 0 < K)
    {E : Set M} (hE : MeasurableSet E)
    {x₀ : M} {R δ_R q_R θ m_q L_target : ℝ}
    (hθ_pos : 0 < θ) (hθ_le_quarter : θ ≤ 1 / 4)
    (hm_q_pos : 0 < m_q) (hθ_le_quad : θ ≤ (m_q / 4) * (m_q / 4) / 4)
    (hqR_ge : m_q / 2 < q_R) (hqR_le : q_R < 1 - m_q / 2)
    (hqR_mem : q_R ∈ Set.Ioo (0 : ℝ) 1)
    (hqR_left_mem : q_R * (1 - θ) ∈ Set.Ioo (0 : ℝ) 1)
    (hLt_nn : 0 ≤ L_target)
    (hBc_lt : (𝔪 (finslerForwardBall n F x₀ R)ᶜ).toReal < θ ^ 2)
    (hB_ge_real : 1 - θ ^ 2 < (𝔪 (finslerForwardBall n F x₀ R)).toReal)
    (hR_slope : ∀ e ∈ Set.Ioo (0 : ℝ) δ_R,
      (𝔪 (finslerForwardBall n F x₀ (R + e))).toReal -
        (𝔪 (finslerForwardBall n F x₀ R)).toReal ≤ θ * e)
    (hcθ_gt : L_target + θ <
      Real.sqrt K * (1 - θ / (q_R * (1 - θ) * (1 - q_R))) *
        min (gaussianIsoperimetricProfile (q_R * (1 - θ)))
          (gaussianIsoperimetricProfile q_R) * (1 - θ ^ 2 - θ))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lt_δR : ∀ k, ε k < δ_R)
    (hε_tend : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (hε_lt : ∀ k,
      (𝔪 (finslerForwardThickening n F E (ε k)) - 𝔪 E) / ENNReal.ofReal (ε k) <
        ENNReal.ofReal L_target)
    {Idx : Type*} [MeasurableSpace Idx]
    (indexMeasure : Measure Idx) (transportSet : Set M)
    (needle : Idx → FinslerNeedle n F 𝔪 K)
    (hmeas : ∀ {A : Set M}, MeasurableSet A → Measurable (fun p ↦ (needle p).measure A))
    (hdis : ∀ {A : Set M}, MeasurableSet A →
      𝔪 (A ∩ transportSet) = ∫⁻ p, (needle p).measure A ∂indexMeasure)
    (hae_zero_out : ∀ᵐ z ∂𝔪, z ∉ transportSet →
      (E ∩ finslerForwardBall n F x₀ R).indicator (fun _ ↦ (1 : ℝ)) z -
        (finslerForwardBall n F x₀ R).indicator (fun _ ↦ q_R) z = 0)
    (hae_int0 : ∀ᵐ p ∂indexMeasure, ∫ t,
      ((E ∩ finslerForwardBall n F x₀ R).indicator (fun _ ↦ (1 : ℝ)) ((needle p).curve t) -
        (finslerForwardBall n F x₀ R).indicator (fun _ ↦ q_R) ((needle p).curve t))
      ∂(needle p).paramMeasure = 0)
    (hae_Iic : ∀ᵐ p ∂indexMeasure, ∀ s ∈ (needle p).domain, 0 ≤ ∫ t in Set.Iic s,
      ((E ∩ finslerForwardBall n F x₀ R).indicator (fun _ ↦ (1 : ℝ)) ((needle p).curve t) -
        (finslerForwardBall n F x₀ R).indicator (fun _ ↦ q_R) ((needle p).curve t))
      ∂(needle p).paramMeasure) :
    False := by
  set B : Set M := finslerForwardBall n F x₀ R
  have hcont_x₀ : Continuous (fun z : M ↦ finslerDist n F x₀ z) :=
    (continuous_finslerDist hF).comp (continuous_const.prodMk continuous_id)
  have hB_meas : MeasurableSet B := by
    rw [show B = {z : M | finslerDist n F x₀ z < R} from finslerForwardBall_def F x₀ R]
    exact (isOpen_lt hcont_x₀ continuous_const).measurableSet
  -- `B ⊆ transportSet` up to an `𝔪`-null set since `f ≠ 0` everywhere on `B`
  have hB_ae_T : 𝔪 (B \ transportSet) = 0 := by
    have hsub_null : B \ transportSet ⊆ {z : M | ¬(z ∉ transportSet →
        (E ∩ B).indicator (fun _ ↦ (1 : ℝ)) z - B.indicator (fun _ ↦ q_R) z = 0)} := by
      intro z ⟨hzB, hzT⟩ h
      by_cases hzE : z ∈ E
      · have hzEB : z ∈ E ∩ B := ⟨hzE, hzB⟩
        have hfz : (E ∩ B).indicator (fun _ ↦ (1 : ℝ)) z - B.indicator (fun _ ↦ q_R) z =
            1 - q_R := by
          simp [Set.indicator_of_mem hzEB, Set.indicator_of_mem hzB]
        linarith [h hzT, hqR_mem.2]
      · have hnot : z ∉ E ∩ B := fun h1 ↦ hzE h1.1
        have hfz : (E ∩ B).indicator (fun _ ↦ (1 : ℝ)) z - B.indicator (fun _ ↦ q_R) z = -q_R := by
          simp [Set.indicator_of_notMem hnot, Set.indicator_of_mem hzB]
        linarith [h hzT, hqR_mem.1]
    exact measure_mono_null hsub_null hae_zero_out
  have hB_le_T : 𝔪 B ≤ 𝔪 transportSet := by
    calc 𝔪 B = 𝔪 ((B ∩ transportSet) ∪ (B \ transportSet)) := by rw [Set.inter_union_sdiff]
      _ ≤ 𝔪 (B ∩ transportSet) + 𝔪 (B \ transportSet) := measure_union_le _ _
      _ = 𝔪 (B ∩ transportSet) := by rw [hB_ae_T, add_zero]
      _ ≤ 𝔪 transportSet := measure_mono Set.inter_subset_right
  -- Good needle set `S_good = {p | 𝔪_p(Bᶜ) ≤ θ * 𝔪_p(univ)}`
  let S_good : Set Idx :=
    {p : Idx | (needle p).measure Bᶜ ≤ ENNReal.ofReal θ * (needle p).measure Set.univ}
  have hSgood_meas : MeasurableSet S_good :=
    measurableSet_le (hmeas hB_meas.compl) (measurable_const.mul (hmeas MeasurableSet.univ))
  have hgood_mass : ENNReal.ofReal (1 - θ ^ 2 - θ) ≤
      ∫⁻ p in S_good, (needle p).measure Set.univ ∂indexMeasure := by
    have htot : 𝔪 B ≤ ∫⁻ p, (needle p).measure Set.univ ∂indexMeasure := by
      have h1 := hdis MeasurableSet.univ
      rw [Set.univ_inter] at h1
      rwa [← h1]
    have hsplit : ∫⁻ p, (needle p).measure Set.univ ∂indexMeasure =
        (∫⁻ p in S_good, (needle p).measure Set.univ ∂indexMeasure) +
          ∫⁻ p in S_goodᶜ, (needle p).measure Set.univ ∂indexMeasure := by
      rw [← lintegral_add_compl _ hSgood_meas]
    have hbad : ∫⁻ p in S_goodᶜ, (needle p).measure Set.univ ∂indexMeasure ≤
        ENNReal.ofReal θ⁻¹ * 𝔪 Bᶜ := by
      have hpt : ∀ p ∈ S_goodᶜ,
          (needle p).measure Set.univ ≤ ENNReal.ofReal θ⁻¹ * (needle p).measure Bᶜ := by
        intro p hp
        have hlt : ENNReal.ofReal θ * (needle p).measure Set.univ < (needle p).measure Bᶜ :=
          lt_of_not_ge hp
        have hmul := mul_le_mul_of_nonneg_left hlt.le
          (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal θ⁻¹ from zero_le)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hθ_pos.le),
          inv_mul_cancel₀ hθ_pos.ne', ENNReal.ofReal_one, one_mul] at hmul
        exact hmul
      calc ∫⁻ p in S_goodᶜ, (needle p).measure Set.univ ∂indexMeasure
          ≤ ∫⁻ p in S_goodᶜ, ENNReal.ofReal θ⁻¹ * (needle p).measure Bᶜ ∂indexMeasure :=
              setLIntegral_mono' hSgood_meas.compl hpt
        _ ≤ ∫⁻ p, ENNReal.ofReal θ⁻¹ * (needle p).measure Bᶜ ∂indexMeasure :=
              setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal θ⁻¹ * ∫⁻ p, (needle p).measure Bᶜ ∂indexMeasure :=
              lintegral_const_mul _ (hmeas hB_meas.compl)
        _ = ENNReal.ofReal θ⁻¹ * 𝔪 (Bᶜ ∩ transportSet) := by rw [hdis hB_meas.compl]
        _ ≤ ENNReal.ofReal θ⁻¹ * 𝔪 Bᶜ :=
              mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) zero_le
    have hbad_le_θ : ENNReal.ofReal θ⁻¹ * 𝔪 Bᶜ ≤ ENNReal.ofReal θ := by
      have h1 : 𝔪 Bᶜ ≤ ENNReal.ofReal (θ ^ 2) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top 𝔪 _)]
        exact ENNReal.ofReal_le_ofReal hBc_lt.le
      calc ENNReal.ofReal θ⁻¹ * 𝔪 Bᶜ
          ≤ ENNReal.ofReal θ⁻¹ * ENNReal.ofReal (θ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 zero_le
        _ = ENNReal.ofReal (θ⁻¹ * θ ^ 2) :=
              (ENNReal.ofReal_mul (inv_nonneg.mpr hθ_pos.le)).symm
        _ = ENNReal.ofReal θ := by congr 1; field_simp [hθ_pos.ne']
    have hB_ge_enn : ENNReal.ofReal (1 - θ ^ 2) ≤ 𝔪 B := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top 𝔪 _)]
      exact ENNReal.ofReal_le_ofReal hB_ge_real.le
    have hsum_le : ENNReal.ofReal (1 - θ ^ 2 - θ) + ENNReal.ofReal θ ≤
        (∫⁻ p in S_good, (needle p).measure Set.univ ∂indexMeasure) + ENNReal.ofReal θ := by
      calc ENNReal.ofReal (1 - θ ^ 2 - θ) + ENNReal.ofReal θ
          = ENNReal.ofReal (1 - θ ^ 2) := by
              rw [← ENNReal.ofReal_add (by nlinarith [hθ_le_quarter]) hθ_pos.le]
              congr 1; ring
        _ ≤ 𝔪 B := hB_ge_enn
        _ ≤ (∫⁻ p in S_good, (needle p).measure Set.univ ∂indexMeasure) +
              ∫⁻ p in S_goodᶜ, (needle p).measure Set.univ ∂indexMeasure := by
              rwa [hsplit] at htot
        _ ≤ (∫⁻ p in S_good, (needle p).measure Set.univ ∂indexMeasure) +
              ENNReal.ofReal θ := add_le_add le_rfl (hbad.trans hbad_le_θ)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_le
  set c_θ : ℝ := Real.sqrt K * (1 - θ / (q_R * (1 - θ) * (1 - q_R))) *
    min (gaussianIsoperimetricProfile (q_R * (1 - θ))) (gaussianIsoperimetricProfile q_R)
  have hcθ_pos : 0 < c_θ := by
    have hden_ge : (m_q / 4) * (m_q / 4) ≤ q_R * (1 - θ) * (1 - q_R) := by
      have h1 : m_q / 4 ≤ q_R * (1 - θ) := by nlinarith [hqR_ge, hθ_le_quarter]
      have h2 : m_q / 4 ≤ 1 - q_R := by linarith
      nlinarith [hm_q_pos]
    have hden_pos : 0 < q_R * (1 - θ) * (1 - q_R) := lt_of_lt_of_le (by positivity) hden_ge
    have hfac_pos : 0 < 1 - θ / (q_R * (1 - θ) * (1 - q_R)) := by
      rw [sub_pos, div_lt_one hden_pos]; linarith
    have hmin_pos : 0 < min (gaussianIsoperimetricProfile (q_R * (1 - θ)))
        (gaussianIsoperimetricProfile q_R) :=
      lt_min (gaussianIsoperimetricProfile_pos hqR_left_mem)
        (gaussianIsoperimetricProfile_pos hqR_mem)
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr hK) hfac_pos) hmin_pos
  let T : ℕ → Set M := fun k ↦ finslerForwardThickening n F (E ∩ B) (ε k)
  let G : ℕ → Idx → ℝ≥0∞ := fun k p ↦
    (needle p).measure (T k \ (E ∩ B)) / ENNReal.ofReal (ε k)
  have hG_meas : ∀ k : ℕ, Measurable (G k) := fun k ↦
    (hmeas ((isOpen_finslerForwardThickening hF (E ∩ B) (ε k)).measurableSet.diff
      (hE.inter hB_meas))).div_const _
  have hae_fin : ∀ᵐ p ∂indexMeasure, (needle p).measure Set.univ ≠ ⊤ := by
    have hlt_top : ∫⁻ p, (needle p).measure Set.univ ∂indexMeasure < ⊤ := by
      rw [← hdis MeasurableSet.univ, Set.univ_inter]
      exact measure_lt_top 𝔪 transportSet
    filter_upwards [ae_lt_top (hmeas MeasurableSet.univ) hlt_top.ne] with p hp
    exact hp.ne
  have hae_good_lb : ∀ᵐ p ∂(indexMeasure.restrict S_good),
      ENNReal.ofReal c_θ * (needle p).measure Set.univ ≤
        Filter.liminf (fun k ↦ G k p) atTop := by
    have hae_all : ∀ᵐ p ∂indexMeasure,
        (needle p).measure Set.univ ≠ ⊤ ∧
        (∫ t, ((E ∩ B).indicator (fun _ ↦ (1 : ℝ)) ((needle p).curve t) -
          B.indicator (fun _ ↦ q_R) ((needle p).curve t)) ∂(needle p).paramMeasure = 0) ∧
        (∀ s ∈ (needle p).domain, 0 ≤ ∫ t in Set.Iic s,
          ((E ∩ B).indicator (fun _ ↦ (1 : ℝ)) ((needle p).curve t) -
            B.indicator (fun _ ↦ q_R) ((needle p).curve t)) ∂(needle p).paramMeasure) := by
      filter_upwards [hae_fin, hae_int0, hae_Iic] with p h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [ae_restrict_of_ae hae_all, ae_restrict_mem hSgood_meas] with p
      ⟨hp_fin, hp0, hpIic⟩ hp_good
    exact bakry_ledoux_good_needle_liminf_ge hn hF hK hE hB_meas hθ_pos hθ_le_quarter
      hm_q_pos hθ_le_quad hqR_ge hqR_le hqR_mem hqR_left_mem hε_pos hε_tend
      (needle p) hp_fin hp_good hp0 hpIic
  have hfatou : ENNReal.ofReal (c_θ * (1 - θ ^ 2 - θ)) ≤
      Filter.liminf (fun k ↦ ∫⁻ p in S_good, G k p ∂indexMeasure) atTop := by
    calc ENNReal.ofReal (c_θ * (1 - θ ^ 2 - θ))
        = ENNReal.ofReal c_θ * ENNReal.ofReal (1 - θ ^ 2 - θ) :=
            ENNReal.ofReal_mul hcθ_pos.le
      _ ≤ ENNReal.ofReal c_θ * ∫⁻ p in S_good, (needle p).measure Set.univ ∂indexMeasure :=
            mul_le_mul_of_nonneg_left hgood_mass zero_le
      _ = ∫⁻ p in S_good, ENNReal.ofReal c_θ * (needle p).measure Set.univ ∂indexMeasure :=
            (lintegral_const_mul _ (hmeas MeasurableSet.univ)).symm
      _ ≤ ∫⁻ p in S_good, Filter.liminf (fun k ↦ G k p) atTop ∂indexMeasure :=
            lintegral_mono_ae hae_good_lb
      _ ≤ Filter.liminf (fun k ↦ ∫⁻ p in S_good, G k p ∂indexMeasure) atTop :=
            lintegral_liminf_le hG_meas
  have hk_bound : ∀ k : ℕ, ∫⁻ p in S_good, G k p ∂indexMeasure ≤
      ENNReal.ofReal (L_target + θ) := by
    intro k
    have hTk_sub : T k \ (E ∩ B) ⊆
        (finslerForwardThickening n F E (ε k) \ E) ∪
          (finslerForwardBall n F x₀ (R + ε k) \ B) := by
      intro z ⟨hzTk, hz_notEB⟩
      obtain ⟨y, ⟨hyE, hyB⟩, hyz⟩ := mem_finslerForwardThickening_iff.mp hzTk
      by_cases hzE : z ∈ E
      · refine Or.inr ⟨?_, fun hzB ↦ hz_notEB ⟨hzE, hzB⟩⟩
        rw [finslerForwardBall_def, Set.mem_ofPred_eq]
        have hy_dist : finslerDist n F x₀ y < R := by
          simpa [B, finslerForwardBall_def] using hyB
        linarith [finslerDist_triangle hF x₀ y z]
      · exact Or.inl ⟨mem_finslerForwardThickening_iff.mpr ⟨y, hyE, hyz⟩, hzE⟩
    have hB_inc : 𝔪 (finslerForwardBall n F x₀ (R + ε k) \ B) / ENNReal.ofReal (ε k) ≤
        ENNReal.ofReal θ := by
      have hB_sub : B ⊆ finslerForwardBall n F x₀ (R + ε k) := fun z hz ↦ by
        dsimp only [B] at hz
        rw [finslerForwardBall_def, Set.mem_ofPred_eq] at hz ⊢
        linarith [hε_pos k]
      rw [measure_sdiff hB_sub hB_meas.nullMeasurableSet (measure_ne_top 𝔪 _)]
      have hslope := hR_slope (ε k) ⟨hε_pos k, hε_lt_δR k⟩
      have hsub_eq : 𝔪 (finslerForwardBall n F x₀ (R + ε k)) - 𝔪 B =
          ENNReal.ofReal ((𝔪 (finslerForwardBall n F x₀ (R + ε k))).toReal - (𝔪 B).toReal) := by
        rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (measure_ne_top 𝔪 (finslerForwardBall n F x₀ (R + ε k))),
          ENNReal.ofReal_toReal (measure_ne_top 𝔪 B)]
      rw [hsub_eq, ← ENNReal.ofReal_div_of_pos (hε_pos k)]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (hε_pos k)).mpr hslope)
    have hE_inc : 𝔪 (finslerForwardThickening n F E (ε k) \ E) / ENNReal.ofReal (ε k) ≤
        ENNReal.ofReal L_target := by
      rw [measure_sdiff (subset_finslerForwardThickening hF E (hε_pos k)) hE.nullMeasurableSet
        (measure_ne_top 𝔪 _)]
      exact (hε_lt k).le
    have hdis_k := hdis
      ((isOpen_finslerForwardThickening hF (E ∩ B) (ε k)).measurableSet.diff (hE.inter hB_meas))
    have hG_int : ∫⁻ p, G k p ∂indexMeasure =
        (∫⁻ p, (needle p).measure (T k \ (E ∩ B)) ∂indexMeasure) / ENNReal.ofReal (ε k) := by
      simp only [G, div_eq_mul_inv]
      exact lintegral_mul_const _
        (hmeas ((isOpen_finslerForwardThickening hF (E ∩ B) (ε k)).measurableSet.diff
          (hE.inter hB_meas)))
    calc ∫⁻ p in S_good, G k p ∂indexMeasure
        ≤ ∫⁻ p, G k p ∂indexMeasure := setLIntegral_le_lintegral _ _
      _ = (∫⁻ p, (needle p).measure (T k \ (E ∩ B)) ∂indexMeasure) /
            ENNReal.ofReal (ε k) := hG_int
      _ = 𝔪 ((T k \ (E ∩ B)) ∩ transportSet) / ENNReal.ofReal (ε k) := by rw [hdis_k]
      _ ≤ 𝔪 (T k \ (E ∩ B)) / ENNReal.ofReal (ε k) :=
            ENNReal.div_le_div_right (measure_mono Set.inter_subset_left) _
      _ ≤ (𝔪 (finslerForwardThickening n F E (ε k) \ E) +
            𝔪 (finslerForwardBall n F x₀ (R + ε k) \ B)) / ENNReal.ofReal (ε k) :=
            ENNReal.div_le_div_right ((measure_mono hTk_sub).trans (measure_union_le _ _)) _
      _ = 𝔪 (finslerForwardThickening n F E (ε k) \ E) / ENNReal.ofReal (ε k) +
            𝔪 (finslerForwardBall n F x₀ (R + ε k) \ B) / ENNReal.ofReal (ε k) :=
            ENNReal.add_div
      _ ≤ ENNReal.ofReal L_target + ENNReal.ofReal θ := add_le_add hE_inc hB_inc
      _ = ENNReal.ofReal (L_target + θ) := (ENNReal.ofReal_add hLt_nn hθ_pos.le).symm
  have hliminf_le : Filter.liminf (fun k ↦ ∫⁻ p in S_good, G k p ∂indexMeasure) atTop ≤
      ENNReal.ofReal (L_target + θ) :=
    Filter.liminf_le_of_frequently_le' (Frequently.of_forall hk_bound)
  have hcontr : ENNReal.ofReal (c_θ * (1 - θ ^ 2 - θ)) ≤ ENNReal.ofReal (L_target + θ) :=
    hfatou.trans hliminf_le
  have hcontr_r : c_θ * (1 - θ ^ 2 - θ) ≤ L_target + θ :=
    (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hcontr
  linarith

/-- **Manifold-level Finsler Bakry–Ledoux isoperimetric inequality from balanced needle
decompositions** (proved under standard Lean axioms): if `n ≥ 1`, `K > 0`, `(M, F)` is forward
complete, `𝔪` is a Borel probability measure, and every bounded measurable compactly supported
zero-mean function admits a `FinslerNeedleDecomposition` under `Ric_∞ ≥ K`, then every measurable
set `E ⊆ M` satisfies `√K * I(𝔪(E)) ≤ 𝔪⁺(E)`. -/
theorem bakry_ledoux_of_needle_decomposition {n : ℕ} (hn : 1 ≤ n) {M : Type*}
    [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (hcomp : ∀ (x : M) (r : ℝ), IsCompact {z : M | finslerDist n F x z ≤ r})
    {𝔪 : Measure M} [IsProbabilityMeasure 𝔪]
    {K : ℝ} (hK : 0 < K)
    (hneedle : ∀ {f : M → ℝ}, Measurable f → (∃ C : ℝ, ∀ z : M, |f z| ≤ C) →
      (∃ S : Set M, IsCompact S ∧ ∀ z : M, z ∉ S → f z = 0) →
      (∫ z, f z ∂𝔪 = 0) → Nonempty (FinslerNeedleDecomposition n F 𝔪 K f))
    {E : Set M} (hE : MeasurableSet E) :
    ENNReal.ofReal (Real.sqrt K * gaussianIsoperimetricProfile (𝔪.real E)) ≤
      finslerForwardMinkowskiContent n F 𝔪 E := by
  classical
  set q : ℝ := 𝔪.real E
  have hq_nn : 0 ≤ q := measureReal_nonneg
  have hq_le : q ≤ 1 := by
    have h1 : 𝔪 E ≤ 1 := by
      rw [← measure_univ (μ := 𝔪)]
      exact measure_mono (subset_univ _)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans (by simp)
  by_cases hq0 : q = 0
  · rw [hq0, gaussianIsoperimetricProfile_zero, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  by_cases hq1 : q = 1
  · rw [hq1, gaussianIsoperimetricProfile_one, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hq_mem : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hq_nn (Ne.symm hq0), lt_of_le_of_ne hq_le hq1⟩
  have ⟨x₀⟩ : Nonempty M := inferInstance
  have hcont_x₀ : Continuous (fun z : M ↦ finslerDist n F x₀ z) :=
    (continuous_finslerDist hF).comp (continuous_const.prodMk continuous_id)
  have hball_open : ∀ ρ : ℝ, IsOpen (finslerForwardBall n F x₀ ρ) := fun ρ ↦ by
    rw [finslerForwardBall_def]
    exact isOpen_lt hcont_x₀ continuous_const
  have hexhaust : ∀ ε_tail : ℝ, 0 < ε_tail →
      ∃ R₀ : ℝ, 0 < R₀ ∧ (𝔪 (finslerForwardBall n F x₀ R₀)ᶜ).toReal < ε_tail := by
    intro ε_tail hε_tail
    have hmono_b : Monotone (fun k : ℕ ↦ finslerForwardBall n F x₀ ((k : ℝ) + 1)) :=
      fun i j hij z hz ↦ by
        dsimp only at hz ⊢
        rw [finslerForwardBall_def, Set.mem_ofPred_eq] at hz ⊢
        have : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        linarith
    have hunion : (⋃ k : ℕ, finslerForwardBall n F x₀ ((k : ℝ) + 1)) = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, finslerForwardBall_def,
        Set.mem_ofPred_eq]
      obtain ⟨k, hk⟩ := exists_nat_gt (finslerDist n F x₀ z)
      exact ⟨k, by linarith⟩
    have htend :
        Tendsto (fun k : ℕ ↦ 𝔪 (finslerForwardBall n F x₀ ((k : ℝ) + 1))) atTop (𝓝 1) := by
      rw [← measure_univ (μ := 𝔪), ← hunion]
      exact tendsto_measure_iUnion_atTop hmono_b
    have htend_r :
        Tendsto (fun k : ℕ ↦ (𝔪 (finslerForwardBall n F x₀ ((k : ℝ) + 1))).toReal)
          atTop (𝓝 1) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp htend
      simpa only [Function.comp_def, ENNReal.toReal_one] using h1
    obtain ⟨k, hk⟩ := (htend_r.eventually (Ioi_mem_nhds (by linarith : 1 - ε_tail < 1))).exists
    refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
    have hmeas_b : MeasurableSet (finslerForwardBall n F x₀ ((k : ℝ) + 1)) :=
      (hball_open _).measurableSet
    have hle1 : 𝔪 (finslerForwardBall n F x₀ ((k : ℝ) + 1)) ≤ 1 := by
      rw [← measure_univ (μ := 𝔪)]
      exact measure_mono (subset_univ _)
    have hcompl_eq : (𝔪 (finslerForwardBall n F x₀ ((k : ℝ) + 1))ᶜ).toReal =
        1 - (𝔪 (finslerForwardBall n F x₀ ((k : ℝ) + 1))).toReal := by
      rw [prob_compl_eq_one_sub hmeas_b,
        ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  set L₀ : ℝ := Real.sqrt K * gaussianIsoperimetricProfile q
  have hL₀_pos : 0 < L₀ :=
    mul_pos (Real.sqrt_pos.mpr hK) (gaussianIsoperimetricProfile_pos hq_mem)
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hr_ne_top : r ≠ ⊤ := ne_top_of_lt (hr.trans ENNReal.ofReal_lt_top)
  set L_target : ℝ := r.toReal
  have hLt_nn : 0 ≤ L_target := ENNReal.toReal_nonneg
  have hLt_lt : L_target < L₀ := by
    have h1 : ENNReal.ofReal L_target = r := ENNReal.ofReal_toReal hr_ne_top
    rw [← h1] at hr
    exact (ENNReal.ofReal_lt_ofReal_iff hL₀_pos).mp hr
  have hr_eq : r = ENNReal.ofReal L_target := (ENNReal.ofReal_toReal hr_ne_top).symm
  let Ψ : ℝ × ℝ → ℝ := fun p ↦
    Real.sqrt K * (1 - p.2 / (p.1 * (1 - p.2) * (1 - p.1))) *
      min (gaussianIsoperimetricProfile (p.1 * (1 - p.2))) (gaussianIsoperimetricProfile p.1) *
      (1 - p.2 ^ 2 - p.2) - p.2
  have hI_cont_q : ContinuousAt gaussianIsoperimetricProfile q :=
    (hasDerivAt_gaussianIsoperimetricProfile hq_mem).continuousAt
  have hΨ_cont : ContinuousAt Ψ (q, 0) := by
    have hdenom_ne : q * (1 - (0 : ℝ)) * (1 - q) ≠ 0 := by
      have : 0 < q * (1 - q) := mul_pos hq_mem.1 (sub_pos.mpr hq_mem.2)
      linarith
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 * (1 - p.2)) (q, 0) :=
      continuousAt_fst.mul (continuousAt_const.sub continuousAt_snd)
    have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ p.1 * (1 - p.2) * (1 - p.1)) (q, 0) :=
      h1.mul (continuousAt_const.sub continuousAt_fst)
    have h3 :
        ContinuousAt (fun p : ℝ × ℝ ↦ 1 - p.2 / (p.1 * (1 - p.2) * (1 - p.1))) (q, 0) :=
      continuousAt_const.sub (continuousAt_snd.div h2 hdenom_ne)
    have h4 :
        ContinuousAt (fun p : ℝ × ℝ ↦ gaussianIsoperimetricProfile (p.1 * (1 - p.2))) (q, 0) :=
      ContinuousAt.comp (by simpa using hI_cont_q) h1
    have h5 : ContinuousAt (fun p : ℝ × ℝ ↦ gaussianIsoperimetricProfile p.1) (q, 0) :=
      hI_cont_q.comp continuousAt_fst
    have h6 : ContinuousAt (fun p : ℝ × ℝ ↦ 1 - p.2 ^ 2 - p.2) (q, 0) :=
      (continuousAt_const.sub (continuousAt_snd.pow 2)).sub continuousAt_snd
    exact (((continuousAt_const.mul h3).mul (h4.min h5)).mul h6).sub continuousAt_snd
  have hΨ_val : Ψ (q, 0) = L₀ := by simp [Ψ, L₀]
  obtain ⟨γ₁, hγ₁_pos, hγ₁⟩ :=
    Metric.continuousAt_iff.mp hΨ_cont (L₀ - L_target) (sub_pos.mpr hLt_lt)
  set m_q : ℝ := min q (1 - q)
  have hm_q_pos : 0 < m_q := lt_min hq_mem.1 (sub_pos.mpr hq_mem.2)
  set θ : ℝ := min (min (γ₁ / 4) (1 / 4)) (min (m_q / 8) ((m_q / 4) * (m_q / 4) / 4))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_γ₁ : θ < γ₁ / 2 := by
    have : θ ≤ γ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hθ_le_quarter : θ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hθ_le_mq8 : θ ≤ m_q / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hθ_le_quad : θ ≤ (m_q / 4) * (m_q / 4) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hθ_sq_lt : 2 * θ ^ 2 < min γ₁ (m_q / 2) := by
    refine lt_min ?_ ?_
    · nlinarith [hθ_lt_γ₁, hθ_le_quarter]
    · nlinarith [hθ_le_mq8, hθ_le_quarter]
  obtain ⟨R₀, hR₀_pos, hR₀_tail⟩ := hexhaust (θ ^ 2) (sq_pos_of_pos hθ_pos)
  let ψ : ℝ → ℝ := fun ρ ↦ (𝔪 (finslerForwardBall n F x₀ ρ)).toReal
  have hψ_mono : Monotone ψ := fun ρ₁ ρ₂ hρ ↦ ENNReal.toReal_mono (measure_ne_top 𝔪 _)
    (measure_mono fun z hz ↦ by
      rw [finslerForwardBall_def, Set.mem_ofPred_eq] at hz ⊢
      exact lt_of_lt_of_le hz hρ)
  have hψ_bdd : ∀ ρ : ℝ, ψ ρ ≤ 1 := fun ρ ↦ by
    have h1 : 𝔪 (finslerForwardBall n F x₀ ρ) ≤ 1 := by
      rw [← measure_univ (μ := 𝔪)]
      exact measure_mono (subset_univ _)
    exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans (by simp)
  obtain ⟨R, hR_ge, δ_R, hδ_R_pos, hR_slope⟩ :=
    exists_ge_eventually_slope_le hψ_mono hψ_bdd hθ_pos R₀
  set B : Set M := finslerForwardBall n F x₀ R
  have hB_meas : MeasurableSet B := (hball_open R).measurableSet
  have hBc_lt : (𝔪 Bᶜ).toReal < θ ^ 2 := by
    have hsub : Bᶜ ⊆ (finslerForwardBall n F x₀ R₀)ᶜ :=
      Set.compl_subset_compl.mpr fun z hz ↦ by
        dsimp only [B]
        rw [finslerForwardBall_def, Set.mem_ofPred_eq] at hz ⊢
        exact lt_of_lt_of_le hz hR_ge
    exact (ENNReal.toReal_mono (measure_ne_top 𝔪 _) (measure_mono hsub)).trans_lt hR₀_tail
  have hB_ge_real : 1 - θ ^ 2 < (𝔪 B).toReal := by
    have hle1 : 𝔪 B ≤ 1 := by rw [← measure_univ (μ := 𝔪)]; exact measure_mono (subset_univ _)
    have h1 : (𝔪 Bᶜ).toReal = 1 - (𝔪 B).toReal := by
      rw [prob_compl_eq_one_sub hB_meas, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top,
        ENNReal.toReal_one]
    linarith
  have hB_gt_half : (1 : ℝ) / 2 < (𝔪 B).toReal := by nlinarith [hθ_le_quarter]
  have hB_rpos : 0 < (𝔪 B).toReal := by linarith
  set q_R : ℝ := (𝔪 (E ∩ B)).toReal / (𝔪 B).toReal
  have hqR_close : |q_R - q| < 2 * θ ^ 2 := by
    have hEB_diff : (𝔪 (E ∩ B)).toReal - q * (𝔪 B).toReal =
        q * (𝔪 Bᶜ).toReal - (𝔪 (E \ B)).toReal := by
      have hE_split : (𝔪 E).toReal = (𝔪 (E ∩ B)).toReal + (𝔪 (E \ B)).toReal := by
        have h1 : 𝔪 E = 𝔪 (E ∩ B) + 𝔪 (E \ B) := by
          conv_lhs => rw [← Set.inter_union_sdiff E B]
          exact measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2) (hE.diff hB_meas)
        rw [h1, ENNReal.toReal_add (measure_ne_top 𝔪 _) (measure_ne_top 𝔪 _)]
      have hB_split : (𝔪 B).toReal + (𝔪 Bᶜ).toReal = 1 := by
        have h1 : 𝔪 B + 𝔪 Bᶜ = 1 := by
          rw [← measure_union disjoint_compl_right hB_meas.compl,
            Set.union_compl_self, measure_univ]
        have := congr_arg ENNReal.toReal h1
        rwa [ENNReal.toReal_add (measure_ne_top 𝔪 _) (measure_ne_top 𝔪 _),
          ENNReal.toReal_one] at this
      have hq_eq : q = (𝔪 E).toReal := measureReal_def 𝔪 E
      nlinarith
    have hEB_abs : |(𝔪 (E ∩ B)).toReal - q * (𝔪 B).toReal| ≤ (𝔪 Bᶜ).toReal := by
      rw [hEB_diff, abs_le]
      have h1 : (𝔪 (E \ B)).toReal ≤ (𝔪 Bᶜ).toReal :=
        ENNReal.toReal_mono (measure_ne_top 𝔪 _) (measure_mono fun _ h ↦ h.2)
      have h2 : 0 ≤ q * (𝔪 Bᶜ).toReal := mul_nonneg hq_nn ENNReal.toReal_nonneg
      have h3 : q * (𝔪 Bᶜ).toReal ≤ (𝔪 Bᶜ).toReal := by
        nlinarith [ENNReal.toReal_nonneg (a := 𝔪 Bᶜ)]
      constructor <;> linarith [ENNReal.toReal_nonneg (a := 𝔪 (E \ B))]
    have hdiff_eq : q_R - q = ((𝔪 (E ∩ B)).toReal - q * (𝔪 B).toReal) / (𝔪 B).toReal := by
      dsimp only [q_R]; field_simp [hB_rpos.ne']
    rw [hdiff_eq, abs_div, abs_of_pos hB_rpos]
    calc |(𝔪 (E ∩ B)).toReal - q * (𝔪 B).toReal| / (𝔪 B).toReal
        ≤ (𝔪 Bᶜ).toReal / (𝔪 B).toReal := div_le_div_of_nonneg_right hEB_abs hB_rpos.le
      _ < θ ^ 2 / ((1 : ℝ) / 2) := by
          have h1 : (𝔪 Bᶜ).toReal / (𝔪 B).toReal < θ ^ 2 / (𝔪 B).toReal :=
            div_lt_div_of_pos_right hBc_lt hB_rpos
          have h2 : θ ^ 2 / (𝔪 B).toReal ≤ θ ^ 2 / ((1 : ℝ) / 2) :=
            div_le_div_of_nonneg_left (sq_nonneg θ) (by norm_num) hB_gt_half.le
          linarith
      _ = 2 * θ ^ 2 := by ring
  have hqR_ge : m_q / 2 < q_R := by
    have h1 := (abs_lt.mp hqR_close).1
    have h2 : 2 * θ ^ 2 < m_q / 2 := lt_of_lt_of_le hθ_sq_lt (min_le_right _ _)
    have h3 : m_q ≤ q := min_le_left _ _
    linarith
  have hqR_le : q_R < 1 - m_q / 2 := by
    have h1 := (abs_lt.mp hqR_close).2
    have h2 : 2 * θ ^ 2 < m_q / 2 := lt_of_lt_of_le hθ_sq_lt (min_le_right _ _)
    have h3 : m_q ≤ 1 - q := min_le_right _ _
    linarith
  have hqR_mem : q_R ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hqR_left_mem : q_R * (1 - θ) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hqR_mem.1 (by linarith), ?_⟩
    nlinarith [hqR_mem.2, hθ_pos]
  have hcθ_gt : L_target + θ <
      Real.sqrt K * (1 - θ / (q_R * (1 - θ) * (1 - q_R))) *
        min (gaussianIsoperimetricProfile (q_R * (1 - θ)))
          (gaussianIsoperimetricProfile q_R) * (1 - θ ^ 2 - θ) := by
    have hdist : dist (q_R, θ) (q, 0) < γ₁ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [Real.dist_eq]
        exact hqR_close.trans (lt_of_lt_of_le hθ_sq_lt (min_le_left _ _))
      · dsimp only
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
        linarith
    have hclose := hγ₁ hdist
    rw [Real.dist_eq, hΨ_val, abs_lt] at hclose
    dsimp only [Ψ] at hclose
    linarith [hclose.1]
  let f : M → ℝ := fun z ↦
    (E ∩ B).indicator (fun _ ↦ (1 : ℝ)) z - B.indicator (fun _ ↦ q_R) z
  have hf_meas : Measurable f :=
    (measurable_const.indicator (hE.inter hB_meas)).sub (measurable_const.indicator hB_meas)
  have hf_bdd : ∃ C : ℝ, ∀ z : M, |f z| ≤ C := ⟨1 + q_R, fun z ↦ by
    simp only [f]
    by_cases h1 : z ∈ E ∩ B <;> by_cases h2 : z ∈ B
    · simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, abs_le]
      constructor <;> linarith [hqR_mem.1, hqR_mem.2]
    · exact False.elim (h2 h1.2)
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, abs_of_pos hqR_mem.1]
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]; linarith [hqR_mem.1]⟩
  have hf_supp : ∃ S : Set M, IsCompact S ∧ ∀ z : M, z ∉ S → f z = 0 :=
    ⟨{z : M | finslerDist n F x₀ z ≤ R}, hcomp x₀ R, fun z hz ↦ by
      have hzB : z ∉ B := fun h ↦ hz (le_of_lt (by simpa [B, finslerForwardBall_def] using h))
      have hzEB : z ∉ E ∩ B := fun h ↦ hzB h.2
      simp [f, Set.indicator_of_notMem hzEB, Set.indicator_of_notMem hzB]⟩
  have hf_mean : ∫ z, f z ∂𝔪 = 0 := by
    have hiEB : Integrable ((E ∩ B).indicator (fun _ : M ↦ (1 : ℝ))) 𝔪 :=
      (integrableOn_const (measure_ne_top 𝔪 _)).integrable_indicator (hE.inter hB_meas)
    have hiB : Integrable (B.indicator (fun _ : M ↦ q_R)) 𝔪 :=
      (integrableOn_const (measure_ne_top 𝔪 _)).integrable_indicator hB_meas
    rw [integral_sub hiEB hiB, integral_indicator_const _ (hE.inter hB_meas),
      integral_indicator_const _ hB_meas, smul_eq_mul, smul_eq_mul, mul_one,
      measureReal_def, measureReal_def]
    dsimp only [q_R]
    field_simp [hB_rpos.ne']
    ring
  obtain ⟨D⟩ := hneedle hf_meas hf_bdd hf_supp hf_mean
  by_contra hlt
  push Not at hlt
  rw [hr_eq, finslerForwardMinkowskiContent_def] at hlt
  have hex_seq : ∀ k : ℕ, ∃ e : ℝ, e ∈ Set.Ioo (0 : ℝ) (min δ_R (1 / ((k : ℝ) + 1))) ∧
      (𝔪 (finslerForwardThickening n F E e) - 𝔪 E) / ENNReal.ofReal e <
        ENNReal.ofReal L_target := by
    intro k
    by_contra hno
    push Not at hno
    have hmin_pos : 0 < min δ_R (1 / ((k : ℝ) + 1)) := lt_min hδ_R_pos (by positivity)
    have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal L_target ≤
          (𝔪 (finslerForwardThickening n F E e) - 𝔪 E) / ENNReal.ofReal e := by
      filter_upwards [Ioo_mem_nhdsGT hmin_pos] with e he
      exact hno e he
    have hle := Filter.le_liminf_of_le ⟨(⊤ : ℝ≥0∞), fun _ _ ↦ le_top⟩ hev
    exact hlt.not_ge hle
  choose ε hε_mem hε_lt using hex_seq
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ (hε_mem k).1
  have hε_lt_δR : ∀ k : ℕ, ε k < δ_R := fun k ↦ lt_of_lt_of_le (hε_mem k).2 (min_le_left _ _)
  have hε_tend : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨squeeze_zero (fun k ↦ (hε_pos k).le)
      (fun k ↦ (hε_mem k).2.le.trans (min_le_right _ _))
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
      Eventually.of_forall hε_pos⟩
  exact @bakry_ledoux_fatou_contradiction n hn M _ _ _ _ _ _ F hF 𝔪 _ K hK E hE
    x₀ R δ_R q_R θ m_q L_target hθ_pos hθ_le_quarter hm_q_pos hθ_le_quad hqR_ge hqR_le
    hqR_mem hqR_left_mem hLt_nn hBc_lt hB_ge_real hR_slope hcθ_gt ε hε_pos hε_lt_δR
    hε_tend hε_lt D.Index D.measSpace D.indexMeasure D.transportSet D.needle
    (fun hA ↦ D.measurable_measure hA) (fun hA ↦ D.disintegration hA)
    D.ae_eq_zero_of_notMem D.ae_integral_eq_zero D.ae_integral_Iic_nonneg

end BakryLedouxReduction

end PaperLib.FinslerGeometry
