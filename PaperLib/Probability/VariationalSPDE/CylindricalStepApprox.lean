module

public import PaperLib.Probability.VariationalSPDE.CylindricalElem

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Elementary Step Approximation of Strongly Progressive Hilbert–Schmidt Integrands

Proves `ProbabilityTheory.IsNormalCylindricalBrownian.exists_hsStepApprox_tendsto`: every strongly
progressive Hilbert–Schmidt integrand `Φ ∈ L^2([0, T] × Ω; L_2(U, H))` can be approximated in
`L^2([0, T] × Ω; L_2(U, H))` by bounded finite-mode elementary step integrands `hsStepApprox` on
monotone grids in `[0, T]`, using finite-mode projection, ball clamping, backward Steklov
mollification (via Lebesgue differentiation), and uniform grid discretization.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace ProbabilityTheory

section ElementaryApproximation

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_sub_clampBall_le {R : ℝ} (hR : 0 ≤ R) (x : H) :
    ‖x - clampBall R x‖ ≤ ‖x‖ := by
  rw [clampBall_def]
  split_ifs with h
  · simp
  · have hpos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge h)
    have hsub : x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr
      (le_of_not_ge h)))]
    have : 1 - R / ‖x‖ ≤ 1 := by linarith [div_nonneg hR hpos.le]
    nlinarith [norm_nonneg x]

omit [TopologicalSpace.SeparableSpace U] in
private lemma hilbertSchmidtNorm_sub_proj_sq (e : HilbertBasis κ ℝ U) (F : Finset κ)
    {L : U →L[ℝ] H} (hL : L.IsHilbertSchmidt) :
    (L - ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (L (e k))).hilbertSchmidtNorm ^ 2 =
      L.hilbertSchmidtNorm ^ 2 - ∑ k ∈ F, ‖L (e k)‖ ^ 2 := by
  have hL_p := finiteRank_isHilbertSchmidt e F (fun k ↦ L (e k))
  rw [← (hL.sub hL_p).tsum_norm_sq_apply e, ← hL.tsum_norm_sq_apply e]
  have hsplit := (hL.summable_norm_sq_apply e).sum_add_tsum_compl (s := F)
  have hsplit2 := ((hL.sub hL_p).summable_norm_sq_apply e).sum_add_tsum_compl (s := F)
  have hzero_F :
      ∑ k ∈ F, ‖(L - ∑ l ∈ F, (innerSL ℝ (e l)).smulRight (L (e l))) (e k)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [sub_apply, finiteRank_apply_of_mem e _ hk]; simp
  have hcompl : (∑' j : (↑(F : Set κ)ᶜ : Type _),
        ‖(L - ∑ l ∈ F, (innerSL ℝ (e l)).smulRight (L (e l))) (e j.val)‖ ^ 2) =
      ∑' j : (↑(F : Set κ)ᶜ : Type _), ‖L (e j.val)‖ ^ 2 :=
    tsum_congr fun j ↦ by
      have hj : j.val ∉ F := j.property
      rw [sub_apply, finiteRank_apply_of_notMem e _ hj]; simp
  linarith

private lemma aestronglyMeasurable_slice_of_prog {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f)
    (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ ↦ (Icc (0 : ℝ) T).indicator (fun u ↦ f u.toNNReal ω) r)
      volume :=
  (hf.stronglyMeasurable_indicator_Icc.comp_measurable
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable

private lemma aestronglyMeasurable_integral_Icc_of_prog {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) :
    AEStronglyMeasurable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) P :=
  (hf.stronglyMeasurable_indicator_Icc.integral_prod_left'
    (μ := volume.restrict (Icc (0 : ℝ) T))).aestronglyMeasurable.congr
    (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
      dsimp only; rw [Set.indicator_of_mem hs])

/-- Backward Steklov average of a bounded strongly progressive `H`-valued process on `[0, T]`,
extended by `0` outside `[0, T]`. -/
private noncomputable def backwardSteklov (T : ℝ≥0) (h : ℝ) (ψ : ℝ≥0 → Ω → H)
    (t : ℝ≥0) (ω : Ω) : H :=
  h⁻¹ • ∫ s in Icc ((t : ℝ) - h) (t : ℝ),
    (Icc (0 : ℝ) T).indicator (fun r ↦ ψ r.toNNReal ω) s

omit [CompleteSpace H] in
private lemma norm_backwardSteklov_le {T : ℝ≥0} {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    {ψ : ℝ≥0 → Ω → H} (hψ_bd : ∀ t ≤ T, ∀ ω, ‖ψ t ω‖ ≤ R) (t : ℝ≥0) (ω : Ω) :
    ‖backwardSteklov T h ψ t ω‖ ≤ R := by
  rw [backwardSteklov, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hnorm_le (s : ℝ) : ‖(Icc (0 : ℝ) T).indicator (fun r ↦ ψ r.toNNReal ω) s‖ ≤ R := by
    by_cases hs : s ∈ Icc (0 : ℝ) T
    · rw [Set.indicator_of_mem hs]
      exact hψ_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
    · rw [Set.indicator_of_notMem hs, norm_zero]; exact hR
  have hint_le : ‖∫ s in Icc ((t : ℝ) - h) (t : ℝ),
      (Icc (0 : ℝ) T).indicator (fun r ↦ ψ r.toNNReal ω) s‖ ≤ h * R := by
    calc ‖∫ s in Icc ((t : ℝ) - h) (t : ℝ),
            (Icc (0 : ℝ) T).indicator (fun r ↦ ψ r.toNNReal ω) s‖
        ≤ ∫ s in Icc ((t : ℝ) - h) (t : ℝ),
            ‖(Icc (0 : ℝ) T).indicator (fun r ↦ ψ r.toNNReal ω) s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Icc ((t : ℝ) - h) (t : ℝ), R := by
          by_cases hint : IntegrableOn (fun s ↦ ‖(Icc (0 : ℝ) T).indicator
              (fun r ↦ ψ r.toNNReal ω) s‖) (Icc ((t : ℝ) - h) (t : ℝ)) volume
          · exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall hnorm_le)
          · rw [integral_undef hint]; exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ hR
      _ = h * R := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  calc h⁻¹ * ‖∫ s in Icc ((t : ℝ) - h) (t : ℝ),
          (Icc (0 : ℝ) T).indicator (fun r ↦ ψ r.toNNReal ω) s‖
      ≤ h⁻¹ * (h * R) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh.le)
    _ = R := by field_simp

omit [CompleteSpace H] in
private lemma norm_backwardSteklov_sub_le {T : ℝ≥0} {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    {ψ : ℝ≥0 → Ω → H} (hψ_bd : ∀ t ≤ T, ∀ ω, ‖ψ t ω‖ ≤ R)
    (hψ_meas : ∀ ω, AEStronglyMeasurable (fun r : ℝ ↦
      (Icc (0 : ℝ) T).indicator (fun s ↦ ψ s.toNNReal ω) r) volume)
    {t₁ t₂ : ℝ≥0} (ht : t₁ ≤ t₂) (ω : Ω) :
    ‖backwardSteklov T h ψ t₂ ω - backwardSteklov T h ψ t₁ ω‖ ≤
      (2 * R / h) * ((t₂ : ℝ) - (t₁ : ℝ)) := by
  let g : ℝ → H := (Icc (0 : ℝ) T).indicator (fun r ↦ ψ r.toNNReal ω)
  have hg_bd (s : ℝ) : ‖g s‖ ≤ R := by
    by_cases hs : s ∈ Icc (0 : ℝ) T
    · rw [show g s = ψ s.toNNReal ω from Set.indicator_of_mem hs _]
      exact hψ_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
    · rw [show g s = 0 from Set.indicator_of_notMem hs _, norm_zero]; exact hR
  have hg_glob : Integrable g volume := by
    have hsupp : IntegrableOn (fun r : ℝ ↦ ψ r.toNNReal ω) (Icc (0 : ℝ) T) volume :=
      (integrableOn_const (C := R) (hs := measure_Icc_lt_top.ne)).mono'
        ((hψ_meas ω).restrict.congr (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
          Set.indicator_of_mem hr _))
        (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
          hψ_bd r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2) ω)
    exact (integrable_indicator_iff measurableSet_Icc).mpr hsupp
  have h1 : backwardSteklov T h ψ t₂ ω - backwardSteklov T h ψ t₁ ω =
      h⁻¹ • ((∫ s in (t₁ : ℝ)..(t₂ : ℝ), g s) - (∫ s in ((t₁ : ℝ) - h)..((t₂ : ℝ) - h), g s)) := by
    rw [backwardSteklov, backwardSteklov, ← smul_sub]; congr 1
    have hIcc (a b : ℝ) (hab : a ≤ b) : ∫ s in Icc a b, g s = ∫ s in a..b, g s := by
      rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    rw [hIcc _ _ (by linarith), hIcc _ _ (by linarith)]
    have hsub1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_glob.intervalIntegrable (a := (t₁ : ℝ) - h) (b := (t₂ : ℝ) - h))
      (hg_glob.intervalIntegrable (a := (t₂ : ℝ) - h) (b := (t₂ : ℝ)))
    have hsub2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_glob.intervalIntegrable (a := (t₁ : ℝ) - h) (b := (t₁ : ℝ)))
      (hg_glob.intervalIntegrable (a := (t₁ : ℝ)) (b := (t₂ : ℝ)))
    have heq : (∫ s in ((t₁ : ℝ) - h)..((t₂ : ℝ) - h), g s) +
        (∫ s in ((t₂ : ℝ) - h)..(t₂ : ℝ), g s) =
        (∫ s in ((t₁ : ℝ) - h)..(t₁ : ℝ), g s) + (∫ s in (t₁ : ℝ)..(t₂ : ℝ), g s) :=
      hsub1.trans hsub2.symm
    exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, add_comm, heq]; abel)
  rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have hle1 : ‖∫ s in (t₁ : ℝ)..(t₂ : ℝ), g s‖ ≤ R * ((t₂ : ℝ) - (t₁ : ℝ)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := R)
      (a := (t₁ : ℝ)) (b := (t₂ : ℝ)) (f := g) (fun s _ ↦ hg_bd s)
    rwa [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))] at this
  have hle2 : ‖∫ s in ((t₁ : ℝ) - h)..((t₂ : ℝ) - h), g s‖ ≤ R * ((t₂ : ℝ) - (t₁ : ℝ)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := R)
      (a := (t₁ : ℝ) - h) (b := (t₂ : ℝ) - h) (f := g) (fun s _ ↦ hg_bd s)
    have hdiff : ((t₂ : ℝ) - h) - ((t₁ : ℝ) - h) = (t₂ : ℝ) - (t₁ : ℝ) := by ring
    rwa [hdiff, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht))] at this
  calc h⁻¹ * ‖(∫ s in (t₁ : ℝ)..(t₂ : ℝ), g s) - (∫ s in ((t₁ : ℝ) - h)..((t₂ : ℝ) - h), g s)‖
      ≤ h⁻¹ * (‖∫ s in (t₁ : ℝ)..(t₂ : ℝ), g s‖ +
          ‖∫ s in ((t₁ : ℝ) - h)..((t₂ : ℝ) - h), g s‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hh.le)
    _ ≤ h⁻¹ * (R * ((t₂ : ℝ) - (t₁ : ℝ)) + R * ((t₂ : ℝ) - (t₁ : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hle1 hle2) (inv_nonneg.mpr hh.le)
    _ = (2 * R / h) * ((t₂ : ℝ) - (t₁ : ℝ)) := by ring

omit [CompleteSpace H] in
private lemma continuous_backwardSteklov {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {h R : ℝ}
    (hh : 0 < h) (hR : 0 ≤ R) {ψ : ℝ≥0 → Ω → H} (hψ : IsStronglyProgressiveOn ℱ T ψ)
    (hψ_bd : ∀ t ≤ T, ∀ ω, ‖ψ t ω‖ ≤ R) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ backwardSteklov T h ψ t ω) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  let C : ℝ := 2 * R / h + 1
  have hCpos : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hCpos, fun s hst ↦ ?_⟩
  rw [dist_eq_norm]
  have hlip_bound {a b : ℝ≥0} (hab : a ≤ b) (hd : dist b a < ε / C) :
      ‖backwardSteklov T h ψ b ω - backwardSteklov T h ψ a ω‖ < ε := by
    have h1 := norm_backwardSteklov_sub_le hh hR hψ_bd (aestronglyMeasurable_slice_of_prog hψ) hab ω
    have hdiff : (b : ℝ) - (a : ℝ) = dist b a := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
    rw [hdiff] at h1
    calc _ ≤ C * dist b a := h1.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hd hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  rcases le_total t s with hts | hst'
  · exact hlip_bound hts hst
  · rw [norm_sub_rev]; exact hlip_bound hst' (by rwa [dist_comm])

omit [CompleteSpace H] in
private lemma stronglyMeasurable_backwardSteklov {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {h : ℝ}
    {ψ : ℝ≥0 → Ω → H} (hψ : IsStronglyProgressiveOn ℱ T ψ) {t : ℝ≥0} (ht : t ≤ T) :
    StronglyMeasurable[ℱ t] (backwardSteklov T h ψ t) := by
  let mR : MeasurableSpace ℝ := inferInstance
  let mP : MeasurableSpace (ℝ × Ω) := mR.prod (ℱ t)
  let φ : ℝ × Ω → Iic t × Ω := fun p ↦ (⟨min p.1.toNNReal t, min_le_right _ _⟩, p.2)
  have hφ : @Measurable (ℝ × Ω) (Iic t × Ω) mP (Subtype.instMeasurableSpace.prod (ℱ t)) φ :=
    (@Measurable.subtype_mk (ℝ × Ω) ℝ≥0 mP _ (fun x ↦ x ≤ t) _
      (((continuous_real_toNNReal.measurable.comp
        (@measurable_fst ℝ Ω mR (ℱ t))).min measurable_const))
      (fun _ ↦ min_le_right _ _)).prodMk (@measurable_snd ℝ Ω mR (ℱ t))
  have hbase : StronglyMeasurable[mP] (fun p : ℝ × Ω ↦ ψ (min p.1.toNNReal t) p.2) :=
    (hψ t ht).comp_measurable hφ
  have hind : StronglyMeasurable[mP]
      (fun p : ℝ × Ω ↦ (Icc (0 : ℝ) t ×ˢ (univ : Set Ω)).indicator
        (fun q : ℝ × Ω ↦ ψ (min q.1.toNNReal t) q.2) p) :=
    hbase.indicator (@MeasurableSet.prod ℝ Ω mR (ℱ t) _ _ measurableSet_Icc MeasurableSet.univ)
  let f : ℝ × Ω → H := fun p ↦ (Icc (0 : ℝ) t).indicator (fun r ↦ ψ r.toNNReal p.2) p.1
  have hf_eq : f = (Icc (0 : ℝ) t ×ˢ (univ : Set Ω)).indicator
      (fun q : ℝ × Ω ↦ ψ (min q.1.toNNReal t) q.2) := by
    ext ⟨s, ω⟩
    by_cases hs : s ∈ Icc (0 : ℝ) t
    · have hmem : (s, ω) ∈ Icc (0 : ℝ) t ×ˢ (univ : Set Ω) := ⟨hs, trivial⟩
      have hle : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      simp [f, hs, hmem, min_eq_left hle]
    · have hnot : (s, ω) ∉ Icc (0 : ℝ) t ×ˢ (univ : Set Ω) := fun h ↦ hs h.1
      simp [f, hs, hnot]
  have hf_meas : StronglyMeasurable[mP] f := hf_eq ▸ hind
  have heq (ω : Ω) : backwardSteklov T h ψ t ω =
      h⁻¹ • ∫ s in Icc ((t : ℝ) - h) (t : ℝ), f (s, ω) := by
    rw [backwardSteklov]; congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    dsimp only [f]
    by_cases h0 : 0 ≤ s
    · have h1 : s ∈ Icc (0 : ℝ) T := ⟨h0, hs.2.trans (NNReal.coe_le_coe.mpr ht)⟩
      have h2 : s ∈ Icc (0 : ℝ) t := ⟨h0, hs.2⟩
      simp [h1, h2]
    · have h1 : s ∉ Icc (0 : ℝ) T := fun h' ↦ h0 h'.1
      have h2 : s ∉ Icc (0 : ℝ) t := fun h' ↦ h0 h'.1
      simp [h1, h2]
  rw [show backwardSteklov T h ψ t = fun ω ↦ h⁻¹ • ∫ s in Icc ((t : ℝ) - h) (t : ℝ), f (s, ω) from
    funext heq]
  exact (@StronglyMeasurable.integral_prod_left' ℝ Ω H mR (ℱ t)
    (volume.restrict (Icc ((t : ℝ) - h) (t : ℝ))) _ _ _ f hf_meas).const_smul h⁻¹

omit [CompleteSpace H] in
private lemma isStronglyProgressiveOn_backwardSteklov {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℝ≥0} {h R : ℝ} (hh : 0 < h) (hR : 0 ≤ R) {ψ : ℝ≥0 → Ω → H}
    (hψ : IsStronglyProgressiveOn ℱ T ψ) (hψ_bd : ∀ t ≤ T, ∀ ω, ‖ψ t ω‖ ≤ R) :
    IsStronglyProgressiveOn ℱ T (backwardSteklov T h ψ) := by
  have hcont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ backwardSteklov T h ψ t ω) (Iic T) :=
    (continuous_backwardSteklov hh hR hψ hψ_bd ω).continuousOn
  have hcs : HasContinuousSupMoment ℱ P T 2 (backwardSteklov T h ψ) := by
    refine ⟨fun t ht ↦ stronglyMeasurable_backwardSteklov hψ ht, hcont, ?_⟩
    have hmeas := measurable_sSup_norm_image_Iic (T := T)
      (fun t ht ↦ (stronglyMeasurable_backwardSteklov hψ ht).mono (ℱ.le t)) hcont
    refine (memLp_const R).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hcomp : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖backwardSteklov T h ψ t ω‖) '' Iic T) :=
      (hcomp.image_of_continuousOn (hcont ω).norm).bddAbove
    have h0mem : (0 : ℝ≥0) ∈ Iic T := (zero_le : (0 : ℝ≥0) ≤ T)
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (le_csSup hbdd ⟨0, h0mem, rfl⟩))]
    exact csSup_le ⟨_, 0, h0mem, rfl⟩ fun _ ⟨t, _, ht'⟩ ↦
      ht' ▸ norm_backwardSteklov_le hh hR hψ_bd t ω
  exact hcs.isStronglyProgressiveOn

omit [CompleteSpace H] in
private lemma integrableOn_backwardSteklov_sub_sq {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {h R : ℝ}
    (hh : 0 < h) (hR : 0 ≤ R) {ψ : ℝ≥0 → Ω → H} (hψ : IsStronglyProgressiveOn ℱ T ψ)
    (hψ_bd : ∀ t ≤ T, ∀ ω, ‖ψ t ω‖ ≤ R) (ω : Ω) :
    IntegrableOn (fun s : ℝ ↦ ‖backwardSteklov T h ψ s.toNNReal ω - ψ s.toNNReal ω‖ ^ 2)
      (Icc (0 : ℝ) T) volume := by
  have hc := (continuous_backwardSteklov hh hR hψ hψ_bd ω).comp continuous_real_toNNReal
  have hψ_ae :
      AEStronglyMeasurable (fun s : ℝ ↦ ψ s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) :=
    (aestronglyMeasurable_slice_of_prog hψ ω).restrict.congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ Set.indicator_of_mem hs _)
  refine (integrableOn_const (C := (2 * R) ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
    ((hc.aestronglyMeasurable.sub hψ_ae).norm.pow 2)
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (by linarith [norm_sub_le (backwardSteklov T h ψ s.toNNReal ω) (ψ s.toNNReal ω),
      norm_backwardSteklov_le hh hR hψ_bd s.toNNReal ω,
      hψ_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω]) 2

private lemma tendsto_backwardSteklov_L2 {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {T : ℝ≥0} {R : ℝ} (hR : 0 ≤ R) {ψ : ℝ≥0 → Ω → H}
    (hψ : IsStronglyProgressiveOn ℱ T ψ) (hψ_bd : ∀ t ≤ T, ∀ ω, ‖ψ t ω‖ ≤ R) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω - ψ s.toNNReal ω‖ ^ 2) ∂P)
      atTop (𝓝 0) := by
  have hinner_tendsto (ω : Ω) : Tendsto (fun n : ℕ ↦
      ∫ s in Icc (0 : ℝ) T,
        ‖backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω - ψ s.toNNReal ω‖ ^ 2)
      atTop (𝓝 0) := by
    let g : ℝ → H := (Icc (0 : ℝ) T).indicator (fun r ↦ ψ r.toNNReal ω)
    have hg_dom : Integrable ((Icc (0 : ℝ) T).indicator (fun _ : ℝ ↦ R)) volume :=
      (integrableOn_const (C := R) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hg_glob : Integrable g volume :=
      hg_dom.mono' (aestronglyMeasurable_slice_of_prog hψ ω) (Eventually.of_forall fun s ↦ by
        by_cases hs : s ∈ Icc (0 : ℝ) T
        · simp [g, hs, hψ_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω]
        · simp [g, hs])
    have hpt : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
        Tendsto (fun n : ℕ ↦
          ‖backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω - ψ s.toNNReal ω‖ ^ 2)
          atTop (𝓝 0) := by
      filter_upwards [ae_restrict_of_ae
          (LocallyIntegrable.ae_hasDerivAt_integral hg_glob.locallyIntegrable),
        ae_restrict_mem measurableSet_Icc] with s hs_deriv hs_mem
      have hd := (hs_deriv 0).tendsto_slope_zero_left
      have hseq : Tendsto (fun n : ℕ ↦ -((n + 1 : ℝ)⁻¹)) atTop (𝓝[<] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
          (Eventually.of_forall fun _ ↦ by simp only [Set.mem_Iio, neg_lt_zero]; positivity)
      have heq_n (n : ℕ) :
          (-((n + 1 : ℝ)⁻¹))⁻¹ • ((∫ r in (0 : ℝ)..(s + -((n + 1 : ℝ)⁻¹)), g r) -
            (∫ r in (0 : ℝ)..s, g r)) =
          backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω := by
        have hhpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hg_glob.intervalIntegrable (a := 0) (b := s - (n + 1 : ℝ)⁻¹))
          (hg_glob.intervalIntegrable (a := s - (n + 1 : ℝ)⁻¹) (b := s))
        have hsub : (∫ r in (0 : ℝ)..(s - (n + 1 : ℝ)⁻¹), g r) - (∫ r in (0 : ℝ)..s, g r) =
            -(∫ r in (s - (n + 1 : ℝ)⁻¹)..s, g r) := by
          rw [← hadj]; abel
        rw [← sub_eq_add_neg, hsub, inv_neg, neg_smul, smul_neg, neg_neg,
          intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
          backwardSteklov, Real.coe_toNNReal s hs_mem.1]
      have hcomp' : Tendsto (fun n : ℕ ↦ backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω)
          atTop (𝓝 (ψ s.toNNReal ω)) := by
        rw [← Set.indicator_of_mem hs_mem (fun r ↦ ψ r.toNNReal ω)]
        exact (hd.comp hseq).congr fun n ↦ by simpa [Function.comp_apply] using heq_n n
      have hdiff0 : Tendsto (fun n : ℕ ↦
          backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω - ψ s.toNNReal ω) atTop (𝓝 0) := by
        simpa using hcomp'.sub (tendsto_const_nhds (x := ψ s.toNNReal ω))
      simpa using hdiff0.norm.pow 2
    have hlim_in : Tendsto (fun n : ℕ ↦ ∫ s in Icc (0 : ℝ) T,
        ‖backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω - ψ s.toNNReal ω‖ ^ 2)
        atTop (𝓝 (∫ _ in Icc (0 : ℝ) T, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * R) ^ 2)
        (fun n ↦ (integrableOn_backwardSteklov_sub_sq
          (h := (n + 1 : ℝ)⁻¹) (by positivity) hR hψ hψ_bd ω).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun n ↦ ?_) hpt
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by
          have h1 := norm_sub_le (backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω)
            (ψ s.toNNReal ω)
          have h2 := norm_backwardSteklov_le
            (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹) hR hψ_bd s.toNNReal ω
          have h3 := hψ_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
          linarith) 2
    simpa only [integral_zero] using hlim_in
  have hlim_out : Tendsto (fun n : ℕ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω - ψ s.toNNReal ω‖ ^ 2) ∂P)
      atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (T : ℝ) * (2 * R) ^ 2) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall hinner_tendsto)
    · have hprog : IsStronglyProgressiveOn ℱ T (fun t ω ↦
          ‖backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ t ω - ψ t ω‖ ^ 2) := fun t ht ↦
        ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
          (((isStronglyProgressiveOn_backwardSteklov (P := P) (by positivity) hR hψ hψ_bd) t ht).sub
            (hψ t ht))
      exact aestronglyMeasurable_integral_Icc_of_prog hprog
    · rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      have hle := setIntegral_mono_on
        (integrableOn_backwardSteklov_sub_sq
          (h := (n + 1 : ℝ)⁻¹) (by positivity) hR hψ hψ_bd ω)
        (integrableOn_const (C := (2 * R) ^ 2) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
        fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
          (by
            have h1 := norm_sub_le (backwardSteklov T ((n + 1 : ℝ)⁻¹) ψ s.toNNReal ω)
              (ψ s.toNNReal ω)
            have h2 := norm_backwardSteklov_le
              (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹) hR hψ_bd s.toNNReal ω
            have h3 := hψ_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
            linarith) 2
      exact hle.trans_eq (by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le T.coe_nonneg, sub_zero])
  simpa only [integral_zero] using hlim_out

/-- **Elementary step approximation of strongly progressive $L^2$ Hilbert–Schmidt integrands**:
every strongly progressive `Φ ∈ L^2([0, T] × Ω; L_2(U, H))` can be approximated in
`L^2([0, T] × Ω; L_2(U, H))` by bounded finite-mode step approximants `hsStepApprox` on monotone
grids in `[0, T]`. -/
theorem IsNormalCylindricalBrownian.exists_hsStepApprox_tendsto
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    ∃ (n : ℕ → ℕ) (F : ℕ → Finset κ) (τ : ℕ → ℕ → ℝ≥0) (Ψ : ℕ → ℕ → Ω → (U →L[ℝ] H)),
      (∀ m, MonotoneOn (τ m) (Iic (n m))) ∧
      (∀ m, ∀ i ≤ n m, τ m i ≤ T) ∧
      (∀ m, ∀ i < n m, ∀ k ∈ F m, StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ m i ω (e k))) ∧
      (∀ m, ∀ i < n m, ∀ k ∈ F m, MemLp (fun ω ↦ Ψ m i ω (e k)) 2 P) ∧
      (∀ m, ∃ R : ℝ, 0 ≤ R ∧ ∀ i < n m, ∀ k ∈ F m, ∀ ω, ‖Ψ m i ω (e k)‖ ≤ R) ∧
      Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : Countable κ := countable_of_hBasis e
  suffices hε : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (F : Finset κ) (τ : ℕ → ℝ≥0) (Ψ : ℕ → Ω → (U →L[ℝ] H)) (R : ℝ),
        MonotoneOn τ (Iic n) ∧ (∀ i ≤ n, τ i ≤ T) ∧
        (∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k))) ∧
        (∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) ∧
        0 ≤ R ∧ (∀ i < n, ∀ k ∈ F, ∀ ω, ‖Ψ i ω (e k)‖ ≤ R) ∧
        ∫ ω, (∫ s in Icc (0 : ℝ) T,
          (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) ∂P < ε by
    choose n F τ Ψ R hτ hτT hΨm hΨ₂ hR0 hRbd herr using
      fun m : ℕ ↦ hε ((m + 1 : ℝ)⁻¹) (by positivity)
    refine ⟨n, F, τ, Ψ, hτ, hτT, hΨm, hΨ₂, fun m ↦ ⟨R m, hR0 m, hRbd m⟩, ?_⟩
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun m ↦ (herr m).le) ?_
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  intro ε hε
  rcases eq_or_ne T 0 with rfl | hT0
  · refine ⟨0, ∅, fun _ ↦ 0, fun _ _ ↦ 0, 0, fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
      le_rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim, ?_⟩
    simp [hε]
  have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
  have hcoord_prog (k : κ) : IsStronglyProgressiveOn ℱ T (fun t ω ↦ Φ t ω (e k)) :=
    hΦ_prog.comp_continuous (ContinuousLinearMap.apply ℝ H (e k)).continuous
  have hΦ_hs_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΦ_prog hΦ_hs
  have htail_prog (G : Finset κ) : IsStronglyProgressiveOn ℱ T (fun t ω ↦
      (Φ t ω).hilbertSchmidtNorm ^ 2 - ∑ k ∈ G, ‖Φ t ω (e k)‖ ^ 2) :=
    hΦ_hs_prog.sub fun t ht ↦ Finset.stronglyMeasurable_fun_sum G fun k _ ↦
      ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable (hcoord_prog k t ht)
  have htail_intOn (G : Finset κ) {ω : Ω}
      (hω : IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T)) :
      IntegrableOn (fun s : ℝ ↦
        (Φ s.toNNReal ω -
          ∑ k ∈ G, (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2)
        (Icc 0 T) volume := by
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦
        (Φ s.toNNReal ω -
          ∑ k ∈ G, (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Icc (0 : ℝ) T)) :=
      (aestronglyMeasurable_slice_of_prog (htail_prog G) ω).restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          dsimp only
          rw [Set.indicator_of_mem hs, ← hilbertSchmidtNorm_sub_proj_sq e G
            (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)])
    exact hω.mono' hsm (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), hilbertSchmidtNorm_sub_proj_sq e G
        (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ G) ↦ sq_nonneg ‖Φ s.toNNReal ω (e k)‖])
  -- Step 1: Choose finite mode set F with tail energy < ε / 4
  have hstep1 : ∃ F : Finset κ,
      ∫ ω, (∫ s in Icc (0 : ℝ) T,
        (Φ s.toNNReal ω -
          ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2) ∂P <
        ε / 4 := by
    by_cases hne : Nonempty κ
    · obtain ⟨f, hf⟩ := exists_surjective_nat κ
      let G : ℕ → Finset κ := fun m ↦ (Finset.range m).image f
      have htend : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
          (Φ s.toNNReal ω - ∑ k ∈ G m,
            (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2) ∂P)
          atTop (𝓝 0) := by
        have hlim_out : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
            (Φ s.toNNReal ω - ∑ k ∈ G m,
              (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2) ∂P)
            atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
          refine tendsto_integral_of_dominated_convergence
            (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
            (fun m ↦ (aestronglyMeasurable_integral_Icc_of_prog (P := P) (htail_prog (G m))).congr
              (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦
                (hilbertSchmidtNorm_sub_proj_sq e (G m)
                  (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm))
            hΦ_int (fun m ↦ hΦ_ae.mono fun ω hω ↦ by
              rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
              exact setIntegral_mono_on (htail_intOn (G m) hω) hω measurableSet_Icc fun s hs ↦ by
                rw [hilbertSchmidtNorm_sub_proj_sq e (G m)
                  (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
                linarith [Finset.sum_nonneg fun k (_ : k ∈ G m) ↦ sq_nonneg ‖Φ s.toNNReal ω (e k)‖])
            (hΦ_ae.mono fun ω hω ↦ ?_)
          have hlim_in : Tendsto (fun m ↦ ∫ s in Icc (0 : ℝ) T,
              (Φ s.toNNReal ω - ∑ k ∈ G m,
                (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2)
              atTop (𝓝 (∫ _ in Icc (0 : ℝ) T, (0 : ℝ))) := by
            refine tendsto_integral_of_dominated_convergence
              (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
              (fun m ↦ (htail_intOn (G m) hω).aestronglyMeasurable) hω
              (fun m ↦ ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _), hilbertSchmidtNorm_sub_proj_sq e (G m)
                  (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
                linarith [Finset.sum_nonneg fun k (_ : k ∈ G m) ↦ sq_nonneg ‖Φ s.toNNReal ω (e k)‖])
              (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
            have hhs := hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
            have hsum_t : Tendsto (fun m ↦ ∑ k ∈ G m, ‖Φ s.toNNReal ω (e k)‖ ^ 2)
                atTop (𝓝 ((Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)) := by
              rw [← hhs.tsum_norm_sq_apply e]
              refine (hhs.summable_norm_sq_apply e).hasSum.comp
                (tendsto_atTop_atTop.mpr fun F' ↦ ?_)
              choose g hg using fun k : κ ↦ hf k
              refine ⟨(F'.image g).sup id + 1, fun m hm k hk ↦
                Finset.mem_image.mpr ⟨g k, Finset.mem_range.mpr (by
                  have hle := Finset.le_sup (f := id) (Finset.mem_image_of_mem g hk)
                  simp only [id] at hle; omega), hg k⟩⟩
            have hsub := (tendsto_const_nhds (x := (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)).sub
              hsum_t
            simp only [sub_self] at hsub
            exact hsub.congr fun m ↦ (hilbertSchmidtNorm_sub_proj_sq e (G m) hhs).symm
          simpa only [integral_zero] using hlim_in
        simpa only [integral_zero] using hlim_out
      obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).exists
      exact ⟨G m, hm⟩
    · have _ : IsEmpty κ := not_nonempty_iff.mp hne
      refine ⟨∅, ?_⟩
      have h0 (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (Φ t ω - 0).hilbertSchmidtNorm ^ 2 = 0 := by
        rw [sub_zero, ← (hΦ_hs t ht ω).tsum_norm_sq_apply e, tsum_empty]
      have hint0 : ∫ ω, (∫ s in Icc (0 : ℝ) T,
          (Φ s.toNNReal ω - ∑ k ∈ (∅ : Finset κ),
            (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2) ∂P = 0 := by
        simp only [Finset.sum_empty]
        have hω0 : ∀ ω, ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω - 0).hilbertSchmidtNorm ^ 2 = 0 :=
          fun ω ↦ by
            rw [setIntegral_congr_fun measurableSet_Icc fun s hs ↦
              h0 s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω]
            exact integral_zero _ _
        simp_rw [hω0]
        exact integral_zero _ _
      rw [hint0]; linarith
  obtain ⟨F, hF_err⟩ := hstep1
  -- Step 2: Clamp all modes k ∈ F with common radius R so total clamping error < ε / 16
  have hclamp_prog (R : ℕ) : IsStronglyProgressiveOn ℱ T (fun t ω ↦
      ∑ k ∈ F, ‖Φ t ω (e k) - clampBall (R : ℝ) (Φ t ω (e k))‖ ^ 2) := fun t ht ↦
    Finset.stronglyMeasurable_fun_sum F fun k _ ↦
      ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
        ((hcoord_prog k t ht).sub
          ((continuous_clampBall (Nat.cast_nonneg R)).comp_stronglyMeasurable (hcoord_prog k t ht)))
  have hclamp_pt (R : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ω : Ω) :
      ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - clampBall (R : ℝ) (Φ s.toNNReal ω (e k))‖ ^ 2 ≤
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    have hhs := hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
    calc ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - clampBall (R : ℝ) (Φ s.toNNReal ω (e k))‖ ^ 2
        ≤ ∑ k ∈ F, ‖Φ s.toNNReal ω (e k)‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_clampBall_le (Nat.cast_nonneg R) _) 2
      _ ≤ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
          rw [← hhs.tsum_norm_sq_apply e]
          exact (hhs.summable_norm_sq_apply e).sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
  have hclamp_intOn (R : ℕ) {ω : Ω}
      (hω : IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T)) :
      IntegrableOn (fun s : ℝ ↦
        ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - clampBall (R : ℝ) (Φ s.toNNReal ω (e k))‖ ^ 2)
        (Icc 0 T) volume := by
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦
        ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - clampBall (R : ℝ) (Φ s.toNNReal ω (e k))‖ ^ 2)
        (volume.restrict (Icc (0 : ℝ) T)) :=
      (aestronglyMeasurable_slice_of_prog (hclamp_prog R) ω).restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          dsimp only; rw [Set.indicator_of_mem hs])
    exact hω.mono' hsm (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hclamp_pt R hs ω)
  have hclamp_tendsto : Tendsto (fun R : ℕ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - clampBall (R : ℝ) (Φ s.toNNReal ω (e k))‖ ^ 2) ∂P)
      atTop (𝓝 0) := by
    have hlim_out : Tendsto (fun R : ℕ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
        ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - clampBall (R : ℝ) (Φ s.toNNReal ω (e k))‖ ^ 2) ∂P)
        atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (fun R ↦ aestronglyMeasurable_integral_Icc_of_prog (hclamp_prog R)) hΦ_int
        (fun R ↦ hΦ_ae.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact setIntegral_mono_on (hclamp_intOn R hω) hω measurableSet_Icc fun s hs ↦
            hclamp_pt R hs ω)
        (hΦ_ae.mono fun ω hω ↦ ?_)
      have hlim_in : Tendsto (fun R : ℕ ↦ ∫ s in Icc (0 : ℝ) T,
          ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - clampBall (R : ℝ) (Φ s.toNNReal ω (e k))‖ ^ 2)
          atTop (𝓝 (∫ _ in Icc (0 : ℝ) T, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence
          (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (fun R ↦ (hclamp_intOn R hω).aestronglyMeasurable) hω
          (fun R ↦ ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact hclamp_pt R hs ω)
          (ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ ?_)
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (∑ k ∈ F, ‖Φ s.toNNReal ω (e k)‖)
        filter_upwards [eventually_ge_atTop N] with R hR
        symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hle : ‖Φ s.toNNReal ω (e k)‖ ≤ (R : ℝ) :=
          ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hk).trans hN.le).trans
            (Nat.cast_le.mpr hR)
        simp [clampBall_def, hle]
      simpa only [integral_zero] using hlim_in
    simpa only [integral_zero] using hlim_out
  obtain ⟨Rnat, hR_err⟩ :=
    (hclamp_tendsto.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 16))).exists
  let R : ℝ := Rnat
  let ψ (k : κ) (t : ℝ≥0) (ω : Ω) : H := clampBall R (Φ t ω (e k))
  have hψ_prog (k : κ) : IsStronglyProgressiveOn ℱ T (ψ k) :=
    (hcoord_prog k).comp_continuous (continuous_clampBall (Nat.cast_nonneg Rnat))
  have hψ_bd (k : κ) (t : ℝ≥0) (_ : t ≤ T) (ω : Ω) : ‖ψ k t ω‖ ≤ R :=
    norm_clampBall_le (Nat.cast_nonneg Rnat) _
  -- Step 3: Backward Steklov average with common step h so sum of L^2 errors < ε / 16
  have hstek_sum : Tendsto (fun m : ℕ ↦ ∑ k ∈ F, ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖backwardSteklov T ((m + 1 : ℝ)⁻¹) (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖ ^ 2) ∂P)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum F fun k _ ↦
      tendsto_backwardSteklov_L2 (Nat.cast_nonneg Rnat) (hψ_prog k) (hψ_bd k)
  obtain ⟨m, hm_err⟩ :=
    (hstek_sum.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 16))).exists
  let h : ℝ := (m + 1 : ℝ)⁻¹
  have hhpos : 0 < h := by positivity
  -- Step 4: Uniform grid discretization on [0, T]
  let L : ℝ := 2 * R / h
  obtain ⟨N, hN⟩ := exists_nat_gt ((F.card : ℝ) * (L * (T : ℝ)) ^ 2 * (T : ℝ) * 12 / ε)
  let N' : ℕ := max N 1
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by positivity
  let τ : ℕ → ℝ≥0 := fun i ↦ ((i : ℝ≥0) / (N' : ℝ≥0)) * T
  let Ψ : ℕ → Ω → (U →L[ℝ] H) := fun i ω ↦
    ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (backwardSteklov T h (ψ k) (τ i) ω)
  have hτ_mono : MonotoneOn τ (Iic N') := fun a _ b _ hab ↦
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) zero_le) zero_le
  have hτ_le (i : ℕ) (hi : i ≤ N') : τ i ≤ T := by
    have h1 : (i : ℝ≥0) / (N' : ℝ≥0) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hi) zero_le
    calc τ i ≤ 1 * T := mul_le_mul_of_nonneg_right h1 zero_le
      _ = T := one_mul T
  have hΨ_eval (i : ℕ) (ω : Ω) (k : κ) (hk : k ∈ F) :
      Ψ i ω (e k) = backwardSteklov T h (ψ k) (τ i) ω := by
    simp [Ψ, finiteRank_apply_of_mem e _ hk]
  have hΨ_meas (i : ℕ) (hi : i < N') (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)) := by
    simp_rw [hΨ_eval i _ k hk]; exact stronglyMeasurable_backwardSteklov (hψ_prog k) (hτ_le i hi.le)
  have hΨ_bd (i : ℕ) (_ : i < N') (k : κ) (hk : k ∈ F) (ω : Ω) : ‖Ψ i ω (e k)‖ ≤ R := by
    rw [hΨ_eval i ω k hk]; exact norm_backwardSteklov_le hhpos (Nat.cast_nonneg Rnat) (hψ_bd k) _ ω
  have hΨ_memLp (i : ℕ) (hi : i < N') (k : κ) (hk : k ∈ F) :
      MemLp (fun ω ↦ Ψ i ω (e k)) 2 P :=
    (memLp_const R).mono' ((hΨ_meas i hi k hk).mono (ℱ.le _)).aestronglyMeasurable
      (Eventually.of_forall (hΨ_bd i hi k hk))
  refine ⟨N', F, τ, Ψ, R, hτ_mono, hτ_le, hΨ_meas, hΨ_memLp, Nat.cast_nonneg Rnat, hΨ_bd, ?_⟩
  have hstep_eval (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) (ω : Ω) :
      ∃ i < N', s ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) ∧
        ∀ k ∈ F, (hsStepApprox e F τ Ψ N' s ω) (e k) = backwardSteklov T h (ψ k) (τ i) ω := by
    let idx : ℕ := min (N' - 1) (Nat.ceil ((s / (T : ℝ)) * (N' : ℝ)) - 1)
    have hq_pos : 0 < (s / (T : ℝ)) * (N' : ℝ) := by have := hs.1; positivity
    have hceil_pos : 1 ≤ Nat.ceil ((s / (T : ℝ)) * (N' : ℝ)) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq_pos).ne'
    have hceil_le : Nat.ceil ((s / (T : ℝ)) * (N' : ℝ)) ≤ N' :=
      Nat.ceil_le.mpr (by
        have hle1 : s / (T : ℝ) ≤ 1 := (div_le_one hTpos).mpr hs.2
        have hle2 : (s / (T : ℝ)) * (N' : ℝ) ≤ 1 * (N' : ℝ) :=
          mul_le_mul_of_nonneg_right hle1 hN'_pos.le
        simpa using hle2)
    have hidx_eq : idx = Nat.ceil ((s / (T : ℝ)) * (N' : ℝ)) - 1 :=
      min_eq_right (Nat.sub_le_sub_right hceil_le 1)
    have hidx_lt : idx < N' := by omega
    have hidx_succ : idx + 1 = Nat.ceil ((s / (T : ℝ)) * (N' : ℝ)) := by omega
    have hs_in : s ∈ Ioc (τ idx : ℝ) (τ (idx + 1) : ℝ) := by
      constructor
      · have hlt : (idx : ℝ) < (s / (T : ℝ)) * (N' : ℝ) :=
          Nat.lt_ceil.mp (by omega : idx < Nat.ceil ((s / (T : ℝ)) * (N' : ℝ)))
        have hτc : (τ idx : ℝ) = ((idx : ℝ) / (N' : ℝ)) * (T : ℝ) := by simp [τ]
        rw [hτc, div_mul_eq_mul_div, div_lt_iff₀ hN'_pos]
        have hm := mul_lt_mul_of_pos_right hlt hTpos
        have hmul : (s / (T : ℝ)) * (N' : ℝ) * (T : ℝ) = s * (N' : ℝ) := by field_simp
        linarith
      · have hle : (s / (T : ℝ)) * (N' : ℝ) ≤ ((idx + 1 : ℕ) : ℝ) := by
          rw [hidx_succ]; exact Nat.le_ceil _
        have hτc : (τ (idx + 1) : ℝ) = (((idx + 1 : ℕ) : ℝ) / (N' : ℝ)) * (T : ℝ) := by simp [τ]
        rw [hτc, div_mul_eq_mul_div, le_div_iff₀ hN'_pos]
        have hm := mul_le_mul_of_nonneg_right hle hTpos.le
        have hmul : (s / (T : ℝ)) * (N' : ℝ) * (T : ℝ) = s * (N' : ℝ) := by field_simp
        linarith
    refine ⟨idx, hidx_lt, hs_in, fun k hk ↦ ?_⟩
    rw [hsStepApprox_def]
    have hsingle : ∑ j ∈ Finset.range N',
        (Ioc (τ j : ℝ) (τ (j + 1) : ℝ)).indicator
          (fun _ ↦ ∑ l ∈ F, (innerSL ℝ (e l)).smulRight (Ψ j ω (e l))) s =
        ∑ l ∈ F, (innerSL ℝ (e l)).smulRight (Ψ idx ω (e l)) := by
      rw [Finset.sum_eq_single idx (fun j hj hji ↦ ?_)
        (fun h ↦ absurd (Finset.mem_range.mpr hidx_lt) h), Set.indicator_of_mem hs_in]
      refine Set.indicator_of_notMem (fun hsj ↦ ?_) _
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hle := hτ_mono (mem_Iic.mpr (Nat.succ_le_of_lt hlt |>.trans hidx_lt.le))
          (mem_Iic.mpr hidx_lt.le) (Nat.succ_le_of_lt hlt)
        exact hs_in.1.not_ge (hsj.2.trans (NNReal.coe_le_coe.mpr hle))
      · have hjle := (Finset.mem_range.mp hj).le
        have hle := hτ_mono (mem_Iic.mpr ((Nat.succ_le_of_lt hgt).trans hjle))
          (mem_Iic.mpr hjle) (Nat.succ_le_of_lt hgt)
        exact hsj.1.not_ge (hs_in.2.trans (NNReal.coe_le_coe.mpr hle))
    rw [hsingle, finiteRank_apply_of_mem e _ hk, hΨ_eval idx ω k hk]
  have hpt_decomp (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) (ω : Ω) :
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ N' s ω).hilbertSchmidtNorm ^ 2 ≤
        (Φ s.toNNReal ω -
          ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2 +
        3 * ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - ψ k s.toNNReal ω‖ ^ 2 +
        3 * ∑ k ∈ F, ‖backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖ ^ 2 +
        3 * (F.card : ℝ) * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 := by
    obtain ⟨idx, _, hs_in, hev⟩ := hstep_eval s hs ω
    have hhs_Φ := hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
    have hhs_step := hsStepApprox_isHilbertSchmidt e F τ Ψ N' s ω
    have horth_eq :
        (Φ s.toNNReal ω - hsStepApprox e F τ Ψ N' s ω).hilbertSchmidtNorm ^ 2 =
          (Φ s.toNNReal ω -
            ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2 +
          ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - backwardSteklov T h (ψ k) (τ idx) ω‖ ^ 2 := by
      rw [hilbertSchmidtNorm_sub_proj_sq e F hhs_Φ, ← (hhs_Φ.sub hhs_step).tsum_norm_sq_apply e,
        ← hhs_Φ.tsum_norm_sq_apply e]
      have h1 := ((hhs_Φ.sub hhs_step).summable_norm_sq_apply e).sum_add_tsum_compl (s := F)
      have h2 := (hhs_Φ.summable_norm_sq_apply e).sum_add_tsum_compl (s := F)
      have hcompl : (∑' j : (↑(F : Set κ)ᶜ : Type _),
            ‖(Φ s.toNNReal ω - hsStepApprox e F τ Ψ N' s ω) (e j.val)‖ ^ 2) =
          ∑' j : (↑(F : Set κ)ᶜ : Type _), ‖Φ s.toNNReal ω (e j.val)‖ ^ 2 :=
        tsum_congr fun j ↦ by
          simp [hsStepApprox_apply_of_notMem e F τ Ψ N' s ω (show j.val ∉ F from j.property)]
      have hF_eq : ∑ k ∈ F, ‖(Φ s.toNNReal ω - hsStepApprox e F τ Ψ N' s ω) (e k)‖ ^ 2 =
          ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - backwardSteklov T h (ψ k) (τ idx) ω‖ ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by rw [sub_apply, hev k hk]
      linarith
    rw [horth_eq]
    have hstep_lip (k : κ) :
        ‖backwardSteklov T h (ψ k) s.toNNReal ω - backwardSteklov T h (ψ k) (τ idx) ω‖ ≤
          L * ((T : ℝ) / (N' : ℝ)) := by
      have hτle_s : τ idx ≤ s.toNNReal := (Real.le_toNNReal_iff_coe_le hs.1.le).mpr hs_in.1.le
      have h1 := norm_backwardSteklov_sub_le hhpos (Nat.cast_nonneg Rnat) (hψ_bd k)
        (aestronglyMeasurable_slice_of_prog (hψ_prog k)) hτle_s ω
      have hdiff : (s.toNNReal : ℝ) - (τ idx : ℝ) ≤ (T : ℝ) / (N' : ℝ) := by
        rw [Real.coe_toNNReal s hs.1.le]
        have hτ1 : (τ (idx + 1) : ℝ) - (τ idx : ℝ) = (T : ℝ) / (N' : ℝ) := by
          simp only [τ, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast]
          push_cast; ring
        linarith [hs_in.2]
      exact h1.trans (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ L))
    have hcard : 3 * (F.card : ℝ) * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 =
        ∑ _ ∈ F, 3 * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum3 : ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - backwardSteklov T h (ψ k) (τ idx) ω‖ ^ 2 ≤
        3 * ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - ψ k s.toNNReal ω‖ ^ 2 +
        3 * ∑ k ∈ F, ‖backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖ ^ 2 +
        3 * (F.card : ℝ) * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 := by
      rw [hcard, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      set a := ‖Φ s.toNNReal ω (e k) - ψ k s.toNNReal ω‖
      set b := ‖backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖
      set c := ‖backwardSteklov T h (ψ k) s.toNNReal ω - backwardSteklov T h (ψ k) (τ idx) ω‖
      have htri : ‖Φ s.toNNReal ω (e k) - backwardSteklov T h (ψ k) (τ idx) ω‖ ≤ a + b + c := by
        have hdecomp : Φ s.toNNReal ω (e k) - backwardSteklov T h (ψ k) (τ idx) ω =
            (Φ s.toNNReal ω (e k) - ψ k s.toNNReal ω) -
            (backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω) +
            (backwardSteklov T h (ψ k) s.toNNReal ω - backwardSteklov T h (ψ k) (τ idx) ω) := by
          abel
        rw [hdecomp]
        have h1 := norm_add_le
          ((Φ s.toNNReal ω (e k) - ψ k s.toNNReal ω) -
            (backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω))
          (backwardSteklov T h (ψ k) s.toNNReal ω - backwardSteklov T h (ψ k) (τ idx) ω)
        have h2 := norm_sub_le (Φ s.toNNReal ω (e k) - ψ k s.toNNReal ω)
          (backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω)
        linarith
      have hsq3 : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have hc_le : c ^ 2 ≤ (L * ((T : ℝ) / (N' : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hstep_lip k) 2
      have hle_abc := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq3
      linarith
    linarith
  have hterm1_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (Φ s.toNNReal ω -
        ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2) P :=
    hΦ_int.mono' ((aestronglyMeasurable_integral_Icc_of_prog (htail_prog F)).congr
      (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦
        (hilbertSchmidtNorm_sub_proj_sq e F
          (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).symm))
      (hΦ_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
        exact setIntegral_mono_on (htail_intOn F hω) hω measurableSet_Icc fun s hs ↦ by
          rw [hilbertSchmidtNorm_sub_proj_sq e F
            (hΦ_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
          linarith [Finset.sum_nonneg fun k (_ : k ∈ F) ↦ sq_nonneg ‖Φ s.toNNReal ω (e k)‖])
  have hterm2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - ψ k s.toNNReal ω‖ ^ 2) P :=
    hΦ_int.mono' (aestronglyMeasurable_integral_Icc_of_prog (hclamp_prog Rnat))
      (hΦ_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact setIntegral_mono_on (hclamp_intOn Rnat hω) hω measurableSet_Icc fun s hs ↦
          hclamp_pt Rnat hs ω)
  have hterm3_int_k (k : κ) : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖ ^ 2) P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun t ω ↦
        ‖backwardSteklov T h (ψ k) t ω - ψ k t ω‖ ^ 2) := fun t ht ↦
      ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
        (((isStronglyProgressiveOn_backwardSteklov (P := P) hhpos (Nat.cast_nonneg Rnat)
          (hψ_prog k) (hψ_bd k)) t ht).sub (hψ_prog k t ht))
    refine (integrable_const ((T : ℝ) * (2 * R) ^ 2)).mono'
      (aestronglyMeasurable_integral_Icc_of_prog hprog) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    have hle := setIntegral_mono_on
      (integrableOn_backwardSteklov_sub_sq hhpos (Nat.cast_nonneg Rnat) (hψ_prog k) (hψ_bd k) ω)
      (integrableOn_const (C := (2 * R) ^ 2) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
        (by linarith [norm_sub_le (backwardSteklov T h (ψ k) s.toNNReal ω) (ψ k s.toNNReal ω),
          norm_backwardSteklov_le hhpos (Nat.cast_nonneg Rnat) (hψ_bd k) s.toNNReal ω,
          hψ_bd k s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω]) 2
    exact hle.trans_eq (by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le T.coe_nonneg, sub_zero])
  obtain ⟨hlhs_ae, hlhs_int_P⟩ := integrable_hs_sub_stepApprox e le_rfl hΦ_prog hΦ_hs hΦ_ae hΦ_int
    hτ_mono hΨ_meas hΨ_memLp
  have hlhs_le_omega : ∀ᵐ ω ∂P,
      (∫ s in Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - hsStepApprox e F τ Ψ N' s ω).hilbertSchmidtNorm ^ 2) ≤
      (∫ s in Icc (0 : ℝ) T,
        (Φ s.toNNReal ω -
          ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2) +
      3 * (∫ s in Icc (0 : ℝ) T, ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - ψ k s.toNNReal ω‖ ^ 2) +
      3 * ∑ k ∈ F, (∫ s in Icc (0 : ℝ) T,
        ‖backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖ ^ 2) +
      3 * (F.card : ℝ) * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 * (T : ℝ) := by
    filter_upwards [hΦ_ae, hlhs_ae] with ω hω hlhsω
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    have hconst_int : 3 * (F.card : ℝ) * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 * (T : ℝ) =
        ∫ _ in Ioc (0 : ℝ) T, 3 * (F.card : ℝ) * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le T.coe_nonneg, sub_zero]; ring
    have hint1 := (htail_intOn F hω).mono_set Ioc_subset_Icc_self
    have hint2 := (hclamp_intOn Rnat hω).mono_set Ioc_subset_Icc_self
    have hint3_k (k : κ) := (integrableOn_backwardSteklov_sub_sq hhpos (Nat.cast_nonneg Rnat)
      (hψ_prog k) (hψ_bd k) ω).mono_set Ioc_subset_Icc_self
    have hint3 : IntegrableOn (fun s : ℝ ↦ ∑ k ∈ F,
        ‖backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖ ^ 2) (Ioc (0 : ℝ) T) volume :=
      integrable_finsetSum F fun k _ ↦ hint3_k k
    have hsum_int : ∑ k ∈ F, (∫ s in Icc (0 : ℝ) T,
        ‖backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖ ^ 2) =
        ∫ s in Ioc (0 : ℝ) T, ∑ k ∈ F,
          ‖backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖ ^ 2 := by
      simp_rw [integral_Icc_eq_integral_Ioc]
      exact (integral_finsetSum F fun k _ ↦ hint3_k k).symm
    rw [hsum_int, hconst_int, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hint1 (hint2.const_mul 3),
      ← integral_add (hint1.fun_add (hint2.const_mul 3)) (hint3.const_mul 3),
      ← integral_add ((hint1.fun_add (hint2.const_mul 3)).fun_add (hint3.const_mul 3))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
    exact setIntegral_mono_on (hlhsω.mono_set Ioc_subset_Icc_self)
      (((hint1.fun_add (hint2.const_mul 3)).fun_add (hint3.const_mul 3)).fun_add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
      measurableSet_Ioc fun s hs ↦ hpt_decomp s hs ω
  have hrhs_int_P : Integrable (fun ω ↦
      (∫ s in Icc (0 : ℝ) T,
        (Φ s.toNNReal ω -
          ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Φ s.toNNReal ω (e k))).hilbertSchmidtNorm ^ 2) +
      3 * (∫ s in Icc (0 : ℝ) T, ∑ k ∈ F, ‖Φ s.toNNReal ω (e k) - ψ k s.toNNReal ω‖ ^ 2) +
      3 * ∑ k ∈ F, (∫ s in Icc (0 : ℝ) T,
        ‖backwardSteklov T h (ψ k) s.toNNReal ω - ψ k s.toNNReal ω‖ ^ 2) +
      3 * (F.card : ℝ) * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 * (T : ℝ)) P :=
    ((hterm1_int.fun_add (hterm2_int.const_mul 3)).fun_add
      ((integrable_finsetSum F fun k _ ↦ hterm3_int_k k).const_mul 3)).fun_add
      (integrable_const _)
  have hint_mono := integral_mono_ae hlhs_int_P hrhs_int_P hlhs_le_omega
  rw [integral_add ((hterm1_int.fun_add (hterm2_int.const_mul 3)).fun_add
        ((integrable_finsetSum F fun k _ ↦ hterm3_int_k k).const_mul 3)) (integrable_const _),
    integral_add (hterm1_int.fun_add (hterm2_int.const_mul 3))
      ((integrable_finsetSum F fun k _ ↦ hterm3_int_k k).const_mul 3),
    integral_add hterm1_int (hterm2_int.const_mul 3),
    integral_const_mul, integral_const_mul,
    integral_finsetSum F fun k _ ↦ hterm3_int_k k, integral_const] at hint_mono
  simp only [probReal_univ, one_smul] at hint_mono
  have hterm4_lt : 3 * (F.card : ℝ) * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 * (T : ℝ) ≤ ε / 4 := by
    have hN'_ge1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast le_max_right N 1
    have hN'_geN : (N : ℝ) ≤ (N' : ℝ) := by exact_mod_cast le_max_left N 1
    have hsq_le : ((N' : ℝ) ^ 2)⁻¹ ≤ ((N' : ℝ))⁻¹ := inv_anti₀ hN'_pos (by nlinarith)
    have h1 : 3 * (F.card : ℝ) * (L * ((T : ℝ) / (N' : ℝ))) ^ 2 * (T : ℝ) =
        3 * ((F.card : ℝ) * (L * (T : ℝ)) ^ 2 * (T : ℝ)) * ((N' : ℝ) ^ 2)⁻¹ := by ring
    rw [h1]
    calc 3 * ((F.card : ℝ) * (L * (T : ℝ)) ^ 2 * (T : ℝ)) * ((N' : ℝ) ^ 2)⁻¹
        ≤ 3 * ((F.card : ℝ) * (L * (T : ℝ)) ^ 2 * (T : ℝ)) * (N' : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ ≤ ε / 4 := by
          rw [mul_inv_le_iff₀ hN'_pos]
          have := (div_lt_iff₀ hε).mp (hN.trans_le hN'_geN)
          linarith
  dsimp only [ψ, R, h] at hint_mono hm_err
  linarith

end ElementaryApproximation

end ProbabilityTheory
