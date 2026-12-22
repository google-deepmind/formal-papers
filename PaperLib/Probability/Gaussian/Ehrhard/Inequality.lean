module

public import PaperLib.Probability.Gaussian.Ehrhard.MaximumPrinciple
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

import PaperLib.Probability.GaussianCorrelation.Anderson
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The General Ehrhard–Borell Inequality, Convex Shift Concavity, and Sharpness Witnesses

This module extends the compact-set Ehrhard–Borell inequality from
`PaperLib.Probability.Gaussian.Ehrhard.MaximumPrinciple` to arbitrary null-measurable sets and
arbitrary centered (possibly degenerate) Gaussian measures on finite-dimensional real inner product
spaces, deduces concavity of shifted Gaussian quantiles for convex sets together with Anderson's
shift inequality, and establishes one-dimensional strictness, half-line equality, and necessity
counterexamples.

## Main declarations

- `PaperLib.ProbabilityTheory.stdGaussian_ehrhard_borel`,
  `PaperLib.ProbabilityTheory.stdGaussian_ehrhard_borel_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.IsGaussian.ehrhard_borel`,
  `PaperLib.ProbabilityTheory.IsGaussian.ehrhard_borel_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.multivariateGaussian_ehrhard_borel`,
  `PaperLib.ProbabilityTheory.HasGaussianLaw.ehrhard_borel`.
- `PaperLib.ProbabilityTheory.IsGaussian.stdNormalQuantileEReal_vadd_concave`,
  `PaperLib.ProbabilityTheory.IsGaussian.stdNormalQuantile_vadd_concave`,
  `PaperLib.ProbabilityTheory.IsGaussian.measureReal_vadd_le_of_convex_symmetric`.
- `PaperLib.ProbabilityTheory.stdGaussian_ehrhard_halfLine_eq`,
  `PaperLib.ProbabilityTheory.not_ehrhard_of_not_mem_Icc`.

## References

* Colin B. Fogarty, *Gaussian comparison above the median*, arXiv:2607.06874 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### General Borel Ehrhard–Borell inequality -/

section GeneralBorel

private lemma stdGaussian_real_eq_gaussianReal : stdGaussian ℝ = gaussianReal 0 1 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm ℝ,
    gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  simp only [gaussianPDF_def, gaussianPDFReal_def, Module.finrank_self, Nat.cast_one, sub_zero,
    NNReal.coe_one, mul_one, Real.norm_eq_abs, sq_abs]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), neg_div]

private lemma map_apply_of_nullMeasurableSet {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) {s : Set β}
    (hs : NullMeasurableSet s (μ.map f)) :
    NullMeasurableSet (f ⁻¹' s) μ ∧ (μ.map f) s = μ (f ⁻¹' s) := by
  obtain ⟨s₁, hs₁_sub, hs₁_meas, hs₁_ae⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨s₂, hs₂_sup, hs₂_meas, hs₂_ae⟩ := hs.exists_measurable_superset_ae_eq
  have hdiff_zero : (μ.map f) (s₂ \ s₁) = 0 :=
    (ae_eq_set.mp (hs₂_ae.trans hs₁_ae.symm)).1
  have hpre_zero : μ (f ⁻¹' (s₂ \ s₁)) = 0 := by
    rwa [Measure.map_apply_of_aemeasurable hf (hs₂_meas.diff hs₁_meas)] at hdiff_zero
  have hsand : μ (f ⁻¹' s₁) ≤ μ (f ⁻¹' s) ∧ μ (f ⁻¹' s) ≤ μ (f ⁻¹' s₂) :=
    ⟨measure_mono (Set.preimage_mono hs₁_sub), measure_mono (Set.preimage_mono hs₂_sup)⟩
  have heq_pre : μ (f ⁻¹' s₁) = μ (f ⁻¹' s₂) := by
    apply le_antisymm (measure_mono (Set.preimage_mono (hs₁_sub.trans hs₂_sup)))
    calc μ (f ⁻¹' s₂) ≤ μ (f ⁻¹' s₁ ∪ f ⁻¹' (s₂ \ s₁)) :=
          measure_mono fun x hx ↦ by
            by_cases h1 : f x ∈ s₁
            · exact Or.inl h1
            · exact Or.inr ⟨hx, h1⟩
      _ ≤ μ (f ⁻¹' s₁) + μ (f ⁻¹' (s₂ \ s₁)) := measure_union_le _ _
      _ = μ (f ⁻¹' s₁) := by rw [hpre_zero, add_zero]
  have hnull_diff : μ (f ⁻¹' s \ f ⁻¹' s₁) = 0 :=
    measure_mono_null (show f ⁻¹' s \ f ⁻¹' s₁ ⊆ f ⁻¹' (s₂ \ s₁) from
      fun _ hx ↦ ⟨hs₂_sup hx.1, hx.2⟩) hpre_zero
  have hpre_nullMeas : NullMeasurableSet (f ⁻¹' s) μ := by
    have hunion : f ⁻¹' s = f ⁻¹' s₁ ∪ (f ⁻¹' s \ f ⁻¹' s₁) :=
      (Set.union_sdiff_cancel (Set.preimage_mono hs₁_sub)).symm
    rw [hunion]
    exact (hf.nullMeasurableSet_preimage hs₁_meas).union_null hnull_diff
  refine ⟨hpre_nullMeas, ?_⟩
  calc (μ.map f) s = (μ.map f) s₁ := measure_congr hs₁_ae.symm
    _ = μ (f ⁻¹' s₁) := Measure.map_apply_of_aemeasurable hf hs₁_meas
    _ = μ (f ⁻¹' s) := le_antisymm hsand.1 (hsand.2.trans_eq heq_pre.symm)

private lemma exists_compact_seq_tendsto_measureReal {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hA_pos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin d))).real A) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ n, IsCompact (K n) ∧ K n ⊆ A ∧
        0 < (stdGaussian (EuclideanSpace ℝ (Fin d))).real (K n)) ∧
      Tendsto (fun n ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).real (K n)) atTop
        (𝓝 ((stdGaussian (EuclideanSpace ℝ (Fin d))).real A)) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  obtain ⟨A₀, hA₀_sub, hA₀_meas, hA₀_ae⟩ := hA.exists_measurable_subset_ae_eq
  have hA₀_real : γ.real A₀ = γ.real A := by
    rw [measureReal_def, measureReal_def, measure_congr hA₀_ae]
  have hA₀_pos : 0 < γ.real A₀ := by rwa [hA₀_real]
  have h_approx : ∀ n : ℕ, ∃ L : Set (EuclideanSpace ℝ (Fin d)),
      L ⊆ A₀ ∧ IsCompact L ∧
      γ.real A₀ - min (γ.real A₀ / 2) (1 / (n + 1 : ℝ)) < γ.real L := by
    intro n
    let ε : ℝ := min (γ.real A₀ / 2) (1 / (n + 1 : ℝ))
    have hε_pos : 0 < ε := lt_min (half_pos hA₀_pos) (by positivity)
    have hε_ne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε_pos).ne'
    obtain ⟨L, hLA₀, hL_cpct, hL_lt⟩ :=
      hA₀_meas.exists_isCompact_lt_add (measure_ne_top γ A₀) hε_ne
    refine ⟨L, hLA₀, hL_cpct, ?_⟩
    have htoReal : γ.real A₀ < γ.real L + ε := by
      have h1 : (γ A₀).toReal < (γ L + ENNReal.ofReal ε).toReal :=
        ENNReal.toReal_strict_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top γ L,
          ENNReal.ofReal_ne_top⟩) hL_lt
      rwa [ENNReal.toReal_add (measure_ne_top γ L) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε_pos.le] at h1
    linarith
  choose K hK_sub hK_cpct hK_gt using h_approx
  refine ⟨K, fun n ↦ ⟨hK_cpct n, (hK_sub n).trans hA₀_sub, ?_⟩, ?_⟩
  · have hle : min (γ.real A₀ / 2) (1 / (n + 1 : ℝ)) ≤ γ.real A₀ / 2 := min_le_left _ _
    linarith [hK_gt n]
  · rw [← hA₀_real]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun n ↦ (hK_gt n).le)
      (Eventually.of_forall fun n ↦ measureReal_mono (hK_sub n))
    have h0 : Tendsto (fun n : ℕ ↦ min (γ.real A₀ / 2) (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ le_min (half_pos hA₀_pos).le (by positivity))
        (Eventually.of_forall fun n ↦ min_le_right _ _)
    simpa using tendsto_const_nhds.sub h0

/-- **General Borel Ehrhard–Borell inequality for `stdGaussian E` (`t ∈ (0, 1)`)**: on any
finite-dimensional real inner product space `E`, for `t ∈ Set.Ioo 0 1` and null-measurable sets
`A, B` with `t • A + (1 - t) • B ⊆ C` (no nonemptiness hypothesis required),
`(t : EReal) * Φ⁻¹(γ(A)) + ((1 - t : ℝ) : EReal) * Φ⁻¹(γ(B)) ≤ Φ⁻¹(γ(C))`. -/
theorem stdGaussian_ehrhard_borel_of_mem_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A B C : Set E} (hA : NullMeasurableSet A (stdGaussian E))
    (hB : NullMeasurableSet B (stdGaussian E)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hsub : t • A + (1 - t) • B ⊆ C) :
    (t : EReal) * stdNormalQuantileEReal ((stdGaussian E).real A) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal ((stdGaussian E).real B) ≤
      stdNormalQuantileEReal ((stdGaussian E).real C) := by
  let γE := stdGaussian E
  by_cases hA0 : γE.real A = 0
  · rw [hA0, stdNormalQuantileEReal_zero, EReal.coe_mul_bot_of_pos ht.1, EReal.bot_add]
    exact bot_le
  by_cases hB0 : γE.real B = 0
  · rw [hB0, stdNormalQuantileEReal_zero, EReal.coe_mul_bot_of_pos (sub_pos.mpr ht.2),
      add_comm, EReal.bot_add]
    exact bot_le
  have hA_pos : 0 < γE.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
  have hB_pos : 0 < γE.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
  set d := Module.finrank ℝ E
  let bE : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  let γd := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hmap : γd.map bE.symm = γE := stdGaussian_map bE.symm
  let A₁ : Set (EuclideanSpace ℝ (Fin d)) := bE.symm ⁻¹' A
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := bE.symm ⁻¹' B
  let C₁ : Set (EuclideanSpace ℝ (Fin d)) := bE.symm ⁻¹' C
  have hA₁_eq : γE.real A = γd.real A₁ := by
    rw [← hmap]
    exact congrArg ENNReal.toReal (bE.symm.toHomeomorph.toMeasurableEquiv.map_apply A)
  have hB₁_eq : γE.real B = γd.real B₁ := by
    rw [← hmap]
    exact congrArg ENNReal.toReal (bE.symm.toHomeomorph.toMeasurableEquiv.map_apply B)
  have hC₁_eq : γE.real C = γd.real C₁ := by
    rw [← hmap]
    exact congrArg ENNReal.toReal (bE.symm.toHomeomorph.toMeasurableEquiv.map_apply C)
  have hsub₁ : t • A₁ + (1 - t) • B₁ ⊆ C₁ := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    change bE.symm (t • a + (1 - t) • b) ∈ C
    rw [map_add, map_smul, map_smul]
    exact hsub (Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb))
  have hA₁_null : NullMeasurableSet A₁ γd :=
    (map_apply_of_nullMeasurableSet bE.symm.continuous.measurable.aemeasurable
      (by rwa [hmap])).1
  have hB₁_null : NullMeasurableSet B₁ γd :=
    (map_apply_of_nullMeasurableSet bE.symm.continuous.measurable.aemeasurable
      (by rwa [hmap])).1
  rw [hA₁_eq, hB₁_eq, hC₁_eq]
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have hsub_d : Subsingleton (EuclideanSpace ℝ (Fin d)) :=
      ⟨fun x y ↦ by ext i; exact (hd0 ▸ i).elim0⟩
    have h0A : (0 : EuclideanSpace ℝ (Fin d)) ∈ A₁ := by
      have hne : A₁.Nonempty := nonempty_of_measure_ne_zero (μ := γd) fun h ↦ by
        rw [hA₁_eq] at hA_pos; simp [measureReal_def, h] at hA_pos
      obtain ⟨x, hx⟩ := hne
      rwa [Subsingleton.elim 0 x]
    have h0B : (0 : EuclideanSpace ℝ (Fin d)) ∈ B₁ := by
      have hne : B₁.Nonempty := nonempty_of_measure_ne_zero (μ := γd) fun h ↦ by
        rw [hB₁_eq] at hB_pos; simp [measureReal_def, h] at hB_pos
      obtain ⟨x, hx⟩ := hne
      rwa [Subsingleton.elim 0 x]
    have h0C : (0 : EuclideanSpace ℝ (Fin d)) ∈ C₁ := by
      have hmem : t • (0 : EuclideanSpace ℝ (Fin d)) + (1 - t) • 0 ∈ C₁ :=
        hsub₁ (Set.add_mem_add (Set.smul_mem_smul_set h0A) (Set.smul_mem_smul_set h0B))
      simpa using hmem
    have hC₁_univ : C₁ = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      rwa [Subsingleton.elim x 0]
    rw [hC₁_univ, probReal_univ, stdNormalQuantileEReal_one]
    exact le_top
  · have : NeZero d := ⟨hd_pos.ne'⟩
    have hA₁_pos : 0 < γd.real A₁ := by rwa [← hA₁_eq]
    have hB₁_pos : 0 < γd.real B₁ := by rwa [← hB₁_eq]
    obtain ⟨KA, hKA, hKA_lim⟩ := exists_compact_seq_tendsto_measureReal hA₁_null hA₁_pos
    obtain ⟨KB, hKB, hKB_lim⟩ := exists_compact_seq_tendsto_measureReal hB₁_null hB₁_pos
    have hstep : ∀ n : ℕ,
        (t : EReal) * stdNormalQuantileEReal (γd.real (KA n)) +
          ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (γd.real (KB n)) ≤
        stdNormalQuantileEReal (γd.real C₁) := by
      intro n
      have hKAn := hKA n
      have hKBn := hKB n
      have hK_ne_A : (KA n).Nonempty := nonempty_of_measure_ne_zero (μ := γd) fun h ↦ by
        have hpos := hKAn.2.2; change 0 < γd.real (KA n) at hpos
        simp [measureReal_def, h] at hpos
      have hK_ne_B : (KB n).Nonempty := nonempty_of_measure_ne_zero (μ := γd) fun h ↦ by
        have hpos := hKBn.2.2; change 0 < γd.real (KB n) at hpos
        simp [measureReal_def, h] at hpos
      have hcpct := stdGaussian_ehrhard_compact hKAn.1 hK_ne_A hKBn.1 hK_ne_B
        (Set.Ioo_subset_Icc_self ht)
      have hmono : γd.real (t • KA n + (1 - t) • KB n) ≤ γd.real C₁ :=
        measureReal_mono ((Set.add_subset_add (Set.smul_set_mono hKAn.2.1)
          (Set.smul_set_mono hKBn.2.1)).trans hsub₁)
      exact hcpct.trans (monotone_stdNormalQuantileEReal hmono)
    have hlim_qA : Tendsto (fun n ↦ stdNormalQuantileEReal (γd.real (KA n))) atTop
        (𝓝 (stdNormalQuantileEReal (γd.real A₁))) :=
      (continuousOn_stdNormalQuantileEReal_Ioc (γd.real A₁)
        ⟨hA₁_pos, measureReal_le_one⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hKA_lim, Eventually.of_forall fun n ↦
          ⟨(hKA n).2.2, measureReal_le_one⟩⟩)
    have hlim_qB : Tendsto (fun n ↦ stdNormalQuantileEReal (γd.real (KB n))) atTop
        (𝓝 (stdNormalQuantileEReal (γd.real B₁))) :=
      (continuousOn_stdNormalQuantileEReal_Ioc (γd.real B₁)
        ⟨hB₁_pos, measureReal_le_one⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hKB_lim, Eventually.of_forall fun n ↦
          ⟨(hKB n).2.2, measureReal_le_one⟩⟩)
    have ht_ne0 : (t : EReal) ≠ 0 := by exact_mod_cast ht.1.ne'
    have h1mt_ne0 : ((1 - t : ℝ) : EReal) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht.2).ne'
    have hmul_A : Tendsto (fun n ↦ (t : EReal) * stdNormalQuantileEReal (γd.real (KA n)))
        atTop (𝓝 ((t : EReal) * stdNormalQuantileEReal (γd.real A₁))) :=
      (EReal.continuousAt_mul (p := ((t : EReal), stdNormalQuantileEReal (γd.real A₁)))
        (Or.inl ht_ne0) (Or.inl ht_ne0)
        (Or.inl (EReal.coe_ne_bot t)) (Or.inl (EReal.coe_ne_top t))).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hlim_qA)
    have hmul_B : Tendsto (fun n ↦ ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (γd.real (KB n)))
        atTop (𝓝 (((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (γd.real B₁))) :=
      (EReal.continuousAt_mul (p := (((1 - t : ℝ) : EReal), stdNormalQuantileEReal (γd.real B₁)))
        (Or.inl h1mt_ne0) (Or.inl h1mt_ne0)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hlim_qB)
    have hne_bot_A : (t : EReal) * stdNormalQuantileEReal (γd.real A₁) ≠ ⊥ := by
      rcases lt_or_eq_of_le (measureReal_le_one (μ := γd) (s := A₁)) with hlt | heq
      · rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hA₁_pos, hlt⟩, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
      · rw [heq, stdNormalQuantileEReal_one, EReal.coe_mul_top_of_pos ht.1]
        exact top_ne_bot
    have hne_bot_B : ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (γd.real B₁) ≠ ⊥ := by
      rcases lt_or_eq_of_le (measureReal_le_one (μ := γd) (s := B₁)) with hlt | heq
      · rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hB₁_pos, hlt⟩, ← EReal.coe_mul]
        exact EReal.coe_ne_bot _
      · rw [heq, stdNormalQuantileEReal_one, EReal.coe_mul_top_of_pos (sub_pos.mpr ht.2)]
        exact top_ne_bot
    have hlim_sum := (EReal.continuousAt_add
      (p := ((t : EReal) * stdNormalQuantileEReal (γd.real A₁),
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (γd.real B₁)))
      (Or.inr hne_bot_B) (Or.inl hne_bot_A)).tendsto.comp (hmul_A.prodMk_nhds hmul_B)
    exact le_of_tendsto hlim_sum (Eventually.of_forall hstep)

/-- **General Borel Ehrhard–Borell inequality for `stdGaussian E`**: on any finite-dimensional real
inner product space `E`, for nonempty null-measurable sets `A, B`, any set `C` satisfying
`t • A + (1 - t) • B ⊆ C`, and `t ∈ Set.Icc 0 1`,
`(t : EReal) * Φ⁻¹(γ(A)) + ((1 - t : ℝ) : EReal) * Φ⁻¹(γ(B)) ≤ Φ⁻¹(γ(C))`. -/
theorem stdGaussian_ehrhard_borel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A B C : Set E} (hA : NullMeasurableSet A (stdGaussian E)) (hAne : A.Nonempty)
    (hB : NullMeasurableSet B (stdGaussian E)) (hBne : B.Nonempty)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hsub : t • A + (1 - t) • B ⊆ C) :
    (t : EReal) * stdNormalQuantileEReal ((stdGaussian E).real A) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal ((stdGaussian E).real B) ≤
      stdNormalQuantileEReal ((stdGaussian E).real C) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp only [EReal.coe_zero, zero_mul, sub_zero, EReal.coe_one, one_mul, zero_add]
    have hBC : B ⊆ C := by simpa [Set.zero_smul_set hAne] using hsub
    exact monotone_stdNormalQuantileEReal (measureReal_mono hBC)
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp only [EReal.coe_one, one_mul, sub_self, EReal.coe_zero, zero_mul, add_zero]
    have hAC : A ⊆ C := by simpa [Set.zero_smul_set hBne] using hsub
    exact monotone_stdNormalQuantileEReal (measureReal_mono hAC)
  exact stdGaussian_ehrhard_borel_of_mem_Ioo hA hB ⟨ht0, ht1⟩ hsub

/-- **General Borel Ehrhard–Borell inequality for centered Gaussian measures (`t ∈ (0, 1)`)**:
for any centered Gaussian measure `μ` (`∫ x, x ∂μ = 0`, possibly degenerate) on a
finite-dimensional real inner product space `E`, `t ∈ Set.Ioo 0 1`, and `μ`-null-measurable sets
`A, B, C` with `t • A + (1 - t) • B ⊆ C`,
`(t : EReal) * Φ⁻¹(μ(A)) + ((1 - t : ℝ) : EReal) * Φ⁻¹(μ(B)) ≤ Φ⁻¹(μ(C))`. -/
theorem IsGaussian.ehrhard_borel_of_mem_Ioo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {A B C : Set E} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (hC : NullMeasurableSet C μ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hsub : t • A + (1 - t) • B ⊆ C) :
    (t : EReal) * stdNormalQuantileEReal (μ.real A) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (μ.real B) ≤
      stdNormalQuantileEReal (μ.real C) := by
  obtain ⟨T, rfl⟩ := IsGaussian.exists_stdGaussian_map μ hμ
  have hTA := map_apply_of_nullMeasurableSet T.continuous.measurable.aemeasurable hA
  have hTB := map_apply_of_nullMeasurableSet T.continuous.measurable.aemeasurable hB
  have hTC := map_apply_of_nullMeasurableSet T.continuous.measurable.aemeasurable hC
  have hpre_sub : t • (T ⁻¹' A) + (1 - t) • (T ⁻¹' B) ⊆ T ⁻¹' C := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    change T (t • a + (1 - t) • b) ∈ C
    rw [map_add, map_smul, map_smul]
    exact hsub (Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb))
  simp only [measureReal_def, hTA.2, hTB.2, hTC.2]
  exact stdGaussian_ehrhard_borel_of_mem_Ioo hTA.1 hTB.1 ht hpre_sub

/-- **General Borel Ehrhard–Borell inequality for centered Gaussian measures**: for any centered
Gaussian measure `μ` (`∫ x, x ∂μ = 0`, possibly degenerate) on a finite-dimensional real inner
product space `E`, nonempty `μ`-null-measurable sets `A, B`, `μ`-null-measurable set `C`,
`t ∈ Set.Icc 0 1`, and `t • A + (1 - t) • B ⊆ C`,
`(t : EReal) * Φ⁻¹(μ(A)) + ((1 - t : ℝ) : EReal) * Φ⁻¹(μ(B)) ≤ Φ⁻¹(μ(C))`. -/
theorem IsGaussian.ehrhard_borel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {A B C : Set E} (hA : NullMeasurableSet A μ) (hAne : A.Nonempty)
    (hB : NullMeasurableSet B μ) (hBne : B.Nonempty) (hC : NullMeasurableSet C μ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hsub : t • A + (1 - t) • B ⊆ C) :
    (t : EReal) * stdNormalQuantileEReal (μ.real A) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (μ.real B) ≤
      stdNormalQuantileEReal (μ.real C) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp only [EReal.coe_zero, zero_mul, sub_zero, EReal.coe_one, one_mul, zero_add]
    have hBC : B ⊆ C := by simpa [Set.zero_smul_set hAne] using hsub
    exact monotone_stdNormalQuantileEReal (measureReal_mono hBC)
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp only [EReal.coe_one, one_mul, sub_self, EReal.coe_zero, zero_mul, add_zero]
    have hAC : A ⊆ C := by simpa [Set.zero_smul_set hBne] using hsub
    exact monotone_stdNormalQuantileEReal (measureReal_mono hAC)
  exact IsGaussian.ehrhard_borel_of_mem_Ioo μ hμ hA hB hC ⟨ht0, ht1⟩ hsub

/-- **Ehrhard–Borell inequality for `multivariateGaussian 0 S`** (for any, possibly singular,
matrix `S : Matrix ι ι ℝ`). -/
theorem multivariateGaussian_ehrhard_borel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) {A B C : Set (EuclideanSpace ℝ ι)}
    (hA : NullMeasurableSet A (multivariateGaussian 0 S)) (hAne : A.Nonempty)
    (hB : NullMeasurableSet B (multivariateGaussian 0 S)) (hBne : B.Nonempty)
    (hC : NullMeasurableSet C (multivariateGaussian 0 S)) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hsub : t • A + (1 - t) • B ⊆ C) :
    (t : EReal) * stdNormalQuantileEReal ((multivariateGaussian 0 S).real A) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal ((multivariateGaussian 0 S).real B) ≤
      stdNormalQuantileEReal ((multivariateGaussian 0 S).real C) :=
  IsGaussian.ehrhard_borel (multivariateGaussian 0 S) integral_id_multivariateGaussian
    hA hAne hB hBne hC ht hsub

/-- **Random-vector Ehrhard–Borell inequality**: if `X : Ω → E` has a centered Gaussian law
(`∫ ω, X ω ∂P = 0`), then for nonempty measurable sets `A, B, C ⊆ E` with
`t • A + (1 - t) • B ⊆ C` and `t ∈ Set.Icc 0 1`,
`(t : EReal) * Φ⁻¹(P(X ∈ A)) + ((1 - t : ℝ) : EReal) * Φ⁻¹(P(X ∈ B)) ≤ Φ⁻¹(P(X ∈ C))`. -/
theorem HasGaussianLaw.ehrhard_borel {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : Ω → E} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {A B C : Set E}
    (hA : MeasurableSet A) (hAne : A.Nonempty)
    (hB : MeasurableSet B) (hBne : B.Nonempty) (hC : MeasurableSet C)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hsub : t • A + (1 - t) • B ⊆ C) :
    (t : EReal) * stdNormalQuantileEReal (P.real (X ⁻¹' A)) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (P.real (X ⁻¹' B)) ≤
      stdNormalQuantileEReal (P.real (X ⁻¹' C)) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap_mean : ∫ x, x ∂(P.map X) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    simpa using hmean
  simp only [measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hA,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable hB,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable hC]
  exact IsGaussian.ehrhard_borel (P.map X) hmap_mean hA.nullMeasurableSet hAne
    hB.nullMeasurableSet hBne hC.nullMeasurableSet ht hsub

end GeneralBorel

/-! ### Concavity of Gaussian quantiles under convex shifts -/

section ConvexShifts

/-- **Concavity of extended Gaussian quantiles under translations of a convex set**: for a centered
Gaussian measure `μ` on a finite-dimensional real inner product space `E`, any convex set `K ⊆ E`
whose translates `v +ᵥ K` are `μ`-null-measurable (in particular any Borel measurable convex set
`K`), any `v₁, v₂ ∈ E`, and any `t ∈ Set.Icc 0 1`,
`(t : EReal) * Φ⁻¹(μ(v₁ +ᵥ K)) + ((1 - t : ℝ) : EReal) * Φ⁻¹(μ(v₂ +ᵥ K)) ≤
  Φ⁻¹(μ((t • v₁ + (1 - t) • v₂) +ᵥ K))`. -/
theorem IsGaussian.stdNormalQuantileEReal_vadd_concave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {K : Set E} (hK_conv : Convex ℝ K) (hK_meas : ∀ v : E, NullMeasurableSet (v +ᵥ K) μ)
    (v₁ v₂ : E) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (t : EReal) * stdNormalQuantileEReal (μ.real (v₁ +ᵥ K)) +
        ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (μ.real (v₂ +ᵥ K)) ≤
      stdNormalQuantileEReal (μ.real ((t • v₁ + (1 - t) • v₂) +ᵥ K)) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · simp [EReal.coe_mul_bot_of_pos ht0]
  · have hv₁_ne : (v₁ +ᵥ K).Nonempty := hKne.vadd_set
    have hv₂_ne : (v₂ +ᵥ K).Nonempty := hKne.vadd_set
    have hsub : t • (v₁ +ᵥ K) + (1 - t) • (v₂ +ᵥ K) ⊆ (t • v₁ + (1 - t) • v₂) +ᵥ K := by
      rintro _ ⟨_, ⟨_, ⟨k₁, hk₁, rfl⟩, rfl⟩, _, ⟨_, ⟨k₂, hk₂, rfl⟩, rfl⟩, rfl⟩
      refine ⟨t • k₁ + (1 - t) • k₂, hK_conv hk₁ hk₂ ht.1 (sub_nonneg.mpr ht.2) (by ring), ?_⟩
      simp only [vadd_eq_add, smul_add]
      abel
    exact IsGaussian.ehrhard_borel μ hμ (hK_meas v₁) hv₁_ne (hK_meas v₂) hv₂_ne
      (hK_meas _) ht hsub

/-- **Real-valued concavity of Gaussian quantiles under convex shifts**: when `K ⊆ E` is Borel
measurable and convex and `μ.real (v +ᵥ K) ∈ Set.Ioo 0 1` for every `v ∈ E`, the function
`v ↦ stdNormalQuantile (μ.real (v +ᵥ K))` is `ConcaveOn ℝ Set.univ`. -/
theorem IsGaussian.stdNormalQuantile_vadd_concave {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_rng : ∀ v : E, μ.real (v +ᵥ K) ∈ Set.Ioo 0 1) :
    ConcaveOn ℝ Set.univ (fun v : E ↦ stdNormalQuantile (μ.real (v +ᵥ K))) := by
  have hvadd_null : ∀ v : E, NullMeasurableSet (v +ᵥ K) μ := fun v ↦ by
    have hpre : v +ᵥ K = (fun x ↦ x - v) ⁻¹' K := by
      ext x; simp only [mem_vadd_set, vadd_eq_add, mem_preimage]
      exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk, fun hx ↦ ⟨x - v, hx, by abel⟩⟩
    rw [hpre]
    exact (hK_meas.preimage (continuous_id.sub continuous_const).measurable).nullMeasurableSet
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hE := IsGaussian.stdNormalQuantileEReal_vadd_concave μ hμ hK_conv hvadd_null v₁ v₂
    ⟨ha, by linarith⟩
  rw [stdNormalQuantileEReal_of_mem_Ioo (hK_rng v₁),
    stdNormalQuantileEReal_of_mem_Ioo (hK_rng v₂),
    stdNormalQuantileEReal_of_mem_Ioo (hK_rng _)] at hE
  simpa only [smul_eq_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] using hE

/-- **Anderson's shift inequality recovered from Ehrhard–Borell**: for a centered Gaussian measure
`μ`, Borel measurable convex origin-symmetric set `K`, and shift `v ∈ E`,
`μ.real (v +ᵥ K) ≤ μ.real K`. -/
theorem IsGaussian.measureReal_vadd_le_of_convex_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {K : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K)
    (hK_sym : ∀ x ∈ K, -x ∈ K) (v : E) :
    μ.real (v +ᵥ K) ≤ μ.real K := by
  have hvadd_meas : ∀ w : E, MeasurableSet (w +ᵥ K) := fun w ↦ by
    have hpre : w +ᵥ K = (fun x ↦ x - w) ⁻¹' K := by
      ext x; simp only [mem_vadd_set, vadd_eq_add, mem_preimage]
      exact ⟨by rintro ⟨k, hk, rfl⟩; simpa using hk, fun hx ↦ ⟨x - w, hx, by abel⟩⟩
    rw [hpre]
    exact hK_meas.preimage (continuous_id.sub continuous_const).measurable
  have hneg_eq : μ.real ((-v) +ᵥ K) = μ.real (v +ᵥ K) := by
    have hmap_neg : μ.map Neg.neg = μ := IsGaussian.map_neg_eq_self μ hμ
    have hset : (Neg.neg ⁻¹' (v +ᵥ K) : Set E) = (-v) +ᵥ K := by
      ext x; simp only [mem_preimage, mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨k, hk, hxk⟩
        refine ⟨-k, hK_sym k hk, ?_⟩
        have hx : x = -(v + k) := by rw [← neg_neg x, ← hxk]
        rw [hx]; abel
      · rintro ⟨k, hk, rfl⟩
        exact ⟨-k, hK_sym k hk, by abel⟩
    rw [← hset, ← map_measureReal_apply measurable_neg (hvadd_meas v), hmap_neg]
  have hE := IsGaussian.stdNormalQuantileEReal_vadd_concave μ hμ hK_conv
    (fun w ↦ (hvadd_meas w).nullMeasurableSet) v (-v)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
  have hmid : (1 / 2 : ℝ) • v + (1 - 1 / 2 : ℝ) • (-v) = 0 := by module
  rw [hmid, zero_vadd, hneg_eq] at hE
  have hhalf_sum : ((1 / 2 : ℝ) : EReal) * stdNormalQuantileEReal (μ.real (v +ᵥ K)) +
      ((1 - 1 / 2 : ℝ) : EReal) * stdNormalQuantileEReal (μ.real (v +ᵥ K)) =
      stdNormalQuantileEReal (μ.real (v +ᵥ K)) := by
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12]
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := v +ᵥ K)) with h0 | hpos
    · rw [← h0, stdNormalQuantileEReal_zero,
        EReal.coe_mul_bot_of_pos (by norm_num : (0 : ℝ) < 1 / 2), EReal.bot_add]
    · rcases eq_or_lt_of_le (measureReal_le_one (μ := μ) (s := v +ᵥ K)) with h1 | hlt
      · rw [h1, stdNormalQuantileEReal_one,
          EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 1 / 2), EReal.top_add_top]
      · rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hpos, hlt⟩, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
  rw [hhalf_sum] at hE
  exact (strictMonoOn_stdNormalQuantileEReal.le_iff_le
    ⟨measureReal_nonneg, measureReal_le_one⟩ ⟨measureReal_nonneg, measureReal_le_one⟩).mp hE

end ConvexShifts

/-! ### One-dimensional witnesses and sharpness counterexamples -/

section Witnesses

/-- **Strict one-dimensional interval witness**: for `A = Set.Icc (-3 : ℝ) (-1)` and
`B = Set.Icc (1 : ℝ) 3` at `t = 1 / 2`, `(1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = Set.Icc (-1 : ℝ) 1`
and Ehrhard–Borell holds with strict inequality under `stdGaussian ℝ`. -/
private theorem stdGaussian_ehrhard_strict_witness :
    let A : Set ℝ := Set.Icc (-3 : ℝ) (-1)
    let B : Set ℝ := Set.Icc (1 : ℝ) 3
    (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = Set.Icc (-1 : ℝ) 1 ∧
      ((1 / 2 : ℝ) : EReal) * stdNormalQuantileEReal ((stdGaussian ℝ).real A) +
          ((1 / 2 : ℝ) : EReal) * stdNormalQuantileEReal ((stdGaussian ℝ).real B) <
        stdNormalQuantileEReal ((stdGaussian ℝ).real ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B)) := by
  intro A B
  have hsum_eq : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [A, B, Set.mem_add, Set.mem_smul_set, smul_eq_mul, Set.mem_Icc]
    constructor
    · rintro ⟨_, ⟨a, ⟨ha1, ha2⟩, rfl⟩, _, ⟨b, ⟨hb1, hb2⟩, rfl⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨(1 / 2) * (x - 2), ⟨x - 2, ⟨by linarith, by linarith⟩, rfl⟩,
        (1 / 2) * (x + 2), ⟨x + 2, ⟨by linarith, by linarith⟩, rfl⟩, by ring⟩
  refine ⟨hsum_eq, ?_⟩
  rw [hsum_eq, stdGaussian_real_eq_gaussianReal]
  have hAB_sym : (gaussianReal 0 1).real A = (gaussianReal 0 1).real B := by
    have hmap_neg : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 :=
      IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp [integral_id_gaussianReal])
    have hpre : Neg.neg ⁻¹' B = A := by
      ext x; simp only [A, B, mem_preimage, mem_Icc]
      exact ⟨fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨_h1, _h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Icc, hmap_neg]
  obtain ⟨_, _, _, hlt_meas⟩ := anderson_not_symmetric_witness
  have hshift : (-2 : ℝ) +ᵥ B = Set.Icc (-1 : ℝ) 1 := by
    ext x; simp only [B, mem_vadd_set, vadd_eq_add, mem_Icc]
    exact ⟨by rintro ⟨y, ⟨_h1, _h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩,
      fun ⟨_h1, _h2⟩ ↦ ⟨x + 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [hshift] at hlt_meas
  have hlt_real : (gaussianReal 0 1).real B < (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) :=
    ENNReal.toReal_strict_mono (measure_ne_top _ _) hlt_meas
  have hB_pos : 0 < (gaussianReal 0 1).real B :=
    TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (EReal.coe_lt_coe_iff.2 (by norm_num : (1 : ℝ) < 3))
      (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self)
  have hmid_lt1 : (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) < 1 := by
    have hpos_compl : 0 < (gaussianReal 0 1).real (Set.Ioi 1) :=
      TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (EReal.coe_lt_coe_iff.2 (by norm_num : (1 : ℝ) < 2))
        (by rw [EReal.preimage_coe_Ioo]; exact fun x hx ↦ hx.1)
    have hsub : Disjoint (Set.Icc (-1 : ℝ) 1) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
    have hle : (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) +
        (gaussianReal 0 1).real (Set.Ioi 1) ≤ 1 := by
      rw [← measureReal_union hsub measurableSet_Ioi]
      exact measureReal_le_one
    linarith
  have hB_mem : (gaussianReal 0 1).real B ∈ Set.Ioo 0 1 := ⟨hB_pos, hlt_real.trans hmid_lt1⟩
  have hmid_mem : (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) ∈ Set.Ioo 0 1 :=
    ⟨hB_pos.trans hlt_real, hmid_lt1⟩
  rw [hAB_sym, stdNormalQuantileEReal_of_mem_Ioo hB_mem,
    stdNormalQuantileEReal_of_mem_Ioo hmid_mem, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  have hq_lt := strictMonoOn_stdNormalQuantile hB_mem hmid_mem hlt_real
  linarith

/-- **Half-line equality saturation**: for any `a, b : ℝ` and `t ∈ Set.Icc 0 1`, the half-lines
`Set.Iic a` and `Set.Iic b` achieve exact equality in the Ehrhard–Borell inequality under
`stdGaussian ℝ`. -/
theorem stdGaussian_ehrhard_halfLine_eq (a b : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t • Set.Iic a + (1 - t) • Set.Iic b = Set.Iic (t * a + (1 - t) * b) ∧
      (t : EReal) * stdNormalQuantileEReal ((stdGaussian ℝ).real (Set.Iic a)) +
          ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal ((stdGaussian ℝ).real (Set.Iic b)) =
        stdNormalQuantileEReal
          ((stdGaussian ℝ).real (t • Set.Iic a + (1 - t) • Set.Iic b)) := by
  have hset : t • Set.Iic a + (1 - t) • Set.Iic b = Set.Iic (t * a + (1 - t) * b) := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [Set.zero_smul_set (Set.nonempty_Iic (a := a))]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [Set.zero_smul_set (Set.nonempty_Iic (a := b))]
    ext x
    simp only [Set.mem_add, Set.mem_smul_set, smul_eq_mul, Set.mem_Iic]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      nlinarith [sub_pos.mpr ht1]
    · intro hx
      let c : ℝ := t * a + (1 - t) * b - x
      have _hc : 0 ≤ c := sub_nonneg.mpr hx
      exact ⟨t * (a - c), ⟨a - c, by linarith, rfl⟩,
        (1 - t) * (b - c), ⟨b - c, by linarith, rfl⟩, by dsimp [c]; ring⟩
  refine ⟨hset, ?_⟩
  rw [hset, stdGaussian_real_eq_gaussianReal, ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real,
    stdNormalQuantileEReal_cdf_gaussianReal, stdNormalQuantileEReal_cdf_gaussianReal,
    stdNormalQuantileEReal_cdf_gaussianReal, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]

/-- **Failure of Ehrhard–Borell for the uniform distribution on `[0, 1]`**: under
`ν = volume.restrict (Set.Icc (0 : ℝ) 1)`, the compact intervals `A = Set.Icc 0 (1 / 2)` and
`B = Set.Icc 0 (3 / 4)` at `t = 1 / 2` strictly reverse the Ehrhard–Borell inequality. -/
private theorem not_ehrhard_uniform_witness :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let A : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
    let B : Set ℝ := Set.Icc (0 : ℝ) (3 / 4)
    IsProbabilityMeasure ν ∧
      (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = Set.Icc (0 : ℝ) (5 / 8) ∧
      stdNormalQuantileEReal (ν.real ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B)) <
        ((1 / 2 : ℝ) : EReal) * stdNormalQuantileEReal (ν.real A) +
          ((1 / 2 : ℝ) : EReal) * stdNormalQuantileEReal (ν.real B) := by
  intro ν A B
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Real.volume_Icc]
  have hsum_eq : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = Set.Icc (0 : ℝ) (5 / 8) := by
    ext x
    simp only [A, B, Set.mem_add, Set.mem_smul_set, smul_eq_mul, Set.mem_Icc]
    constructor
    · rintro ⟨_, ⟨a, ⟨ha1, ha2⟩, rfl⟩, _, ⟨b, ⟨hb1, hb2⟩, rfl⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨(1 / 2) * ((4 / 5) * x), ⟨(4 / 5) * x, ⟨by linarith, by linarith⟩, rfl⟩,
        (1 / 2) * ((6 / 5) * x), ⟨(6 / 5) * x, ⟨by linarith, by linarith⟩, rfl⟩, by ring⟩
  have hν_Icc : ∀ r ∈ Set.Icc (0 : ℝ) 1, ν.real (Set.Icc 0 r) = r := fun r hr ↦ by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Icc,
      Set.Icc_inter_Icc, max_self, min_eq_left hr.2, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hr.1]
  have hνA : ν.real A = 1 / 2 := hν_Icc (1 / 2) ⟨by norm_num, by norm_num⟩
  have hνB : ν.real B = 3 / 4 := hν_Icc (3 / 4) ⟨by norm_num, by norm_num⟩
  have hνK : ν.real (Set.Icc (0 : ℝ) (5 / 8)) = 5 / 8 := hν_Icc (5 / 8) ⟨by norm_num, by norm_num⟩
  refine ⟨hprob, hsum_eq, ?_⟩
  rw [hsum_eq, hνA, hνB, hνK,
    stdNormalQuantileEReal_of_mem_Ioo ⟨by norm_num, by norm_num⟩,
    stdNormalQuantileEReal_of_mem_Ioo ⟨by norm_num, by norm_num⟩,
    stdNormalQuantileEReal_of_mem_Ioo ⟨by norm_num, by norm_num⟩,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  have hsc : StrictConvexOn ℝ (Set.Icc (1 / 2 : ℝ) (3 / 4)) stdNormalQuantile := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (continuousOn_stdNormalQuantile_Ioo.mono
        (Icc_subset_Ioo (by norm_num) (by norm_num))) fun p hp ↦ ?_
    rw [interior_Icc] at hp
    have hp_ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hd1 : deriv stdNormalQuantile =ᶠ[𝓝 p]
        fun q ↦ (gaussianPDFReal 0 1 (stdNormalQuantile q))⁻¹ := by
      filter_upwards [Ioo_mem_nhds hp_ioo.1 hp_ioo.2] with q hq
      exact (hasDerivAt_stdNormalQuantile hq).deriv
    have hd2 : deriv (deriv stdNormalQuantile) p =
        stdNormalQuantile p / gaussianPDFReal 0 1 (stdNormalQuantile p) ^ 2 :=
      ((hasDerivAt_inv_gaussianPDFReal_stdNormalQuantile hp_ioo).congr_of_eventuallyEq hd1).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, hd2]
    have hq_pos : 0 < stdNormalQuantile p := by
      rw [← stdNormalQuantile_one_half]
      exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ hp_ioo hp.1
    have hφ_pos : 0 < gaussianPDFReal 0 1 (stdNormalQuantile p) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    positivity
  have hmem1 : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := left_mem_Icc.2 (by norm_num)
  have hmem2 : (3 / 4 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) := right_mem_Icc.2 (by norm_num)
  have hjensen := hsc.2 hmem1 hmem2 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simpa only [smul_eq_mul, show (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * (3 / 4) = 5 / 8 by norm_num]
    using hjensen

private lemma exists_gt_one_counterexample {t : ℝ} (ht : 1 < t) :
    ∃ A B : Set ℝ, IsCompact A ∧ A.Nonempty ∧ IsCompact B ∧ B.Nonempty ∧
      stdNormalQuantileEReal ((stdGaussian ℝ).real (t • A + (1 - t) • B)) <
        (t : EReal) * stdNormalQuantileEReal ((stdGaussian ℝ).real A) +
          ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal ((stdGaussian ℝ).real B) := by
  let b : ℝ := 2 * t / (t - 1) + 1
  have ht_sub : 0 < t - 1 := sub_pos.mpr ht
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let A : Set ℝ := Set.Icc (-2 : ℝ) 2
  let B : Set ℝ := Set.Icc b (b + 1)
  refine ⟨A, B, isCompact_Icc, ⟨0, by simp [A]⟩, isCompact_Icc, ⟨b, by simp [B]⟩, ?_⟩
  rw [stdGaussian_real_eq_gaussianReal]
  let γ := gaussianReal 0 1
  have hvar : Var[id; γ] = 1 := by simp [γ, variance_id_gaussianReal]
  have hmean : γ[id] = 0 := by simp [γ, integral_id_gaussianReal]
  have hcheb : γ {x : ℝ | 2 ≤ |x - γ[id]|} ≤ ENNReal.ofReal (Var[id; γ] / 2 ^ 2) :=
    meas_ge_le_variance_div_sq (memLp_id_gaussianReal 2) two_pos
  simp only [hmean, sub_zero, hvar] at hcheb
  have hcompl_sub : Aᶜ ⊆ {x : ℝ | 2 ≤ |x|} := by
    intro x hx
    simp only [A, mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    simp only [mem_ofPred_eq]
    rcases hx with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hcompl_le : γ.real Aᶜ ≤ 1 / 4 := by
    have h1 : γ Aᶜ ≤ ENNReal.ofReal (1 / 4) :=
      (measure_mono hcompl_sub).trans (by norm_num at hcheb; exact hcheb)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal (by norm_num), ← measureReal_def] at h2
  have hA_gt_half : 1 / 2 < γ.real A := by
    have hsum : γ.real A + γ.real Aᶜ = 1 := by
      rw [measureReal_add_measureReal_compl measurableSet_Icc]; simp [γ]
    linarith
  have hA_lt1 : γ.real A < 1 := by
    have hpos : 0 < γ.real (Set.Ioi 2) :=
      TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (EReal.coe_lt_coe_iff.2 (by norm_num : (2 : ℝ) < 3))
        (by rw [EReal.preimage_coe_Ioo]; exact fun x hx ↦ hx.1)
    have hdisj : Disjoint A (Set.Ioi 2) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2
    have hle : γ.real A + γ.real (Set.Ioi 2) ≤ 1 := by
      rw [← measureReal_union hdisj measurableSet_Ioi]; exact measureReal_le_one
    linarith
  have hB_pos : 0 < γ.real B :=
    TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (EReal.coe_lt_coe_iff.2 (by linarith : b < b + 1))
      (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self)
  have hB_lt_half : γ.real B < 1 / 2 := by
    have hpos_gap : 0 < γ.real (Set.Ioo 0 b) :=
      TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (EReal.coe_lt_coe_iff.2 hb_pos) (by rw [EReal.preimage_coe_Ioo])
    have hdisj : Disjoint (Set.Ioo 0 b) B :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_le.mpr hx1.2 hx2.1
    have hunion_sub : Set.Ioo 0 b ∪ B ⊆ Set.Ioi 0 := by
      rintro x (hx | hx)
      · exact hx.1
      · exact hb_pos.trans_le hx.1
    have hle : γ.real (Set.Ioo 0 b) + γ.real B ≤ 1 / 2 := by
      rw [← measureReal_union hdisj measurableSet_Icc]
      refine (measureReal_mono hunion_sub).trans ?_
      have : γ.real (Set.Ioi 0) = 1 / 2 := by
        rw [← gaussianQ_eq_measureReal_Ioi, gaussianQ_zero]
      linarith
    linarith
  let K : Set ℝ := t • A + (1 - t) • B
  have hK_sub : K ⊆ Set.Iic (-(t - 1)) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    simp only [smul_eq_mul, mem_Iic]
    have hx2 : x ≤ 2 := hx.2
    have hyb : b ≤ y := hy.1
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have h1mt_neg : 1 - t < 0 := by linarith
    have h1 : t * x ≤ t * 2 := mul_le_mul_of_nonneg_left hx2 ht_pos.le
    have h2 : (1 - t) * y ≤ (1 - t) * b := mul_le_mul_of_nonpos_left hyb h1mt_neg.le
    have h3 : t * 2 + (1 - t) * b = -(t - 1) := by
      dsimp [b]
      have hne : t - 1 ≠ 0 := ht_sub.ne'
      field_simp [hne]
      ring
    linarith
  have hK_lt_half : γ.real K < 1 / 2 := by
    refine (measureReal_mono hK_sub).trans_lt ?_
    rw [← cdf_eq_real, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith)
  have hqA_pos : 0 < stdNormalQuantile (γ.real A) := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩
      ⟨by linarith, hA_lt1⟩ hA_gt_half
  have hqB_neg : stdNormalQuantile (γ.real B) < 0 := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨hB_pos, by linarith⟩
      ⟨by norm_num, by norm_num⟩ hB_lt_half
  have hrhs_pos : (0 : EReal) < (t : EReal) * stdNormalQuantileEReal (γ.real A) +
      ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal (γ.real B) := by
    rw [stdNormalQuantileEReal_of_mem_Ioo ⟨by linarith, hA_lt1⟩,
      stdNormalQuantileEReal_of_mem_Ioo ⟨hB_pos, by linarith⟩,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_pos]
    have _ht_pos : 0 < t := zero_lt_one.trans ht
    have _h1mt_neg : 1 - t < 0 := by linarith
    nlinarith
  have hlhs_neg : stdNormalQuantileEReal (γ.real K) < (0 : EReal) := by
    have hhalf_zero : stdNormalQuantileEReal (1 / 2) = 0 := by
      rw [stdNormalQuantileEReal_of_mem_Ioo ⟨by norm_num, by norm_num⟩,
        stdNormalQuantile_one_half, EReal.coe_zero]
    rw [← hhalf_zero]
    exact strictMonoOn_stdNormalQuantileEReal
      ⟨measureReal_nonneg, hK_lt_half.le.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ hK_lt_half
  exact hlhs_neg.trans hrhs_pos

/-- **Failure of Ehrhard–Borell outside `[0, 1]`**: for every `t ∉ Set.Icc 0 1`, there exist
nonempty compact sets `A, B ⊆ ℝ` strictly violating the Ehrhard–Borell inequality at weight `t`
under `stdGaussian ℝ`. -/
theorem not_ehrhard_of_not_mem_Icc {t : ℝ} (ht : t ∉ Set.Icc 0 1) :
    ∃ A B : Set ℝ, IsCompact A ∧ A.Nonempty ∧ IsCompact B ∧ B.Nonempty ∧
      stdNormalQuantileEReal ((stdGaussian ℝ).real (t • A + (1 - t) • B)) <
        (t : EReal) * stdNormalQuantileEReal ((stdGaussian ℝ).real A) +
          ((1 - t : ℝ) : EReal) * stdNormalQuantileEReal ((stdGaussian ℝ).real B) := by
  have ht_or : t < 0 ∨ 1 < t := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    exact ht
  rcases ht_or with ht_neg | ht_gt1
  · obtain ⟨B, A, hB, hBne, hA, hAne, hlt⟩ :=
      exists_gt_one_counterexample (by linarith : 1 < 1 - t)
    refine ⟨A, B, hA, hAne, hB, hBne, ?_⟩
    have h1 : 1 - (1 - t) = t := by ring
    rw [h1, add_comm ((1 - t) • B), add_comm (((1 - t : ℝ) : EReal) * _)] at hlt
    exact hlt
  · exact exists_gt_one_counterexample ht_gt1

end Witnesses

end PaperLib.ProbabilityTheory
