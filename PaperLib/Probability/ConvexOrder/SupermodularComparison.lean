module

public import PaperLib.Probability.ConvexOrder.Supermodular
public import PaperLib.Probability.Coupling.ProductRearrangement

/-!
# General-`ℝ²` Supermodular Expectation Comparison and Monotone Pushforwards

This module extends the Müller–Scarsini bivariate supermodular expectation comparison from
compactly supported measures on `[0, 1]²` to general probability measures on `ℝ²` via monotone
quantile clamping and dominated convergence.

## Main declarations

* `ProbabilityTheory.IsSupermodular2D.comp_monotone`,
  `ProbabilityTheory.isSupermodular2D_neg_comp_sub_of_convexOn`,
  `ProbabilityTheory.isSupermodular2D_neg_abs_sub_rpow`,
  `ProbabilityTheory.isSupermodular2D_copula_cdf`,
  `ProbabilityTheory.IsSupermodular2D.sub_slices`: closure and canonical examples of bivariate
  supermodularity.
* `ProbabilityTheory.fst_map_prodMap_eq`, `ProbabilityTheory.snd_map_prodMap_eq`,
  `ProbabilityTheory.jointCdf_map_prodMap_le`: marginal identities and preservation of pointwise
  joint CDF dominance under monotone product pushforwards.
* `ProbabilityTheory.integral_le_of_jointCdf_le_of_bounded`,
  `ProbabilityTheory.integral_le_of_jointCdf_le`: general-`ℝ²` expectation comparison for
  continuous supermodular integrands (bounded and slice-integrable unbounded cases).
* `ProbabilityTheory.integral_mul_le_of_monotone_of_jointCdf_le`,
  `ProbabilityTheory.integral_mul_le_of_antitone_of_jointCdf_le`,
  `ProbabilityTheory.integral_copula_cdfUnit_le_of_jointCdf_le`: comparison results for possibly
  discontinuous monotone/antitone `L²` products and copula evaluations at atomic marginals.
* `ProbabilityTheory.strict_supermodular_comparison_twoPointMeasure`: strict supermodular
  comparison across the antithetic, independent, and comonotone couplings on
  `twoPointMeasure 0 1`.

## References

* Roberto Vila, Eduardo Nakano, Chang C. Y. Dorea, *Unified formulas for conditional quantities
  and transportation functionals*, arXiv:2606.06346 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Supermodularity Closure and Monotone Pushforwards -/

section SupermodularClosure

/-- Composing a supermodular bivariate function in both arguments with monotone maps preserves
supermodularity. -/
theorem IsSupermodular2D.comp_monotone {f : ℝ → ℝ → ℝ} (hf : IsSupermodular2D f)
    {φ ψ : ℝ → ℝ} (hφ : Monotone φ) (hψ : Monotone ψ) :
    IsSupermodular2D (fun x y ↦ f (φ x) (ψ y)) := by
  rw [isSupermodular2D_iff]
  intro _ _ _ _ hx hy
  exact (isSupermodular2D_iff.mp hf) (hφ hx) (hψ hy)

/-- For any convex function `φ : ℝ → ℝ`, the bivariate difference cost `(x, y) ↦ -φ (x - y)` is
supermodular. -/
theorem isSupermodular2D_neg_comp_sub_of_convexOn {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    IsSupermodular2D (fun x y ↦ -φ (x - y)) := by
  rw [isSupermodular2D_iff]
  intro x₁ x₂ y₁ y₂ hx hy
  set a : ℝ := x₁ - y₂
  set b : ℝ := x₂ - y₁
  set c : ℝ := x₁ - y₁
  set d : ℝ := x₂ - y₂
  have hac : a ≤ c := sub_le_sub_left hy x₁
  have hcb : c ≤ b := sub_le_sub_right hx y₁
  rcases eq_or_lt_of_le (hac.trans hcb) with heq | hlt
  · have hxc : x₁ = x₂ := by linarith
    have hyc : y₁ = y₂ := by linarith
    simp [a, b, c, d, hxc, hyc]
  · set t : ℝ := (c - a) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hac) hba.le
    have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hcb a)
    have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hc_eq : (1 - t) * a + t * b = c := by
      calc (1 - t) * a + t * b = a + t * (b - a) := by ring
        _ = a + (c - a) := by dsimp [t]; rw [div_mul_cancel₀ _ hba.ne']
        _ = c := by ring
    have hd_eq : t * a + (1 - t) * b = d := by
      calc t * a + (1 - t) * b = b - t * (b - a) := by ring
        _ = b - (c - a) := by dsimp [t]; rw [div_mul_cancel₀ _ hba.ne']
        _ = d := by dsimp [a, b, c, d]; ring
    have h1 := hφ.2 (Set.mem_univ a) (Set.mem_univ b) ht1' ht0 (by ring)
    have h2 := hφ.2 (Set.mem_univ a) (Set.mem_univ b) ht0 ht1' (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [hc_eq] at h1
    rw [hd_eq] at h2
    linarith

/-- For every `1 ≤ r`, the negative power distance `(x, y) ↦ -(|x - y| ^ r)` is supermodular. -/
theorem isSupermodular2D_neg_abs_sub_rpow {r : ℝ} (hr : 1 ≤ r) :
    IsSupermodular2D (fun x y : ℝ ↦ -(|x - y| ^ r)) := by
  refine isSupermodular2D_neg_comp_sub_of_convexOn (φ := fun t : ℝ ↦ |t| ^ r)
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : |a • x + b • y| ≤ a * |x| + b * |y| := by
    calc |a • x + b • y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmono := Real.rpow_le_rpow (abs_nonneg _) htri (by linarith : 0 ≤ r)
  have hconv := (convexOn_rpow hr).2 (Set.mem_Ici.mpr (abs_nonneg x))
    (Set.mem_Ici.mpr (abs_nonneg y)) ha hb hab
  simpa only [smul_eq_mul] using hmono.trans hconv

/-- The clamped `ℝ × ℝ` extension `C.cdf` of any bivariate copula `C` is supermodular. -/
theorem isSupermodular2D_copula_cdf (C : Copula) : IsSupermodular2D C.cdf := by
  rw [isSupermodular2D_iff]
  intro x₁ x₂ y₁ y₂ hx hy
  have hrect := C.rectVol_nonneg (Set.monotone_projIcc zero_le_one hx)
    (Set.monotone_projIcc zero_le_one hy)
  rw [Copula.rectVol_def, ← C.cdf_def, ← C.cdf_def, ← C.cdf_def, ← C.cdf_def] at hrect
  linarith

/-- Adding or subtracting unary slice functions preserves bivariate supermodularity. -/
theorem IsSupermodular2D.sub_slices {f : ℝ → ℝ → ℝ} (hf : IsSupermodular2D f) (x₀ y₀ : ℝ) :
    IsSupermodular2D (fun x y ↦ f x y - f x y₀ - f x₀ y + f x₀ y₀) := by
  rw [isSupermodular2D_iff]
  intro _ _ _ _ hx hy
  linarith [(isSupermodular2D_iff.mp hf) hx hy]

/-- First marginal of `π.map (Prod.map φ ψ)` equals `π.fst.map φ`. -/
theorem fst_map_prodMap_eq (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).fst = π.fst.map φ := by
  rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hφ.prodMap hψ),
    Measure.map_map hφ measurable_fst]; rfl

/-- Second marginal of `π.map (Prod.map φ ψ)` equals `π.snd.map ψ`. -/
theorem snd_map_prodMap_eq (π : Measure (ℝ × ℝ)) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) :
    (π.map (Prod.map φ ψ)).snd = π.snd.map ψ := by
  rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hφ.prodMap hψ),
    Measure.map_map hψ measurable_snd]; rfl

private lemma exists_seq_Iic_of_lowerSet {S : Set ℝ} (hS_ne : S.Nonempty)
    (hS_lower : ∀ ⦃u v : ℝ⦄, u ≤ v → v ∈ S → u ∈ S) :
    ∃ a : ℕ → ℝ, Monotone a ∧ S = ⋃ n : ℕ, Set.Iic (a n) := by
  classical
  by_cases hbdd : BddAbove S
  · by_cases hmem : sSup S ∈ S
    · refine ⟨fun _ ↦ sSup S, monotone_const, ?_⟩
      ext u; simp only [mem_iUnion, mem_Iic, exists_const]
      exact ⟨fun hu ↦ le_csSup hbdd hu, fun hu ↦ hS_lower hu hmem⟩
    · refine ⟨fun n ↦ sSup S - 1 / ((n : ℝ) + 1), fun m n hmn ↦ ?_, ?_⟩
      · have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
      · ext u; simp only [mem_iUnion, mem_Iic]
        refine ⟨fun hu ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
        · have hlt : u < sSup S := lt_of_le_of_ne (le_csSup hbdd hu) (fun h ↦ hmem (h ▸ hu))
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          exact ⟨n, by linarith⟩
        · obtain ⟨w, hwS, hlw⟩ := exists_lt_of_lt_csSup hS_ne
            (sub_lt_self (sSup S) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
          exact hS_lower (hn.trans hlw.le) hwS
  · refine ⟨fun n ↦ (n : ℝ), Nat.mono_cast, ?_⟩
    ext u; simp only [mem_iUnion, mem_Iic]
    refine ⟨fun _ ↦ exists_nat_ge u, fun ⟨n, hn⟩ ↦ ?_⟩
    obtain ⟨w, hwS, hnw⟩ := not_bddAbove_iff.mp hbdd n
    exact hS_lower (hn.trans hnw.le) hwS

/-- Pushing forward two finite measures on `ℝ × ℝ` along monotone maps `(φ, ψ)` preserves the
pointwise bivariate CDF ordering `jointCdf π₁ ≤ jointCdf π₂`. -/
theorem jointCdf_map_prodMap_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsFiniteMeasure π₁] [IsFiniteMeasure π₂]
    {φ ψ : ℝ → ℝ} (hφ : Monotone φ) (hψ : Monotone ψ)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y) (x y : ℝ) :
    jointCdf (π₁.map (Prod.map φ ψ)) x y ≤ jointCdf (π₂.map (Prod.map φ ψ)) x y := by
  have hmap : Measurable (Prod.map φ ψ) := hφ.measurable.prodMap hψ.measurable
  rw [jointCdf_def, jointCdf_def,
    map_measureReal_apply hmap (measurableSet_Iic.prod measurableSet_Iic),
    map_measureReal_apply hmap (measurableSet_Iic.prod measurableSet_Iic)]
  change π₁.real ((φ ⁻¹' Set.Iic x) ×ˢ (ψ ⁻¹' Set.Iic y)) ≤
    π₂.real ((φ ⁻¹' Set.Iic x) ×ˢ (ψ ⁻¹' Set.Iic y))
  set S : Set ℝ := φ ⁻¹' Set.Iic x
  set T : Set ℝ := ψ ⁻¹' Set.Iic y
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne; · simp [hS_empty]
  rcases T.eq_empty_or_nonempty with hT_empty | hT_ne; · simp [hT_empty]
  obtain ⟨a, ha_mono, ha_eq⟩ := exists_seq_Iic_of_lowerSet hS_ne fun _ _ huv hv ↦ (hφ huv).trans hv
  obtain ⟨b, hb_mono, hb_eq⟩ := exists_seq_Iic_of_lowerSet hT_ne fun _ _ huv hv ↦ (hψ huv).trans hv
  let E : ℕ → Set (ℝ × ℝ) := fun n ↦ Set.Iic (a n) ×ˢ Set.Iic (b n)
  have hE_mono : Monotone E := fun _ _ hmn ↦
    Set.prod_mono (Iic_subset_Iic.mpr (ha_mono hmn)) (Iic_subset_Iic.mpr (hb_mono hmn))
  have hE_union : (⋃ n : ℕ, E n) = S ×ˢ T := by
    ext ⟨u, v⟩; simp only [mem_iUnion, E, mem_prod, mem_Iic]
    refine ⟨fun ⟨n, hu, hv⟩ ↦ ⟨ha_eq ▸ mem_iUnion.mpr ⟨n, hu⟩, hb_eq ▸ mem_iUnion.mpr ⟨n, hv⟩⟩,
      fun ⟨hu, hv⟩ ↦ ?_⟩
    rw [ha_eq, mem_iUnion] at hu; rw [hb_eq, mem_iUnion] at hv
    obtain ⟨m, hm⟩ := hu; obtain ⟨n, hn⟩ := hv
    exact ⟨max m n, hm.trans (ha_mono (le_max_left m n)), hn.trans (hb_mono (le_max_right m n))⟩
  have hlim (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
      Tendsto (fun n ↦ jointCdf π (a n) (b n)) atTop (𝓝 (π.real (S ×ˢ T))) := by
    have ht := tendsto_measure_iUnion_atTop (μ := π) hE_mono; rw [hE_union] at ht
    simpa only [Function.comp_def, jointCdf_def, measureReal_def, E] using
      (ENNReal.tendsto_toReal (measure_ne_top π (S ×ˢ T))).comp ht
  exact le_of_tendsto_of_tendsto (hlim π₁) (hlim π₂) (Eventually.of_forall fun n ↦ hcdf (a n) (b n))

end SupermodularClosure

/-! ### 2. General-`ℝ²` Supermodular Expectation Comparison -/

section GeneralComparison

private def clampBounds (M x : ℝ) : ℝ := max (-M) (min M x)

private def clampUnit (M x : ℝ) : ℝ := (clampBounds M x + M) / (2 * M)

private def expandUnit (M u : ℝ) : ℝ := 2 * M * u - M

private lemma clampBounds_mem_Icc {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    clampBounds M x ∈ Set.Icc (-M) M :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampUnit_mem_Icc {M : ℝ} (hM : 0 < M) (x : ℝ) :
    clampUnit M x ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := clampBounds_mem_Icc hM.le x
  refine ⟨div_nonneg (by linarith [hb.1]) (by linarith), ?_⟩
  rw [clampUnit, div_le_one (by linarith)]; linarith [hb.2]

private lemma monotone_clampBounds (M : ℝ) : Monotone (clampBounds M) := fun _ _ hxy ↦
  max_le_max_left _ (min_le_min_left _ hxy)

private lemma continuous_clampBounds (M : ℝ) : Continuous (clampBounds M) := by
  change Continuous fun x ↦ max (-M) (min M x); fun_prop

private lemma monotone_clampUnit {M : ℝ} (hM : 0 < M) : Monotone (clampUnit M) := fun _ _ hxy ↦ by
  dsimp [clampUnit]; gcongr; exact monotone_clampBounds M hxy

private lemma expandUnit_clampUnit {M : ℝ} (hM : 0 < M) (x : ℝ) :
    expandUnit M (clampUnit M x) = clampBounds M x := by
  dsimp [expandUnit, clampUnit]; field_simp [hM.ne']; ring

private lemma clampBounds_eq_self {M x : ℝ} (hx : |x| ≤ M) : clampBounds M x = x := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  rw [clampBounds, min_eq_right hhi, max_eq_right hlo]

/-- **General-`ℝ²` bounded supermodular expectation comparison**: if two probability measures
`π₁, π₂` on `ℝ × ℝ` have equal marginals and satisfy `jointCdf π₁ x y ≤ jointCdf π₂ x y` for all
`x, y : ℝ`, then `∫ p, f p.1 p.2 ∂π₁ ≤ ∫ p, f p.1 p.2 ∂π₂` for every bounded continuous
supermodular function `f : ℝ → ℝ → ℝ`. -/
theorem integral_le_of_jointCdf_le_of_bounded {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hfsm : IsSupermodular2D f)
    (hbound : ∃ C : ℝ, ∀ x y, |f x y| ≤ C) :
    (∫ p, f p.1 p.2 ∂π₁) ≤ ∫ p, f p.1 p.2 ∂π₂ := by
  obtain ⟨C, hC⟩ := hbound
  have hclamp (M : ℝ) (hM : 0 < M) :
      (∫ p, f (clampBounds M p.1) (clampBounds M p.2) ∂π₁) ≤
        ∫ p, f (clampBounds M p.1) (clampBounds M p.2) ∂π₂ := by
    let τ : ℝ → ℝ := clampUnit M
    have hτ_mono : Monotone τ := monotone_clampUnit hM
    have hτ_meas : Measurable τ := hτ_mono.measurable
    let ρ₁ : Measure (ℝ × ℝ) := π₁.map (Prod.map τ τ)
    let ρ₂ : Measure (ℝ × ℝ) := π₂.map (Prod.map τ τ)
    have hρ_supp (π : Measure (ℝ × ℝ)) :
        ∀ᵐ q ∂(π.map (Prod.map τ τ)), q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_iff (hτ_meas.prodMap hτ_meas).aemeasurable
        (measurableSet_Icc.prod measurableSet_Icc)).mpr
        (ae_of_all π fun p ↦ ⟨clampUnit_mem_Icc hM p.1, clampUnit_mem_Icc hM p.2⟩)
    have hρ_fst : ρ₁.fst = ρ₂.fst := by
      rw [fst_map_prodMap_eq π₁ hτ_meas hτ_meas, fst_map_prodMap_eq π₂ hτ_meas hτ_meas, hfst]
    have hρ_snd : ρ₁.snd = ρ₂.snd := by
      rw [snd_map_prodMap_eq π₁ hτ_meas hτ_meas, snd_map_prodMap_eq π₂ hτ_meas hτ_meas, hsnd]
    have hρ_sm : SupermodularOrder ρ₁ ρ₂ :=
      (supermodularOrder_iff_jointCdf_le (hρ_supp π₁) (hρ_supp π₂) hρ_fst hρ_snd).mpr
        (jointCdf_map_prodMap_le hτ_mono hτ_mono hcdf)
    let fM : ℝ → ℝ → ℝ := fun u v ↦ f (expandUnit M u) (expandUnit M v)
    have hexp_cont : Continuous (expandUnit M) := by
      change Continuous fun u ↦ 2 * M * u - M; fun_prop
    have hfM_cont : Continuous (Function.uncurry fM) := hfc.comp (hexp_cont.prodMap hexp_cont)
    have hfM_sm : IsSupermodular2D fM :=
      hfsm.comp_monotone (fun _ _ h ↦ by dsimp [expandUnit]; nlinarith)
        (fun _ _ h ↦ by dsimp [expandUnit]; nlinarith)
    have hfM_int (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] :
        Integrable (Function.uncurry fM) ρ :=
      Integrable.of_bound hfM_cont.aestronglyMeasurable C (ae_of_all ρ fun q ↦ by
        simpa [fM, Function.uncurry, Real.norm_eq_abs] using
          hC (expandUnit M q.1) (expandUnit M q.2))
    have hle := (supermodularOrder_iff.mp hρ_sm) fM hfM_cont hfM_sm (hfM_int ρ₁) (hfM_int ρ₂)
    have hint_eq (π : Measure (ℝ × ℝ)) :
        (∫ q, fM q.1 q.2 ∂(π.map (Prod.map τ τ))) =
          ∫ p, f (clampBounds M p.1) (clampBounds M p.2) ∂π := by
      change (∫ q, Function.uncurry fM q ∂(π.map (Prod.map τ τ))) = _
      rw [integral_map (hτ_meas.prodMap hτ_meas).aemeasurable hfM_cont.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all π fun p ↦ by
        dsimp only [fM, τ]
        rw [Function.uncurry_apply_pair, Prod.map_apply, expandUnit_clampUnit hM,
          expandUnit_clampUnit hM])
    rw [← hint_eq π₁, ← hint_eq π₂]
    exact hle
  have hlim (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
      Tendsto (fun n : ℕ ↦ ∫ p, f (clampBounds ((n : ℝ) + 1) p.1)
        (clampBounds ((n : ℝ) + 1) p.2) ∂π) atTop (𝓝 (∫ p, f p.1 p.2 ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hfc.comp ((continuous_clampBounds _).prodMap
        (continuous_clampBounds _))).aestronglyMeasurable)
      (integrable_const C) (fun _ ↦ ae_of_all π fun p ↦ by
        rw [Real.norm_eq_abs]; exact hC _ _) (ae_of_all π fun p ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge (max |p.1| |p.2|)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hMn : max |p.1| |p.2| ≤ (n : ℝ) + 1 :=
      hN.trans (by exact_mod_cast hn.trans (Nat.le_succ n))
    rw [clampBounds_eq_self ((le_max_left _ _).trans hMn),
      clampBounds_eq_self ((le_max_right _ _).trans hMn)]
  exact le_of_tendsto_of_tendsto (hlim π₁) (hlim π₂)
    (Eventually.of_forall fun n ↦ hclamp ((n : ℝ) + 1) (by positivity))

private lemma abs_le_of_between_zero {φ : ℝ → ℝ} {a b c : ℝ} (hzero : φ a = 0)
    (hmono : Monotone φ ∨ Antitone φ) (hbet : (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)) :
    |φ b| ≤ |φ c| := by
  rcases hmono with hm | ha <;> rcases hbet with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
  · have h1 := hzero ▸ hm hab
    rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans (hm hbc))]; exact hm hbc
  · have h1 := hzero ▸ hm hba
    rw [abs_of_nonpos h1, abs_of_nonpos ((hm hcb).trans h1)]; linarith [hm hcb]
  · have h1 := hzero ▸ ha hab
    rw [abs_of_nonpos h1, abs_of_nonpos ((ha hbc).trans h1)]; linarith [ha hbc]
  · have h1 := hzero ▸ ha hba
    rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans (ha hcb))]; exact ha hcb

private lemma clampBounds_between {M x₀ x : ℝ} (hx₀ : |x₀| ≤ M) :
    (x₀ ≤ clampBounds M x ∧ clampBounds M x ≤ x) ∨
      (x ≤ clampBounds M x ∧ clampBounds M x ≤ x₀) := by
  have hM : 0 ≤ M := (abs_nonneg x₀).trans hx₀
  have hcx₀ : clampBounds M x₀ = x₀ := clampBounds_eq_self hx₀
  have hc_mono := monotone_clampBounds M
  rcases le_total x₀ x with hx | hx
  · refine Or.inl ⟨hcx₀ ▸ hc_mono hx, ?_⟩
    rcases le_or_gt x M with hm | hm
    · rw [clampBounds_eq_self (abs_le.mpr ⟨by linarith [(abs_le.mp hx₀).1], hm⟩)]
    · exact (clampBounds_mem_Icc hM x).2.trans hm.le
  · refine Or.inr ⟨?_, hcx₀ ▸ hc_mono hx⟩
    rcases le_or_gt (-M) x with hm | hm
    · rw [clampBounds_eq_self (abs_le.mpr ⟨hm, by linarith [(abs_le.mp hx₀).2]⟩)]
    · exact hm.le.trans (clampBounds_mem_Icc hM x).1

private lemma abs_g_clampBounds_le {g : ℝ → ℝ → ℝ} (hgsm : IsSupermodular2D g)
    {x₀ y₀ M : ℝ} (hx₀ : |x₀| ≤ M) (hy₀ : |y₀| ≤ M)
    (hgr : ∀ x, g x y₀ = 0) (hgl : ∀ y, g x₀ y = 0) (x y : ℝ) :
    |g (clampBounds M x) (clampBounds M y)| ≤ |g x y| := by
  have hsm := isSupermodular2D_iff.mp hgsm
  have hmono_x (v : ℝ) : Monotone (fun u ↦ g u v) ∨ Antitone (fun u ↦ g u v) := by
    rcases le_total y₀ v with hv | hv
    · exact Or.inl fun u₁ u₂ hu ↦ by have h := hsm hu hv; rw [hgr u₁, hgr u₂] at h; linarith
    · exact Or.inr fun u₁ u₂ hu ↦ by have h := hsm hu hv; rw [hgr u₁, hgr u₂] at h; linarith
  have hmono_y (u : ℝ) : Monotone (fun v ↦ g u v) ∨ Antitone (fun v ↦ g u v) := by
    rcases le_total x₀ u with hu | hu
    · exact Or.inl fun v₁ v₂ hv ↦ by have h := hsm hu hv; rw [hgl v₁, hgl v₂] at h; linarith
    · exact Or.inr fun v₁ v₂ hv ↦ by have h := hsm hu hv; rw [hgl v₁, hgl v₂] at h; linarith
  exact (abs_le_of_between_zero (φ := fun v ↦ g (clampBounds M x) v)
      (hgr (clampBounds M x)) (hmono_y (clampBounds M x)) (clampBounds_between hy₀)).trans
    (abs_le_of_between_zero (φ := fun u ↦ g u y)
      (hgl y) (hmono_x y) (clampBounds_between hx₀))

/-- **General-`ℝ²` supermodular expectation comparison**: if two probability measures `π₁, π₂` on
`ℝ × ℝ` have equal marginals and satisfy `jointCdf π₁ x y ≤ jointCdf π₂ x y` for all `x, y : ℝ`,
then `∫ p, f p.1 p.2 ∂π₁ ≤ ∫ p, f p.1 p.2 ∂π₂` for every continuous supermodular function
`f : ℝ → ℝ → ℝ` that is integrable under `π₁` and `π₂` and integrable along at least one pair of
marginal coordinate slices `(fun x ↦ f x y₀)` and `(fun y ↦ f x₀ y)`. -/
theorem integral_le_of_jointCdf_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y)
    {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f)) (hfsm : IsSupermodular2D f)
    (hf₁ : Integrable (Function.uncurry f) π₁) (hf₂ : Integrable (Function.uncurry f) π₂)
    (hslice : ∃ x₀ y₀ : ℝ,
      Integrable (fun x ↦ f x y₀) π₁.fst ∧ Integrable (fun y ↦ f x₀ y) π₁.snd) :
    (∫ p, f p.1 p.2 ∂π₁) ≤ ∫ p, f p.1 p.2 ∂π₂ := by
  obtain ⟨x₀, y₀, hx₀, hy₀⟩ := hslice
  let g : ℝ → ℝ → ℝ := fun x y ↦ f x y - f x y₀ - f x₀ y + f x₀ y₀
  have hgc : Continuous (Function.uncurry g) :=
    ((hfc.sub (hfc.comp (continuous_fst.prodMk continuous_const))).sub
      (hfc.comp (continuous_const.prodMk continuous_snd))).add continuous_const
  have hgsm : IsSupermodular2D g := hfsm.sub_slices x₀ y₀
  have hgr : ∀ x, g x y₀ = 0 := fun x ↦ by dsimp [g]; ring
  have hgl : ∀ y, g x₀ y = 0 := fun y ↦ by dsimp [g]; ring
  have hint_x (π : Measure (ℝ × ℝ)) (hπfst : π.fst = π₁.fst) :
      Integrable (fun p : ℝ × ℝ ↦ f p.1 y₀) π := by
    have hx' : Integrable (fun x ↦ f x y₀) (π.map Prod.fst) := by rwa [← Measure.fst, hπfst]
    exact (integrable_map_measure
      (hfc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hx'
  have hint_y (π : Measure (ℝ × ℝ)) (hπsnd : π.snd = π₁.snd) :
      Integrable (fun p : ℝ × ℝ ↦ f x₀ p.2) π := by
    have hy' : Integrable (fun y ↦ f x₀ y) (π.map Prod.snd) := by rwa [← Measure.snd, hπsnd]
    exact (integrable_map_measure
      (hfc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      measurable_snd.aemeasurable).mp hy'
  have hg_int (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      (hfπ : Integrable (Function.uncurry f) π) (hπf : π.fst = π₁.fst) (hπs : π.snd = π₁.snd) :
      Integrable (Function.uncurry g) π :=
    ((hfπ.sub (hint_x π hπf)).sub (hint_y π hπs)).add (integrable_const _)
  let M₀ : ℝ := max |x₀| |y₀| + 1
  have hclamp_g (n : ℕ) :
      (∫ p, g (clampBounds (M₀ + n) p.1) (clampBounds (M₀ + n) p.2) ∂π₁) ≤
        ∫ p, g (clampBounds (M₀ + n) p.1) (clampBounds (M₀ + n) p.2) ∂π₂ := by
    let M : ℝ := M₀ + n
    have hM : 0 ≤ M := by dsimp [M, M₀]; positivity
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)).exists_bound_of_continuousOn hgc.continuousOn
    exact integral_le_of_jointCdf_le_of_bounded hfst hsnd hcdf
      (show Continuous (Function.uncurry fun x y ↦ g (clampBounds M x) (clampBounds M y)) from
        hgc.comp ((continuous_clampBounds M).prodMap (continuous_clampBounds M)))
      (hgsm.comp_monotone (monotone_clampBounds M) (monotone_clampBounds M))
      ⟨C, fun x y ↦ by
        simpa [Real.norm_eq_abs] using hC (clampBounds M x, clampBounds M y)
          ⟨clampBounds_mem_Icc hM x, clampBounds_mem_Icc hM y⟩⟩
  have hlim_g (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      (hgπ : Integrable (Function.uncurry g) π) :
      Tendsto (fun n : ℕ ↦ ∫ p, g (clampBounds (M₀ + n) p.1)
        (clampBounds (M₀ + n) p.2) ∂π) atTop (𝓝 (∫ p, g p.1 p.2 ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun p ↦ |g p.1 p.2|)
      (fun _ ↦ (hgc.comp ((continuous_clampBounds _).prodMap
        (continuous_clampBounds _))).aestronglyMeasurable)
      hgπ.norm (fun n ↦ ae_of_all π fun p ↦ ?_) (ae_of_all π fun p ↦ ?_)
    · rw [Real.norm_eq_abs]
      exact abs_g_clampBounds_le hgsm
        (le_trans (le_max_left _ _) (by dsimp [M₀]; linarith [show (0 : ℝ) ≤ n by positivity]))
        (le_trans (le_max_right _ _) (by dsimp [M₀]; linarith [show (0 : ℝ) ≤ n by positivity]))
        hgr hgl p.1 p.2
    · obtain ⟨N, hN⟩ := exists_nat_ge (max |p.1| |p.2|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hMn : max |p.1| |p.2| ≤ M₀ + n :=
        hN.trans (by dsimp [M₀]; linarith [show (0 : ℝ) ≤ max |x₀| |y₀| by positivity,
          show (N : ℝ) ≤ n by exact_mod_cast hn])
      rw [clampBounds_eq_self ((le_max_left _ _).trans hMn),
        clampBounds_eq_self ((le_max_right _ _).trans hMn)]
  have hg_le : (∫ p, g p.1 p.2 ∂π₁) ≤ ∫ p, g p.1 p.2 ∂π₂ :=
    le_of_tendsto_of_tendsto (hlim_g π₁ (hg_int π₁ hf₁ rfl rfl))
      (hlim_g π₂ (hg_int π₂ hf₂ hfst.symm hsnd.symm)) (Eventually.of_forall hclamp_g)
  have hexpand (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      (hfπ : Integrable (Function.uncurry f) π) (hπf : π.fst = π₁.fst) (hπs : π.snd = π₁.snd) :
      (∫ p, g p.1 p.2 ∂π) = (∫ p, f p.1 p.2 ∂π) -
        (∫ x, f x y₀ ∂π₁.fst) - (∫ y, f x₀ y ∂π₁.snd) + f x₀ y₀ := by
    have hfx : (∫ p, f p.1 y₀ ∂π) = ∫ x, f x y₀ ∂π₁.fst := by
      rw [← hπf, Measure.fst]
      exact (integral_map measurable_fst.aemeasurable
        (hfc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).symm
    have hfy : (∫ p, f x₀ p.2 ∂π) = ∫ y, f x₀ y ∂π₁.snd := by
      rw [← hπs, Measure.snd]
      exact (integral_map measurable_snd.aemeasurable
        (hfc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).symm
    have h1 : (∫ p, f p.1 p.2 - f p.1 y₀ ∂π) = (∫ p, f p.1 p.2 ∂π) - ∫ p, f p.1 y₀ ∂π :=
      integral_sub hfπ (hint_x π hπf)
    have h2 : (∫ p, f p.1 p.2 - f p.1 y₀ - f x₀ p.2 ∂π) =
        (∫ p, f p.1 p.2 - f p.1 y₀ ∂π) - ∫ p, f x₀ p.2 ∂π :=
      integral_sub (hfπ.sub (hint_x π hπf)) (hint_y π hπs)
    have h3 : (∫ p, f p.1 p.2 - f p.1 y₀ - f x₀ p.2 + f x₀ y₀ ∂π) =
        (∫ p, f p.1 p.2 - f p.1 y₀ - f x₀ p.2 ∂π) + ∫ _, f x₀ y₀ ∂π :=
      integral_add ((hfπ.sub (hint_x π hπf)).sub (hint_y π hπs)) (integrable_const (f x₀ y₀))
    change (∫ p, f p.1 p.2 - f p.1 y₀ - f x₀ p.2 + f x₀ y₀ ∂π) = _
    rw [h3, h2, h1, hfx, hfy, integral_const, probReal_univ, one_smul]
  rw [hexpand π₁ hf₁ rfl rfl, hexpand π₂ hf₂ hfst.symm hsnd.symm] at hg_le
  linarith

end GeneralComparison

/-! ### 3. Monotone Product and Copula-Evaluation Dominance -/

section ProductAndCopula

/-- Product expectation comparison for possibly discontinuous monotone functions `g, h` in `L²`
under equal marginals and `jointCdf π₁ ≤ jointCdf π₂`. -/
theorem integral_mul_le_of_monotone_of_jointCdf_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y)
    {g h : ℝ → ℝ} (hg : Monotone g) (hh : Monotone h)
    (hgL2 : MemLp g 2 π₁.fst) (hhL2 : MemLp h 2 π₁.snd) :
    (∫ p, g p.1 * h p.2 ∂π₁) ≤ ∫ p, g p.1 * h p.2 ∂π₂ := by
  have hgm : Measurable g := hg.measurable
  have hhm : Measurable h := hh.measurable
  have hpm : Measurable (Prod.map g h) := hgm.prodMap hhm
  have hfst' : (π₁.map (Prod.map g h)).fst = (π₂.map (Prod.map g h)).fst := by
    rw [fst_map_prodMap_eq π₁ hgm hhm, fst_map_prodMap_eq π₂ hgm hhm, hfst]
  have hsnd' : (π₁.map (Prod.map g h)).snd = (π₂.map (Prod.map g h)).snd := by
    rw [snd_map_prodMap_eq π₁ hgm hhm, snd_map_prodMap_eq π₂ hgm hhm, hsnd]
  have hL2_fst (π : Measure (ℝ × ℝ)) (hπ : π.fst = π₁.fst) :
      MemLp Prod.fst 2 (π.map (Prod.map g h)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp (by
      rw [← Measure.fst, fst_map_prodMap_eq π hgm hhm, hπ]
      exact (memLp_map_measure_iff aestronglyMeasurable_id hgm.aemeasurable).mpr hgL2)
  have hL2_snd (π : Measure (ℝ × ℝ)) (hπ : π.snd = π₁.snd) :
      MemLp Prod.snd 2 (π.map (Prod.map g h)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp (by
      rw [← Measure.snd, snd_map_prodMap_eq π hgm hhm, hπ]
      exact (memLp_map_measure_iff aestronglyMeasurable_id hhm.aemeasurable).mpr hhL2)
  have hsq := integral_sub_sq_le_of_jointCdf_le hfst' hsnd' (hL2_fst π₁ rfl) (hL2_snd π₁ rfl)
    (jointCdf_map_prodMap_le hg hh hcdf)
  have hexpand (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      (hL2f : MemLp Prod.fst 2 (π.map (Prod.map g h)))
      (hL2s : MemLp Prod.snd 2 (π.map (Prod.map g h)))
      (hπf : π.fst = π₁.fst) (hπs : π.snd = π₁.snd) :
      (∫ q, (q.1 - q.2) ^ 2 ∂(π.map (Prod.map g h))) =
        (∫ x, g x ^ 2 ∂π₁.fst) + (∫ y, h y ^ 2 ∂π₁.snd) - 2 * ∫ p, g p.1 * h p.2 ∂π := by
    have hsub : (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) =
        fun q ↦ (q.1 ^ 2 + q.2 ^ 2) - 2 * (q.1 * q.2) := funext fun _ ↦ by ring
    rw [hsub, integral_sub (f := fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
        (g := fun q : ℝ × ℝ ↦ 2 * (q.1 * q.2)) (hL2f.integrable_sq.add hL2s.integrable_sq)
        ((hL2f.integrable_mul hL2s).const_mul 2),
      integral_add (f := fun q : ℝ × ℝ ↦ q.1 ^ 2) (g := fun q : ℝ × ℝ ↦ q.2 ^ 2)
        hL2f.integrable_sq hL2s.integrable_sq, integral_const_mul]
    have hq1 : (∫ q, q.1 ^ 2 ∂(π.map (Prod.map g h))) = ∫ x, g x ^ 2 ∂π₁.fst := by
      rw [← hπf, Measure.fst]
      have h1 := integral_map (μ := π) hpm.aemeasurable
        (continuous_fst.pow 2).aestronglyMeasurable
      have h2 := integral_map (μ := π) measurable_fst.aemeasurable
        ((continuous_pow 2).measurable.comp hgm).aestronglyMeasurable
      exact h1.trans h2.symm
    have hq2 : (∫ q, q.2 ^ 2 ∂(π.map (Prod.map g h))) = ∫ y, h y ^ 2 ∂π₁.snd := by
      rw [← hπs, Measure.snd]
      have h1 := integral_map (μ := π) hpm.aemeasurable
        (continuous_snd.pow 2).aestronglyMeasurable
      have h2 := integral_map (μ := π) measurable_snd.aemeasurable
        ((continuous_pow 2).measurable.comp hhm).aestronglyMeasurable
      exact h1.trans h2.symm
    have hq12 : (∫ q, q.1 * q.2 ∂(π.map (Prod.map g h))) = ∫ p, g p.1 * h p.2 ∂π :=
      integral_map hpm.aemeasurable (continuous_fst.mul continuous_snd).aestronglyMeasurable
    rw [hq1, hq2, hq12]
  rw [hexpand π₂ (hL2_fst π₂ hfst.symm) (hL2_snd π₂ hsnd.symm) hfst.symm hsnd.symm,
    hexpand π₁ (hL2_fst π₁ rfl) (hL2_snd π₁ rfl) rfl rfl] at hsq
  linarith

/-- Product expectation comparison for possibly discontinuous antitone functions `g, h` in `L²`
under equal marginals and `jointCdf π₁ ≤ jointCdf π₂`. -/
theorem integral_mul_le_of_antitone_of_jointCdf_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y)
    {g h : ℝ → ℝ} (hg : Antitone g) (hh : Antitone h)
    (hgL2 : MemLp g 2 π₁.fst) (hhL2 : MemLp h 2 π₁.snd) :
    (∫ p, g p.1 * h p.2 ∂π₁) ≤ ∫ p, g p.1 * h p.2 ∂π₂ := by
  have hneg := integral_mul_le_of_monotone_of_jointCdf_le hfst hsnd hcdf
    (fun _ _ huv ↦ neg_le_neg (hg huv)) (fun _ _ huv ↦ neg_le_neg (hh huv)) hgL2.neg hhL2.neg
  simpa only [neg_mul, mul_neg, neg_neg] using hneg

/-- Copula-evaluation comparison for possibly atomic marginals: if `π₁, π₂` have equal marginals
and `jointCdf π₁ x y ≤ jointCdf π₂ x y` everywhere, then for every `C : Copula`,
`∫ p, C (cdfUnit π₁.fst p.1) (cdfUnit π₁.snd p.2) ∂π₁ ≤
 ∫ p, C (cdfUnit π₁.fst p.1) (cdfUnit π₁.snd p.2) ∂π₂`. -/
theorem integral_copula_cdfUnit_le_of_jointCdf_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y) (C : Copula) :
    (∫ p, C (cdfUnit π₁.fst p.1) (cdfUnit π₁.snd p.2) ∂π₁) ≤
      ∫ p, C (cdfUnit π₁.fst p.1) (cdfUnit π₁.snd p.2) ∂π₂ := by
  let φ : ℝ → ℝ := cdf π₁.fst
  let ψ : ℝ → ℝ := cdf π₁.snd
  have hφ : Monotone φ := monotone_cdf π₁.fst
  have hψ : Monotone ψ := monotone_cdf π₁.snd
  have hφm : Measurable φ := hφ.measurable
  have hψm : Measurable ψ := hψ.measurable
  have hρfst : (π₁.map (Prod.map φ ψ)).fst = (π₂.map (Prod.map φ ψ)).fst := by
    rw [fst_map_prodMap_eq π₁ hφm hψm, fst_map_prodMap_eq π₂ hφm hψm, hfst]
  have hρsnd : (π₁.map (Prod.map φ ψ)).snd = (π₂.map (Prod.map φ ψ)).snd := by
    rw [snd_map_prodMap_eq π₁ hφm hψm, snd_map_prodMap_eq π₂ hφm hψm, hsnd]
  have hle := integral_le_of_jointCdf_le_of_bounded hρfst hρsnd
    (jointCdf_map_prodMap_le hφ hψ hcdf) C.continuous_uncurry_cdf
    (isSupermodular2D_copula_cdf C) ⟨1, fun x y ↦ by
      rw [C.cdf_def, abs_of_nonneg (C.nonneg _ _)]; exact C.le_one _ _⟩
  have hmap (π : Measure (ℝ × ℝ)) :
      (∫ q, C.cdf q.1 q.2 ∂(π.map (Prod.map φ ψ))) =
        ∫ p, C (cdfUnit π₁.fst p.1) (cdfUnit π₁.snd p.2) ∂π := by
    change (∫ q, Function.uncurry C.cdf q ∂(π.map (Prod.map φ ψ))) = _
    rw [integral_map (hφm.prodMap hψm).aemeasurable C.continuous_uncurry_cdf.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all π fun p ↦ by
      dsimp only
      rw [Function.uncurry_apply_pair, Prod.map_apply, C.cdf_def, projIcc_cdf, projIcc_cdf])
  simpa only [hmap π₁, hmap π₂] using hle

/-- Strict supermodular comparison across couplings of `μ := twoPointMeasure 0 1`: the
independent product coupling `μ.prod μ` has strictly smaller product expectation than the
comonotone quantile coupling `μ.quantileCoupling μ` while strictly dominating the antithetic
coupling `μ.antitheticCoupling μ`. -/
theorem strict_supermodular_comparison_twoPointMeasure :
    let μ := twoPointMeasure 0 1
    (∫ p, p.1 * p.2 ∂(μ.antitheticCoupling μ)) < (∫ p, p.1 * p.2 ∂(μ.prod μ)) ∧
      (∫ p, p.1 * p.2 ∂(μ.prod μ)) < ∫ p, p.1 * p.2 ∂(μ.quantileCoupling μ) := by
  intro μ
  have ⟨h1, h2⟩ := strict_separation_twoPointMeasure (by norm_num : (0 : ℝ) < 1)
  rw [← integral_mul_antitheticCoupling] at h1
  rw [← integral_mul_quantileCoupling] at h2
  exact ⟨h1, h2⟩

end ProductAndCopula

end ProbabilityTheory

end

end
