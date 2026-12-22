/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Calculus.Rademacher
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Mixture
public import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.MeasureTheory.OptimalTransport.Twist.StrictConvex

/-!
# Existence and Uniqueness of Monge Minimizers for Strictly Convex Displacement Costs

For compactly supported finite Borel measures `μ, ν` of equal total mass on a finite-dimensional
real normed space `E` with `μ ≪ ρ` for an additive Haar measure `ρ`, and a strictly convex
displacement cost `h : E → ℝ` (`StrictConvexOn ℝ Set.univ h`), the Kantorovich and Monge
optimal transport problems for `(x, y) ↦ h (x - y)` are attained by a measurable transport map
`T : E → E`, which is unique `μ`-almost everywhere among all Monge minimizers.

## Main declarations

* `MeasureTheory.exists_isKantorovichOptimalTransportMap_of_strictConvexOn`: existence and
  `μ`-a.e. uniqueness of a Kantorovich-optimal transport map for nonnegative strictly convex
  displacement costs between compactly supported equal-mass finite measures with `μ ≪ ρ`.
* `MeasureTheory.exists_unique_isMongeMinimizer_of_strictConvexOn`: existence and `μ`-a.e.
  uniqueness of `TauCeti.IsMongeMinimizer` under the same hypotheses.
* `MeasureTheory.exists_unique_real_monge_minimizer_of_strictConvexOn`: Bochner-integral Monge
  minimization for general (not necessarily nonnegative) strictly convex displacement costs on
  compact supports.

## References

* Jacob Rubinstein, Gershon Wolansky, *Weighted least action principle for Maxwell equations*,
  arXiv:2606.10745 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace MeasureTheory

section StrictlyConvexDisplacement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma locallyLipschitz_inf_sub_compact {h : E → ℝ} (hh : LocallyLipschitz h)
    {ψ₀ : E → ℝ} {K₂ : Set E} (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty)
    (hψ_bdd : BddAbove (range ψ₀)) :
    LocallyLipschitz (fun x : E ↦ ⨅ y : K₂, (h (x - y) - ψ₀ y)) := by
  classical
  obtain ⟨Cψ, hCψ⟩ := hψ_bdd
  intro x₀
  have hloc : ∀ y : E, ∃ r : ℝ, 0 < r ∧
      ∃ L : ℝ≥0, LipschitzOnWith L h (Metric.ball (x₀ - y) (2 * r)) := by
    intro y
    obtain ⟨L, t, ht, hL⟩ := hh (x₀ - y)
    obtain ⟨δ, hδ0, hδt⟩ := Metric.mem_nhds_iff.1 ht
    exact ⟨δ / 2, half_pos hδ0, L, hL.mono (by simpa [two_mul, add_halves] using hδt)⟩
  choose r hr0 L hL using hloc
  obtain ⟨t, htcov⟩ := hK₂.elim_finite_subcover (fun y ↦ Metric.ball y (r y))
    (fun _ ↦ Metric.isOpen_ball) fun y _ ↦ by
      rw [mem_iUnion]
      exact ⟨y, Metric.mem_ball_self (hr0 y)⟩
  rcases t.eq_empty_or_nonempty with hte | htne
  · exfalso
    obtain ⟨y₀, hy₀⟩ := hK₂ne
    have := htcov hy₀
    simp [hte] at this
  let δ₀ : ℝ := t.inf' htne r
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff htne).2 fun y _ ↦ hr0 y
  let L₀ : ℝ≥0 := t.sup' htne L
  refine ⟨L₀, Metric.ball x₀ δ₀, Metric.ball_mem_nhds x₀ hδ₀, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x₁ hx₁ x₂ hx₂
  have hb₁ : BddBelow (range fun y : K₂ ↦ h (x₁ - y) - ψ₀ y) := by
    have hcont : Continuous fun y : K₂ ↦ h (x₁ - y) :=
      hh.continuous.comp (continuous_const.sub continuous_subtypeVal)
    have : CompactSpace K₂ := isCompact_iff_compactSpace.1 hK₂
    obtain ⟨m, hm⟩ := (isCompact_univ.image hcont).bddBelow
    refine ⟨m - Cψ, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact sub_le_sub (hm ⟨y, mem_univ _, rfl⟩) (hCψ (mem_range_self y.val))
  have hb₂ : BddBelow (range fun y : K₂ ↦ h (x₂ - y) - ψ₀ y) := by
    have hcont : Continuous fun y : K₂ ↦ h (x₂ - y) :=
      hh.continuous.comp (continuous_const.sub continuous_subtypeVal)
    have : CompactSpace K₂ := isCompact_iff_compactSpace.1 hK₂
    obtain ⟨m, hm⟩ := (isCompact_univ.image hcont).bddBelow
    refine ⟨m - Cψ, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact sub_le_sub (hm ⟨y, mem_univ _, rfl⟩) (hCψ (mem_range_self y.val))
  have hbound : ∀ y : K₂,
      |((h (x₁ - y) - ψ₀ y) - (h (x₂ - y) - ψ₀ y))| ≤ (L₀ : ℝ) * dist x₁ x₂ := by
    intro y
    have hycov := htcov y.property
    rw [mem_iUnion₂] at hycov
    obtain ⟨yᵢ, hyᵢt, hyᵢ⟩ := hycov
    have hδ_le : δ₀ ≤ r yᵢ := Finset.inf'_le r hyᵢt
    have hL_le : L yᵢ ≤ L₀ := Finset.le_sup' L hyᵢt
    have h1 : x₁ - y.val ∈ Metric.ball (x₀ - yᵢ) (2 * r yᵢ) := by
      rw [Metric.mem_ball] at hx₁ hyᵢ ⊢
      calc dist (x₁ - y.val) (x₀ - yᵢ)
          = ‖(x₁ - x₀) + (yᵢ - y.val)‖ := by rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖x₁ - x₀‖ + ‖yᵢ - y.val‖ := norm_add_le _ _
        _ = dist x₁ x₀ + dist y.val yᵢ := by rw [dist_eq_norm, dist_eq_norm, norm_sub_rev yᵢ y.val]
        _ < δ₀ + r yᵢ := add_lt_add hx₁ hyᵢ
        _ ≤ r yᵢ + r yᵢ := by gcongr
        _ = 2 * r yᵢ := (two_mul _).symm
    have h2 : x₂ - y.val ∈ Metric.ball (x₀ - yᵢ) (2 * r yᵢ) := by
      rw [Metric.mem_ball] at hx₂ hyᵢ ⊢
      calc dist (x₂ - y.val) (x₀ - yᵢ)
          = ‖(x₂ - x₀) + (yᵢ - y.val)‖ := by rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖x₂ - x₀‖ + ‖yᵢ - y.val‖ := norm_add_le _ _
        _ = dist x₂ x₀ + dist y.val yᵢ := by rw [dist_eq_norm, dist_eq_norm, norm_sub_rev yᵢ y.val]
        _ < δ₀ + r yᵢ := add_lt_add hx₂ hyᵢ
        _ ≤ r yᵢ + r yᵢ := by gcongr
        _ = 2 * r yᵢ := (two_mul _).symm
    have hlip := (hL yᵢ).dist_le_mul _ h1 _ h2
    calc |(h (x₁ - y.val) - ψ₀ y.val) - (h (x₂ - y.val) - ψ₀ y.val)|
        = dist (h (x₁ - y.val)) (h (x₂ - y.val)) := by rw [Real.dist_eq]; congr 1; ring
      _ ≤ (L yᵢ : ℝ) * dist (x₁ - y.val) (x₂ - y.val) := hlip
      _ ≤ (L₀ : ℝ) * dist x₁ x₂ := by
          rw [dist_sub_right]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL_le) dist_nonneg
  have : Nonempty K₂ := hK₂ne.to_subtype
  rw [Real.dist_eq, abs_le]
  constructor
  · have hsub : (⨅ y : K₂, (h (x₂ - y) - ψ₀ y)) - (L₀ : ℝ) * dist x₁ x₂ ≤
        ⨅ y : K₂, (h (x₁ - y) - ψ₀ y) := by
      refine le_ciInf fun y ↦ ?_
      have hle := (abs_le.1 (hbound y)).1
      have hi : (⨅ y' : K₂, (h (x₂ - y') - ψ₀ y')) ≤ h (x₂ - y) - ψ₀ y := ciInf_le hb₂ y
      linarith
    linarith
  · have hsub : (⨅ y : K₂, (h (x₁ - y) - ψ₀ y)) - (L₀ : ℝ) * dist x₁ x₂ ≤
        ⨅ y : K₂, (h (x₂ - y) - ψ₀ y) := by
      refine le_ciInf fun y ↦ ?_
      have hle := (abs_le.1 (hbound y)).2
      have hi : (⨅ y' : K₂, (h (x₁ - y') - ψ₀ y')) ≤ h (x₁ - y) - ψ₀ y := ciInf_le hb₁ y
      linarith
    linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma coupling_compl_prod_eq_zero {μ ν : Measure E} {π : Measure (E × E)}
    (hπ : TauCeti.IsCoupling π μ ν) {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hμK : μ K₁ᶜ = 0) (hνK : ν K₂ᶜ = 0) :
    π (K₁ ×ˢ K₂)ᶜ = 0 := by
  have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ (K₁ᶜ ×ˢ (univ : Set E)) ∪ ((univ : Set E) ×ˢ K₂ᶜ) := by
    rintro ⟨x, y⟩ hxy
    simp only [mem_compl_iff, mem_prod, not_and, mem_union, mem_univ, and_true, true_and] at hxy ⊢
    by_cases hx : x ∈ K₁
    · exact Or.inr (hxy hx)
    · exact Or.inl hx
  refine measure_mono_null hsub ?_
  refine measure_union_null ?_ ?_
  · rw [Set.prod_univ, ← Measure.fst_apply hK₁.isClosed.measurableSet.compl, hπ.fst_eq]
    exact hμK
  · rw [Set.univ_prod, ← Measure.snd_apply hK₂.isClosed.measurableSet.compl, hπ.snd_eq]
    exact hνK

private lemma ereal_iInf_coe_eq_coe_iInf {α : Type*} [Nonempty α] (f : α → ℝ)
    (hb : BddBelow (range f)) :
    (⨅ a, (f a : EReal)) = ((⨅ a, f a : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun a ↦ EReal.coe_le_coe_iff.2 (ciInf_le hb a))
  obtain ⟨r, hr⟩ := hb
  have hr_le : ((r : ℝ) : EReal) ≤ ⨅ a, (f a : EReal) :=
    le_iInf fun a ↦ EReal.coe_le_coe_iff.2 (hr (mem_range_self a))
  have hle_top : (⨅ a, (f a : EReal)) ≤ (f (Classical.arbitrary α) : EReal) :=
    iInf_le _ (Classical.arbitrary α)
  have hne_bot : (⨅ a, (f a : EReal)) ≠ ⊥ := fun h ↦ by
    rw [h] at hr_le
    exact not_le_of_gt (EReal.bot_lt_coe r) hr_le
  have hne_top : (⨅ a, (f a : EReal)) ≠ ⊤ := fun h ↦ by
    rw [h] at hle_top
    exact not_le_of_gt (EReal.coe_lt_top _) hle_top
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
  refine le_ciInf fun a ↦ ?_
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hne_top hne_bot]
  exact iInf_le _ a

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma convexOn_add_fderiv_le {h : E → ℝ} (hh : ConvexOn ℝ univ h)
    {z₀ : E} (hd : DifferentiableAt ℝ h z₀) (z : E) :
    h z₀ + fderiv ℝ h z₀ (z - z₀) ≤ h z := by
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (h (z₀ + t • (z - z₀)) - h z₀))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ h z₀ (z - z₀))) := by
    have hd_line : HasDerivAt (fun t : ℝ ↦ h (z₀ + t • (z - z₀)))
        (fderiv ℝ h z₀ (z - z₀)) 0 := by
      have h0 : z₀ + (0 : ℝ) • (z - z₀) = z₀ := by simp
      have h1 : HasFDerivAt h (fderiv ℝ h z₀) (z₀ + (0 : ℝ) • (z - z₀)) := by
        simpa [h0] using hd.hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ z₀ + t • (z - z₀)) (z - z₀) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (z - z₀) |>.const_add z₀
      exact h1.comp_hasDerivAt 0 h2
    simpa [slope_def_field] using hd_line.tendsto_slope_zero_right
  suffices hle : fderiv ℝ h z₀ (z - z₀) ≤ h z - h z₀ by linarith
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
  have hconv := hh.2 (mem_univ z₀) (mem_univ z) ht1 ht0.le (by ring)
  have heq : (1 - t) • z₀ + t • z = z₀ + t • (z - z₀) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [heq, smul_eq_mul, smul_eq_mul] at hconv
  rw [inv_mul_le_iff₀ ht0]
  linarith

private lemma exists_unique_optimal_prob_of_strictConvexOn {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : μ ≪ ρ)
    {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hμK : μ K₁ᶜ = 0) (hνK : ν K₂ᶜ = 0)
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh₀ : ∀ z, 0 ≤ h z) :
    ∃ T : E → E, Measurable T ∧
      TauCeti.IsKantorovichOptimalTransportMap (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν T ∧
      ∀ S : E → E,
        TauCeti.IsKantorovichOptimalTransportMap (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν S →
        S =ᵐ[μ] T := by
  classical
  have hh_loc : LocallyLipschitz h := hh.convexOn.locallyLipschitz
  have hh_cont : Continuous h := hh_loc.continuous
  have hK₁ne : K₁.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.1 hne, compl_empty] at hμK
    exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.1 hμK)
  have hK₂ne : K₂.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.1 hne, compl_empty] at hνK
    exact IsProbabilityMeasure.ne_zero ν (Measure.measure_univ_eq_zero.1 hνK)
  have hKprod : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  let c₀ : E × E → ℝ := fun z ↦ h (z.1 - z.2)
  have hc₀_cont : Continuous c₀ := hh_cont.comp (continuous_fst.sub continuous_snd)
  have hc₀_meas : Measurable c₀ := hc₀_cont.measurable
  obtain ⟨M₀, hM₀⟩ := (hKprod.image hc₀_cont).bddAbove
  let M : ℝ := max M₀ 0 + 1
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_bound : ∀ z ∈ K₁ ×ˢ K₂, c₀ z ≤ M := fun z hz ↦ by
    have := hM₀ (mem_image_of_mem c₀ hz)
    linarith [le_max_left M₀ 0]
  let ctilde : E × E → ℝ := fun z ↦ min (c₀ z) M
  have hct_cont : Continuous ctilde := hc₀_cont.min continuous_const
  have hct_nonneg : ∀ z, 0 ≤ ctilde z := fun z ↦ le_min (hh₀ _) hM_nonneg
  have hct_bdd : BddAbove (range ctilde) := ⟨M, forall_mem_range.2 fun _ ↦ min_le_right _ _⟩
  obtain ⟨π, φ₀, ψ₀, hcert, -, -⟩ :=
    TauCeti.exists_isDualCertificate_of_continuous (μ := μ) (ν := ν) hct_cont hct_nonneg hct_bdd
  have hfeas₀ : ∀ x y, φ₀ x + ψ₀ y ≤ ctilde (x, y) :=
    (TauCeti.dualFeasible_ofReal_iff hct_nonneg φ₀ ψ₀).1 hcert.dualFeasible
  have hψ₀_bdd : BddAbove (range ψ₀) := by
    refine ⟨M - φ₀ 0, forall_mem_range.2 fun y ↦ ?_⟩
    have h0 := hfeas₀ 0 y
    have hct : ctilde (0, y) ≤ M := min_le_right _ _
    linarith
  let ψ : E → EReal := fun y ↦ if y ∈ K₂ then (ψ₀ y : EReal) else ⊥
  let φ : E → EReal := TauCeti.cTransformSymm c₀ ψ
  have hfeas : ∀ x y, φ x + ψ y ≤ (h (x - y) : EReal) :=
    fun x y ↦ TauCeti.cTransformSymm_add_le c₀ ψ x y
  let φr : E → ℝ := fun x ↦ ⨅ y : K₂, (h (x - y) - ψ₀ y)
  have hφ_eq : ∀ x, φ x = (φr x : EReal) := by
    intro x
    obtain ⟨Cψ, hCψ⟩ := hψ₀_bdd
    have hb : BddBelow (range fun y : K₂ ↦ h (x - y) - ψ₀ y) := by
      refine ⟨-Cψ, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hy := hCψ (mem_range_self y.val)
      have hhxy := hh₀ (x - y.val)
      linarith
    have : Nonempty K₂ := hK₂ne.to_subtype
    dsimp only [φ]
    rw [TauCeti.cTransformSymm_apply]
    refine le_antisymm ?_ ?_
    · rw [← ereal_iInf_coe_eq_coe_iInf _ hb]
      refine le_iInf fun y ↦ ?_
      have hle := iInf_le (fun y' : E ↦ ((c₀ (x, y') : EReal) - ψ y')) y.val
      simpa [ψ, y.property, c₀, ← EReal.coe_sub] using hle
    · rw [le_iInf_iff]
      intro y
      by_cases hy : y ∈ K₂
      · simp only [ψ, hy, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact le_trans (ciInf_le hb (⟨y, hy⟩ : K₂)) (by simp [c₀])
      · simp [ψ, hy]
  have hφ_diff : ∀ᵐ x ∂μ,
      (∀ᶠ x' in 𝓝 x, φ x' ≠ ⊥) ∧ DifferentiableAt ℝ (fun x' ↦ (φ x').toReal) x := by
    have hlocφ : LocallyLipschitz φr :=
      locallyLipschitz_inf_sub_compact hh_loc hK₂ hK₂ne hψ₀_bdd
    have haeρ : ∀ᵐ x ∂ρ, DifferentiableAt ℝ φr x := by
      filter_upwards [hlocφ.locallyLipschitzOn.ae_differentiableAt_of_mem isOpen_univ (μ := ρ)]
        with x hx
      exact hx (mem_univ x)
    have haeμ : ∀ᵐ x ∂μ, DifferentiableAt ℝ φr x := hμ haeρ
    filter_upwards [haeμ] with x hx
    refine ⟨Eventually.of_forall fun x' ↦ ?_, ?_⟩
    · rw [hφ_eq x']
      exact EReal.coe_ne_bot _
    · have hfun : (fun x' ↦ (φ x').toReal) = φr := by
        ext x'
        rw [hφ_eq x', EReal.toReal_coe]
      rwa [hfun]
  have hπ_supp : π (K₁ ×ˢ K₂)ᶜ = 0 :=
    coupling_compl_prod_eq_zero hcert.toIsCoupling hK₁ hK₂ hμK hνK
  have hcontact_mem : ∀ {σ : Measure (E × E)},
      σ (K₁ ×ˢ K₂)ᶜ = 0 →
      (∀ᵐ z ∂σ, z ∈ TauCeti.dualContactSet (fun z ↦ ENNReal.ofReal (ctilde z)) φ₀ ψ₀) →
      ∀ᵐ z ∂σ, z ∈ TauCeti.contactSet (fun z ↦ h (z.1 - z.2)) φ ψ := by
    intro σ hσ_supp hσ_con
    have hKmem : ∀ᵐ z ∂σ, z ∈ K₁ ×ˢ K₂ := ae_iff.2 hσ_supp
    filter_upwards [hKmem, hσ_con] with z hzK hzcon
    have hzeq : φ₀ z.1 + ψ₀ z.2 = ctilde z := by
      have := TauCeti.toReal_eq_of_mem_dualContactSet hzcon
      rw [ENNReal.toReal_ofReal (hct_nonneg z)] at this
      exact this.symm
    have hct_eq : ctilde z = h (z.1 - z.2) := min_eq_left (hM_bound z hzK)
    have hφ_le : φ z.1 ≤ (φ₀ z.1 : EReal) := by
      have h1 := TauCeti.cTransformSymm_le c₀ ψ z.1 z.2
      simp only [ψ, hzK.2, ↓reduceIte, ← EReal.coe_sub] at h1
      refine h1.trans_eq ?_
      congr 1
      change h (z.1 - z.2) - ψ₀ z.2 = φ₀ z.1
      linarith
    have hφ_ge : (φ₀ z.1 : EReal) ≤ φ z.1 := by
      dsimp only [φ]
      rw [TauCeti.cTransformSymm_apply]
      refine le_iInf fun y ↦ ?_
      by_cases hy : y ∈ K₂
      · simp only [ψ, hy, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have := (hfeas₀ z.1 y).trans (min_le_left _ _)
        change φ₀ z.1 ≤ c₀ (z.1, y) - ψ₀ y
        linarith
      · simp [ψ, hy]
    have hφz : φ z.1 = (φ₀ z.1 : EReal) := le_antisymm hφ_le hφ_ge
    rw [TauCeti.mem_contactSet_iff]
    simp only [ψ, hzK.2, ↓reduceIte, hφz, ← EReal.coe_add]
    rw [EReal.coe_eq_coe_iff]
    linarith
  have hπ_con : ∀ᵐ z ∂π, z ∈ TauCeti.contactSet (fun z ↦ h (z.1 - z.2)) φ ψ :=
    hcontact_mem hπ_supp hcert.ae_mem_dualContactSet
  have hπ_finite : IsFiniteMeasure π := hcert.toIsCoupling.isFiniteMeasure
  obtain ⟨T, hTm, hTLaw, hπgraph, -⟩ :=
    hcert.toIsCoupling.exists_graphPlan_of_ae_mem_contactSet_of_strictConvexOn
      hh hfeas hφ_diff hπ_con
  let ch : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (h (z.1 - z.2))
  let cct : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (ctilde z)
  have hct_le_ch : cct ≤ ch := fun z ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hcost_eq : ∀ {σ : Measure (E × E)}, σ (K₁ ×ˢ K₂)ᶜ = 0 →
      ∫⁻ z, ch z ∂σ = ∫⁻ z, cct z ∂σ := by
    intro σ hσ_supp
    refine lintegral_congr_ae ?_
    have hKmem : ∀ᵐ z ∂σ, z ∈ K₁ ×ˢ K₂ := ae_iff.2 hσ_supp
    filter_upwards [hKmem] with z hzK
    simp only [ch, cct, ctilde, c₀, min_eq_left (hM_bound z hzK)]
  have hπ_cost_eq : ∫⁻ z, ch z ∂π = ∫⁻ z, cct z ∂π := hcost_eq hπ_supp
  have hπ_opt : TauCeti.IsOptimalCoupling ch π μ ν := by
    refine ⟨hcert.toIsCoupling, le_antisymm ?_ ?_⟩
    · refine TauCeti.le_transportCost fun σ hσ ↦ ?_
      calc ∫⁻ z, ch z ∂π = ∫⁻ z, cct z ∂π := hπ_cost_eq
        _ ≤ ∫⁻ z, cct z ∂σ := hcert.isOptimalCoupling.lintegral_le hσ
        _ ≤ ∫⁻ z, ch z ∂σ := lintegral_mono hct_le_ch
    · exact TauCeti.transportCost_le_lintegral hcert.toIsCoupling ch
  have hT_opt : TauCeti.IsKantorovichOptimalTransportMap ch μ ν T :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hTLaw
      hc₀_meas.ennreal_ofReal.aemeasurable).2 (hπgraph ▸ hπ_opt)
  refine ⟨T, hTm, hT_opt, fun S hS ↦ ?_⟩
  have hSgraph : TauCeti.IsOptimalCoupling ch (TauCeti.graphPlan S μ) μ ν :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hS.toHasLaw
      hc₀_meas.ennreal_ofReal.aemeasurable).1 hS
  have hS_supp : TauCeti.graphPlan S μ (K₁ ×ˢ K₂)ᶜ = 0 :=
    coupling_compl_prod_eq_zero hSgraph.toIsCoupling hK₁ hK₂ hμK hνK
  have hS_cost_eq :
      ∫⁻ z, ch z ∂(TauCeti.graphPlan S μ) = ∫⁻ z, cct z ∂(TauCeti.graphPlan S μ) :=
    hcost_eq hS_supp
  have hS_ct_opt : TauCeti.IsOptimalCoupling cct (TauCeti.graphPlan S μ) μ ν := by
    refine ⟨hSgraph.toIsCoupling, le_antisymm (le_of_eq ?_) ?_⟩
    · calc ∫⁻ z, cct z ∂(TauCeti.graphPlan S μ)
          = ∫⁻ z, ch z ∂(TauCeti.graphPlan S μ) := hS_cost_eq.symm
        _ = TauCeti.transportCost ch μ ν := hSgraph.lintegral_eq
        _ = ∫⁻ z, ch z ∂π := hπ_opt.lintegral_eq.symm
        _ = ∫⁻ z, cct z ∂π := hπ_cost_eq
        _ = TauCeti.transportCost cct μ ν := hcert.isOptimalCoupling.lintegral_eq
    · exact TauCeti.transportCost_le_lintegral hSgraph.toIsCoupling cct
  have hS_cert :=
    hcert.of_isOptimalCoupling hct_cont.measurable.ennreal_ofReal.aemeasurable hS_ct_opt
  have hS_con :
      ∀ᵐ z ∂(TauCeti.graphPlan S μ), z ∈ TauCeti.contactSet (fun z ↦ h (z.1 - z.2)) φ ψ :=
    hcontact_mem hS_supp hS_cert.ae_mem_dualContactSet
  have heq : TauCeti.graphPlan S μ = π :=
    hSgraph.toIsCoupling.eq_of_ae_mem_contactSet_of_strictConvexOn hcert.toIsCoupling
      hh hfeas hφ_diff hS_con hπ_con
  exact (TauCeti.graphPlan_eq_graphPlan_iff hS.toHasLaw.aemeasurable hTm.aemeasurable).1
    (heq.trans hπgraph)

/-- **Existence and uniqueness of Kantorovich-optimal transport maps for nonnegative strictly
convex displacement costs.** Given compactly supported equal-mass finite Borel measures `μ, ν` on
a finite-dimensional real normed space `E` with `μ ≪ ρ` for an additive Haar measure `ρ`, and a
nonnegative strictly convex function `h : E → ℝ` (`StrictConvexOn ℝ univ h`), there exists a
measurable `T : E → E` attaining the Kantorovich (and Monge) transport cost for
`(x, y) ↦ ENNReal.ofReal (h (x - y))`, and any other Kantorovich-optimal transport map agrees
with `T` `μ`-almost everywhere. -/
theorem exists_isKantorovichOptimalTransportMap_of_strictConvexOn {ρ : Measure E}
    [ρ.IsAddHaarMeasure] {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ) (hμ : μ ≪ ρ)
    {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hμK : μ K₁ᶜ = 0) (hνK : ν K₂ᶜ = 0)
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh₀ : ∀ z, 0 ≤ h z) :
    ∃ T : E → E, Measurable T ∧
      TauCeti.IsKantorovichOptimalTransportMap
        (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν T ∧
      ∀ S : E → E,
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν S →
        S =ᵐ[μ] T := by
  classical
  let ch : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (h (z.1 - z.2))
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.1 (by simpa using hmass.symm)
    subst hν0
    have hid_law : HasLaw (id : E → E) (0 : Measure E) (0 : Measure E) :=
      ⟨aemeasurable_id, by simp⟩
    have hid_coup : TauCeti.IsCoupling (0 : Measure (E × E)) 0 0 := ⟨by simp, by simp⟩
    have hid_opt : TauCeti.IsKantorovichOptimalTransportMap ch 0 0 id := by
      refine ⟨hid_law, ?_⟩
      rw [TauCeti.transportMapCost_zero_measure]
      exact (le_antisymm (TauCeti.transportCost_le_lintegral hid_coup ch |>.trans_eq (by simp))
        bot_le).symm
    refine ⟨id, measurable_id, hid_opt, fun S _ ↦ ?_⟩
    simp [Filter.EventuallyEq]
  have hm0 : μ univ ≠ 0 := mt Measure.measure_univ_eq_zero.1 hμ0
  have hmtop : μ univ ≠ ∞ := measure_ne_top μ univ
  let a : ℝ≥0∞ := (μ univ)⁻¹
  have ha0 : a ≠ 0 := ENNReal.inv_ne_zero.2 hmtop
  have hatop : a ≠ ∞ := ENNReal.inv_ne_top.2 hm0
  let μ' : Measure E := a • μ
  let ν' : Measure E := a • ν
  have hμ'_prob : IsProbabilityMeasure μ' :=
    ⟨by simp [μ', a, ENNReal.inv_mul_cancel hm0 hmtop]⟩
  have hν'_prob : IsProbabilityMeasure ν' :=
    ⟨by simp [ν', a, ← hmass, ENNReal.inv_mul_cancel hm0 hmtop]⟩
  have hμ'_ac : μ' ≪ ρ := hμ.smul_left a
  have hμ'K : μ' K₁ᶜ = 0 := by simp [μ', hμK]
  have hν'K : ν' K₂ᶜ = 0 := by simp [ν', hνK]
  obtain ⟨T, hTm, hTopt, hTuniq⟩ :=
    exists_unique_optimal_prob_of_strictConvexOn (μ := μ') (ν := ν') hμ'_ac hK₁ hK₂
      hμ'K hν'K hh hh₀
  have hscale_opt (S : E → E) :
      TauCeti.IsKantorovichOptimalTransportMap ch μ' ν' S ↔
        TauCeti.IsKantorovichOptimalTransportMap ch μ ν S := by
    have hLaw_iff : HasLaw S ν' μ' ↔ HasLaw S ν μ := by
      constructor
      · intro hS
        have hSm : AEMeasurable S μ := (aemeasurable_smul_measure_iff ha0).1 hS.aemeasurable
        refine ⟨hSm, ?_⟩
        have hm := hS.map_eq
        rw [Measure.map_smul a hSm] at hm
        apply_fun ((μ univ) • ·) at hm
        simpa [μ', ν', a, smul_smul, ENNReal.mul_inv_cancel hm0 hmtop] using hm
      · intro hS
        refine ⟨(aemeasurable_smul_measure_iff ha0).2 hS.aemeasurable, ?_⟩
        rw [Measure.map_smul a hS.aemeasurable, hS.map_eq]
    constructor <;> intro hS
    · refine ⟨hLaw_iff.1 hS.toHasLaw, ?_⟩
      have h1 := hS.transportMapCost_eq
      rw [TauCeti.transportMapCost_smul, TauCeti.transportCost_smul hatop] at h1
      rw [mul_comm a, mul_comm a] at h1
      exact (ENNReal.mul_left_inj ha0 hatop).1 h1
    · refine ⟨hLaw_iff.2 hS.toHasLaw, ?_⟩
      rw [TauCeti.transportMapCost_smul, TauCeti.transportCost_smul hatop, hS.transportMapCost_eq]
  refine ⟨T, hTm, (hscale_opt T).1 hTopt, fun S hS ↦ ?_⟩
  have hae := hTuniq S ((hscale_opt S).2 hS)
  rw [EventuallyEq, ae_iff] at hae ⊢
  change (a • μ) {x | ¬ S x = T x} = 0 at hae
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at hae
  exact hae.resolve_left ha0

/-- **Existence and uniqueness of `TauCeti.IsMongeMinimizer` for nonnegative strictly convex
displacement costs.** Under the hypotheses of
`MeasureTheory.exists_isKantorovichOptimalTransportMap_of_strictConvexOn`, there exists a
measurable Monge minimizer `T` (attaining `TauCeti.mongeCost = TauCeti.transportCost`), and every
Monge minimizer agrees with `T` `μ`-almost everywhere. -/
theorem exists_unique_isMongeMinimizer_of_strictConvexOn {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ) (hμ : μ ≪ ρ)
    {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hμK : μ K₁ᶜ = 0) (hνK : ν K₂ᶜ = 0)
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) (hh₀ : ∀ z, 0 ≤ h z) :
    ∃ T : E → E, Measurable T ∧
      TauCeti.IsMongeMinimizer (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν T ∧
      ∀ S : E → E,
        TauCeti.IsMongeMinimizer (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν S →
        S =ᵐ[μ] T := by
  obtain ⟨T, hTm, hTopt, hTuniq⟩ :=
    exists_isKantorovichOptimalTransportMap_of_strictConvexOn hmass hμ hK₁ hK₂ hμK hνK hh hh₀
  have hgap : TauCeti.mongeCost (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν =
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) μ ν :=
    hTopt.mongeCost_eq_transportCost
  refine ⟨T, hTm, hTopt.isMongeMinimizer, fun S hS ↦ hTuniq S ?_⟩
  exact TauCeti.isKantorovichOptimalTransportMap_iff.2 ⟨hS, hgap⟩

/-- **Existence and uniqueness of Bochner-integral Monge minimizers for strictly convex
displacement costs.** For compactly supported equal-mass finite Borel measures `μ, ν` with
`μ ≪ ρ` and any `StrictConvexOn ℝ univ h` (not necessarily globally nonnegative), there exists a
measurable map `T` with `HasLaw T ν μ` minimizing `∫ x, h (x - S x) ∂μ` over all maps `S` with
`HasLaw S ν μ`, and every minimizer agrees with `T` `μ`-almost everywhere. -/
theorem exists_unique_real_monge_minimizer_of_strictConvexOn {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ univ = ν univ) (hμ : μ ≪ ρ)
    {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hμK : μ K₁ᶜ = 0) (hνK : ν K₂ᶜ = 0)
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h) :
    ∃ T : E → E, Measurable T ∧ HasLaw T ν μ ∧
      (∀ S : E → E, HasLaw S ν μ → ∫ x, h (x - T x) ∂μ ≤ ∫ x, h (x - S x) ∂μ) ∧
      (∀ S : E → E, HasLaw S ν μ →
        ∫ x, h (x - S x) ∂μ ≤ ∫ x, h (x - T x) ∂μ → S =ᵐ[μ] T) := by
  classical
  have hh_cont : Continuous h := hh.convexOn.locallyLipschitz.continuous
  have hae_diff : ∀ᵐ z ∂ρ, DifferentiableAt ℝ h z := by
    filter_upwards [hh.convexOn.ae_differentiableAt_of_mem (μ := ρ)] with z hz
    exact hz (mem_univ z)
  obtain ⟨z₀, hz₀⟩ := hae_diff.exists
  let ℓ : E →L[ℝ] ℝ := fderiv ℝ h z₀
  let htilde : E → ℝ := fun z ↦ h z - (h z₀ + ℓ (z - z₀))
  have hht_nonneg : ∀ z, 0 ≤ htilde z := fun z ↦ by
    dsimp only [htilde, ℓ]
    linarith [convexOn_add_fderiv_le hh.convexOn hz₀ z]
  have hht_strict : StrictConvexOn ℝ univ htilde := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hs := hh.2 (mem_univ x) (mem_univ y) hxy ha hb hab
    have hlin : h z₀ + ℓ ((a • x + b • y) - z₀) =
        a * (h z₀ + ℓ (x - z₀)) + b * (h z₀ + ℓ (y - z₀)) := by
      have hz : (a • x + b • y) - z₀ = a • (x - z₀) + b • (y - z₀) := by
        calc (a • x + b • y) - z₀
            = (a • x + b • y) - (a + b) • z₀ := by rw [hab, one_smul]
          _ = a • (x - z₀) + b • (y - z₀) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hhz : h z₀ = (a + b) * h z₀ := by rw [hab, one_mul]
      linarith
    simp only [htilde, smul_eq_mul] at hs ⊢
    linarith
  obtain ⟨T, hTm, hTopt, hTuniq⟩ :=
    exists_unique_isMongeMinimizer_of_strictConvexOn hmass hμ hK₁ hK₂ hμK hνK hht_strict hht_nonneg
  have hht_cont : Continuous htilde :=
    hh_cont.sub (continuous_const.add (ℓ.continuous.comp (continuous_id.sub continuous_const)))
  have hKprod : IsCompact (K₁ ×ˢ K₂) := hK₁.prod hK₂
  have hint_supp : ∀ S : E → E, HasLaw S ν μ →
      Integrable (fun x ↦ htilde (x - S x)) μ ∧ Integrable (fun x ↦ h (x - S x)) μ := by
    intro S hS
    have hK₁ae : ∀ᵐ x ∂μ, x ∈ K₁ := ae_iff.2 hμK
    have hK₂ae : ∀ᵐ x ∂μ, S x ∈ K₂ := by
      rw [← hS.map_eq] at hνK
      exact ae_iff.2 (by rwa [Measure.map_apply_of_aemeasurable hS.aemeasurable
        hK₂.isClosed.measurableSet.compl] at hνK)
    have hpair_meas : AEMeasurable (fun x ↦ (x, S x)) μ :=
      aemeasurable_id.prodMk hS.aemeasurable
    have hint1 : Integrable (fun x ↦ htilde (x - S x)) μ := by
      have hcont_sub : Continuous (fun z : E × E ↦ htilde (z.1 - z.2)) :=
        hht_cont.comp (continuous_fst.sub continuous_snd)
      have hmeas_sub : AEStronglyMeasurable (fun x ↦ htilde (x - S x)) μ :=
        (hcont_sub.measurable.comp_aemeasurable hpair_meas).aestronglyMeasurable
      rcases (K₁ ×ˢ K₂).eq_empty_or_nonempty with hKe | hKne
      · obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖htilde (x - S x)‖ ≤ C := by
          refine ⟨0, ?_⟩
          filter_upwards [hK₁ae, hK₂ae] with x hx₁ hx₂
          exfalso
          have : (x, S x) ∈ (∅ : Set (E × E)) := hKe ▸ ⟨hx₁, hx₂⟩
          exact this
        exact Integrable.of_bound hmeas_sub C hC
      · obtain ⟨C, hC⟩ := (hKprod.image hcont_sub).bddAbove
        refine Integrable.of_bound hmeas_sub (max C 0) ?_
        filter_upwards [hK₁ae, hK₂ae] with x hx₁ hx₂
        rw [Real.norm_of_nonneg (hht_nonneg _)]
        exact (hC ⟨(x, S x), ⟨hx₁, hx₂⟩, rfl⟩).trans (le_max_left C 0)
    have hint2 : Integrable (fun x ↦ h (x - S x)) μ := by
      have hcont_sub : Continuous (fun z : E × E ↦ h (z.1 - z.2)) :=
        hh_cont.comp (continuous_fst.sub continuous_snd)
      have hmeas_sub : AEStronglyMeasurable (fun x ↦ h (x - S x)) μ :=
        (hcont_sub.measurable.comp_aemeasurable hpair_meas).aestronglyMeasurable
      rcases (K₁ ×ˢ K₂).eq_empty_or_nonempty with hKe | hKne
      · refine Integrable.of_bound hmeas_sub 0 ?_
        filter_upwards [hK₁ae, hK₂ae] with x hx₁ hx₂
        exfalso
        exact (hKe ▸ ⟨hx₁, hx₂⟩ : (x, S x) ∈ (∅ : Set (E × E)))
      · obtain ⟨C, hC⟩ := (hKprod.image (hcont_sub.norm)).bddAbove
        refine Integrable.of_bound hmeas_sub (max C 0) ?_
        filter_upwards [hK₁ae, hK₂ae] with x hx₁ hx₂
        exact (hC ⟨(x, S x), ⟨hx₁, hx₂⟩, rfl⟩).trans (le_max_left C 0)
    exact ⟨hint1, hint2⟩
  have hint_ℓμ : Integrable (fun x ↦ ℓ x) μ := by
    rcases K₁.eq_empty_or_nonempty with hKe | _
    · refine Integrable.of_bound ℓ.continuous.aestronglyMeasurable 0 ?_
      have hK₁ae : ∀ᵐ x ∂μ, x ∈ K₁ := ae_iff.2 hμK
      filter_upwards [hK₁ae] with x hx
      rw [hKe] at hx
      exact hx.elim
    · obtain ⟨C, hC⟩ := (hK₁.image ℓ.continuous.norm).bddAbove
      refine Integrable.of_bound ℓ.continuous.aestronglyMeasurable (max C 0) ?_
      filter_upwards [ae_iff.2 hμK] with x hx
      exact (hC ⟨x, hx, rfl⟩).trans (le_max_left C 0)
  have hint_ℓν : Integrable (fun y ↦ ℓ y) ν := by
    rcases K₂.eq_empty_or_nonempty with hKe | _
    · refine Integrable.of_bound ℓ.continuous.aestronglyMeasurable 0 ?_
      have hK₂ae : ∀ᵐ y ∂ν, y ∈ K₂ := ae_iff.2 hνK
      filter_upwards [hK₂ae] with y hy
      rw [hKe] at hy
      exact hy.elim
    · obtain ⟨C, hC⟩ := (hK₂.image ℓ.continuous.norm).bddAbove
      refine Integrable.of_bound ℓ.continuous.aestronglyMeasurable (max C 0) ?_
      filter_upwards [ae_iff.2 hνK] with y hy
      exact (hC ⟨y, hy, rfl⟩).trans (le_max_left C 0)
  have hshift (S : E → E) (hS : HasLaw S ν μ) :
      ∫ x, h (x - S x) ∂μ =
        ∫ x, htilde (x - S x) ∂μ + (h z₀ - ℓ z₀) * μ.real univ +
          (∫ x, ℓ x ∂μ - ∫ y, ℓ y ∂ν) := by
    have hℓS_int : Integrable (fun x ↦ ℓ (S x)) μ :=
      (hS.map_eq ▸ hint_ℓν).comp_aemeasurable hS.aemeasurable
    have hℓS_eq : ∫ x, ℓ (S x) ∂μ = ∫ y, ℓ y ∂ν := by
      rw [← hS.map_eq, integral_map hS.aemeasurable ℓ.continuous.aestronglyMeasurable]
    have hc_int : Integrable (fun _ : E ↦ h z₀ - ℓ z₀) μ := integrable_const _
    have hdec : (fun x ↦ h (x - S x)) =
        fun x ↦ (htilde (x - S x) + (h z₀ - ℓ z₀)) + (ℓ x - ℓ (S x)) := by
      ext x
      simp only [htilde, map_sub]
      ring
    rw [hdec, integral_add (f := fun x ↦ htilde (x - S x) + (h z₀ - ℓ z₀))
        (g := fun x ↦ ℓ x - ℓ (S x)) ((hint_supp S hS).1.add hc_int) (hint_ℓμ.sub hℓS_int),
      integral_add (f := fun x ↦ htilde (x - S x)) (g := fun _ ↦ h z₀ - ℓ z₀)
        (hint_supp S hS).1 hc_int,
      integral_sub hint_ℓμ hℓS_int, hℓS_eq, integral_const, smul_eq_mul, mul_comm (μ.real univ)]
  have hcost_real_le (S : E → E) (hS : HasLaw S ν μ) :
      ∫ x, htilde (x - T x) ∂μ ≤ ∫ x, htilde (x - S x) ∂μ := by
    have hle := hTopt.transportMapCost_le hS
    simp only [TauCeti.transportMapCost_def] at hle
    have hT_int := (hint_supp T hTopt.toHasLaw).1
    have hS_int := (hint_supp S hS).1
    rw [← ofReal_integral_eq_lintegral_ofReal hT_int (Eventually.of_forall fun _ ↦ hht_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hS_int (Eventually.of_forall fun _ ↦ hht_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ hht_nonneg _)] at hle
    exact hle
  refine ⟨T, hTm, hTopt.toHasLaw, fun S hS ↦ ?_, fun S hS hle ↦ ?_⟩
  · rw [hshift T hTopt.toHasLaw, hshift S hS]
    linarith [hcost_real_le S hS]
  · have hht_le : ∫ x, htilde (x - S x) ∂μ ≤ ∫ x, htilde (x - T x) ∂μ := by
      rw [hshift T hTopt.toHasLaw, hshift S hS] at hle
      linarith
    have hht_eq := le_antisymm hht_le (hcost_real_le S hS)
    refine hTuniq S (TauCeti.isMongeMinimizer_iff.2 ⟨hS, fun R hR ↦ ?_⟩)
    simp only [TauCeti.transportMapCost_def]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_supp S hS).1
        (Eventually.of_forall fun _ ↦ hht_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal (hint_supp R hR).1
        (Eventually.of_forall fun _ ↦ hht_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ hht_nonneg _)]
    rw [hht_eq]
    exact hcost_real_le R hR

end StrictlyConvexDisplacement

end MeasureTheory
