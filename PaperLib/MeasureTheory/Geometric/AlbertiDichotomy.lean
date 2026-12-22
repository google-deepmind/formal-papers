module

public import PaperLib.MeasureTheory.Geometric.BoundedBilipCurve
public import Mathlib.Analysis.LocallyConvex.WeakDual

import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Hahn–Banach Alberti Decomposition and the `[1, M]`-Curve Dichotomy

This module establishes Bate's Hahn–Banach Alberti decomposition theorem for compact metric spaces
and the length-free `[1, M]`-bi-Lipschitz curve dichotomy on top of
`PaperLib.MeasureTheory.Geometric.BoundedBilipCurve`:

1. **Disintegration and Radon–Nikodym reconstruction
   (`exists_boundedBiLipAlbertiRep_of_mem_hull_le`)**:
   if a barycenter $\lambda \in \mathcal{C}_1$ in `albertiBarycenterHull` satisfies
   $\lambda \le M_{\mathrm{wt}} \mu$, disintegrating the lifted probability measure on
   `BoundedBiLipCurve K M Lmax × Icc 0 Lmax` and applying `Measure.rnDeriv` produces a
   `BoundedBiLipAlbertiRep` on a positive-measure Borel subset $A \subseteq K$.
2. **Hahn–Banach separation dichotomy and length-free upgrade**:
   applying `geometric_hahn_banach_compact_closed` in `WeakDual ℝ C(K, ℝ)` yields either a
   `BoundedBiLipAlbertiRep` on a positive-measure piece of $\mu$ or a compact set $F \subseteq K$
   with $\mu(K \setminus F) < M_{\mathrm{wt}}^{-1}$ containing no fragment in $\Gamma_0$ of
   domain measure $\ge M_0^{-1}$. Iterating and intersecting yields a compact $F_* \subseteq K$ with
   $\mu(K \setminus F_*) < \varepsilon$ containing no `[1, M]`-fragment of positive length.

## Main declarations

- `MeasureTheory.exists_boundedBiLipAlbertiRep_of_mem_hull_le`:
  disintegration + Radon–Nikodym reconstruction from `albertiBarycenterHull`.
- `MeasureTheory.hahnBanach_alberti_dichotomy`:
  Bate's Hahn–Banach separation dichotomy for compact metric spaces.
- `MeasureTheory.exists_compact_no_boundedBiLipCurve_of_not_albertiRep`:
  length-free `[1, M]`-bi-Lipschitz curve dichotomy.
- `MeasureTheory.unitIntervalBoundedBiLipCurve`,
  `MeasureTheory.volumeIccZeroOneBoundedBiLipAlbertiRep`,
  `MeasureTheory.hasBoundedBiLipAlbertiRep_volume_Icc_zero_one`,
  `MeasureTheory.not_hasBoundedBiLipAlbertiRep_dirac`: `[Nontrivial]` witnesses on `[0, 1]`.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace ProbabilityTheory BoundedContinuousFunction
open scoped ENNReal NNReal Topology InnerProductSpace BoundedContinuousFunction

namespace MeasureTheory

section HullAndReconstruction

variable {K : Type*} [MetricSpace K] {M Lmax : ℝ}

private lemma measurableSet_image_icc {s : Set (Icc (0 : ℝ) Lmax)}
    (hs : MeasurableSet s) : MeasurableSet (Subtype.val '' s) :=
  (MeasurableEmbedding.subtypeVal isClosed_Icc.measurableSet).measurableSet_image' hs

private lemma isClosed_incidenceLocus (M Lmax : ℝ) :
    IsClosed {q : BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax | (q.2 : ℝ) ∈ q.1.dom} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; rintro ⟨γ, t⟩ ht
  simp only [mem_compl_iff, mem_ofPred_eq] at ht
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp γ.dom_isCompact.isClosed.isOpen_compl t.val ht
  refine Filter.mem_of_superset (prod_mem_nhds
    (Metric.ball_mem_nhds γ (by positivity : 0 < δ / 3))
    (Metric.ball_mem_nhds t (by positivity : 0 < δ / 3))) ?_
  rintro ⟨γ', t'⟩ ⟨hγ', ht'⟩ ht_mem; dsimp only [mem_compl_iff, mem_ofPred_eq] at ht_mem
  obtain ⟨s, h1, _⟩ := γ.exists_graph_coord_lt (Metric.mem_ball.mp hγ') ⟨t'.val, ht_mem⟩
  have h2 : |(t' : ℝ) - (t : ℝ)| < δ / 3 := by simpa [Subtype.dist_eq, Real.dist_eq] using ht'
  refine hball (Metric.mem_ball.mpr ?_) s.property
  rw [Real.dist_eq]
  have h3 := abs_sub_le (s : ℝ) t' t; rw [abs_sub_comm (s : ℝ) t'] at h3; linarith

private noncomputable def evalCurve (x₀ : K)
    (q : BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax) : K := by
  classical exact if h : (q.2 : ℝ) ∈ q.1.dom then q.1.toFun ⟨q.2, h⟩ else x₀

private lemma measurable_evalCurve [MeasurableSpace K] [BorelSpace K] (x₀ : K) :
    Measurable (evalCurve (K := K) (M := M) (Lmax := Lmax) x₀) := by
  classical
  let E : Set (BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax) := {q | (q.2 : ℝ) ∈ q.1.dom}
  have hE_closed : IsClosed E := isClosed_incidenceLocus M Lmax
  have hcont : Continuous (fun q : E ↦ q.val.1.toFun ⟨q.val.2.val, q.property⟩) := by
    rw [continuous_iff_continuousAt]; rintro ⟨⟨γ, t⟩, ht⟩
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε; let δ : ℝ := ε / (3 * (max 0 M + 2))
    refine Filter.mem_of_superset (continuous_subtypeVal.continuousAt
      (prod_mem_nhds (Metric.ball_mem_nhds γ (by positivity : 0 < δ))
        (Metric.ball_mem_nhds t (by positivity : 0 < δ)))) ?_
    rintro ⟨⟨γ', t'⟩, ht'⟩ ⟨hγ', ht'_ball⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht'_ball
    obtain ⟨s, h1, h2⟩ := γ.exists_graph_coord_lt (Metric.mem_ball.mp hγ') ⟨t'.val, ht'⟩
    have h3 : dist (γ.toFun s) (γ.toFun ⟨t.val, ht⟩) ≤ max 0 M * (2 * δ) := by
      refine (γ.lipschitzWith.dist_le_mul _ _).trans ?_
      simp only [Subtype.dist_eq, Real.dist_eq]
      refine mul_le_mul_of_nonneg_left ?_ (le_max_left 0 M)
      have := abs_sub_le (s : ℝ) t' t; rw [abs_sub_comm (s : ℝ) t'] at this; linarith
    have htri := dist_triangle (γ'.toFun ⟨t'.val, ht'⟩) (γ.toFun s) (γ.toFun ⟨t.val, ht⟩)
    calc dist (γ'.toFun ⟨t'.val, ht'⟩) (γ.toFun ⟨t.val, ht⟩)
        < δ + max 0 M * (2 * δ) := by linarith
      _ < (3 * (max 0 M + 2)) * δ := by
          rw [show δ + max 0 M * (2 * δ) = (2 * max 0 M + 1) * δ by ring]
          gcongr; linarith [le_max_left 0 M]
      _ = ε := by dsimp only [δ]; field_simp
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hU.preimage hcont)
  have hpre : evalCurve (K := K) (M := M) (Lmax := Lmax) x₀ ⁻¹' U =
      (V ∩ E) ∪ (if x₀ ∈ U then Eᶜ else ∅) := by
    ext ⟨γ, t⟩; by_cases h : (t : ℝ) ∈ γ.dom
    · have hmem : (γ, t) ∈ V ↔ γ.toFun ⟨t.val, h⟩ ∈ U := by
        simpa [Set.mem_preimage] using Set.ext_iff.mp hV_eq ⟨(γ, t), h⟩
      simp [evalCurve, h, E, hmem]
    · split_ifs with hx₀ <;> simp [evalCurve, h, E, hx₀]
  rw [hpre]; refine (hV_open.measurableSet.inter hE_closed.measurableSet).union ?_
  split_ifs; exacts [hE_closed.measurableSet.compl, MeasurableSet.empty]

private lemma ae_le_const_of_forall_setLIntegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F : α → ℝ≥0∞} (hF : Measurable F) {c : ℝ≥0∞}
    (hc : c < ⊤) (hle : ∀ A : Set α, MeasurableSet A → ∫⁻ a in A, F a ∂μ ≤ μ A * c) :
    ∀ᵐ a ∂μ, F a ≤ c := by
  let A : Set α := {a | c < F a}; have hA : MeasurableSet A := measurableSet_lt measurable_const hF
  have h_sub : ∫⁻ a in A, (F a - c) ∂μ = 0 := by
    have h_add : ∫⁻ a in A, c ∂μ + ∫⁻ a in A, (F a - c) ∂μ = ∫⁻ a in A, F a ∂μ := by
      rw [← lintegral_add_left measurable_const]
      exact setLIntegral_congr_fun hA fun a (ha : c < F a) ↦ add_tsub_cancel_of_le (le_of_lt ha)
    have hfin : ∫⁻ a in A, c ∂μ ≠ ⊤ := by
      rw [setLIntegral_const]; exact (ENNReal.mul_lt_top hc (measure_lt_top μ A)).ne
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hfin).mp (by
      rw [add_zero, h_add]; exact (hle A hA).trans_eq (by rw [setLIntegral_const, mul_comm])))
  rw [ae_iff]
  simpa [A, Set.compl_def, not_le, Measure.restrict_apply hA] using measure_mono_null
    (show A ⊆ {a | F a - c ≠ 0} from fun a (ha : c < F a) ↦ (tsub_pos_of_lt ha).ne')
    (ae_iff.mp ((lintegral_eq_zero_iff (hF.sub measurable_const)).mp h_sub))

private lemma continuous_integral_sup_zero {Lmax : ℝ} (σ : Measure (Icc (0 : ℝ) Lmax))
    [IsFiniteMeasure σ] : Continuous (fun ψ : C(Icc (0 : ℝ) Lmax, ℝ) ↦ ∫ t, (ψ ⊔ 0) t ∂σ) := by
  rw [continuous_iff_continuousAt]; intro ψ₀; rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε; let Mσ : ℝ := (σ Set.univ).toReal + 1
  refine Filter.mem_of_superset (Metric.ball_mem_nhds ψ₀ (div_pos hε (by positivity : 0 < Mσ)))
    fun ψ hψ ↦ ?_
  dsimp only [Set.mem_ofPred_eq]
  have hi (f : C(Icc (0 : ℝ) Lmax, ℝ)) : Integrable (fun t ↦ (f ⊔ 0) t) σ :=
    (f ⊔ 0).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub (hi ψ) (hi ψ₀)]
  calc |∫ t, ((ψ ⊔ 0) t - (ψ₀ ⊔ 0) t) ∂σ|
      ≤ ∫ t, |(ψ ⊔ 0) t - (ψ₀ ⊔ 0) t| ∂σ := abs_integral_le_integral_abs
    _ ≤ ∫ _t, (ε / Mσ) ∂σ := integral_mono ((hi ψ).sub (hi ψ₀)).abs (integrable_const _) fun t ↦
        ((abs_max_sub_max_le_abs (ψ t) (ψ₀ t) 0).trans_lt
          ((ContinuousMap.norm_coe_le_norm (ψ - ψ₀) t).trans_lt
            (by simpa [dist_eq_norm] using hψ))).le
    _ = ε * ((σ Set.univ).toReal / Mσ) := by simp [Measure.real_def]; ring
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _)) hε
    _ = ε := mul_one ε

private lemma condKernel_le_iccRef [CompactSpace K]
    {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} {M₀ : ℝ≥0} [Nonempty (Icc (0 : ℝ) Lmax)]
    {P_prod : Measure (BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax))}
    (hP_prod_S : ∀ᵐ p ∂P_prod, p ∈ AdmissibleCurveMeasure K M Lmax Γ₀ M₀)
    {κ : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax) →
      Measure (BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax)}
    (hκ_def : κ = fun p ↦ (Measure.dirac p.1).prod (p.2 : Measure (Icc (0 : ℝ) Lmax)))
    (hκ_meas : Measurable κ) {Q : Measure (BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax)}
    (hQ_def : Q = P_prod.bind κ) [IsProbabilityMeasure Q] :
    ∀ᵐ γ ∂Q.fst, ((Q.condKernel γ).map Subtype.val) ≤ (M₀ : ℝ≥0∞) • volume := by
  classical
  have := isFiniteMeasure_iccRefMeasure Lmax M₀
  let D := TopologicalSpace.denseSeq C(Icc (0 : ℝ) Lmax, ℝ)
  have hD_ae : ∀ n : ℕ, ∀ᵐ γ ∂Q.fst,
      ∫⁻ t, ENNReal.ofReal ((D n ⊔ 0) t) ∂(Q.condKernel γ) ≤
        ∫⁻ t, ENNReal.ofReal ((D n ⊔ 0) t) ∂iccRefMeasure Lmax M₀ := fun n ↦ by
    let w : Icc (0 : ℝ) Lmax → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((D n ⊔ 0) t)
    have hw : Measurable w :=
      ENNReal.continuous_ofReal.measurable.comp (D n ⊔ 0).continuous.measurable
    let c : ℝ≥0∞ := ∫⁻ t, w t ∂iccRefMeasure Lmax M₀
    have hc_top : c < ⊤ :=
      (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _)
        ((BoundedContinuousFunction.mkOfCompact (D n ⊔ 0)).norm_coe_le_norm t))).trans_lt
        (by simp [measure_lt_top, ENNReal.mul_lt_top])
    refine ae_le_const_of_forall_setLIntegral_le
      (Measurable.lintegral_kernel_prod_right' (κ := Q.condKernel) (hw.comp measurable_snd))
      hc_top fun A hA ↦ ?_
    have hAU : MeasurableSet (A ×ˢ (Set.univ : Set (Icc (0 : ℝ) Lmax))) :=
      hA.prod MeasurableSet.univ
    rw [Measure.setLIntegral_condKernel_univ_right (hw.comp measurable_snd) hA, hQ_def,
      ← lintegral_indicator hAU, Measure.lintegral_bind hκ_meas.aemeasurable
        ((hw.comp measurable_snd).indicator hAU).aemeasurable,
      Measure.fst_apply hA,
      show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set (Icc (0 : ℝ) Lmax)) from by ext ⟨_, _⟩; simp,
      Measure.bind_apply hAU hκ_meas.aemeasurable]
    have h_rhs : (∫⁻ p, κ p (A ×ˢ univ) ∂P_prod) * c =
        ∫⁻ p, (if p.1 ∈ A then c else 0) ∂P_prod := by
      have hm := (Measure.measurable_coe hAU).comp hκ_meas
      rw [show (fun p ↦ κ p (A ×ˢ univ)) = (fun μ ↦ μ (A ×ˢ univ)) ∘ κ from rfl,
        ← lintegral_mul_const c hm]
      congr 1; ext p; by_cases hp : p.1 ∈ A <;> simp [hκ_def, Measure.prod_prod, hp]
    rw [h_rhs]; refine lintegral_mono_ae ?_; filter_upwards [hP_prod_S] with p hp
    rw [hκ_def, lintegral_prod _ ((hw.comp measurable_snd).indicator hAU).aemeasurable,
      lintegral_dirac' _ (by fun_prop)]
    by_cases hpA : p.1 ∈ A
    · simpa [hpA, Set.indicator_of_mem (Set.mk_mem_prod hpA (mem_univ _))] using
        lintegral_mono' (le_iccRefMeasure_of_map_le hp.2.2) le_rfl
    · simp [hpA]
  filter_upwards [ae_all_iff.mpr hD_ae] with γ hγ
  refine map_le_smul_volume_of_le_iccRefMeasure (measure_le_of_forall_integral_le fun φ hφ ↦ ?_)
  have hle_set : Set.range D ⊆ {ψ : C(Icc (0 : ℝ) Lmax, ℝ) |
      ∫ t, (ψ ⊔ 0) t ∂(Q.condKernel γ) ≤ ∫ t, (ψ ⊔ 0) t ∂iccRefMeasure Lmax M₀} := by
    rintro _ ⟨n, rfl⟩
    have hl (σ : Measure (Icc (0 : ℝ) Lmax)) [IsFiniteMeasure σ] :
        ∫⁻ t, ENNReal.ofReal ((D n ⊔ 0) t) ∂σ = ENNReal.ofReal (∫ t, (D n ⊔ 0) t ∂σ) :=
      (ofReal_integral_eq_lintegral_ofReal ((BoundedContinuousFunction.mkOfCompact _).integrable _)
        (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
    have hdn := hγ n
    rw [hl (Q.condKernel γ), hl (iccRefMeasure Lmax M₀)] at hdn
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ le_max_right _ _)).mp hdn
  have hle_cl := (isClosed_le (continuous_integral_sup_zero (Q.condKernel γ))
    (continuous_integral_sup_zero (iccRefMeasure Lmax M₀))).closure_subset_iff.mpr hle_set
  rw [(TopologicalSpace.denseRange_denseSeq C(Icc (0 : ℝ) Lmax, ℝ)).closure_eq] at hle_cl
  have h1 := hle_cl (mem_univ φ); dsimp only [Set.mem_ofPred_eq] at h1
  rwa [sup_eq_left.mpr hφ] at h1

/-- Disintegration and Radon–Nikodym reconstruction: if `lam ∈ albertiBarycenterHull` satisfies
`lam ≤ Mwt * μ` on nonnegative continuous functions, then some measurable positive-measure subset
`A ⊆ K` admits a `BoundedBiLipAlbertiRep μ A M Lmax` supported on `Γ₀`. -/
theorem exists_boundedBiLipAlbertiRep_of_mem_hull_le [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] {Γ₀ : Set (BoundedBiLipCurve K M Lmax)} (hΓ₀ : IsClosed Γ₀) {M₀ : ℝ≥0}
    {Mwt : ℝ} (hMwt : 0 ≤ Mwt) (μ : Measure K) [IsFiniteMeasure μ]
    {lam : WeakDual ℝ C(K, ℝ)} (hmem : lam ∈ albertiBarycenterHull K M Lmax Γ₀ M₀)
    (hle : ∀ f : C(K, ℝ), 0 ≤ f → lam f ≤ Mwt * ∫ x, f x ∂μ) :
    ∃ (A : Set K) (𝒜 : BoundedBiLipAlbertiRep μ A M Lmax),
      MeasurableSet A ∧ 0 < μ A ∧ ∀ᵐ γ ∂𝒜.prob, γ ∈ Γ₀ := by
  classical
  rcases hmem with ⟨P, rfl⟩
  have hS_ne : Nonempty (AdmissibleCurveMeasure K M Lmax Γ₀ M₀) := by
    by_contra h_empty
    have h1 := measure_univ (μ := (P : Measure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀)))
    simp [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h_empty)] at h1
  obtain ⟨p₀⟩ := hS_ne; obtain ⟨t₀, ht₀⟩ := p₀.val.1.dom_nonempty
  have : Nonempty (Icc (0 : ℝ) Lmax) := ⟨⟨t₀, p₀.val.1.dom_subset ht₀⟩⟩
  let x₀ : K := p₀.val.1.toFun ⟨t₀, ht₀⟩
  let P_prod : Measure (BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax)) :=
    (P : Measure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀)).map Subtype.val
  have hP_prod_S : ∀ᵐ p ∂P_prod, p ∈ AdmissibleCurveMeasure K M Lmax Γ₀ M₀ := by
    rw [ae_iff]; change P_prod (AdmissibleCurveMeasure K M Lmax Γ₀ M₀)ᶜ = 0
    rw [Measure.map_apply measurable_subtypeVal
      (isClosed_admissibleCurveMeasure hΓ₀ M₀).measurableSet.compl]; simp
  let κ : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax) →
      Measure (BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax) :=
    fun p ↦ (Measure.dirac p.1).prod (p.2 : Measure (Icc (0 : ℝ) Lmax))
  have hκ_meas : Measurable κ := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prod.symm
      isPiSystem_prod ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    simp_rw [κ, Measure.prod_prod]
    exact ((Measure.measurable_coe hu).comp (Measure.measurable_dirac.comp measurable_fst)).mul
      ((Measure.measurable_coe hv).comp (measurable_subtypeVal.comp measurable_snd))
  let Q : Measure (BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax) := P_prod.bind κ
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]; simp [κ]⟩
  have hQ_fst_Γ₀ : ∀ᵐ γ ∂Q.fst, γ ∈ Γ₀ := by
    rw [ae_iff]; change Q.fst Γ₀ᶜ = 0
    rw [Measure.fst_apply hΓ₀.measurableSet.compl,
      show Prod.fst ⁻¹' Γ₀ᶜ = Γ₀ᶜ ×ˢ Set.univ from by ext ⟨_, _⟩; simp,
      Measure.bind_apply (hΓ₀.measurableSet.compl.prod MeasurableSet.univ) hκ_meas.aemeasurable]
    refine (lintegral_eq_zero_iff
      ((Measure.measurable_coe (hΓ₀.measurableSet.compl.prod MeasurableSet.univ)).comp
        hκ_meas)).mpr ?_
    filter_upwards [hP_prod_S] with p hp; simp [κ, Measure.prod_prod, hp.1]
  have hQ_dom : ∀ᵐ γ ∂Q.fst,
      (Q.condKernel γ) {t : Icc (0 : ℝ) Lmax | (t : ℝ) ∈ γ.dom}ᶜ = 0 := by
    let E_c : Set (BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax) := {q | (q.2 : ℝ) ∈ q.1.dom}ᶜ
    have hE_c : MeasurableSet E_c := (isClosed_incidenceLocus M Lmax).measurableSet.compl
    have h_eq_c : (fun γ ↦ Q.condKernel γ {t | (γ, t) ∈ E_c}) =
        fun γ ↦ ∫⁻ t, E_c.indicator
          (1 : BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax → ℝ≥0∞) (γ, t) ∂(Q.condKernel γ) :=
      funext fun γ ↦ by
        rw [show (fun t ↦ E_c.indicator
            (1 : BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax → ℝ≥0∞) (γ, t)) =
            (Prod.mk γ ⁻¹' E_c).indicator 1 from funext fun t ↦ by simp [Set.indicator_apply],
          lintegral_indicator (hE_c.preimage measurable_prodMk_left)]; simp; rfl
    have hmeas_c : Measurable fun γ ↦ Q.condKernel γ {t | (γ, t) ∈ E_c} :=
      h_eq_c ▸ Measurable.lintegral_kernel_prod_right' (κ := Q.condKernel)
        (measurable_const.indicator hE_c)
    refine (lintegral_eq_zero_iff hmeas_c).mp ?_
    rw [Measure.lintegral_condKernel_mem hE_c, Measure.bind_apply hE_c hκ_meas.aemeasurable]
    refine (lintegral_eq_zero_iff ((Measure.measurable_coe hE_c).comp hκ_meas)).mpr ?_
    filter_upwards [hP_prod_S] with p hp
    dsimp only [Function.comp_apply, Pi.zero_apply, κ]
    rw [Measure.prod_apply hE_c, lintegral_dirac' _ (measurable_measure_prodMk_left hE_c)]
    simpa [E_c, Set.preimage] using ae_iff.mp (ae_mem_dom_of_mem_admissible hp)
  have hQ_le_vol := condKernel_le_iccRef hP_prod_S rfl hκ_meas rfl
  let ν₀ : BoundedBiLipCurve K M Lmax → Measure K :=
    fun γ ↦ (Q.condKernel γ).map (evalCurve x₀ ∘ Prod.mk γ)
  have hν₀_ac : ∀ᵐ γ ∂Q.fst, ν₀ γ ≪ (μH[1]).restrict γ.image := by
    filter_upwards [hQ_dom, hQ_le_vol] with γ hdom hvol
    refine Measure.AbsolutelyContinuous.mk fun B hB hB_H1 ↦ ?_
    dsimp only [ν₀]
    rw [Measure.map_apply ((measurable_evalCurve x₀).comp measurable_prodMk_left) hB]
    have h_eq : Q.condKernel γ {t | evalCurve x₀ (γ, t) ∈ B} =
        Q.condKernel γ {t : Icc (0 : ℝ) Lmax | (t : ℝ) ∈ γ.dom ∧ γ.extendFun t ∈ B} :=
      measure_congr (Filter.eventuallyEqSet_iff.mpr <| (ae_iff.mpr hdom).mono fun t ht ↦ by
        have ht' : (t : ℝ) ∈ γ.dom := ht
        simp [evalCurve, ht', γ.extendFun_apply ht'])
    change Q.condKernel γ {t | evalCurve x₀ (γ, t) ∈ B} = 0; rw [h_eq]
    change Q.condKernel γ (Subtype.val ⁻¹' (γ.dom ∩ γ.extendFun ⁻¹' B)) = 0
    rw [← Measure.map_apply measurable_subtypeVal
      (γ.dom_isCompact.isClosed.measurableSet.inter (γ.measurable_extendFun hB))]
    refine nonpos_iff_eq_zero.mp ((hvol _).trans ?_)
    rw [smul_apply, smul_eq_mul, Set.inter_comm,
      ← Measure.restrict_apply' γ.dom_isCompact.isClosed.measurableSet,
      ← Measure.map_apply γ.measurable_extendFun hB]
    exact (mul_le_mul_right (γ.map_volume_le_hausdorffMeasure B) _).trans (by simp [hB_H1])
  let ν_total : Measure K := Q.map (evalCurve x₀)
  have hν_prob : IsProbabilityMeasure ν_total :=
    (Measure.isProbabilityMeasure_map_iff (measurable_evalCurve x₀).aemeasurable).mpr hQ_prob
  have hν_sf : SFinite ν_total := inferInstance
  have : ν_total.HaveLebesgueDecomposition μ :=
    @Measure.haveLebesgueDecomposition_of_sigmaFinite _ _ ν_total μ hν_sf inferInstance
  have hν_total_le : ν_total ≤ (ENNReal.ofReal Mwt) • μ := by
    have : IsFiniteMeasure ((ENNReal.ofReal Mwt) • μ) :=
      ⟨by simp [ENNReal.mul_lt_top, measure_lt_top]⟩
    refine measure_le_of_forall_integral_le fun f hf ↦ ?_
    have h_int_eq : ∫ x, f x ∂ν_total = curveBarycenter P f := by
      have hf_int : Integrable f ν_total :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1 : ENNReal.ofReal (∫ x, f x ∂ν_total) = ENNReal.ofReal (curveBarycenter P f) := by
        let F_eval : BoundedBiLipCurve K M Lmax × Icc (0 : ℝ) Lmax → ℝ≥0∞ :=
          fun q ↦ ENNReal.ofReal (f (evalCurve x₀ q))
        have hF_meas : Measurable F_eval :=
          ENNReal.continuous_ofReal.measurable.comp
            (f.continuous.measurable.comp (measurable_evalCurve x₀))
        have h_map : ∫⁻ x, ENNReal.ofReal (f x) ∂ν_total = ∫⁻ q, F_eval q ∂(P_prod.bind κ) :=
          lintegral_map (ENNReal.continuous_ofReal.measurable.comp f.continuous.measurable)
            (measurable_evalCurve x₀)
        rw [ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun x ↦ hf x),
          curveBarycenter_apply,
          ofReal_integral_eq_lintegral_ofReal (integrable_curvePushforward P f)
            (Eventually.of_forall fun p ↦ by
              change 0 ≤ curvePushforward p.val f
              rw [curvePushforward_apply]; exact integral_nonneg fun _ ↦ hf _),
          h_map, Measure.lintegral_bind hκ_meas.aemeasurable hF_meas.aemeasurable]
        have hm := (Measure.measurable_lintegral hF_meas).comp hκ_meas
        change ∫⁻ p, ((fun μ ↦ ∫⁻ q, F_eval q ∂μ) ∘ κ) p ∂P_prod = _
        rw [lintegral_map hm measurable_subtypeVal]
        refine lintegral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        simp only [Function.comp_apply, κ]
        rw [lintegral_prod _ hF_meas.aemeasurable, lintegral_dirac' _ (by fun_prop)]
        have h_ae : ∀ᵐ t : Icc (0 : ℝ) Lmax ∂(p.val.2 : Measure _),
            evalCurve x₀ (p.val.1, t) = p.val.1.extendFun t :=
          (ae_mem_dom_of_mem_admissible p.property).mono fun t ht ↦ by
            simp [evalCurve, ht, p.val.1.extendFun_apply ht]
        dsimp only [F_eval]
        rw [lintegral_congr_ae (h_ae.mono fun t ht ↦ by rw [ht]),
          ← ofReal_integral_eq_lintegral_ofReal (integrable_comp_extendFun p.val f)
            (Eventually.of_forall fun _ ↦ hf _), curvePushforward_apply]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ hf x) (by
        rw [curveBarycenter_apply]
        exact integral_nonneg fun p ↦ by
          rw [curvePushforward_apply]; exact integral_nonneg fun _ ↦ hf _)).mp h1
    rw [h_int_eq]; calc curveBarycenter P f ≤ Mwt * ∫ x, f x ∂μ := hle f hf
      _ = ∫ x, f x ∂((ENNReal.ofReal Mwt) • μ) := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal hMwt, smul_eq_mul]
  have hν_ac : ν_total ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦
    nonpos_iff_eq_zero.mp ((hν_total_le s).trans (by simp [hs]))
  let g : K → ℝ≥0∞ := ν_total.rnDeriv μ
  have hg_meas : Measurable g := Measure.measurable_rnDeriv ν_total μ
  have hg_wd : μ.withDensity g = ν_total := Measure.withDensity_rnDeriv_eq ν_total μ hν_ac
  have hg_lt_top : ∀ᵐ x ∂μ, g x < ⊤ := ae_lt_top hg_meas
    (by rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hg_wd]; simp)
  let A : Set K := {x | 0 < g x ∧ g x < ⊤}
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const hg_meas).inter (measurableSet_lt hg_meas measurable_const)
  have hA_pos : 0 < μ A := by
    by_contra h0
    have hnotA : ∀ᵐ x ∂μ, ¬(0 < g x ∧ g x < ⊤) :=
      ae_iff.mpr (by simpa [A, lt_top_iff_ne_top] using nonpos_iff_eq_zero.mp (not_lt.mp h0))
    have hae0 : ∀ᵐ x ∂μ, g x = 0 := by
      filter_upwards [hg_lt_top, hnotA] with x hlt hn
      by_contra hne; exact hn ⟨pos_iff_ne_zero.mpr hne, hlt⟩
    have h1 : ν_total Set.univ = 0 := by
      rw [← hg_wd, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_congr_ae hae0, lintegral_zero]
    simp at h1
  let E_null : Set (BoundedBiLipCurve K M Lmax) :=
    toMeasurable Q.fst {γ | ¬ ν₀ γ ≪ (μH[1]).restrict γ.image}
  have hE_null_meas : MeasurableSet E_null := measurableSet_toMeasurable _ _
  have hE_null_zero : Q.fst E_null = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hν₀_ac
  let w : K → ℝ≥0∞ := fun x ↦ if x ∈ A then (g x)⁻¹ else 0
  have hw_meas : Measurable w := Measurable.ite hA_meas hg_meas.inv measurable_const
  let slice : BoundedBiLipCurve K M Lmax → Measure K :=
    fun γ ↦ if γ ∈ E_null then 0 else (ν₀ γ).withDensity w
  have hslice_eq (B : Set K) (hB : MeasurableSet B) (γ : BoundedBiLipCurve K M Lmax)
      (hγ : γ ∉ E_null) :
      slice γ B = ∫⁻ t, B.indicator w (evalCurve x₀ (γ, t)) ∂(Q.condKernel γ) := by
    simp only [slice, hγ, ↓reduceIte, withDensity_apply _ hB, ν₀, ← lintegral_indicator hB]
    rw [lintegral_map (hw_meas.indicator hB)
      ((measurable_evalCurve x₀).comp measurable_prodMk_left)]; rfl
  refine ⟨A,
    { prob := Q.fst, isProbabilityMeasure_prob := inferInstance, slice := slice
      absolutelyContinuous_slice := fun γ ↦ by
        by_cases hγ : γ ∈ E_null
        · simp [slice, hγ]
        · simp only [slice, hγ, ↓reduceIte]
          exact (withDensity_absolutelyContinuous (ν₀ γ) w).trans
            (by by_contra hc; exact hγ (subset_toMeasurable _ _ hc))
      measurable_slice_apply := fun B hB ↦ by
        have heq : (fun γ ↦ slice γ B) = fun γ ↦ if γ ∈ E_null then 0 else
            ∫⁻ t, B.indicator w (evalCurve x₀ (γ, t)) ∂(Q.condKernel γ) := by
          ext γ; by_cases hγ : γ ∈ E_null
          · simp [slice, hγ]
          · simp only [hγ, ↓reduceIte]; exact hslice_eq B hB γ hγ
        rw [heq]; exact Measurable.ite hE_null_meas measurable_const
          (Measurable.lintegral_kernel_prod_right' (κ := Q.condKernel)
            ((hw_meas.indicator hB).comp (measurable_evalCurve x₀)))
      lintegral_slice_eq := fun B hB ↦ by
        have hae_null : ∀ᵐ γ ∂Q.fst, γ ∉ E_null := by
          rw [ae_iff]; change Q.fst E_nullᶜᶜ = 0; rw [compl_compl]; exact hE_null_zero
        have h_cond := Measure.lintegral_condKernel (ρ := Q)
          ((hw_meas.indicator hB).comp (measurable_evalCurve x₀))
        dsimp only [Function.comp_apply] at h_cond
        rw [lintegral_congr_ae (hae_null.mono fun γ hγ ↦ hslice_eq B hB γ hγ), h_cond,
          ← lintegral_map (hw_meas.indicator hB) (measurable_evalCurve x₀)]
        change ∫⁻ x, B.indicator w x ∂ν_total = μ (A ∩ B)
        rw [← hg_wd, lintegral_withDensity_eq_lintegral_mul _ hg_meas (hw_meas.indicator hB)]
        have h_pt : (fun x ↦ g x * B.indicator w x) = (A ∩ B).indicator 1 := by
          ext x; by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A
          · simp [hxB, hxA, w, ENNReal.mul_inv_cancel hxA.1.ne' hxA.2.ne]
          · have hzt : g x = 0 ∨ g x = ⊤ := by
              by_contra hc; push Not at hc
              exact hxA ⟨pos_iff_ne_zero.mpr hc.1, lt_top_iff_ne_top.mpr hc.2⟩
            rcases hzt with h0 | htop
            · simp [hxB, hxA, w, h0]
            · simp [hxB, hxA, w, htop]
          · simp [hxB, hxA]
          · simp [hxB, hxA]
        change ∫⁻ x, g x * B.indicator w x ∂μ = μ (A ∩ B)
        rw [h_pt, lintegral_indicator (hA_meas.inter hB)]; simp },
    hA_meas, hA_pos, hQ_fst_Γ₀⟩

/-! ### Part 3: Hahn–Banach Separation Dichotomy and Length-Free Upgrade -/

private lemma exists_admissible_of_volume_ge {M Lmax : ℝ}
    (Γ₀ : Set (BoundedBiLipCurve K M Lmax)) {M₀ : ℝ≥0}
    {γ : BoundedBiLipCurve K M Lmax} (hγ : γ ∈ Γ₀) (h_ge : (M₀ : ℝ≥0∞)⁻¹ ≤ volume γ.dom) :
    ∃ p : BoundedBiLipCurve K M Lmax × ProbabilityMeasure (Icc (0 : ℝ) Lmax),
      p ∈ AdmissibleCurveMeasure K M Lmax Γ₀ M₀ ∧ p.1 = γ := by
  have hvol_pos : 0 < volume γ.dom := lt_of_lt_of_le (ENNReal.inv_pos.mpr ENNReal.coe_ne_top) h_ge
  have hvol_top : volume γ.dom ≠ ⊤ := γ.dom_isCompact.measure_lt_top.ne
  let σ_real : Measure ℝ := (volume γ.dom)⁻¹ • volume.restrict γ.dom
  let σ : Measure (Icc (0 : ℝ) Lmax) := σ_real.comap Subtype.val
  have hσ_icc_prob : IsProbabilityMeasure σ := ⟨by
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ ↦ measurableSet_image_icc) _
        MeasurableSet.univ, Set.image_univ, Subtype.range_coe, smul_apply, smul_eq_mul,
      Measure.restrict_apply isClosed_Icc.measurableSet, Set.inter_comm (Icc 0 Lmax),
      Set.inter_eq_left.mpr γ.dom_subset]
    exact ENNReal.inv_mul_cancel hvol_pos.ne' hvol_top⟩
  refine ⟨(γ, ⟨σ, hσ_icc_prob⟩), ⟨hγ, ?_, ?_⟩, rfl⟩
  · change (σ.map Subtype.val) γ.dom = 1
    rw [(MeasurableEmbedding.subtypeVal isClosed_Icc.measurableSet).map_comap, Subtype.range_coe,
      Measure.restrict_apply γ.dom_isCompact.isClosed.measurableSet,
      Set.inter_eq_left.mpr γ.dom_subset]
    dsimp only [σ_real]; simp [ENNReal.inv_mul_cancel hvol_pos.ne' hvol_top]
  · change σ.map Subtype.val ≤ (M₀ : ℝ≥0∞) • volume
    rw [(MeasurableEmbedding.subtypeVal isClosed_Icc.measurableSet).map_comap, Subtype.range_coe]
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    calc (σ_real.restrict (Icc 0 Lmax)) s ≤ σ_real s := Measure.restrict_le_self s
      _ ≤ (volume γ.dom)⁻¹ * volume s := by
          dsimp only [σ_real]; simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
          gcongr; exact Set.inter_subset_left
      _ ≤ (M₀ : ℝ≥0∞) * volume s := by gcongr; exact ENNReal.inv_le_iff_inv_le.mpr h_ge

/-- **Bate's Hahn–Banach Alberti Separation Dichotomy**: on a compact metric space $K$ with finite
Borel measure $\mu$, closed curve cone $\Gamma_0$, and bounds $M_0 \ge 0$ (with $0^{-1} = \infty$)
and $M_{\mathrm{wt}} > 0$, either a positive-measure Borel piece of $\mu$ admits a
`[1, M]`-bi-Lipschitz Alberti representation supported on $\Gamma_0$, or there exists a compact set
$F \subseteq K$ with $\mu(K \setminus F) < M_{\mathrm{wt}}^{-1}$ containing no fragment
$\gamma \in \Gamma_0$ of domain measure $\mathcal{L}^1(\mathrm{dom}\,\gamma) \ge M_0^{-1}$. -/
theorem hahnBanach_alberti_dichotomy [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] (M Lmax : ℝ)
    (Γ₀ : Set (BoundedBiLipCurve K M Lmax)) (hΓ₀ : IsClosed Γ₀)
    (M₀ : ℝ≥0) {Mwt : ℝ} (hMwt : 0 < Mwt) :
    (∃ (A : Set K) (𝒜 : BoundedBiLipAlbertiRep μ A M Lmax),
      MeasurableSet A ∧ 0 < μ A ∧ ∀ᵐ γ ∂𝒜.prob, γ ∈ Γ₀) ∨
    (∃ F : Set K, IsCompact F ∧ μ Fᶜ < ENNReal.ofReal Mwt⁻¹ ∧
      ∀ γ ∈ Γ₀, γ.image ⊆ F → volume γ.dom < (M₀ : ℝ≥0∞)⁻¹) := by
  by_cases hne : (AdmissibleCurveMeasure K M Lmax Γ₀ M₀).Nonempty
  · let A_dual : Set (WeakDual ℝ C(K, ℝ)) :=
      {ν | ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ ν f ∧ ν f ≤ Mwt * ∫ x, f x ∂μ}
    have hA_conv : Convex ℝ A_dual := fun ν₁ hν₁ ν₂ hν₂ a b ha hb hab f hf ↦
      ⟨add_nonneg (mul_nonneg ha (hν₁ f hf).1) (mul_nonneg hb (hν₂ f hf).1), by
        calc a * ν₁ f + b * ν₂ f ≤ a * (Mwt * ∫ x, f x ∂μ) + b * (Mwt * ∫ x, f x ∂μ) := by
              gcongr; exacts [(hν₁ f hf).2, (hν₂ f hf).2]
          _ = Mwt * ∫ x, f x ∂μ := by rw [← add_mul, hab, one_mul]⟩
    have hA_closed : IsClosed A_dual := by
      have heq : A_dual = ⋂ f : {f : C(K, ℝ) // 0 ≤ f},
          {ν : WeakDual ℝ C(K, ℝ) | ν f.val ∈ Icc 0 (Mwt * ∫ x, f.val x ∂μ)} := by
              ext ν; simp [A_dual]
      rw [heq]; exact isClosed_iInter fun f ↦ isClosed_Icc.preimage
        (WeakDual.continuous_eval continuous_id f.val)
    by_cases h_inter : (albertiBarycenterHull K M Lmax Γ₀ M₀ ∩ A_dual).Nonempty
    · obtain ⟨lam, hlam_hull, hlam_A⟩ := h_inter
      exact Or.inl (exists_boundedBiLipAlbertiRep_of_mem_hull_le hΓ₀ hMwt.le μ hlam_hull
        fun f hf ↦ (hlam_A f hf).2)
    · have hdisj : Disjoint (albertiBarycenterHull K M Lmax Γ₀ M₀) A_dual :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h_inter)
      let _ : LocallyConvexSpace ℝ (WeakDual ℝ C(K, ℝ)) := WeakBilin.locallyConvexSpace
      obtain ⟨L, u₀, v₀, hL_hull, huv₀, hL_A⟩ := geometric_hahn_banach_compact_closed
        (convex_albertiBarycenterHull Γ₀ M₀) (isCompact_albertiBarycenterHull hΓ₀ M₀)
        hA_conv hA_closed hdisj
      obtain ⟨f₀, hf₀⟩ :=
        LinearMap.IsCompatibleDual.toStrongDual_surjective (WeakDual.pairing ℝ C(K, ℝ)) L
      let f : C(K, ℝ) := -f₀; let u : ℝ := -v₀; let v : ℝ := -u₀
      have h_eval (ν : WeakDual ℝ C(K, ℝ)) : ν f = -L ν := by
        have h1 : L ν = ν f₀ := (congrArg (fun g ↦ g ν) hf₀).symm; simp [f, h1]
      have hu_pos : 0 < u := by
        have hv₀ := hL_A 0 fun g hg ↦
          ⟨le_rfl, mul_nonneg hMwt.le (integral_nonneg fun x ↦ hg x)⟩
        rw [map_zero] at hv₀; dsimp only [u]; linarith
      let α : ℝ := (u + v) / 2
      have hu_lt_v : u < v := by dsimp only [u, v]; linarith
      have hα_pos : 0 < α := by dsimp only [α]; linarith
      let F : Set K := {x : K | f x ≤ α}
      have hF_comp : IsCompact F := (isClosed_Iic.preimage f.continuous).isCompact
      refine Or.inr ⟨F, hF_comp, ?_, fun γ hγ hγF ↦ ?_⟩
      · let ν : WeakDual ℝ C(K, ℝ) :=
          (Mwt • (RadonSignedMeasure.ofMeasure (μ.restrict Fᶜ)).toContinuousMapDual).toWeakDual
        have hν_apply (g : C(K, ℝ)) : ν g = Mwt * ∫ x in Fᶜ, g x ∂μ := by
          change Mwt * (RadonSignedMeasure.ofMeasure (μ.restrict Fᶜ)).toContinuousMapDual g = _
          simp [RadonSignedMeasure.toContinuousMapDual_ofMeasure]
        have hν_mem : ν ∈ A_dual := fun g hg ↦ by
          rw [hν_apply g]
          refine ⟨mul_nonneg hMwt.le (setIntegral_nonneg hF_comp.isClosed.measurableSet.compl
            fun x _ ↦ hg x), mul_le_mul_of_nonneg_left (setIntegral_le_integral
              (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (Eventually.of_forall fun x ↦ hg x)) hMwt.le⟩
        have hν_lt : ν f < u := by
          have h1 := hL_A ν hν_mem; rw [h_eval ν]; dsimp only [u]; linarith
        have h_lb : α * (Mwt * (μ Fᶜ).toReal) ≤ ν f := by
          rw [hν_apply f, mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ hMwt.le
          calc α * (μ Fᶜ).toReal = ∫ _x in Fᶜ, α ∂μ := by simp [Measure.real_def, mul_comm]
            _ ≤ ∫ x in Fᶜ, f x ∂μ := setIntegral_mono_on
                ((continuous_const.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn)
                ((f.continuous.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).integrableOn)
                hF_comp.isClosed.measurableSet.compl fun _ hx ↦ (not_le.mp hx).le
        have h_real_lt : (μ Fᶜ).toReal < Mwt⁻¹ := by
          rw [← one_div, lt_div_iff₀' hMwt]
          exact (mul_lt_mul_iff_right₀ hα_pos).mp (by dsimp only [α] at *; linarith)
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ Fᶜ)]
        exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hMwt)).mpr h_real_lt
      · by_contra! h_ge
        obtain ⟨p, hp, rfl⟩ := exists_admissible_of_volume_ge Γ₀ hγ h_ge
        let P_dirac : ProbabilityMeasure (AdmissibleCurveMeasure K M Lmax Γ₀ M₀) :=
          ⟨Measure.dirac ⟨p, hp⟩, Measure.dirac.isProbabilityMeasure⟩
        have hp_hull : curvePushforward p ∈ albertiBarycenterHull K M Lmax Γ₀ M₀ :=
          ⟨P_dirac, DFunLike.ext _ _ fun φ ↦ by
            rw [curveBarycenter_apply]; exact integral_dirac _ _⟩
        have h_gt : v < curvePushforward p f := by
          have h1 := hL_hull (curvePushforward p) hp_hull; rw [h_eval]; dsimp only [v]; linarith
        have h_le : curvePushforward p f ≤ α := by
          rw [curvePushforward_apply]
          calc ∫ t : Icc (0 : ℝ) Lmax, f (p.1.extendFun t) ∂(p.2 : Measure _)
              ≤ ∫ _t : Icc (0 : ℝ) Lmax, α ∂(p.2 : Measure _) :=
                integral_mono_ae (integrable_comp_extendFun p f) (integrable_const α)
                  ((ae_mem_dom_of_mem_admissible hp).mono fun t ht ↦
                    hγF ⟨⟨t.val, ht⟩, by simp [p.1.extendFun_apply ht]⟩)
            _ = α := by simp
        dsimp only [α] at h_le; linarith
  · refine Or.inr ⟨Set.univ, isCompact_univ, ?_, fun γ hγ _ ↦ ?_⟩
    · simp [ENNReal.ofReal_pos.mpr (inv_pos.mpr hMwt)]
    · by_contra! h_ge
      obtain ⟨p, hp, _⟩ := exists_admissible_of_volume_ge Γ₀ hγ h_ge; exact hne ⟨p, hp⟩

/-- **Length-Free `[1, M]`-Bi-Lipschitz Curve Dichotomy**: if no positive-measure Borel subset of
$\mu$ admits a `[1, M]`-bi-Lipschitz Alberti representation for any $M \ge 1, L_{\max} \ge 0$, then
for every $\varepsilon > 0$ there is a compact set $F \subseteq K$ with
$\mu(K \setminus F) < \varepsilon$ containing no `[1, M]`-bi-Lipschitz curve fragment of positive
domain Lebesgue measure. -/
theorem exists_compact_no_boundedBiLipCurve_of_not_albertiRep [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hno : ∀ (M Lmax : ℝ), 1 ≤ M → 0 ≤ Lmax → ∀ (A : Set K), MeasurableSet A → 0 < μ A →
      ¬HasBoundedBiLipAlbertiRep μ A M Lmax) :
    ∃ F : Set K, IsCompact F ∧ μ Fᶜ < ENNReal.ofReal ε ∧
      ∀ (M Lmax : ℝ) (γ : BoundedBiLipCurve K M Lmax), γ.image ⊆ F → volume γ.dom = 0 := by
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hstep : ∀ n : ℕ, ∃ F : Set K,
      IsCompact F ∧ μ Fᶜ < ENNReal.ofReal (ε' * (2 : ℝ)⁻¹ ^ (n + 2)) ∧
        ∀ γ : BoundedBiLipCurve K ((2 : ℝ) ^ (Nat.unpair n).1) (((Nat.unpair n).2 : ℝ) + 1),
          γ.image ⊆ F →
            volume γ.dom < (((2 : ℝ≥0) ^ (Nat.unpair n).1 : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    intro n; let k := (Nat.unpair n).1; let m := (Nat.unpair n).2
    rcases hahnBanach_alberti_dichotomy μ ((2 : ℝ) ^ k) ((m : ℝ) + 1) Set.univ isClosed_univ
        ((2 : ℝ≥0) ^ k) (Mwt := (2 : ℝ) ^ (n + 2) / ε') (div_pos (by positivity) hε') with
      ⟨A, 𝒜, hA_meas, hA_pos, _⟩ | ⟨F, hF_comp, hF_meas, hF_no⟩
    · exact absurd ⟨𝒜⟩
        (hno _ _ (one_le_pow₀ (by norm_num)) (by positivity) A hA_meas hA_pos)
    · rw [inv_div, div_eq_mul_inv, ← inv_pow] at hF_meas
      exact ⟨F, hF_comp, hF_meas, fun γ hγF ↦ hF_no γ trivial hγF⟩
  choose F hF_comp hF_meas hF_no using hstep
  refine ⟨⋂ n : ℕ, F n, (hF_comp 0).of_isClosed_subset
    (isClosed_iInter fun n ↦ (hF_comp n).isClosed) (Set.iInter_subset _ 0), ?_, ?_⟩
  · have h_sum : Summable fun n : ℕ ↦ ε' * (2 : ℝ)⁻¹ ^ (n + 2) := by
      simp_rw [pow_add]
      exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).mul_left _
    have h_tsum_val : (∑' n : ℕ, ε' * (2 : ℝ)⁻¹ ^ (n + 2)) = ε' / 2 := by
      have hg : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 2)) = 1 / 2 := by
        simp_rw [pow_add, pow_two]; rw [tsum_mul_right, show (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = 2 by
          simpa [one_div] using tsum_geometric_two]; norm_num
      rw [tsum_mul_left, hg]; ring
    rw [Set.compl_iInter F]
    calc μ (⋃ n : ℕ, (F n)ᶜ) ≤ ∑' n : ℕ, μ (F n)ᶜ := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (ε' * (2 : ℝ)⁻¹ ^ (n + 2)) :=
          CompleteLattice.summable.tsum_le_tsum (fun n ↦ (hF_meas n).le) CompleteLattice.summable
      _ = ENNReal.ofReal (∑' n : ℕ, ε' * (2 : ℝ)⁻¹ ^ (n + 2)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h_sum).symm
      _ = ENNReal.ofReal (ε' / 2) := by rw [h_tsum_val]
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith [min_le_left ε 1])
  · intro M Lmax γ hγF; by_contra hne
    have hvol_pos : 0 < volume γ.dom := pos_iff_ne_zero.mpr hne
    have hvol_top : volume γ.dom < ⊤ :=
      (measure_mono γ.dom_subset).trans_lt isCompact_Icc.measure_lt_top
    have hreal_pos : 0 < (volume γ.dom).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_top.ne
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max 1 M) (volume γ.dom).toReal⁻¹)
      (by norm_num : (1 : ℝ) < 2)
    have hk_M : M ≤ (2 : ℝ) ^ k := (le_max_right 1 M).trans ((le_max_left _ _).trans hk.le)
    have hk_inv : ((2 : ℝ) ^ k)⁻¹ ≤ (volume γ.dom).toReal := by
      simpa using inv_anti₀ (inv_pos.mpr hreal_pos) ((le_max_right _ _).trans hk.le)
    obtain ⟨m, hm⟩ := exists_nat_ge Lmax; let n : ℕ := Nat.pair k m
    let γ' : BoundedBiLipCurve K ((2 : ℝ) ^ (Nat.unpair n).1) (((Nat.unpair n).2 : ℝ) + 1) :=
      { dom := γ.dom, dom_nonempty := γ.dom_nonempty, dom_isCompact := γ.dom_isCompact,
        dom_subset := fun t ht ↦
          ⟨(γ.dom_subset ht).1, (γ.dom_subset ht).2.trans (by simp [n]; linarith)⟩,
        toFun := γ.toFun, dist_ge := γ.dist_ge,
        dist_le := fun s t ↦ (γ.dist_le s t).trans
          (mul_le_mul_of_nonneg_right (by simp [n, hk_M]) (abs_nonneg _)) }
    have hge : (((2 : ℝ≥0) ^ (Nat.unpair n).1 : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ volume γ'.dom := by
      rw [← ENNReal.ofReal_toReal hvol_top.ne, show (Nat.unpair n).1 = k by simp [n],
        show (((2 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ k)⁻¹ by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_inv_of_pos (by positivity)]
          push_cast; rfl]
      exact ENNReal.ofReal_le_ofReal hk_inv
    exact not_lt_of_ge hge (hF_no n γ' (hγF.trans (Set.iInter_subset F n)))

/-! ### Part 4: `[Nontrivial]` Positive and Negative Witnesses on `[0, 1]` -/

section Witnesses

/-- Canonical unit-interval `[1, 1]`-bi-Lipschitz curve `t ↦ t` on `[0, 1] ⊆ ℝ`. -/
def unitIntervalBoundedBiLipCurve : BoundedBiLipCurve ℝ 1 1 where
  dom := Set.Icc 0 1; dom_nonempty := Set.nonempty_Icc.mpr zero_le_one
  dom_isCompact := isCompact_Icc; dom_subset _ ht := ht; toFun := Subtype.val
  dist_ge s t := by rw [Real.dist_eq]
  dist_le s t := by rw [Real.dist_eq, one_mul]

@[simp] lemma unitIntervalBoundedBiLipCurve_image :
    unitIntervalBoundedBiLipCurve.image = Set.Icc (0 : ℝ) 1 := by
  ext x; simp [BoundedBiLipCurve.image_def, unitIntervalBoundedBiLipCurve]

/-- Canonical single-curve `BoundedBiLipAlbertiRep` of Lebesgue measure on `[0, 1] ⊆ ℝ`. -/
noncomputable def volumeIccZeroOneBoundedBiLipAlbertiRep :
    BoundedBiLipAlbertiRep (volume : Measure ℝ) (Set.Icc 0 1) 1 1 := by
  classical
  let s₀ : BoundedBiLipCurve ℝ 1 1 → Measure ℝ :=
    fun γ ↦ if γ = unitIntervalBoundedBiLipCurve then volume.restrict (Set.Icc 0 1) else 0
  have hs₀_meas (B : Set ℝ) : Measurable (fun γ ↦ s₀ γ B) := by
    have heq : (fun γ ↦ s₀ γ B) = fun γ ↦ if γ = unitIntervalBoundedBiLipCurve
        then volume.restrict (Set.Icc 0 1) B else 0 := by ext γ; split_ifs <;> simp [s₀, *]
    rw [heq]
    exact Measurable.ite isClosed_singleton.measurableSet measurable_const measurable_const
  refine
    { prob := Measure.dirac unitIntervalBoundedBiLipCurve
      isProbabilityMeasure_prob := Measure.dirac.isProbabilityMeasure, slice := s₀
      absolutelyContinuous_slice := fun γ ↦ ?_, measurable_slice_apply := fun B _ ↦ hs₀_meas B
      lintegral_slice_eq := fun B hB ↦ ?_ }
  · by_cases h : γ = unitIntervalBoundedBiLipCurve
    · subst h
      simp only [s₀, ↓reduceIte, unitIntervalBoundedBiLipCurve_image, hausdorffMeasure_real]
      exact Measure.AbsolutelyContinuous.rfl
    · simp [s₀, h]
  · rw [lintegral_dirac' _ (hs₀_meas B)]; simp [s₀, Measure.restrict_apply hB, Set.inter_comm]

/-- `[Nontrivial]` positive witness: Lebesgue measure on `[0, 1] ⊆ ℝ` admits a
`BoundedBiLipAlbertiRep`. -/
theorem hasBoundedBiLipAlbertiRep_volume_Icc_zero_one :
    Nontrivial ℝ ∧ HasBoundedBiLipAlbertiRep (volume : Measure ℝ) (Set.Icc 0 1) 1 1 :=
  ⟨inferInstance, ⟨volumeIccZeroOneBoundedBiLipAlbertiRep⟩⟩

/-- `[Nontrivial]` negative witness: no Dirac point mass `δ_{x₀}` admits a
`BoundedBiLipAlbertiRep` on any subset `A` containing `x₀`, since `ℋ¹({x₀}) = 0`. -/
theorem not_hasBoundedBiLipAlbertiRep_dirac {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {x₀ : X} {A : Set X} (hx₀ : x₀ ∈ A) (M Lmax : ℝ) :
    ¬HasBoundedBiLipAlbertiRep (Measure.dirac x₀) A M Lmax := by
  rintro ⟨𝒜⟩
  have hh1 : ∀ γ : BoundedBiLipCurve X M Lmax, (μH[1]).restrict γ.image {x₀} = 0 :=
    fun γ ↦ nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ {x₀}).trans_eq (by
      have := Measure.nullSingletonClass_hausdorff X zero_lt_one; exact measure_singleton x₀))
  have hslice0 : ∀ γ, 𝒜.slice γ {x₀} = 0 := fun γ ↦ 𝒜.absolutelyContinuous_slice γ (hh1 γ)
  have h1 := 𝒜.lintegral_slice_eq {x₀} isClosed_singleton.measurableSet
  have hdirac : Measure.dirac x₀ (A ∩ {x₀}) = 1 :=
    Measure.dirac_apply_of_mem (⟨hx₀, rfl⟩ : x₀ ∈ A ∩ {x₀})
  simp [hslice0, hdirac] at h1

end Witnesses

end HullAndReconstruction

/-! ### Part 5: Curve Incidence, Slice Measurability, and Secant Differentiability -/

section SecantDifferentiability

/-- Joint Borel measurability of `ω ↦ κ ω {x | (ω, x) ∈ E}` for a family of finite measures
`κ : Ω → Measure K` measurable on fixed Borel sets `B : Set K`. -/
theorem measurable_prod_slice_apply {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K]
    (κ : Ω → Measure K) (hκ_meas : ∀ B : Set K, MeasurableSet B → Measurable fun ω ↦ κ ω B)
    (hκ_fin : ∀ ω : Ω, κ ω univ < ⊤) {E : Set (Ω × K)} (hE : MeasurableSet E) :
    Measurable fun ω ↦ κ ω {x | (ω, x) ∈ E} := by
  classical
  let κN (N : ℕ) (ω : Ω) : Measure K := if κ ω univ ≤ N then κ ω else 0
  have hκN_meas (N : ℕ) {B : Set K} (hB : MeasurableSet B) :
      Measurable fun ω ↦ κN N ω B := by
    have heq : (fun ω ↦ κN N ω B) = fun ω ↦ if κ ω univ ≤ N then κ ω B else 0 := by
      ext ω; dsimp only [κN]; split_ifs <;> simp
    rw [heq]
    exact Measurable.ite (measurableSet_le (hκ_meas univ .univ) measurable_const)
      (hκ_meas B hB) measurable_const
  have hκN_all (N : ℕ) : ∀ s : Set (Ω × K), MeasurableSet s →
      Measurable fun ω ↦ κN N ω {x | (ω, x) ∈ s} := by
    refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
      (by simp) ?_ ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      have heq : (fun ω ↦ κN N ω {x | (ω, x) ∈ A ×ˢ B}) =
          fun ω ↦ if ω ∈ A then κN N ω B else 0 := by
        ext ω; by_cases h : ω ∈ A
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; congr 1; ext x; simp [h]
        · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h]; simp [h]
      rw [heq]; exact Measurable.ite hA (hκN_meas N hB) measurable_const
    · intro s hs hmeas
      have hsub : ∀ ω, {x | (ω, x) ∈ sᶜ} = {x | (ω, x) ∈ s}ᶜ := fun _ ↦ rfl
      have hs_slice : ∀ ω, MeasurableSet {x | (ω, x) ∈ s} := fun ω ↦
        hs.preimage (measurable_const.prodMk measurable_id)
      have hfin : ∀ ω, κN N ω {x | (ω, x) ∈ s} ≠ ⊤ := fun ω ↦ by
        refine ne_top_of_le_ne_top (lt_of_le_of_lt ?_ (ENNReal.natCast_lt_top N)).ne
          (measure_mono (subset_univ _))
        dsimp only [κN]; split_ifs with h <;> [exact h; simp]
      have heq : (fun ω ↦ κN N ω {x | (ω, x) ∈ sᶜ}) =
          fun ω ↦ κN N ω univ - κN N ω {x | (ω, x) ∈ s} := by
        ext ω; rw [hsub ω, measure_compl (hs_slice ω) (hfin ω)]
      rw [heq]; exact (hκN_meas N .univ).sub hmeas
    · intro f hdisj hf hmeas
      have heq : (fun ω ↦ κN N ω {x | (ω, x) ∈ ⋃ i, f i}) =
          fun ω ↦ ∑' i, κN N ω {x | (ω, x) ∈ f i} := by
        ext ω
        have hset : {x | (ω, x) ∈ ⋃ i, f i} = ⋃ i, {x | (ω, x) ∈ f i} := by ext x; simp
        rw [hset, measure_iUnion]
        · intro i j hij; exact disjoint_left.mpr fun x hxi hxj ↦
            disjoint_left.mp (hdisj hij) hxi hxj
        · intro i; exact (hf i).preimage (measurable_const.prodMk measurable_id)
      rw [heq]; exact Measurable.tsum hmeas
  have hsup : (fun ω ↦ κ ω {x | (ω, x) ∈ E}) =
      fun ω ↦ ⨆ N : ℕ, κN N ω {x | (ω, x) ∈ E} := by
    ext ω; refine le_antisymm ?_ (iSup_le fun N ↦ by dsimp only [κN]; split_ifs <;> simp)
    obtain ⟨N, hN⟩ := exists_nat_ge (κ ω univ).toReal
    have hle : κ ω univ ≤ N := by
      rw [← ENNReal.ofReal_toReal (hκ_fin ω).ne]
      exact (ENNReal.ofReal_le_ofReal hN).trans (by simp)
    refine le_iSup_of_le N ?_; dsimp only [κN]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hle hn]
  rw [hsup]; exact Measurable.iSup fun N ↦ hκN_all N E hE

/-- Secant-approximation locus of `(γ, t)` where `f ∘ γ` has slope within `ρ` of `w` at scale
`1 / (m + 1)`. -/
def secantLocus {K : Type*} [MetricSpace K] {n : ℕ}
    (f : K → EuclideanSpace ℝ (Fin n)) (M Lmax : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (m : ℕ) : Set (BoundedBiLipCurve K M Lmax × ℝ) :=
  {p | p.2 ∈ p.1.dom ∧ ∀ t' ∈ p.1.dom, |t' - p.2| < 1 / ((m : ℝ) + 1) →
    ‖f (p.1.extendFun t') - f (p.1.extendFun p.2) - (t' - p.2) • w‖ ≤ ρ * |t' - p.2|}

@[simp, grind =]
lemma mem_secantLocus_iff {K : Type*} [MetricSpace K] {n : ℕ}
    {f : K → EuclideanSpace ℝ (Fin n)} {M Lmax : ℝ} {w : EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ} {m : ℕ} {p : BoundedBiLipCurve K M Lmax × ℝ} :
    p ∈ secantLocus f M Lmax w ρ m ↔ p.2 ∈ p.1.dom ∧ ∀ t' ∈ p.1.dom,
      |t' - p.2| < 1 / ((m : ℝ) + 1) →
      ‖f (p.1.extendFun t') - f (p.1.extendFun p.2) - (t' - p.2) • w‖ ≤ ρ * |t' - p.2| := Iff.rfl

/-- Closedness of the incidence locus `{(γ, t) | t ∈ γ.dom}`. -/
theorem isClosed_boundedBiLipCurve_incidence {K : Type*} [MetricSpace K] (M Lmax : ℝ) :
    IsClosed {p : BoundedBiLipCurve K M Lmax × ℝ | p.2 ∈ p.1.dom} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; rintro ⟨γ, t⟩ ht
  simp only [mem_compl_iff, mem_ofPred_eq] at ht
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp γ.dom_isCompact.isClosed.isOpen_compl t ht
  refine Filter.mem_of_superset (prod_mem_nhds
    (Metric.ball_mem_nhds γ (by positivity : 0 < δ / 3))
    (Metric.ball_mem_nhds t (by positivity : 0 < δ / 3))) ?_
  rintro ⟨γ', t'⟩ ⟨hγ', ht'⟩ ht_mem; dsimp only [mem_compl_iff, mem_ofPred_eq] at ht_mem
  obtain ⟨s, h1, _⟩ := γ.exists_graph_coord_lt (Metric.mem_ball.mp hγ') ⟨t', ht_mem⟩
  have h2 : |t' - t| < δ / 3 := by simpa [Real.dist_eq] using ht'
  refine hball (Metric.mem_ball.mpr ?_) s.property
  rw [Real.dist_eq]; have h3 := abs_sub_le (s : ℝ) t' t; rw [abs_sub_comm (s : ℝ) t'] at h3
  linarith

/-- Joint continuity of `(γ, t) ↦ γ.extendFun t` on the incidence locus `{(γ, t) | t ∈ γ.dom}`. -/
theorem continuousOn_extendFun_incidence {K : Type*} [MetricSpace K] (M Lmax : ℝ) :
    ContinuousOn (fun p : BoundedBiLipCurve K M Lmax × ℝ ↦ p.1.extendFun p.2)
      {p | p.2 ∈ p.1.dom} := by
  intro ⟨γ, t⟩ ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / (3 * (max 0 M + 2))
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (prod_mem_nhds
    (Metric.ball_mem_nhds γ (by positivity : 0 < δ))
    (Metric.ball_mem_nhds t (by positivity : 0 < δ)))) ?_
  rintro ⟨γ', t'⟩ ⟨(ht' : t' ∈ γ'.dom), hγ', ht'_ball⟩
  rw [Metric.mem_ball, Real.dist_eq] at ht'_ball
  obtain ⟨s, h1, h2⟩ := γ.exists_graph_coord_lt (Metric.mem_ball.mp hγ') ⟨t', ht'⟩
  have h3 : dist (γ.toFun s) (γ.toFun ⟨t, ht⟩) ≤ max 0 M * (2 * δ) := by
    refine (γ.lipschitzWith.dist_le_mul _ _).trans ?_
    simp only [Subtype.dist_eq, Real.dist_eq]
    refine mul_le_mul_of_nonneg_left ?_ (le_max_left 0 M)
    have := abs_sub_le (s : ℝ) t' t; rw [abs_sub_comm (s : ℝ) t'] at this; linarith
  have htri := dist_triangle (γ'.toFun ⟨t', ht'⟩) (γ.toFun s) (γ.toFun ⟨t, ht⟩)
  change dist (γ'.extendFun t') (γ.extendFun t) < ε
  rw [γ'.extendFun_apply ht', γ.extendFun_apply ht]
  calc dist (γ'.toFun ⟨t', ht'⟩) (γ.toFun ⟨t, ht⟩)
      < δ + max 0 M * (2 * δ) := by linarith
    _ < (3 * (max 0 M + 2)) * δ := by
        rw [show δ + max 0 M * (2 * δ) = (2 * max 0 M + 1) * δ by ring]
        gcongr; linarith [le_max_left 0 M]
    _ = ε := by dsimp only [δ]; field_simp

/-- Closedness of `secantLocus f M Lmax w ρ m` for continuous `f`. -/
theorem isClosed_secantLocus {K : Type*} [MetricSpace K] {n : ℕ}
    {f : K → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) (M Lmax : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (m : ℕ) :
    IsClosed (secantLocus f M Lmax w ρ m) := by
  refine IsSeqClosed.isClosed fun u p hu hp ↦ ?_
  rcases p with ⟨γ, t⟩
  have ht_dom : t ∈ γ.dom := (isClosed_boundedBiLipCurve_incidence M Lmax).mem_of_tendsto hp
    (Eventually.of_forall fun k ↦ (hu k).1)
  refine ⟨ht_dom, fun t' ht' hlt ↦ ?_⟩
  have hγ_tend : Tendsto (fun k ↦ (u k).1) atTop (𝓝 γ) :=
    continuous_fst.continuousAt.tendsto.comp hp
  have ht_tend : Tendsto (fun k ↦ (u k).2) atTop (𝓝 t) :=
    continuous_snd.continuousAt.tendsto.comp hp
  have h_eval_t :
      Tendsto (fun k ↦ f ((u k).1.extendFun (u k).2)) atTop (𝓝 (f (γ.extendFun t))) :=
    hf.continuousAt.tendsto.comp
      ((continuousOn_extendFun_incidence M Lmax (γ, t) ht_dom).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp
          (Eventually.of_forall fun k ↦ (hu k).1)))
  let δ (k : ℕ) : ℝ := dist γ (u k).1 + 1 / ((k : ℝ) + 1)
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    dsimp only [δ]
    simpa using (tendsto_iff_dist_tendsto_zero.mp hγ_tend |>.congr fun k ↦
      by rw [dist_comm]).add tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs_t hs_x using fun k ↦
    (u k).1.exists_graph_coord_lt (lt_add_of_le_of_pos le_rfl (by positivity :
      (0 : ℝ) < 1 / ((k : ℝ) + 1))) ⟨t', ht'⟩
  have hs_tend : Tendsto (fun k ↦ (s k : ℝ)) atTop (𝓝 t') := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hδ_tend
    simpa [δ, Real.dist_eq, abs_sub_comm] using (hs_t k).le
  have hsx_tend : Tendsto (fun k ↦ f ((u k).1.extendFun (s k : ℝ))) atTop
      (𝓝 (f (γ.extendFun t'))) := by
    refine hf.continuousAt.tendsto.comp (tendsto_iff_dist_tendsto_zero.mpr ?_)
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hδ_tend
    rw [(u k).1.extendFun_apply (s k).property, γ.extendFun_apply ht', dist_comm]
    exact (hs_x k).le
  have hev_lt : ∀ᶠ k in atTop, |(s k : ℝ) - (u k).2| < 1 / ((m : ℝ) + 1) :=
    ((hs_tend.sub ht_tend).abs.eventually (Iio_mem_nhds hlt))
  have h_lhs : Tendsto (fun k ↦
      ‖f ((u k).1.extendFun (s k : ℝ)) - f ((u k).1.extendFun (u k).2) -
        ((s k : ℝ) - (u k).2) • w‖) atTop
      (𝓝 ‖f (γ.extendFun t') - f (γ.extendFun t) - (t' - t) • w‖) :=
    ((hsx_tend.sub h_eval_t).sub ((hs_tend.sub ht_tend).smul tendsto_const_nhds)).norm
  have h_rhs : Tendsto (fun k ↦ ρ * |(s k : ℝ) - (u k).2|) atTop (𝓝 (ρ * |t' - t|)) :=
    tendsto_const_nhds.mul (hs_tend.sub ht_tend).abs
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (hev_lt.mono fun k hk ↦ (hu k).2 (s k : ℝ)
      (s k).property hk)

/-- Along any cone-directed bounded bi-Lipschitz curve fragment `γ`, Lebesgue-a.e. `t ∈ γ.dom`
lies in `secantLocus f M Lmax w ρ m` for some `w ∈ W` in a `(ρ / 2)`-net of the speed slice of
`albertiCone e σ`. -/
theorem ae_mem_iUnion_secantLocus {K : Type*} [MetricSpace K] {n : ℕ}
    {f : K → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzWith C_lip f)
    {M Lmax : ℝ} (γ : BoundedBiLipCurve K M Lmax) {e : EuclideanSpace ℝ (Fin n)} {σ δ_spd : ℝ}
    (hcone : ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      f (γ.toFun t) - f (γ.toFun s) ∈ albertiCone e σ)
    (hspd : ∀ s t : γ.dom, (s : ℝ) ≤ (t : ℝ) →
      δ_spd * ((t : ℝ) - (s : ℝ)) ≤ ⟪f (γ.toFun t) - f (γ.toFun s), e⟫_ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {W : Finset (EuclideanSpace ℝ (Fin n))}
    (hW_cov : {v : EuclideanSpace ℝ (Fin n) |
      v ∈ albertiCone e σ ∧ δ_spd ≤ ⟪v, e⟫_ℝ ∧ ‖v‖ ≤ (C_lip : ℝ) * max 0 M} ⊆
      ⋃ w ∈ W, ball w (ρ / 2)) :
    ∀ᵐ t : ℝ ∂volume.restrict γ.dom,
      ∃ (w : EuclideanSpace ℝ (Fin n)) (m : ℕ),
        w ∈ W ∧ (γ, t) ∈ secantLocus f M Lmax w ρ m := by
  let M_nn : ℝ≥0 := ⟨max 0 M, le_max_left 0 M⟩
  have hf_lip : LipschitzOnWith (C_lip * M_nn) (f ∘ γ.extendFun) γ.dom := by
    intro s hs t ht
    rw [Function.comp_apply, Function.comp_apply, γ.extendFun_apply hs, γ.extendFun_apply ht]
    refine (hf.edist_le_mul _ _).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Subtype.edist_eq] using γ.lipschitzWith.edist_le_mul ⟨s, hs⟩ ⟨t, ht⟩) (by simp)
  have hdiff := hf_lip.ae_differentiableWithinAt_real γ.dom_isCompact.isClosed.measurableSet
  have hdens := Besicovitch.ae_tendsto_measure_inter_div volume γ.dom
  rw [ae_restrict_iff' γ.dom_isCompact.isClosed.measurableSet] at hdiff hdens ⊢
  filter_upwards [hdiff, hdens] with t ht_diff ht_dens ht_dom
  have hhd := (ht_diff ht_dom).hasDerivWithinAt
  let v : EuclideanSpace ℝ (Fin n) := derivWithin (f ∘ γ.extendFun) γ.dom t
  have h_gt : ∀ k : ℕ, ∃ t' ∈ γ.dom, t < t' ∧ t' ≤ t + 1 / ((k : ℝ) + 1) := by
    have hev := (tendsto_order.mp (ht_dens ht_dom)).1 (3 / 4 : ℝ≥0∞)
      ((ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num))
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis_of_exists_gt ⟨1, zero_lt_one⟩).eventually_iff.mp hev
    intro k
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ_pos (by positivity : 0 < 1 / ((k : ℝ) + 1)))
    let r : ℝ := 1 / ((max N k : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have hr_le_k : r ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_max_right N k) 1)
    have hr_lt_δ : r < δ :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right (le_max_left N k) 1) :
          r ≤ 1 / ((N : ℝ) + 1)).trans_lt (hN.trans_le (min_le_left _ _))
    have hvol_gt := hδ ⟨hr_pos, hr_lt_δ⟩
    rw [show volume (closedBall t r) = ENNReal.ofReal (2 * r) by
      rw [Real.closedBall_eq_Icc, Real.volume_Icc]; ring_nf] at hvol_gt
    have hvol_pos : 0 < volume (γ.dom ∩ Ioc t (t + r)) := by
      have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp hvol_gt
      have hcov : γ.dom ∩ closedBall t r ⊆ Icc (t - r) t ∪ (γ.dom ∩ Ioc t (t + r)) := by
        intro s ⟨hs_dom, hs_cb⟩
        rw [mem_closedBall, Real.dist_eq, abs_sub_le_iff] at hs_cb
        rcases le_or_gt s t with hst | hts
        · exact Or.inl ⟨by linarith, hst⟩
        · exact Or.inr ⟨hs_dom, hts, by linarith⟩
      have h1 := (lt_of_lt_of_le hmul (measure_mono hcov)).trans_le (measure_union_le _ _)
      rw [Real.volume_Icc, show t - (t - r) = r by ring] at h1
      have hlt_add : (3 / 4 : ℝ≥0∞) * ENNReal.ofReal (2 * r) =
          ENNReal.ofReal r + ENNReal.ofReal (r / 2) := by
        rw [← ENNReal.ofReal_add hr_pos.le (by positivity)]
        have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4 : ℝ) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [h34, ← ENNReal.ofReal_mul (by norm_num)]; ring_nf
      rw [hlt_add] at h1
      exact pos_iff_ne_zero.mpr fun h0 ↦ by
        rw [h0, add_zero] at h1; exact not_le_of_gt h1 le_self_add
    have hne : (γ.dom ∩ Ioc t (t + r)).Nonempty :=
      ne_empty_iff_nonempty.mp fun h ↦ by simp [h] at hvol_pos
    obtain ⟨t', ht'_dom, ht'_lo, ht'_hi⟩ := hne
    exact ⟨t', ht'_dom, ht'_lo, ht'_hi.trans (by linarith)⟩
  choose tk htk_dom htk_gt htk_le using h_gt
  have htk_tend : Tendsto tk atTop (𝓝[γ.dom \ {t}] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat),
      Eventually.of_forall fun k ↦ ⟨htk_dom k, (htk_gt k).ne'⟩⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (htk_gt k))]; linarith [htk_le k]
  have hslope : Tendsto (fun k ↦ (tk k - t)⁻¹ • (f (γ.extendFun (tk k)) - f (γ.extendFun t)))
      atTop (𝓝 v) := by
    convert (hasDerivWithinAt_iff_tendsto_slope.mp hhd).comp htk_tend using 1
    ext k; simp [slope, vsub_eq_sub]
  have hv_cone : v ∈ albertiCone e σ := (isClosed_albertiCone e σ).mem_of_tendsto hslope
    (Eventually.of_forall fun k ↦ by
      rw [mem_albertiCone_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        (sub_pos.mpr (htk_gt k)).le), real_inner_smul_left, ← mul_assoc, mul_comm _ (tk k - t)⁻¹,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr (htk_gt k)).le)
      rw [γ.extendFun_apply (htk_dom k), γ.extendFun_apply ht_dom]
      exact hcone ⟨t, ht_dom⟩ ⟨tk k, htk_dom k⟩ (htk_gt k).le)
  have hv_spd : δ_spd ≤ ⟪v, e⟫_ℝ := (isClosed_Ici (a := δ_spd)).mem_of_tendsto
    (hslope.inner tendsto_const_nhds) (Eventually.of_forall fun k ↦ by
      rw [mem_Ici, real_inner_smul_left, γ.extendFun_apply (htk_dom k), γ.extendFun_apply ht_dom]
      have hs := hspd ⟨t, ht_dom⟩ ⟨tk k, htk_dom k⟩ (htk_gt k).le
      exact (le_inv_mul_iff₀ (sub_pos.mpr (htk_gt k))).mpr (by linarith))
  have hv_norm : ‖v‖ ≤ (C_lip : ℝ) * max 0 M :=
    (isClosed_Iic (a := (C_lip : ℝ) * max 0 M)).mem_of_tendsto hslope.norm
      (Eventually.of_forall fun k ↦ by
        rw [mem_Iic, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr (htk_gt k)).le),
          γ.extendFun_apply (htk_dom k), γ.extendFun_apply ht_dom,
          inv_mul_le_iff₀ (sub_pos.mpr (htk_gt k))]
        have h1 : ‖f (γ.toFun ⟨tk k, htk_dom k⟩) - f (γ.toFun ⟨t, ht_dom⟩)‖ ≤
            C_lip * dist (γ.toFun ⟨tk k, htk_dom k⟩) (γ.toFun ⟨t, ht_dom⟩) := by
          simpa [dist_eq_norm] using
            hf.dist_le_mul (γ.toFun ⟨tk k, htk_dom k⟩) (γ.toFun ⟨t, ht_dom⟩)
        have h2 : dist (γ.toFun ⟨tk k, htk_dom k⟩) (γ.toFun ⟨t, ht_dom⟩) ≤ max 0 M * (tk k - t) :=
          (γ.lipschitzWith.dist_le_mul ⟨tk k, htk_dom k⟩ ⟨t, ht_dom⟩).trans_eq (by
            simp only [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (htk_gt k))]
            rfl)
        calc ‖f (γ.toFun ⟨tk k, htk_dom k⟩) - f (γ.toFun ⟨t, ht_dom⟩)‖
            ≤ C_lip * (max 0 M * (tk k - t)) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 C_lip.val_nonneg)
          _ = (tk k - t) * ((C_lip : ℝ) * max 0 M) := by ring)
  obtain ⟨w, hwW, hvw⟩ := mem_iUnion₂.mp (hW_cov ⟨hv_cone, hv_spd, hv_norm⟩)
  have htend_der : Tendsto (fun t' : ℝ ↦
      ‖f (γ.extendFun t') - f (γ.extendFun t) - (t' - t) • v‖ / |t' - t|) (𝓝[γ.dom] t) (𝓝 0) := by
    have h0 := (hasDerivWithinAt_iff_tendsto.mp hhd).norm
    simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm, norm_sub_rev, abs_sub_comm] using h0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_order.mp htend_der).2 (ρ / 2) (half_pos hρ)))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
  refine ⟨w, m, hwW, ht_dom, fun t' ht'_dom hlt ↦ ?_⟩
  rcases eq_or_ne t' t with rfl | hne
  · simp
  · have h1 := hδ (by simpa [Real.dist_eq] using hlt.trans hm) ht'_dom
    have habs_pos : 0 < |t' - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have h2 : ‖f (γ.extendFun t') - f (γ.extendFun t) - (t' - t) • v‖ ≤ (ρ / 2) * |t' - t| :=
      (div_le_iff₀ habs_pos).mp h1.le
    have h3 : ‖(t' - t) • v - (t' - t) • w‖ ≤ (ρ / 2) * |t' - t| := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using (mem_ball.mp hvw).le)
        habs_pos.le
    calc ‖f (γ.extendFun t') - f (γ.extendFun t) - (t' - t) • w‖
        = ‖(f (γ.extendFun t') - f (γ.extendFun t) - (t' - t) • v) +
            ((t' - t) • v - (t' - t) • w)‖ := by congr 1; abel
      _ ≤ ‖f (γ.extendFun t') - f (γ.extendFun t) - (t' - t) • v‖ +
            ‖(t' - t) • v - (t' - t) • w‖ := norm_add_le _ _
      _ ≤ (ρ / 2) * |t' - t| + (ρ / 2) * |t' - t| := add_le_add h2 h3
      _ = ρ * |t' - t| := by ring

/-- Borel measurability of `γ.invParam : K → ℝ` for any bounded bi-Lipschitz curve fragment. -/
theorem measurable_boundedBiLipCurve_invParam {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {M Lmax : ℝ} (γ : BoundedBiLipCurve K M Lmax) : Measurable γ.invParam := by
  classical
  have hcont : Continuous (fun x : γ.image ↦ γ.invParam x.val) :=
    continuousOn_iff_continuous_domRestrict.mp γ.lipschitzOnWith_invParam.continuousOn
  have hemb : MeasurableEmbedding (Subtype.val : γ.image → K) :=
    MeasurableEmbedding.subtypeVal γ.isCompact_image.isClosed.measurableSet
  intro s hs
  have heq : γ.invParam ⁻¹' s =
      (Subtype.val '' ((fun x : γ.image ↦ γ.invParam x.val) ⁻¹' s)) ∪
        (if (0 : ℝ) ∈ s then γ.imageᶜ else ∅) := by
    ext x; simp only [mem_preimage, mem_union, mem_image, Subtype.exists]
    by_cases hx : x ∈ γ.image
    · refine ⟨fun h ↦ Or.inl ⟨x, hx, h, rfl⟩, ?_⟩
      rintro (⟨y, _, hy, rfl⟩ | h2); exacts [hy, by split_ifs at h2 <;> simp_all]
    · have h0 : γ.invParam x = 0 := γ.invParam_eq_zero_of_notMem hx
      split_ifs with h0s <;> simp [hx, h0, h0s]
  rw [heq]
  refine (hemb.measurableSet_image.mpr (hs.preimage hcont.measurable)).union ?_
  split_ifs; exacts [γ.isCompact_image.isClosed.measurableSet.compl, MeasurableSet.empty]

end SecantDifferentiability

end MeasureTheory
