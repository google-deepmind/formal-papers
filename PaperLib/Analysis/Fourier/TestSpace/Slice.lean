module

public import PaperLib.Analysis.Fourier.BochnerPlancherel

import PaperLib.Analysis.ODE.LebesgueGronwall
import PaperLib.Analysis.Sobolev.WeightedHardy
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Jointly Measurable Slicewise Bochner–Fourier Transforms and Evolution Integrals

On $(\alpha, \mu) \otimes (\beta, \nu)$ with $\sigma$-finite $\mu$ and $s$-finite $\nu$, any
$\mu$-almost-everywhere strongly measurable map into $L^q(\nu; H)$ ($1 \le q < \infty$) lifts to a
$(\mu \otimes \nu)$-almost-everywhere strongly measurable representative on $\alpha \times \beta$,
and conversely on a finite-dimensional real inner product space $E$ with second-countable $H$,
jointly measurable functions with $L^q$ slices define $\mu$-almost-everywhere strongly measurable
$L^q(E; H)$-valued maps. Composing with `MeasureTheory.Lp.bochnerPlancherelEquiv` yields canonical
jointly measurable slicewise Bochner–Fourier transforms, together with Bochner-to-pointwise
time-integral identification, the finite-interval $L^2$ Hardy inequality, $L^1$ Volterra uniqueness,
and the scalar $L^1$ variation-of-constants identity.

## Main declarations

* `MeasureTheory.exists_aestronglyMeasurable_prod_ae_eq_lp`, `MeasureTheory.sliceToLp`,
  `MeasureTheory.aestronglyMeasurable_sliceToLp`: jointly measurable section lifting and slice
  measurability.
* `MeasureTheory.sliceBochnerFourier`, `MeasureTheory.sliceBochnerFourierInv`: canonical jointly
  measurable slicewise forward and inverse Bochner–Fourier transforms, with Plancherel, Parseval,
  inversion, linearity, and absolute-continuity invariance.
* `MeasureTheory.integrableOn_sliceToLp_of_integrableOn_eLpNorm_two`,
  `MeasureTheory.ae_integrableOn_of_integrableOn_eLpNorm_two`,
  `MeasureTheory.setIntegral_sliceToLp_ae_eq_setIntegral_pointwise`,
  `MeasureTheory.ae_eq_setIntegral_Ioo_iff_ae_eq_sliceToLp`,
  `MeasureTheory.continuousOn_setIntegral_Ioo_sliceToLp`: Bochner $L^2$–pointwise time-integral
  identification and continuity on $[0, T']$.
* `MeasureTheory.lintegral_inv_sq_mul_setLIntegral_Ioo_sq_le`,
  `MeasureTheory.setIntegral_inv_sq_mul_sq_setIntegral_Ioo_le`,
  `MeasureTheory.ae_eq_zero_of_ae_eq_setIntegral_Ioo_mul`,
  `MeasureTheory.setIntegral_Ioo_cexp_setIntegral_mul_eq`: finite-interval $L^2$ Hardy inequality,
  $L^1$ Volterra uniqueness, and scalar $L^1$ variation-of-constants formula.

## Formalization notes

None.

## References

* Jae-Hwan Choi, Ildoo Kim, *Well-Posedness for Cauchy Problems with Singular Time-Measurable
  Pseudo-Differential Operators in Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces*,
  arXiv:2608.19717 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric MeasureTheory Real Set Topology
open scoped BigOperators ENNReal Function InnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Jointly Measurable Representation of $L^q$-Valued Maps and Slice Measurability -/

section SectionLift

private lemma simpleFunc_prod_aestronglyMeasurable
    {α β H : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup H]
    {q : ℝ≥0∞} {ν : Measure β} (μ : Measure α) (S : SimpleFunc α (Lp H q ν)) :
    AEStronglyMeasurable (fun p : α × β ↦ (S p.1 : β → H) p.2) (μ.prod ν) := by
  classical
  have hsum : (fun p : α × β ↦ (S p.1 : β → H) p.2) =
      ∑ y ∈ S.range, ((S ⁻¹' {y}) ×ˢ (univ : Set β)).indicator
        (fun p : α × β ↦ (y : β → H) p.2) := by
    ext ⟨t, x⟩; rw [Finset.sum_apply, Finset.sum_eq_single (S t)]
    · simp
    · intro y _ hy; simp [hy.symm]
    · exact fun hnot ↦ (hnot (SimpleFunc.mem_range_self S t)).elim
  rw [hsum]
  exact Finset.aestronglyMeasurable_sum S.range fun y _ ↦
    (Lp.aestronglyMeasurable y).comp_snd.indicator ((S.measurableSet_fiber y).prod .univ)

private lemma exists_aestronglyMeasurable_prod_ae_eq_lp_of_bounded
    {α β H : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [SFinite ν]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {F : α → Lp H q ν} (hF : StronglyMeasurable F) {M : ℝ} (hM : 0 ≤ M)
    (hF_le : ∀ t, ‖F t‖ ≤ M) :
    ∃ g : α × β → H, AEStronglyMeasurable g (μ.prod ν) ∧
      ∀ᵐ t ∂μ, (fun x ↦ g (t, x)) =ᵐ[ν] F t := by
  have hq1 : 1 ≤ q := Fact.out
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  let S : ℕ → SimpleFunc α (Lp H q ν) := hF.approxBounded M
  let G : ℕ → α × β → H := fun n p ↦ (S n p.1 : β → H) p.2
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) (μ.prod ν) :=
    fun n ↦ simpleFunc_prod_aestronglyMeasurable μ (S n)
  have hS_le : ∀ n t, ‖S n t‖ ≤ M := fun n t ↦ hF.norm_approxBounded_le hM n t
  have hS_tendsto : ∀ t, Tendsto (fun n ↦ S n t) atTop (𝓝 (F t)) :=
    fun t ↦ hF.tendsto_approxBounded_of_norm_le (hF_le t)
  have hG_memLp : ∀ n, MemLp (G n) q (μ.prod ν) := fun n ↦ by
    rw [memLp_iff_eLpNorm_of_ne_zero hq0, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hG_meas n)]
    have hbound : ∀ᵐ t ∂μ, ‖eLpNorm (fun x ↦ G n (t, x)) q ν‖ₑ ≤ ENNReal.ofReal M :=
      .of_forall fun t ↦ by
        rw [eNorm_eq_self, show eLpNorm (fun x ↦ G n (t, x)) q ν = ENNReal.ofReal ‖S n t‖ by
          rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]]
        exact ENNReal.ofReal_le_ofReal (hS_le n t)
    exact (eLpNorm_le_of_ae_eNorm_bound (hG_meas n).eLpNorm_prod_right hbound).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top μ univ)))
  let GLp : ℕ → Lp H q (μ.prod ν) := fun n ↦ (hG_memLp n).toLp (G n)
  have h_bound_pt : ∀ n t, ‖S n t - F t‖ₑ ^ q.toReal ≤ ENNReal.ofReal ((2 * M) ^ q.toReal) :=
    fun n t ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [hS_le n t, hF_le t])) hr_pos.le)
  have hdct : Tendsto (fun n ↦ ∫⁻ t, ‖S n t - F t‖ₑ ^ q.toReal ∂μ) atTop (𝓝 0) := by
    have hmeas_n : ∀ n, Measurable (fun t ↦ ‖S n t - F t‖ₑ ^ q.toReal) := fun n ↦ by
      borelize ↥(Lp H q ν); exact (((S n).stronglyMeasurable.sub hF).eNorm).pow_const _
    have hfin : (∫⁻ _ : α, ENNReal.ofReal ((2 * M) ^ q.toReal) ∂μ) ≠ ⊤ := by
      rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)
    have hlim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ ‖S n t - F t‖ₑ ^ q.toReal) atTop (𝓝 0) :=
      .of_forall fun t ↦ by
        have hsub : Tendsto (fun n ↦ S n t - F t) atTop (𝓝 0) := by
          simpa using (hS_tendsto t).sub_const (F t)
        have h0 : Tendsto (fun n ↦ ‖S n t - F t‖ₑ) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (continuous_eNorm.tendsto (0 : Lp H q ν)).comp hsub
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hr_pos] using
          (ENNReal.continuous_rpow_const (y := q.toReal).tendsto 0).comp h0
    simpa using tendsto_lintegral_of_dominated_convergence _ hmeas_n
      (fun n ↦ .of_forall (h_bound_pt n)) hfin hlim
  have hnorm_toreal : Tendsto (fun n ↦
      ((∫⁻ t, ‖S n t - F t‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal)).toReal) atTop (𝓝 0) := by
    have hpos_inv : 0 < 1 / q.toReal := one_div_pos.mpr hr_pos
    have hnorm_lim : Tendsto (fun n ↦
        (∫⁻ t, ‖S n t - F t‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal)) atTop (𝓝 0) := by
      have hrpow := (ENNReal.continuous_rpow_const (y := 1 / q.toReal).tendsto 0).comp hdct
      rwa [ENNReal.zero_rpow_of_pos hpos_inv] at hrpow
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnorm_lim
  let r : ℕ → ℝ := fun n ↦ ((∫⁻ t, ‖S n t - F t‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal)).toReal
  have hex : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ r n ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_toreal) ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨max k N, le_max_left _ _, ?_⟩
    have h1 := hN (max k N) (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1; exact h1.le
  choose φ hφ_ge hφ_le using hex
  have hGLp_dist : ∀ n m, ‖GLp n - GLp m‖ ≤ r n + r m := fun n m ↦ by
    have h_enorm : ‖GLp n - GLp m‖ₑ = eLpNorm (fun t ↦ ‖S n t - S m t‖ₑ) q μ := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _),
        eLpNorm_congr_ae ((hG_memLp n).coeFn_toLp.sub (hG_memLp m).coeFn_toLp),
        TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm ((hG_meas n).sub (hG_meas m))]
      refine eLpNorm_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [Pi.sub_apply]
      have hae : (fun x ↦ G n (t, x) - G m (t, x)) =ᵐ[ν] ⇑(S n t - S m t) :=
        (Lp.coeFn_sub (S n t) (S m t)).symm
      rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def]
    have h_tri : eLpNorm (fun t ↦ ‖S n t - S m t‖ₑ) q μ ≤
        eLpNorm (fun t ↦ ‖S n t - F t‖ₑ) q μ + eLpNorm (fun t ↦ ‖S m t - F t‖ₑ) q μ := by
      borelize ↥(Lp H q ν)
      let f₁ : α → Lp H q ν := fun t ↦ S n t - F t
      let f₂ : α → Lp H q ν := fun t ↦ F t - S m t
      have hm1 : AEStronglyMeasurable f₁ μ := ((S n).stronglyMeasurable.sub hF).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable f₂ μ := (hF.sub (S m).stronglyMeasurable).aestronglyMeasurable
      have hm3 : AEStronglyMeasurable (fun t ↦ S m t - F t) μ :=
        ((S m).stronglyMeasurable.sub hF).aestronglyMeasurable
      rw [show eLpNorm (fun t ↦ ‖S n t - S m t‖ₑ) q μ = eLpNorm (f₁ + f₂) q μ by
        rw [← eLpNorm_eNorm _ (hm1.add hm2)]
        exact eLpNorm_congr_ae (.of_forall fun t ↦ by simp [f₁, f₂])]
      refine (eLpNorm_add_le (f := f₁) (g := f₂) (μ := μ) hq1).trans_eq ?_
      rw [eLpNorm_eNorm _ hm1, ← eLpNorm_neg f₂,
        show -f₂ = fun t ↦ S m t - F t by ext t; simp [f₂], ← eLpNorm_eNorm _ hm3]
    have hr_eq : ∀ k, eLpNorm (fun t ↦ ‖S k t - F t‖ₑ) q μ =
        (∫⁻ t, ‖S k t - F t‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) := fun k ↦ by
      borelize ↥(Lp H q ν)
      have hmk : AEStronglyMeasurable (fun t ↦ ‖S k t - F t‖ₑ) μ :=
        (((S k).stronglyMeasurable.sub hF).eNorm).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmk]; simp [eNorm_eq_self]
    have hfin_k : ∀ k, (∫⁻ t, ‖S k t - F t‖ₑ ^ q.toReal ∂μ) ^ (1 / q.toReal) ≠ ⊤ := fun k ↦
      ENNReal.rpow_ne_top_of_nonneg (by positivity) <| ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (b := μ univ) (a := ENNReal.ofReal ((2 * M) ^ q.toReal))
          ENNReal.ofReal_ne_top (measure_ne_top μ univ))
        ((lintegral_mono (h_bound_pt k)).trans_eq (lintegral_const _))
    rw [hr_eq n, hr_eq m] at h_tri
    have h_tr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_k n, hfin_k m⟩)
      (h_enorm.le.trans h_tri)
    rwa [toReal_eNorm, ENNReal.toReal_add (hfin_k n) (hfin_k m)] at h_tr
  have hsub_cauchy : CauchySeq (fun k ↦ GLp (φ k)) := by
    refine cauchySeq_of_dist_le_of_summable (fun k ↦ 2 * (1 / 2 : ℝ) ^ k) (fun k ↦ ?_)
      (summable_geometric_two.mul_left 2)
    rw [dist_eq_norm_sub]
    calc ‖GLp (φ k) - GLp (φ (k + 1))‖ ≤ r (φ k) + r (φ (k + 1)) := hGLp_dist _ _
      _ ≤ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ (k + 1) := add_le_add (hφ_le k) (hφ_le (k + 1))
      _ ≤ (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k :=
          add_le_add le_rfl (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k))
      _ = 2 * (1 / 2 : ℝ) ^ k := by ring
  obtain ⟨gLp, hgLp⟩ := cauchySeq_tendsto_of_complete hsub_cauchy
  refine ⟨gLp, Lp.aestronglyMeasurable gLp, ?_⟩
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hgLp).exists_seq_tendsto_ae
  have hφψ_atTop : Tendsto (fun j ↦ φ (ψ j)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (hψ_mono.id_le j).trans (hφ_ge (ψ j))) tendsto_id
  filter_upwards [Measure.ae_ae_of_ae_prod hψ_ae,
    ae_all_iff.mpr fun j ↦ Measure.ae_ae_of_ae_prod (hG_memLp (φ (ψ j))).coeFn_toLp] with
    t ht_lim ht_coe
  obtain ⟨χ, hχ_mono, hχ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((hS_tendsto t).comp hφψ_atTop)).exists_seq_tendsto_ae
  filter_upwards [ht_lim, ae_all_iff.mpr ht_coe, hχ_ae] with x hx_lim hx_coe hx_F
  exact tendsto_nhds_unique ((hx_lim.comp hχ_mono.tendsto_atTop).congr fun i ↦ hx_coe (χ i)) hx_F

/-- **Jointly measurable section lifting for $L^q$-valued maps**: on a product of a $\sigma$-finite
measure space $(\alpha, \mu)$ and an $s$-finite measure space $(\beta, \nu)$, every
$\mu$-almost-everywhere strongly measurable map $F : \alpha \to L^q(\nu; H)$ ($1 \le q < \infty$)
admits a $(\mu \otimes \nu)$-almost-everywhere strongly measurable representative
$g : \alpha \times \beta \to H$ satisfying $g(t, \cdot) = F(t)$ $\nu$-almost everywhere for
$\mu$-almost every $t$. -/
theorem exists_aestronglyMeasurable_prod_ae_eq_lp
    {α β H : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SFinite ν]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {F : α → Lp H q ν} (hF : AEStronglyMeasurable F μ) :
    ∃ g : α × β → H, AEStronglyMeasurable g (μ.prod ν) ∧
      ∀ᵐ t ∂μ, (fun x ↦ g (t, x)) =ᵐ[ν] F t := by
  let F' : α → Lp H q ν := hF.mk F
  have hF'_sm : StronglyMeasurable F' := hF.stronglyMeasurable_mk
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let A : ℕ → Set α := fun k ↦ spanningSets μ (e k).1 ∩ {t | ‖F' t‖ ≤ ((e k).2 : ℝ)}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    borelize ↥(Lp H q ν)
    exact (measurableSet_spanningSets μ (e k).1).inter
      (measurableSet_le hF'_sm.norm.measurable measurable_const)
  have hA_iUnion : (⋃ k, A k) = univ := by
    ext t; simp only [mem_iUnion, mem_univ, iff_true]
    have ht_span : t ∈ ⋃ m, spanningSets μ m := by rw [iUnion_spanningSets]; trivial
    obtain ⟨m, hm⟩ := mem_iUnion.mp ht_span
    obtain ⟨M, hM⟩ := exists_nat_ge ‖F' t‖
    exact ⟨e.symm (m, M), by simp [A, hm, hM]⟩
  let D : ℕ → Set α := disjointed A
  have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed hA_meas
  have hD_sub : ∀ k, D k ⊆ A k := fun k ↦ disjointed_subset A k
  have hD_disj : Pairwise (Disjoint on D) := disjoint_disjointed A
  have hD_iUnion : (⋃ k, D k) = univ := by rw [iUnion_disjointed, hA_iUnion]
  have hcell : ∀ k : ℕ, ∃ gk : α × β → H,
      AEStronglyMeasurable gk ((μ.restrict (D k)).prod ν) ∧
      ∀ᵐ t ∂(μ.restrict (D k)), (fun x ↦ gk (t, x)) =ᵐ[ν] F' t := fun k ↦ by
    have : Fact (μ (D k) < ⊤) := ⟨lt_of_le_of_lt
      (measure_mono ((hD_sub k).trans inter_subset_left)) (measure_spanningSets_lt_top μ _)⟩
    let Fk : α → Lp H q ν := (D k).indicator F'
    have hFk_le : ∀ t, ‖Fk t‖ ≤ ((e k).2 : ℝ) := fun t ↦ by
      by_cases ht : t ∈ D k
      · rw [show Fk t = F' t from indicator_of_mem ht F']; exact ((hD_sub k) ht).2
      · rw [show Fk t = 0 from indicator_of_notMem ht F', norm_zero]; positivity
    obtain ⟨gk, hgk_meas, hgk_ae⟩ := exists_aestronglyMeasurable_prod_ae_eq_lp_of_bounded
      (μ := μ.restrict (D k)) hq_top (hF'_sm.indicator (hD_meas k)) (by positivity) hFk_le
    refine ⟨gk, hgk_meas, ?_⟩
    filter_upwards [hgk_ae, ae_restrict_mem (hD_meas k)] with t ht hmem
    rwa [indicator_of_mem hmem F'] at ht
  choose gk hgk_meas hgk_ae using hcell
  classical
  let g : α × β → H := fun p ↦ if h : ∃ k, p.1 ∈ D k then gk (Nat.find h) p else 0
  have hg_eq_on : ∀ k, ∀ p ∈ D k ×ˢ (univ : Set β), g p = gk k p := fun k p hp ↦ by
    have hex : ∃ j, p.1 ∈ D j := ⟨k, hp.1⟩
    have hfind : Nat.find hex = k := by
      by_contra hne; exact Disjoint.le_bot (hD_disj hne) ⟨Nat.find_spec hex, hp.1⟩
    simp only [g, hex, ↓reduceDIte, hfind]
  have hg_meas : AEStronglyMeasurable g (μ.prod ν) := by
    have hsum_meas : Measure.sum (fun k ↦ (μ.restrict (D k)).prod ν) = μ.prod ν := by
      have h1 : ∀ k, (μ.restrict (D k)).prod ν = (μ.prod ν).restrict (D k ×ˢ univ) :=
        fun k ↦ Measure.restrict_prod_eq_prod_univ (D k)
      simp_rw [h1]
      rw [← Measure.restrict_iUnion (fun i j hij ↦ Disjoint.set_prod_left (hD_disj hij) _ _)
          (fun k ↦ (hD_meas k).prod .univ),
        ← iUnion_prod_const, hD_iUnion, univ_prod_univ, Measure.restrict_univ]
    rw [← hsum_meas, aestronglyMeasurable_sum_measure_iff]
    intro k
    refine (hgk_meas k).congr ?_
    rw [Measure.restrict_prod_eq_prod_univ (D k)]
    filter_upwards [ae_restrict_mem ((hD_meas k).prod .univ)] with p hp using (hg_eq_on k p hp).symm
  refine ⟨g, hg_meas, ?_⟩
  have h_ae_F' : ∀ᵐ t ∂μ, (fun x ↦ g (t, x)) =ᵐ[ν] F' t := by
    rw [← Measure.restrict_univ (μ := μ), ← hD_iUnion,
      Measure.restrict_iUnion hD_disj hD_meas, Measure.ae_sum_iff]
    intro k
    filter_upwards [hgk_ae k, ae_restrict_mem (hD_meas k)] with t ht hmem
    exact ht.mono fun x hx ↦ (hg_eq_on k (t, x) ⟨hmem, trivial⟩).trans hx
  filter_upwards [h_ae_F', hF.ae_eq_mk] with t ht1 ht2 using ht1.trans (by rw [ht2])

/-- Canonical $L^q(\nu; H)$-valued slice map sending $t \in \alpha$ to the $L^q$ equivalence class
of $x \mapsto u(t, x)$ when that slice belongs to $L^q(\nu; H)$, and to $0$ otherwise. -/
def sliceToLp {α β H : Type*} [MeasurableSpace β] [NormedAddCommGroup H]
    (q : ℝ≥0∞) (ν : Measure β) (u : α × β → H) (t : α) : Lp H q ν :=
  @dite _ (MemLp (fun x ↦ u (t, x)) q ν) (Classical.propDecidable _)
    (fun h ↦ h.toLp (fun x ↦ u (t, x))) (fun _ ↦ 0)

/-- Definitional unfolding of `sliceToLp`. -/
theorem sliceToLp_def {α β H : Type*} [MeasurableSpace β] [NormedAddCommGroup H]
    (q : ℝ≥0∞) (ν : Measure β) (u : α × β → H) (t : α) :
    sliceToLp q ν u t =
      @dite _ (MemLp (fun x ↦ u (t, x)) q ν) (Classical.propDecidable _)
        (fun h ↦ h.toLp (fun x ↦ u (t, x))) (fun _ ↦ 0) := by
  unfold sliceToLp; rfl

@[simp, grind =]
theorem sliceToLp_of_memLp {α β H : Type*} [MeasurableSpace β] [NormedAddCommGroup H]
    {q : ℝ≥0∞} {ν : Measure β} {u : α × β → H} {t : α}
    (ht : MemLp (fun x ↦ u (t, x)) q ν) :
    sliceToLp q ν u t = ht.toLp (fun x ↦ u (t, x)) := by
  simp [sliceToLp_def, ht]

@[simp, grind =]
theorem sliceToLp_of_not_memLp {α β H : Type*} [MeasurableSpace β] [NormedAddCommGroup H]
    {q : ℝ≥0∞} {ν : Measure β} {u : α × β → H} {t : α}
    (ht : ¬ MemLp (fun x ↦ u (t, x)) q ν) :
    sliceToLp q ν u t = 0 := by
  simp [sliceToLp_def, ht]

/-- Almost-everywhere evaluation of `sliceToLp` on `MemLp` slices. -/
theorem coeFn_sliceToLp_of_memLp {α β H : Type*} [MeasurableSpace β] [NormedAddCommGroup H]
    {q : ℝ≥0∞} {ν : Measure β} {u : α × β → H} {t : α}
    (ht : MemLp (fun x ↦ u (t, x)) q ν) :
    (⇑(sliceToLp q ν u t) : β → H) =ᵐ[ν] fun x ↦ u (t, x) := by
  rw [sliceToLp_of_memLp ht]; exact ht.coeFn_toLp

/-- For a `MemLp` slice, the `eLpNorm` of `sliceToLp` equals the `eLpNorm` of the slice. -/
theorem eLpNorm_sliceToLp {α β H : Type*} [MeasurableSpace β] [NormedAddCommGroup H]
    {q : ℝ≥0∞} {ν : Measure β} {u : α × β → H} {t : α}
    (ht : MemLp (fun x ↦ u (t, x)) q ν) :
    eLpNorm (sliceToLp q ν u t) q ν = eLpNorm (fun x ↦ u (t, x)) q ν :=
  eLpNorm_congr_ae (coeFn_sliceToLp_of_memLp ht)

private lemma isTopologicalBasis_balls (X : Type*) [PseudoMetricSpace X] :
    TopologicalSpace.IsTopologicalBasis {s : Set X | ∃ (x : X) (r : ℝ), 0 < r ∧ s = ball x r} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨_, _, -, rfl⟩; exact isOpen_ball) fun x U hxU hU ↦ ?_
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
  exact ⟨ball x r, ⟨x, r, hr, rfl⟩, mem_ball_self hr, hrU⟩

/-- **Measurability of $L^q$ slice maps**: on a finite-dimensional real inner product space $E$
with Lebesgue measure and a second-countable normed group $H$, if $u : \alpha \times E \to H$ is
$(\mu \otimes \mathrm{d}x)$-almost-everywhere strongly measurable and $x \mapsto u(t, x)$ belongs to
$L^q(E; H)$ ($1 \le q < \infty$) for $\mu$-almost every $t$, then `sliceToLp q volume u` is
$\mu$-almost-everywhere strongly measurable into `Lp H q volume`. -/
theorem aestronglyMeasurable_sliceToLp
    {α E H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [SecondCountableTopology H]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {u : α × E → H} (hu : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) q volume) :
    AEStronglyMeasurable (sliceToLp q (volume : Measure E) u) μ := by
  have : Fact (q ≠ ⊤) := ⟨hq_top⟩
  borelize ↥(Lp H q (volume : Measure E))
  rw [aestronglyMeasurable_iff_aemeasurable]
  refine NullMeasurable.aemeasurable ?_
  have hbasis_borel : ‹MeasurableSpace (Lp H q (volume : Measure E))› =
      MeasurableSpace.generateFrom
        {s : Set (Lp H q (volume : Measure E)) | ∃ y r, 0 < r ∧ s = ball y r} :=
    BorelSpace.measurable_eq.trans
      (isTopologicalBasis_balls (Lp H q (volume : Measure E))).borel_eq_generateFrom
  change @Measurable (NullMeasurableSpace α μ) (Lp H q (volume : Measure E)) _ _
    (sliceToLp q (volume : Measure E) u)
  rw [hbasis_borel]
  refine measurable_generateFrom ?_
  rintro _ ⟨y, r, -, rfl⟩
  have h_diff_meas : AEStronglyMeasurable
      (fun t : α ↦ eLpNorm (fun x : E ↦ u (t, x) - y x) q volume) μ :=
    (hu.sub (Lp.aestronglyMeasurable y).comp_snd).eLpNorm_prod_right
  have h_lt_null : NullMeasurableSet
      {t : α | eLpNorm (fun x : E ↦ u (t, x) - y x) q volume < ENNReal.ofReal r} μ :=
    h_diff_meas.aemeasurable.nullMeasurable measurableSet_Iio
  refine NullMeasurableSet.congr h_lt_null ?_
  filter_upwards [hu_mem] with t ht
  change eLpNorm (fun x : E ↦ u (t, x) - y x) q volume < ENNReal.ofReal r ↔
    sliceToLp q (volume : Measure E) u t ∈ ball y r
  rw [mem_ball, Lp.dist_def, sliceToLp_of_memLp ht]
  have h_eq : eLpNorm (⇑(ht.toLp (fun x ↦ u (t, x))) - ⇑y) q volume =
      eLpNorm (fun x : E ↦ u (t, x) - y x) q volume :=
    eLpNorm_congr_ae (ht.coeFn_toLp.sub .rfl)
  rw [h_eq]
  refine ENNReal.lt_ofReal_iff_toReal_lt ?_
  rw [← h_eq, ← eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  exact Lp.eLpNorm_ne_top _

end SectionLift

/-! ### Section 2: Canonical Measurable Slicewise Bochner–Fourier Transform and Plancherel API -/

section SliceFourierHelper

private lemma ae_prod_eq_of_ae_slice_eq
    {α β H : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup H]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {f g : α × β → H} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ᵐ t ∂μ, (fun x : β ↦ f (t, x)) =ᵐ[ν] fun x : β ↦ g (t, x)) :
    f =ᵐ[μ.prod ν] g := by
  have hmk_eq : hf.mk f =ᵐ[μ.prod ν] hg.mk g := by
    refine (Measure.ae_prod_iff_ae_ae
      (hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk)).mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hg.ae_eq_mk, hsec] with t htf htg htsec
    filter_upwards [htf, htg, htsec] with x hxf hxg hxsec
    exact hxf.symm.trans (hxsec.trans hxg)
  exact hf.ae_eq_mk.trans (hmk_eq.trans hg.ae_eq_mk.symm)

end SliceFourierHelper

section SliceFourier

variable {α E H : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]

private abbrev HasMeasL2 (μ : Measure α) (u : α × E → H) : Prop :=
  SigmaFinite μ ∧ AEStronglyMeasurable u (μ.prod (volume : Measure E)) ∧
    ∀ᵐ t ∂μ, MemLp (fun x : E ↦ u (t, x)) 2 volume

/-- **Canonical jointly measurable slicewise Bochner–Fourier transform**: for $\sigma$-finite $\mu$
and $u : \alpha \times E \to H$ that is $(\mu \otimes \mathrm{d}x)$-almost-everywhere strongly
measurable with $L^2(E; H)$ slices for $\mu$-almost every $t$, `sliceBochnerFourier μ u` is a
canonical $(\mu \otimes \mathrm{d}\xi)$-almost-everywhere strongly measurable representative whose
$t$-slice agrees almost everywhere with `Lp.bochnerPlancherelEquiv E H (sliceToLp 2 volume u t)`
for $\mu$-almost every $t$ (and equals `0` otherwise). -/
def sliceBochnerFourier (μ : Measure α) (u : α × E → H) : α × E → H :=
  @dite _
    (SigmaFinite μ ∧ AEStronglyMeasurable u (μ.prod (volume : Measure E)) ∧
      ∀ᵐ t ∂μ, MemLp (fun x : E ↦ u (t, x)) 2 volume)
    (Classical.propDecidable _)
    (fun h ↦
      have : SigmaFinite μ := h.1
      (exists_aestronglyMeasurable_prod_ae_eq_lp (q := 2) (ν := (volume : Measure E))
        ENNReal.ofNat_ne_top
        ((Lp.bochnerPlancherelEquiv E H).continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top h.2.1 h.2.2))).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `sliceBochnerFourier`. -/
theorem sliceBochnerFourier_def (μ : Measure α) (u : α × E → H) :
    sliceBochnerFourier μ u =
      @dite _
        (SigmaFinite μ ∧ AEStronglyMeasurable u (μ.prod (volume : Measure E)) ∧
          ∀ᵐ t ∂μ, MemLp (fun x : E ↦ u (t, x)) 2 volume)
        (Classical.propDecidable _)
        (fun h ↦
          have : SigmaFinite μ := h.1
          (exists_aestronglyMeasurable_prod_ae_eq_lp (q := 2) (ν := (volume : Measure E))
            ENNReal.ofNat_ne_top
            ((Lp.bochnerPlancherelEquiv E H).continuous.comp_aestronglyMeasurable
              (aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top
                h.2.1 h.2.2))).choose)
        (fun _ ↦ 0) := by
  unfold sliceBochnerFourier; rfl

/-- **Canonical jointly measurable slicewise inverse Bochner–Fourier transform**: canonical
$(\mu \otimes \mathrm{d}x)$-almost-everywhere strongly measurable representative whose $t$-slice
agrees almost everywhere with `(Lp.bochnerPlancherelEquiv E H).symm (sliceToLp 2 volume u t)` for
$\mu$-almost every $t$ (and equals `0` otherwise). -/
def sliceBochnerFourierInv (μ : Measure α) (u : α × E → H) : α × E → H :=
  @dite _
    (SigmaFinite μ ∧ AEStronglyMeasurable u (μ.prod (volume : Measure E)) ∧
      ∀ᵐ t ∂μ, MemLp (fun x : E ↦ u (t, x)) 2 volume)
    (Classical.propDecidable _)
    (fun h ↦
      have : SigmaFinite μ := h.1
      (exists_aestronglyMeasurable_prod_ae_eq_lp (q := 2) (ν := (volume : Measure E))
        ENNReal.ofNat_ne_top
        ((Lp.bochnerPlancherelEquiv E H).symm.continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top h.2.1 h.2.2))).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `sliceBochnerFourierInv`. -/
theorem sliceBochnerFourierInv_def (μ : Measure α) (u : α × E → H) :
    sliceBochnerFourierInv μ u =
      @dite _
        (SigmaFinite μ ∧ AEStronglyMeasurable u (μ.prod (volume : Measure E)) ∧
          ∀ᵐ t ∂μ, MemLp (fun x : E ↦ u (t, x)) 2 volume)
        (Classical.propDecidable _)
        (fun h ↦
          have : SigmaFinite μ := h.1
          (exists_aestronglyMeasurable_prod_ae_eq_lp (q := 2) (ν := (volume : Measure E))
            ENNReal.ofNat_ne_top
            ((Lp.bochnerPlancherelEquiv E H).symm.continuous.comp_aestronglyMeasurable
              (aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top
                h.2.1 h.2.2))).choose)
        (fun _ ↦ 0) := by
  unfold sliceBochnerFourierInv; rfl

/-- `sliceBochnerFourier μ u` is unconditionally jointly almost-everywhere strongly measurable on
`μ.prod volume`. -/
theorem aestronglyMeasurable_sliceBochnerFourier (μ : Measure α) (u : α × E → H) :
    AEStronglyMeasurable (sliceBochnerFourier μ u) (μ.prod volume) := by
  classical
  rw [sliceBochnerFourier_def]; split_ifs with h
  · have : SigmaFinite μ := h.1
    exact (exists_aestronglyMeasurable_prod_ae_eq_lp (q := 2) (ν := (volume : Measure E))
      ENNReal.ofNat_ne_top ((Lp.bochnerPlancherelEquiv E H).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top h.2.1 h.2.2))).choose_spec.1
  · exact aestronglyMeasurable_zero

/-- `sliceBochnerFourierInv μ u` is unconditionally jointly almost-everywhere strongly measurable on
`μ.prod volume`. -/
theorem aestronglyMeasurable_sliceBochnerFourierInv (μ : Measure α) (u : α × E → H) :
    AEStronglyMeasurable (sliceBochnerFourierInv μ u) (μ.prod volume) := by
  classical
  rw [sliceBochnerFourierInv_def]; split_ifs with h
  · have : SigmaFinite μ := h.1
    exact (exists_aestronglyMeasurable_prod_ae_eq_lp (q := 2) (ν := (volume : Measure E))
      ENNReal.ofNat_ne_top
      ((Lp.bochnerPlancherelEquiv E H).symm.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top h.2.1 h.2.2))).choose_spec.1
  · exact aestronglyMeasurable_zero

/-- For $\mu$-almost every $t$, the $t$-slice of `sliceBochnerFourier μ u` agrees almost everywhere
on $E$ with `Lp.bochnerPlancherelEquiv E H (sliceToLp 2 volume u t)`. -/
theorem sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv {μ : Measure α} [SigmaFinite μ]
    {u : α × E → H} (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    ∀ᵐ t ∂μ, (fun ξ : E ↦ sliceBochnerFourier μ u (t, ξ)) =ᵐ[volume]
      Lp.bochnerPlancherelEquiv E H (sliceToLp 2 volume u t) := by
  have hcond : HasMeasL2 μ u := ⟨‹_›, hu_meas, hu_mem⟩
  rw [sliceBochnerFourier_def, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (exists_aestronglyMeasurable_prod_ae_eq_lp (q := 2) (ν := (volume : Measure E))
    ENNReal.ofNat_ne_top ((Lp.bochnerPlancherelEquiv E H).continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top
        hcond.2.1 hcond.2.2))).choose_spec.2

/-- For $\mu$-almost every $t$, the $t$-slice of `sliceBochnerFourierInv μ u` agrees almost
everywhere on $E$ with `(Lp.bochnerPlancherelEquiv E H).symm (sliceToLp 2 volume u t)`. -/
theorem sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm {μ : Measure α} [SigmaFinite μ]
    {u : α × E → H} (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    ∀ᵐ t ∂μ, (fun x : E ↦ sliceBochnerFourierInv μ u (t, x)) =ᵐ[volume]
      (Lp.bochnerPlancherelEquiv E H).symm (sliceToLp 2 volume u t) := by
  have hcond : HasMeasL2 μ u := ⟨‹_›, hu_meas, hu_mem⟩
  rw [sliceBochnerFourierInv_def, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (exists_aestronglyMeasurable_prod_ae_eq_lp (q := 2) (ν := (volume : Measure E))
    ENNReal.ofNat_ne_top ((Lp.bochnerPlancherelEquiv E H).symm.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top
        hcond.2.1 hcond.2.2))).choose_spec.2

/-- Whenever the $t$-slice is Bochner integrable on $E$, `sliceBochnerFourier μ u (t, ·)` agrees
almost everywhere on $E$ with `bochnerFourier (u (t, ·))` for $\mu$-almost every $t$. -/
theorem sliceBochnerFourier_ae_eq_bochnerFourier {μ : Measure α} [SigmaFinite μ] {u : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    ∀ᵐ t ∂μ, Integrable (fun x : E ↦ u (t, x)) volume →
      (fun ξ : E ↦ sliceBochnerFourier μ u (t, ξ)) =ᵐ[volume]
        bochnerFourier (fun x : E ↦ u (t, x)) := by
  filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem,
    hu_mem] with t ht_eq ht_mem ht_int
  rw [sliceToLp_of_memLp ht_mem] at ht_eq
  exact ht_eq.trans (ht_int.coeFn_bochnerPlancherelEquiv_toLp ht_mem)

/-- Almost every slice of `sliceBochnerFourier μ u` belongs to $L^2(E; H)$. -/
theorem ae_memLp_two_sliceBochnerFourier {μ : Measure α} [SigmaFinite μ] {u : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    ∀ᵐ t ∂μ, MemLp (fun ξ : E ↦ sliceBochnerFourier μ u (t, ξ)) 2 volume := by
  filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem] with t ht
  exact (Lp.memLp _).ae_eq ht.symm

/-- Almost every slice of `sliceBochnerFourierInv μ u` belongs to $L^2(E; H)$. -/
theorem ae_memLp_two_sliceBochnerFourierInv {μ : Measure α} [SigmaFinite μ] {u : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    ∀ᵐ t ∂μ, MemLp (fun x : E ↦ sliceBochnerFourierInv μ u (t, x)) 2 volume := by
  filter_upwards [sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hu_meas hu_mem] with t ht
  exact (Lp.memLp _).ae_eq ht.symm

/-- **Slicewise Plancherel `eLpNorm` identity**: for $\mu$-almost every $t$,
`eLpNorm (sliceBochnerFourier μ u (t, ·)) 2 volume = eLpNorm (u (t, ·)) 2 volume`. -/
theorem eLpNorm_sliceBochnerFourier_eq {μ : Measure α} [SigmaFinite μ] {u : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    ∀ᵐ t ∂μ, eLpNorm (fun ξ : E ↦ sliceBochnerFourier μ u (t, ξ)) 2 volume =
      eLpNorm (fun x : E ↦ u (t, x)) 2 volume := by
  filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem,
    hu_mem] with t ht_eq ht_mem
  have hen : ‖Lp.bochnerPlancherelEquiv E H (sliceToLp 2 volume u t)‖ₑ =
      ‖sliceToLp 2 volume u t‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Lp.norm_bochnerPlancherelEquiv]
  rw [eLpNorm_congr_ae ht_eq, ← Lp.eNorm_def, hen, Lp.eNorm_def, eLpNorm_sliceToLp ht_mem]

/-- **Slicewise Plancherel squared-norm integral identity**: for $\mu$-almost every $t$,
`∫ ξ, ‖sliceBochnerFourier μ u (t, ξ)‖ ^ 2 = ∫ x, ‖u (t, x)‖ ^ 2`. -/
theorem integral_norm_sq_sliceBochnerFourier_eq {μ : Measure α} [SigmaFinite μ] {u : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    ∀ᵐ t ∂μ, (∫ ξ : E, ‖sliceBochnerFourier μ u (t, ξ)‖ ^ 2) = ∫ x : E, ‖u (t, x)‖ ^ 2 := by
  have hnorm_sq : ∀ g : Lp (α := E) H 2 volume, ‖g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := fun g ↦ by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) g, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
    exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (g x))
  filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem,
    hu_mem] with t ht_eq ht_mem
  rw [show (∫ ξ : E, ‖sliceBochnerFourier μ u (t, ξ)‖ ^ 2) =
      ‖Lp.bochnerPlancherelEquiv E H (sliceToLp 2 volume u t)‖ ^ 2 by
      rw [hnorm_sq]; exact integral_congr_ae (ht_eq.mono fun _ hξ ↦ congrArg (‖·‖ ^ 2) hξ),
    show (∫ x : E, ‖u (t, x)‖ ^ 2) = ‖sliceToLp 2 volume u t‖ ^ 2 by
      rw [hnorm_sq]; exact integral_congr_ae
        ((coeFn_sliceToLp_of_memLp ht_mem).mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx.symm),
    Lp.norm_bochnerPlancherelEquiv]

/-- **Slicewise Parseval inner-product identity**: for $\mu$-almost every $t$, the spatial $L^2$
inner product of `sliceBochnerFourier μ u (t, ·)` and `sliceBochnerFourier μ v (t, ·)` equals that
of `u (t, ·)` and `v (t, ·)`. -/
theorem integral_inner_sliceBochnerFourier_eq {μ : Measure α} [SigmaFinite μ] {u v : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume)
    (hv_meas : AEStronglyMeasurable v (μ.prod volume))
    (hv_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ v (t, x)) 2 volume) :
    ∀ᵐ t ∂μ,
      (∫ ξ : E, ⟪sliceBochnerFourier μ u (t, ξ), sliceBochnerFourier μ v (t, ξ)⟫_ℂ) =
        ∫ x : E, ⟪u (t, x), v (t, x)⟫_ℂ := by
  filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem, hu_mem,
    sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hv_meas hv_mem, hv_mem] with
    t htu_eq htu_mem htv_eq htv_mem
  have hinner := Lp.inner_bochnerPlancherelEquiv
    (sliceToLp 2 volume u t) (sliceToLp 2 volume v t)
  rw [L2.inner_def, L2.inner_def] at hinner
  exact (integral_congr_ae (htu_eq.mp (htv_eq.mono fun _ hξv hξu ↦
    congrArg₂ (⟪·, ·⟫_ℂ) hξu hξv))).trans (hinner.trans (integral_congr_ae
      ((coeFn_sliceToLp_of_memLp htu_mem).mp ((coeFn_sliceToLp_of_memLp htv_mem).mono
        fun _ hxv hxu ↦ congrArg₂ (⟪·, ·⟫_ℂ) hxu hxv))))

/-- **Joint almost-everywhere Fourier inversion** (`sliceBochnerFourierInv ∘ sliceBochnerFourier`).
-/
theorem sliceBochnerFourierInv_sliceBochnerFourier {μ : Measure α} [SigmaFinite μ]
    {u : α × E → H} (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    sliceBochnerFourierInv μ (sliceBochnerFourier μ u) =ᵐ[μ.prod volume] u := by
  have hF_meas := aestronglyMeasurable_sliceBochnerFourier μ u
  have hF_mem := ae_memLp_two_sliceBochnerFourier hu_meas hu_mem
  refine ae_prod_eq_of_ae_slice_eq
    (aestronglyMeasurable_sliceBochnerFourierInv μ _) hu_meas ?_
  filter_upwards [sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hF_meas hF_mem,
    sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem,
    hF_mem, hu_mem] with t ht_inv ht_fwd htF_mem htu_mem
  rw [Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp htF_mem).trans ht_fwd),
    LinearIsometryEquiv.symm_apply_apply] at ht_inv
  exact ht_inv.trans (coeFn_sliceToLp_of_memLp htu_mem)

/-- **Joint almost-everywhere Fourier inversion** (`sliceBochnerFourier ∘ sliceBochnerFourierInv`).
-/
theorem sliceBochnerFourier_sliceBochnerFourierInv {μ : Measure α} [SigmaFinite μ]
    {u : α × E → H} (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    sliceBochnerFourier μ (sliceBochnerFourierInv μ u) =ᵐ[μ.prod volume] u := by
  have hI_meas := aestronglyMeasurable_sliceBochnerFourierInv μ u
  have hI_mem := ae_memLp_two_sliceBochnerFourierInv hu_meas hu_mem
  refine ae_prod_eq_of_ae_slice_eq
    (aestronglyMeasurable_sliceBochnerFourier μ _) hu_meas ?_
  filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hI_meas hI_mem,
    sliceBochnerFourierInv_ae_eq_bochnerPlancherelEquiv_symm hu_meas hu_mem,
    hI_mem, hu_mem] with t ht_fwd ht_inv htI_mem htu_mem
  rw [Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp htI_mem).trans ht_inv),
    LinearIsometryEquiv.apply_symm_apply] at ht_fwd
  exact ht_fwd.trans (coeFn_sliceToLp_of_memLp htu_mem)

/-- `sliceBochnerFourier` respects `(μ ⊗ volume)`-almost-everywhere equality. -/
theorem sliceBochnerFourier_congr_ae {μ : Measure α} [SigmaFinite μ] {u v : α × E → H}
    (huv : u =ᵐ[μ.prod volume] v) :
    sliceBochnerFourier μ u =ᵐ[μ.prod volume] sliceBochnerFourier μ v := by
  let P := fun w : α × E → H ↦
    AEStronglyMeasurable w (μ.prod (volume : Measure E)) ∧
      ∀ᵐ t ∂μ, MemLp (fun x : E ↦ w (t, x)) 2 volume
  have hiff : P u ↔ P v :=
    ⟨fun ⟨hu_m, hu_l2⟩ ↦ ⟨hu_m.congr huv,
      (hu_l2.and (Measure.ae_ae_of_ae_prod huv)).mono fun _ ⟨ht, hteq⟩ ↦ ht.ae_eq hteq⟩,
     fun ⟨hv_m, hv_l2⟩ ↦ ⟨hv_m.congr huv.symm,
      (hv_l2.and (Measure.ae_ae_of_ae_prod huv.symm)).mono fun _ ⟨ht, hteq⟩ ↦ ht.ae_eq hteq⟩⟩
  by_cases hu : P u
  · have hv : P v := hiff.mp hu
    refine ae_prod_eq_of_ae_slice_eq (aestronglyMeasurable_sliceBochnerFourier μ u)
      (aestronglyMeasurable_sliceBochnerFourier μ v) ?_
    filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu.1 hu.2,
      sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hv.1 hv.2,
      hu.2, hv.2, Measure.ae_ae_of_ae_prod huv] with t htu htv hmu hmv hteq
    rw [Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp hmu).trans
      (EventuallyEq.trans hteq (coeFn_sliceToLp_of_memLp hmv).symm))] at htu
    exact htu.trans htv.symm
  · have hv : ¬ P v := fun h ↦ hu (hiff.mpr h)
    rw [sliceBochnerFourier_def, dite_eq_right_of_eq_false (eq_false fun h ↦ hu h.2),
      sliceBochnerFourier_def, dite_eq_right_of_eq_false (eq_false fun h ↦ hv h.2)]

/-- Joint almost-everywhere additivity of `sliceBochnerFourier`. -/
theorem sliceBochnerFourier_add {μ : Measure α} [SigmaFinite μ] {u v : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume)
    (hv_meas : AEStronglyMeasurable v (μ.prod volume))
    (hv_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ v (t, x)) 2 volume) :
    sliceBochnerFourier μ (u + v) =ᵐ[μ.prod volume]
      sliceBochnerFourier μ u + sliceBochnerFourier μ v := by
  have huv_meas := hu_meas.add hv_meas
  have huv_mem := (hu_mem.and hv_mem).mono fun _ ⟨htu, htv⟩ ↦ htu.add htv
  refine ae_prod_eq_of_ae_slice_eq (aestronglyMeasurable_sliceBochnerFourier μ (u + v))
    ((aestronglyMeasurable_sliceBochnerFourier μ u).add
      (aestronglyMeasurable_sliceBochnerFourier μ v)) ?_
  filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv huv_meas huv_mem,
    sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem,
    sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hv_meas hv_mem,
    hu_mem, hv_mem, huv_mem] with t ht_uv ht_u ht_v hmu hmv hmuv
  have hsl : sliceToLp 2 volume (u + v) t = sliceToLp 2 volume u t + sliceToLp 2 volume v t :=
    Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp hmuv).trans
      (((coeFn_sliceToLp_of_memLp hmu).add (coeFn_sliceToLp_of_memLp hmv)).symm.trans
        (Lp.coeFn_add _ _).symm))
  rw [hsl, map_add] at ht_uv
  exact ht_uv.trans ((Lp.coeFn_add _ _).trans (ht_u.symm.add ht_v.symm))

/-- Joint almost-everywhere scalar multiplication compatibility of `sliceBochnerFourier`. -/
theorem sliceBochnerFourier_smul {μ : Measure α} [SigmaFinite μ] (c : ℂ) {u : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    sliceBochnerFourier μ (c • u) =ᵐ[μ.prod volume] c • sliceBochnerFourier μ u := by
  have hcu_meas := hu_meas.const_smul c
  have hcu_mem := hu_mem.mono fun _ htu ↦ htu.const_smul c
  refine ae_prod_eq_of_ae_slice_eq (aestronglyMeasurable_sliceBochnerFourier μ (c • u))
    ((aestronglyMeasurable_sliceBochnerFourier μ u).const_smul c) ?_
  filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hcu_meas hcu_mem,
    sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem,
    hu_mem, hcu_mem] with t ht_cu ht_u hmu hmcu
  have hsl : sliceToLp 2 volume (c • u) t = c • sliceToLp 2 volume u t :=
    Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp hmcu).trans
      (((coeFn_sliceToLp_of_memLp hmu).const_smul c).symm.trans (Lp.coeFn_smul c _).symm))
  rw [hsl, map_smul] at ht_cu
  exact ht_cu.trans ((Lp.coeFn_smul c _).trans (ht_u.symm.const_smul c))

/-- Joint almost-everywhere negation compatibility of `sliceBochnerFourier`. -/
theorem sliceBochnerFourier_neg {μ : Measure α} [SigmaFinite μ] {u : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume) :
    sliceBochnerFourier μ (-u) =ᵐ[μ.prod volume] -sliceBochnerFourier μ u := by
  simpa only [neg_one_smul] using sliceBochnerFourier_smul (-1 : ℂ) hu_meas hu_mem

/-- Joint almost-everywhere subtraction compatibility of `sliceBochnerFourier`. -/
theorem sliceBochnerFourier_sub {μ : Measure α} [SigmaFinite μ] {u v : α × E → H}
    (hu_meas : AEStronglyMeasurable u (μ.prod volume))
    (hu_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ u (t, x)) 2 volume)
    (hv_meas : AEStronglyMeasurable v (μ.prod volume))
    (hv_mem : ∀ᵐ t ∂μ, MemLp (fun x ↦ v (t, x)) 2 volume) :
    sliceBochnerFourier μ (u - v) =ᵐ[μ.prod volume]
      sliceBochnerFourier μ u - sliceBochnerFourier μ v := by
  rw [sub_eq_add_neg]
  refine (sliceBochnerFourier_add hu_meas hu_mem hv_meas.neg
    (hv_mem.mono fun _ ht ↦ ht.neg)).trans ?_
  filter_upwards [sliceBochnerFourier_neg hv_meas hv_mem] with p hp; simp [sub_eq_add_neg, hp]

/-- **Absolute-continuity invariance of `sliceBochnerFourier`**: if $\mu_1 \ll \mu_2$ are
$\sigma$-finite measures on $\alpha$ and $u$ is $(\mu_2 \otimes \mathrm{d}x)$-almost-everywhere
strongly measurable with $L^2(E; H)$ slices for $\mu_2$-almost every $t$, then
`sliceBochnerFourier μ₁ u = sliceBochnerFourier μ₂ u` $(\mu_1 \otimes \mathrm{d}x)$-almost
everywhere. -/
theorem sliceBochnerFourier_ae_eq_of_ac {μ₁ μ₂ : Measure α} [SigmaFinite μ₁] [SigmaFinite μ₂]
    (hac : μ₁ ≪ μ₂) {u : α × E → H} (hu_meas : AEStronglyMeasurable u (μ₂.prod volume))
    (hu_mem : ∀ᵐ t ∂μ₂, MemLp (fun x ↦ u (t, x)) 2 volume) :
    sliceBochnerFourier μ₁ u =ᵐ[μ₁.prod volume] sliceBochnerFourier μ₂ u := by
  have hac_prod : μ₁.prod (volume : Measure E) ≪ μ₂.prod (volume : Measure E) := hac.prod .rfl
  refine ae_prod_eq_of_ae_slice_eq (aestronglyMeasurable_sliceBochnerFourier μ₁ u)
    ((aestronglyMeasurable_sliceBochnerFourier μ₂ u).mono_ac hac_prod) ?_
  filter_upwards [sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv
      (hu_meas.mono_ac hac_prod) (hac.ae_le hu_mem),
    hac.ae_le (sliceBochnerFourier_ae_eq_bochnerPlancherelEquiv hu_meas hu_mem)] with _ ht1 ht2
  exact ht1.trans ht2.symm

end SliceFourier

/-! ### Section 3: Bochner $L^2$–Pointwise Integral Identification and Time Continuity -/

section BochnerPointwiseIntegrable

private lemma integrable_restrict_ball_of_integrableOn_eLpNorm_two
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H]
    {T' : ℝ} {g : ℝ × E → H}
    (hg_meas : AEStronglyMeasurable g ((volume.restrict (Ioo 0 T')).prod volume))
    (hg_mem : ∀ᵐ s ∂volume.restrict (Ioo 0 T'), MemLp (fun x ↦ g (s, x)) 2 volume)
    (hg_int : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ g (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume)
    {s : Set E} (hμs : (volume : Measure E) s < ⊤) :
    Integrable g ((volume.restrict (Ioo 0 T')).prod ((volume : Measure E).restrict s)) := by
  let μT' := volume.restrict (Ioo 0 T')
  let νs := (volume : Measure E).restrict s
  have : IsFiniteMeasure νs := isFiniteMeasure_restrict.mpr hμs.ne
  have hg_meas_s : AEStronglyMeasurable g (μT'.prod νs) :=
    hg_meas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [integrable_prod_iff hg_meas_s]
  have hs_int : ∀ᵐ t ∂μT', Integrable (fun x : E ↦ g (t, x)) νs :=
    hg_mem.mono fun _ ht ↦ (ht.restrict s).integrable one_le_two
  refine ⟨hs_int, ?_⟩
  let c : ℝ := (νs univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ))).toReal
  refine (hg_int.mul_const c).mono' hg_meas_s.norm.integral_prod_right' ?_
  filter_upwards [hg_mem, hs_int] with t ht ht_int
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h_l1_eq : ENNReal.ofReal (∫ x : E, ‖g (t, x)‖ ∂νs) = eLpNorm (fun x ↦ g (t, x)) 1 νs := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm ht_int,
      ← eLpNorm_one_eq_lintegral_eNorm ht_int.aestronglyMeasurable]
  have h_le : eLpNorm (fun x ↦ g (t, x)) 1 νs ≤
      eLpNorm (fun x ↦ g (t, x)) 2 νs * νs univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) := by
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      ht_int.aestronglyMeasurable
  have h_le2 : eLpNorm (fun x ↦ g (t, x)) 2 νs * νs univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) ≤
      eLpNorm (fun x ↦ g (t, x)) 2 volume * νs univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (eLpNorm_mono_measure _ Measure.restrict_le_self) bot_le
  have h_fin_rhs : eLpNorm (fun x ↦ g (t, x)) 2 volume *
      νs univ ^ (1 / (1 : ℝ) - 1 / (2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ht.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top νs univ))
  have h_tr := ENNReal.toReal_mono h_fin_rhs (h_l1_eq.le.trans (h_le.trans h_le2))
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul] at h_tr

/-- **Pointwise time integrability from $L^1((0, T'); L^2(E; H))$**: for Lebesgue-almost every
$x \in E$, the section $s \mapsto g(s, x)$ is Bochner integrable on $(0, T')$. -/
theorem ae_integrableOn_of_integrableOn_eLpNorm_two
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H]
    {T' : ℝ} {g : ℝ × E → H}
    (hg_meas : AEStronglyMeasurable g ((volume.restrict (Ioo 0 T')).prod volume))
    (hg_mem : ∀ᵐ s ∂volume.restrict (Ioo 0 T'), MemLp (fun x ↦ g (s, x)) 2 volume)
    (hg_int : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ g (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume) :
    ∀ᵐ x : E ∂volume, IntegrableOn (fun s : ℝ ↦ g (s, x)) (Ioo 0 T') volume := by
  have hcov : (⋃ n : ℕ, ball (0 : E) (n + 1 : ℝ)) = univ := by
    ext x; simp only [mem_iUnion, mem_ball, dist_zero_right, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact ⟨n, hn.trans (by linarith)⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure E)), ← hcov, ae_restrict_iUnion_iff]
  exact fun _ ↦ (integrable_restrict_ball_of_integrableOn_eLpNorm_two hg_meas hg_mem hg_int
    measure_ball_lt_top).prod_left_ae

/-- If $g$ is jointly almost-everywhere strongly measurable on $(0, T') \times E$, has $L^2(E; H)$
slices for almost every $s \in (0, T')$, and satisfies
$\int_0^{T'} \|g(s, \cdot)\|_{L^2(E)}\,\mathrm{d}s < \infty$, then `sliceToLp 2 volume g` is Bochner
integrable on `(0, T')`. -/
theorem integrableOn_sliceToLp_of_integrableOn_eLpNorm_two
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [SecondCountableTopology H]
    {T' : ℝ} {g : ℝ × E → H}
    (hg_meas : AEStronglyMeasurable g ((volume.restrict (Ioo 0 T')).prod volume))
    (hg_mem : ∀ᵐ s ∂volume.restrict (Ioo 0 T'), MemLp (fun x ↦ g (s, x)) 2 volume)
    (hg_int : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ g (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume) :
    IntegrableOn (sliceToLp 2 (volume : Measure E) g) (Ioo 0 T') volume := by
  refine hg_int.mono'
    (aestronglyMeasurable_sliceToLp (q := 2) ENNReal.ofNat_ne_top hg_meas hg_mem) ?_
  filter_upwards [hg_mem] with s hs; rw [sliceToLp_of_memLp hs, Lp.norm_toLp]

end BochnerPointwiseIntegrable

section BochnerPointwise

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [SecondCountableTopology H]

/-- **Time continuity of the indefinite Bochner $L^2$ integral**: the map
$t \mapsto \int_0^t G(s)\,\mathrm{d}s$ is continuous from $[0, T']$ into $L^2(E; H)$. -/
theorem continuousOn_setIntegral_Ioo_sliceToLp {T' : ℝ} {g : ℝ × E → H}
    (hg_meas : AEStronglyMeasurable g ((volume.restrict (Ioo 0 T')).prod volume))
    (hg_mem : ∀ᵐ s ∂volume.restrict (Ioo 0 T'), MemLp (fun x ↦ g (s, x)) 2 volume)
    (hg_int : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ g (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) g s)
      (Icc 0 T') := by
  rcases le_or_gt 0 T' with h0T' | hT'0
  · have hG_int := integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hg_meas hg_mem hg_int
    have hG_uIcc : IntegrableOn (sliceToLp 2 (volume : Measure E) g) (uIcc 0 T') volume := by
      rw [uIcc_of_le h0T']; exact hG_int.congr_set_ae Ioo_ae_eq_Icc.symm
    have hprim := intervalIntegral.continuousOn_primitive_interval hG_uIcc
    rw [uIcc_of_le h0T'] at hprim
    exact hprim.congr fun t ht ↦ by
      dsimp only; rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  · rw [Icc_eq_empty (not_le.mpr hT'0)]; exact continuousOn_empty _

variable [CompleteSpace H]

/-- **Bochner $L^2$–pointwise integral identification**: for every $t \in [0, T']$, the Bochner
integral $\int_0^t G(s)\,\mathrm{d}s \in L^2(E; H)$ agrees for almost every $x \in E$ with the
pointwise time integral $\int_0^t g(s, x)\,\mathrm{d}s$. -/
theorem setIntegral_sliceToLp_ae_eq_setIntegral_pointwise {T' : ℝ} {g : ℝ × E → H}
    (hg_meas : AEStronglyMeasurable g ((volume.restrict (Ioo 0 T')).prod volume))
    (hg_mem : ∀ᵐ s ∂volume.restrict (Ioo 0 T'), MemLp (fun x ↦ g (s, x)) 2 volume)
    (hg_int : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ g (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume)
    {t : ℝ} (ht : t ∈ Icc 0 T') :
    (⇑(∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) g s) : E → H) =ᵐ[volume]
      fun x : E ↦ ∫ s in Ioo 0 t, g (s, x) := by
  have hsub : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2
  have hg_meas_t : AEStronglyMeasurable g ((volume.restrict (Ioo 0 t)).prod volume) :=
    hg_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hg_mem_t : ∀ᵐ s ∂volume.restrict (Ioo 0 t), MemLp (fun x ↦ g (s, x)) 2 volume :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hg_mem
  have hg_int_t := hg_int.mono_set hsub
  have hG_int_t := integrableOn_sliceToLp_of_integrableOn_eLpNorm_two hg_meas_t hg_mem_t hg_int_t
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ hμA ↦ ?_) (fun A _ hμA ↦ ?_) (fun A hA hμA ↦ ?_)
  · have : IsFiniteMeasure ((volume : Measure E).restrict A) :=
      isFiniteMeasure_restrict.mpr hμA.ne
    exact ((Lp.memLp _).restrict A).integrable one_le_two
  · exact (integrable_restrict_ball_of_integrableOn_eLpNorm_two
      hg_meas_t hg_mem_t hg_int_t hμA).integral_prod_right
  · let S := Set.setIntegralLp (𝕜 := ℝ) (F := H) (p := 2) (μ := (volume : Measure E)) A hμA
    calc ∫ x in A, (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) g s) x
        = S (∫ s in Ioo 0 t, sliceToLp 2 (volume : Measure E) g s) :=
            (Set.setIntegralLp_apply A hμA _).symm
      _ = ∫ s in Ioo 0 t, S (sliceToLp 2 (volume : Measure E) g s) :=
            (S.integral_comp_comm hG_int_t).symm
      _ = ∫ s in Ioo 0 t, ∫ x in A, g (s, x) := by
            refine setIntegral_congr_ae measurableSet_Ioo ?_
            filter_upwards [ae_imp_of_ae_restrict hg_mem_t] with s hs_imp hs_mem
            rw [Set.setIntegralLp_apply]
            exact setIntegral_congr_ae hA
              ((coeFn_sliceToLp_of_memLp (hs_imp hs_mem)).mono fun x hx _ ↦ hx)
      _ = ∫ x in A, ∫ s in Ioo 0 t, g (s, x) :=
            integral_integral_swap (integrable_restrict_ball_of_integrableOn_eLpNorm_two
              hg_meas_t hg_mem_t hg_int_t hμA)

/-- **Equivalence between joint pointwise and slicewise Bochner integral equations**: for any
jointly almost-everywhere strongly measurable $u : \mathbb{R} \times E \to H$ on
$(0, T') \times E$, $u(t, x) = \int_0^t g(s, x)\,\mathrm{d}s$ for almost every
$(t, x) \in (0, T') \times E$ if and only if for almost every $t \in (0, T')$,
$u(t, \cdot) \in L^2(E; H)$ and $u(t, \cdot) = \int_0^t G(s)\,\mathrm{d}s$ in $L^2(E; H)$. -/
theorem ae_eq_setIntegral_Ioo_iff_ae_eq_sliceToLp {T' : ℝ} {g u : ℝ × E → H}
    (hg_meas : AEStronglyMeasurable g ((volume.restrict (Ioo 0 T')).prod volume))
    (hg_mem : ∀ᵐ s ∂volume.restrict (Ioo 0 T'), MemLp (fun x ↦ g (s, x)) 2 volume)
    (hg_int : IntegrableOn (fun s ↦ (eLpNorm (fun x ↦ g (s, x)) 2 volume).toReal)
      (Ioo 0 T') volume)
    (hu_meas : AEStronglyMeasurable u ((volume.restrict (Ioo 0 T')).prod volume)) :
    (∀ᵐ p ∂(volume.restrict (Ioo 0 T')).prod (volume : Measure E),
        u p = ∫ s in Ioo 0 p.1, g (s, p.2)) ↔
      (∀ᵐ t ∂volume.restrict (Ioo 0 T'),
        ∃ ht : MemLp (fun x ↦ u (t, x)) 2 volume,
          ht.toLp (fun x ↦ u (t, x)) = ∫ s in Ioo 0 t, sliceToLp 2 volume g s) := by
  let μT' := volume.restrict (Ioo 0 T')
  have hint_joint_meas : AEStronglyMeasurable
      (fun p : ℝ × E ↦ ∫ s in Ioo 0 p.1, g (s, p.2)) (μT'.prod volume) := by
    let g₀ : ℝ × E → H := hg_meas.mk g
    let g' : ℝ × E → H := (Ioo 0 T' ×ˢ (univ : Set E)).indicator g₀
    have hg'_sm : StronglyMeasurable g' :=
      hg_meas.stronglyMeasurable_mk.indicator (measurableSet_Ioo.prod .univ)
    have hg'_ae : ∀ᵐ x : E ∂volume, ∀ᵐ s : ℝ ∂μT', g (s, x) = g' (s, x) := by
      have hg₀_eq : g₀ =ᵐ[μT'.prod (volume : Measure E)] g' := by
        change g₀ =ᵐ[(volume.restrict (Ioo 0 T')).prod (volume : Measure E)] g'
        rw [Measure.restrict_prod_eq_prod_univ (Ioo 0 T')]
        exact (indicator_ae_eq_restrict (measurableSet_Ioo.prod .univ).nullMeasurableSet).symm
      have hqmp : QuasiMeasurePreserving (Prod.swap : E × ℝ → ℝ × E)
          ((volume : Measure E).prod μT') (μT'.prod (volume : Measure E)) :=
        (Measure.measurePreserving_swap (μ := (volume : Measure E))
          (ν := μT')).quasiMeasurePreserving
      exact @Measure.ae_ae_of_ae_prod E ℝ _ _ (volume : Measure E) μT' _
        (fun q ↦ g q.swap = g' q.swap) (hqmp.ae (hg_meas.ae_eq_mk.trans hg₀_eq))
    let K : (ℝ × E) × ℝ → H := fun q ↦ if q.2 < q.1.1 then g' (q.2, q.1.2) else 0
    have hK_sm : StronglyMeasurable K := by
      have hcomp : StronglyMeasurable (fun q : (ℝ × E) × ℝ ↦ g' (q.2, q.1.2)) :=
        hg'_sm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      rw [show K = {q : (ℝ × E) × ℝ | q.2 < q.1.1}.indicator (fun q ↦ g' (q.2, q.1.2)) by
        ext q; by_cases h : q.2 < q.1.1 <;> simp [K, h]]
      exact hcomp.indicator (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
    refine (hK_sm.integral_prod_right' (ν := μT')).aestronglyMeasurable.congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
      (Measure.quasiMeasurePreserving_snd.ae hg'_ae)] with ⟨t, x⟩ ⟨ht_mem, hgx⟩
    dsimp only at ht_mem hgx ⊢
    have h_ind : (fun s ↦ K ((t, x), s)) =ᵐ[μT'] (Ioo 0 t).indicator (fun s ↦ g (s, x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hgx] with s hs_mem hs_eq
      by_cases hst : s < t
      · simp [K, hst, show s ∈ Ioo 0 t from ⟨hs_mem.1, hst⟩, hs_eq]
      · simp [K, hst, show s ∉ Ioo 0 t from fun h ↦ hst h.2]
    rw [integral_congr_ae h_ind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo_right ht_mem.2.le)]
  constructor
  · intro hu_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hu_ae,
      ae_restrict_mem measurableSet_Ioo] with t ht_eq ht_mem
    have hu_slice : (fun x : E ↦ u (t, x)) =ᵐ[volume]
        ⇑(∫ s in Ioo 0 t, sliceToLp 2 volume g s) :=
      EventuallyEq.trans ht_eq (setIntegral_sliceToLp_ae_eq_setIntegral_pointwise
        hg_meas hg_mem hg_int (Ioo_subset_Icc_self ht_mem)).symm
    have hmem_u : MemLp (fun x ↦ u (t, x)) 2 volume := (Lp.memLp _).ae_eq hu_slice.symm
    exact ⟨hmem_u, Lp.ext_iff.mpr (hmem_u.coeFn_toLp.trans hu_slice)⟩
  · intro h_lp
    refine ae_prod_eq_of_ae_slice_eq hu_meas hint_joint_meas ?_
    filter_upwards [h_lp, ae_restrict_mem measurableSet_Ioo] with t ⟨ht_mem, ht_eq⟩ ht_in
    have h_coe : ⇑(ht_mem.toLp (fun x ↦ u (t, x))) =ᵐ[volume]
        ⇑(∫ s in Ioo 0 t, sliceToLp 2 volume g s) := by rw [ht_eq]
    exact ht_mem.coeFn_toLp.symm.trans (h_coe.trans
      (setIntegral_sliceToLp_ae_eq_setIntegral_pointwise hg_meas hg_mem hg_int
        (Ioo_subset_Icc_self ht_in)))

end BochnerPointwise

/-! ### Section 4: Finite-Interval $L^2$ Hardy Inequality, $L^1$ Volterra Uniqueness, and Variation
of Constants -/

section HardyVolterra

private lemma continuousOn_setIntegral_Ioo_of_integrableOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Ioo a b) volume) :
    ContinuousOn (fun t ↦ ∫ s in Ioo a t, f s) (Icc a b) := by
  have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (by rw [uIcc_of_le hab]; exact hf.congr_set_ae Ioo_ae_eq_Icc.symm : IntegrableOn f (uIcc a b))
  rw [uIcc_of_le hab] at hpr
  exact hpr.congr fun t ht ↦ by
    dsimp only; rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

/-- **Finite-interval $L^2$ Hardy inequality (`lintegral` form)**: for any $T' \in \mathbb{R}$ and
measurable $h : \mathbb{R} \to [0, \infty]$,
$$\int_{(0, T')} t^{-2} \Bigl(\int_{(0, t)} h(s)\,\mathrm{d}s\Bigr)^2 \mathrm{d}t
  \le 4 \int_{(0, T')} h(t)^2\,\mathrm{d}t.$$ -/
theorem lintegral_inv_sq_mul_setLIntegral_Ioo_sq_le {T' : ℝ}
    {h : ℝ → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ t in Ioo 0 T', ENNReal.ofReal (t ^ 2)⁻¹ * (∫⁻ s in Ioo 0 t, h s) ^ 2 ≤
      4 * ∫⁻ t in Ioo 0 T', h t ^ 2 := by
  let h₀ : ℝ → ℝ≥0∞ := (Ioo 0 T').indicator h
  have hm₀ : Measurable h₀ := hm.indicator measurableSet_Ioo
  have hhardy := lintegral_rpow_mul_lintegral_Ioo_rpow_le (p := 2) (r := 1)
    one_le_two zero_lt_one hm₀
  have hsub : Ioo (0 : ℝ) T' ⊆ Ioi 0 := fun _ ht ↦ ht.1
  have hLHS : ∫⁻ t in Ioo 0 T', ENNReal.ofReal (t ^ 2)⁻¹ * (∫⁻ s in Ioo 0 t, h s) ^ 2 ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t ^ (-1 - 1 : ℝ) * (∫⁻ s in Ioo 0 t, h₀ s) ^ (2 : ℝ) := by
    refine (setLIntegral_mono' measurableSet_Ioo fun t (ht : t ∈ Ioo 0 T') ↦ ?_).trans
      (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
    have h_inner : ∫⁻ s in Ioo 0 t, h s = ∫⁻ s in Ioo 0 t, h₀ s :=
      setLIntegral_congr_fun measurableSet_Ioo fun s (hs : s ∈ Ioo 0 t) ↦ by
        simp [h₀, indicator_of_mem (show s ∈ Ioo 0 T' from ⟨hs.1, hs.2.trans ht.2⟩)]
    have h_wt : ENNReal.ofReal (t ^ 2)⁻¹ = ENNReal.ofReal t ^ (-1 - 1 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_pos ht.1]
      congr 1
      rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht.1.le, Real.rpow_natCast]
    rw [h_inner, h_wt, ← ENNReal.rpow_natCast _ 2]
    exact le_rfl
  have hRHS : ENNReal.ofReal (2 / 1 : ℝ) ^ (2 : ℝ) *
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t ^ (2 - 1 - 1 : ℝ) * h₀ t ^ (2 : ℝ)) =
      4 * ∫⁻ t in Ioo 0 T', h t ^ 2 := by
    rw [show ENNReal.ofReal (2 / 1 : ℝ) ^ (2 : ℝ) = 4 by
      rw [div_one, ENNReal.ofReal_rpow_of_pos two_pos]; norm_num]
    congr 1
    have hcongr : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t ^ (2 - 1 - 1 : ℝ) * h₀ t ^ (2 : ℝ) =
        ∫⁻ t in Ioi (0 : ℝ), (Ioo 0 T').indicator (fun t ↦ h t ^ 2) t :=
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show (2 - 1 - 1 : ℝ) = 0 by norm_num, ENNReal.rpow_zero, one_mul,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        by_cases ht : t ∈ Ioo 0 T' <;> simp [h₀, ht]
    rw [hcongr, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
  exact hLHS.trans (hhardy.trans_eq hRHS)

/-- **Finite-interval $L^2$ Hardy inequality (Bochner `setIntegral` form)**: for $T' > 0$ and any
nonnegative $h \in L^2(0, T')$, $t \mapsto t^{-2} (\int_0^t h(s)\,\mathrm{d}s)^2$ is integrable on
$(0, T')$ and its integral is at most $4 \int_0^{T'} h(t)^2\,\mathrm{d}t$. -/
theorem setIntegral_inv_sq_mul_sq_setIntegral_Ioo_le {T' : ℝ} (hT' : 0 < T')
    {h : ℝ → ℝ} (hh_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 T')] h)
    (hh_mem : MemLp h 2 (volume.restrict (Ioo 0 T'))) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹ * (∫ s in Ioo 0 t, h s) ^ 2) (Ioo 0 T') volume ∧
      (∫ t in Ioo 0 T', (t ^ 2)⁻¹ * (∫ s in Ioo 0 t, h s) ^ 2) ≤
        4 * ∫ t in Ioo 0 T', h t ^ 2 := by
  let μT' := volume.restrict (Ioo 0 T')
  have : Fact (volume (Ioo 0 T') < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hh_int : IntegrableOn h (Ioo 0 T') volume := hh_mem.integrable one_le_two
  let g : ℝ → ℝ≥0∞ :=
    (Ioo 0 T').indicator (fun t ↦ ENNReal.ofReal (hh_mem.aestronglyMeasurable.mk h t))
  have hg_meas : Measurable g :=
    (ENNReal.measurable_ofReal.comp
      hh_mem.aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator measurableSet_Ioo
  have hg_ae : ∀ᵐ t ∂μT', g t = ENNReal.ofReal (h t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hh_mem.aestronglyMeasurable.ae_eq_mk] with
      t ht hmk using by simp [g, ht, hmk]
  have hhardy := lintegral_inv_sq_mul_setLIntegral_Ioo_sq_le (T' := T') hg_meas
  have h_rhs_eq : ∫⁻ t in Ioo 0 T', g t ^ 2 = ENNReal.ofReal (∫ t in Ioo 0 T', h t ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hh_mem.integrable_sq (ae_of_all _ fun t ↦ sq_nonneg _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hg_ae, hh_nn] with t hgt htnn; rw [hgt, ← ENNReal.ofReal_pow htnn 2]
  have h_pt_eq : ∀ t ∈ Ioo 0 T',
      ENNReal.ofReal ((t ^ 2)⁻¹ * (∫ s in Ioo 0 t, h s) ^ 2) =
        ENNReal.ofReal (t ^ 2)⁻¹ * (∫⁻ s in Ioo 0 t, g s) ^ 2 := fun t ht ↦ by
    have hsub : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2.le
    have h_s : ∫⁻ s in Ioo 0 t, g s = ENNReal.ofReal (∫ s in Ioo 0 t, h s) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hh_int.mono_set hsub)
        (ae_mono (Measure.restrict_mono hsub le_rfl) hh_nn)]
      exact lintegral_congr_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hg_ae)
    rw [h_s, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl) hh_nn))
        2]
  have h_lhs_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t ^ 2)⁻¹ * (∫ s in Ioo 0 t, h s) ^ 2) μT' := by
    have hcont := continuousOn_setIntegral_Ioo_of_integrableOn hT'.le hh_int
    exact (((continuousOn_id.pow 2).inv₀ fun t (ht : t ∈ Ioo 0 T') ↦ pow_ne_zero 2 ht.1.ne').mul
      ((hcont.mono Ioo_subset_Icc_self).pow 2)).aestronglyMeasurable measurableSet_Ioo
  have h_int_lhs : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹ * (∫ s in Ioo 0 t, h s) ^ 2)
      (Ioo 0 T') volume :=
    ⟨h_lhs_meas, (by
      rw [← h_rhs_eq]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans_le hhardy
      rw [Real.eNorm_eq_ofReal (by positivity), h_pt_eq t ht] :
      ∫⁻ t in Ioo 0 T', ‖(t ^ 2)⁻¹ * (∫ s in Ioo 0 t, h s) ^ 2‖ₑ ≤
        4 * ENNReal.ofReal (∫ t in Ioo 0 T', h t ^ 2)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top)⟩
  refine ⟨h_int_lhs, (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (integral_nonneg fun t ↦ sq_nonneg (h t)))).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal h_int_lhs (ae_of_all _ fun _ ↦ by positivity),
    setLIntegral_congr_fun measurableSet_Ioo h_pt_eq, ENNReal.ofReal_mul (by norm_num),
    show ENNReal.ofReal 4 = 4 by norm_num, ← h_rhs_eq]
  exact hhardy

/-- **$L^1$ Volterra uniqueness**: if $T' > 0$, $a \in L^1(0, T'; \mathbb{C})$, and
$v : \mathbb{R} \to \mathbb{C}$ satisfies $a v \in L^1(0, T'; \mathbb{C})$ and
$v(t) = \int_0^t a(s) v(s)\,\mathrm{d}s$ for almost every $t \in (0, T')$, then $v(t) = 0$ for
almost every $t \in (0, T')$. -/
theorem ae_eq_zero_of_ae_eq_setIntegral_Ioo_mul {T' : ℝ} (hT' : 0 < T') {a v : ℝ → ℂ}
    (ha : IntegrableOn a (Ioo 0 T') volume)
    (hav : IntegrableOn (fun s ↦ a s * v s) (Ioo 0 T') volume)
    (hv_eq : ∀ᵐ t ∂volume.restrict (Ioo 0 T'), v t = ∫ s in Ioo 0 t, a s * v s) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T'), v t = 0 := by
  let V : ℝ → ℂ := fun t ↦ ∫ s in Ioo 0 t, a s * v s
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_setIntegral_Ioo_of_integrableOn hT'.le hav)
  have hineq : ∀ᵐ t ∂volume.restrict (Ioo 0 T'), ‖V t‖ ≤ ∫ s in Ioo 0 t, ‖a s‖ * ‖V s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h_ae_t : (fun s ↦ a s * v s) =ᵐ[volume.restrict (Ioo 0 t)] fun s ↦ a s * V s := by
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)
        hv_eq] with s hs using congrArg (a s * ·) hs
    rw [show V t = ∫ s in Ioo 0 t, a s * V s from integral_congr_ae h_ae_t]
    exact (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ norm_mul (a s) (V s))
  have hnorm_zero : ∀ᵐ t ∂volume.restrict (Ioo 0 T'), ‖V t‖ = 0 :=
    ae_eq_zero_of_ae_le_setIntegral (ae_of_all _ fun t ↦ norm_nonneg (V t))
      ⟨M, (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hM t (Ioo_subset_Icc_self ht)⟩
      ha.norm hineq
  filter_upwards [hv_eq, hnorm_zero] with t ht1 ht2 using ht1.trans (norm_eq_zero.mp ht2)

private lemma integrableOn_mul_primitive_pow_complex {a : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (ha : IntegrableOn a (Ioo s t) volume) (m : ℕ) :
    IntegrableOn (fun r ↦ a r * (∫ u in Ioo s r, a u) ^ m) (Ioo s t) volume := by
  have hcont := continuousOn_setIntegral_Ioo_of_integrableOn hst ha
  refine Integrable.mono' (ha.norm.const_mul ((∫ u in Ioo s t, ‖a u‖) ^ m))
    (ha.aestronglyMeasurable.mul (((hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).pow m)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hM : ‖∫ u in Ioo s r, a u‖ ≤ ∫ u in Ioo s t, ‖a u‖ :=
    (norm_integral_le_integral_norm a).trans
      (setIntegral_mono_set ha.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Ioo_subset_Ioo_right hr.2.le).eventuallySubset)
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hM m) (norm_nonneg _)

private lemma integral_Ioo_mul_primitive_pow_complex {a : ℝ → ℂ} {s b : ℝ}
    (ha_int : IntegrableOn a (Ioo s b) volume) :
    ∀ (k : ℕ) (t : ℝ), s ≤ t → t ≤ b →
      (∫ r in Ioo s t, a r * (∫ u in Ioo s r, a u) ^ k) =
        (∫ u in Ioo s t, a u) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
  intro k; induction k with
  | zero => intro t _ _; simp
  | succ k ih =>
    intro t hst htb
    let A : ℝ → ℂ := fun r ↦ ∫ u in Ioo s r, a u
    have ha_t := ha_int.mono_set (Ioo_subset_Ioo_right htb)
    have hAk := integrableOn_mul_primitive_pow_complex hst ha_t
    have hsplit : ∀ u ∈ Ioo s t, (∫ r in Ioo s t, a r * A r ^ k) =
        (∫ r in Ioo s u, a r * A r ^ k) + ∫ r in Ioo u t, a r * A r ^ k := fun u hu ↦ by
      rw [← Ioo_union_Ico_eq_Ioo hu.1 hu.2.le, setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo s u) (h2 : _ ∈ Ico u t) ↦ not_lt_of_ge h2.1 h1.2)
          measurableSet_Ico ((hAk k).mono_set (Ioo_subset_Ioo_right hu.2.le))
          ((hAk k).mono_set fun _ hx ↦ ⟨hu.1.trans_le hx.1, hx.2⟩), integral_Ico_eq_integral_Ioo]
    let μt := volume.restrict (Ioo s t)
    let F : ℝ → ℝ → ℂ := fun u r ↦
      ({p : ℝ × ℝ | p.1 < p.2}).indicator (fun p ↦ a p.1 * (a p.2 * A p.2 ^ k)) (u, r)
    have hF_int : Integrable (Function.uncurry F) (μt.prod μt) :=
      (ha_t.mul_prod (hAk k)).indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hrow : ∀ u ∈ Ioo s t, (a u * ∫ r in Ioo u t, a r * A r ^ k) = ∫ r, F u r ∂μt :=
      fun u hu ↦ by
        rw [← integral_const_mul,
          show (fun r ↦ F u r) = (Ioi u).indicator (fun r ↦ a u * (a r * A r ^ k)) from by
            ext r; by_cases h : u < r <;> simp [F, h], setIntegral_indicator measurableSet_Ioi,
          Ioo_inter_Ioi, max_eq_right hu.1.le]
    have hswap : (∫ u in Ioo s t, a u * ∫ r in Ioo u t, a r * A r ^ k) =
        ∫ r in Ioo s t, a r * A r ^ (k + 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hrow, integral_integral_swap hF_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [show (fun u ↦ F u r) = (Iio r).indicator (fun u ↦ a u * (a r * A r ^ k)) from by
            ext u; by_cases h : u < r <;> simp [F, h], setIntegral_indicator measurableSet_Iio,
        Ioo_inter_Iio, min_eq_right hr.2.le, integral_mul_const]
      dsimp [A]; rw [pow_succ]; ring
    have hprod_eq : A t * (∫ r in Ioo s t, a r * A r ^ k) =
        (∫ u in Ioo s t, a u * A u ^ (k + 1)) / ((k + 1 : ℕ) : ℂ) +
          ∫ r in Ioo s t, a r * A r ^ (k + 1) := by
      have hsub_l : EqOn (fun u ↦ a u * ∫ r in Ioo s u, a r * A r ^ k)
          (fun u ↦ (a u * A u ^ (k + 1)) / ((k + 1 : ℕ) : ℂ)) (Ioo s t) := fun u hu ↦ by
        dsimp only; rw [ih u hu.1.le (hu.2.le.trans htb), mul_div_assoc]
      rw [← integral_mul_const,
        setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ by rw [hsplit u hu, mul_add]),
        integral_add (IntegrableOn.congr_fun ((hAk (k + 1)).div_const _) hsub_l.symm
            measurableSet_Ioo)
          (IntegrableOn.congr_fun (Integrable.integral_prod_left hF_int)
            (fun u hu ↦ (hrow u hu).symm) measurableSet_Ioo),
        hswap, setIntegral_congr_fun measurableSet_Ioo hsub_l, integral_div]
    rw [ih t hst htb] at hprod_eq
    have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hk2 : (((k + 2 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    field_simp [hk1] at hprod_eq
    change A t * A t ^ (k + 1) =
      (∫ r in Ioo s t, a r * A r ^ (k + 1)) * (1 + ((k + 1 : ℕ) : ℂ)) at hprod_eq
    rw [eq_div_iff hk2]
    calc (∫ r in Ioo s t, a r * A r ^ (k + 1)) * ((k + 2 : ℕ) : ℂ)
        = (∫ r in Ioo s t, a r * A r ^ (k + 1)) * (1 + ((k + 1 : ℕ) : ℂ)) := by push_cast; ring
      _ = A t * A t ^ (k + 1) := hprod_eq.symm
      _ = A t ^ (k + 2) := by ring

private lemma integral_Ioo_mul_cexp_setIntegral {a : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (ha : IntegrableOn a (Ioo s t) volume) :
    ∫ r in Ioo s t, a r * Complex.exp (∫ u in Ioo s r, a u) =
      Complex.exp (∫ u in Ioo s t, a u) - 1 := by
  let A : ℝ → ℂ := fun r ↦ ∫ u in Ioo s r, a u
  let M : ℝ := ∫ u in Ioo s t, ‖a u‖
  let F : ℕ → ℝ → ℂ := fun k r ↦ a r * (A r ^ k / (k.factorial : ℂ))
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo s t) volume := fun k ↦
    IntegrableOn.congr_fun ((integrableOn_mul_primitive_pow_complex hst ha k).div_const _)
      (fun r _ ↦ by dsimp [F, A]; ring) measurableSet_Ioo
  have hF_norm_le : ∀ k : ℕ, (∫ r in Ioo s t, ‖F k r‖) ≤ M * (M ^ k / (k.factorial : ℝ)) :=
    fun k ↦ by
      have hbound : ∀ᵐ r ∂volume.restrict (Ioo s t),
          ‖F k r‖ ≤ ‖a r‖ * (M ^ k / (k.factorial : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hAr : ‖A r‖ ≤ M :=
          (norm_integral_le_integral_norm a).trans
            (setIntegral_mono_set ha.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
              (Ioo_subset_Ioo_right hr.2.le).eventuallySubset)
        dsimp only [F]; rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]; gcongr
      exact (integral_mono_ae (hF_int k).norm (ha.norm.mul_const _) hbound).trans_eq
        (integral_mul_const _ _)
  have hM_sum : Summable (fun k : ℕ ↦ M * (M ^ k / (k.factorial : ℝ))) := by
    have hexp_M : HasSum (fun k : ℕ ↦ M ^ k / (k.factorial : ℝ)) (Real.exp M) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp M
    exact hexp_M.summable.mul_left M
  have hF_sum : Summable (fun k : ℕ ↦ ∫ r in Ioo s t, ‖F k r‖) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm_le hM_sum
  have h_hassum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have h_pt_sum : ∀ r, HasSum (fun k : ℕ ↦ F k r) (a r * Complex.exp (A r)) := fun r ↦ by
    have hexp_A : HasSum (fun k : ℕ ↦ A r ^ k / (k.factorial : ℂ)) (Complex.exp (A r)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (A r)
    exact hexp_A.mul_left (a r)
  rw [show (∫ r in Ioo s t, ∑' k : ℕ, F k r) = ∫ r in Ioo s t, a r * Complex.exp (A r) from
    integral_congr_ae (.of_forall fun r ↦ (h_pt_sum r).tsum_eq)] at h_hassum
  have h_term_eq : ∀ k : ℕ, (∫ r in Ioo s t, F k r) =
      A t ^ (k + 1) / ((k + 1).factorial : ℂ) := fun k ↦ by
    have hf_eq : (∫ r in Ioo s t, F k r) =
        (∫ r in Ioo s t, a r * A r ^ k) / (k.factorial : ℂ) := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by dsimp [F]; ring
    rw [hf_eq, integral_Ioo_mul_primitive_pow_complex ha k t hst le_rfl, div_div,
      Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℂ)]
  simp_rw [h_term_eq] at h_hassum
  have hexp_At : HasSum (fun k : ℕ ↦ A t ^ k / (k.factorial : ℂ)) (Complex.exp (A t)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (A t)
  rw [← hasSum_nat_add_iff' 1] at hexp_At
  exact h_hassum.unique (by simpa [Finset.sum_range_one] using hexp_At)

/-- **Scalar $L^1$ variation-of-constants formula**: if $T' > 0$, $a, g \in L^1(0, T'; \mathbb{C})$,
and $y(t) \coloneqq \int_0^t \exp(\int_s^t a(r)\,\mathrm{d}r)\,g(s)\,\mathrm{d}s$, then $a y$ is
integrable on $(0, T')$ and for every $t \in [0, T']$,
$$y(t) = \int_0^t a(r) y(r)\,\mathrm{d}r + \int_0^t g(s)\,\mathrm{d}s.$$ -/
theorem setIntegral_Ioo_cexp_setIntegral_mul_eq {T' : ℝ} (hT' : 0 < T') {a g : ℝ → ℂ}
    (ha : IntegrableOn a (Ioo 0 T') volume) (hg : IntegrableOn g (Ioo 0 T') volume) :
    let y : ℝ → ℂ := fun t ↦ ∫ s in Ioo 0 t, Complex.exp (∫ r in Ioo s t, a r) * g s
    IntegrableOn (fun r ↦ a r * y r) (Ioo 0 T') volume ∧
      ∀ t ∈ Icc 0 T', y t = (∫ r in Ioo 0 t, a r * y r) + ∫ s in Ioo 0 t, g s := by
  intro y
  let A : ℝ → ℂ := fun t ↦ ∫ u in Ioo 0 t, a u
  have hA_cont : ContinuousOn A (Icc 0 T') := continuousOn_setIntegral_Ioo_of_integrableOn hT'.le ha
  have h_iv_int : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → q ≤ T' → IntervalIntegrable a volume p q :=
    fun {p q} hp0 hpq hqT' ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hpq).mpr
      (ha.mono_set fun _ hx ↦ ⟨hp0.trans_lt hx.1, hx.2.trans_le hqT'⟩)
  have h_exp_diff : ∀ {s r : ℝ}, 0 ≤ s → s ≤ r → r ≤ T' →
      Complex.exp (∫ u in Ioo s r, a u) = Complex.exp (A r - A s) := fun hs0 hsr hrT' ↦ by
    congr 1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (h_iv_int le_rfl hs0 (hsr.trans hrT')) (h_iv_int hs0 hsr hrT')
    rw [intervalIntegral.integral_of_le hs0, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hsr, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (hs0.trans hsr), integral_Ioc_eq_integral_Ioo] at hadj
    exact eq_sub_of_add_eq' hadj
  let M : ℝ := Real.exp (∫ u in Ioo 0 T', ‖a u‖)
  have h_exp_le : ∀ {s r : ℝ}, 0 ≤ s → r ≤ T' → ‖Complex.exp (∫ u in Ioo s r, a u)‖ ≤ M := by
    intro s r hs0 hrT'
    rcases lt_or_ge s r with hsr | hrs
    · rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr <| (Complex.re_le_norm _).trans <|
        (norm_integral_le_integral_norm a).trans <|
          setIntegral_mono_set ha.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Ioo_subset_Ioo hs0 hrT').eventuallySubset
    · rw [Ioo_eq_empty (not_lt.mpr hrs), setIntegral_empty, Complex.exp_zero, norm_one]
      exact Real.one_le_exp (integral_nonneg fun _ ↦ norm_nonneg _)
  let μT' := volume.restrict (Ioo 0 T')
  let K : ℝ → ℝ → ℂ := fun s r ↦
    ({p : ℝ × ℝ | p.1 < p.2}).indicator
      (fun p ↦ a p.2 * (Complex.exp (A p.2 - A p.1) * g p.1)) (s, r)
  have hK_int : Integrable (Function.uncurry K) (μT'.prod μT') := by
    have hA_meas : AEStronglyMeasurable A μT' :=
      (hA_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    have hexp_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Complex.exp (A p.2 - A p.1))
        (μT'.prod μT') :=
      Complex.continuous_exp.comp_aestronglyMeasurable (hA_meas.comp_snd.sub hA_meas.comp_fst)
    have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μT'.prod μT') :=
      (ha.aestronglyMeasurable.comp_snd.mul
        (hexp_meas.mul hg.aestronglyMeasurable.comp_fst)).indicator
        (isOpen_lt continuous_fst continuous_snd).measurableSet
    refine ((hg.norm.const_mul M).mul_prod ha.norm).mono' hK_meas ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo))] with
      ⟨s, r⟩ ⟨hs, hr⟩
    dsimp only [Function.uncurry, K]
    by_cases hsr : s < r
    · simp only [indicator, mem_ofPred_eq, hsr, ↓reduceIte, norm_mul,
        ← h_exp_diff hs.1.le hsr.le hr.2.le]
      calc ‖a r‖ * (‖Complex.exp (∫ u in Ioo s r, a u)‖ * ‖g s‖)
          ≤ ‖a r‖ * (M * ‖g s‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (h_exp_le hs.1.le hr.2.le) (norm_nonneg _))
              (norm_nonneg _)
        _ = M * ‖g s‖ * ‖a r‖ := by ring
    · simp only [indicator, mem_ofPred_eq, hsr, ↓reduceIte, norm_zero]
      exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hay_eq_on : ∀ u ≤ T', ∀ r ∈ Ioo 0 u,
      a r * y r = ∫ s in Ioo 0 u, K s r := fun u huT' r hr ↦ by
    have hcol : ∀ s ∈ Ioo 0 u, K s r =
        (Iio r).indicator (fun s ↦ a r * (Complex.exp (∫ w in Ioo s r, a w) * g s)) s :=
      fun s hs ↦ by
        by_cases hsr : s < r
        · simp [K, hsr, h_exp_diff hs.1.le hsr.le (hr.2.le.trans huT')]
        · simp [K, hsr]
    rw [setIntegral_congr_fun measurableSet_Ioo hcol, setIntegral_indicator measurableSet_Iio,
      Ioo_inter_Iio, min_eq_right hr.2.le, integral_const_mul]
  refine ⟨IntegrableOn.congr_fun hK_int.integral_prod_right
      (fun r hr ↦ (hay_eq_on T' le_rfl r hr).symm) measurableSet_Ioo, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp [y]
  have hsub_t : Ioo 0 t ⊆ Ioo 0 T' := Ioo_subset_Ioo_right ht.2
  let μt := volume.restrict (Ioo 0 t)
  have hKt_int : Integrable (Function.uncurry K) (μt.prod μt) :=
    hK_int.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub_t le_rfl)
      (Measure.restrict_mono hsub_t le_rfl))
  have h_swap : (∫ r, ∫ s, K s r ∂μt ∂μt) =
      ∫ s in Ioo 0 t, (Complex.exp (∫ u in Ioo s t, a u) - 1) * g s := by
    rw [← integral_integral_swap hKt_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hrow : ∀ r ∈ Ioo 0 t, K s r =
        (Ioi s).indicator (fun r ↦ (a r * Complex.exp (∫ u in Ioo s r, a u)) * g s) r :=
      fun r hr ↦ by
        by_cases hsr : s < r
        · simp only [K, indicator, mem_ofPred_eq, hsr, ↓reduceIte, mem_Ioi,
            ← h_exp_diff hs.1.le hsr.le (hr.2.le.trans ht.2), mul_assoc]
        · simp [K, hsr]
    rw [setIntegral_congr_fun measurableSet_Ioo hrow, setIntegral_indicator measurableSet_Ioi,
      Ioo_inter_Ioi, max_eq_right hs.1.le, integral_mul_const,
      integral_Ioo_mul_cexp_setIntegral hs.2.le
        (ha.mono_set fun _ hx ↦ ⟨hs.1.trans hx.1, hx.2.trans_le ht.2⟩)]
  have h_exp_g_int : IntegrableOn
      (fun s ↦ Complex.exp (∫ r in Ioo s t, a r) * g s) (Ioo 0 t) volume := by
    have hexp_s_meas : AEStronglyMeasurable (fun s ↦ Complex.exp (A t - A s)) μt :=
      Complex.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub
        ((hA_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono (hsub_t.trans Ioo_subset_Icc_self) le_rfl)))
    refine ((hg.mono_set hsub_t).norm.const_mul M).mono'
      ((hexp_s_meas.mul (hg.mono_set hsub_t).aestronglyMeasurable).congr <|
        (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          dsimp only [Pi.mul_apply]; rw [h_exp_diff hs.1.le hs.2.le ht.2])
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h_exp_le hs.1.le ht.2) (norm_nonneg _))
  rw [setIntegral_congr_fun measurableSet_Ioo (hay_eq_on t ht.2), h_swap,
    show (∫ s in Ioo 0 t, (Complex.exp (∫ u in Ioo s t, a u) - 1) * g s) =
      y t - ∫ s in Ioo 0 t, g s by
      rw [show (fun s ↦ (Complex.exp (∫ u in Ioo s t, a u) - 1) * g s) =
          fun s ↦ Complex.exp (∫ r in Ioo s t, a r) * g s - g s by ext s; ring,
        integral_sub h_exp_g_int (hg.mono_set hsub_t)],
    sub_add_cancel]

end HardyVolterra

end MeasureTheory
