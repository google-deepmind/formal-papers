module

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.PlanarProjection
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.MeasureTheory.Measure.Vague

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic

/-!
# Vague Continuity of Box-Localized Planar Record Projections

This module establishes closure of open-set integrality under vague limits and proves vague
continuity of box-localized planar record-time and record-value functionals at simple locally
finite configurations with pairwise distinct coordinates and null box frontier.

## Main declarations

- `ProbabilityTheory.IsIntegerValuedOnOpens`,
  `ProbabilityTheory.isIntegerValuedOnOpens_def`,
  `ProbabilityTheory.isIntegerValuedOnOpens_of_isIntegerValued`,
  `ProbabilityTheory.isIntegerValuedOnOpens_sum_dirac`,
  `ProbabilityTheory.isIntegerValuedOnOpens_of_vague_tendsto`: open-set integrality and closure
  under vague convergence.
- `ProbabilityTheory.tendsto_integral_recordSubmeasure_box_of_vague`,
  `ProbabilityTheory.tendsto_integral_recordTimeBoxMeasure_of_vague`,
  `ProbabilityTheory.tendsto_integral_recordValueBoxMeasure_of_vague`: vague continuity of
  box-localized record integrals.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal CompactlySupported

namespace ProbabilityTheory

section VagueContinuity

/-- A measure `μ` on a topological space `X` is **integer-valued on open sets** if every open set
of finite measure has natural-number mass. -/
def IsIntegerValuedOnOpens {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (μ : Measure X) : Prop :=
  ∀ ⦃U : Set X⦄, IsOpen U → μ U < ∞ → ∃ n : ℕ, μ U = n

/-- Defining characterization of `IsIntegerValuedOnOpens`. -/
theorem isIntegerValuedOnOpens_def {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} :
    IsIntegerValuedOnOpens μ ↔ ∀ ⦃U : Set X⦄, IsOpen U → μ U < ∞ → ∃ n : ℕ, μ U = n := (Iff.rfl)

/-- Every Borel integer-valued measure is integer-valued on open sets. -/
theorem isIntegerValuedOnOpens_of_isIntegerValued {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] {μ : Measure X} (hμ : μ.IsIntegerValued) :
    IsIntegerValuedOnOpens μ := fun _ hU hfin ↦ hμ.exists_eq_natCast hU.measurableSet hfin

/-- Every countable sum of Dirac measures is integer-valued on open sets. -/
theorem isIntegerValuedOnOpens_sum_dirac {X ι : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] (x : ι → X) :
    IsIntegerValuedOnOpens (Measure.sum fun i ↦ Measure.dirac (x i)) :=
  isIntegerValuedOnOpens_of_isIntegerValued
    (Measure.IsIntegerValued.sum fun i ↦ Measure.isIntegerValued_dirac (x i))

private lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X]
    (S : Finset ι) (μ : ι → Measure X) (s : Set X) :
    (∑ i ∈ S, μ i) s = ∑ i ∈ S, μ i s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma standardBorelSpace_Ioi_zero : StandardBorelSpace (Set.Ioi (0 : ℝ)) :=
  isOpen_Ioi.measurableSet.standardBorel

/-- Open-set integrality is preserved under vague limits of locally finite measures on a locally
compact second-countable metric space. -/
theorem isIntegerValuedOnOpens_of_vague_tendsto {X ι : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {l : Filter ι} [NeBot l]
    {μs : ι → Measure X} {μ : Measure X}
    [∀ i, IsLocallyFiniteMeasure (μs i)] [IsLocallyFiniteMeasure μ]
    (hint : ∀ i, IsIntegerValuedOnOpens (μs i))
    (hvague : ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ))) :
    IsIntegerValuedOnOpens μ := by
  classical
  have hcont_nat : ∀ {V : Set X}, IsOpen V → IsCompact (closure V) → μ (frontier V) = 0 →
      ∃ n : ℕ, μ V = n := by
    intro V hV hVc hfr
    have htend : Tendsto (fun i ↦ μs i V) l (𝓝 (μ V)) :=
      Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported
        hvague hV.measurableSet hVc hfr
    have hfin : μ V < ∞ := (measure_mono subset_closure).trans_lt hVc.measure_lt_top
    have hev_lt : ∀ᶠ i in l, μs i V < ∞ := htend.eventually (gt_mem_nhds hfin)
    have htendR : Tendsto (fun i ↦ (μs i V).toReal) l (𝓝 (μ V).toReal) :=
      (ENNReal.continuousAt_toReal hfin.ne).tendsto.comp htend
    have hnat_ev : ∀ᶠ i in l, ∃ n : ℕ, (μs i V).toReal = (n : ℝ) := by
      filter_upwards [hev_lt] with i hi
      obtain ⟨n, hn⟩ := hint i hV hi
      exact ⟨n, by simp [hn]⟩
    have hclose : ∀ᶠ i in l, |(μs i V).toReal - (μ V).toReal| < 1 / 4 :=
      (Metric.tendsto_nhds.mp htendR) (1 / 4) (by norm_num)
    obtain ⟨i₀, ⟨n₀, hn₀⟩, hi₀⟩ := (hnat_ev.and hclose).exists
    have heq_ev : ∀ᶠ i in l, (μs i V).toReal = (n₀ : ℝ) := by
      filter_upwards [hnat_ev, hclose] with i ⟨n, hn⟩ hi
      have hdiff : |(n : ℝ) - (n₀ : ℝ)| < 1 / 2 := by
        have h1 := abs_sub_le ((μs i V).toReal) ((μ V).toReal) ((μs i₀ V).toReal)
        rw [abs_sub_comm ((μ V).toReal) ((μs i₀ V).toReal)] at h1
        have h2 : |(μs i V).toReal - (μs i₀ V).toReal| < 1 / 2 := by linarith
        simpa only [hn, hn₀] using h2
      have hne : n = n₀ := by
        by_contra h
        have h1 : (1 : ℝ) ≤ |(n : ℝ) - (n₀ : ℝ)| := by
          rcases lt_or_gt_of_ne h with hlt | hgt
          · have : (n : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (n₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        linarith
      rw [hn, hne]
    have hR : (μ V).toReal = (n₀ : ℝ) :=
      tendsto_nhds_unique htendR (tendsto_const_nhds.congr' (heq_ev.mono fun _ h ↦ h.symm))
    exact ⟨n₀, by rw [← ENNReal.ofReal_toReal hfin.ne, hR, ENNReal.ofReal_natCast]⟩
  intro U hU hUfin
  have hball_exists : ∀ x ∈ U, ∃ r > 0, IsCompact (closure (Metric.ball x r)) ∧
      closure (Metric.ball x r) ⊆ U ∧ μ (frontier (Metric.ball x r)) = 0 := by
    intro x hx
    obtain ⟨ε₁, hε₁, hsub₁⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨ε₂, hε₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hKnhds
    let δ : ℝ := min (ε₁ / 2) (ε₂ / 2)
    have hδ : 0 < δ := lt_min (half_pos hε₁) (half_pos hε₂)
    have hfin_ball : μ (Metric.ball x δ) < ∞ :=
      (measure_mono ((Metric.ball_subset_ball (by linarith [min_le_right (ε₁ / 2) (ε₂ / 2)])).trans
        hsub₂)).trans_lt hKc.measure_lt_top
    have hcount : {r : ℝ | r ∈ Ioo 0 δ ∧ μ (Metric.sphere x r) ≠ 0}.Countable := by
      have hdisj : Pairwise fun r₁ r₂ : ℝ ↦ Disjoint (Metric.sphere x r₁) (Metric.sphere x r₂) := by
        intro r₁ r₂ hne
        rw [Set.disjoint_left]
        intro y hy1 hy2
        exact hne (by simpa [Metric.mem_sphere] using hy1.symm.trans hy2)
      have hsub_s : ∀ r ∈ Ioo 0 δ, Metric.sphere x r ⊆ Metric.ball x δ := by
        intro r hr y hy
        simp only [Metric.mem_sphere] at hy
        simp only [Metric.mem_ball, hy]
        exact hr.2
      have hcov : {r : ℝ | r ∈ Ioo 0 δ ∧ μ (Metric.sphere x r) ≠ 0} =
          ⋃ n : ℕ, {r : ℝ | r ∈ Ioo 0 δ ∧ ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ (Metric.sphere x r)} := by
        ext r
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨hr, hne⟩
          have hpos : 0 < μ (Metric.sphere x r) := pos_iff_ne_zero.mpr hne
          obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
          exact ⟨n, hr, le_of_lt (lt_of_le_of_lt
            (ENNReal.inv_le_inv.mpr (by norm_cast; omega)) hn)⟩
        · rintro ⟨n, hr, hle⟩
          refine ⟨hr, fun h0 ↦ ?_⟩
          rw [h0] at hle
          exact (ENNReal.inv_pos.mpr (by simp)).not_ge hle
      rw [hcov]
      refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
      by_contra hinf
      rw [Set.not_finite] at hinf
      obtain ⟨M, hM⟩ := exists_nat_gt ((μ (Metric.ball x δ)).toReal * ((n : ℝ) + 1))
      obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq M
      have hsum : ∑ r ∈ F, μ (Metric.sphere x r) ≤ μ (Metric.ball x δ) := by
        rw [← measure_biUnion_finset
          (fun r₁ _ r₂ _ hne ↦ hdisj hne) (fun _ _ ↦ Metric.isClosed_sphere.measurableSet)]
        exact measure_mono (iUnion₂_subset fun r hr ↦ hsub_s r (hFsub hr).1)
      have hlow : (M : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ ∑ r ∈ F, μ (Metric.sphere x r) := by
        calc
          (M : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹
              = ∑ _r ∈ F, ((n : ℝ≥0∞) + 1)⁻¹ := by simp [hFcard]
          _ ≤ ∑ r ∈ F, μ (Metric.sphere x r) :=
              Finset.sum_le_sum fun r hr ↦ (hFsub hr).2
      have hle_fin : (M : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ (Metric.ball x δ) :=
        hlow.trans hsum
      have hle_R : (M : ℝ) / ((n : ℝ) + 1) ≤ (μ (Metric.ball x δ)).toReal := by
        have h1 := ENNReal.toReal_mono hfin_ball.ne hle_fin
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
          ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one, ← div_eq_mul_inv] at h1
        exact h1
      have : (M : ℝ) ≤ (μ (Metric.ball x δ)).toReal * ((n : ℝ) + 1) :=
        (div_le_iff₀ (by positivity)).mp hle_R
      linarith
    have huncount : ¬ (Ioo 0 δ).Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hδ, not_le]
      exact Cardinal.aleph0_lt_continuum
    have hne_diff : (Ioo 0 δ \ {r : ℝ | r ∈ Ioo 0 δ ∧ μ (Metric.sphere x r) ≠ 0}).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
      exact huncount (hcount.mono hem)
    obtain ⟨r, hrIoo, hrnot⟩ := hne_diff
    have hsphere0 : μ (Metric.sphere x r) = 0 := by
      by_contra hne; exact hrnot ⟨hrIoo, hne⟩
    have hcl_sub_closedBall : closure (Metric.ball x r) ⊆ Metric.closedBall x r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hcb_sub_K : Metric.closedBall x r ⊆ K :=
      (Metric.closedBall_subset_ball
        (by linarith [hrIoo.2, min_le_right (ε₁ / 2) (ε₂ / 2)])).trans hsub₂
    have hcb_sub_U : Metric.closedBall x r ⊆ U :=
      (Metric.closedBall_subset_ball
        (by linarith [hrIoo.2, min_le_left (ε₁ / 2) (ε₂ / 2)])).trans hsub₁
    refine ⟨r, hrIoo.1,
      hKc.of_isClosed_subset isClosed_closure (hcl_sub_closedBall.trans hcb_sub_K),
      hcl_sub_closedBall.trans hcb_sub_U, ?_⟩
    exact le_antisymm ((measure_mono Metric.frontier_ball_subset_sphere).trans_eq hsphere0) zero_le
  choose r hr_pos hr_comp hr_sub hr_fr using hball_exists
  let cover : Set (Set X) := {V | ∃ x, ∃ hx : x ∈ U, V = Metric.ball x (r x hx)}
  have hU_eq : U = ⋃₀ cover := by
    ext y
    simp only [mem_sUnion, cover, mem_ofPred_eq]
    constructor
    · intro hy
      exact ⟨Metric.ball y (r y hy), ⟨y, hy, rfl⟩, Metric.mem_ball_self (hr_pos y hy)⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      exact hr_sub x hx (subset_closure hy)
  obtain ⟨T, hTcount, hTsub, hTeq⟩ :=
    TopologicalSpace.isOpen_sUnion_countable cover
      (by rintro _ ⟨x, hx, rfl⟩; exact Metric.isOpen_ball)
  rw [← hU_eq] at hTeq
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp only [sUnion_empty] at hTeq
    exact ⟨0, by rw [← hTeq, measure_empty, Nat.cast_zero]⟩
  · obtain ⟨seq, hseq⟩ := hTcount.exists_eq_range hTne
    let W (m : ℕ) : Set X := ⋃ k ∈ Finset.range (m + 1), seq k
    have hseq_prop (k : ℕ) : IsOpen (seq k) ∧ IsCompact (closure (seq k)) ∧
        closure (seq k) ⊆ U ∧ μ (frontier (seq k)) = 0 := by
      have hk : seq k ∈ cover := hTsub (hseq ▸ mem_range_self k)
      rcases hk with ⟨x, hx, hxk⟩
      rw [hxk]
      exact ⟨Metric.isOpen_ball, hr_comp x hx, hr_sub x hx, hr_fr x hx⟩
    have hW_nat (m : ℕ) : ∃ n : ℕ, μ (W m) = n := by
      refine hcont_nat ?_ ?_ ?_
      · exact isOpen_biUnion fun k _ ↦ (hseq_prop k).1
      · have hcl : closure (W m) = ⋃ k ∈ Finset.range (m + 1), closure (seq k) :=
          (Finset.finite_toSet _).closure_biUnion _
        rw [hcl]
        exact (Finset.range (m + 1)).isCompact_biUnion fun k _ ↦ (hseq_prop k).2.1
      · have hfr_sub : frontier (W m) ⊆ ⋃ k ∈ Finset.range (m + 1), frontier (seq k) := by
          have h1 : frontier (W m) ⊆ closure (W m) \ W m := by
            intro x hx
            exact ⟨hx.1, fun hxW ↦
              hx.2 ((isOpen_biUnion fun k _ ↦ (hseq_prop k).1).interior_eq ▸ hxW)⟩
          intro x hx
          have hx1 := h1 hx
          have hxcl_u : x ∈ ⋃ k ∈ Finset.range (m + 1), closure (seq k) := by
            have hcl : closure (W m) = ⋃ k ∈ Finset.range (m + 1), closure (seq k) :=
              (Finset.finite_toSet _).closure_biUnion _
            exact hcl ▸ hx1.1
          rcases mem_iUnion₂.mp hxcl_u with ⟨k, hk, hxcl⟩
          refine mem_iUnion₂.mpr ⟨k, hk, hxcl, ?_⟩
          intro hxint
          exact hx1.2 (mem_iUnion₂.mpr ⟨k, hk, interior_subset hxint⟩)
        refine le_antisymm ((measure_mono hfr_sub).trans ?_) zero_le
        calc
          μ (⋃ k ∈ Finset.range (m + 1), frontier (seq k))
              ≤ ∑ k ∈ Finset.range (m + 1), μ (frontier (seq k)) := measure_biUnion_finset_le _ _
          _ = 0 := by simp [fun k ↦ (hseq_prop k).2.2.2]
    have hW_mono : Monotone W := fun _ _ hm ↦
      biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hm 1))
    have hW_iUnion : ⋃ m : ℕ, W m = U := by
      rw [← hTeq, hseq, sUnion_range]
      ext x
      simp only [W, mem_iUnion, Finset.mem_range]
      exact ⟨fun ⟨_, k, _, hxk⟩ ↦ ⟨k, hxk⟩, fun ⟨k, hxk⟩ ↦ ⟨k, k, Nat.lt_succ_self k, hxk⟩⟩
    have hsup : μ U = ⨆ m : ℕ, μ (W m) := by
      rw [← hW_iUnion, hW_mono.measure_iUnion]
    choose n hn using hW_nat
    have hn_le (m : ℕ) : (n m : ℝ≥0∞) ≤ μ U := by
      rw [← hn m, hsup]; exact le_iSup (fun k ↦ μ (W k)) m
    have hfin_range : (Set.range n).Finite := by
      refine (Set.finite_Iic ⌊(μ U).toReal⌋₊).subset ?_
      rintro _ ⟨m, rfl⟩
      have h1 : (n m : ℝ) ≤ (μ U).toReal := by
        simpa [ENNReal.toReal_natCast] using ENNReal.toReal_mono hUfin.ne (hn_le m)
      exact Nat.le_floor h1
    obtain ⟨m₀, hm₀⟩ := hfin_range.toFinset.exists_max_image id
      (by simpa [Set.Finite.toFinset_nonempty] using Set.range_nonempty n)
    obtain ⟨k₀, rfl⟩ := hfin_range.mem_toFinset.mp hm₀.1
    refine ⟨n k₀, le_antisymm ?_ (hn_le k₀)⟩
    rw [hsup]
    refine iSup_le fun m ↦ ?_
    rw [hn m]
    exact_mod_cast hm₀.2 (n m) (hfin_range.mem_toFinset.mpr (mem_range_self m))

private lemma exists_unique_atom_mem_of_isIntegerValuedOnOpens_eq_one {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {μ : Measure X} (hint : IsIntegerValuedOnOpens μ)
    {U : Set X} (hU : IsOpen U) (h1 : μ U = 1) :
    ∃ x ∈ U, μ.restrict U = Measure.dirac x := by
  have hne : (U ∩ μ.support).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : μ U = 0 := by
      have hsub : U ⊆ μ.supportᶜ := Set.subset_compl_iff_disjoint_right.mpr
        (Set.disjoint_iff_inter_eq_empty.mpr hempty)
      exact le_antisymm ((measure_mono hsub).trans_eq Measure.measure_compl_support) zero_le
    rw [h1] at h0
    exact one_ne_zero h0
  obtain ⟨x, hxU, hxsupp⟩ := hne
  refine ⟨x, hxU, ?_⟩
  have hV_eq_one : ∀ V, IsOpen V → V ⊆ U → x ∈ V → μ V = 1 := by
    intro V hV hVU hxV
    have hpos : 0 < μ V := (Measure.mem_support_iff_forall x).mp hxsupp V (hV.mem_nhds hxV)
    have hle : μ V ≤ 1 := h1 ▸ measure_mono hVU
    obtain ⟨n, hn⟩ := hint hV (hle.trans_lt ENNReal.one_lt_top)
    have hge : 1 ≤ μ V := by
      rw [hn] at hpos ⊢
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa using hpos.ne')
    exact le_antisymm hle hge
  have hzero_diff : μ (U \ {x}) = 0 := by
    by_contra hne0
    have hne' : ((U \ {x}) ∩ μ.support).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      have hsub : U \ {x} ⊆ μ.supportᶜ := Set.subset_compl_iff_disjoint_right.mpr
        (Set.disjoint_iff_inter_eq_empty.mpr hem)
      exact hne0 (le_antisymm ((measure_mono hsub).trans_eq Measure.measure_compl_support) zero_le)
    obtain ⟨y, ⟨hyU, hyx⟩, hysupp⟩ := hne'
    obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, hyV₂, hdisj⟩ := t2_separation (Ne.symm hyx)
    have h1V₁ : μ (V₁ ∩ U) = 1 := hV_eq_one _ (hV₁.inter hU) inter_subset_right ⟨hxV₁, hxU⟩
    have hposV₂ : 0 < μ (V₂ ∩ U) :=
      (Measure.mem_support_iff_forall y).mp hysupp _ ((hV₂.inter hU).mem_nhds ⟨hyV₂, hyU⟩)
    have hfinV₂ : μ (V₂ ∩ U) < ∞ :=
      (measure_mono inter_subset_right).trans_lt (h1 ▸ ENNReal.one_lt_top)
    obtain ⟨n₂, hn₂⟩ := hint (hV₂.inter hU) hfinV₂
    have hgeV₂ : 1 ≤ μ (V₂ ∩ U) := by
      rw [hn₂] at hposV₂ ⊢
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa using hposV₂.ne')
    have htwo : (2 : ℝ≥0∞) ≤ μ U := by
      calc
        (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ ≤ μ (V₁ ∩ U) + μ (V₂ ∩ U) := add_le_add h1V₁.ge hgeV₂
        _ = μ ((V₁ ∩ U) ∪ (V₂ ∩ U)) :=
            (measure_union (hdisj.mono inter_subset_left inter_subset_left)
              (hV₂.inter hU).measurableSet).symm
        _ ≤ μ U := measure_mono (union_subset inter_subset_right inter_subset_right)
    rw [h1] at htwo
    exact (by norm_num : ¬ ((2 : ℝ≥0∞) ≤ 1)) htwo
  have hsing : μ {x} = 1 := by
    have hsplit : U = {x} ∪ (U \ {x}) := by
      ext y; by_cases h : y = x <;> simp [h, hxU]
    have hdisj_x : Disjoint ({x} : Set X) (U \ {x}) :=
      disjoint_singleton_left.mpr fun (h : x ∈ U \ {x}) ↦ h.2 rfl
    rw [hsplit, measure_union hdisj_x (hU.sdiff isClosed_singleton).measurableSet,
      hzero_diff, add_zero] at h1
    exact h1
  ext s hs
  rw [Measure.restrict_apply hs, Measure.dirac_apply' x hs]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, Pi.one_apply]
    have hsub1 : {x} ⊆ s ∩ U := singleton_subset_iff.mpr ⟨hxs, hxU⟩
    have hsub2 : s ∩ U ⊆ {x} ∪ (U \ {x}) := fun y hy ↦ by
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hy.2, hyx⟩
    refine le_antisymm ?_ (hsing ▸ measure_mono hsub1)
    calc
      μ (s ∩ U) ≤ μ ({x} ∪ (U \ {x})) := measure_mono hsub2
      _ ≤ μ {x} + μ (U \ {x}) := measure_union_le _ _
      _ = 1 := by simp [hsing, hzero_diff]
  · rw [Set.indicator_of_notMem hxs]
    have hsub : s ∩ U ⊆ U \ {x} := fun y hy ↦ ⟨hy.2, fun hyx ↦ hxs (hyx ▸ hy.1)⟩
    exact le_antisymm ((measure_mono hsub).trans_eq hzero_diff) zero_le

private lemma exists_finset_atoms_of_simple_box {t₀ T : Set.Ioi (0 : ℝ)} {a M : ℝ}
    {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)} [IsLocallyFiniteMeasure ξ]
    (hint : ξ.IsIntegerValued) (hsimple : ∀ p, ξ {p} ≤ 1)
    (hfr : ξ (frontier (recordBox t₀ T a M)) = 0) :
    ∃ S : Finset (Set.Ioi (0 : ℝ) × ℝ),
      (∀ p ∈ S, p ∈ interior (recordBox t₀ T a M)) ∧
      ξ.restrict (recordBox t₀ T a M) = ∑ p ∈ S, Measure.dirac p := by
  classical
  let := standardBorelSpace_Ioi_zero
  let B := recordBox t₀ T a M
  have hB_fin : ξ B < ∞ := (isCompact_recordBox t₀ T a M).measure_lt_top
  let μ := ξ.restrict B
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hB_fin.ne
  have hμ_int : μ.IsIntegerValued := hint.restrict
  have hμ_sum : μ = Measure.sum fun p : μ.positiveSingletons ↦
      μ {(p : Set.Ioi (0 : ℝ) × ℝ)} • Measure.dirac (p : Set.Ioi (0 : ℝ) × ℝ) :=
    hμ_int.eq_sum_smul_dirac
  have hmass_one (p : μ.positiveSingletons) : μ {(p : Set.Ioi (0 : ℝ) × ℝ)} = 1 := by
    have hpos : μ {(p : Set.Ioi (0 : ℝ) × ℝ)} ≠ 0 :=
      (Measure.mem_positiveSingletons_iff μ p.val).mp p.property
    have hge : 1 ≤ μ {(p : Set.Ioi (0 : ℝ) × ℝ)} := hμ_int.one_le_apply hpos
    have hle : μ {(p : Set.Ioi (0 : ℝ) × ℝ)} ≤ 1 :=
      (Measure.restrict_le_self _).trans (hsimple p.val)
    exact le_antisymm hle hge
  have hpos_fin : μ.positiveSingletons.Finite := by
    have htot : ∑' p : μ.positiveSingletons, (1 : ℝ≥0∞) ≠ ∞ := by
      have h1 : μ univ = ∑' p : μ.positiveSingletons, (1 : ℝ≥0∞) := by
        conv_lhs => rw [hμ_sum]
        rw [Measure.sum_apply _ MeasurableSet.univ]
        refine tsum_congr fun p ↦ ?_
        simp [hmass_one p]
      rw [← h1]
      exact measure_ne_top μ univ
    have hft : Finite μ.positiveSingletons := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      exact htot (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero)
    exact Set.toFinite μ.positiveSingletons
  refine ⟨hpos_fin.toFinset, ?_, ?_⟩
  · intro p hp
    have hp_pos : μ {p} ≠ 0 :=
      (Measure.mem_positiveSingletons_iff μ p).mp (hpos_fin.mem_toFinset.mp hp)
    have hpB : p ∈ B := by
      by_contra hpnot
      rw [Measure.restrict_apply (measurableSet_singleton p)] at hp_pos
      have hem : {p} ∩ B = ∅ := by
        ext q
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hpnot
      rw [hem, measure_empty] at hp_pos
      exact hp_pos rfl
    have hpnotfr : p ∉ frontier B := by
      intro hpfr
      have h0 : ξ {p} = 0 :=
        le_antisymm ((measure_mono (singleton_subset_iff.mpr hpfr)).trans_eq hfr) zero_le
      exact hp_pos (le_antisymm ((Measure.restrict_le_self _).trans_eq h0) zero_le)
    have hclB : closure B = B := (isCompact_recordBox t₀ T a M).isClosed.closure_eq
    rw [frontier, hclB, Set.mem_sdiff] at hpnotfr
    exact not_not.mp fun hni ↦ hpnotfr ⟨hpB, hni⟩
  · ext s hs
    change μ s = (∑ p ∈ hpos_fin.toFinset, Measure.dirac p) s
    conv_lhs => rw [hμ_sum]
    rw [Measure.sum_apply _ hs, measure_finset_sum_apply]
    have heq : (∑' p : μ.positiveSingletons, (μ {p.val} • Measure.dirac p.val) s) =
        ∑' p : μ.positiveSingletons, Measure.dirac p.val s :=
      tsum_congr fun p ↦ by simp [hmass_one p]
    let : Fintype μ.positiveSingletons := hpos_fin.fintype
    rw [heq, tsum_fintype (L := SummationFilter.unconditional _)]
    rw [← Finset.sum_coe_sort hpos_fin.toFinset (fun p ↦ Measure.dirac p s)]
    refine Finset.sum_nbij
        (fun p : μ.positiveSingletons ↦ ⟨p.val, hpos_fin.mem_toFinset.mpr p.property⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : hpos_fin.toFinset → _) h))
      (fun q _ ↦ ⟨⟨q.val, hpos_fin.mem_toFinset.mp q.property⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)

private lemma recordSubmeasure_finset_sum_dirac
    (S : Finset (Set.Ioi (0 : ℝ) × ℝ)) :
    recordSubmeasure (∑ p ∈ S, Measure.dirac p) =
      ∑ p ∈ S.filter (fun p ↦ ∀ q ∈ S, q.1 < p.1 → q.2 < p.2), Measure.dirac p := by
  classical
  let μ : Measure (Set.Ioi (0 : ℝ) × ℝ) := ∑ p ∈ S, Measure.dirac p
  have hrec_iff (p : Set.Ioi (0 : ℝ) × ℝ) :
      μ (blockingQuadrant p) = 0 ↔ ∀ q ∈ S, q.1 < p.1 → q.2 < p.2 := by
    rw [measure_finset_sum_apply, Finset.sum_eq_zero_iff]
    refine forall₂_congr fun q _ ↦ ?_
    rw [Measure.dirac_apply' q (measurableSet_blockingQuadrant p)]
    by_cases hmem : q ∈ blockingQuadrant p
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hmem' : q.1 < p.1 ∧ p.2 ≤ q.2 := (mem_blockingQuadrant).mp hmem
      exact iff_of_false one_ne_zero fun h ↦ (h hmem'.1).not_ge hmem'.2
    · rw [Set.indicator_of_notMem hmem]
      refine iff_of_true rfl fun hq1 ↦ ?_
      by_contra hnot
      exact hmem ((mem_blockingQuadrant).mpr ⟨hq1, le_of_not_gt hnot⟩)
  ext s hs
  rw [recordSubmeasure_def, Measure.restrict_apply hs, measure_finset_sum_apply,
    measure_finset_sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · rw [Measure.dirac_apply' _ (hs.inter (measurableSet_blockingQuadrant_eq_zero μ)),
      Measure.dirac_apply' _ hs]
    by_cases hps : p ∈ s
    · have hm : p ∈ s ∩ {q | μ (blockingQuadrant q) = 0} := ⟨hps, (hrec_iff p).mpr hp⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hps]
    · have hm : p ∉ s ∩ {q | μ (blockingQuadrant q) = 0} := fun h ↦ hps h.1
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hps]
  · rw [Measure.dirac_apply' _ (hs.inter (measurableSet_blockingQuadrant_eq_zero μ))]
    have hm : p ∉ s ∩ {q | μ (blockingQuadrant q) = 0} := fun h ↦ hp ((hrec_iff p).mp h.2)
    rw [Set.indicator_of_notMem hm]

private lemma dist_fst_le_prod {p q : Set.Ioi (0 : ℝ) × ℝ} :
    |(p.1 : ℝ) - (q.1 : ℝ)| ≤ dist p q := by
  have h : dist p.1 q.1 ≤ dist p q := le_max_left _ _
  simpa [Real.dist_eq, Subtype.dist_eq] using h

private lemma dist_snd_le_prod {p q : Set.Ioi (0 : ℝ) × ℝ} :
    |p.2 - q.2| ≤ dist p q := by
  have h : dist p.2 q.2 ≤ dist p q := le_max_right _ _
  simpa [Real.dist_eq] using h

/-- **Core vague continuity theorem for box-localized record submeasures.** Let `ξ_k → ξ` vaguely
on `(0, ∞) × ℝ`, where each `ξ_k` is locally finite and integer-valued on open sets, and `ξ` is
locally finite, integer-valued, simple, assigns zero mass to `frontier (recordBox t₀ T a M)`,
and has pairwise distinct first coordinates and pairwise distinct second coordinates among its
atoms inside `recordBox t₀ T a M`. Then for every continuous `F : Set.Ioi (0 : ℝ) × ℝ → ℝ`,
`∫ p, F p ∂recordSubmeasure ((ξ_k).restrict B) → ∫ p, F p ∂recordSubmeasure (ξ.restrict B)`. -/
theorem tendsto_integral_recordSubmeasure_box_of_vague {ι : Type*} {l : Filter ι}
    {t₀ T : Set.Ioi (0 : ℝ)} {a M : ℝ}
    {ξs : ι → Measure (Set.Ioi (0 : ℝ) × ℝ)} {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)}
    [∀ i, IsLocallyFiniteMeasure (ξs i)] [IsLocallyFiniteMeasure ξ]
    (hint_s : ∀ i, IsIntegerValuedOnOpens (ξs i))
    (hint : ξ.IsIntegerValued) (hsimple : ∀ p, ξ {p} ≤ 1)
    (hfr : ξ (frontier (recordBox t₀ T a M)) = 0)
    (hdist1 : ∀ p ∈ recordBox t₀ T a M, ∀ q ∈ recordBox t₀ T a M,
      ξ {p} ≠ 0 → ξ {q} ≠ 0 → p ≠ q → p.1 ≠ q.1)
    (hdist2 : ∀ p ∈ recordBox t₀ T a M, ∀ q ∈ recordBox t₀ T a M,
      ξ {p} ≠ 0 → ξ {q} ≠ 0 → p ≠ q → p.2 ≠ q.2)
    (hvague : ∀ f : C_c(Set.Ioi (0 : ℝ) × ℝ, ℝ),
      Tendsto (fun i ↦ ∫ p, f p ∂ξs i) l (𝓝 (∫ p, f p ∂ξ)))
    {F : Set.Ioi (0 : ℝ) × ℝ → ℝ} (hF : Continuous F) :
    Tendsto
      (fun i ↦ ∫ p, F p ∂recordSubmeasure ((ξs i).restrict (recordBox t₀ T a M)))
      l (𝓝 (∫ p, F p ∂recordSubmeasure (ξ.restrict (recordBox t₀ T a M)))) := by
  classical
  let := locallyCompactSpace_Ioi_zero
  let B := recordBox t₀ T a M
  have hB_comp : IsCompact B := isCompact_recordBox t₀ T a M
  have hB_meas : MeasurableSet B := measurableSet_recordBox t₀ T a M
  obtain ⟨S, hS_int, hξ_eq⟩ := exists_finset_atoms_of_simple_box hint hsimple hfr
  have hξB_card : ξ B = (S.card : ℝ≥0∞) := by
    have h1 := congrArg (fun μ : Measure _ ↦ μ univ) hξ_eq
    rw [Measure.restrict_apply_univ, measure_finset_sum_apply] at h1
    simpa using h1
  have hS_pos (p : Set.Ioi (0 : ℝ) × ℝ) (hp : p ∈ S) : ξ {p} ≠ 0 := by
    have h1 := congrArg (fun μ : Measure _ ↦ μ {p}) hξ_eq
    rw [Measure.restrict_apply (measurableSet_singleton p), measure_finset_sum_apply] at h1
    intro h0
    have hzero : ξ ({p} ∩ B) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans_eq h0) zero_le
    rw [hzero] at h1
    have hge : (1 : ℝ≥0∞) ≤ ∑ q ∈ S, Measure.dirac q {p} := by
      calc
        (1 : ℝ≥0∞) = Measure.dirac p {p} := by simp
        _ ≤ ∑ q ∈ S, Measure.dirac q {p} :=
            Finset.single_le_sum (f := fun q ↦ Measure.dirac q {p}) (fun _ _ ↦ zero_le) hp
    rw [← h1] at hge
    exact (by norm_num : ¬ ((1 : ℝ≥0∞) ≤ 0)) hge
  have hS_dist1 : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 := fun p hp q hq hne ↦
    hdist1 p (interior_subset (hS_int p hp)) q (interior_subset (hS_int q hq))
      (hS_pos p hp) (hS_pos q hq) hne
  have hS_dist2 : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.2 ≠ q.2 := fun p hp q hq hne ↦
    hdist2 p (interior_subset (hS_int p hp)) q (interior_subset (hS_int q hq))
      (hS_pos p hp) (hS_pos q hq) hne
  let recSet : Finset (Set.Ioi (0 : ℝ) × ℝ) := S.filter (fun p ↦ ∀ q ∈ S, q.1 < p.1 → q.2 < p.2)
  have htarget : ∫ p, F p ∂recordSubmeasure (ξ.restrict B) = ∑ p ∈ recSet, F p := by
    rw [hξ_eq, recordSubmeasure_finset_sum_dirac S,
      integral_finsetSum_measure (fun p _ ↦ integrable_dirac (by simp))]
    simp [recSet]
  rw [htarget, Metric.tendsto_nhds]
  intro ε hε
  have hex_r : ∀ p ∈ S, ∃ r > 0,
      Metric.closedBall p r ⊆ interior B ∧
      (∀ q ∈ S, q ≠ p → r < |(p.1 : ℝ) - (q.1 : ℝ)| / 2 ∧ r < |p.2 - q.2| / 2) ∧
      (∀ x ∈ Metric.ball p r, |F x - F p| < ε / ((S.card : ℝ) + 1)) := by
    intro p hp
    obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_interior p (hS_int p hp)
    obtain ⟨r₂, hr₂, hF₂⟩ := Metric.continuousAt_iff.mp hF.continuousAt
      (ε / ((S.card : ℝ) + 1)) (by positivity)
    let gaps : Finset ℝ := (S.erase p).image fun q ↦
      min (|(p.1 : ℝ) - (q.1 : ℝ)| / 2) (|p.2 - q.2| / 2)
    have hgap_pos : ∀ g ∈ gaps, 0 < g := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨q, hq, rfl⟩
      have hne : q ≠ p := (Finset.mem_erase.mp hq).1
      have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
      have h1 : (p.1 : ℝ) ≠ (q.1 : ℝ) := fun h ↦ hS_dist1 p hp q hqS hne.symm (Subtype.ext h)
      have h2 : p.2 ≠ q.2 := hS_dist2 p hp q hqS hne.symm
      exact lt_min (half_pos (abs_pos.mpr (sub_ne_zero.mpr h1)))
        (half_pos (abs_pos.mpr (sub_ne_zero.mpr h2)))
    let r₃ : ℝ := if hne : gaps.Nonempty then gaps.min' hne / 2 else 1
    have hr₃ : 0 < r₃ := by
      dsimp only [r₃]
      split_ifs with hne
      · exact half_pos (hgap_pos _ (Finset.min'_mem gaps hne))
      · norm_num
    let r : ℝ := min (min (r₁ / 2) r₂) r₃
    have hr_pos : 0 < r := lt_min (lt_min (half_pos hr₁) hr₂) hr₃
    refine ⟨r, hr_pos, ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_ball (by
        have h1 : r ≤ min (r₁ / 2) r₂ := min_le_left _ _
        have h2 : min (r₁ / 2) r₂ ≤ r₁ / 2 := min_le_left _ _
        linarith)).trans hsub₁
    · intro q hqS hqp
      have hmem : min (|(p.1 : ℝ) - (q.1 : ℝ)| / 2) (|p.2 - q.2| / 2) ∈ gaps :=
        Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hqS⟩, rfl⟩
      have hne : gaps.Nonempty := ⟨_, hmem⟩
      have hle_min : gaps.min' hne ≤ min (|(p.1 : ℝ) - (q.1 : ℝ)| / 2) (|p.2 - q.2| / 2) :=
        Finset.min'_le gaps _ hmem
      have hpos_min : 0 < gaps.min' hne := hgap_pos _ (Finset.min'_mem gaps hne)
      have hr_le : r ≤ gaps.min' hne / 2 := by
        calc
          r ≤ r₃ := min_le_right _ _
          _ = gaps.min' hne / 2 := by simp [r₃, hne]
      exact ⟨by linarith [min_le_left (|(p.1 : ℝ) - (q.1 : ℝ)| / 2) (|p.2 - q.2| / 2)],
        by linarith [min_le_right (|(p.1 : ℝ) - (q.1 : ℝ)| / 2) (|p.2 - q.2| / 2)]⟩
    · intro x hx
      have hlt : dist x p < r₂ := lt_of_lt_of_le (Metric.mem_ball.mp hx)
        ((min_le_left _ _).trans (min_le_right _ _))
      simpa [Real.dist_eq] using hF₂ hlt
  choose rad hrad_pos hrad_sub hrad_sep hrad_F using hex_r
  have hU_disj : ∀ (p : Set.Ioi (0 : ℝ) × ℝ) (hp : p ∈ S) (q : Set.Ioi (0 : ℝ) × ℝ) (hq : q ∈ S),
      p ≠ q → Disjoint (Metric.ball p (rad p hp)) (Metric.ball q (rad q hq)) := by
    intro p hp q hq hne
    rw [Set.disjoint_left]
    intro x hxp hxq
    have h1 := (hrad_sep p hp q hq hne.symm).1
    have h2 := (hrad_sep q hq p hp hne).1
    rw [abs_sub_comm (q.1 : ℝ) (p.1 : ℝ)] at h2
    have dx1 : |(x.1 : ℝ) - (p.1 : ℝ)| < rad p hp :=
      lt_of_le_of_lt dist_fst_le_prod (Metric.mem_ball.mp hxp)
    have dx2 : |(x.1 : ℝ) - (q.1 : ℝ)| < rad q hq :=
      lt_of_le_of_lt dist_fst_le_prod (Metric.mem_ball.mp hxq)
    have htri : |(p.1 : ℝ) - (q.1 : ℝ)| ≤ |(x.1 : ℝ) - (p.1 : ℝ)| + |(x.1 : ℝ) - (q.1 : ℝ)| := by
      rw [abs_sub_comm (x.1 : ℝ) (p.1 : ℝ)]
      simpa [sub_add_sub_cancel] using
        abs_add_le ((p.1 : ℝ) - (x.1 : ℝ)) ((x.1 : ℝ) - (q.1 : ℝ))
    linarith
  have hU_mass (p : Set.Ioi (0 : ℝ) × ℝ) (hp : p ∈ S) : ξ (Metric.ball p (rad p hp)) = 1 := by
    have hsubB : Metric.ball p (rad p hp) ⊆ B :=
      Metric.ball_subset_closedBall.trans ((hrad_sub p hp).trans interior_subset)
    have h1 := congrArg (fun μ : Measure _ ↦ μ (Metric.ball p (rad p hp))) hξ_eq
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_eq_left.mpr hsubB, measure_finset_sum_apply] at h1
    rw [h1, Finset.sum_eq_single p]
    · simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
        Metric.mem_ball_self (hrad_pos p hp)]
    · intro q hq hqp
      have hqnot : q ∉ Metric.ball p (rad p hp) := fun hmem ↦
        Set.disjoint_left.mp (hU_disj p hp q hq hqp.symm) hmem
          (Metric.mem_ball_self (hrad_pos q hq))
      simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, hqnot]
    · intro hp'; exact (hp' hp).elim
  have hU_fr (p : Set.Ioi (0 : ℝ) × ℝ) (hp : p ∈ S) :
      ξ (frontier (Metric.ball p (rad p hp))) = 0 := by
    have hsubB : frontier (Metric.ball p (rad p hp)) ⊆ B :=
      Metric.frontier_ball_subset_sphere.trans
        (Metric.sphere_subset_closedBall.trans ((hrad_sub p hp).trans interior_subset))
    have h1 := congrArg (fun μ : Measure _ ↦ μ (frontier (Metric.ball p (rad p hp)))) hξ_eq
    rw [Measure.restrict_apply isClosed_frontier.measurableSet, inter_eq_left.mpr hsubB,
      measure_finset_sum_apply] at h1
    rw [h1, Finset.sum_eq_zero]
    intro q hq
    have hqnot : q ∉ frontier (Metric.ball p (rad p hp)) := by
      intro hmem
      have hsp := Metric.frontier_ball_subset_sphere hmem
      rw [Metric.mem_sphere] at hsp
      by_cases hqp : q = p
      · subst hqp; simp at hsp; linarith [hrad_pos q hq]
      · have h1 := (hrad_sep p hp q hq hqp).1
        have h2 : |(q.1 : ℝ) - (p.1 : ℝ)| ≤ dist q p := dist_fst_le_prod
        rw [abs_sub_comm] at h2
        have habs : 0 ≤ |(p.1 : ℝ) - (q.1 : ℝ)| := abs_nonneg _
        linarith
    simp [Measure.dirac_apply' _ isClosed_frontier.measurableSet, hqnot]
  have hfr_disj_supp : Disjoint (frontier B) ξ.support := by
    rw [Set.disjoint_left]
    intro x hxfr hxsupp
    have hne : ξ {x} ≠ 0 :=
      (Measure.mem_positiveSingletons_iff ξ x).mp
        (hint.support_eq_positiveSingletons ▸ hxsupp)
    exact hne (le_antisymm ((measure_mono (singleton_subset_iff.mpr hxfr)).trans_eq hfr) zero_le)
  have hB_open_halo : ∃ W : Set (Set.Ioi (0 : ℝ) × ℝ), IsOpen W ∧ B ⊆ W ∧
      IsCompact (closure W) ∧ ξ (W \ B) = 0 ∧ ξ (frontier W) = 0 := by
    have hpt : ∀ x ∈ frontier B, ∃ ρ > 0, IsCompact (Metric.closedBall x ρ) ∧
        ξ (Metric.closedBall x ρ) = 0 := by
      intro x hxfr
      have hxnot : x ∉ ξ.support := Set.disjoint_left.mp hfr_disj_supp hxfr
      have hexV : ∃ V ∈ 𝓝 x, ξ V = 0 := by
        rw [Measure.mem_support_iff_forall] at hxnot
        push Not at hxnot
        obtain ⟨V, hVnhds, hVle⟩ := hxnot
        exact ⟨V, hVnhds, le_antisymm hVle zero_le⟩
      obtain ⟨V, hVnhds, hV0⟩ := hexV
      obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhds_iff.mp hVnhds
      obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds x
      obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhds_iff.mp hKnhds
      let ρ := min (r₁ / 2) (r₂ / 2)
      have hρ : 0 < ρ := lt_min (half_pos hr₁) (half_pos hr₂)
      refine ⟨ρ, hρ, hKc.of_isClosed_subset Metric.isClosed_closedBall
        ((Metric.closedBall_subset_ball
          (by linarith [min_le_right (r₁ / 2) (r₂ / 2)])).trans hsub₂),
        le_antisymm ((measure_mono ((Metric.closedBall_subset_ball
          (by linarith [min_le_left (r₁ / 2) (r₂ / 2)])).trans hsub₁)).trans_eq hV0) zero_le⟩
    choose ρ hρ_pos hρ_comp hρ_zero using hpt
    have hfr_comp : IsCompact (frontier B) :=
      hB_comp.of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans_eq hB_comp.isClosed.closure_eq)
    obtain ⟨F, hFsub, hFfin, hFcov⟩ := hfr_comp.elim_finite_subcover_image
      (c := fun x ↦ if hx : x ∈ frontier B then Metric.ball x (ρ x hx) else ∅)
      (fun x hx ↦ by simp only [hx, ↓reduceDIte]; exact Metric.isOpen_ball)
      (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, by
        simp only [hx, ↓reduceDIte]; exact Metric.mem_ball_self (hρ_pos x hx)⟩)
    let Ffin : Finset (Set.Ioi (0 : ℝ) × ℝ) := hFfin.toFinset
    let halo : Set (Set.Ioi (0 : ℝ) × ℝ) :=
      ⋃ x ∈ Ffin, if hx : x ∈ frontier B then Metric.ball x (ρ x hx) else ∅
    let haloCl : Set (Set.Ioi (0 : ℝ) × ℝ) :=
      ⋃ x ∈ Ffin, if hx : x ∈ frontier B then Metric.closedBall x (ρ x hx) else ∅
    let W : Set (Set.Ioi (0 : ℝ) × ℝ) := interior B ∪ halo
    have hW_open : IsOpen W := isOpen_interior.union
      (isOpen_biUnion fun x _ ↦ by
        split_ifs
        · exact Metric.isOpen_ball
        · exact isOpen_empty)
    have hBW : B ⊆ W := fun x hxB ↦ by
      by_cases hxint : x ∈ interior B
      · exact Or.inl hxint
      · refine Or.inr ?_
        rcases mem_iUnion₂.mp (hFcov ⟨subset_closure hxB, hxint⟩) with ⟨y, hyF, hxy⟩
        exact mem_iUnion₂.mpr ⟨y, hFfin.mem_toFinset.mpr hyF, hxy⟩
    have hhalo_zero : ξ haloCl = 0 := by
      refine le_antisymm ((measure_biUnion_finset_le Ffin _).trans ?_) zero_le
      rw [Finset.sum_eq_zero]
      intro x _
      split_ifs with hx
      · exact hρ_zero x hx
      · simp
    have hW_cl_sub : closure W ⊆ B ∪ haloCl := by
      refine closure_minimal ?_ (hB_comp.isClosed.union ?_)
      · refine union_subset (interior_subset.trans subset_union_left)
          (subset_trans (iUnion₂_mono fun x _ ↦ ?_) subset_union_right)
        split_ifs
        · exact Metric.ball_subset_closedBall
        · exact Subset.rfl
      · exact (Finset.finite_toSet Ffin).isClosed_biUnion fun x _ ↦ by
          split_ifs
          · exact Metric.isClosed_closedBall
          · exact isClosed_empty
    have hhaloCl_comp : IsCompact haloCl :=
      Ffin.isCompact_biUnion fun x _ ↦ by
        split_ifs with hx
        · exact hρ_comp x hx
        · exact isCompact_empty
    have hW_comp : IsCompact (closure W) :=
      (hB_comp.union hhaloCl_comp).of_isClosed_subset isClosed_closure hW_cl_sub
    have hW_diff : ξ (W \ B) = 0 := by
      have hsub : W \ B ⊆ haloCl := fun x ⟨hxW, hxnotB⟩ ↦ by
        rcases hxW with hxint | hxhalo
        · exact (hxnotB (interior_subset hxint)).elim
        · rcases mem_iUnion₂.mp hxhalo with ⟨y, hyF, hxy⟩
          refine mem_iUnion₂.mpr ⟨y, hyF, ?_⟩
          split_ifs at hxy ⊢
          · exact Metric.ball_subset_closedBall hxy
          · exact hxy
      exact le_antisymm ((measure_mono hsub).trans_eq hhalo_zero) zero_le
    have hW_fr : ξ (frontier W) = 0 := by
      have hsub : frontier W ⊆ haloCl := by
        intro x ⟨hxcl, hxnotint⟩
        have hxnotW : x ∉ W := fun hxW ↦ hxnotint (by rwa [hW_open.interior_eq])
        have hxnotB : x ∉ B := fun hxB ↦ hxnotW (hBW hxB)
        exact (hW_cl_sub hxcl).resolve_left hxnotB
      exact le_antisymm ((measure_mono hsub).trans_eq hhalo_zero) zero_le
    exact ⟨W, hW_open, hBW, hW_comp, hW_diff, hW_fr⟩
  obtain ⟨W, hW_open, hBW, hW_comp, hW_diff, hW_fr⟩ := hB_open_halo
  have hξW : ξ W = (S.card : ℝ≥0∞) := by
    have hsplit : W = B ∪ (W \ B) := (union_sdiff_cancel hBW).symm
    rw [hsplit, measure_union disjoint_sdiff_self_right
      (hW_open.sdiff hB_comp.isClosed).measurableSet, hW_diff, add_zero, hξB_card]
  have hev_eq_nat : ∀ {V : Set (Set.Ioi (0 : ℝ) × ℝ)} {n : ℕ}, IsOpen V → IsCompact (closure V) →
      ξ (frontier V) = 0 → ξ V = n → ∀ᶠ i in l, ξs i V = n := by
    intro V n hV hVc hfrV hξV
    have htend : Tendsto (fun i ↦ ξs i V) l (𝓝 (n : ℝ≥0∞)) :=
      hξV ▸ Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported
        hvague hV.measurableSet hVc hfrV
    have htendR : Tendsto (fun i ↦ (ξs i V).toReal) l (𝓝 (n : ℝ)) := by
      have h1 := (ENNReal.continuousAt_toReal (ENNReal.natCast_ne_top n)).tendsto.comp htend
      simpa [Function.comp_def, ENNReal.toReal_natCast] using h1
    have hlt : ∀ᶠ i in l, ξs i V < ∞ := htend.eventually (gt_mem_nhds (ENNReal.natCast_lt_top n))
    have hclose : ∀ᶠ i in l, |(ξs i V).toReal - (n : ℝ)| < 1 / 2 :=
      (Metric.tendsto_nhds.mp htendR) (1 / 2) (by norm_num)
    filter_upwards [hlt, hclose] with i hi_fin hi_close
    obtain ⟨m, hm⟩ := hint_s i hV hi_fin
    rw [hm, ENNReal.toReal_natCast] at hi_close
    have hmeq : m = n := by
      by_contra hne
      have hge : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt'
          rw [abs_of_neg (by linarith)]; linarith
        · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt'
          rw [abs_of_pos (by linarith)]; linarith
      linarith
    rw [hm, hmeq]
  have hev_W : ∀ᶠ i in l, ξs i W = (S.card : ℝ≥0∞) := hev_eq_nat hW_open hW_comp hW_fr hξW
  have hev_balls : ∀ᶠ i in l, ∀ (p : Set.Ioi (0 : ℝ) × ℝ) (hp : p ∈ S),
      ξs i (Metric.ball p (rad p hp)) = 1 := by
    have hfin : ∀ p : S, ∀ᶠ i in l, ξs i (Metric.ball p.val (rad p.val p.property)) = 1 :=
        fun p ↦ by
      have h1 : ∀ᶠ i in l, ξs i (Metric.ball p.val (rad p.val p.property)) = ((1 : ℕ) : ℝ≥0∞) :=
        hev_eq_nat Metric.isOpen_ball
          (hB_comp.of_isClosed_subset isClosed_closure
            ((closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
              ((hrad_sub p.val p.property).trans interior_subset)))
          (hU_fr p.val p.property) (by simpa using hU_mass p.val p.property)
      simpa using h1
    filter_upwards [Filter.eventually_all.mpr hfin] with i hi p hp
    exact hi ⟨p, hp⟩
  filter_upwards [hev_W, hev_balls] with i hiW hiU
  have hdirac : ∀ p : S, ∃ q ∈ Metric.ball p.val (rad p.val p.property),
      (ξs i).restrict (Metric.ball p.val (rad p.val p.property)) = Measure.dirac q := fun p ↦
    exists_unique_atom_mem_of_isIntegerValuedOnOpens_eq_one (hint_s i) Metric.isOpen_ball
      (hiU p.val p.property)
  choose q hq_mem hq_eq using hdirac
  let Uunion : Set (Set.Ioi (0 : ℝ) × ℝ) := ⋃ p : S, Metric.ball p.val (rad p.val p.property)
  have hUunion_sub_B : Uunion ⊆ B := iUnion_subset fun p ↦
    Metric.ball_subset_closedBall.trans ((hrad_sub p.val p.property).trans interior_subset)
  have hUunion_meas : MeasurableSet Uunion :=
    MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet
  have hUunion_mass : ξs i Uunion = (S.card : ℝ≥0∞) := by
    rw [measure_iUnion (fun p₁ p₂ hne ↦ hU_disj p₁.val p₁.property p₂.val p₂.property
        (Subtype.coe_ne_coe.mpr hne))
      (fun _ ↦ Metric.isOpen_ball.measurableSet)]
    simp [hiU]
  have hdiff_zero : ξs i (B \ Uunion) = 0 := by
    have hsub : B \ Uunion ⊆ W \ Uunion := sdiff_subset_sdiff_left hBW
    have hW_diff0 : ξs i (W \ Uunion) = 0 := by
      have hsplit : W = Uunion ∪ (W \ Uunion) := (union_sdiff_cancel (hUunion_sub_B.trans hBW)).symm
      have hadd : ξs i W = ξs i Uunion + ξs i (W \ Uunion) := by
        conv_lhs => rw [hsplit]
        exact measure_union disjoint_sdiff_self_right (hW_open.measurableSet.diff hUunion_meas)
      rw [hiW, hUunion_mass] at hadd
      exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top S.card)).mp (by simpa using hadd.symm)
    exact le_antisymm ((measure_mono hsub).trans_eq hW_diff0) zero_le
  have hres_eq : (ξs i).restrict B = ∑ p ∈ S.attach, Measure.dirac (q p) := by
    ext s hs
    rw [Measure.restrict_apply hs, measure_finset_sum_apply]
    have hsplit : s ∩ B = (s ∩ Uunion) ∪ (s ∩ (B \ Uunion)) := by
      ext x; by_cases hx : x ∈ Uunion
      · simp [hx, hUunion_sub_B hx]
      · simp [hx]
    have hzero_piece : ξs i (s ∩ (B \ Uunion)) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans_eq hdiff_zero) zero_le
    rw [hsplit,
      measure_union (Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff_self_right)
        (hs.inter (hB_meas.diff hUunion_meas)),
      hzero_piece, add_zero]
    have hinter : s ∩ Uunion = ⋃ p : S, s ∩ Metric.ball p.val (rad p.val p.property) := by
      ext x; simp [Uunion]
    rw [hinter, measure_iUnion
      (fun p₁ p₂ hne ↦ (hU_disj p₁.val p₁.property p₂.val p₂.property
          (Subtype.coe_ne_coe.mpr hne)).mono
        inter_subset_right inter_subset_right)
      (fun _ ↦ hs.inter Metric.isOpen_ball.measurableSet),
      tsum_fintype (L := SummationFilter.unconditional _)]
    change ∑ p ∈ (Finset.univ : Finset S), ξs i (s ∩ Metric.ball p.val (rad p.val p.property)) = _
    rw [← Finset.attach_eq_univ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Measure.restrict_apply hs, hq_eq p]
  have hq_inj : Function.Injective q := fun p₁ p₂ h ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hU_disj p₁.val p₁.property p₂.val p₂.property
        (Subtype.coe_ne_coe.mpr hne))
      (hq_mem p₁) (h ▸ hq_mem p₂)
  have hq_lt1 (p₁ p₂ : S) : (q p₁).1 < (q p₂).1 ↔ p₁.val.1 < p₂.val.1 := by
    by_cases h : p₁ = p₂
    · subst h; simp
    · have hne : p₁.val ≠ p₂.val := Subtype.coe_ne_coe.mpr h
      have hsep1 := (hrad_sep p₁.val p₁.property p₂.val p₂.property hne.symm).1
      have hsep2 := (hrad_sep p₂.val p₂.property p₁.val p₁.property hne).1
      have d1 : |((q p₁).1 : ℝ) - (p₁.val.1 : ℝ)| < rad p₁.val p₁.property :=
        lt_of_le_of_lt dist_fst_le_prod (Metric.mem_ball.mp (hq_mem p₁))
      have d2 : |((q p₂).1 : ℝ) - (p₂.val.1 : ℝ)| < rad p₂.val p₂.property :=
        lt_of_le_of_lt dist_fst_le_prod (Metric.mem_ball.mp (hq_mem p₂))
      have hne1 : (p₁.val.1 : ℝ) ≠ (p₂.val.1 : ℝ) := fun heq ↦
        hS_dist1 p₁.val p₁.property p₂.val p₂.property hne (Subtype.ext heq)
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · have h1 : |(p₁.val.1 : ℝ) - (p₂.val.1 : ℝ)| = (p₂.val.1 : ℝ) - (p₁.val.1 : ℝ) := by
          rw [abs_of_neg (sub_neg.mpr hlt)]; ring
        have h2 : |(p₂.val.1 : ℝ) - (p₁.val.1 : ℝ)| = (p₂.val.1 : ℝ) - (p₁.val.1 : ℝ) :=
          abs_of_pos (sub_pos.mpr hlt)
        rw [h1] at hsep1; rw [h2] at hsep2
        have hqlt : ((q p₁).1 : ℝ) < ((q p₂).1 : ℝ) := by
          linarith [(abs_lt.mp d1).2, (abs_lt.mp d2).1]
        exact iff_of_true hqlt hlt
      · have h1 : |(p₁.val.1 : ℝ) - (p₂.val.1 : ℝ)| = (p₁.val.1 : ℝ) - (p₂.val.1 : ℝ) :=
          abs_of_pos (sub_pos.mpr hgt)
        have h2 : |(p₂.val.1 : ℝ) - (p₁.val.1 : ℝ)| = (p₁.val.1 : ℝ) - (p₂.val.1 : ℝ) := by
          rw [abs_of_neg (sub_neg.mpr hgt)]; ring
        rw [h1] at hsep1; rw [h2] at hsep2
        have hqgt : ((q p₂).1 : ℝ) < ((q p₁).1 : ℝ) := by
          linarith [(abs_lt.mp d1).1, (abs_lt.mp d2).2]
        exact iff_of_false (not_lt.mpr hqgt.le) (not_lt.mpr hgt.le)
  have hq_lt2 (p₁ p₂ : S) : (q p₁).2 < (q p₂).2 ↔ p₁.val.2 < p₂.val.2 := by
    by_cases h : p₁ = p₂
    · subst h; simp
    · have hne : p₁.val ≠ p₂.val := Subtype.coe_ne_coe.mpr h
      have hsep1 := (hrad_sep p₁.val p₁.property p₂.val p₂.property hne.symm).2
      have hsep2 := (hrad_sep p₂.val p₂.property p₁.val p₁.property hne).2
      have d1 : |(q p₁).2 - p₁.val.2| < rad p₁.val p₁.property :=
        lt_of_le_of_lt dist_snd_le_prod (Metric.mem_ball.mp (hq_mem p₁))
      have d2 : |(q p₂).2 - p₂.val.2| < rad p₂.val p₂.property :=
        lt_of_le_of_lt dist_snd_le_prod (Metric.mem_ball.mp (hq_mem p₂))
      have hne2 : p₁.val.2 ≠ p₂.val.2 := hS_dist2 p₁.val p₁.property p₂.val p₂.property hne
      rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · have h1 : |p₁.val.2 - p₂.val.2| = p₂.val.2 - p₁.val.2 := by
          rw [abs_of_neg (sub_neg.mpr hlt)]; ring
        have h2 : |p₂.val.2 - p₁.val.2| = p₂.val.2 - p₁.val.2 := abs_of_pos (sub_pos.mpr hlt)
        rw [h1] at hsep1; rw [h2] at hsep2
        have hqlt : (q p₁).2 < (q p₂).2 := by linarith [(abs_lt.mp d1).2, (abs_lt.mp d2).1]
        exact iff_of_true hqlt hlt
      · have h1 : |p₁.val.2 - p₂.val.2| = p₁.val.2 - p₂.val.2 := abs_of_pos (sub_pos.mpr hgt)
        have h2 : |p₂.val.2 - p₁.val.2| = p₁.val.2 - p₂.val.2 := by
          rw [abs_of_neg (sub_neg.mpr hgt)]; ring
        rw [h1] at hsep1; rw [h2] at hsep2
        have hqgt : (q p₂).2 < (q p₁).2 := by linarith [(abs_lt.mp d1).1, (abs_lt.mp d2).2]
        exact iff_of_false (not_lt.mpr hqgt.le) (not_lt.mpr hgt.le)
  let Q : Finset (Set.Ioi (0 : ℝ) × ℝ) := S.attach.image q
  have hres_Q : (ξs i).restrict B = ∑ x ∈ Q, Measure.dirac x := by
    rw [hres_eq, Finset.sum_image (fun a _ b _ hab ↦ hq_inj hab)]
  have hint_i : ∫ p, F p ∂recordSubmeasure ((ξs i).restrict B) =
      ∑ p ∈ recSet.attach, F (q ⟨p.val, (Finset.mem_filter.mp p.property).1⟩) := by
    rw [hres_Q, recordSubmeasure_finset_sum_dirac Q,
      integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
    simp only [integral_dirac]
    symm
    refine Finset.sum_nbij (fun p : recSet ↦ q ⟨p.val,
        (Finset.mem_filter.mp p.property).1⟩) ?_ ?_ ?_ ?_
    · intro p _
      have hpS : p.val ∈ S := (Finset.mem_filter.mp p.property).1
      have hprec : ∀ r ∈ S, r.1 < p.val.1 → r.2 < p.val.2 := (Finset.mem_filter.mp p.property).2
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨⟨p.val, hpS⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
      intro y hy hy1
      rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      exact (hq_lt2 r ⟨p.val, hpS⟩).mpr (hprec r.val r.property ((hq_lt1 r ⟨p.val, hpS⟩).mp hy1))
    · intro p₁ _ p₂ _ h
      have hval : (p₁ : Set.Ioi (0 : ℝ) × ℝ) = (p₂ : Set.Ioi (0 : ℝ) × ℝ) :=
        congrArg (Subtype.val : S → _) (hq_inj h)
      exact Subtype.ext hval
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxQ, hxrec⟩
      rcases Finset.mem_image.mp hxQ with ⟨p, _, rfl⟩
      have hprec : p.val ∈ recSet := by
        refine Finset.mem_filter.mpr ⟨p.property, fun r hr hr1 ↦ ?_⟩
        exact (hq_lt2 ⟨r, hr⟩ p).mp (hxrec (q ⟨r, hr⟩)
          (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩)
          ((hq_lt1 ⟨r, hr⟩ p).mpr hr1))
      exact ⟨⟨p.val, hprec⟩, Finset.mem_attach _ _, rfl⟩
    · intro _ _; rfl
  rw [Real.dist_eq, hint_i, ← Finset.sum_attach recSet F, ← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ recSet.attach, (F (q ⟨p.val, (Finset.mem_filter.mp p.property).1⟩) - F p.val)|
        ≤ ∑ p ∈ recSet.attach, |F (q ⟨p.val, (Finset.mem_filter.mp p.property).1⟩) - F p.val| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ recSet.attach, (ε / ((S.card : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        exact (hrad_F p.val (Finset.mem_filter.mp p.property).1 _
          (hq_mem ⟨p.val, (Finset.mem_filter.mp p.property).1⟩)).le
    _ = (recSet.card : ℝ) * (ε / ((S.card : ℝ) + 1)) := by simp
    _ < ε := by
        have hle : (recSet.card : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
        have hpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith

/-- **Vague continuity of box-localized record-time integrals.** Under the hypotheses of
`tendsto_integral_recordSubmeasure_box_of_vague`, for every continuous `g : Set.Ioi (0 : ℝ) → ℝ`,
`∫ t, g t ∂recordTimeBoxMeasure t₀ T a M (ξs i) → ∫ t, g t ∂recordTimeBoxMeasure t₀ T a M ξ`. -/
theorem tendsto_integral_recordTimeBoxMeasure_of_vague {ι : Type*} {l : Filter ι}
    {t₀ T : Set.Ioi (0 : ℝ)} {a M : ℝ}
    {ξs : ι → Measure (Set.Ioi (0 : ℝ) × ℝ)} {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)}
    [∀ i, IsLocallyFiniteMeasure (ξs i)] [IsLocallyFiniteMeasure ξ]
    (hint_s : ∀ i, IsIntegerValuedOnOpens (ξs i))
    (hint : ξ.IsIntegerValued) (hsimple : ∀ p, ξ {p} ≤ 1)
    (hfr : ξ (frontier (recordBox t₀ T a M)) = 0)
    (hdist1 : ∀ p ∈ recordBox t₀ T a M, ∀ q ∈ recordBox t₀ T a M,
      ξ {p} ≠ 0 → ξ {q} ≠ 0 → p ≠ q → p.1 ≠ q.1)
    (hdist2 : ∀ p ∈ recordBox t₀ T a M, ∀ q ∈ recordBox t₀ T a M,
      ξ {p} ≠ 0 → ξ {q} ≠ 0 → p ≠ q → p.2 ≠ q.2)
    (hvague : ∀ f : C_c(Set.Ioi (0 : ℝ) × ℝ, ℝ),
      Tendsto (fun i ↦ ∫ p, f p ∂ξs i) l (𝓝 (∫ p, f p ∂ξ)))
    {g : Set.Ioi (0 : ℝ) → ℝ} (hg : Continuous g) :
    Tendsto
      (fun i ↦ ∫ t, g t ∂recordTimeBoxMeasure t₀ T a M (ξs i))
      l (𝓝 (∫ t, g t ∂recordTimeBoxMeasure t₀ T a M ξ)) := by
  have hsub := tendsto_integral_recordSubmeasure_box_of_vague hint_s hint hsimple hfr
    hdist1 hdist2 hvague (hg.comp continuous_fst)
  have heq (μ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
      ∫ t, g t ∂recordTimeBoxMeasure t₀ T a M μ =
        ∫ p, (g ∘ Prod.fst) p ∂recordSubmeasure (μ.restrict (recordBox t₀ T a M)) := by
    rw [recordTimeBoxMeasure_def, recordTimeMeasure_def,
      integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
    rfl
  simpa only [heq] using hsub

/-- **Vague continuity of box-localized record-value integrals.** Under the hypotheses of
`tendsto_integral_recordSubmeasure_box_of_vague`, for every continuous `f : ℝ → ℝ`,
`∫ z, f z ∂recordValueBoxMeasure t₀ T a M (ξs i) → ∫ z, f z ∂recordValueBoxMeasure t₀ T a M ξ`. -/
theorem tendsto_integral_recordValueBoxMeasure_of_vague {ι : Type*} {l : Filter ι}
    {t₀ T : Set.Ioi (0 : ℝ)} {a M : ℝ}
    {ξs : ι → Measure (Set.Ioi (0 : ℝ) × ℝ)} {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)}
    [∀ i, IsLocallyFiniteMeasure (ξs i)] [IsLocallyFiniteMeasure ξ]
    (hint_s : ∀ i, IsIntegerValuedOnOpens (ξs i))
    (hint : ξ.IsIntegerValued) (hsimple : ∀ p, ξ {p} ≤ 1)
    (hfr : ξ (frontier (recordBox t₀ T a M)) = 0)
    (hdist1 : ∀ p ∈ recordBox t₀ T a M, ∀ q ∈ recordBox t₀ T a M,
      ξ {p} ≠ 0 → ξ {q} ≠ 0 → p ≠ q → p.1 ≠ q.1)
    (hdist2 : ∀ p ∈ recordBox t₀ T a M, ∀ q ∈ recordBox t₀ T a M,
      ξ {p} ≠ 0 → ξ {q} ≠ 0 → p ≠ q → p.2 ≠ q.2)
    (hvague : ∀ f : C_c(Set.Ioi (0 : ℝ) × ℝ, ℝ),
      Tendsto (fun i ↦ ∫ p, f p ∂ξs i) l (𝓝 (∫ p, f p ∂ξ)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto
      (fun i ↦ ∫ z, f z ∂recordValueBoxMeasure t₀ T a M (ξs i))
      l (𝓝 (∫ z, f z ∂recordValueBoxMeasure t₀ T a M ξ)) := by
  have hsub := tendsto_integral_recordSubmeasure_box_of_vague hint_s hint hsimple hfr
    hdist1 hdist2 hvague (hf.comp continuous_snd)
  have heq (μ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
      ∫ z, f z ∂recordValueBoxMeasure t₀ T a M μ =
        ∫ p, (f ∘ Prod.snd) p ∂recordSubmeasure (μ.restrict (recordBox t₀ T a M)) := by
    rw [recordValueBoxMeasure_def, recordValueMeasure_def,
      integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
    rfl
  simpa only [heq] using hsub

end VagueContinuity

end ProbabilityTheory
