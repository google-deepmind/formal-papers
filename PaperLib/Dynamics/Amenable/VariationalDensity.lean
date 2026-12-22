module

public import PaperLib.Dynamics.Amenable.BanachDensity
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Metric Shrinking, Variational Banach Density Identities, and Kerr's Compactness Gap

This module develops the open metric shrinking `Metric.shrinking` of subsets in pseudo-metric
spaces (avoiding the `infDist ∅ = 0` degeneracy), the variational identities and attainment of
upper and lower Banach densities over `G`-invariant Borel probability measures on compact
metrizable spaces, Kerr's compactness gap lemma, and the uniform Følner orbit-counting inequality.

## Main declarations

- `Metric.shrinking`, `Metric.shrinking_def`, `Metric.mem_shrinking_iff`, `Metric.isOpen_shrinking`,
  `Metric.shrinking_eq_setOf_infDist_gt`, `Metric.iUnion_shrinking_nat`: open metric shrinking of
  subsets without empty-complement `infDist` degeneracy.
- `MulAction.measure_toReal_le_upperBanachDensity`,
  `MulAction.lowerBanachDensity_le_measure_toReal`: general bounds comparing `G`-invariant Borel
  probability measures with upper and lower Banach densities.
- `MulAction.upperBanachDensity_eq_sSup_measure`,
  `MulAction.exists_smulInvariant_measure_toReal_eq_upperBanachDensity`,
  `MulAction.lowerBanachDensity_eq_sInf_measure`,
  `MulAction.exists_smulInvariant_measure_toReal_eq_lowerBanachDensity`: variational identities and
  attainment for closed and open sets over `G`-invariant Borel probability measures.
- `MulAction.exists_thickening_add_lt_shrinking_of_measure_lt`: Kerr's compactness gap lemma.
- `MulAction.exists_isFolnerInvariant_ncard_lt_of_measure_lt`: uniform Følner orbit-counting
  inequality.

## References

* Rachel Greenfeld, Terence Tao, *Some variants of the periodic tiling conjecture*,
  arXiv:2505.06757 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal Pointwise symmDiff

/-! ### Metric shrinking of subsets -/

namespace Metric

section Shrinking

variable {X : Type*} [PseudoMetricSpace X]

/-- The open `δ`-shrinking of `B ⊆ X`, `{x | ∀ y ∈ Bᶜ, δ < dist x y}`
(avoiding `infDist ∅ = 0`). -/
def shrinking (δ : ℝ) (B : Set X) : Set X := {x : X | ∀ y ∈ Bᶜ, δ < dist x y}

/-- Definitional unfolding of `Metric.shrinking`. -/
theorem shrinking_def (δ : ℝ) (B : Set X) :
    shrinking δ B = {x : X | ∀ y ∈ Bᶜ, δ < dist x y} := by rfl

theorem mem_shrinking_iff {δ : ℝ} {B : Set X} {x : X} :
    x ∈ shrinking δ B ↔ ∀ y ∈ Bᶜ, δ < dist x y := by rfl

@[simp]
theorem shrinking_univ (δ : ℝ) : shrinking δ (Set.univ : Set X) = Set.univ := by
  ext x; simp [mem_shrinking_iff]

/-- For `δ ≥ 0`, `Metric.shrinking δ B` is contained in `B`. -/
theorem shrinking_subset_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (B : Set X) : shrinking δ B ⊆ B :=
  fun x hx ↦ by by_contra hxB; exact absurd (hx x hxB) (by simp [hδ])

/-- `Metric.shrinking` is antitone in the radius `δ`. -/
theorem shrinking_anti {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (B : Set X) :
    shrinking δ₂ B ⊆ shrinking δ₁ B := fun _ hx y hy ↦ hδ.trans_lt (hx y hy)

/-- `Metric.shrinking` is monotone in the subset `B`. -/
theorem shrinking_subset_of_subset (δ : ℝ) {B₁ B₂ : Set X} (hB : B₁ ⊆ B₂) :
    shrinking δ B₁ ⊆ shrinking δ B₂ := fun _ hx y hy ↦ hx y fun h ↦ hy (hB h)

/-- When `Bᶜ` is compact and nonempty,
`Metric.shrinking δ B = {x | δ < Metric.infDist x Bᶜ}`. -/
theorem shrinking_eq_setOf_infDist_gt {B : Set X} (hBne : Bᶜ.Nonempty) (hBcomp : IsCompact Bᶜ)
    (δ : ℝ) : shrinking δ B = {x : X | δ < Metric.infDist x Bᶜ} := by
  ext x; simp only [mem_shrinking_iff, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ hx.trans_le (Metric.infDist_le_dist_of_mem hy)⟩
  obtain ⟨y₀, hy₀, hmin⟩ :=
    hBcomp.exists_isMinOn hBne (continuous_const.dist continuous_id).continuousOn
  exact (le_antisymm (Metric.infDist_le_dist_of_mem hy₀)
    ((Metric.le_infDist hBne).2 fun _ hy ↦ hmin hy)) ▸ hx y₀ hy₀

/-- In a compact space, the `δ`-shrinking of an open set is open. -/
theorem isOpen_shrinking [CompactSpace X] {B : Set X} (hB : IsOpen B) (δ : ℝ) :
    IsOpen (shrinking δ B) := by
  rcases Set.eq_empty_or_nonempty Bᶜ with hBc | hBne
  · rw [show B = Set.univ from by rw [← compl_compl B, hBc, compl_empty], shrinking_univ]
    exact isOpen_univ
  · rw [shrinking_eq_setOf_infDist_gt hBne hB.isClosed_compl.isCompact δ]
    exact (Metric.continuous_infDist_pt Bᶜ).isOpen_preimage _ isOpen_Ioi

/-- An open set is the increasing union of its `(1 / (n + 1))`-shrinkings. -/
theorem iUnion_shrinking_nat {B : Set X} (hB : IsOpen B) :
    (⋃ n : ℕ, shrinking (1 / ((n : ℝ) + 1)) B) = B := by
  refine subset_antisymm
    (Set.iUnion_subset fun _ ↦ shrinking_subset_of_nonneg (by positivity) B) ?_
  intro x hxB; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hB x hxB
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr; refine Set.mem_iUnion.2 ⟨n, fun y hy ↦ ?_⟩
  have hnot : y ∉ Metric.ball x r := fun hmem ↦ hy (hball hmem)
  rw [Metric.mem_ball, not_lt, dist_comm] at hnot
  exact (show 1 / ((n : ℝ) + 1) < r by simpa [one_div] using hn).trans_le hnot

end Shrinking

end Metric

/-! ### Variational identities, Kerr's compactness gap, and uniform orbit counting -/

namespace MulAction

section VariationalAndGap

private lemma orbitDensity_eq_card_filter_div {G Y : Type*} [Group G] [MulAction G Y]
    (A : Set Y) (F : Finset G) (y : Y) [DecidablePred (fun g : G ↦ g • y ∈ A)] :
    orbitDensity G A F y = ((F.filter (fun g ↦ g • y ∈ A)).card : ℝ) / (F.card : ℝ) := by
  rw [orbitDensity_def, show {g : G | g ∈ F ∧ g • y ∈ A} =
    ((F.filter (fun g ↦ g • y ∈ A) : Finset G) : Set G) by ext g; simp, Set.ncard_coe_finset]

private noncomputable def orbitEmpiricalMeasure {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (S : Finset G) (hS : S.Nonempty) (x : X) : ProbabilityMeasure X :=
  ⟨(S.card : ℝ≥0∞)⁻¹ • ∑ g ∈ S, Measure.dirac (g • x), ⟨by
    rw [smul_apply, sum_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (by exact_mod_cast hS.card_pos.ne') (ENNReal.natCast_ne_top _)⟩⟩

private lemma orbitEmpiricalMeasure_apply {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (S : Finset G) (hS : S.Nonempty) (x : X) {A : Set X}
    (hA : MeasurableSet A) :
    (orbitEmpiricalMeasure S hS x : Measure X) A = ENNReal.ofReal (orbitDensity G A S x) := by
  classical
  simp only [orbitEmpiricalMeasure, ProbabilityMeasure.coe_mk, smul_apply, sum_apply, smul_eq_mul]
  have hsum : ∑ g ∈ S, Measure.dirac (g • x) A =
      ((S.filter (fun g ↦ g • x ∈ A)).card : ℝ≥0∞) := by
    have heq : ∀ g ∈ S, Measure.dirac (g • x) A = if g • x ∈ A then (1 : ℝ≥0∞) else 0 :=
      fun g _ ↦ by rw [Measure.dirac_apply' _ hA]; by_cases hg : g • x ∈ A <;> simp [hg]
    rw [Finset.sum_congr rfl heq, Finset.sum_boole]
  rw [hsum, orbitDensity_eq_card_filter_div,
    ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hS.card_pos),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

private lemma integral_orbitEmpiricalMeasure {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    (S : Finset G) (hS : S.Nonempty) (x : X) (f : X →ᵇ ℝ) :
    ∫ y, f y ∂(orbitEmpiricalMeasure S hS x : Measure X) =
      (S.card : ℝ)⁻¹ * ∑ g ∈ S, f (g • x) := by
  simp only [orbitEmpiricalMeasure, ProbabilityMeasure.coe_mk]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]; congr 1
  rw [integral_finsetSum_measure fun _ _ ↦
    integrable_dirac' f.continuous.stronglyMeasurable (by simp)]
  exact Finset.sum_congr rfl fun g _ ↦ integral_dirac (fun y ↦ f y) (g • x)

private lemma exists_clusterPt_smulInvariantMeasure {G X : Type*} [Group G] [DecidableEq G]
    [MulAction G X] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] [ContinuousConstSMul G X]
    {S : Finset G × ℕ → Finset G} {x : Finset G × ℕ → X}
    (hS : ∀ i : Finset G × ℕ,
      Group.IsFolnerInvariant (insert 1 i.1) (1 / ((i.2 : ℝ) + 1)) (S i)) :
    ∃ μ : ProbabilityMeasure X, SMulInvariantMeasure G X (μ : Measure X) ∧
      MapClusterPt μ atTop fun i ↦ orbitEmpiricalMeasure (S i) (hS i).nonempty (x i) := by
  classical
  let ν : Finset G × ℕ → ProbabilityMeasure X :=
    fun i ↦ orbitEmpiricalMeasure (S i) (hS i).nonempty (x i)
  obtain ⟨μ, -, hcl⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := ν) (by simp)
  have hmap_eq : ∀ g : G, Measure.map (g • ·) (μ : Measure X) = (μ : Measure X) := fun g ↦ by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_map (continuous_const_smul g).aemeasurable f.continuous.aestronglyMeasurable,
      ← sub_eq_zero]
    let fg : X →ᵇ ℝ := f.compContinuous ⟨(g • ·), continuous_const_smul g⟩
    let φ : ProbabilityMeasure X → ℝ := fun ρ ↦ ∫ y, fg y ∂ρ - ∫ y, f y ∂ρ
    have hcont : Continuous φ :=
      (ProbabilityMeasure.continuous_integral fg).sub
        (ProbabilityMeasure.continuous_integral f)
    have htend : Tendsto (fun i ↦ φ (ν i)) atTop (𝓝 0) := by
      have hsnd : Tendsto (fun i : Finset G × ℕ ↦ i.2) atTop atTop :=
        tendsto_atTop_atTop_of_monotone
          (fun _ _ h ↦ (Prod.le_def.1 h).2) fun n ↦ ⟨(∅, n), le_rfl⟩
      have hlim0 : Tendsto (fun i : Finset G × ℕ ↦ (2 * ‖f‖) * ((i.2 : ℝ) + 1)⁻¹)
          atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_const_nhds (x := 2 * ‖f‖)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd)
      refine squeeze_zero_norm' ?_ hlim0
      filter_upwards [eventually_ge_atTop (({g} : Finset G), (0 : ℕ))] with i hi
      have hsd :
          (((g • S i) ∆ S i).card : ℝ) < (2 * (1 / ((i.2 : ℝ) + 1))) * ((S i).card : ℝ) :=
        (MulAction.isFoelnerShape_iff_card_symmDiff.1 ((hS i).of_subset
          (Finset.insert_subset_insert 1 (Finset.singleton_subset_iff.2
          (hi.1 (Finset.mem_singleton_self g))))).isFoelnerShape) g (Finset.mem_singleton_self g)
      have hbd : |φ (ν i)| ≤ ‖f‖ * (((g • S i) ∆ S i).card : ℝ) / ((S i).card : ℝ) := by
        have hsum_img : ∑ h ∈ S i, f (g • (h • x i)) = ∑ k ∈ g • S i, f (k • x i) := by
          rw [Finset.smul_finset_def, Finset.sum_image (fun a _ b _ hab ↦
            mul_right_injective g (by simpa [smul_eq_mul] using hab))]
          exact Finset.sum_congr rfl fun h _ ↦ by simp [smul_eq_mul, mul_smul]
        dsimp only [φ, ν]
        rw [integral_orbitEmpiricalMeasure (S i) (hS i).nonempty (x i) fg,
          integral_orbitEmpiricalMeasure (S i) (hS i).nonempty (x i) f,
          show ∑ h ∈ S i, fg (h • x i) = ∑ k ∈ g • S i, f (k • x i) from hsum_img,
          ← mul_sub, abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [← Finset.sum_sdiff_sub_sum_sdiff]
        have hT (T : Finset G) : |∑ k ∈ T, f (k • x i)| ≤ ‖f‖ * (T.card : ℝ) := by
          simpa [Real.norm_eq_abs, mul_comm] using
            norm_sum_le_of_le T fun k _ ↦ f.norm_coe_le_norm (k • x i)
        have hsd_eq : (((g • S i) ∆ S i).card : ℝ) =
            (((g • S i) \ S i).card : ℝ) + ((S i \ (g • S i)).card : ℝ) := by
          rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
          push_cast; rfl
        rw [hsd_eq, mul_add]; exact (abs_sub _ _).trans (add_le_add (hT _) (hT _))
      have hSpos : (0 : ℝ) < ((S i).card : ℝ) := Nat.cast_pos.2 (hS i).nonempty.card_pos
      have hle : ‖f‖ * (((g • S i) ∆ S i).card : ℝ) / ((S i).card : ℝ) ≤
          (2 * ‖f‖) * ((i.2 : ℝ) + 1)⁻¹ := by
        rw [div_le_iff₀ hSpos]
        exact (mul_le_mul_of_nonneg_left hsd.le (norm_nonneg _)).trans_eq (by rw [one_div]; ring)
      simpa [Real.norm_eq_abs] using hbd.trans hle
    exact eq_of_nhds_neBot (ClusterPt.mono (MapClusterPt.continuousAt_comp hcont.continuousAt hcl)
      htend).neBot
  exact ⟨μ, ⟨fun g s hs ↦ by
    rw [← Measure.map_apply (continuous_const_smul g).measurable hs, hmap_eq g]⟩, hcl⟩

/-- For any `G`-invariant Borel probability measure `μ`, the measure of any measurable set `A`
is bounded above by `upperBanachDensity G A`. -/
theorem measure_toReal_le_upperBanachDensity {G X : Type*} [Group G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {A : Set X} (hA : MeasurableSet A) : (μ A).toReal ≤ upperBanachDensity G A := by
  classical
  rw [upperBanachDensity_def]
  refine le_csInf ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩ fun _ ⟨F, hF, h⟩ ↦ h ▸ ?_
  have hfun : orbitDensity G A F = fun x ↦
      (F.card : ℝ)⁻¹ * ∑ g ∈ F, Set.indicator ((g • ·) ⁻¹' A) (fun _ ↦ (1 : ℝ)) x := by
    ext x; rw [orbitDensity_eq_card_filter_div, inv_mul_eq_div]; congr 1
    have heq : ∀ g ∈ F, Set.indicator ((g • ·) ⁻¹' A) (fun _ ↦ (1 : ℝ)) x =
        if g • x ∈ A then (1 : ℝ) else 0 :=
      fun g _ ↦ by by_cases hg : g • x ∈ A <;> simp [hg]
    rw [Finset.sum_congr rfl heq, Finset.sum_boole]
  have hint : ∀ g ∈ F, Integrable (Set.indicator ((g • ·) ⁻¹' A) (fun _ ↦ (1 : ℝ))) μ :=
    fun g _ ↦ (integrable_const (1 : ℝ)).indicator
      (hA.preimage (continuous_const_smul g).measurable)
  have hint_orb : Integrable (orbitDensity G A F) μ := by
    rw [hfun]; exact (integrable_finsetSum F hint).const_mul _
  have hint_eq : ∫ x, orbitDensity G A F x ∂μ = (μ A).toReal := by
    rw [hfun, integral_const_mul, integral_finsetSum F hint]
    have hterm : ∀ g ∈ F,
        ∫ x, Set.indicator ((g • ·) ⁻¹' A) (fun _ ↦ (1 : ℝ)) x ∂μ = (μ A).toReal :=
      fun g _ ↦ by
        rw [integral_indicator (hA.preimage (continuous_const_smul g).measurable),
          setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          SMulInvariantMeasure.measure_preimage_smul g hA]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    field_simp [(by exact_mod_cast hF.card_pos.ne' : (F.card : ℝ) ≠ 0)]
  have hbdd : BddAbove (Set.range (orbitDensity G A F)) :=
    ⟨1, fun _ ⟨y, hy⟩ ↦ hy ▸ orbitDensity_le_one A F y⟩
  have hle : ∫ x, orbitDensity G A F x ∂μ ≤ upperBanachDensityOn G A F := by
    simpa [integral_const] using integral_mono hint_orb
      (integrable_const (upperBanachDensityOn G A F))
      fun x ↦ by rw [upperBanachDensityOn_def]; exact le_csSup hbdd ⟨x, rfl⟩
  linarith

/-- For any `G`-invariant Borel probability measure `μ`, the measure of any measurable set `A`
is bounded below by `lowerBanachDensity G A`. -/
theorem lowerBanachDensity_le_measure_toReal {G X : Type*} [Group G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {A : Set X} (hA : MeasurableSet A) : lowerBanachDensity G A ≤ (μ A).toReal := by
  have : Nonempty X := by
    by_contra hne; rw [not_nonempty_iff] at hne
    have : μ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.2 hne]
    simp [IsProbabilityMeasure.measure_univ] at this
  have h := measure_toReal_le_upperBanachDensity (G := G) μ hA.compl
  rw [upperBanachDensity_compl, measure_compl hA (measure_ne_top μ A),
    IsProbabilityMeasure.measure_univ, ENNReal.toReal_sub_of_le prob_le_one
    ENNReal.one_ne_top, ENNReal.toReal_one] at h; linarith

section VariationalIdentity

variable {G X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X] [Group G] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
  [MulAction G X] [ContinuousConstSMul G X]

/-- **Variational attainment (closed sets)**: for any closed subset `A ⊆ X`, there exists a
`G`-invariant Borel probability measure `μ` with `(μ A).toReal = upperBanachDensity G A`. -/
theorem exists_smulInvariant_measure_toReal_eq_upperBanachDensity {A : Set X} (hA : IsClosed A) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧
      (μ A).toReal = upperBanachDensity G A := by
  classical
  choose S hS using fun i : Finset G × ℕ ↦
    Group.Amenable.exists_isFolnerInvariant
      (insert 1 i.1) (ε := 1 / ((i.2 : ℝ) + 1)) (by positivity)
  have hx : ∀ i : Finset G × ℕ, ∃ x : X,
      upperBanachDensity G A - 1 / ((i.2 : ℝ) + 1) < orbitDensity G A (S i) x := fun i ↦ by
    have hbdd : BddAbove (Set.range (orbitDensity G A (S i))) :=
      ⟨1, fun _ ⟨y, hy⟩ ↦ hy ▸ orbitDensity_le_one A (S i) y⟩
    have hlt_ub : upperBanachDensity G A - 1 / ((i.2 : ℝ) + 1) <
        sSup (Set.range (orbitDensity G A (S i))) := by
      rw [← upperBanachDensityOn_def]
      exact (sub_lt_self (upperBanachDensity G A)
        (one_div_pos.2 (Nat.cast_add_one_pos i.2))).trans_le
        (upperBanachDensity_le_upperBanachDensityOn A (hS i).nonempty)
    obtain ⟨_, ⟨x, rfl⟩, h⟩ := (lt_csSup_iff hbdd (Set.range_nonempty _)).1 hlt_ub
    exact ⟨x, h⟩
  choose x hx using hx
  obtain ⟨μ, hinv, hcl⟩ := exists_clusterPt_smulInvariantMeasure (x := x) hS
  let ν : Finset G × ℕ → ProbabilityMeasure X :=
    fun i ↦ orbitEmpiricalMeasure (S i) (hS i).nonempty (x i)
  let L : Filter (Finset G × ℕ) := comap ν (𝓝 μ) ⊓ atTop
  have hL_ne : L.NeBot := Filter.neBot_inf_comap_iff_map'.2 hcl
  have hL_tend : Tendsto ν L (𝓝 μ) := tendsto_comap.mono_left inf_le_left
  have hsnd : Tendsto (fun i : Finset G × ℕ ↦ i.2) L atTop :=
    (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ (Prod.le_def.1 h).2) fun n ↦
      ⟨(∅, n), le_rfl⟩).mono_left inf_le_right
  have hlim_lb : Tendsto
      (fun i : Finset G × ℕ ↦ ENNReal.ofReal (upperBanachDensity G A - 1 / ((i.2 : ℝ) + 1)))
      L (𝓝 (ENNReal.ofReal (upperBanachDensity G A))) := ENNReal.tendsto_ofReal (by
    simpa [one_div] using (tendsto_const_nhds (x := upperBanachDensity G A)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd))
  have hle_ev : ∀ i : Finset G × ℕ,
      ENNReal.ofReal (upperBanachDensity G A - 1 / ((i.2 : ℝ) + 1)) ≤
        (ν i : Measure X) A := fun i ↦
    (orbitEmpiricalMeasure_apply (S i) (hS i).nonempty (x i) hA.measurableSet).symm ▸
      ENNReal.ofReal_le_ofReal (hx i).le
  have hle_real := ENNReal.toReal_mono (measure_ne_top _ _)
    (hlim_lb.limsup_eq.symm.trans_le ((Filter.limsup_le_limsup (Eventually.of_forall hle_ev)).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL_tend hA)))
  rw [ENNReal.toReal_ofReal (upperBanachDensity_nonneg A)] at hle_real
  exact ⟨μ, inferInstance, hinv,
    le_antisymm (measure_toReal_le_upperBanachDensity (μ : Measure X) hA.measurableSet) hle_real⟩

/-- **Variational identity (closed sets)**: for closed `A ⊆ X`, `upperBanachDensity G A` equals
the supremum of `(μ A).toReal` over all `G`-invariant Borel probability measures `μ`. -/
theorem upperBanachDensity_eq_sSup_measure {A : Set X} (hA : IsClosed A) :
    upperBanachDensity G A = sSup {r : ℝ | ∃ μ : Measure X,
        IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧ r = (μ A).toReal} := by
  obtain ⟨μ₀, hprob₀, hinv₀, heq₀⟩ :=
    exists_smulInvariant_measure_toReal_eq_upperBanachDensity (G := G) hA
  have hbdd : BddAbove {r : ℝ | ∃ μ : Measure X,
      IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧ r = (μ A).toReal} :=
    ⟨upperBanachDensity G A, fun _ ⟨μ, _, _, h⟩ ↦
      h ▸ measure_toReal_le_upperBanachDensity μ hA.measurableSet⟩
  exact le_antisymm
    (le_csSup hbdd ⟨μ₀, hprob₀, hinv₀, heq₀.symm⟩)
    (csSup_le ⟨_, μ₀, hprob₀, hinv₀, heq₀.symm⟩ fun _ ⟨μ, _, _, h⟩ ↦
      h ▸ measure_toReal_le_upperBanachDensity μ hA.measurableSet)

/-- **Variational attainment (open sets)**: for any open subset `U ⊆ X`, there exists a
`G`-invariant Borel probability measure `μ` with `(μ U).toReal = lowerBanachDensity G U`. -/
theorem exists_smulInvariant_measure_toReal_eq_lowerBanachDensity {U : Set X} (hU : IsOpen U) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧
      (μ U).toReal = lowerBanachDensity G U := by
  obtain ⟨μ, hprob, hinv, heq⟩ :=
    exists_smulInvariant_measure_toReal_eq_upperBanachDensity (G := G) hU.isClosed_compl
  have h1 : (μ Uᶜ).toReal = 1 - (μ U).toReal := by
    rw [measure_compl hU.measurableSet (measure_ne_top μ U), IsProbabilityMeasure.measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [upperBanachDensity_compl] at heq; exact ⟨μ, hprob, hinv, by linarith⟩

/-- **Variational identity (open sets)**: for open `U ⊆ X`, `lowerBanachDensity G U` equals the
infimum of `(μ U).toReal` over all `G`-invariant Borel probability measures `μ`. -/
theorem lowerBanachDensity_eq_sInf_measure {U : Set X} (hU : IsOpen U) :
    lowerBanachDensity G U = sInf {r : ℝ | ∃ μ : Measure X,
        IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧ r = (μ U).toReal} := by
  obtain ⟨μ₀, hprob₀, hinv₀, heq₀⟩ :=
    exists_smulInvariant_measure_toReal_eq_lowerBanachDensity (G := G) hU
  have hbdd : BddBelow {r : ℝ | ∃ μ : Measure X,
      IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ ∧ r = (μ U).toReal} :=
    ⟨lowerBanachDensity G U, fun _ ⟨μ, _, _, h⟩ ↦
      h ▸ lowerBanachDensity_le_measure_toReal μ hU.measurableSet⟩
  exact le_antisymm
    (le_csInf ⟨_, μ₀, hprob₀, hinv₀, heq₀.symm⟩ fun _ ⟨μ, _, _, h⟩ ↦
      h ▸ lowerBanachDensity_le_measure_toReal μ hU.measurableSet)
    (csInf_le hbdd ⟨μ₀, hprob₀, hinv₀, heq₀.symm⟩)

end VariationalIdentity

section CompactnessGapAndCounting

private lemma isClosed_smulInvariantMeasure {G X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X] :
    IsClosed {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} := by
  have heq : {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} =
      ⋂ g : G, {μ : ProbabilityMeasure X | ProbabilityMeasure.map μ (g • ·) = μ} := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h g ↦ ?_, fun h ↦ ⟨fun g s hs ↦ ?_⟩⟩
    · apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
      ext s hs; rw [Measure.map_apply (continuous_const_smul g).measurable hs]
      exact SMulInvariantMeasure.measure_preimage_smul g hs
    · have hmap := congrArg (fun ρ : ProbabilityMeasure X ↦ (ρ : Measure X) s) (h g)
      rwa [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (continuous_const_smul g).measurable hs] at hmap
  rw [heq]; exact isClosed_iInter fun g ↦
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_const_smul g)) continuous_id

private lemma cthickening_eq_iInter_nat {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : IsClosed A) :
    (⋂ n : ℕ, Metric.cthickening (1 / ((n : ℝ) + 1)) A) = A := by
  refine subset_antisymm ?_ (Set.subset_iInter fun n x hx ↦ by
    rw [Metric.mem_cthickening_iff, Metric.mem_closure_iff_infEDist_zero.1
      (hA.closure_eq.symm ▸ hx)]; simp)
  intro x hx; rw [Set.mem_iInter] at hx
  rw [← hA.closure_eq, Metric.mem_closure_iff_infEDist_zero]
  by_contra hne
  rcases eq_or_ne (Metric.infEDist x A) ⊤ with htop | hntop
  · have h0 := hx 0
    simp only [Metric.mem_cthickening_iff, htop, top_le_iff, ENNReal.ofReal_ne_top] at h0
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
      (ENNReal.toReal_pos (pos_iff_ne_zero.2 hne).ne' hntop)
    have hlt : ENNReal.ofReal (1 / ((n : ℝ) + 1)) < Metric.infEDist x A := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hntop]; simpa [one_div] using hn
    exact absurd (Metric.mem_cthickening_iff.1 (hx n)) hlt.not_ge

variable {G X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [Group G] [MulAction G X] [ContinuousConstSMul G X]

private lemma limsup_add_tendsto_zero_le {α : Type*} {L : Filter α}
    {f d : α → ℝ≥0∞} {b : ℝ≥0∞} (hb : b ≠ ⊤) (hf : L.limsup f ≤ b) (hd : Tendsto d L (𝓝 0)) :
    L.limsup (fun x ↦ f x + d x) ≤ b := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (by norm_num)
  have hev1 : ∀ᶠ x in L, f x < b + (ε : ℝ≥0∞) / 2 :=
    Filter.eventually_lt_of_limsup_lt (hf.trans_lt (ENNReal.lt_add_right hb hε2.ne'))
  exact Filter.limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩
    ((hev1.and (hd.eventually (gt_mem_nhds hε2))).mono
      fun _ hn ↦ (add_le_add hn.1.le hn.2.le).trans_eq (by rw [add_assoc, ENNReal.add_halves]))

/-- **Kerr's compactness gap lemma**: if `A : Set X` is closed, `B : Set X` is open, and
`(μ A).toReal < (μ B).toReal` for every `G`-invariant Borel probability measure `μ`, then there
exists `δ > 0` such that
`(μ (Metric.thickening δ A)).toReal + δ < (μ (Metric.shrinking δ B)).toReal` for every
`G`-invariant Borel probability measure `μ`. -/
theorem exists_thickening_add_lt_shrinking_of_measure_lt {A B : Set X} (hA : IsClosed A)
    (hB : IsOpen B)
    (hlt : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      (μ A).toReal < (μ B).toReal) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
        (μ (Metric.thickening δ A)).toReal + δ < (μ (Metric.shrinking δ B)).toReal := by
  by_contra hcon; push Not at hcon
  have hex : ∀ n : ℕ, ∃ ν : ProbabilityMeasure X, SMulInvariantMeasure G X (ν : Measure X) ∧
      ((ν : Measure X) (Metric.shrinking (1 / ((n : ℝ) + 1)) B)).toReal ≤
        ((ν : Measure X) (Metric.thickening (1 / ((n : ℝ) + 1)) A)).toReal +
          1 / ((n : ℝ) + 1) := fun n ↦
    let ⟨μ, hprob, hinv, hle⟩ := hcon (1 / ((n : ℝ) + 1)) (by positivity)
    ⟨⟨μ, hprob⟩, hinv, hle⟩
  choose ν hν_inv hν_le using hex
  obtain ⟨μ, hμ_mem, hcl⟩ := isClosed_smulInvariantMeasure.isCompact.exists_mapClusterPt
    (f := atTop) (u := ν) (tendsto_principal.2 (Eventually.of_forall hν_inv))
  let L : Filter ℕ := comap ν (𝓝 μ) ⊓ atTop
  have hL_ne : L.NeBot := Filter.neBot_inf_comap_iff_map'.2 hcl
  have hL_tend : Tendsto ν L (𝓝 μ) := tendsto_comap.mono_left inf_le_left
  have hm_ineq : ∀ m : ℕ,
      (μ : Measure X) (Metric.shrinking (1 / ((m : ℝ) + 1)) B) ≤
        (μ : Measure X) (Metric.cthickening (1 / ((m : ℝ) + 1)) A) := fun m ↦ by
    let δm : ℝ := 1 / ((m : ℝ) + 1)
    let U := Metric.shrinking δm B; let F := Metric.cthickening δm A
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL_tend
      (Metric.isOpen_shrinking hB δm)
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL_tend
      (Metric.isClosed_cthickening (E := A) (δ := δm))
    have hev : ∀ᶠ n : ℕ in L,
        (ν n : Measure X) U ≤ (ν n : Measure X) F + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      filter_upwards [(eventually_ge_atTop m).filter_mono inf_le_right] with n hn
      have hrad : (1 / ((n : ℝ) + 1)) ≤ δm := by dsimp [δm]; gcongr
      have h1 : ((ν n : Measure X) U).toReal ≤
          ((ν n : Measure X) (Metric.shrinking (1 / ((n : ℝ) + 1)) B)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Metric.shrinking_anti hrad B))
      have h2 : ((ν n : Measure X) (Metric.thickening (1 / ((n : ℝ) + 1)) A)).toReal ≤
          ((ν n : Measure X) F).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono
          ((Metric.thickening_mono hrad A).trans (Metric.thickening_subset_cthickening _ A)))
      have hofReal := ENNReal.ofReal_le_ofReal (show ((ν n : Measure X) U).toReal ≤
          ((ν n : Measure X) F).toReal + 1 / ((n : ℝ) + 1) by linarith [hν_le n])
      rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
        ENNReal.ofReal_toReal (measure_ne_top _ _)] at hofReal
    have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) L (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).mono_left
        inf_le_right
    exact hliminf.trans ((Filter.liminf_le_limsup).trans ((Filter.limsup_le_limsup hev).trans
      (limsup_add_tendsto_zero_le (measure_ne_top _ _) hlimsup h0)))
  have hU_tend : Tendsto
      (fun m : ℕ ↦ (μ : Measure X) (Metric.shrinking (1 / ((m : ℝ) + 1)) B))
      atTop (𝓝 ((μ : Measure X) B)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := (μ : Measure X))
      (s := fun m : ℕ ↦ Metric.shrinking (1 / ((m : ℝ) + 1)) B)
      fun (a b : ℕ) (hab : a ≤ b) ↦ Metric.shrinking_anti (by gcongr) B
    rwa [Metric.iUnion_shrinking_nat hB] at ht
  have hF_tend : Tendsto
      (fun m : ℕ ↦ (μ : Measure X) (Metric.cthickening (1 / ((m : ℝ) + 1)) A))
      atTop (𝓝 ((μ : Measure X) A)) := by
    have ht := tendsto_measure_iInter_atTop (μ := (μ : Measure X))
      (s := fun m : ℕ ↦ Metric.cthickening (1 / ((m : ℝ) + 1)) A)
      (fun _ ↦ Metric.isClosed_cthickening.nullMeasurableSet)
      (fun (a b : ℕ) (hab : a ≤ b) ↦ Metric.cthickening_mono (by gcongr) A)
      ⟨0, measure_ne_top _ _⟩
    rwa [cthickening_eq_iInter_nat hA] at ht
  exact absurd (hlt (μ : Measure X) inferInstance hμ_mem)
    (ENNReal.toReal_mono (measure_ne_top _ _)
      (le_of_tendsto_of_tendsto hU_tend hF_tend (Eventually.of_forall hm_ineq))).not_gt

/-- **Uniform Følner orbit-counting inequality**: if `A : Set X` is closed, `B : Set X` is open,
and `(μ A).toReal < (μ B).toReal` for all `G`-invariant Borel probability measures `μ`, then
there exist finite `K : Finset G` and `ε > 0` such that for every `(K, ε)`-invariant
`S : Finset G` and every `x : X`,
`{g : G | g ∈ S ∧ g • x ∈ A}.ncard < {g : G | g ∈ S ∧ g • x ∈ B}.ncard`. -/
theorem exists_isFolnerInvariant_ncard_lt_of_measure_lt {A B : Set X} (hA : IsClosed A)
    (hB : IsOpen B)
    (hlt : ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ →
      (μ A).toReal < (μ B).toReal) :
    ∃ K : Finset G, ∃ ε : ℝ, 0 < ε ∧
      ∀ {S : Finset G}, Group.IsFolnerInvariant K ε S → ∀ x : X,
        {g : G | g ∈ S ∧ g • x ∈ A}.ncard < {g : G | g ∈ S ∧ g • x ∈ B}.ncard := by
  classical
  by_contra hcon; push Not at hcon
  have hex : ∀ i : Finset G × ℕ, ∃ S : Finset G, ∃ x : X,
      Group.IsFolnerInvariant (insert 1 i.1) (1 / ((i.2 : ℝ) + 1)) S ∧
        {g : G | g ∈ S ∧ g • x ∈ B}.ncard ≤ {g : G | g ∈ S ∧ g • x ∈ A}.ncard := fun i ↦ by
    obtain ⟨S, hS, x, hle⟩ := hcon (insert 1 i.1) (1 / ((i.2 : ℝ) + 1)) (by positivity)
    exact ⟨S, x, hS, hle⟩
  choose S x hS hle using hex
  obtain ⟨μ, hinv, hcl⟩ := exists_clusterPt_smulInvariantMeasure (x := x) hS
  let ν : Finset G × ℕ → ProbabilityMeasure X :=
    fun i ↦ orbitEmpiricalMeasure (S i) (hS i).nonempty (x i)
  let L : Filter (Finset G × ℕ) := comap ν (𝓝 μ) ⊓ atTop
  have hL_ne : L.NeBot := Filter.neBot_inf_comap_iff_map'.2 hcl
  have hL_tend : Tendsto ν L (𝓝 μ) := tendsto_comap.mono_left inf_le_left
  have hle_ev : ∀ i : Finset G × ℕ, (ν i : Measure X) B ≤ (ν i : Measure X) A := fun i ↦ by
    rw [orbitEmpiricalMeasure_apply (S i) (hS i).nonempty (x i) hB.measurableSet,
      orbitEmpiricalMeasure_apply (S i) (hS i).nonempty (x i) hA.measurableSet]
    refine ENNReal.ofReal_le_ofReal ?_; rw [orbitDensity_def, orbitDensity_def]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle i) (Nat.cast_nonneg _)
  have hle_meas : (μ : Measure X) B ≤ (μ : Measure X) A :=
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL_tend hB).trans
      ((Filter.liminf_le_limsup).trans
        ((Filter.limsup_le_limsup (Eventually.of_forall hle_ev)).trans
          (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL_tend hA)))
  exact absurd (hlt (μ : Measure X) inferInstance hinv)
    (ENNReal.toReal_mono (measure_ne_top _ _) hle_meas).not_gt

end CompactnessGapAndCounting

end VariationalAndGap

end MulAction
