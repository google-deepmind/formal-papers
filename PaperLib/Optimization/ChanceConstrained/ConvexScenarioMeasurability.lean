module

public import PaperLib.Optimization.ChanceConstrained.ScenarioSubproblem
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Borel Measurability of Convex Scenario Optimization Maps and Active-Support Events

Reusable regularity infrastructure building on
`PaperLib.Optimization.ChanceConstrained.ScenarioApproach`:

1. **Carathéodory joint measurability**: `ChanceConstrained.measurable_uncurry_on_closed`, proving
   joint measurability of `(x, δ) ↦ if x ∈ Xset then g x δ else 0` when `Xset` is closed in a
   finite-dimensional real normed space `X`, `x ↦ g x δ` is continuous on `Xset`, and `δ ↦ g x δ`
   is measurable for each `x ∈ Xset`.
2. **Closed-set unique-minimizer event measurability**:
   `ChanceConstrained.measurableSet_exists_isScenarioUniqueMinimizer_of_isClosed`.
3. **Borel measurability of scenario solution and active-support events**:
   `ChanceConstrained.measurable_scenarioSolution_of_convex` and
   `ChanceConstrained.measurableSet_supportConstraints_eq_univ_of_convex`.

## Main declarations

- `ChanceConstrained.measurable_uncurry_on_closed`
- `ChanceConstrained.measurableSet_exists_isScenarioUniqueMinimizer_of_isClosed`
- `ChanceConstrained.measurable_scenarioSolution_of_convex`
- `ChanceConstrained.measurableSet_supportConstraints_eq_univ_of_convex`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ChanceConstrained

/-! ### 1. Topological feasibility helpers -/

section TopologicalHelpers

/-- Closedness of the finite-sample feasible set `{x ∈ Xset | ∀ i ∈ I, g x (D i) ≤ 0}` when
`Xset` is closed and each `x ↦ g x δ` is continuous on `Xset`. -/
theorem isClosed_scenarioFeasibleSet {X Ξ : Type*} [TopologicalSpace X] {Xset : Set X}
    (hX_closed : IsClosed Xset) {g : X → Ξ → ℝ}
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) {m : ℕ} (D : Fin m → Ξ)
    (I : Finset (Fin m)) :
    IsClosed (scenarioFeasibleSet Xset g D I) := by
  have heq : scenarioFeasibleSet Xset g D I =
      Xset ∩ ⋂ i ∈ I, {x ∈ Xset | g x (D i) ≤ 0} := by
    ext x
    simp only [mem_scenarioFeasibleSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨hx, hg⟩ ↦ ⟨hx, fun i hi ↦ ⟨hx, hg i hi⟩⟩,
      fun ⟨hx, hg⟩ ↦ ⟨hx, fun i hi ↦ (hg i hi).2⟩⟩
  rw [heq]
  refine hX_closed.inter (isClosed_biInter fun i _ ↦ ?_)
  exact (hg_cont (D i)).preimage_isClosed_of_isClosed hX_closed isClosed_Iic

private lemma convex_sub_ball_of_lt_cost {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} (hC : Convex ℝ C) {J : X → ℝ} (hJ : ConvexOn ℝ C J) {xStar y : X} {M : ℝ}
    (hx : xStar ∈ C) (hx_norm : ‖xStar‖ ≤ M) (hy : y ∈ C) (hy_ne : y ≠ xStar)
    (hJy : J y ≤ J xStar) :
    ∃ z ∈ C ∩ Metric.closedBall (0 : X) (M + 1), z ≠ xStar ∧ J z ≤ J xStar := by
  have hpos : 0 < ‖y - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)
  let t : ℝ := min 1 (‖y - xStar‖⁻¹)
  have ht0 : 0 < t := lt_min zero_lt_one (inv_pos.mpr hpos)
  have ht1 : t ≤ 1 := min_le_left 1 _
  let z : X := (1 - t) • xStar + t • y
  have hzC : z ∈ C := hC hx hy (sub_nonneg.mpr ht1) ht0.le (by ring)
  have hz_diff : z - xStar = t • (y - xStar) := by
    dsimp only [z]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hz_ne : z ≠ xStar := by
    intro heq
    rw [heq, sub_self] at hz_diff
    rcases smul_eq_zero.mp hz_diff.symm with ht0_eq | hsub
    · exact ht0.ne' ht0_eq
    · exact hy_ne (sub_eq_zero.mp hsub)
  have hz_norm : ‖z‖ ≤ M + 1 := by
    have hstep : ‖z - xStar‖ ≤ 1 := by
      rw [hz_diff, norm_smul, Real.norm_of_nonneg ht0.le]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le).trans_eq
        (inv_mul_cancel₀ hpos.ne')
    calc
      ‖z‖ = ‖xStar + (z - xStar)‖ := by abel_nf
      _ ≤ ‖xStar‖ + ‖z - xStar‖ := norm_add_le _ _
      _ ≤ M + 1 := add_le_add hx_norm hstep
  have hJz : J z ≤ J xStar := by
    have hcv := hJ.2 hx hy (sub_nonneg.mpr ht1) ht0.le (by ring)
    simp only [smul_eq_mul] at hcv
    nlinarith
  exact ⟨z, ⟨hzC, by simpa [Metric.mem_closedBall, dist_zero_right] using hz_norm⟩, hz_ne, hJz⟩

end TopologicalHelpers

/-! ### 2. Carathéodory joint measurability and Borel measurability -/

section RestrHelpers

variable {X Ξ : Type*}

/-- Zero-extended restriction of `g : X → Ξ → ℝ` to `Xset`. -/
noncomputable def gRestr (Xset : Set X) (g : X → Ξ → ℝ) (x : X) (δ : Ξ) : ℝ :=
  @ite _ (x ∈ Xset) (Classical.propDecidable _) (g x δ) 0

@[simp]
theorem gRestr_eq_of_mem {Xset : Set X} {g : X → Ξ → ℝ} {x : X} (hx : x ∈ Xset) (δ : Ξ) :
    gRestr Xset g x δ = g x δ := by
  dsimp only [gRestr]
  split_ifs
  rfl

@[simp]
theorem scenarioFeasibleSet_gRestr (Xset : Set X) (g : X → Ξ → ℝ) {m : ℕ} (D : Fin m → Ξ)
    (I : Finset (Fin m)) :
    scenarioFeasibleSet Xset (gRestr Xset g) D I = scenarioFeasibleSet Xset g D I := by
  ext x
  simp only [mem_scenarioFeasibleSet_iff]
  exact and_congr_right fun hx ↦ forall₂_congr fun i _ ↦ by rw [gRestr_eq_of_mem hx]

theorem isScenarioUniqueMinimizer_gRestr (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)
    {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) (x : X) :
    IsScenarioUniqueMinimizer Xset J (gRestr Xset g) D I x ↔
      IsScenarioUniqueMinimizer Xset J g D I x := by
  simp only [isScenarioUniqueMinimizer_iff, scenarioFeasibleSet_gRestr]

@[simp]
theorem scenarioSolution_gRestr [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) {m : ℕ}
    (D : Fin m → Ξ) (I : Finset (Fin m)) :
    scenarioSolution Xset J (gRestr Xset g) D I = scenarioSolution Xset J g D I := by
  by_cases h : ∃ x, IsScenarioUniqueMinimizer Xset J g D I x
  · have h' : ∃ x, IsScenarioUniqueMinimizer Xset J (gRestr Xset g) D I x := by
      simpa only [isScenarioUniqueMinimizer_gRestr] using h
    exact ((scenarioSolution_spec h).eq_of_isScenarioUniqueMinimizer
      ((isScenarioUniqueMinimizer_gRestr Xset J g D I _).mp
        (scenarioSolution_spec h'))).symm
  · have h' : ¬ ∃ x, IsScenarioUniqueMinimizer Xset J (gRestr Xset g) D I x := by
      simpa only [isScenarioUniqueMinimizer_gRestr] using h
    rw [scenarioSolution_def, scenarioSolution_def]
    split_ifs; rfl

@[simp]
theorem supportConstraints_gRestr [Nonempty X] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)
    {m : ℕ} (D : Fin m → Ξ) :
    supportConstraints Xset J (gRestr Xset g) D = supportConstraints Xset J g D := by
  ext i
  simp only [mem_supportConstraints_iff, isScenarioUniqueMinimizer_gRestr,
    scenarioSolution_gRestr]

private noncomputable def jRestr (Xset : Set X) (J : X → ℝ) (x : X) : ℝ :=
  @ite _ (x ∈ Xset) (Classical.propDecidable _) (J x) 0

private lemma jRestr_eq_of_mem {Xset : Set X} {J : X → ℝ} {x : X} (hx : x ∈ Xset) :
    jRestr Xset J x = J x := by
  dsimp only [jRestr]
  split_ifs
  rfl

end RestrHelpers

section ConvexMeasurability

variable {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ξ]

/-- **Carathéodory joint measurability**: if `Xset` is closed in a finite-dimensional real normed
space `X`, `x ↦ g x δ` is continuous on `Xset` for each `δ`, and `δ ↦ g x δ` is measurable for
each `x ∈ Xset`, then the zero-extended restriction `gRestr Xset g` is jointly measurable on
`X × Ξ`. -/
theorem measurable_uncurry_on_closed {Xset : Set X} (hX_closed : IsClosed Xset)
    {g : X → Ξ → ℝ} (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset)
    (hg_meas : ∀ x ∈ Xset, Measurable (g x)) :
    Measurable (Function.uncurry (gRestr Xset g)) := by
  have hu_str : StronglyMeasurable
      (Function.uncurry fun (x : ↥Xset) (δ : Ξ) ↦ g x.val δ) := by
    refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable ?_ ?_
    · intro δ
      exact continuousOn_iff_continuous_domRestrict.mp (hg_cont δ)
    · intro x
      exact (hg_meas x.val x.property).stronglyMeasurable
  let S : Set (X × Ξ) := Xset ×ˢ Set.univ
  let T : Set (X × Ξ) := Xsetᶜ ×ˢ Set.univ
  have hS : MeasurableSet S := hX_closed.measurableSet.prod MeasurableSet.univ
  have hT : MeasurableSet T := hX_closed.measurableSet.compl.prod MeasurableSet.univ
  have hcov : Set.univ ⊆ S ∪ T := by
    rintro ⟨x, δ⟩ _
    by_cases hx : x ∈ Xset
    · exact Or.inl ⟨hx, trivial⟩
    · exact Or.inr ⟨hx, trivial⟩
  refine (stronglyMeasurable_of_stronglyMeasurable_union_cover S T hS hT hcov ?_ ?_).measurable
  · have hproj : Measurable fun p : ↥S ↦ ((⟨p.val.1, p.property.1⟩ : ↥Xset), p.val.2) :=
      (measurable_fst.comp measurable_subtypeVal).subtype_mk.prodMk
        (measurable_snd.comp measurable_subtypeVal)
    have hcomp : StronglyMeasurable fun p : ↥S ↦
        Function.uncurry (fun (x : ↥Xset) (δ : Ξ) ↦ g x.val δ)
          ((⟨p.val.1, p.property.1⟩ : ↥Xset), p.val.2) :=
      hu_str.comp_measurable hproj
    have hfn : (fun p : ↥S ↦ Function.uncurry (gRestr Xset g) p.val) =
        fun p : ↥S ↦ Function.uncurry (fun (x : ↥Xset) (δ : Ξ) ↦ g x.val δ)
          ((⟨p.val.1, p.property.1⟩ : ↥Xset), p.val.2) := by
      ext p
      exact gRestr_eq_of_mem p.property.1 p.val.2
    rw [hfn]
    exact hcomp
  · have hfn : (fun p : ↥T ↦ Function.uncurry (gRestr Xset g) p.val) = fun _ ↦ (0 : ℝ) := by
      ext p
      change @ite _ (p.val.1 ∈ Xset) (Classical.propDecidable _) (g p.val.1 p.val.2) 0 = 0
      have hnot : p.val.1 ∉ Xset := p.property.1
      split_ifs
      rfl
    rw [hfn]
    exact stronglyMeasurable_const

end ConvexMeasurability

section MeasurableJRestr

private lemma measurable_jRestr {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Xset : Set X} (hX_closed : IsClosed Xset) {J : X → ℝ} (hJ_cont : ContinuousOn J Xset) :
    Measurable (jRestr Xset J) := by
  have hu : StronglyMeasurable fun x : ↥Xset ↦ J x.val :=
    (continuousOn_iff_continuous_domRestrict.mp hJ_cont).stronglyMeasurable
  refine (stronglyMeasurable_of_stronglyMeasurable_union_cover Xset Xsetᶜ
    hX_closed.measurableSet hX_closed.measurableSet.compl
    (union_compl_self Xset).ge ?_ ?_).measurable
  · have hfn : (fun x : ↥Xset ↦ jRestr Xset J x.val) = fun x : ↥Xset ↦ J x.val := by
      ext x; exact jRestr_eq_of_mem x.property
    rw [hfn]
    exact hu
  · have hfn : (fun x : ↥Xsetᶜ ↦ jRestr Xset J x.val) = fun _ ↦ (0 : ℝ) := by
      ext x
      change @ite _ (x.val ∈ Xset) (Classical.propDecidable _) (J x.val) 0 = 0
      have hnot : x.val ∉ Xset := x.property
      split_ifs
      rfl
    rw [hfn]
    exact stronglyMeasurable_const

end MeasurableJRestr

section CompactExists

private lemma exists_on_compact_iff_countable {X Ξ : Type*} [NormedAddCommGroup X]
    {Xset : Set X} {J : X → ℝ} (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset)
    {Q : Set X} (hQX : Q ⊆ Xset) (hQ_dense : Xset ⊆ closure Q)
    {C : Set X} (hC_sub : C ⊆ Xset) (hC_compact : IsCompact C)
    {m : ℕ} (I : Finset (Fin m)) (D : Fin m → Ξ) (α : ℝ) :
    (∃ x ∈ C, (∀ i ∈ I, g x (D i) ≤ 0) ∧ J x ≤ α) ↔
      C.Nonempty ∧ ∀ k : ℕ, ∃ q ∈ Q,
        Metric.infDist q C < 1 / ((k : ℝ) + 1) ∧
          (∀ i ∈ I, g q (D i) < 1 / ((k : ℝ) + 1)) ∧
          J q < α + 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨x, hxC, hgx, hJx⟩
    refine ⟨⟨x, hxC⟩, fun k ↦ ?_⟩
    have hxX : x ∈ Xset := hC_sub hxC
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    let U : Set ↥Xset :=
      {y : ↥Xset | dist y.val x < 1 / ((k : ℝ) + 1)} ∩
      (⋂ i ∈ I, {y : ↥Xset | g y.val (D i) < 1 / ((k : ℝ) + 1)}) ∩
      {y : ↥Xset | J y.val < α + 1 / ((k : ℝ) + 1)}
    have hU_open : IsOpen U := by
      refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
      · exact isOpen_lt (continuous_subtypeVal.dist continuous_const) continuous_const
      · refine isOpen_biInter_finset fun i _ ↦ ?_
        exact isOpen_lt
          (continuousOn_iff_continuous_domRestrict.mp (hg_cont (D i))) continuous_const
      · exact isOpen_lt (continuousOn_iff_continuous_domRestrict.mp hJ_cont) continuous_const
    have hxU : (⟨x, hxX⟩ : ↥Xset) ∈ U := by
      refine ⟨⟨by simpa using hε, mem_iInter₂.mpr fun i hi ↦ ?_⟩, ?_⟩
      · exact (hgx i hi).trans_lt hε
      · exact hJx.trans_lt (lt_add_of_pos_right α hε)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open ⟨x, hxX⟩ hxU
    obtain ⟨q, hqQ, hq_ball⟩ := Metric.mem_closure_iff.mp (hQ_dense hxX) δ hδ_pos
    have hq_dist : dist (⟨q, hQX hqQ⟩ : ↥Xset) ⟨x, hxX⟩ < δ := by
      change dist q x < δ
      rwa [dist_comm]
    have hq_mem : (⟨q, hQX hqQ⟩ : ↥Xset) ∈ U := hball hq_dist
    refine ⟨q, hqQ, ?_, ?_, hq_mem.2⟩
    · exact (Metric.infDist_le_dist_of_mem hxC).trans_lt hq_mem.1.1
    · intro i hi
      exact mem_iInter₂.mp hq_mem.1.2 i hi
  · rintro ⟨hC_ne, happrox⟩
    have hex : ∀ k : ℕ, ∃ q ∈ Q, ∃ c ∈ C,
        dist q c < 1 / ((k : ℝ) + 1) ∧
          (∀ i ∈ I, g q (D i) < 1 / ((k : ℝ) + 1)) ∧
          J q < α + 1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨q, hqQ, hinf, hgq, hJq⟩ := happrox k
      obtain ⟨c, hcC, hdc⟩ := (Metric.infDist_lt_iff hC_ne).mp hinf
      exact ⟨q, hqQ, c, hcC, hdc, hgq, hJq⟩
    choose q hqQ c hcC hdist hgq hJq using hex
    obtain ⟨x, hxC, φ, hφ_mono, hφ_lim⟩ := hC_compact.tendsto_subseq hcC
    have hq_lim : Tendsto (fun n ↦ q (φ n)) atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        ((Metric.tendsto_nhds.mp hφ_lim) (ε / 2) (half_pos hε))
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
      refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : dist (c (φ n)) x < ε / 2 := hN₁ n (le_of_max_le_left hn)
      have h2 : dist (q (φ n)) (c (φ n)) < ε / 2 := by
        refine (hdist (φ n)).trans_le ?_
        have hle : N₂ ≤ φ n := (le_of_max_le_right hn).trans (hφ_mono.id_le n)
        have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) := by gcongr
        exact hinv.trans hN₂.le
      exact (dist_triangle (q (φ n)) (c (φ n)) x).trans_lt
        ((add_lt_add h2 h1).trans_eq (add_halves ε))
    have hxX : x ∈ Xset := hC_sub hxC
    have hq_within : Tendsto (fun n ↦ q (φ n)) atTop (𝓝[Xset] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hq_lim, Eventually.of_forall fun n ↦ hQX (hqQ (φ n))⟩
    have hzero : Tendsto (fun n : ℕ ↦ (1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    refine ⟨x, hxC, fun i hi ↦ ?_, ?_⟩
    · have hcont := ((hg_cont (D i)) x hxX).tendsto.comp hq_within
      exact le_of_tendsto_of_tendsto' hcont hzero fun n ↦ (hgq (φ n) i hi).le
    · have hcontJ := (hJ_cont x hxX).tendsto.comp hq_within
      have hlim_rhs : Tendsto (fun n : ℕ ↦ α + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (α + 0)) :=
        tendsto_const_nhds.add hzero
      rw [add_zero] at hlim_rhs
      exact le_of_tendsto_of_tendsto' hcontJ hlim_rhs fun n ↦ (hJq (φ n)).le

end CompactExists

section ConvexMeasurability

variable {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace Ξ]

private lemma measurableSet_exists_on_compact {Xset : Set X}
    {J : X → ℝ} (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) (hg_meas : ∀ x ∈ Xset, Measurable (g x))
    {C : Set X} (hC_sub : C ⊆ Xset) (hC_compact : IsCompact C)
    {m : ℕ} (I : Finset (Fin m)) (α : ℝ) :
    MeasurableSet {D : Fin m → Ξ | ∃ x ∈ C, (∀ i ∈ I, g x (D i) ≤ 0) ∧ J x ≤ α} := by
  obtain ⟨Qs, hQs_count, hQs_dense⟩ := TopologicalSpace.exists_countable_dense ↥Xset
  let Q : Set X := Subtype.val '' Qs
  have hQ_count : Q.Countable := hQs_count.image Subtype.val
  have hQX : Q ⊆ Xset := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩
    exact hx
  have hQ_dense : Xset ⊆ closure Q := fun x hx ↦ by
    have hmem : (⟨x, hx⟩ : ↥Xset) ∈ closure Qs := hQs_dense ⟨x, hx⟩
    rw [Metric.mem_closure_iff] at hmem ⊢
    intro ε hε
    obtain ⟨⟨q, hqX⟩, hqQs, hdist⟩ := hmem ε hε
    exact ⟨q, ⟨⟨q, hqX⟩, hqQs, rfl⟩, hdist⟩
  have : Countable Q := hQ_count.to_subtype
  have hset_eq : {D : Fin m → Ξ | ∃ x ∈ C, (∀ i ∈ I, g x (D i) ≤ 0) ∧ J x ≤ α} =
      {_D : Fin m → Ξ | C.Nonempty} ∩ ⋂ k : ℕ, ⋃ q : Q,
        {D : Fin m → Ξ | Metric.infDist q.val C < 1 / ((k : ℝ) + 1) ∧
          (∀ i ∈ I, g q.val (D i) < 1 / ((k : ℝ) + 1)) ∧
          J q.val < α + 1 / ((k : ℝ) + 1)} := by
    ext D
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion, Subtype.exists, exists_prop]
    exact exists_on_compact_iff_countable hJ_cont hg_cont hQX hQ_dense hC_sub hC_compact I D α
  rw [hset_eq]
  refine (MeasurableSet.const C.Nonempty).inter (MeasurableSet.iInter fun k ↦
    MeasurableSet.iUnion fun q ↦ ?_)
  simp only [Set.ofPred_and]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ (MeasurableSet.const _))
  have hbi : {D : Fin m → Ξ | ∀ i ∈ I, g q.val (D i) < 1 / ((k : ℝ) + 1)} =
      ⋂ i ∈ I, {D : Fin m → Ξ | g q.val (D i) < 1 / ((k : ℝ) + 1)} := by
    ext D
    simp
  rw [hbi]
  refine MeasurableSet.biInter I.countable_toSet fun i _ ↦ ?_
  exact measurableSet_lt ((hg_meas q.val (hQX q.property)).comp
      (measurable_pi_apply i)) measurable_const

end ConvexMeasurability

section BallUniqueMin

private lemma exists_unique_minimizer_on_ball_iff {X Ξ : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {Xset : Set X} (hX_convex : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) {J : X → ℝ} (hJ_convex : ConvexOn ℝ Xset J)
    (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset) {S₀ : Set X} (hS₀ : IsClosed S₀)
    {Q₀ : Set X} (hQ₀_dense : Dense Q₀) {m : ℕ} (I : Finset (Fin m)) (D : Fin m → Ξ) (N₀ : ℕ) :
    (∃ x ∈ S₀ ∩ Metric.closedBall (0 : X) (N₀ : ℝ),
        IsScenarioUniqueMinimizer Xset J g D I x) ↔
      ∀ m_rad : ℕ, ∃ q ∈ Q₀, ∃ α : ℚ,
        (∃ x ∈ Xset ∩ (S₀ ∩ Metric.closedBall (0 : X) (N₀ : ℝ) ∩
            Metric.closedBall q (1 / (2 * ((m_rad : ℝ) + 1)))),
          (∀ i ∈ I, g x (D i) ≤ 0) ∧ J x ≤ (α : ℝ)) ∧
        ¬ (∃ y ∈ (Xset ∩ Metric.closedBall (0 : X) ((N₀ : ℝ) + 1)) \
            Metric.ball q (1 / ((m_rad : ℝ) + 1)),
          (∀ i ∈ I, g y (D i) ≤ 0) ∧ J y ≤ (α : ℝ)) := by
  let K₀ : Set X := Xset ∩ (S₀ ∩ Metric.closedBall (0 : X) (N₀ : ℝ))
  let K : Set X := Xset ∩ Metric.closedBall (0 : X) ((N₀ : ℝ) + 1)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : X) ((N₀ : ℝ) + 1)).inter_left hX_closed
  have hK₀_compact : IsCompact K₀ :=
    ((isCompact_closedBall (0 : X) (N₀ : ℝ)).inter_left hS₀).inter_left hX_closed
  have hF_closed : IsClosed (scenarioFeasibleSet Xset g D I) :=
    isClosed_scenarioFeasibleSet hX_closed hg_cont D I
  constructor
  · rintro ⟨x, ⟨hxS₀, hx_ball⟩, hx_min⟩ m_rad
    let r₁ : ℝ := 1 / (2 * ((m_rad : ℝ) + 1))
    let r₂ : ℝ := 1 / ((m_rad : ℝ) + 1)
    have hr₁_pos : 0 < r₁ := by positivity
    have hr₂_pos : 0 < r₂ := by positivity
    have hr₂_gt : r₁ < r₂ := by
      dsimp only [r₁, r₂]
      exact one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (m_rad : ℝ) + 1) (by linarith)
    obtain ⟨q, hqQ₀, hq_ball⟩ := Metric.mem_closure_iff.mp (hQ₀_dense x) r₁ hr₁_pos
    have hxq : dist x q ≤ r₁ := hq_ball.le
    have hx_sub :
        x ∈ Xset ∩ (S₀ ∩ Metric.closedBall (0 : X) (N₀ : ℝ) ∩ Metric.closedBall q r₁) :=
      ⟨hx_min.1.1, ⟨⟨hxS₀, hx_ball⟩, hxq⟩⟩
    let C_out : Set X := (K \ Metric.ball q r₂) ∩ scenarioFeasibleSet Xset g D I
    have hC_out_compact : IsCompact C_out :=
      (hK_compact.diff Metric.isOpen_ball).inter_right hF_closed
    rcases C_out.eq_empty_or_nonempty with h_empty | h_ne
    · obtain ⟨α, hα₁, _⟩ := exists_rat_btwn (lt_add_one (J x))
      refine ⟨q, hqQ₀, α, ⟨x, hx_sub, hx_min.1.2, hα₁.le⟩, ?_⟩
      rintro ⟨y, hy_mem, hgy, _⟩
      have hy_C : y ∈ C_out := ⟨hy_mem, ⟨hy_mem.1.1, hgy⟩⟩
      rw [h_empty] at hy_C
      exact hy_C
    · obtain ⟨y_min, hy_min_mem, hy_min_opt⟩ :=
        hC_out_compact.exists_isMinOn h_ne (hJ_cont.mono fun z hz ↦ hz.1.1.1)
      have hy_ne : y_min ≠ x := by
        intro heq
        have hnot : y_min ∉ Metric.ball q r₂ := hy_min_mem.1.2
        apply hnot
        rw [heq, Metric.mem_ball]
        exact hxq.trans_lt hr₂_gt
      have hJ_lt : J x < J y_min := hx_min.2 y_min hy_min_mem.2 hy_ne
      obtain ⟨α, hα₁, hα₂⟩ := exists_rat_btwn hJ_lt
      refine ⟨q, hqQ₀, α, ⟨x, hx_sub, hx_min.1.2, hα₁.le⟩, ?_⟩
      rintro ⟨y, hy_mem, hgy, hJy⟩
      have hy_C : y ∈ C_out := ⟨hy_mem, ⟨hy_mem.1.1, hgy⟩⟩
      have hle : J y_min ≤ J y := hy_min_opt hy_C
      linarith
  · intro happrox
    let F_K₀ : Set X := K₀ ∩ scenarioFeasibleSet Xset g D I
    have hF_K₀_compact : IsCompact F_K₀ := hK₀_compact.inter_right hF_closed
    have hstep : ∀ m_rad : ℕ, ∃ q ∈ Q₀, ∃ α : ℚ,
        ∃ x ∈ F_K₀, dist x q ≤ 1 / (2 * ((m_rad : ℝ) + 1)) ∧ J x ≤ (α : ℝ) ∧
          ∀ y ∈ (K \ Metric.ball q (1 / ((m_rad : ℝ) + 1))) ∩ scenarioFeasibleSet Xset g D I,
            (α : ℝ) < J y := fun m_rad ↦ by
      obtain ⟨q, hqQ₀, α, ⟨x, hx_mem, hgx, hJx⟩, hno⟩ := happrox m_rad
      refine ⟨q, hqQ₀, α, x, ⟨⟨hx_mem.1, hx_mem.2.1⟩, ⟨hx_mem.1, hgx⟩⟩, hx_mem.2.2, hJx, ?_⟩
      intro y hy
      by_contra hle
      push Not at hle
      exact hno ⟨y, hy.1, hy.2.2, hle⟩
    choose q _ α hα_spec using hstep
    let x_seq : ℕ → X := fun n ↦ (hα_spec n).choose
    have hx_seq_mem : ∀ n, x_seq n ∈ F_K₀ := fun n ↦ (hα_spec n).choose_spec.1
    have hx_seq_dist : ∀ n, dist (x_seq n) (q n) ≤ 1 / (2 * ((n : ℝ) + 1)) := fun n ↦
      (hα_spec n).choose_spec.2.1
    have hx_seq_cost : ∀ n, J (x_seq n) ≤ (α n : ℝ) := fun n ↦
      (hα_spec n).choose_spec.2.2.1
    have h_out_lt : ∀ n, ∀ y ∈ (K \ Metric.ball (q n) (1 / ((n : ℝ) + 1))) ∩
        scenarioFeasibleSet Xset g D I, (α n : ℝ) < J y := fun n ↦
      (hα_spec n).choose_spec.2.2.2
    obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hφ_lim⟩ := hF_K₀_compact.tendsto_subseq hx_seq_mem
    have hxStar_X : xStar ∈ Xset := hxStar_mem.1.1
    have hxStar_S₀ : xStar ∈ S₀ := hxStar_mem.1.2.1
    have hxStar_ball : xStar ∈ Metric.closedBall (0 : X) (N₀ : ℝ) := hxStar_mem.1.2.2
    have hxStar_feas : xStar ∈ scenarioFeasibleSet Xset g D I := hxStar_mem.2
    have hφ_within : Tendsto (fun n ↦ x_seq (φ n)) atTop (𝓝[Xset] xStar) :=
      tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall fun n ↦ (hx_seq_mem (φ n)).1.1⟩
    have h_sep : ∀ {y : X}, y ≠ xStar → ∃ N_y : ℕ, ∀ n ≥ N_y,
        y ∉ Metric.ball (q (φ n)) (1 / ((φ n : ℝ) + 1)) := fun {y} hne ↦ by
      have hd : 0 < dist y xStar := dist_pos.mpr hne
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        ((Metric.tendsto_nhds.mp hφ_lim) (dist y xStar / 4) (by linarith))
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (show (0 : ℝ) < dist y xStar / 4 by linarith)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : dist (x_seq (φ n)) xStar < dist y xStar / 4 := hN₁ n (le_of_max_le_left hn)
      have hleN : N₂ ≤ φ n := (le_of_max_le_right hn).trans (hφ_mono.id_le n)
      have hinv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) := by gcongr
      have h2 : 1 / ((φ n : ℝ) + 1) < dist y xStar / 4 := hinv.trans_lt hN₂
      have h3 : dist (x_seq (φ n)) (q (φ n)) ≤ 1 / (2 * ((φ n : ℝ) + 1)) := hx_seq_dist (φ n)
      have h4 : 1 / (2 * ((φ n : ℝ) + 1)) ≤ 1 / ((φ n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hdist_xq : dist xStar (q (φ n)) < dist y xStar / 2 :=
        (dist_triangle_left xStar (q (φ n)) (x_seq (φ n))).trans_lt (by linarith)
      have hdist_yq : 1 / ((φ n : ℝ) + 1) ≤ dist y (q (φ n)) := by
        have htri : dist y xStar ≤ dist y (q (φ n)) + dist (q (φ n)) xStar := dist_triangle _ _ _
        rw [dist_comm (q (φ n)) xStar] at htri
        linarith
      simpa [Metric.mem_ball] using hdist_yq
    have hxStar_min_K : ∀ y ∈ K ∩ scenarioFeasibleSet Xset g D I, J xStar ≤ J y := by
      intro y hy
      rcases eq_or_ne y xStar with rfl | hne
      · exact le_rfl
      · obtain ⟨N_y, hNy⟩ := h_sep hne
        have hcontJ := (hJ_cont xStar hxStar_X).tendsto.comp hφ_within
        refine le_of_tendsto hcontJ (Filter.eventually_atTop.mpr ⟨N_y, fun n hn ↦ ?_⟩)
        exact ((hx_seq_cost (φ n)).trans_lt
          (h_out_lt (φ n) y ⟨⟨hy.1, hNy n hn⟩, hy.2⟩)).le
    have hxStar_strict_K :
        ∀ y ∈ K ∩ scenarioFeasibleSet Xset g D I, y ≠ xStar → J xStar < J y := by
      intro y hy hne
      obtain ⟨N_y, hNy⟩ := h_sep hne
      have hxN_in_K : x_seq (φ N_y) ∈ K ∩ scenarioFeasibleSet Xset g D I := by
        have hxN := hx_seq_mem (φ N_y)
        have hball : x_seq (φ N_y) ∈ Metric.closedBall (0 : X) ((N₀ : ℝ) + 1) :=
          Metric.closedBall_subset_closedBall (by linarith) hxN.1.2.2
        exact ⟨⟨hxN.1.1, hball⟩, hxN.2⟩
      have h1 : J xStar ≤ J (x_seq (φ N_y)) := hxStar_min_K _ hxN_in_K
      have h2 : J (x_seq (φ N_y)) < J y :=
        (hx_seq_cost (φ N_y)).trans_lt (h_out_lt (φ N_y) y ⟨⟨hy.1, hNy N_y le_rfl⟩, hy.2⟩)
      exact h1.trans_lt h2
    refine ⟨xStar, ⟨hxStar_S₀, hxStar_ball⟩, hxStar_feas, fun y hy hne ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hF_convex : Convex ℝ (scenarioFeasibleSet Xset g D I) :=
      convex_scenarioFeasibleSet hX_convex hg_convex D I
    have hJ_F : ConvexOn ℝ (scenarioFeasibleSet Xset g D I) J :=
      hJ_convex.subset (fun _ hz ↦ hz.1) hF_convex
    have hxStar_norm : ‖xStar‖ ≤ (N₀ : ℝ) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hxStar_ball
    obtain ⟨z, ⟨hzF, hz_ball⟩, hz_ne, hJz⟩ :=
      convex_sub_ball_of_lt_cost hF_convex hJ_F hxStar_feas hxStar_norm hy hne hle
    exact (hxStar_strict_K z ⟨⟨hzF.1, hz_ball⟩, hzF⟩ hz_ne).not_ge hJz

end BallUniqueMin

section ConvexMeasurability

variable {X Ξ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace Ξ]

/-- **Measurability of unique-minimizer existence on any closed set**: for any convex closed set
`Xset`, convex continuous `J` and `g · δ` on `Xset`, pointwise measurable `g x`, and closed
`S₀ : Set X`, the event `{D | ∃ x ∈ S₀, IsScenarioUniqueMinimizer Xset J g D I x}` is measurable.
-/
theorem measurableSet_exists_isScenarioUniqueMinimizer_of_isClosed {Xset : Set X}
    (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset) {J : X → ℝ}
    (hJ_convex : ConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset)
    (hg_meas : ∀ x ∈ Xset, Measurable (g x)) {S₀ : Set X} (hS₀ : IsClosed S₀)
    {m : ℕ} (I : Finset (Fin m)) :
    MeasurableSet {D : Fin m → Ξ | ∃ x ∈ S₀, IsScenarioUniqueMinimizer Xset J g D I x} := by
  obtain ⟨Q₀, hQ₀_count, hQ₀_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable Q₀ := hQ₀_count.to_subtype
  have hunion : {D : Fin m → Ξ | ∃ x ∈ S₀, IsScenarioUniqueMinimizer Xset J g D I x} =
      ⋃ N₀ : ℕ, {D : Fin m → Ξ | ∃ x ∈ S₀ ∩ Metric.closedBall (0 : X) (N₀ : ℝ),
        IsScenarioUniqueMinimizer Xset J g D I x} := by
    ext D
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, hxS, hx_min⟩
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖x‖
      exact ⟨N₀, x, ⟨hxS, hN₀⟩, hx_min⟩
    · rintro ⟨_, x, ⟨hxS, _⟩, hx_min⟩
      exact ⟨x, hxS, hx_min⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun N₀ ↦ ?_
  have hN_eq : {D : Fin m → Ξ | ∃ x ∈ S₀ ∩ Metric.closedBall (0 : X) (N₀ : ℝ),
        IsScenarioUniqueMinimizer Xset J g D I x} =
      ⋂ m_rad : ℕ, ⋃ q : Q₀, ⋃ α : ℚ,
        {D : Fin m → Ξ | ∃ x ∈ Xset ∩ (S₀ ∩ Metric.closedBall (0 : X) (N₀ : ℝ) ∩
            Metric.closedBall q.val (1 / (2 * ((m_rad : ℝ) + 1)))),
          (∀ i ∈ I, g x (D i) ≤ 0) ∧ J x ≤ (α : ℝ)} ∩
        ({D : Fin m → Ξ | ∃ y ∈ (Xset ∩ Metric.closedBall (0 : X) ((N₀ : ℝ) + 1)) \
            Metric.ball q.val (1 / ((m_rad : ℝ) + 1)),
          (∀ i ∈ I, g y (D i) ≤ 0) ∧ J y ≤ (α : ℝ)})ᶜ := by
    ext D
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, mem_compl_iff,
      Subtype.exists, exists_prop]
    have hiff := exists_unique_minimizer_on_ball_iff hX_convex hX_closed hJ_convex hJ_cont hg_convex
      hg_cont hS₀ hQ₀_dense I D N₀
    simpa only [mem_inter_iff] using hiff
  rw [hN_eq]
  refine MeasurableSet.iInter fun m_rad ↦ MeasurableSet.iUnion fun q ↦
    MeasurableSet.iUnion fun α ↦ MeasurableSet.inter ?_ (MeasurableSet.compl ?_)
  · refine measurableSet_exists_on_compact hJ_cont hg_cont hg_meas
      Set.inter_subset_left ?_ I (α : ℝ)
    exact (((isCompact_closedBall (0 : X) (N₀ : ℝ)).inter_left hS₀).inter_right
      Metric.isClosed_closedBall).inter_left hX_closed
  · refine measurableSet_exists_on_compact hJ_cont hg_cont hg_meas
      (Set.sdiff_subset.trans Set.inter_subset_left) ?_ I (α : ℝ)
    exact ((isCompact_closedBall (0 : X) ((N₀ : ℝ) + 1)).inter_left hX_closed).diff
      Metric.isOpen_ball

section BorelMaps

variable [MeasurableSpace X] [BorelSpace X]

/-- **Borel measurability of `scenarioSolution`**: under convexity, continuity on closed `Xset`,
and `g x` measurability for `x ∈ Xset`, the map `D ↦ scenarioSolution Xset J g D I` is Borel
measurable for every `I : Finset (Fin m)`. -/
theorem measurable_scenarioSolution_of_convex {Xset : Set X} (hX_convex : Convex ℝ Xset)
    (hX_closed : IsClosed Xset) {J : X → ℝ} (hJ_convex : ConvexOn ℝ Xset J)
    (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset)
    (hg_meas : ∀ x ∈ Xset, Measurable (g x)) {m : ℕ} (I : Finset (Fin m)) :
    Measurable fun D : Fin m → Ξ ↦ scenarioSolution Xset J g D I := by
  obtain ⟨Q₀, hQ₀_count, hQ₀_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable Q₀ := hQ₀_count.to_subtype
  have hU_all : MeasurableSet {D : Fin m → Ξ |
      ∃ x, IsScenarioUniqueMinimizer Xset J g D I x} := by
    simpa using measurableSet_exists_isScenarioUniqueMinimizer_of_isClosed hX_convex hX_closed
      hJ_convex hJ_cont hg_convex hg_cont hg_meas isClosed_univ I
  rw [‹BorelSpace X›.measurable_eq]
  refine measurable_generateFrom fun U hU ↦ ?_
  have hU_open : IsOpen U := hU
  have hpre : (fun D : Fin m → Ξ ↦ scenarioSolution Xset J g D I) ⁻¹' U =
      (⋃ q : Q₀, ⋃ r : ℕ, ⋃ (_ : Metric.closedBall q.val (1 / ((r : ℝ) + 1)) ⊆ U),
        {D : Fin m → Ξ | ∃ x ∈ Metric.closedBall q.val (1 / ((r : ℝ) + 1)),
          IsScenarioUniqueMinimizer Xset J g D I x}) ∪
      ({D : Fin m → Ξ | ¬ ∃ x, IsScenarioUniqueMinimizer Xset J g D I x} ∩
        {_D : Fin m → Ξ | Classical.arbitrary X ∈ U}) := by
    ext D
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion, mem_ofPred_eq,
      Subtype.exists, exists_prop]
    constructor
    · intro hDU
      by_cases hex : ∃ x, IsScenarioUniqueMinimizer Xset J g D I x
      · refine Or.inl ?_
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open _ hDU
        obtain ⟨s, _⟩ := exists_nat_one_div_lt (half_pos hε)
        have hs_pos : (0 : ℝ) < 1 / ((s : ℝ) + 1) := by positivity
        obtain ⟨q, hqQ₀, hq_ball⟩ :=
          Metric.mem_closure_iff.mp (hQ₀_dense (scenarioSolution Xset J g D I)) _ hs_pos
        refine ⟨q, hqQ₀, s, fun y hy ↦ hball ?_, scenarioSolution Xset J g D I, ?_,
          scenarioSolution_spec hex⟩
        · have h1 : dist y q ≤ 1 / ((s : ℝ) + 1) := hy
          have h2 : dist q (scenarioSolution Xset J g D I) < 1 / ((s : ℝ) + 1) := by
            rwa [dist_comm]
          exact (dist_triangle y q _).trans_lt (by linarith)
        · exact hq_ball.le
      · refine Or.inr ⟨hex, ?_⟩
        have hdef : scenarioSolution Xset J g D I = Classical.arbitrary X := by
          rw [scenarioSolution_def]
          split_ifs
          rfl
        rwa [← hdef]
    · rintro (⟨q, _, r, hsub, x, hx_ball, hx_min⟩ | ⟨hno, h_arb⟩)
      · rw [scenarioSolution_eq_of_isScenarioUniqueMinimizer hx_min]
        exact hsub hx_ball
      · have hdef : scenarioSolution Xset J g D I = Classical.arbitrary X := by
          rw [scenarioSolution_def]
          split_ifs
          rfl
        rwa [hdef]
  rw [hpre]
  refine MeasurableSet.union (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun r ↦
    MeasurableSet.iUnion fun _ ↦ ?_) (hU_all.compl.inter (MeasurableSet.const _))
  exact measurableSet_exists_isScenarioUniqueMinimizer_of_isClosed hX_convex hX_closed hJ_convex
    hJ_cont hg_convex hg_cont hg_meas Metric.isClosed_closedBall I

/-- **Borel measurability of the active-support event**: under convexity, continuity on closed
`Xset`, and `g x` measurability for `x ∈ Xset`, the event that a `k`-sample has a unique
minimizer and every constraint is a support constraint is measurable. -/
theorem measurableSet_supportConstraints_eq_univ_of_convex {Xset : Set X}
    (hX_convex : Convex ℝ Xset) (hX_closed : IsClosed Xset) {J : X → ℝ}
    (hJ_convex : ConvexOn ℝ Xset J) (hJ_cont : ContinuousOn J Xset) {g : X → Ξ → ℝ}
    (hg_convex : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (hg_cont : ∀ δ, ContinuousOn (fun x ↦ g x δ) Xset)
    (hg_meas : ∀ x ∈ Xset, Measurable (g x)) (k : ℕ) :
    MeasurableSet {D' : Fin k → Ξ |
      (∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x) ∧
        supportConstraints Xset J g D' = Finset.univ} := by
  obtain ⟨Q₀, hQ₀_count, hQ₀_dense⟩ := TopologicalSpace.exists_countable_dense X
  have : Countable Q₀ := hQ₀_count.to_subtype
  let xSol : (Fin k → Ξ) → X := fun D' ↦ scenarioSolution Xset J g D' Finset.univ
  have hxSol_meas : Measurable xSol :=
    measurable_scenarioSolution_of_convex hX_convex hX_closed hJ_convex hJ_cont hg_convex hg_cont
      hg_meas Finset.univ
  have hj_meas : Measurable (fun D' : Fin k → Ξ ↦ jRestr Xset J (xSol D')) :=
    (measurable_jRestr hX_closed hJ_cont).comp hxSol_meas
  have hU_all : MeasurableSet {D' : Fin k → Ξ |
      ∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x} := by
    simpa using measurableSet_exists_isScenarioUniqueMinimizer_of_isClosed hX_convex hX_closed
      hJ_convex hJ_cont hg_convex hg_cont hg_meas isClosed_univ Finset.univ
  let T_alt : Fin k → Set (Fin k → Ξ) := fun i ↦
    ⋃ N₀ : ℕ, {D' : Fin k → Ξ | ‖xSol D'‖ ≤ (N₀ : ℝ)} ∩
      ⋃ p : ℕ, ⋃ q : Q₀,
        {D' : Fin k → Ξ | dist (xSol D') q.val < 1 / (2 * ((p : ℝ) + 1))} ∩
        ⋂ s : ℕ, ⋃ α : ℚ,
          {D' : Fin k → Ξ | jRestr Xset J (xSol D') ≤ (α : ℝ) ∧
            (α : ℝ) < jRestr Xset J (xSol D') + 1 / ((s : ℝ) + 1)} ∩
          {D' : Fin k → Ξ |
            ∃ y ∈ (Xset ∩ Metric.closedBall (0 : X) ((N₀ : ℝ) + 1)) \
                Metric.ball q.val (1 / ((p : ℝ) + 1)),
              (∀ j ∈ Finset.univ.erase i, g y (D' j) ≤ 0) ∧ J y ≤ (α : ℝ)}
  have hT_meas : ∀ i : Fin k, MeasurableSet (T_alt i) := fun i ↦ by
    refine MeasurableSet.iUnion fun N₀ ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_le (continuous_norm.measurable.comp hxSol_meas) measurable_const
    · refine MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦ MeasurableSet.inter ?_ ?_
      · exact measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp hxSol_meas)
          measurable_const
      · refine MeasurableSet.iInter fun s ↦ MeasurableSet.iUnion fun α ↦ MeasurableSet.inter ?_ ?_
        · exact (measurableSet_le hj_meas measurable_const).inter
            (measurableSet_lt measurable_const (hj_meas.add measurable_const))
        · refine measurableSet_exists_on_compact hJ_cont hg_cont hg_meas
            (Set.sdiff_subset.trans Set.inter_subset_left) ?_ (Finset.univ.erase i) (α : ℝ)
          exact ((isCompact_closedBall (0 : X) ((N₀ : ℝ) + 1)).inter_left hX_closed).diff
            Metric.isOpen_ball
  have hset_eq : {D' : Fin k → Ξ |
      (∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x) ∧
        supportConstraints Xset J g D' = Finset.univ} =
      {D' : Fin k → Ξ | ∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x} ∩
        ⋂ i : Fin k, T_alt i := by
    ext D'
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun hex ↦ ?_
    have hx_spec := scenarioSolution_spec hex
    have hx_X : xSol D' ∈ Xset := hx_spec.1.1
    rw [Finset.eq_univ_iff_forall]
    refine forall_congr' fun i ↦ ?_
    rw [mem_supportConstraints_iff]
    have hneg : ¬ IsScenarioUniqueMinimizer Xset J g D' (Finset.univ.erase i) (xSol D') ↔
        ∃ y ∈ scenarioFeasibleSet Xset g D' (Finset.univ.erase i),
          y ≠ xSol D' ∧ J y ≤ J (xSol D') := by
      have hx_er : xSol D' ∈ scenarioFeasibleSet Xset g D' (Finset.univ.erase i) :=
        scenarioFeasibleSet_antitone (Finset.erase_subset i Finset.univ) hx_spec.1
      simp only [isScenarioUniqueMinimizer_iff, hx_er, true_and, not_forall, not_lt]
      exact exists_congr fun y ↦ ⟨fun ⟨hy, hne, hle⟩ ↦ ⟨hy, hne, hle⟩,
        fun ⟨hy, hne, hle⟩ ↦ ⟨hy, hne, hle⟩⟩
    rw [hneg]
    simp only [T_alt, mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq, Subtype.exists,
      exists_prop, jRestr_eq_of_mem hx_X]
    constructor
    · rintro ⟨y, hyF, hy_ne, hJy⟩
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖xSol D'‖
      have hF_er : Convex ℝ (scenarioFeasibleSet Xset g D' (Finset.univ.erase i)) :=
        convex_scenarioFeasibleSet hX_convex hg_convex D' (Finset.univ.erase i)
      have hJ_F : ConvexOn ℝ (scenarioFeasibleSet Xset g D' (Finset.univ.erase i)) J :=
        hJ_convex.subset (fun _ hz ↦ hz.1) hF_er
      have hx_er : xSol D' ∈ scenarioFeasibleSet Xset g D' (Finset.univ.erase i) :=
        scenarioFeasibleSet_antitone (Finset.erase_subset i Finset.univ) hx_spec.1
      obtain ⟨z, ⟨hzF, hz_ball⟩, hz_ne, hJz⟩ :=
        convex_sub_ball_of_lt_cost hF_er hJ_F hx_er hN₀ hyF hy_ne hJy
      obtain ⟨p, hp⟩ := exists_nat_one_div_lt (show (0 : ℝ) < dist z (xSol D') / 4 by
        exact div_pos (dist_pos.mpr hz_ne) (by norm_num))
      have hr_pos : (0 : ℝ) < 1 / (2 * ((p : ℝ) + 1)) := by positivity
      obtain ⟨q, hqQ₀, hq_ball⟩ :=
        Metric.mem_closure_iff.mp (hQ₀_dense (xSol D')) _ hr_pos
      have hxq : dist (xSol D') q < 1 / (2 * ((p : ℝ) + 1)) := hq_ball
      have hzq : z ∉ Metric.ball q (1 / ((p : ℝ) + 1)) := by
        rw [Metric.mem_ball, not_lt]
        have htri : dist z (xSol D') ≤ dist z q + dist q (xSol D') := dist_triangle _ _ _
        rw [dist_comm q (xSol D')] at htri
        have hhalf : 1 / (2 * ((p : ℝ) + 1)) ≤ 1 / ((p : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      refine ⟨N₀, hN₀, p, q, hqQ₀, hxq, fun s ↦ ?_⟩
      obtain ⟨α, hα₁, hα₂⟩ := exists_rat_btwn
        (lt_add_of_pos_right (J (xSol D')) (show (0 : ℝ) < 1 / ((s : ℝ) + 1) by positivity))
      exact ⟨α, ⟨hα₁.le, hα₂⟩, z, ⟨⟨hzF.1, hz_ball⟩, hzq⟩, hzF.2, hJz.trans hα₁.le⟩
    · rintro ⟨N₀, _, p, q, _, hxq, hs⟩
      let C : Set X :=
        ((Xset ∩ Metric.closedBall (0 : X) ((N₀ : ℝ) + 1)) \ Metric.ball q (1 / ((p : ℝ) + 1))) ∩
          scenarioFeasibleSet Xset g D' (Finset.univ.erase i)
      have hC_compact : IsCompact C :=
        (((isCompact_closedBall (0 : X) ((N₀ : ℝ) + 1)).inter_left hX_closed).diff
          Metric.isOpen_ball).inter_right (isClosed_scenarioFeasibleSet hX_closed hg_cont D' _)
      choose α hα_bnd hex_y using hs
      choose y hy_mem hgy hJy using hex_y
      have hy_C : ∀ s : ℕ, y s ∈ C := fun s ↦ ⟨hy_mem s, ⟨(hy_mem s).1.1, hgy s⟩⟩
      obtain ⟨yStar, hyStar_C, φ, hφ_mono, hφ_lim⟩ := hC_compact.tendsto_subseq hy_C
      have hyStar_F : yStar ∈ scenarioFeasibleSet Xset g D' (Finset.univ.erase i) := hyStar_C.2
      have hyStar_ne : yStar ≠ xSol D' := by
        intro heq
        have hnot : yStar ∉ Metric.ball q (1 / ((p : ℝ) + 1)) := hyStar_C.1.2
        apply hnot
        rw [heq, Metric.mem_ball]
        have hhalf : (1 : ℝ) / (2 * ((p : ℝ) + 1)) ≤ 1 / ((p : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact hxq.trans_le hhalf
      have hφ_within : Tendsto (fun n ↦ y (φ n)) atTop (𝓝[Xset] yStar) :=
        tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall fun n ↦ (hy_C (φ n)).2.1⟩
      have hcontJ := (hJ_cont yStar hyStar_F.1).tendsto.comp hφ_within
      have hzero : Tendsto (fun n : ℕ ↦ J (xSol D') + 1 / ((φ n : ℝ) + 1)) atTop
          (𝓝 (J (xSol D') + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
      rw [add_zero] at hzero
      have hJ_le : J yStar ≤ J (xSol D') :=
        le_of_tendsto_of_tendsto' hcontJ hzero fun n ↦ ((hJy (φ n)).trans (hα_bnd (φ n)).2.le)
      exact ⟨yStar, hyStar_F, hyStar_ne, hJ_le⟩
  rw [hset_eq]
  exact hU_all.inter (MeasurableSet.iInter hT_meas)

end BorelMaps

end ConvexMeasurability

end ChanceConstrained
