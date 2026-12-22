module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Metrizable.Uniformity

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Vaughan's Proper Metric Theorem

A metric space is **proper** (`ProperSpace`, also known as satisfying the Heine–Borel property) if
every closed metric ball is compact. Every proper metric space is complete, locally compact,
Hausdorff, σ-compact, and second countable, yet many familiar locally compact metrizable spaces—such
as bounded open intervals `(0, 1)` or proper open subsets of `ℝⁿ` under the restricted Euclidean
metric—fail to be proper or even complete in their ambient metric.

In 1937, H. E. Vaughan proved that *every* locally compact, Hausdorff, second-countable topological
space `E` admits a topologically compatible proper metric. Following Vaughan's classical
construction via the Alexandroff one-point compactification `OnePoint E`:

1. **Second countability and metrizability of `OnePoint E`**
   (`TopologicalSpace.secondCountableTopology_onePoint`,
   `TopologicalSpace.metrizableSpace_onePoint`, `TopologicalSpace.onePointMetricSpace`): when `E`
   is locally compact, Hausdorff, and second countable, a countable basis of open sets with compact
   closure yields a countable compact exhaustion of `E` and hence a countable basis for
   `OnePoint E`. Since `OnePoint E` is compact and normal Hausdorff, Urysohn's metrization theorem
   furnishes a compatible metric `d₀` on `OnePoint E`.
2. **Vaughan's infinity gauge and distance**
   (`TopologicalSpace.vaughanGauge`, `TopologicalSpace.vaughanDist`): fixing `d₀` on `OnePoint E`,
   every point `x : E` satisfies `(x : OnePoint E) ≠ ∞`, so `0 < d₀(x, ∞)`. Setting
   `vaughanGauge x = (d₀(x, ∞))⁻¹` gives a strictly positive continuous gauge tending to `+∞` along
   the cocompact filter of `E`, and `vaughanDist x y = d₀(x, y) + |vaughanGauge x - vaughanGauge y|`
   defines a metric on `E` generating the original topology
   (`TopologicalSpace.isOpen_iff_vaughanDist`).
3. **Vaughan's proper metric space and characterization**
   (`TopologicalSpace.vaughanMetricSpace`, `TopologicalSpace.vaughanMetricSpace_toTopologicalSpace`,
   `TopologicalSpace.properSpace_vaughanMetricSpace`, `TopologicalSpace.exists_proper_metricSpace`,
   `TopologicalSpace.exists_proper_metricSpace_iff`,
   `TopologicalSpace.exists_proper_metricSpace_iff_locallyCompact_sigmaCompact`): built via
   `MetricSpace.ofDistTopology`, `vaughanMetricSpace E` recovers the ambient topology `tE`
   definitionally (`rfl`), makes every closed ball compact (and hence complete), and yields exact
   necessary and sufficient topological conditions for the existence of a compatible proper metric.
4. **Domain-authentic witnesses and hypothesis sharpness**
   (`TopologicalSpace.properSpace_vaughanMetricSpace_real`,
   `TopologicalSpace.exists_proper_metricSpace_real`,
   `TopologicalSpace.not_properSpace_Ioo_zero_one`,
   `TopologicalSpace.properSpace_vaughanMetricSpace_Ioo_zero_one`,
   `TopologicalSpace.not_locallyCompactSpace_rat`,
   `TopologicalSpace.not_exists_proper_metricSpace_rat`,
   `TopologicalSpace.not_exists_proper_metricSpace_discrete_cantor`): positive instances on `ℝ` and
   on the non-proper open unit interval `Set.Ioo (0 : ℝ) 1`, paired with sharpness counterexamples
   on `ℚ` (where local compactness fails) and discrete `ℕ → Bool` (where second countability fails).

## Main declarations

- `TopologicalSpace.secondCountableTopology_onePoint`,
  `TopologicalSpace.metrizableSpace_onePoint`, `TopologicalSpace.onePointMetricSpace`,
  `TopologicalSpace.onePointMetricSpace_toTopologicalSpace`: second countability, Urysohn
  metrizability, and compatible metric structure on `OnePoint E`.
- `TopologicalSpace.vaughanGauge`, `TopologicalSpace.vaughanGauge_pos`,
  `TopologicalSpace.continuous_vaughanGauge`,
  `TopologicalSpace.tendsto_vaughanGauge_cocompact_atTop`: Vaughan's reciprocal distance-to-infinity
  gauge and its cocompact blow-up.
- `TopologicalSpace.vaughanDist`, `TopologicalSpace.vaughanDist_self`,
  `TopologicalSpace.vaughanDist_comm`, `TopologicalSpace.vaughanDist_triangle`,
  `TopologicalSpace.vaughanDist_eq_zero_iff`, `TopologicalSpace.isOpen_iff_vaughanDist`: Vaughan's
  distance, metric axioms, and topological compatibility.
- `TopologicalSpace.vaughanMetricSpace`, `TopologicalSpace.vaughanMetricSpace_toTopologicalSpace`,
  `TopologicalSpace.properSpace_vaughanMetricSpace`,
  `TopologicalSpace.completeSpace_vaughanMetricSpace`,
  `TopologicalSpace.exists_proper_metricSpace`, `TopologicalSpace.exists_proper_metricSpace_iff`,
  `TopologicalSpace.exists_proper_metricSpace_iff_of_metrizableSpace`,
  `TopologicalSpace.exists_proper_metricSpace_iff_locallyCompact_sigmaCompact`: Vaughan's proper
  `MetricSpace E` (with definitional topological equality) and full existence characterizations.
- `TopologicalSpace.properSpace_vaughanMetricSpace_real`,
  `TopologicalSpace.exists_proper_metricSpace_real`,
  `TopologicalSpace.not_properSpace_Ioo_zero_one`,
  `TopologicalSpace.properSpace_vaughanMetricSpace_Ioo_zero_one`,
  `TopologicalSpace.exists_proper_metricSpace_Ioo_zero_one`,
  `TopologicalSpace.not_locallyCompactSpace_rat`,
  `TopologicalSpace.not_exists_proper_metricSpace_rat`,
  `TopologicalSpace.not_exists_proper_metricSpace_discrete_cantor`: positive and sharpness
  witnesses.

## References

* Dietmar Ferger, *Epi-convergence in distribution of normal integrands with applications to
  sets of epsilon-optimal solutions*, arXiv:2507.16297 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric OnePoint Set Topology

namespace TopologicalSpace

/-! ### Second countability and metrizability of the one-point compactification -/

private lemma exists_countable_basis_isCompact_closure_of_t2 (E : Type*) [TopologicalSpace E]
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    ∃ B₀ : Set (Set E), B₀.Countable ∧ (∀ V ∈ B₀, IsCompact (closure V)) ∧
      IsTopologicalBasis B₀ := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := exists_countable_basis E
  refine ⟨{V ∈ B | IsCompact (closure V)}, hB_count.mono (sep_subset _ _), fun _ hV ↦ hV.2,
    isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hB_basis.isOpen hV.1) fun x W hxW hW ↦ ?_⟩
  obtain ⟨O, hOopen, hxO, hclO, hKO⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hW (singleton_subset_iff.mpr hxW)
  obtain ⟨V, hVB, hxV, hVO⟩ := hB_basis.mem_nhds_iff.mp (hOopen.mem_nhds (hxO rfl))
  have hclV : closure V ⊆ closure O := closure_mono hVO
  exact ⟨V, ⟨hVB, hKO.of_isClosed_subset isClosed_closure hclV⟩,
    hxV, subset_closure.trans (hclV.trans hclO)⟩

private lemma secondCountableTopology_of_subsingleton (X : Type*) [tX : TopologicalSpace X]
    [Subsingleton X] : SecondCountableTopology X := by
  refine ⟨⟨{∅, univ}, (countable_singleton univ).insert ∅, le_antisymm ?_ ?_⟩⟩
  · refine le_generateFrom fun s hs ↦ ?_
    rcases hs with rfl | h_eq
    · exact isOpen_empty
    · rw [mem_singleton_iff] at h_eq
      exact h_eq ▸ isOpen_univ
  · intro s _
    by_cases hs_ne : s.Nonempty
    · obtain ⟨x, hx⟩ := hs_ne
      have hsu : s = univ := eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      rw [hsu]
      exact isOpen_generateFrom_of_mem (Or.inr rfl)
    · rw [not_nonempty_iff_eq_empty.mp hs_ne]
      exact @isOpen_empty X (generateFrom {∅, univ})

/-- If `E` is locally compact, Hausdorff, and second countable, then its Alexandroff one-point
compactification `OnePoint E` is second countable. -/
theorem secondCountableTopology_onePoint (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] : SecondCountableTopology (OnePoint E) := by
  by_cases hne : Nonempty E
  · obtain ⟨x₀⟩ := hne
    obtain ⟨B₀, hB₀_count, hB₀_comp, hB₀_basis⟩ := exists_countable_basis_isCompact_closure_of_t2 E
    obtain ⟨V₀, hV₀B, -, -⟩ := hB₀_basis.exists_subset_of_mem_open (mem_univ x₀) isOpen_univ
    obtain ⟨enum, henum⟩ := hB₀_count.exists_eq_range ⟨V₀, hV₀B⟩
    have henum_mem : ∀ i : ℕ, enum i ∈ B₀ := fun i ↦ henum ▸ mem_range_self i
    let K : ℕ → Set E := fun n ↦ ⋃ i ≤ n, closure (enum i)
    have hK_comp : ∀ n : ℕ, IsCompact (K n) := fun n ↦
      (finite_le_nat n).isCompact_biUnion fun i _ ↦ hB₀_comp (enum i) (henum_mem i)
    have hK_exhaust : ∀ {C : Set E}, IsCompact C → ∃ n : ℕ, C ⊆ K n := by
      intro C hC
      have hcov : C ⊆ ⋃ i : ℕ, enum i := fun x _ ↦ by
        obtain ⟨V, hVB, hxV, -⟩ := hB₀_basis.exists_subset_of_mem_open (mem_univ x) isOpen_univ
        rw [henum] at hVB
        obtain ⟨i, rfl⟩ := hVB
        exact mem_iUnion.mpr ⟨i, hxV⟩
      obtain ⟨t, ht⟩ := hC.elim_finite_subcover enum
        (fun i ↦ hB₀_basis.isOpen (henum_mem i)) hcov
      refine ⟨t.sup id, fun x hxC ↦ ?_⟩
      obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hxC)
      exact mem_iUnion₂.mpr ⟨i, Finset.le_sup (f := id) hit, subset_closure hxi⟩
    let ℬ : Set (Set (OnePoint E)) :=
      ((fun V : Set E ↦ ((↑) : E → OnePoint E) '' V) '' B₀) ∪
        range (fun n : ℕ ↦ (((↑) : E → OnePoint E) '' K n)ᶜ)
    have hℬ_count : ℬ.Countable := (hB₀_count.image _).union (countable_range _)
    have hℬ_basis : IsTopologicalBasis ℬ := by
      refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun p W hpW hW ↦ ?_
      · rintro U (⟨V, hVB, rfl⟩ | ⟨n, rfl⟩)
        · exact OnePoint.isOpen_image_coe.mpr (hB₀_basis.isOpen hVB)
        · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(hK_comp n).isClosed, hK_comp n⟩
      · induction p using OnePoint.rec with
        | infty =>
          have hC_comp : IsCompact (((↑) : E → OnePoint E) ⁻¹' W)ᶜ :=
            ((OnePoint.isOpen_iff_of_mem hpW).mp hW).2
          obtain ⟨n, hn⟩ := hK_exhaust hC_comp
          refine ⟨(((↑) : E → OnePoint E) '' K n)ᶜ, Or.inr ⟨n, rfl⟩,
            mem_compl OnePoint.infty_notMem_image_coe, fun q hq ↦ ?_⟩
          induction q using OnePoint.rec with
          | infty => exact hpW
          | coe x =>
            have hxK : x ∉ K n := fun hx ↦ hq ⟨x, hx, rfl⟩
            have hxC : x ∉ (((↑) : E → OnePoint E) ⁻¹' W)ᶜ := fun hx ↦ hxK (hn hx)
            exact not_not.mp hxC
        | coe x =>
          have hWpre : IsOpen (((↑) : E → OnePoint E) ⁻¹' W) :=
            hW.preimage OnePoint.continuous_coe
          obtain ⟨V, hVB, hxV, hVW⟩ := hB₀_basis.exists_subset_of_mem_open hpW hWpre
          exact ⟨((↑) : E → OnePoint E) '' V, Or.inl ⟨V, hVB, rfl⟩, ⟨x, hxV, rfl⟩,
            image_subset_iff.mpr hVW⟩
    exact ⟨⟨ℬ, hℬ_count, hℬ_basis.eq_generateFrom⟩⟩
  · have hEmpty : IsEmpty E := not_nonempty_iff.mp hne
    exact secondCountableTopology_of_subsingleton (OnePoint E)

/-- If `E` is locally compact, Hausdorff, and second countable, then its one-point compactification
`OnePoint E` is metrizable (`MetrizableSpace`). -/
theorem metrizableSpace_onePoint (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] : MetrizableSpace (OnePoint E) := by
  have hsc : SecondCountableTopology (OnePoint E) := secondCountableTopology_onePoint E
  exact metrizableSpace_of_t3_secondCountable (OnePoint E)

/-- Canonical Urysohn-compatible `MetricSpace` structure on `OnePoint E` for a locally compact,
Hausdorff, second-countable space `E`, whose underlying topology is definitionally equal to the
Alexandroff topology on `OnePoint E`. -/
@[instance_reducible]
noncomputable def onePointMetricSpace (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] : MetricSpace (OnePoint E) :=
  @TopologicalSpace.metrizableSpaceMetric (OnePoint E) inferInstance (metrizableSpace_onePoint E)

/-- Definitional unfolding of `TopologicalSpace.onePointMetricSpace`. -/
theorem onePointMetricSpace_def (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] :
    onePointMetricSpace E =
      @TopologicalSpace.metrizableSpaceMetric (OnePoint E) inferInstance
        (metrizableSpace_onePoint E) :=
  rfl

/-- The topological space underlying `TopologicalSpace.onePointMetricSpace E` is definitionally
the Alexandroff topology on `OnePoint E`. -/
theorem onePointMetricSpace_toTopologicalSpace (E : Type*) [TopologicalSpace E]
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    (onePointMetricSpace E).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (OnePoint E)) :=
  rfl

/-! ### Vaughan's infinity gauge and distance -/

section VaughanConstruction

variable {E : Type*} [tE : TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E]

/-- Every point `x : E` sits at strictly positive `onePointMetricSpace E`-distance from `∞`. -/
theorem onePointDist_infty_pos (x : E) :
    0 < @dist (OnePoint E) (onePointMetricSpace E).toDist (x : OnePoint E) ∞ := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  exact dist_pos.mpr (OnePoint.coe_ne_infty x)

/-- **Vaughan's infinity gauge** on a locally compact, Hausdorff, second-countable space `E`,
defined as the reciprocal `(dist (x : OnePoint E) ∞)⁻¹` in `onePointMetricSpace E`. Because
`(x : OnePoint E) ≠ ∞`, the denominator is strictly positive for every `x : E`. -/
noncomputable def vaughanGauge (x : E) : ℝ :=
  (@dist (OnePoint E) (onePointMetricSpace E).toDist (x : OnePoint E) ∞)⁻¹

/-- Definitional unfolding of `TopologicalSpace.vaughanGauge`. -/
theorem vaughanGauge_def (x : E) :
    vaughanGauge x = (@dist (OnePoint E) (onePointMetricSpace E).toDist (x : OnePoint E) ∞)⁻¹ :=
  rfl

/-- `TopologicalSpace.vaughanGauge x` is strictly positive for every `x : E`. -/
theorem vaughanGauge_pos (x : E) : 0 < vaughanGauge x :=
  inv_pos.mpr (onePointDist_infty_pos x)

/-- `TopologicalSpace.vaughanGauge x` is nonnegative for every `x : E`. -/
theorem vaughanGauge_nonneg (x : E) : 0 ≤ vaughanGauge x :=
  (vaughanGauge_pos x).le

/-- `TopologicalSpace.vaughanGauge` is continuous on `E`. -/
theorem continuous_vaughanGauge : Continuous (vaughanGauge : E → ℝ) := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  have hcont_dist : Continuous (fun x : E ↦ dist (x : OnePoint E) ∞) :=
    OnePoint.continuous_coe.dist continuous_const
  exact hcont_dist.inv₀ fun x ↦ (onePointDist_infty_pos x).ne'

/-- **Cocompact blow-up of Vaughan's gauge**: `vaughanGauge` tends to `+∞` along the cocompact
filter of `E`. -/
theorem tendsto_vaughanGauge_cocompact_atTop :
    Tendsto (vaughanGauge : E → ℝ) (cocompact E) atTop := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  have hcoe : Tendsto ((↑) : E → OnePoint E) (cocompact E) (𝓝 ∞) :=
    OnePoint.tendsto_coe_infty.mono_left cocompact_le_coclosedCompact
  have hdist0 : Tendsto (fun x : E ↦ dist (x : OnePoint E) ∞) (cocompact E) (𝓝 0) := by
    simpa only [dist_self] using hcoe.dist (tendsto_const_nhds (x := (∞ : OnePoint E)))
  have hdist_gt : Tendsto (fun x : E ↦ dist (x : OnePoint E) ∞) (cocompact E) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdist0, Eventually.of_forall onePointDist_infty_pos⟩
  exact tendsto_inv_nhdsGT_zero.comp hdist_gt

/-- **Vaughan's distance** on `E`, adding the metric distance in `OnePoint E` to the gauge
variation `|vaughanGauge x - vaughanGauge y|`. -/
noncomputable def vaughanDist (x y : E) : ℝ :=
  @dist (OnePoint E) (onePointMetricSpace E).toDist (x : OnePoint E) (y : OnePoint E) +
    |vaughanGauge x - vaughanGauge y|

/-- Definitional unfolding of `TopologicalSpace.vaughanDist`. -/
theorem vaughanDist_def (x y : E) :
    vaughanDist x y =
      @dist (OnePoint E) (onePointMetricSpace E).toDist (x : OnePoint E) (y : OnePoint E) +
        |vaughanGauge x - vaughanGauge y| :=
  rfl

@[simp, grind =]
theorem vaughanDist_self (x : E) : vaughanDist x x = 0 := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  simp [vaughanDist_def]

/-- Symmetry of `TopologicalSpace.vaughanDist`. -/
theorem vaughanDist_comm (x y : E) : vaughanDist x y = vaughanDist y x := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  rw [vaughanDist_def, vaughanDist_def, dist_comm, abs_sub_comm]

/-- `TopologicalSpace.vaughanDist` bounds the compactification distance from above. -/
theorem onePointDist_le_vaughanDist (x y : E) :
    @dist (OnePoint E) (onePointMetricSpace E).toDist (x : OnePoint E) (y : OnePoint E) ≤
      vaughanDist x y :=
  le_add_of_nonneg_right (abs_nonneg _)

/-- `TopologicalSpace.vaughanDist` bounds the absolute gauge difference from above. -/
theorem abs_vaughanGauge_sub_le_vaughanDist (x y : E) :
    |vaughanGauge x - vaughanGauge y| ≤ vaughanDist x y := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  exact le_add_of_nonneg_left dist_nonneg

/-- Nonnegativity of `TopologicalSpace.vaughanDist`. -/
theorem vaughanDist_nonneg (x y : E) : 0 ≤ vaughanDist x y :=
  (abs_nonneg _).trans (abs_vaughanGauge_sub_le_vaughanDist x y)

/-- Triangle inequality for `TopologicalSpace.vaughanDist`. -/
theorem vaughanDist_triangle (x y z : E) :
    vaughanDist x z ≤ vaughanDist x y + vaughanDist y z := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  rw [vaughanDist_def, vaughanDist_def, vaughanDist_def]
  have h1 : dist (x : OnePoint E) z ≤ dist (x : OnePoint E) y + dist (y : OnePoint E) z :=
    dist_triangle _ _ _
  have h2 : |vaughanGauge x - vaughanGauge z| ≤
      |vaughanGauge x - vaughanGauge y| + |vaughanGauge y - vaughanGauge z| :=
    abs_sub_le _ _ _
  linarith

@[simp, grind =]
theorem vaughanDist_eq_zero_iff {x y : E} : vaughanDist x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ vaughanDist_self x⟩
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  have hd_le : dist (x : OnePoint E) (y : OnePoint E) ≤ 0 :=
    (onePointDist_le_vaughanDist x y).trans_eq h0
  exact OnePoint.coe_eq_coe.mp (dist_le_zero.mp hd_le)

private lemma continuous_vaughanDist_right (x : E) : Continuous (fun y : E ↦ vaughanDist x y) := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  exact (continuous_const.dist OnePoint.continuous_coe).add
    (continuous_const.sub continuous_vaughanGauge).abs

/-- **Topological compatibility of Vaughan's distance**: a set `s ⊆ E` is open in `E` if and only
if every point of `s` is the center of an open `vaughanDist`-ball contained in `s`. -/
theorem isOpen_iff_vaughanDist (s : Set E) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y : E, vaughanDist x y < ε → y ∈ s := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  constructor
  · intro hs x hx
    have hs_img : IsOpen (((↑) : E → OnePoint E) '' s) := OnePoint.isOpen_image_coe.mpr hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_img (x : OnePoint E) ⟨x, hx, rfl⟩
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    have hy_ball : (y : OnePoint E) ∈ Metric.ball (x : OnePoint E) ε := by
      rw [Metric.mem_ball, dist_comm]
      exact (onePointDist_le_vaughanDist x y).trans_lt hy
    obtain ⟨y', hy's, hy'eq⟩ := hball hy_ball
    exact OnePoint.coe_injective hy'eq ▸ hy's
  · intro H
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := H x hx
    refine ⟨{y : E | vaughanDist x y < ε}, hball,
      isOpen_lt (continuous_vaughanDist_right x) continuous_const, ?_⟩
    rw [mem_ofPred_eq, vaughanDist_self]
    exact hε

end VaughanConstruction

/-! ### Vaughan's proper metric space and existence characterizations -/

/-- **Vaughan's proper `MetricSpace` structure** on a locally compact, Hausdorff, second-countable
space `E`, constructed via `MetricSpace.ofDistTopology` so that its induced topological space is
definitionally equal (`rfl`) to `tE`. -/
@[instance_reducible]
noncomputable def vaughanMetricSpace (E : Type*) [tE : TopologicalSpace E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] : MetricSpace E :=
  MetricSpace.ofDistTopology (vaughanDist (E := E)) vaughanDist_self vaughanDist_comm
    vaughanDist_triangle isOpen_iff_vaughanDist (fun _ _ ↦ vaughanDist_eq_zero_iff.mp)

/-- Definitional unfolding of `TopologicalSpace.vaughanMetricSpace`. -/
theorem vaughanMetricSpace_def (E : Type*) [tE : TopologicalSpace E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] :
    vaughanMetricSpace E =
      MetricSpace.ofDistTopology (vaughanDist (E := E)) vaughanDist_self vaughanDist_comm
        vaughanDist_triangle isOpen_iff_vaughanDist (fun _ _ ↦ vaughanDist_eq_zero_iff.mp) :=
  rfl

@[simp, grind =]
theorem vaughanMetricSpace_dist_eq {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] (x y : E) :
    @dist E (vaughanMetricSpace E).toDist x y = vaughanDist x y :=
  rfl

/-- The topological space underlying `TopologicalSpace.vaughanMetricSpace E` is definitionally
equal to `tE`. -/
theorem vaughanMetricSpace_toTopologicalSpace (E : Type*) [tE : TopologicalSpace E]
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    (vaughanMetricSpace E).toUniformSpace.toTopologicalSpace = tE :=
  rfl

/-- **Properness of `vaughanMetricSpace E`**: every closed metric ball for `vaughanMetricSpace E`
is compact in `E`. -/
theorem properSpace_vaughanMetricSpace (E : Type*) [tE : TopologicalSpace E]
    [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] :
    @ProperSpace E (vaughanMetricSpace E).toPseudoMetricSpace := by
  let : MetricSpace (OnePoint E) := onePointMetricSpace E
  refine @ProperSpace.mk E (vaughanMetricSpace E).toPseudoMetricSpace fun x r ↦ ?_
  have hB_closed : IsClosed (@Metric.closedBall E (vaughanMetricSpace E).toPseudoMetricSpace x r) :=
    @Metric.isClosed_closedBall E (vaughanMetricSpace E).toPseudoMetricSpace x r
  let M : ℝ := max r 0 + vaughanGauge x + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ max r 0 := le_max_right r 0
    have h2 : 0 < vaughanGauge x := vaughanGauge_pos x
    linarith
  let s : Set (OnePoint E) := (Metric.ball (∞ : OnePoint E) M⁻¹)ᶜ
  have hs_closed : IsClosed s := Metric.isOpen_ball.isClosed_compl
  have hinf : (∞ : OnePoint E) ∉ s :=
    not_not.mpr (Metric.mem_ball_self (inv_pos.mpr hM_pos))
  have hK_comp : IsCompact (((↑) : E → OnePoint E) ⁻¹' s) :=
    ((OnePoint.isClosed_iff_of_notMem hinf).mp hs_closed).2
  refine hK_comp.of_isClosed_subset hB_closed fun y hy ↦ ?_
  have hy_dist : vaughanDist y x ≤ r := hy
  have hg_sub : vaughanGauge y - vaughanGauge x ≤ r :=
    (( le_abs_self _).trans (abs_vaughanGauge_sub_le_vaughanDist y x)).trans hy_dist
  have hg_lt : vaughanGauge y < M := by
    have hr0 : r ≤ max r 0 := le_max_left r 0
    linarith
  have hd_gt : M⁻¹ < dist (y : OnePoint E) ∞ :=
    (inv_lt_comm₀ (onePointDist_infty_pos y) hM_pos).mp hg_lt
  change (y : OnePoint E) ∉ Metric.ball (∞ : OnePoint E) M⁻¹
  rw [Metric.mem_ball]
  exact not_lt_of_gt hd_gt

/-- Every `vaughanMetricSpace E` is complete (`CompleteSpace`). -/
theorem completeSpace_vaughanMetricSpace (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] :
    @CompleteSpace E (vaughanMetricSpace E).toUniformSpace :=
  @complete_of_proper E (vaughanMetricSpace E).toPseudoMetricSpace
    (properSpace_vaughanMetricSpace E)

/-- **Vaughan's Proper Metric Theorem (1937)**: every locally compact, Hausdorff, second-countable
topological space `E` admits a compatible `MetricSpace` structure under which `E` is a
`ProperSpace`. -/
theorem exists_proper_metricSpace (E : Type*) [tE : TopologicalSpace E] [LocallyCompactSpace E]
    [T2Space E] [SecondCountableTopology E] :
    ∃ m : MetricSpace E, m.toUniformSpace.toTopologicalSpace = tE ∧
      @ProperSpace E m.toPseudoMetricSpace :=
  ⟨vaughanMetricSpace E, vaughanMetricSpace_toTopologicalSpace E,
    properSpace_vaughanMetricSpace E⟩

/-- **Topological characterization of proper metrizability**: a topological space `E` admits a
compatible proper metric if and only if `E` is locally compact, Hausdorff, and second countable. -/
theorem exists_proper_metricSpace_iff (E : Type*) [tE : TopologicalSpace E] :
    (∃ m : MetricSpace E, m.toUniformSpace.toTopologicalSpace = tE ∧
      @ProperSpace E m.toPseudoMetricSpace) ↔
    LocallyCompactSpace E ∧ T2Space E ∧ SecondCountableTopology E := by
  constructor
  · rintro ⟨m, rfl, hprop⟩
    let : MetricSpace E := m
    exact ⟨@locallyCompact_of_proper E m.toPseudoMetricSpace hprop, inferInstance,
      @secondCountable_of_proper E m.toPseudoMetricSpace hprop⟩
  · rintro ⟨hlc, ht2, hsc⟩
    exact exists_proper_metricSpace E

/-- A metrizable space `E` admits a compatible proper metric if and only if `E` is locally compact
and second countable. -/
theorem exists_proper_metricSpace_iff_of_metrizableSpace (E : Type*) [tE : TopologicalSpace E]
    [MetrizableSpace E] :
    (∃ m : MetricSpace E, m.toUniformSpace.toTopologicalSpace = tE ∧
      @ProperSpace E m.toPseudoMetricSpace) ↔
    LocallyCompactSpace E ∧ SecondCountableTopology E := by
  rw [exists_proper_metricSpace_iff]
  exact ⟨fun ⟨hlc, _, hsc⟩ ↦ ⟨hlc, hsc⟩, fun ⟨hlc, hsc⟩ ↦ ⟨hlc, inferInstance, hsc⟩⟩

/-- **Vaughan's characterization on metrizable spaces (σ-compact form)**: a metrizable space `E`
admits a compatible proper metric if and only if `E` is locally compact and σ-compact. -/
theorem exists_proper_metricSpace_iff_locallyCompact_sigmaCompact (E : Type*)
    [tE : TopologicalSpace E] [MetrizableSpace E] :
    (∃ m : MetricSpace E, m.toUniformSpace.toTopologicalSpace = tE ∧
      @ProperSpace E m.toPseudoMetricSpace) ↔
    LocallyCompactSpace E ∧ SigmaCompactSpace E := by
  rw [exists_proper_metricSpace_iff_of_metrizableSpace]
  refine ⟨fun ⟨hlc, hsc⟩ ↦ ⟨hlc, inferInstance⟩, fun ⟨hlc, hsig⟩ ↦ ⟨hlc, inferInstance⟩⟩

/-! ### Domain-authentic witnesses and hypothesis sharpness -/

/-- Positive witness on `ℝ`: Vaughan's metric on `ℝ` is a compatible proper metric. -/
theorem properSpace_vaughanMetricSpace_real :
    @ProperSpace ℝ (vaughanMetricSpace ℝ).toPseudoMetricSpace :=
  properSpace_vaughanMetricSpace ℝ

/-- Positive witness on `ℝ`: `ℝ` admits a compatible proper metric via Vaughan's theorem. -/
theorem exists_proper_metricSpace_real :
    ∃ m : MetricSpace ℝ,
      m.toUniformSpace.toTopologicalSpace = Real.metricSpace.toUniformSpace.toTopologicalSpace ∧
      @ProperSpace ℝ m.toPseudoMetricSpace :=
  exists_proper_metricSpace ℝ

/-- Under its standard Euclidean subspace metric, the open unit interval `Set.Ioo (0 : ℝ) 1` is
*not* a `ProperSpace` (its closed ball of radius `1 / 2` around `1 / 2` is the entire noncompact
interval). -/
theorem not_properSpace_Ioo_zero_one : ¬ ProperSpace (Set.Ioo (0 : ℝ) 1) := by
  intro hprop
  let c : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have huniv : Metric.closedBall c (1 / 2) = univ := by
    ext ⟨x, hx0, hx1⟩
    simp only [Metric.mem_closedBall, mem_univ, iff_true, Subtype.dist_eq, c, Real.dist_eq,
      abs_le]
    constructor <;> linarith
  have hcomp_univ : IsCompact (univ : Set (Set.Ioo (0 : ℝ) 1)) :=
    huniv ▸ isCompact_closedBall c (1 / 2)
  have hcomp_img : IsCompact (Set.Ioo (0 : ℝ) 1) := by
    have himg : ((↑) : Set.Ioo (0 : ℝ) 1 → ℝ) '' univ = Set.Ioo (0 : ℝ) 1 := by
      rw [image_univ, Subtype.range_coe]
    exact himg ▸ hcomp_univ.image continuous_subtypeVal
  have h0_mem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one' ℝ)]
    exact left_mem_Icc.mpr zero_le_one
  rw [hcomp_img.isClosed.closure_eq] at h0_mem
  exact lt_irrefl (0 : ℝ) h0_mem.1

/-- Although `Set.Ioo (0 : ℝ) 1` fails to be proper in its Euclidean subspace metric, it is
locally compact, Hausdorff, and second countable (`IsOpen.locallyCompactSpace`), so Vaughan's
metric makes `Set.Ioo (0 : ℝ) 1` a compatible proper metric space. -/
theorem properSpace_vaughanMetricSpace_Ioo_zero_one :
    @ProperSpace (Set.Ioo (0 : ℝ) 1)
      (@vaughanMetricSpace (Set.Ioo (0 : ℝ) 1) inferInstance isOpen_Ioo.locallyCompactSpace
        inferInstance inferInstance).toPseudoMetricSpace :=
  @properSpace_vaughanMetricSpace (Set.Ioo (0 : ℝ) 1) inferInstance
    isOpen_Ioo.locallyCompactSpace inferInstance inferInstance

/-- Positive witness on `Set.Ioo (0 : ℝ) 1`: the open unit interval admits a compatible proper
metric despite being non-proper under the restricted Euclidean metric. -/
theorem exists_proper_metricSpace_Ioo_zero_one :
    ∃ m : MetricSpace (Set.Ioo (0 : ℝ) 1),
      m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      @ProperSpace (Set.Ioo (0 : ℝ) 1) m.toPseudoMetricSpace :=
  @exists_proper_metricSpace (Set.Ioo (0 : ℝ) 1) inferInstance isOpen_Ioo.locallyCompactSpace
    inferInstance inferInstance

/-- The rational numbers `ℚ` (equipped with their standard order/metric topology) are not locally
compact: if `ℚ` were locally compact, the second Baire theorem would make `ℚ` a Baire space,
contradicting `⋂ q : ℚ, {q}ᶜ = ∅` for the countable family of open dense complements `{q}ᶜ`. -/
theorem not_locallyCompactSpace_rat : ¬ LocallyCompactSpace ℚ := by
  intro hlc
  have hbaire : BaireSpace ℚ := BaireSpace.of_t2Space_locallyCompactSpace
  have hdense : Dense (⋂ q : ℚ, ({q}ᶜ : Set ℚ)) :=
    dense_iInter_of_isOpen (fun q ↦ isOpen_compl_singleton) (fun q ↦ dense_compl_singleton q)
  have hempty : (⋂ q : ℚ, ({q}ᶜ : Set ℚ)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_forall, not_not]
    exact ⟨x, rfl⟩
  have h0_cl : (0 : ℚ) ∈ closure (∅ : Set ℚ) := hempty ▸ hdense 0
  rw [closure_empty] at h0_cl
  exact notMem_empty (0 : ℚ) h0_cl

/-- **Sharpness of `LocallyCompactSpace` in Vaughan's theorem**: `ℚ` is Hausdorff, second
countable, and metrizable, yet admits *no* topologically compatible proper metric. -/
theorem not_exists_proper_metricSpace_rat :
    ¬ ∃ m : MetricSpace ℚ,
      m.toUniformSpace.toTopologicalSpace = Rat.instMetricSpace.toUniformSpace.toTopologicalSpace ∧
      @ProperSpace ℚ m.toPseudoMetricSpace := by
  intro hex
  exact not_locallyCompactSpace_rat ((exists_proper_metricSpace_iff ℚ).mp hex).1

/-- **Sharpness of `SecondCountableTopology` in Vaughan's theorem**: Cantor space `ℕ → Bool`
equipped with the discrete topology `⊥` is locally compact, Hausdorff, and metrizable, yet is
uncountable and hence not second countable, so it admits *no* compatible proper metric. -/
theorem not_exists_proper_metricSpace_discrete_cantor :
    ¬ ∃ m : MetricSpace (ℕ → Bool), m.toUniformSpace.toTopologicalSpace = ⊥ ∧
      @ProperSpace (ℕ → Bool) m.toPseudoMetricSpace := by
  rw [@exists_proper_metricSpace_iff (ℕ → Bool) ⊥]
  rintro ⟨-, -, hsc⟩
  let : TopologicalSpace (ℕ → Bool) := ⊥
  have hdisc : DiscreteTopology (ℕ → Bool) := ⟨rfl⟩
  obtain ⟨b, hb_count, -, hb_basis⟩ := exists_countable_basis (ℕ → Bool)
  have himg : (fun f : ℕ → Bool ↦ ({f} : Set (ℕ → Bool))) '' univ ⊆ b := by
    rintro _ ⟨f, -, rfl⟩
    obtain ⟨B, hBb, hfB, hBf⟩ :=
      hb_basis.exists_subset_of_mem_open (mem_singleton f) (isOpen_discrete {f})
    have hEq : B = {f} := Subset.antisymm hBf (singleton_subset_iff.mpr hfB)
    dsimp only
    rw [← hEq]
    exact hBb
  have huniv_count : (univ : Set (ℕ → Bool)).Countable :=
    countable_of_injective_of_countable_image
      (fun _ _ _ _ h ↦ singleton_injective h) (hb_count.mono himg)
  have hcount : Countable (ℕ → Bool) := countable_univ_iff.mp huniv_count
  obtain ⟨g, hg_surj⟩ := countable_iff_exists_surjective.mp hcount
  obtain ⟨n, hn⟩ := hg_surj (fun k ↦ !(g k k))
  have hdiag : g n n = !(g n n) := congr_fun hn n
  cases hgn : g n n <;> rw [hgn] at hdiag <;> cases hdiag

end TopologicalSpace
