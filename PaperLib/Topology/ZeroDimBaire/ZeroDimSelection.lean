module

public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Dimension.InductiveDimension
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.ZeroDimBaire.EllisPartition
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Zero-Dimensional Compactifications, Michael Selection, and Bilateral Metrics

This module develops four interconnected pillars of zero-dimensional general and metric topology in
standard Lean axioms:

1. **Banaschewski's zero-dimensional compactification characterization**: inducing, embedding, and
   homeomorphism permanence of `ZeroDimensionalSpace`, ultranormality and covering dimension at most
   `0` for compact zero-dimensional spaces, the predicate
   `TopologicalSpace.HasZeroDimCompactification`, and the four-way equivalence (`List.TFAE`)
   between $T_0$, $T_2$, and $T_{3\frac{1}{2}}$ zero-dimensionality and existence of a same-universe
   Hausdorff compactification of covering dimension at most `0` via the clopen evaluation embedding
   into `Clopens X → Bool`.
2. **Michael's zero-dimensional selection theorem (1956)**: every lower hemicontinuous set-valued
   map from an ultranormal paracompact space (in particular, any compact zero-dimensional space) to
   a complete metric space with nonempty closed values admits a continuous selection, without any
   convexity hypothesis, together with a connectedness sharpness counterexample on
   `unitInterval → Set Bool`.
3. **Compact-metric continuous extension over zero-dimensional spaces**: every continuous map from a
   compact subset of a zero-dimensional Hausdorff space into a nonempty metric space extends to a
   continuous map on the ambient space, proved via Banaschewski compactification, finite clopen
   refinements extended by ultranormality, quotient factorization onto a compact image in a
   countable product of finite discrete spaces, and continuous prefix retraction.
4. **Complete bilateral uniform metric on autohomeomorphisms**: the wrapper
   `Homeomorph.UniformBilateral M` around `M ≃ₜ M` equipped, for any bounded metric space `M`, with
   the bilateral uniform metric `dist h₁ h₂ = supDist h₁ h₂ + supDist h₁.symm h₂.symm`, isometric
   inversion, completeness when `M` is complete, fibered product homeomorphisms
   `Homeomorph.UniformBilateral.fiberedHomeomorph`, and countable clopen-partition neighborhoods on
   nonempty Lindelöf zero-dimensional bounded metric spaces.

## Main declarations

- `Topology.IsInducing.zeroDimensionalSpace`, `Topology.IsEmbedding.zeroDimensionalSpace`,
  `Homeomorph.zeroDimensionalSpace`, `ultranormalSpace_of_compactSpace_zeroDimensionalSpace`,
  `hasCoveringDimLE_zero_of_compactSpace_zeroDimensionalSpace`.
- `TopologicalSpace.HasZeroDimCompactification`, `TopologicalSpace.hasZeroDimCompactification_def`,
  `TopologicalSpace.hasZeroDimCompactification_iff`,
  `TopologicalSpace.hasZeroDimCompactification_tfae`,
  `TopologicalSpace.hasZeroDimCompactification_iff_t0Space_and_zeroDimensionalSpace`,
  `TopologicalSpace.hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace`,
  `TopologicalSpace.hasZeroDimCompactification_iff_t35Space_and_zeroDimensionalSpace`,
  `TopologicalSpace.hasZeroDimCompactification_iff_exists_coveringDim_eq_zero`,
  `TopologicalSpace.HasZeroDimCompactification.subtype`,
  `TopologicalSpace.HasZeroDimCompactification.prod`,
  `TopologicalSpace.HasZeroDimCompactification.pi`,
  `TopologicalSpace.hasZeroDimCompactification_pi_nat`,
  `TopologicalSpace.not_hasZeroDimCompactification_real`.
- `LowerHemicontinuous.exists_continuous_selection_of_ultranormalSpace`,
  `LowerHemicontinuous.exists_continuous_selection_of_compact_zeroDimensional`,
  `LowerHemicontinuous.unitIntervalBoolCorr`,
  `LowerHemicontinuous.not_exists_continuous_selection_unitIntervalBoolCorr`,
  `LowerHemicontinuous.exists_unitInterval_bool_no_continuous_selection`.
- `TopologicalSpace.exists_continuous_extension_of_isCompact_zeroDimensional`,
  `TopologicalSpace.exists_continuous_extension_baire_real`,
  `TopologicalSpace.not_forall_continuous_extension_unitInterval_bool`.
- `Homeomorph.UniformBilateral`, `Homeomorph.UniformBilateral.supDist`,
  `Homeomorph.UniformBilateral.instMetricSpace`, `Homeomorph.UniformBilateral.instBoundedSpace`,
  `Homeomorph.UniformBilateral.isometry_symm`, `Homeomorph.UniformBilateral.instCompleteSpace`,
  `Homeomorph.UniformBilateral.continuous_eval`, `Homeomorph.UniformBilateral.fiberedHomeomorph`,
  `Homeomorph.UniformBilateral.exists_clopen_partition_dist_lt`,
  `Homeomorph.UniformBilateral.harmonicCompactSet`,
  `Homeomorph.UniformBilateral.exists_clopen_partition_dist_lt_harmonicCompactSet`.

## References

* A. Karassev, E. Shchepin, V. Valov, *On homogeneity of $\mathbb N^\tau$*, arXiv:2205.07105
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Order Set TopologicalSpace Topology

universe u v w

/-! ### 1. Banaschewski's zero-dimensional compactification characterization -/

section ZeroDimPermanenceAndCompact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Inducing maps pull back small inductive zero-dimensionality (`ZeroDimensionalSpace`). -/
theorem Topology.IsInducing.zeroDimensionalSpace {f : X → Y} (hf : IsInducing f)
    [hY : ZeroDimensionalSpace Y] : ZeroDimensionalSpace X :=
  hf.hasSmallInductiveDimensionLT hY

/-- Topological embeddings pull back `ZeroDimensionalSpace`. -/
theorem Topology.IsEmbedding.zeroDimensionalSpace {f : X → Y} (hf : IsEmbedding f)
    [ZeroDimensionalSpace Y] : ZeroDimensionalSpace X :=
  hf.isInducing.zeroDimensionalSpace

/-- Small inductive zero-dimensionality (`ZeroDimensionalSpace`) is invariant under
homeomorphisms. -/
protected theorem Homeomorph.zeroDimensionalSpace (e : X ≃ₜ Y) :
    ZeroDimensionalSpace X ↔ ZeroDimensionalSpace Y :=
  e.hasSmallInductiveDimensionLT 1

/-- Every compact zero-dimensional topological space is ultranormal. -/
theorem ultranormalSpace_of_compactSpace_zeroDimensionalSpace
    [CompactSpace X] [ZeroDimensionalSpace X] : UltranormalSpace X where
  exists_isClopen_of_disjoint _ _ hA hB hAB :=
    let ⟨C, hCc, hAC, hCB⟩ :=
      exists_clopen_of_closed_subset_open hA hB.isOpen_compl hAB.subset_compl_right
    ⟨C, hCc, hAC, Set.disjoint_left.mpr hCB⟩

/-- Every compact zero-dimensional topological space has Lebesgue covering dimension at most `0`. -/
theorem hasCoveringDimLE_zero_of_compactSpace_zeroDimensionalSpace
    [CompactSpace X] [ZeroDimensionalSpace X] : HasCoveringDimLE X 0 :=
  hasCoveringDimLE_zero_iff_ultranormalSpace.mpr
    ultranormalSpace_of_compactSpace_zeroDimensionalSpace

end ZeroDimPermanenceAndCompact

namespace TopologicalSpace

section BanaschewskiCompactification

/-- A topological space `X : Type u` admits a *zero-dimensional Hausdorff compactification* if
there exist a topological space `Z : Type u` in the same universe and a Hausdorff compactification
`ι : X → Z` such that `Z` has Lebesgue covering dimension at most `0` (`HasCoveringDimLE Z 0`). -/
def HasZeroDimCompactification (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Z : Type u) (_ : TopologicalSpace Z) (ι : X → Z),
    IsHausdorffCompactification ι ∧ HasCoveringDimLE Z 0

/-- Definitional unfolding of `TopologicalSpace.HasZeroDimCompactification`. -/
theorem hasZeroDimCompactification_def (X : Type u) [TopologicalSpace X] :
    HasZeroDimCompactification X =
      (∃ (Z : Type u) (_ : TopologicalSpace Z) (ι : X → Z),
        IsHausdorffCompactification ι ∧ HasCoveringDimLE Z 0) :=
  rfl

/-- Equivalence unfolding of `TopologicalSpace.HasZeroDimCompactification`. -/
theorem hasZeroDimCompactification_iff {X : Type u} [TopologicalSpace X] :
    HasZeroDimCompactification X ↔
      ∃ (Z : Type u) (_ : TopologicalSpace Z) (ι : X → Z),
        IsHausdorffCompactification ι ∧ HasCoveringDimLE Z 0 :=
  Iff.rfl

/-- Banaschewski's clopen evaluation construction: every $T_0$ zero-dimensional space `X : Type u`
embeds densely into the closure of its image in `Clopens X → Bool`, producing a same-universe
Hausdorff compactification of covering dimension at most `0`. -/
private lemma hasZeroDimCompactification_of_t0Space_zeroDimensionalSpace
    (X : Type u) [TopologicalSpace X] [T0Space X] [ZeroDimensionalSpace X] :
    HasZeroDimCompactification X := by
  classical
  let e : X → (Clopens X → Bool) := fun x C ↦ decide (x ∈ (C : Set X))
  have he_cont : Continuous e := by
    refine continuous_pi fun C ↦ continuous_def.mpr fun S _ ↦ ?_
    have heq : (fun x : X ↦ decide (x ∈ (C : Set X))) ⁻¹' S =
        (if true ∈ S then (C : Set X) else ∅) ∪ (if false ∈ S then (C : Set X)ᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ C <;> simp [hx]
    rw [heq]
    refine IsOpen.union ?_ ?_
    · split_ifs
      · exact C.isClopen'.isOpen
      · exact isOpen_empty
    · split_ifs
      · exact C.isClopen'.compl.isOpen
      · exact isOpen_empty
  have he_inj : Injective e := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, _, hUo, _, hxU, hyV, hdisj⟩ := t2_separation hne
    have hyU : y ∉ U := fun hy ↦ Set.disjoint_left.mp hdisj hy hyV
    obtain ⟨V, hVc, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen hUo hxU
    have hyV' : y ∉ V := fun hy ↦ hyU (hVU hy)
    have heval := congrFun hxy ⟨V, hVc⟩
    simp [e, hxV, hyV'] at heval
  have he_ind : IsInducing e := by
    refine ⟨le_antisymm (continuous_iff_le_induced.mp he_cont) ?_⟩
    intro U hU
    rw [isOpen_induced_iff]
    refine ⟨⋃ (C : Clopens X) (_ : (C : Set X) ⊆ U), Function.eval C ⁻¹' {true},
      isOpen_iUnion fun C ↦ isOpen_iUnion fun _ ↦
        (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply C), ?_⟩
    ext x
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, e, decide_eq_true_eq]
    exact ⟨fun ⟨C, hCU, hxC⟩ ↦ hCU hxC, fun hxU ↦
      let ⟨V, hVc, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen hU hxU
      ⟨⟨V, hVc⟩, hVU, hxV⟩⟩
  have he_emb : IsEmbedding e := ⟨he_ind, he_inj⟩
  let Z : Type u := closure (Set.range e)
  let ι : X → Z := fun x ↦ ⟨e x, subset_closure (mem_range_self x)⟩
  have hι_emb : IsEmbedding ι := IsEmbedding.subtypeVal.of_comp_iff.mp he_emb
  have hι_dense : DenseRange ι := by
    refine dense_iff_inter_open.mpr ?_
    rintro W hWo ⟨⟨z, hz⟩, hzW⟩
    obtain ⟨W', hW'o, rfl⟩ := isOpen_induced_iff.mp hWo
    obtain ⟨_, ⟨yW', x, rfl⟩⟩ := mem_closure_iff.mp hz W' hW'o hzW
    exact ⟨ι x, yW', mem_range_self x⟩
  have _ : CompactSpace Z := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hdimZ : HasCoveringDimLE Z 0 := hasCoveringDimLE_zero_of_compactSpace_zeroDimensionalSpace
  exact ⟨Z, inferInstance, ι, ⟨inferInstance, inferInstance,
    { toIsInducing := hι_emb.isInducing, dense := hι_dense, injective := hι_emb.injective }⟩,
    hdimZ⟩

/-- **Banaschewski's zero-dimensional compactification characterization**: for every topological
space `X : Type u`, the following four conditions are equivalent:
1. `X` is $T_0$ and zero-dimensional (`ZeroDimensionalSpace X`);
2. `X` is Hausdorff ($T_2$) and zero-dimensional;
3. `X` is Tychonoff ($T_{3\frac{1}{2}}$) and zero-dimensional;
4. `X` admits a same-universe Hausdorff compactification of covering dimension at most `0`
   (`HasZeroDimCompactification X`). -/
theorem hasZeroDimCompactification_tfae (X : Type u) [TopologicalSpace X] :
    List.TFAE
      [T0Space X ∧ ZeroDimensionalSpace X,
       T2Space X ∧ ZeroDimensionalSpace X,
       T35Space X ∧ ZeroDimensionalSpace X,
       HasZeroDimCompactification X] := by
  tfae_have 4 → 3 := by
    rintro ⟨Z, tZ, ι, hι, hdim⟩
    let _ : TopologicalSpace Z := tZ
    let _ : T2Space Z := hι.t2Space
    let _ : ZeroDimensionalSpace Z := zeroDimensionalSpace_of_hasCoveringDimLE_zero hdim
    exact ⟨hι.t35Space, hι.isEmbedding.zeroDimensionalSpace⟩
  tfae_have 3 → 2 := fun ⟨_, hzd⟩ ↦ ⟨inferInstance, hzd⟩
  tfae_have 2 → 1 := fun ⟨_, hzd⟩ ↦ ⟨inferInstance, hzd⟩
  tfae_have 1 → 4 := fun ⟨_, _⟩ ↦ hasZeroDimCompactification_of_t0Space_zeroDimensionalSpace X
  tfae_finish

/-- A space admits a zero-dimensional Hausdorff compactification if and only if it is $T_0$ and
zero-dimensional. -/
theorem hasZeroDimCompactification_iff_t0Space_and_zeroDimensionalSpace
    {X : Type u} [TopologicalSpace X] :
    HasZeroDimCompactification X ↔ T0Space X ∧ ZeroDimensionalSpace X :=
  (hasZeroDimCompactification_tfae X).out 4 1

/-- A space admits a zero-dimensional Hausdorff compactification if and only if it is Hausdorff
($T_2$) and zero-dimensional. -/
theorem hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace
    {X : Type u} [TopologicalSpace X] :
    HasZeroDimCompactification X ↔ T2Space X ∧ ZeroDimensionalSpace X :=
  (hasZeroDimCompactification_tfae X).out 4 2

/-- A space admits a zero-dimensional Hausdorff compactification if and only if it is Tychonoff
($T_{3\frac{1}{2}}$) and zero-dimensional. -/
theorem hasZeroDimCompactification_iff_t35Space_and_zeroDimensionalSpace
    {X : Type u} [TopologicalSpace X] :
    HasZeroDimCompactification X ↔ T35Space X ∧ ZeroDimensionalSpace X :=
  (hasZeroDimCompactification_tfae X).out 4 3

/-- For a nonempty space `X : Type u`, `HasZeroDimCompactification X` holds if and only if `X`
admits a same-universe Hausdorff compactification `Z` with exact covering dimension
`coveringDim Z = 0`. -/
theorem hasZeroDimCompactification_iff_exists_coveringDim_eq_zero
    {X : Type u} [TopologicalSpace X] [Nonempty X] :
    HasZeroDimCompactification X ↔
      ∃ (Z : Type u) (_ : TopologicalSpace Z) (ι : X → Z),
        IsHausdorffCompactification ι ∧ coveringDim Z = 0 := by
  rw [hasZeroDimCompactification_iff]
  refine ⟨fun ⟨Z, tZ, ι, hι, hdim⟩ ↦ ?_, fun ⟨Z, tZ, ι, hι, hdim⟩ ↦ ?_⟩
  · let _ : TopologicalSpace Z := tZ
    let _ : Nonempty Z := Nonempty.map ι ‹Nonempty X›
    exact ⟨Z, tZ, ι, hι, coveringDim_eq_zero_of_hasCoveringDimLE_zero hdim⟩
  · let _ : TopologicalSpace Z := tZ
    have hle : coveringDim Z ≤ (0 : ℕ) := by simpa using hdim.le
    exact ⟨Z, tZ, ι, hι, coveringDim_le_iff.mp hle⟩

namespace HasZeroDimCompactification

variable {X : Type u} [TopologicalSpace X]

/-- Every space admitting a zero-dimensional Hausdorff compactification is Tychonoff
($T_{3\frac{1}{2}}$). -/
protected theorem t35Space (hX : HasZeroDimCompactification X) : T35Space X :=
  (hasZeroDimCompactification_iff_t35Space_and_zeroDimensionalSpace.mp hX).1

/-- Every space admitting a zero-dimensional Hausdorff compactification is Hausdorff ($T_2$). -/
protected theorem t2Space (hX : HasZeroDimCompactification X) : T2Space X :=
  (hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace.mp hX).1

/-- Every space admitting a zero-dimensional Hausdorff compactification is zero-dimensional. -/
protected theorem zeroDimensionalSpace (hX : HasZeroDimCompactification X) :
    ZeroDimensionalSpace X :=
  (hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace.mp hX).2

/-- Existence of a zero-dimensional Hausdorff compactification pulls back along topological
embeddings. -/
theorem of_isEmbedding {Y : Type v} [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    (hY : HasZeroDimCompactification Y) : HasZeroDimCompactification X := by
  have _ : T2Space Y := hY.t2Space
  have _ : ZeroDimensionalSpace Y := hY.zeroDimensionalSpace
  exact hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace.mpr
    ⟨hf.t2Space, hf.zeroDimensionalSpace⟩

/-- Arbitrary subspaces inherit existence of a zero-dimensional Hausdorff compactification. -/
theorem subtype (hX : HasZeroDimCompactification X) (s : Set X) :
    HasZeroDimCompactification s :=
  hX.of_isEmbedding IsEmbedding.subtypeVal

/-- Binary products preserve existence of a zero-dimensional Hausdorff compactification. -/
theorem prod {Y : Type v} [TopologicalSpace Y] (hX : HasZeroDimCompactification X)
    (hY : HasZeroDimCompactification Y) : HasZeroDimCompactification (X × Y) := by
  have _ : T2Space X := hX.t2Space
  have _ : ZeroDimensionalSpace X := hX.zeroDimensionalSpace
  have _ : T2Space Y := hY.t2Space
  have _ : ZeroDimensionalSpace Y := hY.zeroDimensionalSpace
  exact hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace.mpr
    ⟨inferInstance, inferInstance⟩

/-- Arbitrary indexed products preserve existence of a zero-dimensional Hausdorff
compactification. -/
theorem pi {ι : Type u} {Y : ι → Type v} [∀ i, TopologicalSpace (Y i)]
    (hY : ∀ i, HasZeroDimCompactification (Y i)) :
    HasZeroDimCompactification (∀ i, Y i) := by
  have _ : ∀ i, T2Space (Y i) := fun i ↦ (hY i).t2Space
  have _ : ∀ i, ZeroDimensionalSpace (Y i) := fun i ↦ (hY i).zeroDimensionalSpace
  exact hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace.mpr
    ⟨inferInstance, inferInstance⟩

end HasZeroDimCompactification

/-- Positive witness: every product `I → ℕ` of copies of discrete `ℕ` admits a zero-dimensional
Hausdorff compactification. -/
theorem hasZeroDimCompactification_pi_nat (I : Type u) :
    HasZeroDimCompactification (I → ℕ) :=
  HasZeroDimCompactification.pi fun _ ↦
    hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace.mpr
      ⟨inferInstance, inferInstance⟩

/-- Negative witness: `ℝ` admits no zero-dimensional Hausdorff compactification. -/
theorem not_hasZeroDimCompactification_real : ¬ HasZeroDimCompactification ℝ :=
  fun h ↦ not_zeroDimensionalSpace_real h.zeroDimensionalSpace

end BanaschewskiCompactification

end TopologicalSpace

/-! ### 2. Michael's zero-dimensional selection theorem -/

namespace LowerHemicontinuous

section MichaelZeroDimSelection

/-- From any open cover `(U i)_{i ∈ ι}` of an ultranormal paracompact space `X`, Ellis's clopen
refinement extracts a locally constant (hence continuous) index selector `f : X → ι` satisfying
`x ∈ U (f x)` for all `x : X`. -/
private lemma exists_continuous_selector_of_open_cover {X : Type*} [TopologicalSpace X]
    [ParacompactSpace X] [UltranormalSpace X] {ι : Type*} [TopologicalSpace ι] (U : ι → Set X)
    (hUo : ∀ i, IsOpen (U i)) (hUc : (⋃ i, U i) = Set.univ) :
    ∃ f : X → ι, Continuous f ∧ ∀ x, x ∈ U (f x) := by
  classical
  obtain ⟨D, hDc, hDdisj, hDcov, hDU⟩ :=
    UltranormalSpace.exists_precise_pairwiseDisjoint_isClopen_refinement U hUo hUc
  have hex : ∀ x : X, ∃ i : ι, x ∈ D i := fun x ↦ mem_iUnion.mp (hDcov ▸ mem_univ x)
  let f : X → ι := fun x ↦ (hex x).choose
  have hfD : ∀ x, x ∈ D (f x) := fun x ↦ (hex x).choose_spec
  have hf_cont : Continuous f :=
    continuous_def.mpr fun S _ ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ by
      filter_upwards [(hDc (f x)).isOpen.mem_nhds (hfD x)] with y hy
      have heq : f y = f x := by
        by_contra hne
        exact Set.disjoint_left.mp (hDdisj hne) (hfD y) hy
      change f y ∈ S
      rw [heq]
      exact hx
  exact ⟨f, hf_cont, fun x ↦ hDU (f x) (hfD x)⟩

/-- **Michael's zero-dimensional selection theorem (1956)**: every lower hemicontinuous
correspondence `Φ : X → Set M` from an ultranormal paracompact space `X` into a complete metric
space `M` with nonempty closed values admits a continuous selection `φ : X → M` satisfying
`φ x ∈ Φ x` for all `x : X`. -/
theorem exists_continuous_selection_of_ultranormalSpace
    {X : Type*} [TopologicalSpace X] [ParacompactSpace X] [UltranormalSpace X]
    {M : Type*} [MetricSpace M] [CompleteSpace M] {Φ : X → Set M}
    (hΦ : LowerHemicontinuous Φ) (hne : ∀ x, (Φ x).Nonempty)
    (hcl : ∀ x, IsClosed (Φ x)) :
    ∃ φ : X → M, Continuous φ ∧ ∀ x, φ x ∈ Φ x := by
  have hbase : ∃ f : X → M, Continuous f ∧
      ∀ x, (Φ x ∩ Metric.ball (f x) ((1 / 2 : ℝ) ^ 0)).Nonempty := by
    let U : M → Set X := fun m ↦ {x | (Φ x ∩ Metric.ball m ((1 / 2 : ℝ) ^ 0)).Nonempty}
    have hUo : ∀ m, IsOpen (U m) := fun m ↦
      lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hΦ _ Metric.isOpen_ball
    have hUc : (⋃ m, U m) = Set.univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨m, hm⟩ := hne x
      exact mem_iUnion.mpr ⟨m, m, hm, Metric.mem_ball_self (by positivity)⟩
    exact exists_continuous_selector_of_open_cover U hUo hUc
  have hstep : ∀ (n : ℕ) (f : X → M), Continuous f →
      (∀ x, (Φ x ∩ Metric.ball (f x) ((1 / 2 : ℝ) ^ n)).Nonempty) →
      ∃ g : X → M, Continuous g ∧
        (∀ x, (Φ x ∩ Metric.ball (g x) ((1 / 2 : ℝ) ^ (n + 1))).Nonempty) ∧
        (∀ x, dist (f x) (g x) ≤ 2 * (1 / 2 : ℝ) ^ n) := by
    intro n f hf_cont hf_ball
    let r₁ : ℝ := (1 / 2 : ℝ) ^ (n + 1)
    let r₂ : ℝ := (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ (n + 1)
    let W : M → Set X := fun m ↦
      {x | (Φ x ∩ Metric.ball m r₁).Nonempty} ∩ f ⁻¹' Metric.ball m r₂
    have hWo : ∀ m, IsOpen (W m) := fun m ↦
      (lowerHemicontinuous_iff_isOpen_inter_nonempty.mp hΦ _ Metric.isOpen_ball).inter
        (Metric.isOpen_ball.preimage hf_cont)
    have hWc : (⋃ m, W m) = Set.univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨m, hmΦ, hmball⟩ := hf_ball x
      refine mem_iUnion.mpr ⟨m, ⟨m, hmΦ, Metric.mem_ball_self (by positivity)⟩, ?_⟩
      rw [mem_preimage, Metric.mem_ball, dist_comm]
      have hlt : dist m (f x) < (1 / 2 : ℝ) ^ n := Metric.mem_ball.mp hmball
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      linarith
    obtain ⟨g, hg_cont, hgW⟩ := exists_continuous_selector_of_open_cover W hWo hWc
    refine ⟨g, hg_cont, fun x ↦ (hgW x).1, fun x ↦ ?_⟩
    have hlt : dist (f x) (g x) < r₂ := Metric.mem_ball.mp (hgW x).2
    have hr₂ : r₂ ≤ 2 * (1 / 2 : ℝ) ^ n := by
      dsimp [r₂]
      rw [pow_succ]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
    exact hlt.le.trans hr₂
  let Stage (n : ℕ) :=
    {f : X → M // Continuous f ∧ ∀ x, (Φ x ∩ Metric.ball (f x) ((1 / 2 : ℝ) ^ n)).Nonempty}
  choose! next hnext_cont hnext_ball hnext_dist using fun (n : ℕ) (s : Stage n) ↦
    hstep n s.val s.property.1 s.property.2
  let s0 : Stage 0 := ⟨hbase.choose, hbase.choose_spec.1, hbase.choose_spec.2⟩
  let seq : ∀ n : ℕ, Stage n := Nat.rec s0 fun n s ↦
    ⟨next n s, hnext_cont n s, hnext_ball n s⟩
  let φSeq : ℕ → X → M := fun n ↦ (seq n).val
  have hφ_cont : ∀ n, Continuous (φSeq n) := fun n ↦ (seq n).property.1
  have hφ_ball : ∀ n x, (Φ x ∩ Metric.ball (φSeq n x) ((1 / 2 : ℝ) ^ n)).Nonempty :=
    fun n ↦ (seq n).property.2
  have hφ_step : ∀ n x, dist (φSeq n x) (φSeq (n + 1) x) ≤ 2 * (1 / 2 : ℝ) ^ n :=
    fun n x ↦ hnext_dist n (seq n) x
  have hφ_tail : ∀ n k x,
      dist (φSeq n x) (φSeq (n + k) x) ≤ 4 * (1 / 2 : ℝ) ^ n - 4 * (1 / 2 : ℝ) ^ (n + k) := by
    intro n k x
    induction k with
    | zero => simp
    | succ k ih =>
      calc dist (φSeq n x) (φSeq (n + k + 1) x)
          ≤ dist (φSeq n x) (φSeq (n + k) x) + dist (φSeq (n + k) x) (φSeq (n + k + 1) x) :=
            dist_triangle _ _ _
        _ ≤ (4 * (1 / 2 : ℝ) ^ n - 4 * (1 / 2 : ℝ) ^ (n + k)) + 2 * (1 / 2 : ℝ) ^ (n + k) :=
            add_le_add ih (hφ_step (n + k) x)
        _ = 4 * (1 / 2 : ℝ) ^ n - 4 * (1 / 2 : ℝ) ^ (n + k + 1) := by
            rw [pow_succ]
            ring
  have hUnif : UniformCauchySeqOn φSeq atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have htend : Tendsto (fun N : ℕ ↦ 4 * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
    refine ⟨N, fun m hm n hn x _ ↦ ?_⟩
    have hbd : ∀ a b, N ≤ a → a ≤ b → dist (φSeq a x) (φSeq b x) < ε := by
      intro a b ha hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      have h1 := hφ_tail a k x
      have h2 := hN a ha
      have h3 : (0 : ℝ) ≤ 4 * (1 / 2 : ℝ) ^ (a + k) := by positivity
      linarith
    rcases le_total m n with hmn | hnm
    · exact hbd m n hm hmn
    · rw [dist_comm]
      exact hbd n m hn hnm
  choose φ hφ_lim using fun x ↦ cauchySeq_tendsto_of_complete (hUnif.cauchySeq (mem_univ x))
  refine ⟨φ, ?_, fun x ↦ ?_⟩
  · simpa using (hUnif.tendstoUniformlyOn_of_tendsto fun x _ ↦ hφ_lim x).continuousOn
      (.of_forall fun n ↦ (hφ_cont n).continuousOn)
  · choose y hyΦ hyball using fun n ↦ hφ_ball n x
    have hy_lim : Tendsto y atTop (𝓝 (φ x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ (dist_triangle (y n) (φSeq n x) (φ x)).trans
          (add_le_add (Metric.mem_ball.mp (hyball n)).le le_rfl)) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).add (tendsto_iff_dist_tendsto_zero.mp (hφ_lim x))
    exact (hcl x).mem_of_tendsto hy_lim (Eventually.of_forall hyΦ)

/-- **Michael's zero-dimensional selection theorem for compact zero-dimensional domains**: every
lower hemicontinuous correspondence from a compact zero-dimensional space into a complete metric
space with nonempty closed values admits a continuous selection. -/
theorem exists_continuous_selection_of_compact_zeroDimensional
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace X]
    {M : Type*} [MetricSpace M] [CompleteSpace M] {Φ : X → Set M}
    (hΦ : LowerHemicontinuous Φ) (hne : ∀ x, (Φ x).Nonempty)
    (hcl : ∀ x, IsClosed (Φ x)) :
    ∃ φ : X → M, Continuous φ ∧ ∀ x, φ x ∈ Φ x := by
  let _ : UltranormalSpace X := ultranormalSpace_of_compactSpace_zeroDimensionalSpace
  exact exists_continuous_selection_of_ultranormalSpace hΦ hne hcl

/-- Connectedness sharpness correspondence `unitInterval → Set Bool` sending `0` to `{false}`,
`1` to `{true}`, and interior points `t ∈ (0, 1)` to `{false, true}`. -/
noncomputable def unitIntervalBoolCorr (t : unitInterval) : Set Bool :=
  if (t : ℝ) = 0 then {false} else if (t : ℝ) = 1 then {true} else {false, true}

/-- Definitional unfolding of `LowerHemicontinuous.unitIntervalBoolCorr`. -/
theorem unitIntervalBoolCorr_def (t : unitInterval) :
    unitIntervalBoolCorr t =
      if (t : ℝ) = 0 then {false} else if (t : ℝ) = 1 then {true} else {false, true} :=
  rfl

/-- Evaluation of `unitIntervalBoolCorr` at `0 : unitInterval`. -/
@[simp, grind =]
theorem unitIntervalBoolCorr_zero : unitIntervalBoolCorr 0 = {false} := by
  simp [unitIntervalBoolCorr]

/-- Evaluation of `unitIntervalBoolCorr` at `1 : unitInterval`. -/
@[simp, grind =]
theorem unitIntervalBoolCorr_one : unitIntervalBoolCorr 1 = {true} := by
  simp [unitIntervalBoolCorr]

/-- Every value of `unitIntervalBoolCorr` is nonempty. -/
theorem nonempty_unitIntervalBoolCorr (t : unitInterval) :
    (unitIntervalBoolCorr t).Nonempty := by
  unfold unitIntervalBoolCorr
  split_ifs <;> simp

/-- Every value of `unitIntervalBoolCorr` is closed in `Bool`. -/
theorem isClosed_unitIntervalBoolCorr (t : unitInterval) :
    IsClosed (unitIntervalBoolCorr t) :=
  isClosed_discrete _

/-- The correspondence `unitIntervalBoolCorr : unitInterval → Set Bool` is lower hemicontinuous. -/
theorem lowerHemicontinuous_unitIntervalBoolCorr :
    LowerHemicontinuous unitIntervalBoolCorr := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  intro U _
  by_cases hf : false ∈ U <;> by_cases ht : true ∈ U
  · convert isOpen_univ using 1
    ext t
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨b, hb⟩ := nonempty_unitIntervalBoolCorr t
    cases b
    · exact ⟨false, hb, hf⟩
    · exact ⟨true, hb, ht⟩
  · convert (isClosed_singleton (x := (1 : unitInterval))).isOpen_compl using 1
    ext t
    simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, Subtype.ext_iff,
      Set.Icc.coe_one, unitIntervalBoolCorr]
    split_ifs with h0 h1
    · refine ⟨fun _ ↦ by linarith, fun _ ↦ ⟨false, rfl, hf⟩⟩
    · refine ⟨fun ⟨b, hb, hbU⟩ ↦ ?_, fun hne ↦ (hne h1).elim⟩
      rw [mem_singleton_iff.mp hb] at hbU
      exact (ht hbU).elim
    · exact ⟨fun _ ↦ h1, fun _ ↦ ⟨false, Or.inl rfl, hf⟩⟩
  · convert (isClosed_singleton (x := (0 : unitInterval))).isOpen_compl using 1
    ext t
    simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, Subtype.ext_iff,
      Set.Icc.coe_zero, unitIntervalBoolCorr]
    split_ifs with h0 h1
    · refine ⟨fun ⟨b, hb, hbU⟩ ↦ ?_, fun hne ↦ (hne h0).elim⟩
      rw [mem_singleton_iff.mp hb] at hbU
      exact (hf hbU).elim
    · exact ⟨fun _ ↦ h1 ▸ one_ne_zero, fun _ ↦ ⟨true, rfl, ht⟩⟩
    · exact ⟨fun _ ↦ h0, fun _ ↦ ⟨true, Or.inr rfl, ht⟩⟩
  · convert isOpen_empty using 1
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_nonempty_iff_eq_empty]
    ext b
    cases b <;> simp [hf, ht]

/-- `unitIntervalBoolCorr` admits no continuous selection `unitInterval → Bool`. -/
theorem not_exists_continuous_selection_unitIntervalBoolCorr :
    ¬ ∃ φ : unitInterval → Bool, Continuous φ ∧ ∀ t, φ t ∈ unitIntervalBoolCorr t := by
  rintro ⟨φ, hφ_cont, hφ_mem⟩
  have h0 : φ 0 = false := by simpa using hφ_mem 0
  have h1 : φ 1 = true := by simpa using hφ_mem 1
  have hcl : IsClopen (φ ⁻¹' {false}) := (isClopen_discrete {false}).preimage hφ_cont
  rcases isClopen_iff.mp hcl with hem | huniv
  · have hmem0 : (0 : unitInterval) ∈ φ ⁻¹' {false} := h0
    rw [hem] at hmem0
    exact hmem0
  · have hmem1 : (1 : unitInterval) ∈ φ ⁻¹' {false} := huniv ▸ mem_univ 1
    exact absurd (h1.symm.trans hmem1) (by decide)

/-- Sharpness of ultranormality in `exists_continuous_selection_of_ultranormalSpace`: on the
compact metric (hence paracompact) connected space `unitInterval`, there exists a lower
hemicontinuous correspondence into the two-point discrete space `Bool` (which is homeomorphic to
the complete bounded metric space `{0, 1} ⊆ ℝ`) with nonempty closed values that admits no
continuous selection. -/
theorem exists_unitInterval_bool_no_continuous_selection :
    ∃ Φ : unitInterval → Set Bool,
      LowerHemicontinuous Φ ∧
      (∀ t, (Φ t).Nonempty) ∧
      (∀ t, IsClosed (Φ t)) ∧
      ¬ ∃ φ : unitInterval → Bool, Continuous φ ∧ ∀ t, φ t ∈ Φ t :=
  ⟨unitIntervalBoolCorr, lowerHemicontinuous_unitIntervalBoolCorr, nonempty_unitIntervalBoolCorr,
    isClosed_unitIntervalBoolCorr, not_exists_continuous_selection_unitIntervalBoolCorr⟩

end MichaelZeroDimSelection

end LowerHemicontinuous

/-! ### 3. Compact-metric continuous extension over zero-dimensional spaces -/

namespace TopologicalSpace

section CompactMetricExtension

/-- **Compact-metric continuous extension over zero-dimensional Hausdorff spaces**: for any
zero-dimensional Hausdorff space `X`, any compact subset `A ⊆ X`, and any nonempty metric space `M`,
every continuous map `φ : A → M` extends to a continuous map `ψ : X → M` satisfying `ψ a = φ a` for
all `a : A`. -/
theorem exists_continuous_extension_of_isCompact_zeroDimensional
    {X : Type u} [TopologicalSpace X] [T2Space X] [ZeroDimensionalSpace X]
    {A : Set X} (hA : IsCompact A) {M : Type v} [MetricSpace M] [Nonempty M]
    (φ : A → M) (hφ : Continuous φ) :
    ∃ ψ : X → M, Continuous ψ ∧ ∀ a : A, ψ a = φ a := by
  classical
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · refine ⟨fun _ ↦ Classical.arbitrary M, continuous_const, fun a ↦ ?_⟩
    have ha : a.val ∈ (∅ : Set X) := hAe ▸ a.property
    exact ha.elim
  · obtain ⟨Z, tZ, ι, hι, hdimZ⟩ :=
      (hasZeroDimCompactification_iff_t2Space_and_zeroDimensionalSpace (X := X)).mpr
        ⟨inferInstance, inferInstance⟩
    let _ : TopologicalSpace Z := tZ
    let _ : CompactSpace Z := hι.compactSpace
    let _ : T2Space Z := hι.t2Space
    let _ : ZeroDimensionalSpace Z := zeroDimensionalSpace_of_hasCoveringDimLE_zero hdimZ
    let A' : Set Z := ι '' A
    have hA'_compact : IsCompact A' := hA.image hι.continuous
    have hA'_closed : IsClosed A' := hA'_compact.isClosed
    have hA'_ne : A'.Nonempty := hAne.image ι
    let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA
    let _ : CompactSpace A' := isCompact_iff_compactSpace.mp hA'_compact
    let _ : Nonempty A' := hA'_ne.to_subtype
    let fA : A → A' := (mapsTo_image ι A).restrict ι A A'
    have hfA_cont : Continuous fA := (hι.continuous.comp continuous_subtypeVal).subtype_mk _
    have hfA_bij : Bijective fA :=
      ⟨fun a₁ a₂ h ↦ Subtype.ext (hι.injective (congrArg Subtype.val h)),
        fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    let eA : A ≃ₜ A' := hfA_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fA hfA_bij)
    let φ' : A' → M := φ ∘ eA.symm
    have hφ'_cont : Continuous φ' := hφ.comp eA.symm.continuous
    have hpart : ∀ n : ℕ, ∃ (r : ℕ) (Ĉ : Fin r → Set Z),
        Nonempty (Fin r) ∧
        (∀ j, IsClopen (Ĉ j)) ∧
        (⋃ j, Ĉ j) = Set.univ ∧
        Pairwise (Disjoint on Ĉ) ∧
        ∀ (j : Fin r) (a₁ a₂ : A'), a₁.val ∈ Ĉ j → a₂.val ∈ Ĉ j →
          dist (φ' a₁) (φ' a₂) < 2 / ((n : ℝ) + 1) := by
      intro n
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hcov_ball : (⋃ m : M, φ' ⁻¹' Metric.ball m δ) = Set.univ :=
        eq_univ_of_forall fun a ↦ mem_iUnion.mpr ⟨φ' a, Metric.mem_ball_self hδ⟩
      have hopen_cov : IsOpenCover (fun m : M ↦
          (⟨φ' ⁻¹' Metric.ball m δ, Metric.isOpen_ball.preimage hφ'_cont⟩ : Opens A')) :=
        IsOpenCover.of_sets (fun _ ↦ Metric.isOpen_ball.preimage hφ'_cont) hcov_ball
      obtain ⟨r, W, hWprop, hWcov, hWdisj⟩ := hopen_cov.exists_finite_nonempty_disjoint_clopen_cover
      have hr_ne : Nonempty (Fin r) := by
        obtain ⟨a₀⟩ := ‹Nonempty A'›
        obtain ⟨j, _⟩ := mem_iUnion.mp (hWcov (mem_univ a₀))
        exact ⟨j⟩
      let K : Fin r → Set Z := fun j ↦ Subtype.val '' (W j : Set A')
      have hK_closed : ∀ j, IsClosed (K j) := fun j ↦
        hA'_closed.isClosedEmbedding_subtypeVal.isClosedMap _ (W j).isClopen'.isClosed
      have hK_disj : Set.univ.PairwiseDisjoint K := by
        intro i _ j _ hij
        have hdisjW : Disjoint (W i : Set A') (W j : Set A') :=
          Set.disjoint_left.mpr fun x hxi hxj ↦ (hWdisj hij).le_bot ⟨hxi, hxj⟩
        exact Set.disjoint_image_of_injective Subtype.val_injective hdisjW
      obtain ⟨Ĉ, hĈ_clopen, hK_sub, -, hĈ_cov_sub, hĈ_pdisj⟩ :=
        exists_clopen_partition_of_clopen_cover hK_closed (fun _ ↦ isClopen_univ)
          (fun _ ↦ subset_univ _) hK_disj
      have hĈ_cov : (⋃ j, Ĉ j) = Set.univ := by
        refine Subset.antisymm (subset_univ _) (Subset.trans ?_ hĈ_cov_sub)
        obtain ⟨j₀⟩ := hr_ne
        exact fun z _ ↦ mem_iUnion.mpr ⟨j₀, mem_univ z⟩
      have hĈ_disj : Pairwise (Disjoint on Ĉ) := fun i j hij ↦
        hĈ_pdisj (mem_univ i) (mem_univ j) hij
      refine ⟨r, Ĉ, hr_ne, hĈ_clopen, hĈ_cov, hĈ_disj, fun j a₁ a₂ ha₁ ha₂ ↦ ?_⟩
      have hmemW : ∀ a : A', a.val ∈ Ĉ j → a ∈ (W j : Set A') := by
        intro a ha
        obtain ⟨k, hak⟩ := mem_iUnion.mp (hWcov (mem_univ a))
        have haK : a.val ∈ Ĉ k := hK_sub k ⟨a, hak, rfl⟩
        obtain rfl : k = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hĈ_disj hne) haK ha
        exact hak
      obtain ⟨m, hm⟩ := (hWprop j).2
      have hb₁ : dist (φ' a₁) m < δ := Metric.mem_ball.mp (hm (hmemW a₁ ha₁))
      have hb₂ : dist (φ' a₂) m < δ := Metric.mem_ball.mp (hm (hmemW a₂ ha₂))
      calc dist (φ' a₁) (φ' a₂)
          ≤ dist (φ' a₁) m + dist m (φ' a₂) := dist_triangle _ _ _
        _ = dist (φ' a₁) m + dist (φ' a₂) m := by rw [dist_comm m (φ' a₂)]
        _ < δ + δ := add_lt_add hb₁ hb₂
        _ = 2 / ((n : ℝ) + 1) := by dsimp [δ]; ring
    choose r Ĉ hr_ne hĈ_clopen hĈ_cov hĈ_disj hĈ_osc using hpart
    let P := ∀ n : ℕ, Fin (r n)
    have hex_idx : ∀ (n : ℕ) (z : Z), ∃ j : Fin (r n), z ∈ Ĉ n j :=
      fun n z ↦ mem_iUnion.mp (hĈ_cov n ▸ mem_univ z)
    let coord : ∀ n : ℕ, Z → Fin (r n) := fun n z ↦ (hex_idx n z).choose
    have hcoord_mem : ∀ n z, z ∈ Ĉ n (coord n z) := fun n z ↦ (hex_idx n z).choose_spec
    have hcoord_cont : ∀ n, Continuous (coord n) := fun n ↦
      continuous_def.mpr fun S _ ↦ isOpen_iff_mem_nhds.mpr fun z hz ↦ by
        filter_upwards [(hĈ_clopen n (coord n z)).isOpen.mem_nhds (hcoord_mem n z)] with w hw
        have heq : coord n w = coord n z := by
          by_contra hne
          exact Set.disjoint_left.mp (hĈ_disj n hne) (hcoord_mem n w) hw
        change coord n w ∈ S
        rw [heq]
        exact hz
    let π : Z → P := fun z n ↦ coord n z
    have hπ_cont : Continuous π := continuous_pi hcoord_cont
    let Z₀ : Set P := π '' A'
    have hZ₀_closed : IsClosed Z₀ := (hA'_compact.image hπ_cont).isClosed
    have hZ₀_ne : Z₀.Nonempty := hA'_ne.image π
    let πAMap : C(A', Z₀) :=
      ⟨(mapsTo_image π A').restrict π A' Z₀, (hπ_cont.comp continuous_subtypeVal).subtype_mk _⟩
    have hπA_surj : Surjective πAMap := fun ⟨_, z, hz, rfl⟩ ↦ ⟨⟨z, hz⟩, rfl⟩
    have hπA_quot : IsQuotientMap πAMap := .of_surjective_continuous hπA_surj πAMap.continuous
    let φ'Map : C(A', M) := ⟨φ', hφ'_cont⟩
    have hφ'_fib : Function.FactorsThrough φ'Map πAMap := by
      intro a₁ a₂ hπeq
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcoord_eq : coord n a₁.val = coord n a₂.val :=
        congrFun (congrArg Subtype.val hπeq) n
      have hlt : dist (φ' a₁) (φ' a₂) < 2 / ((n : ℝ) + 1) :=
        hĈ_osc n (coord n a₁.val) a₁ a₂ (hcoord_mem n a₁.val)
          (hcoord_eq ▸ hcoord_mem n a₂.val)
      have hbound : 2 / ((n : ℝ) + 1) ≤ ε := by
        rw [div_le_iff₀ hn_pos]
        have h1 : 2 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
        linarith [mul_comm (n : ℝ) ε]
      exact hlt.le.trans hbound
    let φBar : C(Z₀, M) := hπA_quot.lift φ'Map hφ'_fib
    have hφBar_comp : ∀ a' : A', φBar (πAMap a') = φ' a' :=
      fun a' ↦ DFunLike.congr_fun (hπA_quot.lift_comp φ'Map hφ'_fib) a'
    obtain ⟨ρ, hρ_id, -, hρ_cont⟩ := PiNat.exists_retraction_subtype_of_isClosed hZ₀_closed hZ₀_ne
    refine ⟨fun x ↦ φBar (ρ (π (ι x))),
      φBar.continuous.comp (hρ_cont.comp (hπ_cont.comp hι.continuous)), fun a ↦ ?_⟩
    dsimp only
    have hπ_eq : π (ι a.val) = (πAMap (eA a)).val := rfl
    have hρ_eq : ρ (π (ι a.val)) = πAMap (eA a) := hπ_eq ▸ hρ_id (πAMap (eA a))
    rw [hρ_eq, hφBar_comp (eA a)]
    simp [φ']

/-- Positive non-discrete witness: every continuous real-valued map on a compact subset of Baire
space `ℕ → ℕ` extends to a continuous map `(ℕ → ℕ) → ℝ`. -/
theorem exists_continuous_extension_baire_real {A : Set (ℕ → ℕ)} (hA : IsCompact A)
    (φ : A → ℝ) (hφ : Continuous φ) :
    ∃ ψ : (ℕ → ℕ) → ℝ, Continuous ψ ∧ ∀ a : A, ψ a = φ a :=
  exists_continuous_extension_of_isCompact_zeroDimensional hA φ hφ

/-- Connectedness sharpness witness: on the connected compact Hausdorff space `unitInterval`, the
two-point compact subset `{0, 1}` admits a continuous `Bool`-valued map with no continuous
extension to `unitInterval`, showing that `ZeroDimensionalSpace X` is indispensable in
`exists_continuous_extension_of_isCompact_zeroDimensional`. -/
theorem not_forall_continuous_extension_unitInterval_bool :
    ∃ (A : Set unitInterval), IsCompact A ∧
      ∃ φ : A → Bool, Continuous φ ∧
        ¬ ∃ ψ : unitInterval → Bool, Continuous ψ ∧ ∀ a : A, ψ a = φ a := by
  let A : Set unitInterval := {0, 1}
  have hA_set_fin : A.Finite := (finite_singleton (1 : unitInterval)).insert 0
  have hA : IsCompact A := hA_set_fin.isCompact
  have _ : Finite A := hA_set_fin.to_subtype
  let _ : DiscreteTopology A := Finite.instDiscreteTopology
  let φ : A → Bool := fun a ↦ decide ((a.val : ℝ) = 1)
  refine ⟨A, hA, φ, continuous_of_discreteTopology, ?_⟩
  rintro ⟨ψ, hψ_cont, hψ_ext⟩
  have h0 : ψ 0 = false := by
    have := hψ_ext ⟨0, Or.inl rfl⟩
    simpa [φ] using this
  have h1 : ψ 1 = true := by
    have := hψ_ext ⟨1, Or.inr rfl⟩
    simpa [φ] using this
  have hcl : IsClopen (ψ ⁻¹' {false}) := (isClopen_discrete {false}).preimage hψ_cont
  rcases isClopen_iff.mp hcl with hem | huniv
  · have hmem0 : (0 : unitInterval) ∈ ψ ⁻¹' {false} := h0
    rw [hem] at hmem0
    exact hmem0
  · have hmem1 : (1 : unitInterval) ∈ ψ ⁻¹' {false} := huniv ▸ mem_univ 1
    exact absurd (h1.symm.trans hmem1) (by decide)

end CompactMetricExtension

end TopologicalSpace

/-! ### 4. Complete bilateral uniform metric on autohomeomorphisms -/

namespace Homeomorph

/-- Wrapper around the autohomeomorphism type `M ≃ₜ M` carrying, for any bounded metric space `M`,
the bilateral uniform metric `dist h₁ h₂ = supDist h₁ h₂ + supDist h₁.symm h₂.symm`. -/
structure UniformBilateral (M : Type*) [TopologicalSpace M] where
  /-- Underlying autohomeomorphism `M ≃ₜ M`. -/
  toHomeomorph : M ≃ₜ M

namespace UniformBilateral

section AlgebraicAPI

variable {M : Type*} [TopologicalSpace M]

/-- `EquivLike` instance on `Homeomorph.UniformBilateral M`. -/
instance instEquivLike : EquivLike (UniformBilateral M) M M where
  coe h := h.toHomeomorph
  inv h := h.toHomeomorph.symm
  left_inv h := h.toHomeomorph.left_inv
  right_inv h := h.toHomeomorph.right_inv
  coe_injective' h₁ h₂ H _ := by
    cases h₁
    cases h₂
    congr
    exact DFunLike.coe_injective H

/-- `HomeomorphClass` instance on `Homeomorph.UniformBilateral M`. -/
instance instHomeomorphClass : HomeomorphClass (UniformBilateral M) M M where
  map_continuous h := h.toHomeomorph.continuous
  inv_continuous h := h.toHomeomorph.continuous_symm

/-- Pointwise extensionality for `Homeomorph.UniformBilateral M`. -/
@[ext]
theorem ext {h₁ h₂ : UniformBilateral M} (H : ∀ x : M, h₁ x = h₂ x) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ H

/-- Evaluation of a constructed `UniformBilateral M` at `x : M`. -/
@[simp, grind =]
theorem mk_apply (e : M ≃ₜ M) (x : M) : (⟨e⟩ : UniformBilateral M) x = e x :=
  rfl

/-- Evaluation of `h.toHomeomorph` agrees with function coercion on `UniformBilateral M`. -/
@[simp, grind =]
theorem toHomeomorph_apply (h : UniformBilateral M) (x : M) : h.toHomeomorph x = h x :=
  rfl

/-- Re-wrapping `h.toHomeomorph` recovers `h`. -/
@[simp]
theorem mk_toHomeomorph (h : UniformBilateral M) : (⟨h.toHomeomorph⟩ : UniformBilateral M) = h :=
  rfl

variable (M) in
/-- Identity autohomeomorphism in `Homeomorph.UniformBilateral M`. -/
def refl : UniformBilateral M :=
  ⟨Homeomorph.refl M⟩

/-- `Homeomorph.UniformBilateral M` is canonically inhabited by `UniformBilateral.refl M`. -/
instance instInhabited : Inhabited (UniformBilateral M) :=
  ⟨refl M⟩

/-- Evaluation of `UniformBilateral.refl M`. -/
@[simp, grind =]
theorem refl_apply (x : M) : refl M x = x :=
  rfl

/-- Underlying homeomorphism of `UniformBilateral.refl M`. -/
@[simp]
theorem toHomeomorph_refl : (refl M).toHomeomorph = Homeomorph.refl M :=
  rfl

/-- Inverse autohomeomorphism in `Homeomorph.UniformBilateral M`. -/
def symm (h : UniformBilateral M) : UniformBilateral M :=
  ⟨h.toHomeomorph.symm⟩

/-- Underlying homeomorphism of `h.symm`. -/
@[simp]
theorem toHomeomorph_symm (h : UniformBilateral M) :
    h.symm.toHomeomorph = h.toHomeomorph.symm :=
  rfl

/-- Involutive property `h.symm.symm = h`. -/
@[simp]
theorem symm_symm (h : UniformBilateral M) : h.symm.symm = h :=
  rfl

/-- Symmetry of the identity autohomeomorphism. -/
@[simp]
theorem symm_refl : (refl M).symm = refl M :=
  rfl

/-- Left inverse cancellation `h.symm (h x) = x`. -/
@[simp, grind =]
theorem symm_apply_apply (h : UniformBilateral M) (x : M) : h.symm (h x) = x :=
  h.toHomeomorph.symm_apply_apply x

/-- Right inverse cancellation `h (h.symm x) = x`. -/
@[simp, grind =]
theorem apply_symm_apply (h : UniformBilateral M) (x : M) : h (h.symm x) = x :=
  h.toHomeomorph.apply_symm_apply x

/-- Inversion equivalence `h.symm x = y ↔ x = h y`. -/
theorem symm_apply_eq {h : UniformBilateral M} {x y : M} :
    h.symm x = y ↔ x = h y :=
  h.toHomeomorph.symm_apply_eq

/-- Diagrammatic composition `h₁.trans h₂` (`x ↦ h₂ (h₁ x)`) in `UniformBilateral M`. -/
def trans (h₁ h₂ : UniformBilateral M) : UniformBilateral M :=
  ⟨h₁.toHomeomorph.trans h₂.toHomeomorph⟩

/-- Evaluation of `h₁.trans h₂` at `x : M`. -/
@[simp, grind =]
theorem trans_apply (h₁ h₂ : UniformBilateral M) (x : M) : h₁.trans h₂ x = h₂ (h₁ x) :=
  rfl

/-- Underlying homeomorphism of `h₁.trans h₂`. -/
@[simp]
theorem toHomeomorph_trans (h₁ h₂ : UniformBilateral M) :
    (h₁.trans h₂).toHomeomorph = h₁.toHomeomorph.trans h₂.toHomeomorph :=
  rfl

/-- Left identity law for `UniformBilateral.trans`. -/
@[simp]
theorem refl_trans (h : UniformBilateral M) : (refl M).trans h = h :=
  ext fun _ ↦ rfl

/-- Right identity law for `UniformBilateral.trans`. -/
@[simp]
theorem trans_refl (h : UniformBilateral M) : h.trans (refl M) = h :=
  ext fun _ ↦ rfl

/-- Right inverse law `h.trans h.symm = refl M`. -/
@[simp]
theorem self_trans_symm (h : UniformBilateral M) : h.trans h.symm = refl M :=
  ext h.symm_apply_apply

/-- Left inverse law `h.symm.trans h = refl M`. -/
@[simp]
theorem symm_trans_self (h : UniformBilateral M) : h.symm.trans h = refl M :=
  ext h.apply_symm_apply

/-- Inversion of a composition `(h₁.trans h₂).symm = h₂.symm.trans h₁.symm`. -/
@[simp]
theorem symm_trans (h₁ h₂ : UniformBilateral M) :
    (h₁.trans h₂).symm = h₂.symm.trans h₁.symm :=
  rfl

end AlgebraicAPI

section BilateralMetric

variable {M : Type u} [MetricSpace M]

/-- One-sided uniform supremum distance on `Homeomorph.UniformBilateral M`, guarded to `0` when
`M` is empty. -/
noncomputable def supDist (h₁ h₂ : UniformBilateral M) : ℝ := by
  classical exact if Nonempty M then ⨆ x : M, dist (h₁ x) (h₂ x) else 0

/-- Definitional formula for `Homeomorph.UniformBilateral.supDist`. -/
theorem supDist_def (h₁ h₂ : UniformBilateral M) :
    supDist h₁ h₂ =
      (by classical exact if Nonempty M then ⨆ x : M, dist (h₁ x) (h₂ x) else 0) :=
  rfl

/-- On an empty space `M`, `supDist h₁ h₂ = 0`. -/
@[simp]
theorem supDist_of_isEmpty [IsEmpty M] (h₁ h₂ : UniformBilateral M) :
    supDist h₁ h₂ = 0 := by
  classical
  have hne : ¬ Nonempty M := not_nonempty_iff.mpr ‹IsEmpty M›
  simp [supDist, hne]

/-- On a nonempty space `M`, `supDist h₁ h₂ = ⨆ x : M, dist (h₁ x) (h₂ x)`. -/
theorem supDist_of_nonempty [Nonempty M] (h₁ h₂ : UniformBilateral M) :
    supDist h₁ h₂ = ⨆ x : M, dist (h₁ x) (h₂ x) := by
  classical
  have hne : Nonempty M := ‹Nonempty M›
  simp [supDist, hne]

/-- Self-distance under `supDist` vanishes. -/
@[simp, grind =]
theorem supDist_self (h : UniformBilateral M) : supDist h h = 0 := by
  classical
  by_cases hne : Nonempty M
  · let _ := hne
    simp [supDist_of_nonempty]
  · simp [supDist, hne]

/-- Symmetry of `supDist`. -/
theorem supDist_comm (h₁ h₂ : UniformBilateral M) : supDist h₁ h₂ = supDist h₂ h₁ := by
  classical
  by_cases hne : Nonempty M
  · let _ := hne
    simp_rw [supDist_of_nonempty, dist_comm]
  · simp [supDist, hne]

variable [BoundedSpace M]

private lemma bddAbove_range_dist (f g : M → M) :
    BddAbove (Set.range fun x : M ↦ dist (f x) (g x)) := by
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace M›
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC (f x) (g x)⟩

/-- Nonnegativity of `supDist`. -/
theorem supDist_nonneg (h₁ h₂ : UniformBilateral M) : 0 ≤ supDist h₁ h₂ := by
  classical
  by_cases hne : Nonempty M
  · obtain ⟨x₀⟩ := hne
    have _ : Nonempty M := ⟨x₀⟩
    rw [supDist_of_nonempty]
    exact dist_nonneg.trans (le_ciSup (bddAbove_range_dist h₁ h₂) x₀)
  · simp [supDist, hne]

/-- Pointwise evaluation distance is bounded above by `supDist`. -/
theorem dist_apply_le_supDist (h₁ h₂ : UniformBilateral M) (x : M) :
    dist (h₁ x) (h₂ x) ≤ supDist h₁ h₂ := by
  have _ : Nonempty M := ⟨x⟩
  rw [supDist_of_nonempty]
  exact le_ciSup (bddAbove_range_dist h₁ h₂) x

/-- Upper-bound characterization of `supDist h₁ h₂ ≤ r` for `0 ≤ r`. -/
theorem supDist_le_iff {h₁ h₂ : UniformBilateral M} {r : ℝ} (hr : 0 ≤ r) :
    supDist h₁ h₂ ≤ r ↔ ∀ x : M, dist (h₁ x) (h₂ x) ≤ r := by
  classical
  by_cases hne : Nonempty M
  · let _ := hne
    rw [supDist_of_nonempty]
    exact ciSup_le_iff (bddAbove_range_dist h₁ h₂)
  · simp only [supDist, hne, ↓reduceIte, hr, true_iff]
    exact fun x ↦ (hne ⟨x⟩).elim

/-- Triangle inequality for `supDist`. -/
theorem supDist_triangle (h₁ h₂ h₃ : UniformBilateral M) :
    supDist h₁ h₃ ≤ supDist h₁ h₂ + supDist h₂ h₃ := by
  rw [supDist_le_iff (add_nonneg (supDist_nonneg h₁ h₂) (supDist_nonneg h₂ h₃))]
  intro x
  exact (dist_triangle (h₁ x) (h₂ x) (h₃ x)).trans
    (add_le_add (dist_apply_le_supDist h₁ h₂ x) (dist_apply_le_supDist h₂ h₃ x))

/-- Vanishing of `supDist h₁ h₂` implies `h₁ = h₂`. -/
theorem eq_of_supDist_eq_zero {h₁ h₂ : UniformBilateral M} (H : supDist h₁ h₂ = 0) :
    h₁ = h₂ :=
  ext fun x ↦ dist_le_zero.mp ((dist_apply_le_supDist h₁ h₂ x).trans H.le)

/-- Bilateral uniform metric space structure on `Homeomorph.UniformBilateral M` with
`dist h₁ h₂ = supDist h₁ h₂ + supDist h₁.symm h₂.symm`. -/
noncomputable instance instMetricSpace : MetricSpace (UniformBilateral M) where
  dist h₁ h₂ := supDist h₁ h₂ + supDist h₁.symm h₂.symm
  dist_self h := by simp
  dist_comm h₁ h₂ := by simp [supDist_comm]
  dist_triangle h₁ h₂ h₃ := by
    linarith [supDist_triangle h₁ h₂ h₃, supDist_triangle h₁.symm h₂.symm h₃.symm]
  eq_of_dist_eq_zero {h₁ h₂} H :=
    eq_of_supDist_eq_zero
      (le_antisymm (by linarith [supDist_nonneg h₁.symm h₂.symm]) (supDist_nonneg h₁ h₂))

/-- Definitional formula for the bilateral uniform metric on `UniformBilateral M`. -/
theorem dist_def (h₁ h₂ : UniformBilateral M) :
    dist h₁ h₂ = supDist h₁ h₂ + supDist h₁.symm h₂.symm :=
  rfl

/-- `supDist h₁ h₂` is bounded by the bilateral distance `dist h₁ h₂`. -/
theorem supDist_le_dist (h₁ h₂ : UniformBilateral M) :
    supDist h₁ h₂ ≤ dist h₁ h₂ :=
  le_add_of_nonneg_right (supDist_nonneg h₁.symm h₂.symm)

/-- `supDist h₁.symm h₂.symm` is bounded by the bilateral distance `dist h₁ h₂`. -/
theorem supDist_symm_le_dist (h₁ h₂ : UniformBilateral M) :
    supDist h₁.symm h₂.symm ≤ dist h₁ h₂ :=
  le_add_of_nonneg_left (supDist_nonneg h₁ h₂)

/-- Pointwise evaluation distance `dist (h₁ x) (h₂ x)` is bounded by `dist h₁ h₂`. -/
theorem dist_apply_le_dist (h₁ h₂ : UniformBilateral M) (x : M) :
    dist (h₁ x) (h₂ x) ≤ dist h₁ h₂ :=
  (dist_apply_le_supDist h₁ h₂ x).trans (supDist_le_dist h₁ h₂)

/-- Pointwise inverse evaluation distance `dist (h₁.symm x) (h₂.symm x)` is bounded by
`dist h₁ h₂`. -/
theorem dist_symm_apply_le_dist (h₁ h₂ : UniformBilateral M) (x : M) :
    dist (h₁.symm x) (h₂.symm x) ≤ dist h₁ h₂ :=
  (dist_apply_le_supDist h₁.symm h₂.symm x).trans (supDist_symm_le_dist h₁ h₂)

/-- Boundedness of `M` makes `Homeomorph.UniformBilateral M` a bounded metric space. -/
instance instBoundedSpace : BoundedSpace (UniformBilateral M) := by
  rw [Metric.boundedSpace_iff]
  obtain ⟨C, hC⟩ := Metric.boundedSpace_iff.mp ‹BoundedSpace M›
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine ⟨2 * max C 0, fun h₁ h₂ ↦ ?_⟩
  have h1 : supDist h₁ h₂ ≤ max C 0 :=
    (supDist_le_iff hC0).mpr fun x ↦ (hC (h₁ x) (h₂ x)).trans (le_max_left C 0)
  have h2 : supDist h₁.symm h₂.symm ≤ max C 0 :=
    (supDist_le_iff hC0).mpr fun x ↦ (hC (h₁.symm x) (h₂.symm x)).trans (le_max_left C 0)
  linarith [dist_def h₁ h₂]

/-- Inversion `symm` preserves bilateral uniform distance. -/
@[simp, grind =]
theorem dist_symm_symm (h₁ h₂ : UniformBilateral M) :
    dist h₁.symm h₂.symm = dist h₁ h₂ := by
  simp [dist_def, add_comm]

/-- Inversion `UniformBilateral.symm` is an isometry of the bilateral uniform metric. -/
theorem isometry_symm : Isometry (symm : UniformBilateral M → UniformBilateral M) :=
  Isometry.of_dist_eq dist_symm_symm

/-- Inversion `UniformBilateral.symm` is continuous under the bilateral uniform metric. -/
@[continuity, fun_prop]
theorem continuous_symm : Continuous (symm : UniformBilateral M → UniformBilateral M) :=
  isometry_symm.continuous

/-- When `(M, d)` is a complete bounded metric space, `Homeomorph.UniformBilateral M` is complete
under the bilateral uniform metric. -/
instance instCompleteSpace [CompleteSpace M] : CompleteSpace (UniformBilateral M) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hUnif₁ : UniformCauchySeqOn (fun n (x : M) ↦ u n x) atTop _root_.Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun m hm n hn x _ ↦ (dist_apply_le_dist (u m) (u n) x).trans_lt (hN m hm n hn)⟩
  have hUnif₂ : UniformCauchySeqOn (fun n (x : M) ↦ (u n).symm x) atTop _root_.Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    exact ⟨N, fun m hm n hn x _ ↦
      (dist_symm_apply_le_dist (u m) (u n) x).trans_lt (hN m hm n hn)⟩
  choose f hf_lim using fun x ↦ cauchySeq_tendsto_of_complete (hUnif₁.cauchySeq (mem_univ x))
  choose g hg_lim using fun x ↦ cauchySeq_tendsto_of_complete (hUnif₂.cauchySeq (mem_univ x))
  have hf_cont : Continuous f := by
    simpa using (hUnif₁.tendstoUniformlyOn_of_tendsto fun x _ ↦ hf_lim x).continuousOn
      (.of_forall fun n ↦ (map_continuous (u n)).continuousOn)
  have hg_cont : Continuous g := by
    simpa using (hUnif₂.tendstoUniformlyOn_of_tendsto fun x _ ↦ hg_lim x).continuousOn
      (.of_forall fun n ↦ (map_continuous (u n).symm).continuousOn)
  have hunif_f : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : M, dist (u n x) (f x) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    filter_upwards [eventually_ge_atTop N] with n hn x
    refine le_of_tendsto (Tendsto.dist tendsto_const_nhds (hf_lim x)) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact ((dist_apply_le_dist (u n) (u m) x).trans_lt (hN n hn m hm)).le
  have hunif_g : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : M, dist ((u n).symm x) (g x) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    filter_upwards [eventually_ge_atTop N] with n hn x
    refine le_of_tendsto (Tendsto.dist tendsto_const_nhds (hg_lim x)) ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact ((dist_symm_apply_le_dist (u n) (u m) x).trans_lt (hN n hn m hm)).le
  have hgf : LeftInverse g f := by
    intro x
    have ht₁ : Tendsto (fun n ↦ g (u n x)) atTop (𝓝 (g (f x))) :=
      (hg_cont.tendsto (f x)).comp (hf_lim x)
    have ht₂ : Tendsto (fun n ↦ g (u n x)) atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hunif_g (ε / 2) (half_pos hε)] with n hn
      have hle : dist ((u n).symm (u n x)) (g (u n x)) ≤ ε / 2 := hn (u n x)
      rw [symm_apply_apply, dist_comm] at hle
      exact hle.trans_lt (half_lt_self hε)
    exact tendsto_nhds_unique ht₁ ht₂
  have hfg : RightInverse g f := by
    intro x
    have ht₁ : Tendsto (fun n ↦ f ((u n).symm x)) atTop (𝓝 (f (g x))) :=
      (hf_cont.tendsto (g x)).comp (hg_lim x)
    have ht₂ : Tendsto (fun n ↦ f ((u n).symm x)) atTop (𝓝 x) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hunif_f (ε / 2) (half_pos hε)] with n hn
      have hle : dist (u n ((u n).symm x)) (f ((u n).symm x)) ≤ ε / 2 := hn ((u n).symm x)
      rw [apply_symm_apply, dist_comm] at hle
      exact hle.trans_lt (half_lt_self hε)
    exact tendsto_nhds_unique ht₁ ht₂
  let a : UniformBilateral M :=
    ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
       continuous_toFun := hf_cont, continuous_invFun := hg_cont }⟩
  refine ⟨a, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [hunif_f (ε / 3) hε3, hunif_g (ε / 3) hε3] with n hnf hng
  have hs₁ : supDist (u n) a ≤ ε / 3 := (supDist_le_iff hε3.le).mpr hnf
  have hs₂ : supDist (u n).symm a.symm ≤ ε / 3 := (supDist_le_iff hε3.le).mpr hng
  rw [dist_def]
  linarith

/-- Joint evaluation `(h, c) ↦ h c` is continuous on `UniformBilateral M × M`. -/
@[continuity]
theorem continuous_eval : Continuous (fun p : UniformBilateral M × M ↦ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨h₀, c₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ :=
    Metric.continuousAt_iff.mp (map_continuous h₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2) δ, lt_min (half_pos hε) hδ, ?_⟩
  rintro ⟨h, c⟩ hp
  rw [Prod.dist_eq, max_lt_iff] at hp
  have hh : dist h h₀ < ε / 2 := hp.1.trans_le (min_le_left _ _)
  have hc : dist c c₀ < δ := hp.2.trans_le (min_le_right _ _)
  calc dist (h c) (h₀ c₀)
      ≤ dist (h c) (h₀ c) + dist (h₀ c) (h₀ c₀) := dist_triangle _ _ _
    _ ≤ dist h h₀ + dist (h₀ c) (h₀ c₀) := add_le_add (dist_apply_le_dist h h₀ c) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hh (hδc hc)
    _ = ε := add_halves ε

/-- **Fibered autohomeomorphism**: given a homeomorphism `g : X ≃ₜ Y` and a continuous map
`ψ : X → UniformBilateral M`, the twisted product map `(x, c) ↦ (g x, ψ x c)` is a homeomorphism
`(X × M) ≃ₜ (Y × M)` with inverse `(y, c) ↦ (g.symm y, (ψ (g.symm y)).symm c)`. -/
def fiberedHomeomorph {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (ψ : X → UniformBilateral M) (hψ : Continuous ψ) :
    (X × M) ≃ₜ (Y × M) where
  toFun p := (g p.1, ψ p.1 p.2)
  invFun q := (g.symm q.1, (ψ (g.symm q.1)).symm q.2)
  left_inv p := by
    rcases p with ⟨x, c⟩
    exact Prod.ext (g.symm_apply_apply x) (by simp)
  right_inv q := by
    rcases q with ⟨y, c⟩
    exact Prod.ext (g.apply_symm_apply y) (by simp)
  continuous_toFun :=
    (g.continuous.comp continuous_fst).prodMk
      (continuous_eval.comp ((hψ.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun :=
    (g.symm.continuous.comp continuous_fst).prodMk
      (continuous_eval.comp
        ((continuous_symm.comp (hψ.comp (g.symm.continuous.comp continuous_fst))).prodMk
          continuous_snd))

/-- Forward evaluation of `Homeomorph.UniformBilateral.fiberedHomeomorph`. -/
@[simp, grind =]
theorem fiberedHomeomorph_apply {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (ψ : X → UniformBilateral M) (hψ : Continuous ψ) (p : X × M) :
    fiberedHomeomorph g ψ hψ p = (g p.1, ψ p.1 p.2) :=
  rfl

/-- Inverse evaluation of `Homeomorph.UniformBilateral.fiberedHomeomorph`. -/
@[simp, grind =]
theorem fiberedHomeomorph_symm_apply {X : Type v} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) (ψ : X → UniformBilateral M) (hψ : Continuous ψ) (q : Y × M) :
    (fiberedHomeomorph g ψ hψ).symm q = (g.symm q.1, (ψ (g.symm q.1)).symm q.2) :=
  rfl

/-- **Countable clopen-partition neighborhood lemma**: if `M` is a nonempty Lindelöf
zero-dimensional bounded metric space, then for every `h₀ : UniformBilateral M` and every `ε > 0`
there exist a nonempty countable index type `I : Type u` and a pairwise-disjoint cover
`U : I → Set M` of `M` by nonempty clopen subsets such that every `h : UniformBilateral M` matching
`h₀` setwise on every block (`∀ i, (h : M → M) '' U i = (h₀ : M → M) '' U i`) satisfies
`dist h h₀ < ε`. -/
theorem exists_clopen_partition_dist_lt [ZeroDimensionalSpace M] [LindelofSpace M] [Nonempty M]
    (h₀ : UniformBilateral M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Type u) (_ : Countable I) (_ : Nonempty I) (U : I → Set M),
      (∀ i, IsClopen (U i)) ∧
      (∀ i, (U i).Nonempty) ∧
      Pairwise (Disjoint on U) ∧
      (⋃ i, U i) = _root_.Set.univ ∧
      ∀ h : UniformBilateral M,
        (∀ i, (h : M → M) '' U i = (h₀ : M → M) '' U i) → dist h h₀ < ε := by
  let _ : UltranormalSpace M := ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace
  have hε6 : 0 < ε / 6 := by positivity
  let W : M → Set M := fun x ↦
    Metric.ball x (ε / 6) ∩ (h₀ : M → M) ⁻¹' Metric.ball (h₀ x) (ε / 6)
  have hWo : ∀ x, IsOpen (W x) := fun x ↦
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (map_continuous h₀))
  have hWc : (⋃ x, W x) = _root_.Set.univ := eq_univ_of_forall fun x ↦
    mem_iUnion.mpr ⟨x, ⟨Metric.mem_ball_self hε6, Metric.mem_ball_self hε6⟩⟩
  obtain ⟨I, U, -, hUc, hUne, hUdisj, hUcov, hUW⟩ :=
    UltranormalSpace.exists_pairwiseDisjoint_isClopen_refinement W hWo hWc
  have hI_ne : Nonempty I := by
    obtain ⟨x₀⟩ := ‹Nonempty M›
    obtain ⟨i₀, _⟩ := mem_iUnion.mp (hUcov ▸ mem_univ x₀)
    exact ⟨i₀⟩
  have hI_cnt : Countable I := by
    obtain ⟨t, ht_cnt, ht_cov⟩ :=
      isLindelof_univ.elim_countable_subcover U (fun i ↦ (hUc i).isOpen) (hUcov.symm ▸ Subset.rfl)
    have ht_univ : t = _root_.Set.univ := eq_univ_of_forall fun i ↦ by
      obtain ⟨x, hxi⟩ := hUne i
      obtain ⟨j, hjt, hxj⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
      obtain rfl : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hUdisj hne) hxi hxj
      exact hjt
    exact countable_univ_iff.mp (ht_univ ▸ ht_cnt)
  refine ⟨I, hI_cnt, hI_ne, U, hUc, hUne, hUdisj, hUcov, fun h himg ↦ ?_⟩
  have hε3 : 0 ≤ ε / 3 := by positivity
  have hs₁ : supDist h h₀ ≤ ε / 3 := by
    rw [supDist_le_iff hε3]
    intro y
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hUcov ▸ mem_univ y)
    obtain ⟨x, hxW⟩ := hUW i
    have hyimg : h y ∈ (h₀ : M → M) '' U i := himg i ▸ mem_image_of_mem h hyi
    obtain ⟨z, hzi, hz_eq⟩ := hyimg
    have hy_ball : dist (h₀ y) (h₀ x) < ε / 6 := Metric.mem_ball.mp (hxW hyi).2
    have hz_ball : dist (h₀ z) (h₀ x) < ε / 6 := Metric.mem_ball.mp (hxW hzi).2
    calc dist (h y) (h₀ y)
        = dist (h₀ z) (h₀ y) := by rw [hz_eq]
      _ ≤ dist (h₀ z) (h₀ x) + dist (h₀ x) (h₀ y) := dist_triangle _ _ _
      _ = dist (h₀ z) (h₀ x) + dist (h₀ y) (h₀ x) := by rw [dist_comm (h₀ x) (h₀ y)]
      _ ≤ ε / 6 + ε / 6 := add_le_add hz_ball.le hy_ball.le
      _ = ε / 3 := by ring
  have hs₂ : supDist h.symm h₀.symm ≤ ε / 3 := by
    rw [supDist_le_iff hε3]
    intro w
    let z : M := h₀.symm w
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hUcov ▸ mem_univ z)
    obtain ⟨x, hxW⟩ := hUW i
    have hw_mem : w ∈ (h : M → M) '' U i := by
      rw [himg i]
      exact ⟨z, hzi, apply_symm_apply h₀ w⟩
    obtain ⟨y, hyi, hy_eq⟩ := hw_mem
    have hy_symm : h.symm w = y := by
      rw [← hy_eq, symm_apply_apply]
    have hy_ball : dist y x < ε / 6 := Metric.mem_ball.mp (hxW hyi).1
    have hz_ball : dist z x < ε / 6 := Metric.mem_ball.mp (hxW hzi).1
    calc dist (h.symm w) (h₀.symm w)
        = dist y z := by rw [hy_symm]
      _ ≤ dist y x + dist x z := dist_triangle _ _ _
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ ≤ ε / 6 + ε / 6 := add_le_add hy_ball.le hz_ball.le
      _ = ε / 3 := by ring
  rw [dist_def]
  linarith

end BilateralMetric

section HarmonicWitness

/-- The harmonic compactum `{0} ∪ {1 / (n + 1) | n ∈ ℕ} ⊆ ℝ`: an infinite, non-discrete,
countable, compact, zero-dimensional metric subspace of `ℝ`. -/
noncomputable def harmonicCompactSet : Set ℝ :=
  insert 0 (_root_.Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))

/-- Definitional formula for `Homeomorph.UniformBilateral.harmonicCompactSet`. -/
theorem harmonicCompactSet_def :
    harmonicCompactSet = insert 0 (_root_.Set.range fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) :=
  rfl

/-- Membership characterization for `Homeomorph.UniformBilateral.harmonicCompactSet`. -/
@[simp, grind =]
theorem mem_harmonicCompactSet_iff {x : ℝ} :
    x ∈ harmonicCompactSet ↔ x = 0 ∨ ∃ n : ℕ, 1 / ((n : ℝ) + 1) = x := by
  simp [harmonicCompactSet]

private lemma tendsto_inv_add_one_zero :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hn_pos), div_lt_iff₀ hn_pos]
  have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  nlinarith

private lemma harmonicCompactSet_subset_Icc : harmonicCompactSet ⊆ Set.Icc 0 1 := by
  rintro x (rfl | ⟨n, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩

/-- `harmonicCompactSet` is compact. -/
instance instCompactSpaceHarmonicCompactSet : CompactSpace harmonicCompactSet :=
  isCompact_iff_compactSpace.mp tendsto_inv_add_one_zero.isCompact_insert_range

/-- `harmonicCompactSet` is a bounded metric space. -/
instance instBoundedSpaceHarmonicCompactSet : BoundedSpace harmonicCompactSet := by
  refine Metric.boundedSpace_iff.mpr ⟨1, fun x y ↦ ?_⟩
  have hx := harmonicCompactSet_subset_Icc x.property
  have hy := harmonicCompactSet_subset_Icc y.property
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- `harmonicCompactSet` is nonempty. -/
instance instNonemptyHarmonicCompactSet : Nonempty harmonicCompactSet :=
  ⟨⟨0, Or.inl rfl⟩⟩

/-- `harmonicCompactSet` is zero-dimensional. -/
instance instZeroDimensionalSpaceHarmonicCompactSet : ZeroDimensionalSpace harmonicCompactSet := by
  have hcnt : harmonicCompactSet.Countable := (countable_range _).insert 0
  let _ : Countable harmonicCompactSet := hcnt.to_subtype
  exact inferInstance

/-- Concrete non-discrete infinite metric witness on `harmonicCompactSet`:
`UniformBilateral harmonicCompactSet` is a complete bounded metric space satisfying the countable
clopen-partition neighborhood property. -/
theorem exists_clopen_partition_dist_lt_harmonicCompactSet
    (h₀ : UniformBilateral harmonicCompactSet) {ε : ℝ} (hε : 0 < ε) :
    CompleteSpace (UniformBilateral harmonicCompactSet) ∧
    ∃ (I : Type) (_ : Countable I) (_ : Nonempty I) (U : I → Set harmonicCompactSet),
      (∀ i, IsClopen (U i)) ∧
      (∀ i, (U i).Nonempty) ∧
      Pairwise (Disjoint on U) ∧
      (⋃ i, U i) = _root_.Set.univ ∧
      ∀ h : UniformBilateral harmonicCompactSet,
        (∀ i, (h : harmonicCompactSet → harmonicCompactSet) '' U i =
          (h₀ : harmonicCompactSet → harmonicCompactSet) '' U i) →
          dist h h₀ < ε :=
  ⟨inferInstance, exists_clopen_partition_dist_lt h₀ hε⟩

end HarmonicWitness

end UniformBilateral

end Homeomorph
