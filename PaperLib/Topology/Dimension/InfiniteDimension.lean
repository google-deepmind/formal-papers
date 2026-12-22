module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.PiNat

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.SphereExtension
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.UrysohnsLemma

/-!
# Strongly Countable-Dimensional and Weakly Infinite-Dimensional Spaces

Foundational theory of transfinite / infinite-dimensional topological spaces:
1. **Strongly countable-dimensional spaces (`IsStronglyCountableDim`)**: spaces expressible as a
   countable union of closed subspaces of finite Lebesgue covering dimension, closed-embedding and
   homeomorphism permanence, and the countable closed sum theorem.
2. **Weakly infinite-dimensional spaces (`IsWeaklyInfiniteDim`)**: Alexandrov–Smirnov
   weak infinite-dimensionality, compact finite-stage characterization, closed-embedding and
   homeomorphism permanence, the Eilenberg–Otto closed-subset separator theorem, and the
   proof that every normal strongly countable-dimensional space and every countable union of
   zero-dimensional subspaces in a completely normal space is weakly infinite-dimensional.
3. **Transfinite and infinite-dimensional hierarchy separations**: explicit constructions showing
   that:
   - the one-point compactification of $\bigsqcup_{m \in \mathbb{N}} [0, 1]^m$ is compact
     Hausdorff and strongly countable-dimensional yet fails `HasFiniteCoveringDim`;
   - the eventually-irrational Hilbert cube subspace `EventuallyIrrationalCube` is weakly
     infinite-dimensional yet fails `IsStronglyCountableDim`;
   - the full Hilbert cube $[0, 1]^{\mathbb{N}}$ is not weakly infinite-dimensional.

## Main declarations

- `IsStronglyCountableDim`, `isStronglyCountableDim_def`, `isStronglyCountableDim_iff`,
  `isStronglyCountableDim_of_hasCoveringDimLE`, `isStronglyCountableDim_of_hasFiniteCoveringDim`,
  `Topology.IsClosedEmbedding.isStronglyCountableDim`, `IsClosed.isStronglyCountableDim`,
  `Homeomorph.isStronglyCountableDim_iff`, `Homeomorph.isStronglyCountableDim`,
  `isStronglyCountableDim_of_countable_isClosed_cover`.
- `IsWeaklyInfiniteDim`, `isWeaklyInfiniteDim_def`, `isWeaklyInfiniteDim_iff`,
  `isWeaklyInfiniteDim_iff_exists_fin_iInter_eq_empty`,
  `Topology.IsClosedEmbedding.isWeaklyInfiniteDim`, `IsClosed.isWeaklyInfiniteDim`,
  `Homeomorph.isWeaklyInfiniteDim_iff`, `Homeomorph.isWeaklyInfiniteDim`,
  `HasCoveringDimLE.exists_isOpen_partition_iUnion_superset_of_isClosed`,
  `IsStronglyCountableDim.isWeaklyInfiniteDim`, `HasFiniteCoveringDim.isWeaklyInfiniteDim`,
  `HasCoveringDimLE.isWeaklyInfiniteDim`,
  `IsWeaklyInfiniteDim.of_countable_iUnion_hasCoveringDimLE_zero`.
- `DisjointUnitCubeUnion`, `CompactDisjointUnitCubeSum`,
  `isStronglyCountableDim_compactDisjointUnitCubeSum`,
  `not_hasFiniteCoveringDim_compactDisjointUnitCubeSum`,
  `EventuallyIrrationalCube`, `isWeaklyInfiniteDim_eventuallyIrrationalCube`,
  `not_isStronglyCountableDim_eventuallyIrrationalCube`,
  `HilbertCube`, `not_isWeaklyInfiniteDim_hilbertCube`.

## References

* Arkady Leiderman, Vesko Valov, *On densely defined linear continuous operators between
  function spaces*, arXiv:2609.37271 (2026) (source licensed under CC BY 4.0).
-/

public section

open Function Order Set Filter Topology TopologicalSpace

noncomputable section

section StronglyCountableDim

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- A topological space $X$ is strongly countable-dimensional if it can be expressed as a
countable union $X = \bigcup_{n \in \mathbb{N}} F_n$ of closed subspaces $F_n$, each having
finite Lebesgue covering dimension. -/
@[expose] def IsStronglyCountableDim : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ HasFiniteCoveringDim (F n)) ∧ (⋃ n, F n) = univ

variable (X) in
/-- Definitional formula for `IsStronglyCountableDim`. -/
theorem isStronglyCountableDim_def :
    IsStronglyCountableDim X =
      ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ HasFiniteCoveringDim (F n)) ∧
        (⋃ n, F n) = univ := rfl

/-- Equivalence characterization of `IsStronglyCountableDim`. -/
@[simp, grind =]
theorem isStronglyCountableDim_iff :
    IsStronglyCountableDim X ↔
      ∃ F : ℕ → Set X, (∀ n, IsClosed (F n) ∧ HasFiniteCoveringDim (F n)) ∧
        (⋃ n, F n) = univ := Iff.rfl

/-- Every space satisfying `HasCoveringDimLE X n` is strongly countable-dimensional. -/
theorem isStronglyCountableDim_of_hasCoveringDimLE {n : ℕ} (h : HasCoveringDimLE X n) :
    IsStronglyCountableDim X := by
  refine ⟨fun _ ↦ univ, fun _ ↦ ⟨isClosed_univ, n, ?_⟩, iUnion_const univ⟩
  exact ((Homeomorph.Set.univ X).hasCoveringDimLE n).mpr h

/-- Every space of finite covering dimension is strongly countable-dimensional. -/
theorem isStronglyCountableDim_of_hasFiniteCoveringDim (h : HasFiniteCoveringDim X) :
    IsStronglyCountableDim X := by
  rcases h with ⟨n, hn⟩
  exact isStronglyCountableDim_of_hasCoveringDimLE hn

/-- Every empty space is strongly countable-dimensional. -/
theorem isStronglyCountableDim_of_isEmpty [IsEmpty X] : IsStronglyCountableDim X :=
  ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, ⟨0, fun _k U hUo _ ↦ ⟨U, hUo, fun _ ↦ Subset.rfl,
    eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim, fun x ↦ (IsEmpty.false x).elim⟩⟩⟩,
    eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim⟩

/-- Closed embeddings pull back `IsStronglyCountableDim`. -/
theorem Topology.IsClosedEmbedding.isStronglyCountableDim {f : Y → X} (hf : IsClosedEmbedding f)
    (hX : IsStronglyCountableDim X) : IsStronglyCountableDim Y := by
  rcases hX with ⟨F, hF, hcov⟩
  refine ⟨fun n ↦ f ⁻¹' F n, fun n ↦ ⟨(hF n).1.preimage hf.continuous, ?_⟩, ?_⟩
  · rcases (hF n).2 with ⟨d, hd⟩
    let g : (f ⁻¹' F n) → F n := fun y ↦ ⟨f y.val, y.property⟩
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (hf.continuous.comp continuous_subtypeVal) _
    have hg_inj : Function.Injective g := fun y₁ y₂ h ↦
      Subtype.ext (hf.injective (congr_arg Subtype.val h))
    have hg_closed : IsClosedEmbedding g := by
      refine IsClosedEmbedding.of_continuous_injective_isClosedMap hg_cont hg_inj fun s hs ↦ ?_
      have hsY : IsClosed ((Subtype.val : f ⁻¹' F n → Y) '' s) :=
        ((hF n).1.preimage hf.continuous).isClosedEmbedding_subtypeVal.isClosedMap s hs
      have hsX : IsClosed (f '' ((Subtype.val : f ⁻¹' F n → Y) '' s)) :=
        hf.isClosedMap _ hsY
      have heq : g '' s =
          (Subtype.val : F n → X) ⁻¹' (f '' ((Subtype.val : f ⁻¹' F n → Y) '' s)) := by
        ext ⟨z, hz⟩
        simp only [g, mem_image, mem_preimage]
        constructor
        · rintro ⟨⟨y, hy⟩, hys, h⟩
          exact ⟨y, ⟨⟨y, hy⟩, hys, rfl⟩, congr_arg Subtype.val h⟩
        · rintro ⟨y, ⟨⟨y', hy'⟩, hys, rfl⟩, rfl⟩
          exact ⟨⟨y', hy'⟩, hys, rfl⟩
      exact heq ▸ hsX.preimage continuous_subtypeVal
    exact ⟨d, hg_closed.hasCoveringDimLE (n := d) hd⟩
  · rw [← preimage_iUnion, hcov, preimage_univ]

/-- Closed subsets inherit `IsStronglyCountableDim`. -/
theorem IsClosed.isStronglyCountableDim {s : Set X} (hs : IsClosed s)
    (hX : IsStronglyCountableDim X) : IsStronglyCountableDim s :=
  hs.isClosedEmbedding_subtypeVal.isStronglyCountableDim hX

/-- Homeomorphic spaces have equivalent `IsStronglyCountableDim` properties. -/
protected theorem Homeomorph.isStronglyCountableDim_iff (e : X ≃ₜ Y) :
    IsStronglyCountableDim X ↔ IsStronglyCountableDim Y :=
  ⟨fun h ↦ e.symm.isClosedEmbedding.isStronglyCountableDim h,
    fun h ↦ e.isClosedEmbedding.isStronglyCountableDim h⟩

/-- Homeomorphisms preserve `IsStronglyCountableDim`. -/
protected theorem Homeomorph.isStronglyCountableDim (e : X ≃ₜ Y)
    (h : IsStronglyCountableDim X) : IsStronglyCountableDim Y :=
  e.isStronglyCountableDim_iff.mp h

/-- **Countable closed sum theorem** for `IsStronglyCountableDim`: a countable union of closed
strongly countable-dimensional subspaces is strongly countable-dimensional. -/
theorem isStronglyCountableDim_of_countable_isClosed_cover {ι : Type*} [Countable ι]
    {K : ι → Set X} (hK_closed : ∀ i, IsClosed (K i)) (hK_cov : (⋃ i, K i) = univ)
    (hK_scd : ∀ i, IsStronglyCountableDim (K i)) : IsStronglyCountableDim X := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty X := ⟨fun x ↦ by
      have hx : x ∈ ⋃ i, K i := hK_cov ▸ mem_univ x
      rcases mem_iUnion.mp hx with ⟨i, _⟩; exact IsEmpty.false i⟩
    exact isStronglyCountableDim_of_isEmpty
  · choose F hF_prop hF_cov using hK_scd
    have : Infinite (ι × ℕ) := inferInstance
    let _ := Encodable.ofCountable (ι × ℕ)
    let e : ℕ ≃ ι × ℕ := (Denumerable.ofEncodableOfInfinite (ι × ℕ)).eqv.symm
    let Fn : ℕ → Set X := fun n ↦ (Subtype.val : K (e n).1 → X) '' F (e n).1 (e n).2
    have hFn_closed : ∀ n, IsClosed (Fn n) := fun n ↦
      (hK_closed (e n).1).isClosedEmbedding_subtypeVal.isClosedMap _
        (hF_prop (e n).1 (e n).2).1
    refine ⟨Fn, fun n ↦ ⟨hFn_closed n, ?_⟩, ?_⟩
    · rcases (hF_prop (e n).1 (e n).2).2 with ⟨d, hd⟩
      let inv : Fn n → F (e n).1 (e n).2 :=
        fun x ↦ ⟨x.property.choose, x.property.choose_spec.1⟩
      have hcont1 : Continuous (fun x : Fn n ↦ x.property.choose) :=
        IsInducing.subtypeVal.continuous_iff.mpr
          (continuous_subtypeVal.congr fun x ↦ x.property.choose_spec.2.symm)
      have hinv_cont : Continuous inv := hcont1.subtype_mk _
      have hinv_inj : Function.Injective inv := fun x₁ x₂ h ↦
        Subtype.ext (x₁.property.choose_spec.2.symm.trans
          ((congr_arg (fun y : F (e n).1 (e n).2 ↦ y.val.val) h).trans x₂.property.choose_spec.2))
      have hinv_closed : IsClosedEmbedding inv := by
        refine IsClosedEmbedding.of_continuous_injective_isClosedMap hinv_cont hinv_inj
          fun s hs ↦ ?_
        have hsX : IsClosed ((Subtype.val : Fn n → X) '' s) :=
          (hFn_closed n).isClosedEmbedding_subtypeVal.isClosedMap s hs
        have heq : inv '' s =
            (Subtype.val : F (e n).1 (e n).2 → K (e n).1) ⁻¹'
              ((Subtype.val : K (e n).1 → X) ⁻¹' ((Subtype.val : Fn n → X) '' s)) := by
          ext ⟨⟨z, hzK⟩, hzF⟩
          simp only [mem_image, mem_preimage]
          constructor
          · rintro ⟨x, hxs, h⟩
            exact ⟨x, hxs,
              x.property.choose_spec.2.symm.trans (congr_arg (fun y : F (e n).1
                  (e n).2 ↦ y.val.val) h)⟩
          · rintro ⟨x, hxs, hxz⟩
            refine ⟨x, hxs, Subtype.ext (Subtype.ext (x.property.choose_spec.2.trans hxz))⟩
        exact heq ▸ (hsX.preimage continuous_subtypeVal).preimage continuous_subtypeVal
      exact ⟨d, hinv_closed.hasCoveringDimLE (n := d) hd⟩
    · refine eq_univ_of_forall fun x ↦ ?_
      rcases mem_iUnion.mp (hK_cov ▸ mem_univ x) with ⟨i, hi⟩
      have hxi : (⟨x, hi⟩ : K i) ∈ ⋃ m, F i m := (hF_cov i) ▸ mem_univ (⟨x, hi⟩ : K i)
      rcases mem_iUnion.mp hxi with ⟨m, hm⟩
      let p : ℕ := e.symm (i, m)
      have hp : e p = (i, m) := e.apply_symm_apply (i, m)
      have hxFn : x ∈ Fn p := by
        dsimp only [Fn]
        rw [hp]
        exact ⟨⟨x, hi⟩, hm, rfl⟩
      exact mem_iUnion_of_mem p hxFn

end StronglyCountableDim

section WeaklyInfiniteDim

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- A topological space $X$ is weakly infinite-dimensional (in the sense of Alexandrov–Smirnov)
if every sequence of pairs $(A_n, B_n)_{n \in \mathbb{N}}$ of disjoint closed subsets of $X$
admits partitions $X = U_n \cup V_n \cup W_n$ into pairwise disjoint open sets $U_n \supseteq A_n$,
$V_n \supseteq B_n$ and closed separators $W_n$ such that $\bigcap_{n \in \mathbb{N}} W_n =
\emptyset$. -/
@[expose] def IsWeaklyInfiniteDim : Prop :=
  ∀ (A B : ℕ → Set X),
    (∀ n, IsClosed (A n) ∧ IsClosed (B n) ∧ Disjoint (A n) (B n)) →
    ∃ (U V W : ℕ → Set X),
      (∀ n, IsOpen (U n) ∧ IsOpen (V n) ∧ IsClosed (W n) ∧ A n ⊆ U n ∧ B n ⊆ V n ∧
        Disjoint (U n) (V n) ∧ Disjoint (U n) (W n) ∧ Disjoint (V n) (W n) ∧
        U n ∪ V n ∪ W n = univ) ∧
      (⋂ n, W n) = ∅

variable (X) in
/-- Definitional formula for `IsWeaklyInfiniteDim`. -/
theorem isWeaklyInfiniteDim_def :
    IsWeaklyInfiniteDim X =
      ∀ (A B : ℕ → Set X),
        (∀ n, IsClosed (A n) ∧ IsClosed (B n) ∧ Disjoint (A n) (B n)) →
        ∃ (U V W : ℕ → Set X),
          (∀ n, IsOpen (U n) ∧ IsOpen (V n) ∧ IsClosed (W n) ∧ A n ⊆ U n ∧ B n ⊆ V n ∧
            Disjoint (U n) (V n) ∧ Disjoint (U n) (W n) ∧ Disjoint (V n) (W n) ∧
            U n ∪ V n ∪ W n = univ) ∧
          (⋂ n, W n) = ∅ := rfl

/-- Equivalence characterization of `IsWeaklyInfiniteDim`. -/
@[simp, grind =]
theorem isWeaklyInfiniteDim_iff :
    IsWeaklyInfiniteDim X ↔
      ∀ (A B : ℕ → Set X),
        (∀ n, IsClosed (A n) ∧ IsClosed (B n) ∧ Disjoint (A n) (B n)) →
        ∃ (U V W : ℕ → Set X),
          (∀ n, IsOpen (U n) ∧ IsOpen (V n) ∧ IsClosed (W n) ∧ A n ⊆ U n ∧ B n ⊆ V n ∧
            Disjoint (U n) (V n) ∧ Disjoint (U n) (W n) ∧ Disjoint (V n) (W n) ∧
            U n ∪ V n ∪ W n = univ) ∧
          (⋂ n, W n) = ∅ := Iff.rfl

/-- On a compact space, `IsWeaklyInfiniteDim X` is equivalent to requiring a finite initial
segment of the closed separators $W_n$ to have empty intersection. -/
theorem isWeaklyInfiniteDim_iff_exists_fin_iInter_eq_empty [CompactSpace X] :
    IsWeaklyInfiniteDim X ↔
      ∀ (A B : ℕ → Set X),
        (∀ n, IsClosed (A n) ∧ IsClosed (B n) ∧ Disjoint (A n) (B n)) →
        ∃ (U V W : ℕ → Set X),
          (∀ n, IsOpen (U n) ∧ IsOpen (V n) ∧ IsClosed (W n) ∧ A n ⊆ U n ∧ B n ⊆ V n ∧
            Disjoint (U n) (V n) ∧ Disjoint (U n) (W n) ∧ Disjoint (V n) (W n) ∧
            U n ∪ V n ∪ W n = univ) ∧
          ∃ N : ℕ, (⋂ n : Fin N, W n.val) = ∅ := by
  refine ⟨fun h A B hAB ↦ ?_, fun h A B hAB ↦ ?_⟩
  · obtain ⟨U, V, W, hpart, hinter⟩ := h A B hAB
    obtain ⟨t, ht⟩ := IsCompact.elim_finite_subfamily_closed isCompact_univ W
      (fun n ↦ (hpart n).2.2.1) (by simpa [inter_univ] using hinter)
    rcases t.eq_empty_or_nonempty with rfl | htne
    · refine ⟨U, V, W, hpart, 0, eq_empty_of_forall_notMem fun x _ ↦ ?_⟩
      exact absurd (mem_univ x) (fun hx ↦ ht.le_bot ⟨hx, mem_iInter₂.mpr fun i hi ↦
        (Finset.notMem_empty i hi).elim⟩)
    · let N : ℕ := t.sup id + 1
      refine ⟨U, V, W, hpart, N, eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
      exact ht.le_bot ⟨mem_univ x, mem_iInter₂.mpr fun i hi ↦
        mem_iInter.mp hx ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩⟩
  · obtain ⟨U, V, W, hpart, N, hN⟩ := h A B hAB
    refine ⟨U, V, W, hpart, eq_empty_of_subset_empty fun x hx ↦ ?_⟩
    have hxN : x ∈ ⋂ n : Fin N, W n.val := mem_iInter.mpr fun n ↦ mem_iInter.mp hx n.val
    rw [hN] at hxN
    exact hxN

/-- Every empty space is weakly infinite-dimensional. -/
theorem isWeaklyInfiniteDim_of_isEmpty [IsEmpty X] : IsWeaklyInfiniteDim X :=
  fun _ _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ ∅, fun _ ↦ univ, fun _ ↦
    ⟨isOpen_empty, isOpen_empty, isClosed_univ,
      fun x _ ↦ (IsEmpty.false x).elim, fun x _ ↦ (IsEmpty.false x).elim,
      disjoint_bot_left, disjoint_bot_left, disjoint_bot_left,
      eq_univ_of_forall fun x ↦ (IsEmpty.false x).elim⟩,
    eq_empty_of_forall_notMem fun x _ ↦ IsEmpty.false x⟩

/-- Closed embeddings pull back `IsWeaklyInfiniteDim`. -/
theorem Topology.IsClosedEmbedding.isWeaklyInfiniteDim {f : Y → X} (hf : IsClosedEmbedding f)
    (hX : IsWeaklyInfiniteDim X) : IsWeaklyInfiniteDim Y := by
  intro A B hAB
  obtain ⟨U, V, W, hpart, hinter⟩ := hX (fun n ↦ f '' A n) (fun n ↦ f '' B n) fun n ↦
    ⟨hf.isClosed_iff_image_isClosed.mp (hAB n).1,
      hf.isClosed_iff_image_isClosed.mp (hAB n).2.1,
      Set.disjoint_image_of_injective hf.injective (hAB n).2.2⟩
  refine ⟨fun n ↦ f ⁻¹' U n, fun n ↦ f ⁻¹' V n, fun n ↦ f ⁻¹' W n, fun n ↦ ?_, ?_⟩
  · refine ⟨(hpart n).1.preimage hf.continuous, (hpart n).2.1.preimage hf.continuous,
      (hpart n).2.2.1.preimage hf.continuous, image_subset_iff.mp (hpart n).2.2.2.1,
      image_subset_iff.mp (hpart n).2.2.2.2.1,
      (hpart n).2.2.2.2.2.1.preimage f, (hpart n).2.2.2.2.2.2.1.preimage f,
      (hpart n).2.2.2.2.2.2.2.1.preimage f, ?_⟩
    rw [← preimage_union, ← preimage_union, (hpart n).2.2.2.2.2.2.2.2, preimage_univ]
  · rw [← preimage_iInter, hinter, preimage_empty]

/-- Closed subsets inherit `IsWeaklyInfiniteDim`. -/
theorem IsClosed.isWeaklyInfiniteDim {s : Set X} (hs : IsClosed s)
    (hX : IsWeaklyInfiniteDim X) : IsWeaklyInfiniteDim s :=
  hs.isClosedEmbedding_subtypeVal.isWeaklyInfiniteDim hX

/-- Homeomorphic spaces have equivalent `IsWeaklyInfiniteDim` properties. -/
protected theorem Homeomorph.isWeaklyInfiniteDim_iff (e : X ≃ₜ Y) :
    IsWeaklyInfiniteDim X ↔ IsWeaklyInfiniteDim Y :=
  ⟨fun h ↦ e.symm.isClosedEmbedding.isWeaklyInfiniteDim h,
    fun h ↦ e.isClosedEmbedding.isWeaklyInfiniteDim h⟩

/-- Homeomorphisms preserve `IsWeaklyInfiniteDim`. -/
protected theorem Homeomorph.isWeaklyInfiniteDim (e : X ≃ₜ Y)
    (h : IsWeaklyInfiniteDim X) : IsWeaklyInfiniteDim Y :=
  e.isWeaklyInfiniteDim_iff.mp h

end WeaklyInfiniteDim

section NormalAndCompletelyNormalCriteria

variable {X : Type*} [TopologicalSpace X]

private lemma exists_isOpen_disjoint_closure_pair [NormalSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint (closure U) (closure V) := by
  obtain ⟨U, hUo, hAU, hclU⟩ :=
    normal_exists_closure_subset hA hB.isOpen_compl hAB.subset_compl_right
  have hBcl : B ⊆ (closure U)ᶜ := fun x hxB hxU ↦ hclU hxU hxB
  obtain ⟨V, hVo, hBV, hclV⟩ :=
    normal_exists_closure_subset hB isClosed_closure.isOpen_compl hBcl
  exact ⟨U, V, hUo, hVo, hAU, hBV, Set.disjoint_left.mpr fun x hxU hxV ↦ hclV hxV hxU⟩

/-- **Eilenberg–Otto closed-subset separator theorem**: in a normal space $X$, if $F \subseteq X$
is closed with `HasCoveringDimLE F d` and $(A_i, B_i)_{i : \mathrm{Fin}(d+1)}$ are $d + 1$
pairs of disjoint closed subsets of $X$, then there exist open sets $U_i \supseteq A_i$ and
$V_i \supseteq B_i$ in $X$ with `Disjoint (U i) (V i)` such that
$F \subseteq \bigcup_{i : \mathrm{Fin}(d+1)} (U_i \cup V_i)$. -/
theorem HasCoveringDimLE.exists_isOpen_partition_iUnion_superset_of_isClosed [NormalSpace X]
    {F : Set X} (hF : IsClosed F) {d : ℕ} (hF_dim : HasCoveringDimLE F d)
    (A B : Fin (d + 1) → Set X)
    (hAB : ∀ i, IsClosed (A i) ∧ IsClosed (B i) ∧ Disjoint (A i) (B i)) :
    ∃ U V : Fin (d + 1) → Set X,
      (∀ i, IsOpen (U i) ∧ IsOpen (V i) ∧ A i ⊆ U i ∧ B i ⊆ V i ∧ Disjoint (U i) (V i)) ∧
      F ⊆ ⋃ i, U i ∪ V i := by
  let _ : NormalSpace F := hF.isClosedEmbedding_subtypeVal.normalSpace
  let AF : Fin (d + 1) → Set F := fun i ↦ (Subtype.val : F → X) ⁻¹' A i
  let BF : Fin (d + 1) → Set F := fun i ↦ (Subtype.val : F → X) ⁻¹' B i
  have hAF : ∀ i, IsClosed (AF i) := fun i ↦ (hAB i).1.preimage continuous_subtypeVal
  have hBF : ∀ i, IsClosed (BF i) := fun i ↦ (hAB i).2.1.preimage continuous_subtypeVal
  have hABF : ∀ i, Disjoint (AF i) (BF i) := fun i ↦ (hAB i).2.2.preimage Subtype.val
  have hex_g : ∀ i : Fin (d + 1), ∃ g : C(F, ℝ), EqOn g 0 (AF i) ∧ EqOn g 1 (BF i) ∧
      ∀ y, g y ∈ Icc (0 : ℝ) 1 :=
    fun i ↦ exists_continuous_zero_one_of_isClosed (hAF i) (hBF i) (hABF i)
  choose g hgA hgB hg01 using hex_g
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let h : F → E := fun y ↦ WithLp.toLp 2 fun i ↦ 2 * g i y - 1
  have hh_cont : Continuous h :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) ↦ ℝ)).comp <|
      continuous_pi fun i ↦ (continuous_const.mul (g i).continuous).sub continuous_const
  let C : Set F := ⋃ i, AF i ∪ BF i
  have hC_closed : IsClosed C := isClosed_iUnion_of_finite fun i ↦ (hAF i).union (hBF i)
  have hh_ne : ∀ y ∈ C, h y ≠ 0 := by
    rintro y hy h0
    rcases mem_iUnion.mp hy with ⟨i, hi | hi⟩
    · have hci := congr_arg (fun v : E ↦ v i) h0
      have hgi : g i y = 0 := hgA i hi
      simp only [h, hgi, PiLp.zero_apply] at hci
      norm_num at hci
    · have hci := congr_arg (fun v : E ↦ v i) h0
      have hgi : g i y = 1 := hgB i hi
      simp only [h, hgi, PiLp.zero_apply] at hci
      norm_num at hci
  let φ : C → Metric.sphere (0 : E) 1 := fun y ↦
    ⟨‖h y.val‖⁻¹ • h y.val, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr
          (hh_ne y.val y.property))]⟩
  have hφ_cont : Continuous φ := Continuous.subtype_mk
    (((hh_cont.comp continuous_subtypeVal).norm.inv₀ fun y ↦
      norm_ne_zero_iff.mpr (hh_ne y.val y.property)).smul (hh_cont.comp continuous_subtypeVal)) _
  obtain ⟨Φ, hΦ_cont, hΦ_eq⟩ := hF_dim.exists_continuous_sphere_extension hC_closed hφ_cont
  let UF : Fin (d + 1) → Set F := fun i ↦ {y : F | (Φ y).val i < 0}
  let VF : Fin (d + 1) → Set F := fun i ↦ {y : F | 0 < (Φ y).val i}
  have hUF_open : ∀ i, IsOpen (UF i) := fun i ↦
    isOpen_lt ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal |>.comp hΦ_cont)
      continuous_const
  have hVF_open : ∀ i, IsOpen (VF i) := fun i ↦
    isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal |>.comp hΦ_cont)
  have hUVF_disj : ∀ i, Disjoint (UF i) (VF i) := fun i ↦
    Set.disjoint_left.mpr fun y (hyU : (Φ y).val i < 0) (hyV : 0 < (Φ y).val i) ↦ lt_asymm hyU hyV
  have hAUF : ∀ i, AF i ⊆ UF i := fun i y hy ↦ by
    have hyC : y ∈ C := mem_iUnion.mpr ⟨i, Or.inl hy⟩
    have h1 : (Φ y).val i = ‖h y‖⁻¹ * (2 * g i y - 1) :=
      congr_arg (fun p : Metric.sphere (0 : E) 1 ↦ p.val i) (hΦ_eq ⟨y, hyC⟩)
    have hgi : g i y = 0 := hgA i hy
    have h2 : (Φ y).val i = -‖h y‖⁻¹ := by
      rw [h1, hgi]
      ring
    have hpos : 0 < ‖h y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hh_ne y hyC))
    change (Φ y).val i < 0
    linarith
  have hBVF : ∀ i, BF i ⊆ VF i := fun i y hy ↦ by
    have hyC : y ∈ C := mem_iUnion.mpr ⟨i, Or.inr hy⟩
    have h1 : (Φ y).val i = ‖h y‖⁻¹ * (2 * g i y - 1) :=
      congr_arg (fun p : Metric.sphere (0 : E) 1 ↦ p.val i) (hΦ_eq ⟨y, hyC⟩)
    have hgi : g i y = 1 := hgB i hy
    have h2 : (Φ y).val i = ‖h y‖⁻¹ := by
      rw [h1, hgi]
      ring
    have hpos : 0 < ‖h y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hh_ne y hyC))
    change 0 < (Φ y).val i
    linarith
  have hUVF_cov : (⋃ i, UF i ∪ VF i) = univ := eq_univ_of_forall fun y ↦ by
    have hne : (Φ y).val ≠ 0 := by
      intro h0
      have hn : ‖(Φ y).val‖ = 1 := mem_sphere_zero_iff_norm.mp (Φ y).property
      rw [h0, norm_zero] at hn
      norm_num at hn
    obtain ⟨i, hi⟩ : ∃ i, (Φ y).val i ≠ 0 := by
      by_contra hall
      apply hne
      ext i
      by_contra hi
      exact hall ⟨i, hi⟩
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact mem_iUnion.mpr ⟨i, Or.inl hlt⟩
    · exact mem_iUnion.mpr ⟨i, Or.inr hgt⟩
  let G : Fin (d + 1) × Bool → Set F := fun p ↦ cond p.2 (UF p.1) (VF p.1)
  have hG_open : ∀ p, IsOpen (G p) := fun ⟨i, b⟩ ↦ by cases b <;> simp [G, hUF_open, hVF_open]
  have hG_cov : (⋃ p, G p) = univ := eq_univ_of_forall fun y ↦ by
    rcases mem_iUnion.mp (hUVF_cov ▸ mem_univ y) with ⟨i, hy | hy⟩
    · exact mem_iUnion.mpr ⟨(i, true), hy⟩
    · exact mem_iUnion.mpr ⟨(i, false), hy⟩
  obtain ⟨H, hH_open, -, hH_cov, -, hH_cl⟩ :=
    exists_pointFinite_open_closure_subset hG_open (pointFinite_of_finite G) hG_cov
  let K : Fin (d + 1) → Set X := fun i ↦
    A i ∪ (Subtype.val : F → X) '' closure (H (i, true))
  let L : Fin (d + 1) → Set X := fun i ↦
    B i ∪ (Subtype.val : F → X) '' closure (H (i, false))
  have hK_closed : ∀ i, IsClosed (K i) := fun i ↦
    (hAB i).1.union (hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure)
  have hL_closed : ∀ i, IsClosed (L i) := fun i ↦
    (hAB i).2.1.union (hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure)
  have hKL_disj : ∀ i, Disjoint (K i) (L i) := fun i ↦ Set.disjoint_left.mpr fun x hxK hxL ↦ by
    rcases hxK with hxA | ⟨y, hyH, rfl⟩
    · rcases hxL with hxB | ⟨y, hyH, rfl⟩
      · exact (hAB i).2.2.le_bot ⟨hxA, hxB⟩
      · exact (hUVF_disj i).le_bot ⟨hAUF i hxA, hH_cl (i, false) hyH⟩
    · rcases hxL with hxB | ⟨z, hzH, hz⟩
      · exact (hUVF_disj i).le_bot ⟨hH_cl (i, true) hyH, hBVF i hxB⟩
      · have hyz : y = z := Subtype.ext hz.symm
        subst hyz
        exact (hUVF_disj i).le_bot ⟨hH_cl (i, true) hyH, hH_cl (i, false) hzH⟩
  choose U V hUo hVo hKU hLV hUV using
    fun i ↦ normal_separation (hK_closed i) (hL_closed i) (hKL_disj i)
  refine ⟨U, V, fun i ↦ ⟨hUo i, hVo i, subset_union_left.trans (hKU i),
    subset_union_left.trans (hLV i), hUV i⟩, fun x hxF ↦ ?_⟩
  rcases mem_iUnion.mp (hH_cov ▸ mem_univ (⟨x, hxF⟩ : F)) with ⟨⟨i, b⟩, hyH⟩
  cases b
  · exact mem_iUnion.mpr ⟨i, Or.inr <| hLV i <| Or.inr ⟨⟨x, hxF⟩, subset_closure hyH, rfl⟩⟩
  · exact mem_iUnion.mpr ⟨i, Or.inl <| hKU i <| Or.inr ⟨⟨x, hxF⟩, subset_closure hyH, rfl⟩⟩

private noncomputable def natBlockStart (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => natBlockStart d m + (d m + 1)

private lemma natBlockStart_lt_succ (d : ℕ → ℕ) (m : ℕ) :
    natBlockStart d m < natBlockStart d (m + 1) := by
  simp [natBlockStart]

private lemma natBlockStart_mono (d : ℕ → ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    natBlockStart d m₁ ≤ natBlockStart d m₂ := by
  induction m₂ with
  | zero =>
    have hm₁ : m₁ = 0 := Nat.le_zero.mp h
    subst hm₁
    exact le_rfl
  | succ m₂ ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le h)) with hlt | rfl
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (natBlockStart_lt_succ d m₂).le
    · exact le_rfl

private noncomputable def natBlock (d : ℕ → ℕ) (p : Σ m : ℕ, Fin (d m + 1)) : ℕ :=
  natBlockStart d p.1 + p.2.val

private lemma natBlock_injective (d : ℕ → ℕ) : Function.Injective (natBlock d) := by
  rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h
  dsimp only [natBlock] at h
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have hle : natBlockStart d m₁ + (d m₁ + 1) ≤ natBlockStart d m₂ :=
      natBlockStart_mono d (Nat.succ_le_of_lt hlt)
    have h1 : k₁.val ≤ d m₁ := Nat.lt_succ_iff.mp k₁.isLt
    omega
  · have hk : k₁.val = k₂.val := by omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hk))
  · have hle : natBlockStart d m₂ + (d m₂ + 1) ≤ natBlockStart d m₁ :=
      natBlockStart_mono d (Nat.succ_le_of_lt hgt)
    have h1 : k₂.val ≤ d m₂ := Nat.lt_succ_iff.mp k₂.isLt
    omega

private lemma exists_natBlock_eq (d : ℕ → ℕ) (n : ℕ) :
    ∃ p : Σ m : ℕ, Fin (d m + 1), natBlock d p = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hex : ∃ m : ℕ, n < natBlockStart d (m + 1) := by
      have hle : ∀ m : ℕ, m ≤ natBlockStart d m := by
        intro m; induction m with
        | zero => simp [natBlockStart]
        | succ m ihm => simp [natBlockStart]; omega
      exact ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hle (n + 1))⟩
    classical
    let m := Nat.find hex
    have hm_lt : n < natBlockStart d (m + 1) := Nat.find_spec hex
    have hm_ge : natBlockStart d m ≤ n := by
      by_cases hm0 : m = 0
      · rw [hm0]; simp [natBlockStart]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        have hnot := Nat.find_min hex (hk ▸ Nat.lt_succ_self k)
        rw [hk]
        exact not_lt.mp hnot
    have hk_lt : n - natBlockStart d m < d m + 1 := by
      have hdef : natBlockStart d (m + 1) = natBlockStart d m + (d m + 1) := rfl
      omega
    exact ⟨⟨m, ⟨n - natBlockStart d m, hk_lt⟩⟩, Nat.add_sub_cancel' hm_ge⟩

/-- **Strongly countable-dimensional spaces are weakly infinite-dimensional**: every normal
strongly countable-dimensional topological space $X$ satisfies `IsWeaklyInfiniteDim X`. -/
theorem IsStronglyCountableDim.isWeaklyInfiniteDim [NormalSpace X]
    (hX : IsStronglyCountableDim X) : IsWeaklyInfiniteDim X := by
  rcases hX with ⟨F, hF, hcov⟩
  choose d hd using fun m ↦ (hF m).2
  intro A B hAB
  have hsep : ∀ m : ℕ, ∃ U V : Fin (d m + 1) → Set X,
      (∀ k : Fin (d m + 1), IsOpen (U k) ∧ IsOpen (V k) ∧
        A (natBlock d ⟨m, k⟩) ⊆ U k ∧ B (natBlock d ⟨m, k⟩) ⊆ V k ∧
        Disjoint (U k) (V k)) ∧
      F m ⊆ ⋃ k : Fin (d m + 1), U k ∪ V k := fun m ↦
    (hd m).exists_isOpen_partition_iUnion_superset_of_isClosed (hF m).1
      (fun k ↦ A (natBlock d ⟨m, k⟩)) (fun k ↦ B (natBlock d ⟨m, k⟩))
      fun k ↦ hAB (natBlock d ⟨m, k⟩)
  choose Um Vm hUmVm hFm using hsep
  let U : ℕ → Set X := fun n ↦
    Um (exists_natBlock_eq d n).choose.1 (exists_natBlock_eq d n).choose.2
  let V : ℕ → Set X := fun n ↦
    Vm (exists_natBlock_eq d n).choose.1 (exists_natBlock_eq d n).choose.2
  let W : ℕ → Set X := fun n ↦ (U n ∪ V n)ᶜ
  refine ⟨U, V, W, fun n ↦ ?_, eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  · let p := (exists_natBlock_eq d n).choose
    have hnprop := hUmVm p.1 p.2
    have hAn : A n ⊆ U n := by
      dsimp only [U]
      have hspec := (exists_natBlock_eq d n).choose_spec
      have hmem := (hUmVm p.1 p.2).2.2.1
      conv_lhs => rw [← hspec]
      exact hmem
    have hBn : B n ⊆ V n := by
      dsimp only [V]
      have hspec := (exists_natBlock_eq d n).choose_spec
      have hmem := (hUmVm p.1 p.2).2.2.2.1
      conv_lhs => rw [← hspec]
      exact hmem
    refine ⟨hnprop.1, hnprop.2.1, (hnprop.1.union hnprop.2.1).isClosed_compl,
      hAn, hBn, hnprop.2.2.2.2,
      disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_left),
      disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_right),
      union_compl_self _⟩
  · rcases mem_iUnion.mp (hcov ▸ mem_univ x) with ⟨m, hxFm⟩
    rcases mem_iUnion.mp (hFm m hxFm) with ⟨k, hxUV⟩
    let n := natBlock d ⟨m, k⟩
    have hpeq : (exists_natBlock_eq d n).choose = (⟨m, k⟩ : Σ m', Fin (d m' + 1)) :=
      natBlock_injective d (exists_natBlock_eq d n).choose_spec
    have hUeq : U n = Um m k := by dsimp only [U]; rw [hpeq]
    have hVeq : V n = Vm m k := by dsimp only [V]; rw [hpeq]
    exact (mem_iInter.mp hx n) (by rwa [hUeq, hVeq])

/-- Every normal space of finite covering dimension is weakly infinite-dimensional. -/
theorem HasFiniteCoveringDim.isWeaklyInfiniteDim [NormalSpace X]
    (hX : HasFiniteCoveringDim X) : IsWeaklyInfiniteDim X :=
  (isStronglyCountableDim_of_hasFiniteCoveringDim hX).isWeaklyInfiniteDim

/-- Every normal space satisfying `HasCoveringDimLE X n` is weakly infinite-dimensional. -/
theorem HasCoveringDimLE.isWeaklyInfiniteDim [NormalSpace X] {n : ℕ}
    (hX : HasCoveringDimLE X n) : IsWeaklyInfiniteDim X :=
  (isStronglyCountableDim_of_hasCoveringDimLE hX).isWeaklyInfiniteDim

private lemma exists_isOpen_partition_superset_of_hasCoveringDimLE_zero [CompletelyNormalSpace X]
    {E : Set X} (hE : HasCoveringDimLE E 0) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V ∧ E ⊆ U ∪ V := by
  obtain ⟨WA, WB, hWAo, hWBo, hAWA, hBWB, hWAWB⟩ := exists_isOpen_disjoint_closure_pair hA hB hAB
  let AF : Set E := (Subtype.val : E → X) ⁻¹' closure WA
  let BF : Set E := (Subtype.val : E → X) ⁻¹' closure WB
  have hAFBF : Disjoint AF BF := hWAWB.preimage Subtype.val
  obtain ⟨U', hU'o, hU'sub, hUV'cov, hUV'card⟩ := (hE : HasCoveringDimLT E 1) 2
    ![BFᶜ, AFᶜ]
    (fun i ↦ by
      fin_cases i
      · exact (isClosed_closure.preimage continuous_subtypeVal).isOpen_compl
      · exact (isClosed_closure.preimage continuous_subtypeVal).isOpen_compl)
    (eq_univ_of_forall fun y ↦ by
      by_cases hy : y ∈ BF
      · exact mem_iUnion.mpr ⟨1, fun hyA ↦ hAFBF.le_bot ⟨hyA, hy⟩⟩
      · exact mem_iUnion.mpr ⟨0, hy⟩)
  have hU'disj : Disjoint (U' 0) (U' 1) := Set.disjoint_left.mpr fun y hy0 hy1 ↦ by
    have hcard := hUV'card y
    have hsub : ({0, 1} : Set (Fin 2)) ⊆ {i : Fin 2 | y ∈ U' i} := fun i hi ↦ by
      rcases hi with rfl | rfl <;> assumption
    have h2 : (2 : ℕ) ≤ {i : Fin 2 | y ∈ U' i}.ncard := by
      simpa using Set.ncard_le_ncard hsub
    omega
  let U₀ : Set X := (Subtype.val : E → X) '' U' 0
  let V₀ : Set X := (Subtype.val : E → X) '' U' 1
  have hU₀V₀ : Disjoint U₀ V₀ := Set.disjoint_image_of_injective Subtype.val_injective hU'disj
  have hclU₀V₀ : Disjoint (closure U₀) V₀ := Set.disjoint_left.mpr fun x hxcl hxV ↦ by
    rcases hxV with ⟨y, hyV, rfl⟩
    have hycl : y ∈ closure (U' 0) :=
      IsInducing.subtypeVal.closure_eq_preimage_closure_image (U' 0) ▸ hxcl
    exact ((hU'o 1).isClosed_compl.closure_subset_iff.mpr hU'disj.subset_compl_right hycl) hyV
  have hU₀clV₀ : Disjoint U₀ (closure V₀) := Set.disjoint_left.mpr fun x hxU hxcl ↦ by
    rcases hxU with ⟨y, hyU, rfl⟩
    have hycl : y ∈ closure (U' 1) :=
      IsInducing.subtypeVal.closure_eq_preimage_closure_image (U' 1) ▸ hxcl
    exact ((hU'o 0).isClosed_compl.closure_subset_iff.mpr hU'disj.symm.subset_compl_right hycl) hyU
  have hU₀WB : Disjoint U₀ WB := Set.disjoint_left.mpr fun _ hxU hyWB ↦ by
    rcases hxU with ⟨y, hy0, rfl⟩
    exact hU'sub 0 hy0 (subset_closure hyWB)
  have hV₀WA : Disjoint V₀ WA := Set.disjoint_left.mpr fun _ hxV hyWA ↦ by
    rcases hxV with ⟨y, hy1, rfl⟩
    exact hU'sub 1 hy1 (subset_closure hyWA)
  have hclU₀B : Disjoint (closure U₀) B := Set.disjoint_left.mpr fun _ hxcl hxB ↦
    (hWBo.isClosed_compl.closure_subset_iff.mpr hU₀WB.subset_compl_right hxcl) (hBWB hxB)
  have hAclV₀ : Disjoint A (closure V₀) := Set.disjoint_left.mpr fun _ hxA hxcl ↦
    (hWAo.isClosed_compl.closure_subset_iff.mpr hV₀WA.subset_compl_right hxcl) (hAWA hxA)
  have hsep1 : Disjoint (closure (A ∪ U₀)) (B ∪ V₀) := by
    rw [closure_union, hA.closure_eq, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    refine ⟨⟨hAB, Set.disjoint_left.mpr fun _ hxA hxV ↦ by
      rcases hxV with ⟨y, hy1, rfl⟩
      exact hU'sub 1 hy1 (subset_closure (hAWA hxA))⟩, ⟨hclU₀B, hclU₀V₀⟩⟩
  have hsep2 : Disjoint (A ∪ U₀) (closure (B ∪ V₀)) := by
    rw [closure_union, hB.closure_eq, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    refine ⟨⟨hAB, hAclV₀⟩, ⟨Set.disjoint_left.mpr fun _ hxU hxB ↦ by
      rcases hxU with ⟨y, hy0, rfl⟩
      exact hU'sub 0 hy0 (subset_closure (hBWB hxB)), hU₀clV₀⟩⟩
  obtain ⟨P₀, hP₀_nhds, Q₀, hQ₀_nhds, hP₀Q₀_disj⟩ :=
    Filter.disjoint_iff.mp (completely_normal hsep1 hsep2)
  obtain ⟨P, hPo, hAU₀P, hPP₀⟩ := mem_nhdsSet_iff_exists.mp hP₀_nhds
  obtain ⟨Q, hQo, hBV₀Q, hQQ₀⟩ := mem_nhdsSet_iff_exists.mp hQ₀_nhds
  refine ⟨P, Q, hPo, hQo, subset_union_left.trans hAU₀P, subset_union_left.trans hBV₀Q,
    hP₀Q₀_disj.mono hPP₀ hQQ₀, fun x hxE ↦ ?_⟩
  rcases mem_iUnion.mp (hUV'cov ▸ mem_univ (⟨x, hxE⟩ : E)) with ⟨i, hi⟩
  fin_cases i
  · exact Or.inl (hAU₀P (Or.inr ⟨⟨x, hxE⟩, hi, rfl⟩))
  · exact Or.inr (hBV₀Q (Or.inr ⟨⟨x, hxE⟩, hi, rfl⟩))

/-- Every countable union of zero-dimensional subspaces in a completely normal space is weakly
infinite-dimensional. -/
theorem IsWeaklyInfiniteDim.of_countable_iUnion_hasCoveringDimLE_zero [CompletelyNormalSpace X]
    {ι : Type*} [Countable ι] {E : ι → Set X} (hE_cov : (⋃ i, E i) = univ)
    (hE_dim : ∀ i, HasCoveringDimLE (E i) 0) : IsWeaklyInfiniteDim X := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : IsEmpty X := ⟨fun x ↦ by
      rcases mem_iUnion.mp (hE_cov ▸ mem_univ x) with ⟨i, _⟩; exact IsEmpty.false i⟩
    exact isWeaklyInfiniteDim_of_isEmpty
  · have : Infinite (ι × ℕ) := inferInstance
    let _ := Encodable.ofCountable (ι × ℕ)
    let e : ℕ ≃ ι × ℕ := (Denumerable.ofEncodableOfInfinite (ι × ℕ)).eqv.symm
    let f : ℕ → ι := fun n ↦ (e n).1
    have hf : Function.Surjective f := fun i ↦ ⟨e.symm (i, 0), by simp [f]⟩
    intro A B hAB
    have hsep : ∀ n : ℕ, ∃ U V : Set X,
        IsOpen U ∧ IsOpen V ∧ A n ⊆ U ∧ B n ⊆ V ∧ Disjoint U V ∧ E (f n) ⊆ U ∪ V :=
      fun n ↦ exists_isOpen_partition_superset_of_hasCoveringDimLE_zero (hE_dim (f n))
        (hAB n).1 (hAB n).2.1 (hAB n).2.2
    choose U V hUo hVo hAU hBV hUV hEU using hsep
    refine ⟨U, V, fun n ↦ (U n ∪ V n)ᶜ, fun n ↦
      ⟨hUo n, hVo n, (hUo n |>.union (hVo n)).isClosed_compl, hAU n, hBV n, hUV n,
        disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_left),
        disjoint_compl_right.mono_right (Set.compl_subset_compl.mpr subset_union_right),
        union_compl_self _⟩,
      eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
    rcases mem_iUnion.mp (hE_cov ▸ mem_univ x) with ⟨i, hxE⟩
    obtain ⟨n, rfl⟩ := hf i
    exact (mem_iInter.mp hx n) (hEU n hxE)

end NormalAndCompletelyNormalCriteria

section HierarchySeparations

/-- Disjoint union $\bigsqcup_{m \in \mathbb{N}} [0, 1]^m$ of all finite-dimensional unit cubes. -/
abbrev DisjointUnitCubeUnion : Type := (m : ℕ) × (Fin m → Icc (0 : ℝ) 1)

/-- The one-point compactification of $\bigsqcup_{m \in \mathbb{N}} [0, 1]^m$, a compact Hausdorff
space that is strongly countable-dimensional yet fails `HasFiniteCoveringDim`. -/
abbrev CompactDisjointUnitCubeSum : Type := OnePoint DisjointUnitCubeUnion

private def cubePieceHomeomorph (m : ℕ) :
    (Fin m → Icc (0 : ℝ) 1) ≃ₜ Icc (0 : Fin m → ℝ) 1 where
  toFun x := ⟨fun i ↦ (x i).val, fun i ↦ (x i).property.1, fun i ↦ (x i).property.2⟩
  invFun y := fun i ↦ ⟨y.val i, y.property.1 i, y.property.2 i⟩
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl
  continuous_toFun :=
    (continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i)).subtype_mk _
  continuous_invFun :=
    continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtypeVal).subtype_mk _

private lemma locallyCompactSpace_disjointUnitCubeUnion :
    LocallyCompactSpace DisjointUnitCubeUnion := by
  refine LocallyCompactSpace.mk fun ⟨m, x⟩ U hU ↦ ?_
  have hU' : Sigma.mk m ⁻¹' U ∈ nhds x := (continuous_sigmaMk (i := m)).continuousAt hU
  obtain ⟨K₀, hK₀_nhds, hK₀_closed, hK₀_sub⟩ := exists_mem_nhds_isClosed_subset hU'
  have hK₀_comp : IsCompact K₀ :=
    isCompact_univ.of_isClosed_subset hK₀_closed (subset_univ _)
  obtain ⟨V₀, hV₀_sub, hV₀_open, hxV₀⟩ := _root_.mem_nhds_iff.mp hK₀_nhds
  let φm : (Fin m → Icc (0 : ℝ) 1) → DisjointUnitCubeUnion :=
    @Sigma.mk ℕ (fun k ↦ Fin k → Icc (0 : ℝ) 1) m
  have hφm_cont : Continuous φm :=
    @continuous_sigmaMk ℕ (fun k ↦ Fin k → Icc (0 : ℝ) 1) _ m
  refine ⟨φm '' K₀, ?_, image_subset_iff.mpr hK₀_sub, hK₀_comp.image hφm_cont⟩
  rw [_root_.mem_nhds_iff]
  refine ⟨φm '' V₀, image_mono hV₀_sub, ?_, ⟨x, hxV₀, rfl⟩⟩
  rw [isOpen_sigma_iff]
  intro m'
  by_cases hm : m' = m
  · subst hm
    have heq : (Sigma.mk m' ⁻¹' (φm '' V₀)) = V₀ := by
      ext y; simp [φm]
    rw [heq]; exact hV₀_open
  · have heq : (Sigma.mk m' ⁻¹' (φm '' V₀)) = ∅ := by
      ext y
      simp only [φm, mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro z _ h
      exact hm (congr_arg Sigma.fst h).symm
    rw [heq]; exact isOpen_empty

/-- `CompactDisjointUnitCubeSum` is strongly countable-dimensional. -/
theorem isStronglyCountableDim_compactDisjointUnitCubeSum :
    IsStronglyCountableDim CompactDisjointUnitCubeSum := by
  have : LocallyCompactSpace DisjointUnitCubeUnion := locallyCompactSpace_disjointUnitCubeUnion
  let F : ℕ → Set CompactDisjointUnitCubeSum
    | 0 => {OnePoint.infty}
    | m + 1 => OnePoint.some '' {p : DisjointUnitCubeUnion | p.1 = m}
  refine ⟨F, fun n ↦ ?_, eq_univ_of_forall fun x ↦ ?_⟩
  · cases n with
    | zero =>
      have h0 : HasCoveringDimLE (F 0) 0 := hasCoveringDimLE_zero_of_subsingleton (F 0)
      exact ⟨isClosed_singleton, ⟨0, h0⟩⟩
    | succ m =>
      let ι : (Fin m → Icc (0 : ℝ) 1) → CompactDisjointUnitCubeSum :=
        fun q ↦ OnePoint.some ⟨m, q⟩
      have hι_cont : Continuous ι := OnePoint.continuous_coe.comp (continuous_sigmaMk (i := m))
      have hι_inj : Function.Injective ι := fun q₁ q₂ h ↦ by
        have h1 : (⟨m, q₁⟩ : DisjointUnitCubeUnion) = ⟨m, q₂⟩ := OnePoint.coe_injective h
        simpa using h1
      have hι_closed : IsClosedEmbedding ι := hι_cont.isClosedEmbedding hι_inj
      have hrange : range ι = F (m + 1) := by
        ext x; simp only [mem_range, F, mem_image, mem_ofPred_eq, Sigma.exists]
        exact ⟨fun ⟨q, hq⟩ ↦ ⟨m, q, rfl, hq⟩, fun ⟨m', q, hm', hq⟩ ↦ by subst hm'; exact ⟨q, hq⟩⟩
      refine ⟨hrange ▸ hι_closed.isClosed_range, m, ?_⟩
      have hdim_cube : HasCoveringDimLE (Fin m → Icc (0 : ℝ) 1) m :=
        ((cubePieceHomeomorph m).hasCoveringDimLE m).mpr (hasCoveringDimLE_unitCube_pi m)
      let codFn : (Fin m → Icc (0 : ℝ) 1) → F (m + 1) :=
        Set.codRestrict ι (F (m + 1)) fun q ↦ hrange ▸ ⟨q, rfl⟩
      have hι_cod : IsEmbedding codFn := hι_closed.isEmbedding.codRestrict _ _
      have hι_surj : Function.Surjective codFn := fun ⟨y, hy⟩ ↦ by
        obtain ⟨q, rfl⟩ := hrange.symm ▸ hy
        exact ⟨q, rfl⟩
      exact ((hι_cod.toHomeomorphOfSurjective hι_surj).hasCoveringDimLE m).mp hdim_cube
  · cases x using OnePoint.rec with
    | infty => exact mem_iUnion.mpr ⟨0, mem_singleton _⟩
    | coe p => exact mem_iUnion.mpr ⟨p.1 + 1, mem_image_of_mem _ rfl⟩

/-- `CompactDisjointUnitCubeSum` does not have finite Lebesgue covering dimension. -/
theorem not_hasFiniteCoveringDim_compactDisjointUnitCubeSum :
    ¬ HasFiniteCoveringDim CompactDisjointUnitCubeSum := by
  have : LocallyCompactSpace DisjointUnitCubeUnion := locallyCompactSpace_disjointUnitCubeUnion
  rintro ⟨n, hn⟩
  let m := n + 1
  let ι : (Fin m → Icc (0 : ℝ) 1) → CompactDisjointUnitCubeSum := fun q ↦ OnePoint.some ⟨m, q⟩
  have hι_cont : Continuous ι := OnePoint.continuous_coe.comp (continuous_sigmaMk (i := m))
  have hι_inj : Function.Injective ι := fun q₁ q₂ h ↦ by
    have h1 : (⟨m, q₁⟩ : DisjointUnitCubeUnion) = ⟨m, q₂⟩ := OnePoint.coe_injective h
    simpa using h1
  have hι_closed : IsClosedEmbedding ι := hι_cont.isClosedEmbedding hι_inj
  have hdim_m : HasCoveringDimLT (Icc (0 : Fin m → ℝ) 1) m :=
    ((cubePieceHomeomorph m).symm.hasCoveringDimLT m).mpr (hι_closed.hasCoveringDimLT hn)
  exact not_hasCoveringDimLT_unitCube_pi m hdim_m

/-- The countable-dimensional subspace of the Hilbert cube $[0, 1]^{\mathbb{N}}$ consisting of
sequences that are eventually irrational. -/
abbrev EventuallyIrrationalCube : Type :=
  {x : ℕ → Icc (0 : ℝ) 1 //
    ∃ m : ℕ, ∀ k ≥ m, (x k).val ∉ Set.range ((↑) : ℚ → ℝ)}

instance instCompletelyNormalSpaceEventuallyIrrationalCube :
    CompletelyNormalSpace EventuallyIrrationalCube :=
  inferInstance

private lemma sqrt_two_notMem_rat_range :
    Real.sqrt 2 ∉ Set.range ((↑) : ℚ → ℝ) := by
  rintro ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, hq⟩

private lemma rat_add_rat_mul_sqrt_two_notMem_rat_range (q : ℚ) {δ : ℚ} (hδ : δ ≠ 0) :
    (q : ℝ) + (δ : ℝ) * Real.sqrt 2 ∉ Set.range ((↑) : ℚ → ℝ) := by
  rintro ⟨r, hr⟩
  apply sqrt_two_notMem_rat_range
  refine ⟨(r - q) / δ, ?_⟩
  push_cast
  have hδr : (δ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hδ
  field_simp [hδr]
  linarith

private def eventuallyIrrationalStratum (m : ℕ) (S : Finset (Fin m)) :
    Set EventuallyIrrationalCube :=
  {x | (∀ j : Fin m, (x.val j.val).val ∈ Set.range ((↑) : ℚ → ℝ) ↔ j ∈ S) ∧
    ∀ k ≥ m, (x.val k).val ∉ Set.range ((↑) : ℚ → ℝ)}

private lemma zeroDimensionalSpace_eventuallyIrrationalStratum (m : ℕ) (S : Finset (Fin m)) :
    ZeroDimensionalSpace (eventuallyIrrationalStratum m S) := by
  rw [zeroDimensionalSpace_iff_forall_isOpen]
  intro ⟨x, hx⟩ U hUo hxU
  rw [isOpen_induced_iff] at hUo
  obtain ⟨U₀, hU₀o, hU₀eq⟩ := hUo
  obtain ⟨U₁, hU₁o, hU₁eq⟩ := isOpen_induced_iff.mp hU₀o
  have hxU₁ : x.val ∈ U₁ := by
    have : (⟨x, hx⟩ : eventuallyIrrationalStratum m S) ∈ U := hxU
    rw [← hU₀eq, mem_preimage, ← hU₁eq, mem_preimage] at this
    exact this
  rw [isOpen_pi_iff] at hU₁o
  obtain ⟨I, t, ht, hxIt⟩ := hU₁o x.val hxU₁
  have h_interval : ∀ k ∈ I, ∃ a b : ℝ,
      (∀ z : eventuallyIrrationalStratum m S, (z.val.val k).val ≠ a ∧ (z.val.val k).val ≠ b) ∧
      a < (x.val k).val ∧ (x.val k).val < b ∧
      ∀ z : Icc (0 : ℝ) 1, a < z.val → z.val < b → z ∈ t k := by
    intro k hkI
    have htk_open : IsOpen (t k) := (ht k hkI).1
    have hxk_mem : x.val k ∈ t k := (ht k hkI).2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp htk_open (x.val k) hxk_mem
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
    by_cases hk_rat : (x.val k).val ∈ Set.range ((↑) : ℚ → ℝ)
    · obtain ⟨q, hq⟩ := hk_rat
      have hδne : δ ≠ 0 := fun h ↦ by simp [h] at hδ_pos
      refine ⟨(q : ℝ) - (δ : ℝ) * Real.sqrt 2, (q : ℝ) + (δ : ℝ) * Real.sqrt 2,
        fun ⟨z, hz⟩ ↦ ?_, ?_, ?_, fun z haz hzb ↦ hball ?_⟩
      · have hza : (q : ℝ) - (δ : ℝ) * Real.sqrt 2 ∉ Set.range ((↑) : ℚ → ℝ) := by
          simpa [sub_eq_add_neg, neg_mul] using
            rat_add_rat_mul_sqrt_two_notMem_rat_range q (neg_ne_zero.mpr hδne)
        have hzb' : (q : ℝ) + (δ : ℝ) * Real.sqrt 2 ∉ Set.range ((↑) : ℚ → ℝ) :=
          rat_add_rat_mul_sqrt_two_notMem_rat_range q hδne
        have hz_rat : (z.val k).val ∈ Set.range ((↑) : ℚ → ℝ) := by
          by_cases hkm : k < m
          · exact (hz.1 ⟨k, hkm⟩).mpr ((hx.1 ⟨k, hkm⟩).mp ⟨q, hq⟩)
          · exact False.elim (hx.2 k (not_lt.mp hkm) ⟨q, hq⟩)
        exact ⟨fun h ↦ hza (h ▸ hz_rat), fun h ↦ hzb' (h ▸ hz_rat)⟩
      · have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        rw [← hq]; nlinarith
      · have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
        rw [← hq]; nlinarith
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt, ← hq]
        have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        constructor <;> nlinarith
    · obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (sub_lt_self (x.val k).val hε)
      obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (lt_add_of_pos_right (x.val k).val hε)
      refine ⟨(a : ℝ), (b : ℝ), fun ⟨z, hz⟩ ↦ ?_, ha₂, hb₁, fun z haz hzb ↦ hball ?_⟩
      · have hz_nrat : (z.val k).val ∉ Set.range ((↑) : ℚ → ℝ) := by
          by_cases hkm : k < m
          · exact fun h ↦ hk_rat ((hx.1 ⟨k, hkm⟩).mpr ((hz.1 ⟨k, hkm⟩).mp h))
          · exact hz.2 k (not_lt.mp hkm)
        exact ⟨fun h ↦ hz_nrat (h ▸ ⟨a, rfl⟩), fun h ↦ hz_nrat (h ▸ ⟨b, rfl⟩)⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith
  choose a b hab_ne ha_lt hb_lt hab_sub using h_interval
  have hpi_cont : Continuous (fun z : eventuallyIrrationalStratum m S ↦ z.val.val) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hcoord_cont : ∀ k : ℕ, Continuous
      (fun z : eventuallyIrrationalStratum m S ↦ (z.val.val k).val) := fun k ↦
    continuous_subtypeVal.comp ((continuous_apply k).comp hpi_cont)
  let Vo : Set (eventuallyIrrationalStratum m S) :=
    ⋂ k : I, {z | a k.val k.property < (z.val.val k.val).val} ∩ {z |
        (z.val.val k.val).val < b k.val k.property}
  let Vc : Set (eventuallyIrrationalStratum m S) :=
    ⋂ k : I, {z | a k.val k.property ≤ (z.val.val k.val).val} ∩ {z | (z.val.val k.val).val ≤
        b k.val k.property}
  have hVo_open : IsOpen Vo := isOpen_iInter_of_finite fun k : I ↦
    (isOpen_lt continuous_const (hcoord_cont k.val)).inter
      (isOpen_lt (hcoord_cont k.val) continuous_const)
  have hVc_closed : IsClosed Vc := isClosed_iInter fun k : I ↦
    (isClosed_le continuous_const (hcoord_cont k.val)).inter
      (isClosed_le (hcoord_cont k.val) continuous_const)
  have hVeq : Vo = Vc := Set.ext fun z ↦ by
    simp only [Vo, Vc, mem_iInter, mem_inter_iff, mem_ofPred_eq]
    exact forall_congr' fun k ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.le, h₂.le⟩, fun ⟨h₁, h₂⟩ ↦
      ⟨lt_of_le_of_ne h₁ (hab_ne k.val k.property z).1.symm, lt_of_le_of_ne h₂
          (hab_ne k.val k.property z).2⟩⟩
  refine ⟨Vo, ⟨hVeq ▸ hVc_closed, hVo_open⟩,
    mem_iInter.mpr fun k ↦ ⟨ha_lt k.val k.property, hb_lt k.val k.property⟩, fun z hz ↦ ?_⟩
  rw [← hU₀eq, mem_preimage, ← hU₁eq, mem_preimage]
  exact hxIt (mem_pi.mpr fun k hk ↦ hab_sub k hk (z.val.val k)
    (mem_iInter.mp hz ⟨k, hk⟩).1 (mem_iInter.mp hz ⟨k, hk⟩).2)

/-- `EventuallyIrrationalCube` is weakly infinite-dimensional. -/
theorem isWeaklyInfiniteDim_eventuallyIrrationalCube :
    IsWeaklyInfiniteDim EventuallyIrrationalCube := by
  let Idx := Σ m : ℕ, Finset (Fin m)
  let E : Idx → Set EventuallyIrrationalCube := fun ⟨m, S⟩ ↦ eventuallyIrrationalStratum m S
  have hE_cov : (⋃ p : Idx, E p) = univ := eq_univ_of_forall fun ⟨x, m, hm⟩ ↦ by
    classical
    let S : Finset (Fin m) :=
      Finset.univ.filter fun j : Fin m ↦ (x j.val).val ∈ Set.range ((↑) : ℚ → ℝ)
    refine mem_iUnion.mpr ⟨⟨m, S⟩, ⟨fun j ↦ ?_, hm⟩⟩
    simp [S]
  refine IsWeaklyInfiniteDim.of_countable_iUnion_hasCoveringDimLE_zero hE_cov fun ⟨m, S⟩ ↦ ?_
  have : ZeroDimensionalSpace (E ⟨m, S⟩) := zeroDimensionalSpace_eventuallyIrrationalStratum m S
  exact hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace (E ⟨m, S⟩)

private noncomputable def sqrtTwoHalfIcc : Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt 2 / 2, by
    have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    constructor <;> linarith⟩

private lemma sqrtTwoHalfIcc_notMem_rat :
    sqrtTwoHalfIcc.val ∉ Set.range ((↑) : ℚ → ℝ) := by
  rintro ⟨q, hq⟩
  apply sqrt_two_notMem_rat_range
  refine ⟨2 * q, ?_⟩
  push_cast
  linarith [show sqrtTwoHalfIcc.val = Real.sqrt 2 / 2 from rfl]

/-- `EventuallyIrrationalCube` is not strongly countable-dimensional. -/
theorem not_isStronglyCountableDim_eventuallyIrrationalCube :
    ¬ IsStronglyCountableDim EventuallyIrrationalCube := by
  rintro ⟨F, hF, hcov⟩
  let P : Type := {t : Icc (0 : ℝ) 1 // t.val ∉ Set.range ((↑) : ℚ → ℝ)}
  have hP_gdelta : IsGδ {t : Icc (0 : ℝ) 1 | t.val ∉ Set.range ((↑) : ℚ → ℝ)} := by
    rw [show {t : Icc (0 : ℝ) 1 | t.val ∉ Set.range ((↑) : ℚ → ℝ)} =
        ⋂ q : ℚ, {t : Icc (0 : ℝ) 1 | t.val ≠ (q : ℝ)} from by
      ext t; simp [Set.mem_range, eq_comm]]
    exact IsGδ.iInter_of_isOpen fun q ↦
      (isClosed_eq continuous_subtypeVal continuous_const).isOpen_compl
  have hP_polish : PolishSpace P := hP_gdelta.polishSpace
  have hNP_polish : PolishSpace (ℕ → P) := inferInstance
  let ι : (ℕ → P) → EventuallyIrrationalCube := fun y ↦
    ⟨fun k ↦ (y k).val, 0, fun k _ ↦ (y k).property⟩
  have hι_cont : Continuous ι :=
    (continuous_pi fun k ↦ continuous_subtypeVal.comp (continuous_apply k)).subtype_mk _
  have hd_nrat : Dense {t : ℝ | t ∉ Set.range ((↑) : ℚ → ℝ)} := by
    rw [dense_iff_inter_open]
    rintro V hVo ⟨v, hvV⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo v hvV
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self v (show (0 : ℝ) < ε / 4 by positivity))
    have hδne : δ ≠ 0 := fun h ↦ by simp [h] at hδ_pos
    refine ⟨(q : ℝ) + (δ : ℝ) * Real.sqrt 2, hball ?_,
      rat_add_rat_mul_sqrt_two_notMem_rat_range q hδne⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    constructor <;> nlinarith
  have hG_closed : ∀ n : ℕ, IsClosed (ι ⁻¹' F n) :=
    fun n ↦ (hF n).1.preimage hι_cont
  have hG_empty_int : ∀ n : ℕ, interior (ι ⁻¹' F n) = ∅ := by
    intro n
    rw [eq_empty_iff_forall_notMem]
    rintro y hy
    obtain ⟨d, hd⟩ := (hF n).2
    obtain ⟨U, hUG, hUo, hyU⟩ := mem_interior.mp hy
    rw [isOpen_pi_iff] at hUo
    obtain ⟨I, t, ht, hyIt⟩ := hUo y hyU
    let N : ℕ := I.sup id + 1
    let emb : (Fin (d + 1) → Icc (0 : ℝ) 1) → EventuallyIrrationalCube := fun z ↦
      ⟨fun k ↦ if hkN : k < N then (y k).val
        else if hkd : k - N < d + 1 then z ⟨k - N, hkd⟩
        else sqrtTwoHalfIcc,
      N + d + 1, fun k hk ↦ by
        have hk1 : ¬ k < N := by omega
        have hk2 : ¬ k - N < d + 1 := by omega
        simp only [hk1, ↓reduceDIte, hk2]
        exact sqrtTwoHalfIcc_notMem_rat⟩
    have hemb_cont : Continuous emb := by
      refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
      by_cases hkN : k < N <;> simp only [hkN, ↓reduceDIte]
      · exact continuous_const
      · by_cases hkd : k - N < d + 1 <;> simp only [hkd, ↓reduceDIte]
        · exact continuous_apply _
        · exact continuous_const
    have hemb_inj : Function.Injective emb := by
      rintro z₁ z₂ h
      ext ⟨j, hj⟩
      have hval := congr_arg Subtype.val (congr_fun (congr_arg Subtype.val h) (N + j))
      have hk1 : ¬ (N + j < N) := by omega
      have hk2 : (N + j) - N < d + 1 := by omega
      have hidx : (⟨(N + j) - N, hk2⟩ : Fin (d + 1)) = ⟨j, hj⟩ :=
        Fin.ext (Nat.add_sub_cancel_left N j)
      simp only [emb, hk1, ↓reduceDIte, hk2, hidx] at hval
      exact hval
    have hemb_sub : range emb ⊆ F n := by
      rintro _ ⟨z, rfl⟩
      have hex_r : ∀ (j : Fin (d + 1)) (r : ℕ),
          ∃ p : P, |(p.val : ℝ) - (z j).val| < ((r : ℝ) + 1)⁻¹ := by
        intro j r
        let lo := max (0 : ℝ) ((z j).val - ((r : ℝ) + 1)⁻¹)
        let hi := min (1 : ℝ) ((z j).val + ((r : ℝ) + 1)⁻¹)
        have hinv : (0 : ℝ) < ((r : ℝ) + 1)⁻¹ := by positivity
        have hz0 : (0 : ℝ) ≤ (z j).val := (z j).property.1
        have hz1 : (z j).val ≤ 1 := (z j).property.2
        have hlohi : lo < hi := by
          simp only [lo, hi, lt_min_iff, max_lt_iff]
          exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        obtain ⟨t', ht'_ball, ht'_nrat⟩ := hd_nrat.inter_open_nonempty (Ioo lo hi) isOpen_Ioo
          ⟨(lo + hi) / 2, by linarith, by linarith⟩
        have ht'01 : t' ∈ Icc (0 : ℝ) 1 := ⟨(le_max_left 0 _).trans ht'_ball.1.le,
          ht'_ball.2.le.trans (min_le_left 1 _)⟩
        refine ⟨⟨⟨t', ht'01⟩, ht'_nrat⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
        · linarith [ht'_ball.1, le_max_right (0 : ℝ) ((z j).val - ((r : ℝ) + 1)⁻¹)]
        · linarith [ht'_ball.2, min_le_right (1 : ℝ) ((z j).val + ((r : ℝ) + 1)⁻¹)]
      choose seq hseq using hex_r
      let tailP : P := ⟨sqrtTwoHalfIcc, sqrtTwoHalfIcc_notMem_rat⟩
      let w : ℕ → (ℕ → P) := fun r k ↦
        if hkN : k < N then y k
        else if hkd : k - N < d + 1 then seq ⟨k - N, hkd⟩ r
        else tailP
      have hw_mem : ∀ r : ℕ, ι (w r) ∈ F n := fun r ↦ hUG <| hyIt <| mem_pi.mpr fun k hkI ↦ by
        have hkN : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hkI)
        simp only [w, hkN, ↓reduceDIte]
        exact (ht k hkI).2
      have htend : Filter.Tendsto (fun r ↦ ι (w r)) Filter.atTop (nhds (emb z)) := by
        rw [tendsto_subtype_rng, tendsto_pi_nhds]
        intro k
        by_cases hkN : k < N
        · simp only [ι, w, emb, hkN, ↓reduceDIte, tendsto_const_nhds]
        · by_cases hkd : k - N < d + 1
          · simp only [ι, w, emb, hkN, ↓reduceDIte, hkd]
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨R, hR⟩ := exists_nat_one_div_lt hε
            refine ⟨R, fun r hr ↦ ?_⟩
            rw [Subtype.dist_eq, Real.dist_eq]
            have hr1 : ((r : ℝ) + 1)⁻¹ ≤ 1 / ((R : ℝ) + 1) := by
              rw [one_div]
              exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hr)
            exact (hseq ⟨k - N, hkd⟩ r).trans_le (hr1.trans hR.le)
          · simp only [ι, w, emb, hkN, ↓reduceDIte, hkd, tailP, tendsto_const_nhds]
      exact (hF n).1.mem_of_tendsto htend (Filter.Eventually.of_forall hw_mem)
    let embF : (Fin (d + 1) → Icc (0 : ℝ) 1) → F n :=
      Set.codRestrict emb (F n) fun z ↦ hemb_sub ⟨z, rfl⟩
    have hembF_closed : IsClosedEmbedding embF :=
      (hemb_cont.codRestrict _).isClosedEmbedding fun z₁ z₂ h ↦
        hemb_inj (congr_arg Subtype.val h)
    have hdim_cube : HasCoveringDimLE (Fin (d + 1) → Icc (0 : ℝ) 1) d :=
      hembF_closed.hasCoveringDimLE hd
    exact not_hasCoveringDimLT_unitCube_pi (d + 1)
      (((cubePieceHomeomorph (d + 1)).symm.hasCoveringDimLT (d + 1)).mpr hdim_cube)
  have hdense : Dense (⋂ n : ℕ, (ι ⁻¹' F n)ᶜ) :=
    dense_iInter_of_isOpen_nat (fun n ↦ (hG_closed n).isOpen_compl) fun n ↦ by
      rw [dense_iff_closure_eq, closure_compl, hG_empty_int n, compl_empty]
  obtain ⟨y, -, hy_inter⟩ := hdense.inter_open_nonempty univ isOpen_univ
    ⟨fun _ ↦ ⟨sqrtTwoHalfIcc, sqrtTwoHalfIcc_notMem_rat⟩, mem_univ _⟩
  rcases mem_iUnion.mp (hcov ▸ mem_univ (ι y)) with ⟨n, hyn⟩
  exact (mem_iInter.mp hy_inter n) hyn

/-- **Hilbert cube**: the countable product $[0, 1]^{\mathbb{N}}$. -/
abbrev HilbertCube : Type := ℕ → Icc (0 : ℝ) 1

/-- The Hilbert cube $[0, 1]^{\mathbb{N}}$ is not weakly infinite-dimensional. -/
theorem not_isWeaklyInfiniteDim_hilbertCube : ¬ IsWeaklyInfiniteDim HilbertCube := by
  rw [isWeaklyInfiniteDim_iff_exists_fin_iInter_eq_empty]
  intro hwid
  let A : ℕ → Set HilbertCube := fun n ↦ {x | (x n).val = 0}
  let B : ℕ → Set HilbertCube := fun n ↦ {x | (x n).val = 1}
  have hAB : ∀ n, IsClosed (A n) ∧ IsClosed (B n) ∧ Disjoint (A n) (B n) := fun n ↦
    ⟨isClosed_eq (continuous_subtypeVal.comp (continuous_apply n)) continuous_const,
      isClosed_eq (continuous_subtypeVal.comp (continuous_apply n)) continuous_const,
      Set.disjoint_left.mpr fun x hxA hxB ↦ by
        have h01 : (0 : ℝ) = 1 := (hxA : (x n).val = 0).symm.trans hxB
        norm_num at h01⟩
  obtain ⟨U, V, W, hpart, N, hN⟩ := hwid A B hAB
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hx0 : (fun _ : ℕ ↦ (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)) ∈
        ⋂ n : Fin 0, W n.val := mem_iInter.mpr fun n ↦ n.elim0
    rw [hN] at hx0
    exact hx0
  · let Δ := kkmSimplex (Fin (N + 1))
    let m : (Fin (N + 1) → ℝ) → ℝ := fun w ↦ Finset.univ.sup' Finset.univ_nonempty w
    have hm_cont : Continuous m := Continuous.finset_sup'_apply Finset.univ_nonempty
      fun j _ ↦ continuous_apply j
    have hm_pos : ∀ w ∈ Δ, 0 < m w := fun w hw ↦ by
      by_contra hle
      push Not at hle
      have hsum : ∑ j : Fin (N + 1), w j = 0 := Finset.sum_eq_zero fun j _ ↦
        le_antisymm ((Finset.le_sup' w (Finset.mem_univ j)).trans hle) (hw.1 j)
      linarith [hw.2]
    let clamp01 : ℝ → Icc (0 : ℝ) 1 := fun r ↦
      ⟨min 1 (max 0 r), le_min zero_le_one (le_max_left 0 r), min_le_left 1 _⟩
    have hclamp_cont : Continuous clamp01 :=
      (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
    have hclamp_eq : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (clamp01 r).val = r := fun r h0 h1 ↦ by
      simp [clamp01, max_eq_right h0, min_eq_right h1]
    let denom : (Fin (N + 1) → ℝ) → ℝ := fun w ↦ max (m w) ((N : ℝ) + 1)⁻¹
    have hdenom_cont : Continuous denom := hm_cont.max continuous_const
    have hdenom_pos : ∀ w, 0 < denom w := fun w ↦
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hdenom_eq : ∀ w ∈ Δ, denom w = m w := fun w hw ↦ by
      refine max_eq_left ?_
      by_contra hlt
      push Not at hlt
      have hsum : ∑ j : Fin (N + 1), w j < ∑ _j : Fin (N + 1), ((N : ℝ) + 1)⁻¹ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
          (Finset.le_sup' w (Finset.mem_univ j)).trans_lt hlt
      have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
      have hcast : ∑ _j : Fin (N + 1), ((N : ℝ) + 1)⁻¹ = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hnat : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
        rw [hnat, mul_inv_cancel₀ hne]
      linarith [hw.2]
    let emb : (Fin (N + 1) → ℝ) → HilbertCube := fun w k ↦
      if hk : k < N then clamp01 (w ⟨k + 1, Nat.succ_lt_succ hk⟩ / denom w)
      else ⟨0, le_rfl, zero_le_one⟩
    have hemb_cont : Continuous emb := by
      refine continuous_pi fun k ↦ ?_
      dsimp only [emb]
      split_ifs
      · exact hclamp_cont.comp ((continuous_apply _).div hdenom_cont fun w ↦ (hdenom_pos w).ne')
      · exact continuous_const
    have hemb_val : ∀ w ∈ Δ, ∀ k (hk : k < N),
        (emb w k).val = w ⟨k + 1, Nat.succ_lt_succ hk⟩ / m w := by
      intro w hw k hk
      simp only [emb, hk, ↓reduceDIte, hdenom_eq w hw]
      refine hclamp_eq _ (div_nonneg (hw.1 _) (hm_pos w hw).le) ?_
      exact (div_le_one (hm_pos w hw)).mpr (Finset.le_sup' w (Finset.mem_univ _))
    let C : Fin (N + 1) → Set (Fin (N + 1) → ℝ) := fun j ↦
      if h0 : j.val = 0 then {w | ∀ i : Fin N, emb w ∉ V i.val}
      else {w | emb w ∉ U (j.val - 1)}
    have hC_closed : ∀ j : Fin (N + 1), IsClosed (C j) := by
      intro j
      by_cases h0 : j.val = 0
      · have hCeq : C j = ⋂ i : Fin N, emb ⁻¹' (V i.val)ᶜ := by
          ext w
          simp only [C, h0, ↓reduceDIte, mem_ofPred_eq, mem_iInter, mem_preimage, mem_compl_iff]
        rw [hCeq]
        exact isClosed_iInter fun i : Fin N ↦ (hpart i.val).2.1.isClosed_compl.preimage hemb_cont
      · have hCeq : C j = emb ⁻¹' (U (j.val - 1))ᶜ := by
          ext w
          simp only [C, h0, ↓reduceDIte, mem_ofPred_eq, mem_preimage, mem_compl_iff]
        rw [hCeq]
        exact (hpart (j.val - 1)).1.isClosed_compl.preimage hemb_cont
    have hC_ne : ∀ j : Fin (N + 1), (C j).Nonempty := by
      intro j
      refine ⟨Pi.single j 1, ?_⟩
      have hmemΔ : Pi.single j (1 : ℝ) ∈ Δ :=
        ⟨fun r ↦ by by_cases h : r = j <;> simp [h], by simp⟩
      have hm1 : m (Pi.single j (1 : ℝ)) = 1 := by
        refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ ?_) ?_
        · by_cases h : r = j <;> simp [h]
        · exact le_trans (by simp) (Finset.le_sup' (Pi.single j (1 : ℝ)) (Finset.mem_univ j))
      by_cases h0 : j.val = 0
      · have hj0 : (j : ℕ) = 0 := h0
        simp only [C, h0, ↓reduceDIte, mem_ofPred_eq]
        intro i
        have hAi : emb (Pi.single j 1) ∈ A i.val := by
          change (emb (Pi.single j 1) i.val).val = 0
          rw [hemb_val _ hmemΔ i.val i.isLt, hm1, div_one]
          have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (N + 1)) ≠ j := by
            intro h
            have hval : i.val + 1 = (j : ℕ) := congr_arg Fin.val h
            omega
          simp [Pi.single_eq_of_ne hne]
        exact fun hxV ↦ (hpart i.val).2.2.2.2.2.1.le_bot ⟨(hpart i.val).2.2.2.1 hAi, hxV⟩
      · simp only [C, h0, ↓reduceDIte, mem_ofPred_eq]
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero h0
        have hj1 : j.val - 1 < N :=
          Nat.lt_of_lt_of_le (Nat.sub_lt hj_pos zero_lt_one) (Nat.le_of_lt_succ j.isLt)
        have hBk : emb (Pi.single j 1) ∈ B (j.val - 1) := by
          change (emb (Pi.single j 1) (j.val - 1)).val = 1
          rw [hemb_val _ hmemΔ (j.val - 1) hj1, hm1, div_one]
          have heq : (⟨(j.val - 1) + 1, Nat.succ_lt_succ hj1⟩ : Fin (N + 1)) = j :=
            Fin.ext (Nat.sub_add_cancel hj_pos)
          rw [heq, Pi.single_eq_same]
        exact fun hxU ↦
          (hpart (j.val - 1)).2.2.2.2.2.1.le_bot ⟨hxU, (hpart (j.val - 1)).2.2.2.2.1 hBk⟩
    have hcov : ∀ w ∈ Δ, ∃ j : Fin (N + 1), 0 < w j ∧ w ∈ C j := by
      intro w hw
      by_contra hnone
      push Not at hnone
      by_cases hw0 : 0 < w ⟨0, Nat.zero_lt_succ N⟩
      · have hw0' : ¬ (w ∈ C ⟨0, Nat.zero_lt_succ N⟩) :=
          hnone ⟨0, Nat.zero_lt_succ N⟩ hw0
        change ¬ (∀ i : Fin N, emb w ∉ V i.val) at hw0'
        push Not at hw0'
        rcases hw0' with ⟨i, hiV⟩
        have hwi_ne : w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≠ 0 := by
          intro hzero
          have hAi : emb w ∈ A i.val := by
            change (emb w i.val).val = 0
            rw [hemb_val w hw i.val i.isLt, hzero, zero_div]
          exact (hpart i.val).2.2.2.2.2.1.le_bot ⟨(hpart i.val).2.2.2.1 hAi, hiV⟩
        have hwi_pos : 0 < w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ :=
          lt_of_le_of_ne (hw.1 _) hwi_ne.symm
        have hwi' : ¬ (w ∈ C ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) :=
          hnone ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ hwi_pos
        change ¬ (emb w ∉ U (i.val + 1 - 1)) at hwi'
        push Not at hwi'
        rw [Nat.add_sub_cancel] at hwi'
        exact (hpart i.val).2.2.2.2.2.1.le_bot ⟨hwi', hiV⟩
      · have hw0_eq : w ⟨0, Nat.zero_lt_succ N⟩ = 0 :=
          le_antisymm (not_lt.mp hw0) (hw.1 _)
        obtain ⟨jmax, _, hjmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
        have hjmax_pos : 0 < w jmax := hjmax ▸ hm_pos w hw
        rcases jmax with ⟨_ | i, hij⟩
        · have heq0 : (⟨0, hij⟩ : Fin (N + 1)) = ⟨0, Nat.zero_lt_succ N⟩ := rfl
          linarith [hw0_eq ▸ hjmax_pos]
        · have hiN : i < N := Nat.lt_of_succ_lt_succ hij
          have hBi : emb w ∈ B i := by
            change (emb w i).val = 1
            rw [hemb_val w hw i hiN, ← hjmax]
            exact div_self (hm_pos w hw).ne'
          have hiV : emb w ∈ V i := (hpart i).2.2.2.2.1 hBi
          have hwi' : ¬ (w ∈ C ⟨i + 1, hij⟩) := hnone ⟨i + 1, hij⟩ hjmax_pos
          change ¬ (emb w ∉ U (i + 1 - 1)) at hwi'
          push Not at hwi'
          rw [Nat.add_sub_cancel] at hwi'
          exact (hpart i).2.2.2.2.2.1.le_bot ⟨hwi', hiV⟩
    obtain ⟨w, hwΔ, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed hC_ne hcov
    have hmemW : emb w ∈ ⋂ n : Fin N, W n.val := mem_iInter.mpr fun i ↦ by
      have hnV : emb w ∉ V i.val := by
        have h0 := hall ⟨0, Nat.zero_lt_succ N⟩
        change ∀ j : Fin N, emb w ∉ V j.val at h0
        exact h0 i
      have hnU : emb w ∉ U i.val := by
        have hi := hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        change emb w ∉ U (i.val + 1 - 1) at hi
        rwa [Nat.add_sub_cancel] at hi
      have huniv : emb w ∈ U i.val ∪ V i.val ∪ W i.val := (hpart i.val).2.2.2.2.2.2.2.2 ▸ mem_univ _
      rcases huniv with (hU | hV) | hW
      · exact False.elim (hnU hU)
      · exact False.elim (hnV hV)
      · exact hW
    rw [hN] at hmemW
    exact hmemW

end HierarchySeparations

end

end
