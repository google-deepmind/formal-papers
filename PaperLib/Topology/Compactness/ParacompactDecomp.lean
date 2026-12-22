module

public import PaperLib.Topology.Compactness.Pseudocompact
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.MetricSpace.Polish

import PaperLib.Topology.Compactness.LimitPointCompact
import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.Instances.Irrational

/-!
# Paracompact Decompositions, Collectionwise Normality, $k_\omega$-Spaces, and Witnesses

This module develops structural decomposition theorems for paracompact, metrizable, compactly
generated, and $k_\omega$ topological spaces, together with canonical counterexamples on the
countable ordinals `[0, ω₁)` and the space of irrational numbers:

1. **Engelking Theorem 5.1.27 & closed non-compact subsets**:
   Every closed non-compact subset of a paracompact Hausdorff space contains a countably infinite
   closed discrete subset; every locally compact paracompact Hausdorff space partitions into clopen
   $\sigma$-compact subspaces
   (`exists_clopen_sigmaCompact_partition_of_locallyCompact_paracompact`), becomes $\sigma$-compact
   when every closed discrete subset is countable, and splits as `D ⊔ Y` with `D` clopen discrete
   and `Y` clopen locally compact $\sigma$-compact when its non-isolated points are
   $\sigma$-compact.
2. **Engelking Theorem 5.1.18 (collectionwise normality)**:
   Every closed discrete subset `W` of a paracompact Hausdorff space admits a discrete open
   expansion (`exists_discreteFamily_open_of_closed_discrete_paracompact`); if `X` is moreover
   first-countable and `W` consists of non-isolated points, then `X` contains a closed subspace
   homeomorphic to `OnePoint ℕ × W`.
3. **Non-separable metric spaces & metrizable equivalences**:
   Any non-separable metric or metrizable space contains an uncountable closed discrete subset
   (`Metric.exists_uncountable_closed_discrete_of_not_separableSpace`), and on metrizable spaces
   `LocallyCompactSpace ∧ SigmaCompactSpace` is equivalent to `LocallyCompactSpace ∧
   SecondCountableTopology`.
4. **$k$-spaces, $k_\omega$-spaces, `[0, ω₁)`, and irrationals**:
   Discreteness of $T_1$ `CompactlyGeneratedSpace`s whose compact subsets are finite;
   `IsKOmegaSpace` with its locally compact $\sigma$-compact bridge and quotient characterization;
   properties of `FirstUncountableOrdinal` (`FirstCountableTopology`, `LocallyCompactSpace`,
   `IsPseudocompact`, `¬ SigmaCompactSpace`, `¬ ParacompactSpace`); and non-local-compactness
   and Polish universality of `{x : ℝ // Irrational x}`.

## Main declarations

- `TopologicalSpace.exists_closed_discrete_seq_of_isClosed_not_isCompact`,
  `TopologicalSpace.exists_clopen_sigmaCompact_partition_of_locallyCompact_paracompact`,
  `TopologicalSpace.sigmaCompactSpace_of_locallyCompact_paracompact_of_countable_closed_discrete`,
  `TopologicalSpace.exists_clopen_decomp_isolated_sigmaCompact`
- `TopologicalSpace.exists_discreteFamily_open_of_closed_discrete_paracompact`,
  `TopologicalSpace.isClosed_setOf_not_isOpen_singleton`,
  `TopologicalSpace.exists_isClosedEmbedding_onePoint_nat_prod_of_nonisolated_closed_discrete`
- `Metric.exists_uncountable_closed_discrete_of_not_separableSpace`,
  `TopologicalSpace.exists_uncountable_closed_discrete_of_not_separableSpace`,
  `TopologicalSpace.secondCountableTopology_of_sigmaCompactSpace_of_metrizableSpace`,
  `TopologicalSpace.locallyCompact_sigmaCompact_iff_secondCountable_of_metrizable`
- `TopologicalSpace.discreteTopology_of_compactlyGeneratedSpace_of_finite_compact`,
  `TopologicalSpace.not_discreteTopology_indiscrete_bool`,
  `TopologicalSpace.IsKOmegaSpace`, `TopologicalSpace.IsKOmegaSpace.of_locallyCompact_sigmaCompact`,
  `TopologicalSpace.isQuotientMap_sigma_of_isKOmegaSpace`
- `TopologicalSpace.firstCountableTopology_firstUncountableOrdinal_order`,
  `TopologicalSpace.isPseudocompact_firstUncountableOrdinal`,
  `TopologicalSpace.firstUncountableOrdinal_properties`,
  `TopologicalSpace.not_weaklyLocallyCompactSpace_irrational`,
  `TopologicalSpace.not_locallyCompactSpace_irrational`,
  `TopologicalSpace.exists_continuous_surjective_irrational_nat_to_nat`,
  `TopologicalSpace.exists_continuous_surjective_irrational_of_polishSpace`

## References

* Arkady Leiderman, Vladimir Uspenskij, *Is the free locally convex space $L(X)$ nuclear?*,
  arXiv:2106.13413 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped OnePoint

universe u

namespace TopologicalSpace

/-! ### 1. Closed non-compact subsets and Engelking Theorem 5.1.27 -/

section EngelkingDecomp

private lemma isClosed_and_discrete_of_local_subsingleton {X : Type*} [TopologicalSpace X]
    {D : Set X} (hloc : ∀ z : X, ∃ V ∈ 𝓝 z, V ∩ D ⊆ {z}) :
    IsClosed D ∧ DiscreteTopology D := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z hzD ↦ ?_),
    discreteTopology_iff_isOpen_singleton.mpr fun ⟨y, hyD⟩ ↦ ?_⟩
  · obtain ⟨V, hVz, hVD⟩ := hloc z
    refine Filter.mem_of_superset hVz fun w hwV hwD ↦ hzD ?_
    exact (mem_singleton_iff.mp (hVD ⟨hwV, hwD⟩)).symm ▸ hwD
  · obtain ⟨V, hVy, hVD⟩ := hloc y
    obtain ⟨W, hWV, hWo, hyW⟩ := mem_nhds_iff.mp hVy
    have heq : ({(⟨y, hyD⟩ : D)} : Set D) = Subtype.val ⁻¹' W := by
      ext ⟨w, hwD⟩
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · cases Subtype.ext_iff.mp (mem_singleton_iff.mp hw)
        exact hyW
      · exact mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp (hVD ⟨hWV hw, hwD⟩)))
    rw [heq]
    exact hWo.preimage continuous_subtypeVal

/-- Every closed non-compact subset $F$ of a paracompact Hausdorff space $X$ contains an
injective sequence $(x_n)_{n \in \mathbb{N}}$ whose range is closed and discrete in $X$, and in
fact every point of $X$ admits a neighborhood meeting $\mathrm{range}(x)$ in at most that point. -/
theorem exists_closed_discrete_seq_of_isClosed_not_isCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {F : Set X} (hF_closed : IsClosed F) (hF_not_comp : ¬ IsCompact F) :
    ∃ x : ℕ → X, Injective x ∧ Set.range x ⊆ F ∧ IsClosed (Set.range x) ∧
      DiscreteTopology (Set.range x) ∧ ∀ z : X, ∃ V ∈ 𝓝 z, V ∩ Set.range x ⊆ {z} := by
  have : ParacompactSpace ↥F := hF_closed.isClosedEmbedding_subtypeVal.paracompactSpace
  have hnot_cc : ¬ CountablyCompactSpace ↥F := fun hcc ↦
    hF_not_comp (isCompact_iff_compactSpace.mpr
      (((compactSpace_tfae_of_paracompactSpace_t2Space ↥F).out 2 1).mp hcc))
  rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_infinite_subset_has_accPt] at hnot_cc
  push Not at hnot_cc
  obtain ⟨T, -, hT_inf, hT_no_acc⟩ := hnot_cc
  let emb : ℕ ↪ ↥T := hT_inf.natEmbedding
  let x : ℕ → X := fun n ↦ (emb n).val.val
  have hx_inj : Injective x :=
    Subtype.val_injective.comp (Subtype.val_injective.comp emb.injective)
  have hx_sub : Set.range x ⊆ F := by
    rintro _ ⟨n, rfl⟩
    exact (emb n).val.property
  have hloc : ∀ z : X, ∃ V ∈ 𝓝 z, V ∩ Set.range x ⊆ {z} := fun z ↦ by
    by_cases hzF : z ∈ F
    · have hno : ¬ AccPt (⟨z, hzF⟩ : ↥F) (𝓟 T) := fun hacc ↦ hT_no_acc ⟨z, hzF⟩ (mem_univ _) hacc
      rw [accPt_iff_nhds] at hno
      push Not at hno
      obtain ⟨U, hU_nhds, hU_miss⟩ := hno
      rw [IsInducing.subtypeVal.nhds_eq_comap, mem_comap] at hU_nhds
      obtain ⟨V, hVz, hVU⟩ := hU_nhds
      refine ⟨V, hVz, fun y ⟨hyV, n, hyn⟩ ↦ mem_singleton_iff.mpr ?_⟩
      subst hyn
      have hyT : (emb n).val ∈ U ∩ T := ⟨hVU hyV, (emb n).property⟩
      exact congrArg Subtype.val (hU_miss _ hyT)
    · refine ⟨Fᶜ, hF_closed.isOpen_compl.mem_nhds hzF, fun y ⟨hyFc, n, hyn⟩ ↦ ?_⟩
      exact False.elim (hyFc (hx_sub ⟨n, hyn⟩))
  obtain ⟨hclosed, hdisc⟩ := isClosed_and_discrete_of_local_subsingleton hloc
  exact ⟨x, hx_inj, hx_sub, hclosed, hdisc, hloc⟩

/-- **Engelking Theorem 5.1.27**: every locally compact paracompact Hausdorff space $X$ admits a
partition into pairwise disjoint nonempty clopen $\sigma$-compact subsets. -/
theorem exists_clopen_sigmaCompact_partition_of_locallyCompact_paracompact
    {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ParacompactSpace X] :
    ∃ (ι : Type u) (C : ι → Set X),
      (∀ i, (C i).Nonempty) ∧ (∀ i, IsClopen (C i)) ∧ (∀ i, IsSigmaCompact (C i)) ∧
      Pairwise (Disjoint on C) ∧ ⋃ i, C i = Set.univ := by
  classical
  choose K hK_comp hK_nhds using fun x : X ↦ exists_compact_mem_nhds x
  let U : X → Set X := fun x ↦ interior (K x)
  have hUo : ∀ x, IsOpen (U x) := fun _ ↦ isOpen_interior
  have hUcov : ⋃ x, U x = Set.univ :=
    iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, mem_interior_iff_mem_nhds.mpr (hK_nhds x)⟩
  obtain ⟨V, hVo, hVcov, hVlf, hVU⟩ := precise_refinement U hUo hUcov
  have hVcl_comp : ∀ x, IsCompact (closure (V x)) := fun x ↦
    (hK_comp x).closure_of_subset ((hVU x).trans interior_subset)
  let Step : X → X → Prop := fun a b ↦ (V a ∩ V b).Nonempty
  let idxRel : X → X → Prop := Relation.ReflTransGen Step
  have hStep_symm : Std.Symm Step := ⟨fun _ _ ⟨z, hz⟩ ↦ ⟨z, hz.2, hz.1⟩⟩
  have hidx_symm : Std.Symm idxRel := Relation.ReflTransGen.stdSymm
  let R : Setoid X :=
    { r := fun x y ↦ ∃ a b : X, x ∈ V a ∧ y ∈ V b ∧ idxRel a b
      iseqv := ⟨fun x ↦ let ⟨a, ha⟩ := iUnion_eq_univ_iff.mp hVcov x; ⟨a, a, ha, ha, .refl⟩,
        fun ⟨a, b, hxa, hyb, hab⟩ ↦ ⟨b, a, hyb, hxa, hidx_symm.symm _ _ hab⟩,
        fun ⟨a, b, hxa, hyb, hab⟩ ⟨b', c, hyb', hzc, hb'c⟩ ↦
          ⟨a, c, hxa, hzc, hab.trans ((Relation.ReflTransGen.single ⟨_, hyb, hyb'⟩).trans hb'c)⟩⟩ }
  let C : Quotient R → Set X := fun q ↦ {x : X | Quotient.mk R x = q}
  have hC_ne : ∀ q, (C q).Nonempty := fun q ↦ Quotient.inductionOn q fun x ↦ ⟨x, rfl⟩
  have hC_eq_iUnion : ∀ {q : Quotient R} {a₀ : X},
      (∃ x₀ ∈ C q, x₀ ∈ V a₀) → C q = ⋃ (b : X) (_ : idxRel a₀ b), V b := by
    intro q a₀ ⟨x₀, hx₀q, hx₀a₀⟩
    ext y
    simp only [C, mem_ofPred_eq, mem_iUnion, exists_prop]
    refine ⟨fun hyq ↦ ?_, fun ⟨b, hrel, hyb⟩ ↦ ?_⟩
    · have hr : R.r x₀ y := Quotient.eq.mp (hx₀q.trans hyq.symm)
      obtain ⟨a, b, hx₀a, hyb, hab⟩ := hr
      exact ⟨b, (Relation.ReflTransGen.single ⟨x₀, hx₀a₀, hx₀a⟩).trans hab, hyb⟩
    · have hr : R.r y x₀ := ⟨b, a₀, hyb, hx₀a₀, hidx_symm.symm _ _ hrel⟩
      exact (Quotient.sound hr).trans hx₀q
  have hC_open : ∀ q, IsOpen (C q) := fun q ↦ by
    obtain ⟨x₀, hx₀q⟩ := hC_ne q
    obtain ⟨a₀, hx₀a₀⟩ := iUnion_eq_univ_iff.mp hVcov x₀
    rw [hC_eq_iUnion ⟨x₀, hx₀q, hx₀a₀⟩]
    exact isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hVo b
  have hC_clopen : ∀ q, IsClopen (C q) := fun q ↦ by
    refine ⟨isOpen_compl_iff.mp ?_, hC_open q⟩
    have hcompl : (C q)ᶜ = ⋃ (q' : Quotient R) (_ : q' ≠ q), C q' := by
      ext x
      simp only [mem_compl_iff, C, mem_ofPred_eq, mem_iUnion, exists_prop, ne_eq, exists_eq_right']
    rw [hcompl]
    exact isOpen_iUnion fun q' ↦ isOpen_iUnion fun _ ↦ hC_open q'
  have hC_sigma : ∀ q, IsSigmaCompact (C q) := fun q ↦ by
    obtain ⟨x₀, hx₀q⟩ := hC_ne q
    obtain ⟨a₀, hx₀a₀⟩ := iUnion_eq_univ_iff.mp hVcov x₀
    let S : ℕ → Set X := Nat.rec {a₀} fun _ prev ↦ {b : X | ∃ a ∈ prev, Step a b}
    have hS_fin : ∀ n, (S n).Finite := fun n ↦ by
      induction n with
      | zero => exact finite_singleton a₀
      | succ n ih =>
        have hsub : S (n + 1) = ⋃ a ∈ S n, {b : X | Step a b} := by
          ext b; simp [S]
        rw [hsub]
        refine ih.biUnion fun a _ ↦ ?_
        refine (hVlf.finite_nonempty_inter_compact (hVcl_comp a)).subset fun b ⟨z, hza, hzb⟩ ↦ ?_
        exact ⟨z, hzb, subset_closure hza⟩
    have hS_to_rel : ∀ n b, b ∈ S n → idxRel a₀ b := fun n ↦ by
      induction n with
      | zero =>
        intro b hb
        obtain rfl := mem_singleton_iff.mp hb
        exact .refl
      | succ n ih =>
        intro b hb
        obtain ⟨a, ha, hab⟩ := hb
        exact (ih a ha).trans (Relation.ReflTransGen.single hab)
    have hidx_iff : ∀ b, idxRel a₀ b ↔ ∃ n : ℕ, b ∈ S n := fun b ↦ ⟨fun h ↦ by
      induction h with
      | refl => exact ⟨0, mem_singleton a₀⟩
      | @tail c d _ hcd ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, c, hn, hcd⟩,
      fun ⟨n, hn⟩ ↦ hS_to_rel n b hn⟩
    have hreach_cnt : {b : X | idxRel a₀ b}.Countable := by
      have heq : {b : X | idxRel a₀ b} = ⋃ n : ℕ, S n := by
        ext b; simp only [mem_ofPred_eq, mem_iUnion, hidx_iff]
      rw [heq]
      exact countable_iUnion fun n ↦ (hS_fin n).countable
    have hC_eq_cl : C q = ⋃ b ∈ {b : X | idxRel a₀ b}, closure (V b) := by
      have hC_open_eq := hC_eq_iUnion ⟨x₀, hx₀q, hx₀a₀⟩
      refine Subset.antisymm ?_ ?_
      · rw [hC_open_eq]
        exact iUnion₂_subset fun b hb ↦ (subset_biUnion_of_mem hb).trans' subset_closure
      · refine iUnion₂_subset fun b hb ↦ ?_
        refine (hC_clopen q).isClosed.closure_subset_iff.mpr ?_
        rw [hC_open_eq]
        exact subset_biUnion_of_mem (s := {x : X | idxRel a₀ x}) hb
    rw [hC_eq_cl]
    exact isSigmaCompact_biUnion hreach_cnt fun b _ ↦ (hVcl_comp b).isSigmaCompact
  refine ⟨Quotient R, C, hC_ne, hC_clopen, hC_sigma, fun q₁ q₂ hne ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  · exact iUnion_eq_univ_iff.mpr fun x ↦ ⟨Quotient.mk R x, rfl⟩

/-- Every locally compact paracompact Hausdorff space in which every closed discrete subset is
countable is $\sigma$-compact. -/
theorem sigmaCompactSpace_of_locallyCompact_paracompact_of_countable_closed_discrete
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ParacompactSpace X]
    (hcd : ∀ D : Set X, IsClosed D → DiscreteTopology D → D.Countable) :
    SigmaCompactSpace X := by
  classical
  obtain ⟨ι, C, hC_ne, hC_clopen, hC_sigma, hC_disj, hC_cov⟩ :=
    exists_clopen_sigmaCompact_partition_of_locallyCompact_paracompact (X := X)
  choose p hp using hC_ne
  let D : Set X := Set.range p
  have hloc : ∀ z : X, ∃ V ∈ 𝓝 z, V ∩ D ⊆ {z} := fun z ↦ by
    obtain ⟨i, hzi⟩ := iUnion_eq_univ_iff.mp hC_cov z
    have hV_sub : C i ∩ D ⊆ {p i} := by
      rintro y ⟨hyC, j, rfl⟩
      by_cases hij : j = i
      · subst hij; exact mem_singleton (p j)
      · exact False.elim (disjoint_left.mp (hC_disj hij) (hp j) hyC)
    by_cases hzp : z = p i
    · refine ⟨C i, (hC_clopen i).isOpen.mem_nhds hzi, ?_⟩
      simpa only [hzp] using hV_sub
    · refine ⟨C i \ {p i}, ((hC_clopen i).isOpen.sdiff isClosed_singleton).mem_nhds ⟨hzi, hzp⟩,
        fun y ⟨⟨hyC, hyp⟩, hyD⟩ ↦ ?_⟩
      exact False.elim (hyp (mem_singleton_iff.mp (hV_sub ⟨hyC, hyD⟩)))
  obtain ⟨hD_closed, hD_disc⟩ := isClosed_and_discrete_of_local_subsingleton hloc
  have hD_cnt : D.Countable := hcd D hD_closed hD_disc
  have hp_inj : Injective p := fun i j hij ↦ by
    by_contra hne
    exact disjoint_left.mp (hC_disj hne) (hp i) (hij ▸ hp j)
  have hι_cnt : Countable ι := by
    have : Countable D := hD_cnt.to_subtype
    exact Function.Injective.countable (f := fun i : ι ↦ (⟨p i, mem_range_self i⟩ : D))
      fun _ _ h ↦ hp_inj (congrArg Subtype.val h)
  exact isSigmaCompact_univ_iff.mp (hC_cov ▸ isSigmaCompact_iUnion C hC_sigma)

/-- If $X$ is locally compact, paracompact, and Hausdorff, and its set of non-isolated points
$\{x \in X \mid \neg \mathrm{IsOpen}\,\{x\}\}$ is $\sigma$-compact, then $X$ splits into two
disjoint clopen subsets $D$ and $Y$ covering $X$ such that $D$ consists of isolated points of $X$
(hence is discrete), and $Y$ is locally compact and $\sigma$-compact. -/
theorem exists_clopen_decomp_isolated_sigmaCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [ParacompactSpace X]
    (hσ : IsSigmaCompact {x : X | ¬ IsOpen ({x} : Set X)}) :
    ∃ D Y : Set X,
      Disjoint D Y ∧ D ∪ Y = Set.univ ∧ IsClopen D ∧ IsClopen Y ∧
      (∀ x ∈ D, IsOpen ({x} : Set X)) ∧ DiscreteTopology D ∧
      LocallyCompactSpace Y ∧ SigmaCompactSpace Y := by
  obtain ⟨ι, C, -, hC_clopen, hC_sigma, hC_disj, hC_cov⟩ :=
    exists_clopen_sigmaCompact_partition_of_locallyCompact_paracompact (X := X)
  let X₁ : Set X := {x : X | ¬ IsOpen ({x} : Set X)}
  obtain ⟨K, hK_comp, hK_cov⟩ := hσ
  let I : Set ι := {i : ι | (C i ∩ X₁).Nonempty}
  have hI_cnt : I.Countable := by
    have hsub : I ⊆ ⋃ n : ℕ, {i : ι | (C i ∩ K n).Nonempty} := fun i ⟨x, hxC, hxX₁⟩ ↦ by
      have hxX₁' : x ∈ {x : X | ¬ IsOpen ({x} : Set X)} := hxX₁
      rw [← hK_cov] at hxX₁'
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hxX₁'
      exact mem_iUnion.mpr ⟨n, x, hxC, hxn⟩
    refine (countable_iUnion fun n ↦ ?_).mono hsub
    obtain ⟨t, ht⟩ := (hK_comp n).elim_finite_subcover C (fun i ↦ (hC_clopen i).isOpen)
      fun x _ ↦ mem_iUnion.mpr (iUnion_eq_univ_iff.mp hC_cov x)
    refine t.finite_toSet.countable.mono fun i ⟨x, hxC, hxK⟩ ↦ ?_
    obtain ⟨j, hjt, hxj⟩ := mem_iUnion₂.mp (ht hxK)
    by_cases hij : i = j
    · exact hij ▸ hjt
    · exact False.elim (disjoint_left.mp (hC_disj hij) hxC hxj)
  let Y : Set X := ⋃ i ∈ I, C i
  let D : Set X := ⋃ i ∈ Iᶜ, C i
  have hdisj : Disjoint D Y := by
    rw [Set.disjoint_left]
    intro x ⟨_, ⟨i, rfl⟩, _, ⟨hi, rfl⟩, hxi⟩ ⟨_, ⟨j, rfl⟩, _, ⟨hj, rfl⟩, hxj⟩
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    exact disjoint_left.mp (hC_disj hij) hxi hxj
  have huniv : D ∪ Y = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    obtain ⟨i, hxi⟩ := iUnion_eq_univ_iff.mp hC_cov x
    by_cases hi : i ∈ I
    · exact Or.inr (mem_biUnion hi hxi)
    · exact Or.inl (mem_biUnion hi hxi)
  have hD_open : IsOpen D := isOpen_biUnion fun i _ ↦ (hC_clopen i).isOpen
  have hY_open : IsOpen Y := isOpen_biUnion fun i _ ↦ (hC_clopen i).isOpen
  have hDc : Dᶜ = Y := Set.Subset.antisymm
    (fun x hxD ↦ (huniv ▸ mem_univ x).resolve_left hxD)
    (fun x hxY hxD ↦ disjoint_left.mp hdisj hxD hxY)
  have hYc : Yᶜ = D := Set.Subset.antisymm
    (fun x hxY ↦ (huniv ▸ mem_univ x).resolve_right hxY)
    (fun x hxD hxY ↦ disjoint_left.mp hdisj hxD hxY)
  have hD_clopen : IsClopen D := ⟨isOpen_compl_iff.mp (hDc ▸ hY_open), hD_open⟩
  have hY_clopen : IsClopen Y := ⟨isOpen_compl_iff.mp (hYc ▸ hD_open), hY_open⟩
  have hD_iso : ∀ x ∈ D, IsOpen ({x} : Set X) := fun x hxD ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxD
    by_contra hxni
    exact hi ⟨x, hxi, hxni⟩
  have hD_disc : DiscreteTopology D := discreteTopology_iff_isOpen_singleton.mpr fun ⟨x, hxD⟩ ↦ by
    rw [← Subtype.val_injective.preimage_image {⟨x, hxD⟩}, image_singleton]
    exact (hD_iso x hxD).preimage continuous_subtypeVal
  have hY_lc : LocallyCompactSpace Y := hY_clopen.isClosed.locallyCompactSpace
  have hY_sigma : SigmaCompactSpace Y :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_biUnion hI_cnt fun i _ ↦ hC_sigma i)
  exact ⟨D, Y, hdisj, huniv, hD_clopen, hY_clopen, hD_iso, hD_disc, hY_lc, hY_sigma⟩

end EngelkingDecomp

/-! ### 2. Engelking Theorem 5.1.18 (collectionwise normality) and `OnePoint ℕ × W` -/

section CollectionwiseNormal

/-- **Engelking Theorem 5.1.18**: every paracompact Hausdorff space $X$ is collectionwise
normal; in particular, every closed discrete subset $W \subseteq X$ admits a discrete family
$(U_w)_{w \in W}$ of open neighborhoods in $X$ with $w \in U_w$. -/
theorem exists_discreteFamily_open_of_closed_discrete_paracompact
    {X : Type*} [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    {W : Set X} (hW_closed : IsClosed W) (hW_disc : DiscreteTopology W) :
    ∃ U : W → Set X, IsDiscreteFamily U ∧ (∀ w, IsOpen (U w)) ∧ ∀ w, (w : X) ∈ U w := by
  classical
  have : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  have hH_exists : ∀ x : X, ∃ H : Set X, IsOpen H ∧ x ∈ H ∧ (H ∩ W).Subsingleton := fun x ↦ by
    by_cases hxW : x ∈ W
    · have hiso : IsOpen ({(⟨x, hxW⟩ : W)} : Set W) := isOpen_discrete _
      obtain ⟨O, hOo, hOW⟩ := isOpen_induced_iff.mp hiso
      refine ⟨O, hOo, ?_, fun a ha b hb ↦ ?_⟩
      · have hmem : (⟨x, hxW⟩ : W) ∈ Subtype.val ⁻¹' O := by
          rw [hOW]; exact mem_singleton _
        exact hmem
      · have ha' : (⟨a, ha.2⟩ : W) ∈ Subtype.val ⁻¹' O := ha.1
        have hb' : (⟨b, hb.2⟩ : W) ∈ Subtype.val ⁻¹' O := hb.1
        rw [hOW] at ha' hb'
        exact (congrArg Subtype.val (mem_singleton_iff.mp ha')).trans
          (congrArg Subtype.val (mem_singleton_iff.mp hb')).symm
    · exact ⟨Wᶜ, hW_closed.isOpen_compl, hxW, by simp [Set.Subsingleton]⟩
  choose H hHo hxH hHsub using hH_exists
  choose H' hH'_prop hH'_cl using fun x : X ↦
    (hasBasis_opens_closure x).mem_iff.mp ((hHo x).mem_nhds (hxH x))
  obtain ⟨G, hGo, hGcov, hGlf, hGH'⟩ :=
    precise_refinement H' (fun x ↦ (hH'_prop x).2)
      (iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, (hH'_prop x).1⟩)
  have hGcl_sub : ∀ x : X, (closure (G x) ∩ W).Subsingleton := fun x ↦
    (hHsub x).anti (inter_subset_inter_left W ((closure_mono (hGH' x)).trans (hH'_cl x)))
  let F : W → X → Set X := fun w x ↦ if (w : X) ∈ closure (G x) then ∅ else closure (G x)
  have hFlf : ∀ w : W, LocallyFinite (F w) := fun w ↦
    hGlf.closure.subset fun x ↦ by
      dsimp only [F]; split_ifs <;> [exact empty_subset _; exact Subset.rfl]
  have hFclosed : ∀ w x, IsClosed (F w x) := fun w x ↦ by
    dsimp only [F]; split_ifs <;> [exact isClosed_empty; exact isClosed_closure]
  let U : W → Set X := fun w ↦ (⋃ x : X, F w x)ᶜ
  refine ⟨U, fun z ↦ ?_, fun w ↦ ((hFlf w).isClosed_iUnion (hFclosed w)).isOpen_compl, fun w ↦ ?_⟩
  · obtain ⟨x₀, hzx₀⟩ := iUnion_eq_univ_iff.mp hGcov z
    refine ⟨G x₀, hGo x₀, hzx₀, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    obtain ⟨y₁, hy₁G, hy₁U⟩ := hw₁
    obtain ⟨y₂, hy₂G, hy₂U⟩ := hw₂
    have hw₁_mem : (w₁ : X) ∈ closure (G x₀) := by
      by_contra hnot
      exact hy₁U (mem_iUnion.mpr ⟨x₀, by simp [F, hnot, subset_closure hy₁G]⟩)
    have hw₂_mem : (w₂ : X) ∈ closure (G x₀) := by
      by_contra hnot
      exact hy₂U (mem_iUnion.mpr ⟨x₀, by simp [F, hnot, subset_closure hy₂G]⟩)
    exact Subtype.ext (hGcl_sub x₀ ⟨hw₁_mem, w₁.property⟩ ⟨hw₂_mem, w₂.property⟩)
  · simp only [U, mem_compl_iff, mem_iUnion, not_exists]
    intro x hmem
    dsimp only [F] at hmem
    split_ifs at hmem with hwx
    · exact hmem
    · exact hwx hmem

/-- In any topological space $X$, the set of non-isolated points
$\{x \in X \mid \neg \mathrm{IsOpen}\,\{x\}\}$ is closed. -/
theorem isClosed_setOf_not_isOpen_singleton (X : Type*) [TopologicalSpace X] :
    IsClosed {x : X | ¬ IsOpen ({x} : Set X)} := by
  rw [← isOpen_compl_iff]
  have heq : ({x : X | ¬ IsOpen ({x} : Set X)} : Set X)ᶜ =
      ⋃ (x : X) (_ : IsOpen ({x} : Set X)), {x} := by
    ext x
    simp
  rw [heq]
  exact isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hx

/-- If $X$ is first-countable, paracompact, and Hausdorff, and $W \subseteq X$ is a closed
discrete set of non-isolated points of $X$, then $X$ admits a closed embedding of
`OnePoint ℕ × W` (a disjoint sum of convergent sequences indexed by the discrete space $W$). -/
theorem exists_isClosedEmbedding_onePoint_nat_prod_of_nonisolated_closed_discrete
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [ParacompactSpace X] [T2Space X]
    {W : Set X} (hW_noniso : ∀ w ∈ W, ¬ IsOpen ({w} : Set X))
    (hW_closed : IsClosed W) (hW_disc : DiscreteTopology W) :
    ∃ e : OnePoint ℕ × W → X, IsClosedEmbedding e := by
  classical
  obtain ⟨U, hU_disc, hUo, hwU⟩ :=
    exists_discreteFamily_open_of_closed_discrete_paracompact hW_closed hW_disc
  have hseq : ∀ w : W, ∃ s : ℕ → X,
      Injective s ∧ (∀ n, s n ∈ U w ∧ s n ≠ (w : X)) ∧ Tendsto s atTop (𝓝 (w : X)) := by
    intro w
    obtain ⟨B, hB⟩ := exists_antitone_basis (𝓝 (w : X))
    have hstep : ∀ (n : ℕ) (prev : Fin n → X),
        ∃ y ∈ U w ∩ B n, y ≠ (w : X) ∧ ∀ k : Fin n, y ≠ prev k := fun n prev ↦ by
      let F : Set X := Set.range prev
      have hF_closed : IsClosed F := (Set.finite_range prev).isClosed
      by_contra! hnot
      have hsub : U w ∩ B n ⊆ insert (w : X) F := fun y hy ↦ by
        by_cases hyw : y = (w : X)
        · exact Or.inl hyw
        · obtain ⟨k, hky⟩ := hnot y hy hyw
          exact Or.inr ⟨k, hky.symm⟩
      have hsub_sing : (U w ∩ B n ∩ Fᶜ) ⊆ {(w : X)} := fun y ⟨hy, hyF⟩ ↦
        (hsub hy).resolve_right hyF
      have hw_nhds : {(w : X)} ∈ 𝓝 (w : X) := by
        let F' : Set X := F \ {(w : X)}
        have hF'_closed : IsClosed F' :=
          ((Set.finite_range prev).subset Set.sdiff_subset).isClosed
        have hwF' : (w : X) ∉ F' := fun h ↦ h.2 rfl
        have hnhds : U w ∩ B n ∩ F'ᶜ ∈ 𝓝 (w : X) :=
          Filter.inter_mem (Filter.inter_mem ((hUo w).mem_nhds (hwU w)) (hB.mem n))
            (hF'_closed.isOpen_compl.mem_nhds hwF')
        refine Filter.mem_of_superset hnhds fun y ⟨hy, hyF'⟩ ↦ ?_
        by_cases hyw : y = (w : X)
        · exact hyw
        · obtain ⟨j, hj⟩ := hnot y hy hyw
          exact False.elim (hyF' ⟨⟨j, hj.symm⟩, hyw⟩)
      have hw_open : IsOpen ({(w : X)} : Set X) :=
        isOpen_iff_mem_nhds.mpr fun z hz ↦ (mem_singleton_iff.mp hz) ▸ hw_nhds
      exact hW_noniso w.val w.property hw_open
    let recSeq : ∀ n : ℕ, {y : X // y ∈ U w ∩ B n ∧ y ≠ (w : X)} :=
      Nat.strongRec fun n ih ↦
        let prev : Fin n → X := fun k ↦ (ih k.val k.isLt).val
        let h := hstep n prev
        ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
    have hrec_lt : ∀ {k n : ℕ}, k < n → (recSeq n).val ≠ (recSeq k).val := fun {k n} hkn ↦ by
      have heq : recSeq n =
          (let prev : Fin n → X := fun j ↦ (recSeq j.val).val
           let h := hstep n prev
           ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩) := by
        dsimp only [recSeq]; rw [Nat.strongRec_eq]
      have hspec := (Classical.choose_spec (hstep n (fun j : Fin n ↦ (recSeq j.val).val))).2.2
        ⟨k, hkn⟩
      exact (congrArg Subtype.val heq).symm ▸ hspec
    refine ⟨fun n ↦ (recSeq n).val, fun a b hab ↦ ?_, fun n ↦
      ⟨(recSeq n).property.1.1, (recSeq n).property.2⟩, ?_⟩
    · rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim (hrec_lt hlt hab.symm)
      · rfl
      · exact False.elim (hrec_lt hgt hab)
    · rw [hB.toHasBasis.tendsto_right_iff]
      intro n _
      filter_upwards [Filter.eventually_ge_atTop n] with m hmn
      exact hB.antitone hmn (recSeq m).property.1.2
  choose s hs_inj hs_mem hs_tend using hseq
  let e : OnePoint ℕ × W → X := fun p ↦ p.1.elim (p.2 : X) (s p.2)
  have he_cont : Continuous e := continuous_iff_continuousAt.mpr fun ⟨a, w⟩ ↦ by
    let g : OnePoint ℕ → X := fun t ↦ t.elim (w : X) (s w)
    have hg_cont : Continuous g :=
      (OnePoint.continuous_iff_from_nat g).mpr (by simpa [g] using hs_tend w)
    have hnhds : (Set.univ : Set (OnePoint ℕ)) ×ˢ ({w} : Set W) ∈ 𝓝 (a, w) :=
      (isOpen_univ.prod (isOpen_discrete {w})).mem_nhds ⟨mem_univ _, rfl⟩
    refine (hg_cont.comp continuous_fst).continuousAt.congr (Filter.eventually_of_mem hnhds ?_)
    rintro ⟨a', w'⟩ ⟨-, rfl⟩
    rfl
  have he_inj : Injective e := fun ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ heq ↦ by
    have ha₁U : e (a₁, w₁) ∈ U w₁ := by
      cases a₁ using OnePoint.rec with
      | infty => exact hwU w₁
      | coe n => exact (hs_mem w₁ n).1
    have ha₂U : e (a₂, w₂) ∈ U w₂ := by
      cases a₂ using OnePoint.rec with
      | infty => exact hwU w₂
      | coe n => exact (hs_mem w₂ n).1
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      exact disjoint_left.mp (hU_disc.pairwise_disjoint hne) ha₁U (heq ▸ ha₂U)
    subst hw_eq
    refine Prod.ext ?_ rfl
    cases a₁ using OnePoint.rec with
    | infty =>
      cases a₂ using OnePoint.rec with
      | infty => rfl
      | coe n => exact False.elim ((hs_mem w₁ n).2 heq.symm)
    | coe n₁ =>
      cases a₂ using OnePoint.rec with
      | infty => exact False.elim ((hs_mem w₁ n₁).2 heq)
      | coe n₂ => exact congrArg OnePoint.some (hs_inj w₁ heq)
  have he_closedMap : IsClosedMap e := fun F hF_closed ↦ by
    let Fw : W → Set (OnePoint ℕ) := fun w ↦ {a : OnePoint ℕ | (a, w) ∈ F}
    let Kw : W → Set X := fun w ↦ (fun a ↦ e (a, w)) '' Fw w
    have hKw_sub : ∀ w, Kw w ⊆ U w := by
      rintro w _ ⟨a, -, rfl⟩
      cases a using OnePoint.rec with
      | infty => exact hwU w
      | coe n => exact (hs_mem w n).1
    have hKw_closed : ∀ w, IsClosed (Kw w) := fun w ↦ by
      have hFw_closed : IsClosed (Fw w) :=
        hF_closed.preimage (continuous_id.prodMk continuous_const)
      have hcont_w : Continuous (fun a : OnePoint ℕ ↦ e (a, w)) :=
        he_cont.comp (continuous_id.prodMk continuous_const)
      exact (hFw_closed.isCompact.image hcont_w).isClosed
    have himg_eq : e '' F = ⋃ w : W, Kw w := by
      ext x
      simp only [mem_image, Prod.exists, mem_iUnion, Kw, Fw, mem_ofPred_eq]
      exact ⟨fun ⟨a, w, hF, hx⟩ ↦ ⟨w, a, hF, hx⟩, fun ⟨w, a, hF, hx⟩ ↦ ⟨a, w, hF, hx⟩⟩
    rw [himg_eq]
    exact (hU_disc.mono hKw_sub).isClosed_iUnion hKw_closed
  exact ⟨e, IsClosedEmbedding.of_continuous_injective_isClosedMap he_cont he_inj he_closedMap⟩

end CollectionwiseNormal

/-! ### 3. Non-separable metric spaces and metrizable equivalences -/

section MetricNonSeparable

/-- Every non-separable metric space contains an uncountable closed discrete subset. -/
theorem _root_.Metric.exists_uncountable_closed_discrete_of_not_separableSpace
    {X : Type*} [MetricSpace X] (hns : ¬ SeparableSpace X) :
    ∃ D : Set X, ¬ D.Countable ∧ IsClosed D ∧ DiscreteTopology D := by
  classical
  let sep : ℕ → Set (Set X) := fun n ↦
    {A : Set X | ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 / ((n : ℝ) + 1) ≤ dist x y}
  have hchain : ∀ n : ℕ, ∀ c ⊆ sep n, IsChain (· ⊆ ·) c →
      ∃ ub ∈ sep n, ∀ A ∈ c, A ⊆ ub := fun n c hc_sub hc_chain ↦ by
    refine ⟨⋃₀ c, fun x hx y hy hne ↦ ?_, fun A hA ↦ subset_sUnion_of_mem hA⟩
    obtain ⟨A, hAc, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨B, hBc, hyB⟩ := mem_sUnion.mp hy
    rcases hc_chain.total hAc hBc with hAB | hBA
    · exact hc_sub hBc y hyB x (hAB hxA) hne.symm |>.trans_eq (dist_comm y x)
    · exact hc_sub hAc x hxA y (hBA hyB) hne
  have hmax : ∀ n : ℕ, ∃ A ∈ sep n, Maximal (· ∈ sep n) A := fun n ↦ by
    obtain ⟨A, hA_max⟩ := zorn_subset (sep n) (hchain n)
    exact ⟨A, hA_max.prop, hA_max⟩
  choose A hA_mem hA_max using hmax
  have hnot_all_cnt : ¬ ∀ n : ℕ, (A n).Countable := by
    intro hcnt
    have hcover : ∀ n : ℕ, ∀ z : X, ∃ x ∈ A n, dist z x < 1 / ((n : ℝ) + 1) := fun n z ↦ by
      by_contra! hfar
      have hins : insert z (A n) ∈ sep n := fun x hx y hy hne ↦ by
        rcases hx with rfl | hxA
        · rcases hy with rfl | hyA
          · exact False.elim (hne rfl)
          · exact hfar y hyA
        · rcases hy with rfl | hyA
          · rw [dist_comm]; exact hfar x hxA
          · exact hA_mem n x hxA y hyA hne
      have heq := (hA_max n).eq_of_ge hins (subset_insert z (A n))
      have hzA : z ∈ A n := heq ▸ mem_insert z (A n)
      refine absurd (hfar z hzA) ?_
      simp only [one_div, dist_self, inv_nonpos, not_le]
      exact Nat.cast_add_one_pos n
    let D : Set X := ⋃ n : ℕ, A n
    have hD_dense : Dense D := dense_iff_inter_open.mpr fun U hU ⟨z, hzU⟩ ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨x, hxA, hzx⟩ := hcover n z
      refine ⟨x, hball ?_, mem_iUnion.mpr ⟨n, hxA⟩⟩
      simpa only [Metric.mem_ball, dist_comm] using hzx.trans hn
    exact hns ⟨⟨D, countable_iUnion hcnt, hD_dense⟩⟩
  push Not at hnot_all_cnt
  obtain ⟨n, hn_unc⟩ := hnot_all_cnt
  have hloc : ∀ z : X, ∃ V ∈ 𝓝 z, V ∩ A n ⊆ {z} := fun z ↦ by
    let r : ℝ := 1 / (2 * ((n : ℝ) + 1))
    have hr_pos : 0 < r := by positivity
    have hsub : (Metric.ball z r ∩ A n).Subsingleton := fun x ⟨hxB, hxA⟩ y ⟨hyB, hyA⟩ ↦ by
      by_contra hne
      have h1 : 1 / ((n : ℝ) + 1) ≤ dist x y := hA_mem n x hxA y hyA hne
      have h2 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      have hxz : dist x z < r := Metric.mem_ball.mp hxB
      have hyz : dist z y < r := by rw [dist_comm]; exact Metric.mem_ball.mp hyB
      have hr2 : r + r = 1 / ((n : ℝ) + 1) := by
        dsimp only [r]
        have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      linarith
    by_cases hzA : z ∈ A n
    · exact ⟨Metric.ball z r, Metric.ball_mem_nhds z hr_pos, fun y hy ↦
        mem_singleton_iff.mpr (hsub hy ⟨Metric.mem_ball_self hr_pos, hzA⟩)⟩
    · by_cases hex : ∃ x ∈ Metric.ball z r ∩ A n, True
      · obtain ⟨x, hx, -⟩ := hex
        have hxne : x ≠ z := fun h ↦ hzA (h ▸ hx.2)
        have hpos : 0 < min r (dist x z) := lt_min hr_pos (dist_pos.mpr hxne)
        refine ⟨Metric.ball z (min r (dist x z)), Metric.ball_mem_nhds z hpos, fun y hy ↦ ?_⟩
        have hyB : y ∈ Metric.ball z r :=
          Metric.ball_subset_ball (min_le_left _ _) hy.1
        have hyx : y = x := hsub ⟨hyB, hy.2⟩ hx
        have hlt : dist y z < dist x z := (Metric.mem_ball.mp hy.1).trans_le (min_le_right _ _)
        exact False.elim (lt_irrefl _ (hyx ▸ hlt))
      · refine ⟨Metric.ball z r, Metric.ball_mem_nhds z hr_pos, fun y hy ↦ ?_⟩
        exact False.elim (hex ⟨y, hy, trivial⟩)
  obtain ⟨hclosed, hdisc⟩ := isClosed_and_discrete_of_local_subsingleton hloc
  exact ⟨A n, hn_unc, hclosed, hdisc⟩

/-- Every non-separable metrizable space contains an uncountable closed discrete subset. -/
theorem exists_uncountable_closed_discrete_of_not_separableSpace
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] (hns : ¬ SeparableSpace X) :
    ∃ D : Set X, ¬ D.Countable ∧ IsClosed D ∧ DiscreteTopology D := by
  let : MetricSpace X := metrizableSpaceMetric X
  exact Metric.exists_uncountable_closed_discrete_of_not_separableSpace hns

/-- Every $\sigma$-compact metrizable space is second-countable. -/
theorem secondCountableTopology_of_sigmaCompactSpace_of_metrizableSpace
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SigmaCompactSpace X] :
    SecondCountableTopology X := by
  let : MetricSpace X := metrizableSpaceMetric X
  have hsep : SeparableSpace X := by
    obtain ⟨K, hKc, hKcov⟩ := SigmaCompactSpace.exists_compact_covering (X := X)
    have htb : ∀ n m : ℕ, ∃ F : Set X, F.Finite ∧
        K n ⊆ ⋃ c ∈ F, Metric.ball c (1 / ((m : ℝ) + 1)) := fun n m ↦
      Metric.totallyBounded_iff.mp (hKc n).totallyBounded (1 / ((m : ℝ) + 1)) (by positivity)
    choose F hF_fin hF_cov using htb
    let D : Set X := ⋃ n : ℕ, ⋃ m : ℕ, F n m
    refine ⟨⟨D, countable_iUnion fun n ↦ countable_iUnion fun m ↦ (hF_fin n m).countable, ?_⟩⟩
    rw [dense_iff_inter_open]
    intro U hU ⟨z, hzU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hzn⟩ := mem_iUnion.mp (hKcov.symm ▸ mem_univ z)
    obtain ⟨c, hcF, hzc⟩ := mem_iUnion₂.mp (hF_cov n m hzn)
    exact ⟨c, hball ((Metric.mem_ball.mp hzc).trans hm |>.trans_eq' (dist_comm _ _)),
      mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, hcF⟩⟩⟩
  exact UniformSpace.secondCountable_of_separable X

/-- For a metrizable space $X$, being locally compact and $\sigma$-compact is equivalent to being
locally compact and second-countable. -/
theorem locallyCompact_sigmaCompact_iff_secondCountable_of_metrizable
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X] :
    (LocallyCompactSpace X ∧ SigmaCompactSpace X) ↔
      (LocallyCompactSpace X ∧ SecondCountableTopology X) :=
  ⟨fun ⟨hlc, hσ⟩ ↦
      ⟨hlc, @secondCountableTopology_of_sigmaCompactSpace_of_metrizableSpace X _ _ hσ⟩,
    fun ⟨hlc, hsc⟩ ↦ ⟨hlc, @sigmaCompactSpace_of_locallyCompact_secondCountable X _ hlc hsc⟩⟩

end MetricNonSeparable

/-! ### 4. $k$-spaces, $k_\omega$-spaces, `[0, ω₁)`, and the space of irrationals -/

section KSpaceAndKOmega

/-- Any $T_1$ compactly generated space ($k$-space) in which every compact subset is finite must
be discrete. -/
theorem discreteTopology_of_compactlyGeneratedSpace_of_finite_compact
    {X : Type*} [TopologicalSpace X] [CompactlyGeneratedSpace X] [T1Space X]
    (hfin : ∀ K : Set X, IsCompact K → K.Finite) : DiscreteTopology X :=
  discreteTopology_iff_forall_isClosed.mpr fun _ ↦
    CompactlyGeneratedSpace.isClosed fun K hK ↦ ((hfin K hK).subset inter_subset_right).isClosed

/-- Sharpness witness for `[T1Space X]` in
`discreteTopology_of_compactlyGeneratedSpace_of_finite_compact`: the two-point indiscrete space
`WithTopology Bool ⊤` is a `CompactlyGeneratedSpace` whose every compact subset is finite, yet it
is not discrete. -/
theorem not_discreteTopology_indiscrete_bool :
    CompactlyGeneratedSpace (WithTopology Bool ⊤) ∧
      (∀ K : Set (WithTopology Bool ⊤), IsCompact K → K.Finite) ∧
      ¬ DiscreteTopology (WithTopology Bool ⊤) := by
  have : CompactlyGeneratedSpace (WithTopology Bool ⊤) := inferInstance
  refine ⟨this, fun K _ ↦ Set.toFinite K, fun hdisc ↦ ?_⟩
  have hopen : IsOpen ({WithTopology.toTopology ⊤ true} : Set (WithTopology Bool ⊤)) :=
    @isOpen_discrete _ _ hdisc _
  rcases (IndiscreteTopology.isOpen_iff _).mp hopen with h | h
  · exact (Set.singleton_nonempty _).ne_empty h
  · have hmem := h.symm ▸ Set.mem_univ (WithTopology.toTopology ⊤ false)
    exact Bool.false_ne_true (congrArg WithTopology.ofTopology (Set.mem_singleton_iff.mp hmem))

variable (X : Type*) [TopologicalSpace X] in
/-- A topological space $X$ is a *$k_\omega$-space* if its topology is coherent with a countable
covering $(K_n)_{n \in \mathbb{N}}$ of compact subsets of $X$. -/
class IsKOmegaSpace : Prop where
  /-- Existence of a countable compact covering generating the topology of $X$. -/
  exists_isCompact_isCoherentWith :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (⋃ n, K n = Set.univ) ∧
      Topology.IsCoherentWith (Set.range K)

/-- Unfolding characterization of `TopologicalSpace.IsKOmegaSpace`. -/
@[grind =]
theorem isKOmegaSpace_iff {X : Type*} [TopologicalSpace X] :
    IsKOmegaSpace X ↔
      ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (⋃ n, K n = Set.univ) ∧
        Topology.IsCoherentWith (Set.range K) :=
  ⟨fun h ↦ h.exists_isCompact_isCoherentWith, fun h ↦ ⟨h⟩⟩

/-- Every $k_\omega$-space is $\sigma$-compact. -/
theorem IsKOmegaSpace.to_sigmaCompactSpace {X : Type*} [TopologicalSpace X] [h : IsKOmegaSpace X] :
    SigmaCompactSpace X := by
  obtain ⟨K, hKc, hKcov, -⟩ := h.exists_isCompact_isCoherentWith
  exact ⟨⟨K, hKc, hKcov⟩⟩

/-- Every $k_\omega$-space is compactly coherent. -/
theorem IsKOmegaSpace.to_compactlyCoherentSpace {X : Type*} [TopologicalSpace X]
    [h : IsKOmegaSpace X] : CompactlyCoherentSpace X := by
  obtain ⟨K, hKc, -, hKcoh⟩ := h.exists_isCompact_isCoherentWith
  exact ⟨hKcoh.mono fun _ ⟨n, hn⟩ ↦ hn ▸ hKc n⟩

/-- Every weakly locally compact $\sigma$-compact space is a $k_\omega$-space. -/
theorem IsKOmegaSpace.of_weaklyLocallyCompact_sigmaCompact {X : Type*} [TopologicalSpace X]
    [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] : IsKOmegaSpace X := by
  classical
  obtain ⟨L, hLc, hLcov⟩ := SigmaCompactSpace.exists_compact_covering (X := X)
  choose C hCc hCx using fun x : X ↦ exists_compact_mem_nhds x
  choose T hT using fun n : ℕ ↦
    (hLc n).elim_finite_subcover (fun x : X ↦ interior (C x)) (fun _ ↦ isOpen_interior)
      fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hCx x)⟩
  let M : ℕ → Set X := fun n ↦ ⋃ x ∈ T n, C x
  refine ⟨⟨M, fun n ↦ (T n).isCompact_biUnion fun x _ ↦ hCc x, ?_, ?_⟩⟩
  · refine eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨n, hzn⟩ := mem_iUnion.mp (hLcov.symm ▸ mem_univ z)
    obtain ⟨x, hxT, hzx⟩ := mem_iUnion₂.mp (hT n hzn)
    exact mem_iUnion.mpr ⟨n, mem_biUnion hxT (interior_subset hzx)⟩
  · refine Topology.IsCoherentWith.of_nhds fun z ↦ ?_
    obtain ⟨n, hzn⟩ := mem_iUnion.mp (hLcov.symm ▸ mem_univ z)
    refine ⟨M n, mem_range_self n, ?_⟩
    exact Filter.mem_of_superset
      ((isOpen_biUnion fun x _ ↦ isOpen_interior).mem_nhds (hT n hzn))
      (iUnion₂_mono fun x _ ↦ interior_subset)

/-- Every locally compact $\sigma$-compact space is a $k_\omega$-space. -/
theorem IsKOmegaSpace.of_locallyCompact_sigmaCompact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] : IsKOmegaSpace X :=
  IsKOmegaSpace.of_weaklyLocallyCompact_sigmaCompact

/-- Every $k_\omega$-space $X$ is a quotient of the topological disjoint union
$\Sigma_{n \in \mathbb{N}} K_n$ of countably many compact subspaces $K_n \subseteq X$. -/
theorem isQuotientMap_sigma_of_isKOmegaSpace {X : Type*} [TopologicalSpace X]
    [h : IsKOmegaSpace X] :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧
      IsQuotientMap (fun p : Σ n : ℕ, K n ↦ (p.2 : X)) := by
  obtain ⟨K, hKc, hKcov, hKcoh⟩ := h.exists_isCompact_isCoherentWith
  refine ⟨K, hKc, ?_⟩
  rw [isQuotientMap_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [isCoinducing_iff]
    have hcont : Continuous (fun p : Σ n : ℕ, K n ↦ (p.2 : X)) :=
      continuous_sigma_iff.mpr fun _ ↦ continuous_subtypeVal
    intro U
    exact ⟨fun hU ↦ hKcoh.isOpen_iff.mpr fun s ⟨n, hn⟩ ↦ hn ▸ (isOpen_sigma_iff.mp hU n),
      fun hU ↦ hU.preimage hcont⟩
  · obtain ⟨n, hxn⟩ := mem_iUnion.mp (hKcov.symm ▸ mem_univ x)
    exact ⟨⟨n, ⟨x, hxn⟩⟩, rfl⟩

end KSpaceAndKOmega

section OrdinalAndIrrationalWitnesses

/-- The space `FirstUncountableOrdinal` ($[0, \omega_1)$) is first-countable in its order
topology. -/
theorem firstCountableTopology_firstUncountableOrdinal_order :
    FirstCountableTopology FirstUncountableOrdinal := by
  refine ⟨fun a ↦ ?_⟩
  rw [nhds_eq_order a]
  have hcnt : (Set.Iio a).Countable := by
    have hord : (Set.Iio a.val).Countable :=
      Cardinal.countable_Iio_of_lt_omega_one (lt_of_lt_of_eq a.property (Cardinal.ord_aleph 1))
    exact (hord.preimage Subtype.val_injective).mono fun _ h ↦ h
  have : Filter.IsCountablyGenerated (⨅ x ∈ Iio a, 𝓟 (Ioi x)) := by
    rw [show (⨅ x ∈ Iio a, 𝓟 (Ioi x)) = ⨅ x : ↥(Set.Iio a), 𝓟 (Ioi x.val) from iInf_subtype']
    have : Countable ↥(Set.Iio a) := hcnt.to_subtype
    exact inferInstance
  have hsucc_lt : Order.succ a.val < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt a.property
  let a' : FirstUncountableOrdinal := ⟨Order.succ a.val, hsucc_lt⟩
  have ha_lt : a < a' := Order.lt_succ a.val
  have hright_eq : (⨅ b ∈ Ioi a, 𝓟 (Iio b)) = 𝓟 (Iio a') :=
    le_antisymm (iInf₂_le a' ha_lt) (le_iInf₂ fun b hab ↦
      principal_mono.mpr (Iio_subset_Iio (Subtype.coe_le_coe.mp
        (Order.succ_le_of_lt (Subtype.coe_lt_coe.mpr hab)))))
  have : Filter.IsCountablyGenerated (⨅ b ∈ Ioi a, 𝓟 (Iio b)) := by
    rw [hright_eq]
    exact inferInstance
  exact inferInstance

/-- The space `FirstUncountableOrdinal` ($[0, \omega_1)$) is pseudocompact. -/
theorem isPseudocompact_firstUncountableOrdinal :
    IsPseudocompact FirstUncountableOrdinal := by
  have : CountablyCompactSpace FirstUncountableOrdinal :=
    countablyCompactSpace_firstUncountableOrdinal
  infer_instance

/-- Summary of the topological properties of $[0, \omega_1)$ (`FirstUncountableOrdinal`): it is
first-countable, locally compact, and pseudocompact, yet neither $\sigma$-compact nor
paracompact. -/
theorem firstUncountableOrdinal_properties :
    FirstCountableTopology FirstUncountableOrdinal ∧
      LocallyCompactSpace FirstUncountableOrdinal ∧
      IsPseudocompact FirstUncountableOrdinal ∧
      ¬ SigmaCompactSpace FirstUncountableOrdinal ∧
      ¬ ParacompactSpace FirstUncountableOrdinal :=
  ⟨firstCountableTopology_firstUncountableOrdinal_order,
    locallyCompactSpace_firstUncountableOrdinal,
    isPseudocompact_firstUncountableOrdinal,
    not_sigmaCompactSpace_firstUncountableOrdinal,
    not_paracompactSpace_firstUncountableOrdinal⟩

/-- The space of irrational numbers $\{x \in \mathbb{R} \mid \mathrm{Irrational}\, x\}$ is not
weakly locally compact. -/
theorem not_weaklyLocallyCompactSpace_irrational :
    ¬ WeaklyLocallyCompactSpace {x : ℝ // Irrational x} := by
  intro hlc
  have := hlc
  let x₀ : {x : ℝ // Irrational x} := ⟨Real.sqrt 2, irrational_sqrt_two⟩
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x₀
  rw [nhds_subtype, mem_comap] at hKx
  obtain ⟨U, hUx, hUK⟩ := hKx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior) x₀.val
    (mem_interior_iff_mem_nhds.mpr hUx)
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show x₀.val < x₀.val + ε by linarith)
  have hseq_ex : ∀ n : ℕ, ∃ y : ℝ, Irrational y ∧
      (q : ℝ) < y ∧ y < min (x₀.val + ε) ((q : ℝ) + 1 / ((n : ℝ) + 1)) := fun n ↦
    exists_irrational_btwn
      (lt_min hq_hi (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  choose y hy_irr hy_lo hy_hi using hseq_ex
  let p : ℕ → {x : ℝ // Irrational x} := fun n ↦ ⟨y n, hy_irr n⟩
  have hpK : ∀ n, p n ∈ K := fun n ↦ by
    refine hUK (interior_subset (s := U) (hball ?_))
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : (q : ℝ) < y n := hy_lo n
    have h2 : y n < x₀.val + ε := (hy_hi n).trans_le (min_le_left _ _)
    constructor <;> linarith
  obtain ⟨z, hzK, φ, hφ, hz_lim⟩ := hKc.isSeqCompact hpK
  have hz_real : Tendsto (fun n ↦ (p (φ n)).val) atTop (𝓝 z.val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hz_lim
  have hq_real : Tendsto y atTop (𝓝 (q : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [one_div, add_zero] using
        (tendsto_const_nhds (x := (q : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hy_lo n).le) (fun n ↦ (hy_hi n).le.trans (min_le_right _ _))
  have heq : z.val = (q : ℝ) := tendsto_nhds_unique hz_real (hq_real.comp hφ.tendsto_atTop)
  exact z.property ⟨q, heq.symm⟩

/-- The space of irrational numbers $\{x \in \mathbb{R} \mid \mathrm{Irrational}\, x\}$ is not
locally compact. -/
theorem not_locallyCompactSpace_irrational :
    ¬ LocallyCompactSpace {x : ℝ // Irrational x} :=
  fun _ ↦ not_weaklyLocallyCompactSpace_irrational inferInstance

private noncomputable def cfStep (x : {r : ℝ // Irrational r}) : {r : ℝ // Irrational r} :=
  ⟨(x.val - (⌊x.val⌋ : ℝ))⁻¹, (x.property.sub_intCast ⌊x.val⌋).inv⟩

private lemma continuous_cfStep : Continuous cfStep := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hlo : (⌊x.val⌋ : ℝ) < x.val :=
    lt_of_le_of_ne (Int.floor_le x.val) (fun h ↦ x.property.ne_int ⌊x.val⌋ h.symm)
  have hhi : x.val < (⌊x.val⌋ : ℝ) + 1 := Int.lt_floor_add_one x.val
  let U : Set {r : ℝ // Irrational r} := Subtype.val ⁻¹' Ioo (⌊x.val⌋ : ℝ) ((⌊x.val⌋ : ℝ) + 1)
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_subtypeVal
  have hxU : x ∈ U := ⟨hlo, hhi⟩
  have hfloor_eq : ∀ y ∈ U, ⌊y.val⌋ = ⌊x.val⌋ := fun y hy ↦
    Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
  have hcont_at : ContinuousAt (fun y : {r : ℝ // Irrational r} ↦ (y.val - (⌊x.val⌋ : ℝ))⁻¹) x :=
    (continuous_subtypeVal.sub continuous_const).continuousAt.inv₀ (sub_ne_zero.mpr hlo.ne')
  refine hcont_at.congr (Filter.eventually_of_mem (hUo.mem_nhds hxU) fun y hy ↦ ?_)
  dsimp only [cfStep]
  rw [hfloor_eq y hy]

private noncomputable def cfDigit (x : {r : ℝ // Irrational r}) : ℕ :=
  Int.toNat (⌊x.val⌋ - 1)

private lemma continuous_cfDigit : Continuous cfDigit := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hlo : (⌊x.val⌋ : ℝ) < x.val :=
    lt_of_le_of_ne (Int.floor_le x.val) (fun h ↦ x.property.ne_int ⌊x.val⌋ h.symm)
  have hhi : x.val < (⌊x.val⌋ : ℝ) + 1 := Int.lt_floor_add_one x.val
  let U : Set {r : ℝ // Irrational r} := Subtype.val ⁻¹' Ioo (⌊x.val⌋ : ℝ) ((⌊x.val⌋ : ℝ) + 1)
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_subtypeVal
  refine (continuousAt_const (y := cfDigit x)).congr
    (Filter.eventually_of_mem (hUo.mem_nhds ⟨hlo, hhi⟩) fun y hy ↦ ?_)
  dsimp only [cfDigit]
  rw [Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩]

private lemma rat_inv_sub_nat_den_lt {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    (q⁻¹ - (k : ℚ)).den < q.den := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
  have hnum_lt : q.num < (q.den : ℤ) := by
    have hlt := hq1
    rw [← Rat.num_div_den q, div_lt_one (by exact_mod_cast q.pos)] at hlt
    exact_mod_cast hlt
  have hinv_dvd : ((q⁻¹).den : ℤ) ∣ q.num := by
    rw [Rat.inv_def]
    exact Rat.den_dvd q.den q.num
  have hinv_le : (q⁻¹).den ≤ q.num.natAbs := by
    have hd := Int.natCast_dvd.mp (Int.dvd_natAbs.mpr hinv_dvd)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hnum_pos.ne') hd
  have hsub_dvd : (q⁻¹ - (k : ℚ)).den ∣ (q⁻¹).den := by simp
  have hsub_le : (q⁻¹ - (k : ℚ)).den ≤ (q⁻¹).den := Nat.le_of_dvd (Rat.pos _) hsub_dvd
  have hnatabs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  omega

/-- There exists a continuous surjection from the space of irrational numbers
$\{x \in \mathbb{R} \mid \mathrm{Irrational}\, x\}$ onto the Baire space
$\mathbb{N}^{\mathbb{N}}$. -/
theorem exists_continuous_surjective_irrational_nat_to_nat :
    ∃ f : {x : ℝ // Irrational x} → (ℕ → ℕ), Continuous f ∧ Surjective f := by
  let f : {x : ℝ // Irrational x} → (ℕ → ℕ) := fun x n ↦ cfDigit (cfStep^[n + 1] x)
  have hf_cont : Continuous f :=
    continuous_pi fun n ↦ continuous_cfDigit.comp (continuous_cfStep.iterate (n + 1))
  refine ⟨f, hf_cont, fun a ↦ ?_⟩
  let b : ℕ → ℝ := fun n ↦ (a n : ℝ) + 1
  have hb_ge : ∀ n, (1 : ℝ) ≤ b n := fun n ↦ by
    dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) (a n)]
  let T : ℕ → ℝ → ℝ := fun n t ↦ 1 / (b n + t)
  have hT_maps : ∀ n, MapsTo (T n) (Icc 0 1) (Icc 0 1) := fun n t ⟨ht0, _⟩ ↦ by
    dsimp only [T]
    have hden : 1 ≤ b n + t := by linarith [hb_ge n]
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hT_cont : ∀ n, ContinuousOn (T n) (Icc 0 1) := fun n ↦
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun t ⟨ht0, _⟩ ↦ by linarith [hb_ge n]
  have hT_inj : ∀ n, InjOn (T n) (Icc 0 1) := fun n t₁ ⟨h10, _⟩ t₂ ⟨h20, _⟩ heq ↦ by
    have hden1 : 0 < b n + t₁ := by linarith [hb_ge n]
    have hden2 : 0 < b n + t₂ := by linarith [hb_ge n]
    have := congrArg (fun z : ℝ ↦ z⁻¹) heq
    simp only [T, one_div, inv_inv] at this
    linarith
  let F : ℕ → ℝ → ℝ := Nat.rec id fun n prev ↦ prev ∘ T n
  have hF_prop : ∀ n, ContinuousOn (F n) (Icc 0 1) ∧ MapsTo (F n) (Icc 0 1) (Icc 0 1) ∧
      InjOn (F n) (Icc 0 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨continuousOn_id, mapsTo_id _, Set.injOn_id _⟩
    | succ n ih =>
      obtain ⟨hc, hm, hi⟩ := ih
      exact ⟨hc.comp (hT_cont n) (hT_maps n), hm.comp (hT_maps n), hi.comp (hT_inj n) (hT_maps n)⟩
  let K : ℕ → Set ℝ := fun n ↦ F n '' Icc 0 1
  have hK_step : ∀ n, K (n + 1) ⊆ K n := fun n ↦ by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨T n t, hT_maps n ht, rfl⟩
  have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ ⟨F n 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦ isCompact_Icc.image_of_continuousOn (hF_prop n).1
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ (hK_comp n).isClosed
  obtain ⟨x₀, hx₀⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_step hK_ne (hK_comp 0)
      hK_closed
  have ht_ex : ∀ n, ∃! t ∈ Icc (0 : ℝ) 1, F n t = x₀ := fun n ↦ by
    obtain ⟨t, ht, hFt⟩ := mem_iInter.mp hx₀ n
    exact ⟨t, ⟨ht, hFt⟩, fun s ⟨hs, hFs⟩ ↦ (hF_prop n).2.2 hs ht (hFs.trans hFt.symm)⟩
  choose t ht_mem ht_Ft using fun n ↦ (ht_ex n).exists
  have ht_uniq : ∀ n s, s ∈ Icc (0 : ℝ) 1 → F n s = x₀ → s = t n := fun n s hs hFs ↦
    (ht_ex n).unique ⟨hs, hFs⟩ ⟨ht_mem n, ht_Ft n⟩
  have ht_step : ∀ n, t n = 1 / (b n + t (n + 1)) := fun n ↦
    (ht_uniq n (T n (t (n + 1))) (hT_maps n (ht_mem (n + 1))) (ht_Ft (n + 1))).symm
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by
    rw [ht_step n]
    have : 0 ≤ t (n + 1) := (ht_mem (n + 1)).1
    have := hb_ge n
    positivity
  have ht_lt_one : ∀ n, t n < 1 := fun n ↦ by
    rw [ht_step n]
    have := hb_ge n
    have := ht_pos (n + 1)
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hx₀_eq : x₀ = t 0 := (ht_Ft 0).symm
  have hx₀_irr : Irrational x₀ := by
    by_contra hnot
    obtain ⟨q₀, rfl⟩ := exists_rat_of_not_irrational hnot
    let q : ℕ → ℚ := Nat.rec q₀ fun n prev ↦ prev⁻¹ - ((a n + 1 : ℕ) : ℚ)
    have hq_eq : ∀ n : ℕ, (Rat.cast (q n) : ℝ) = t n := fun n ↦ by
      induction n with
      | zero => exact hx₀_eq
      | succ n ih =>
        have hstep := ht_step n
        have ht_ne : t n ≠ 0 := (ht_pos n).ne'
        have hinv : t (n + 1) = (t n)⁻¹ - b n := by
          have := congrArg (fun z : ℝ ↦ z⁻¹) hstep
          simp only [one_div, inv_inv] at this
          linarith
        have hq_succ : q (n + 1) = (q n)⁻¹ - ((a n + 1 : ℕ) : ℚ) := rfl
        rw [hq_succ, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
          ih, hinv]
    have hq_bounds : ∀ n, 0 < q n ∧ q n < 1 := fun n ↦ by
      have h0 : ((0 : ℚ) : ℝ) < (Rat.cast (q n) : ℝ) := by simpa [hq_eq n] using ht_pos n
      have h1 : (Rat.cast (q n) : ℝ) < ((1 : ℚ) : ℝ) := by simpa [hq_eq n] using ht_lt_one n
      exact ⟨Rat.cast_lt.mp h0, Rat.cast_lt.mp h1⟩
    have hq_anti : ∀ n, (q (n + 1)).den < (q n).den := fun n ↦
      rat_inv_sub_nat_den_lt (hq_bounds n).1 (hq_bounds n).2 (a n + 1)
    have hle : ∀ n, (q n).den + n ≤ (q 0).den := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => have := hq_anti n; omega
    have hlt := hle ((q 0).den + 1)
    omega
  let x : {r : ℝ // Irrational r} := ⟨x₀, hx₀_irr⟩
  have hcf_eq : ∀ n : ℕ, (cfStep^[n + 1] x).val = b n + t (n + 1) := fun n ↦ by
    induction n with
    | zero =>
      change (cfStep x).val = b 0 + t 1
      dsimp only [cfStep, x]
      have hfloor0 : ⌊x₀⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by simpa using (hx₀_eq ▸ ht_pos 0).le, by simpa using hx₀_eq ▸ ht_lt_one 0⟩
      rw [hfloor0, Int.cast_zero, sub_zero]
      have := congrArg (fun z : ℝ ↦ z⁻¹) (ht_step 0)
      simpa [one_div, hx₀_eq] using this
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [cfStep]
      rw [ih]
      have hfloor_n : ⌊b n + t (n + 1)⌋ = ((a n + 1 : ℕ) : ℤ) := by
        apply Int.floor_eq_iff.mpr
        have hbn : b n = (((a n + 1 : ℕ) : ℤ) : ℝ) := by dsimp only [b]; push_cast; ring
        rw [hbn]
        exact ⟨by linarith [(ht_pos (n + 1)).le], by linarith [ht_lt_one (n + 1)]⟩
      rw [hfloor_n]
      have hbn' : b n + t (n + 1) - (((a n + 1 : ℕ) : ℤ) : ℝ) = t (n + 1) := by
        dsimp only [b]; push_cast; ring
      rw [hbn']
      have := congrArg (fun z : ℝ ↦ z⁻¹) (ht_step (n + 1))
      simpa [one_div] using this
  refine ⟨x, funext fun n ↦ ?_⟩
  dsimp only [f, cfDigit]
  rw [hcf_eq n]
  have hfloor_n : ⌊b n + t (n + 1)⌋ = (a n : ℤ) + 1 := by
    apply Int.floor_eq_iff.mpr
    dsimp only [b]
    push_cast
    exact ⟨by linarith [(ht_pos (n + 1)).le], by linarith [ht_lt_one (n + 1)]⟩
  rw [hfloor_n]
  simp

/-- Every nonempty Polish space is a continuous surjective image of the space of irrational
numbers $\{x \in \mathbb{R} \mid \mathrm{Irrational}\, x\}$. -/
theorem exists_continuous_surjective_irrational_of_polishSpace
    (α : Type*) [TopologicalSpace α] [PolishSpace α] [Nonempty α] :
    ∃ f : {x : ℝ // Irrational x} → α, Continuous f ∧ Surjective f := by
  obtain ⟨g, hg_cont, hg_surj⟩ := exists_continuous_surjective_irrational_nat_to_nat
  obtain ⟨h, hh_cont, hh_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective α
  exact ⟨h ∘ g, hh_cont.comp hg_cont, hh_surj.comp hg_surj⟩

end OrdinalAndIrrationalWitnesses

end TopologicalSpace
