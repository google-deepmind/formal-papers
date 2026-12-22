module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.GroupTheory.Amenable.Foelner

import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.GroupTheory.Amenable.Int

/-!
# Mean Topological Dimension and Function Perturbation Encoding

This module formalizes finite open-cover order and dimension, group-join covers, mean topological
dimension for group actions, honest partitions of unity on pseudometric spaces, general-position
perturbation in the unit cube $[0, 1]^N$, and Gutman–Tsukamoto's function perturbation encoding
lemma.

## Main declarations

- `Dynamics.coverOrder`, `Dynamics.coverDim`, `Dynamics.coverRestrict`, `Dynamics.coverSmul`,
  `Dynamics.finsetCoverJoin`: order $\mathrm{ord}(\mathcal{U})$, cover dimension
  $\dim(\mathcal{U})$, subspace restriction, group translation, and group-join
  $\bigvee_{g \in S} g^{-1} \mathcal{U}$.
- `MulAction.HasMeanDimLT`, `MulAction.meanDim`: mean topological dimension predicate
  $\mathrm{mdim}(G \curvearrowright X) < M$ and extended real value in $[0, \infty]$.
- `Dynamics.openIndicatorFn`, `Dynamics.exists_honest_partitionOfUnity`: continuous distance-to-
  complement indicators and honest partitions of unity on pseudometric spaces.
- `Dynamics.Encodes`, `Dynamics.not_pi_Ioo_subset_biUnion_submodule`,
  `Dynamics.exists_linearIndependent_pi_near`, `Dynamics.exists_perturbation_encodes`: cover
  encoding predicate, box avoidance of proper subspaces, general-position perturbation in
  $[0, 1]^N$, and coordinate-projection encoding.

## References

* Petr Naryshkin, *URP, comparison, mean dimension, and sharp shift embeddability*,
  arXiv:2410.01757 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal Pointwise symmDiff

namespace Dynamics

section CoverOrderAndDim

variable {X : Type*}

/-- The intersection order $\mathrm{ord}(\mathcal{U}) = \sup_{x \in X}
|\{U \in \mathcal{U} \mid x \in U\}|$ of a finite collection of subsets $\mathcal{U}$. -/
noncomputable def coverOrder (𝒰 : Finset (Set X)) : ℕ :=
  let := Classical.propDecidable
  sSup (Set.range fun x : X ↦ (𝒰.filter fun U ↦ x ∈ U).card)

/-- Definitional formula for `Dynamics.coverOrder`. -/
theorem coverOrder_def (𝒰 : Finset (Set X)) :
    coverOrder 𝒰 =
      let := Classical.propDecidable
      sSup (Set.range fun x : X ↦ (𝒰.filter fun U ↦ x ∈ U).card) := rfl

private lemma filter_card_eq_ncard {𝒰 : Finset (Set X)} (x : X)
    [DecidablePred fun U : Set X ↦ x ∈ U] :
    (𝒰.filter fun U ↦ x ∈ U).card = {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.ncard := by
  have hfin : {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.Finite :=
    𝒰.finite_toSet.subset fun _ h ↦ h.1
  rw [Set.ncard_eq_toFinset_card _ hfin]; congr 1; ext U; simp

private lemma bddAbove_coverOrder_range (𝒰 : Finset (Set X)) :
    let := Classical.propDecidable
    BddAbove (Set.range fun x : X ↦ (𝒰.filter fun U ↦ x ∈ U).card) := by
  classical exact ⟨𝒰.card, by rintro _ ⟨x, rfl⟩; exact Finset.card_filter_le 𝒰 _⟩

/-- On an empty space, `Dynamics.coverOrder 𝒰 = 0`. -/
@[simp, grind =]
theorem coverOrder_empty_space [IsEmpty X] (𝒰 : Finset (Set X)) : coverOrder 𝒰 = 0 := by
  classical dsimp [coverOrder]; rw [Set.range_eq_empty, sSup_empty]; rfl

/-- Upper bound on `Dynamics.coverOrder` from a pointwise multiplicity bound. -/
theorem coverOrder_le_of_forall (𝒰 : Finset (Set X)) {n : ℕ}
    (h : ∀ x : X, {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.ncard ≤ n) : coverOrder 𝒰 ≤ n := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · exact csSup_le (Set.range_nonempty _)
      fun _ ⟨x, hx⟩ ↦ hx ▸ (filter_card_eq_ncard x).trans_le (h x)

/-- `coverOrder 𝒰 ≤ n` iff every point lies in at most `n` sets of `𝒰`. -/
theorem coverOrder_le_iff {𝒰 : Finset (Set X)} {n : ℕ} :
    coverOrder 𝒰 ≤ n ↔ ∀ x : X, {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.ncard ≤ n := by
  classical
  refine ⟨fun h x ↦ ?_, coverOrder_le_of_forall 𝒰⟩
  rw [← filter_card_eq_ncard x]
  exact (le_csSup (bddAbove_coverOrder_range 𝒰) ⟨x, rfl⟩).trans h

/-- Filter-cardinality form of `Dynamics.coverOrder_le_iff`. -/
theorem coverOrder_le_iff_filter_card {𝒰 : Finset (Set X)}
    [∀ x : X, DecidablePred fun U : Set X ↦ x ∈ U] {n : ℕ} :
    coverOrder 𝒰 ≤ n ↔ ∀ x : X, (𝒰.filter fun U ↦ x ∈ U).card ≤ n := by
  simp_rw [filter_card_eq_ncard, coverOrder_le_iff]

private lemma ncard_mem_le_coverOrder (𝒰 : Finset (Set X)) (x : X) :
    {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.ncard ≤ coverOrder 𝒰 :=
  have : Nonempty X := ⟨x⟩
  coverOrder_le_iff.mp le_rfl x

/-- The order of the empty collection is `0`. -/
@[simp, grind =]
theorem coverOrder_empty : coverOrder (∅ : Finset (Set X)) = 0 :=
  Nat.eq_zero_of_le_zero (coverOrder_le_of_forall ∅ fun _ ↦ by simp)

/-- Subset monotonicity of `Dynamics.coverOrder`. -/
theorem coverOrder_mono {𝒰 𝒱 : Finset (Set X)} (h : 𝒰 ⊆ 𝒱) :
    coverOrder 𝒰 ≤ coverOrder 𝒱 :=
  coverOrder_le_of_forall 𝒰 fun x ↦ by
    have hsub : {U : Set X | U ∈ 𝒰 ∧ x ∈ U} ⊆ {U : Set X | U ∈ 𝒱 ∧ x ∈ U} :=
      fun _ hU ↦ ⟨h hU.1, hU.2⟩
    exact (Set.ncard_le_ncard hsub (𝒱.finite_toSet.subset fun _ hU ↦ hU.1)).trans
      (ncard_mem_le_coverOrder 𝒱 x)

/-- Subadditivity of `Dynamics.coverOrder` under union. -/
theorem coverOrder_union_le [DecidableEq (Set X)] (𝒰 𝒱 : Finset (Set X)) :
    coverOrder (𝒰 ∪ 𝒱) ≤ coverOrder 𝒰 + coverOrder 𝒱 := by
  refine coverOrder_le_of_forall (𝒰 ∪ 𝒱) fun x ↦ ?_
  have hsub : {U : Set X | U ∈ 𝒰 ∪ 𝒱 ∧ x ∈ U} ⊆
      {U : Set X | U ∈ 𝒰 ∧ x ∈ U} ∪ {U : Set X | U ∈ 𝒱 ∧ x ∈ U} := fun U hU ↦
    (Finset.mem_union.mp hU.1).elim (fun h1 ↦ Or.inl ⟨h1, hU.2⟩)
      (fun h2 ↦ Or.inr ⟨h2, hU.2⟩)
  have hfin1 : {U : Set X | U ∈ 𝒰 ∧ x ∈ U}.Finite :=
    𝒰.finite_toSet.subset fun _ h ↦ h.1
  have hfin2 : {U : Set X | U ∈ 𝒱 ∧ x ∈ U}.Finite :=
    𝒱.finite_toSet.subset fun _ h ↦ h.1
  exact (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (ncard_mem_le_coverOrder 𝒰 x) (ncard_mem_le_coverOrder 𝒱 x)))

section CoverDim

variable [TopologicalSpace X]

/-- The cover dimension $\dim(\mathcal{U}) = \inf_{\mathcal{V}} \mathrm{ord}(\mathcal{V})$
over all finite open covers $\mathcal{V}$ refining $\mathcal{U}$. -/
noncomputable def coverDim (𝒰 : Finset (Set X)) : ℕ :=
  sInf {n : ℕ | ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧
    (⋃ V ∈ 𝒱, V) = Set.univ ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
    coverOrder 𝒱 ≤ n}

/-- Definitional formula for `Dynamics.coverDim`. -/
theorem coverDim_def (𝒰 : Finset (Set X)) :
    coverDim 𝒰 = sInf {n : ℕ | ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧
      (⋃ V ∈ 𝒱, V) = Set.univ ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
      coverOrder 𝒱 ≤ n} := rfl

private lemma coverDim_set_nonempty {𝒰 : Finset (Set X)} (h𝒰o : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰c : (⋃ U ∈ 𝒰, U) = Set.univ) :
    {n : ℕ | ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧
      (⋃ V ∈ 𝒱, V) = Set.univ ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
      coverOrder 𝒱 ≤ n}.Nonempty :=
  ⟨coverOrder 𝒰, 𝒰, h𝒰o, h𝒰c, fun U hU ↦ ⟨U, hU, Subset.rfl⟩, le_rfl⟩

/-- For a finite open cover $\mathcal{U}$, `coverDim 𝒰 ≤ n` iff there exists a finite open
refinement of $\mathcal{U}$ of order at most $n$. -/
theorem coverDim_le_iff {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) {n : ℕ} :
    coverDim 𝒰 ≤ n ↔ ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧
      (⋃ V ∈ 𝒱, V) = Set.univ ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧
      coverOrder 𝒱 ≤ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨𝒱, h1, h2, h3, h4⟩ := Nat.sInf_mem (coverDim_set_nonempty h𝒰_open h𝒰_cov)
  exact ⟨𝒱, h1, h2, h3, h4.trans h⟩

/-- Every finite open cover has cover dimension at most its cover order. -/
theorem coverDim_le_coverOrder {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) : coverDim 𝒰 ≤ coverOrder 𝒰 :=
  Nat.sInf_le ⟨𝒰, h𝒰_open, h𝒰_cov, fun U hU ↦ ⟨U, hU, Subset.rfl⟩, le_rfl⟩

/-- If a finite open cover $\mathcal{U}$ refines $\mathcal{V}$, then $\dim(\mathcal{V}) \le
\dim(\mathcal{U})$. -/
theorem coverDim_mono_refinement {𝒰 𝒱 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ)
    (href : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, U ⊆ V) : coverDim 𝒱 ≤ coverDim 𝒰 := by
  obtain ⟨𝒲, h1, h2, h3, h4⟩ := Nat.sInf_mem (coverDim_set_nonempty h𝒰_open h𝒰_cov)
  refine Nat.sInf_le ⟨𝒲, h1, h2, fun W hW ↦ ?_, h4⟩
  obtain ⟨U, hU, hWU⟩ := h3 W hW; obtain ⟨V, hV, hUV⟩ := href U hU
  exact ⟨V, hV, hWU.trans hUV⟩

/-- Every finite open cover admits a finite open refinement of order `coverDim 𝒰`. -/
theorem exists_refinement_coverOrder_eq_coverDim {𝒰 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) :
    ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V) ∧ (⋃ V ∈ 𝒱, V) = Set.univ ∧
      (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ coverOrder 𝒱 = coverDim 𝒰 := by
  obtain ⟨𝒱, h1, h2, h3, h4⟩ := Nat.sInf_mem (coverDim_set_nonempty h𝒰_open h𝒰_cov)
  exact ⟨𝒱, h1, h2, h3, le_antisymm h4 (Nat.sInf_le ⟨𝒱, h1, h2, h3, le_rfl⟩)⟩

/-- If $X$ has covering dimension at most $d$, then every finite open cover $\mathcal{U}$
satisfies $\dim(\mathcal{U}) \le d + 1$. -/
theorem coverDim_le_of_hasCoveringDimLE {d : ℕ} (hdim : HasCoveringDimLE X d)
    {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) : coverDim 𝒰 ≤ d + 1 := by
  classical
  let e := 𝒰.equivFin
  let U' : Fin 𝒰.card → Set X := fun i ↦ (e.symm i).val
  have hU'_cov : (⋃ i, U' i) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰_cov ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨e ⟨U, hU⟩, by simpa [U'] using hxU⟩
  obtain ⟨V, hVo, hVs, hVc, hVk⟩ :=
    hdim 𝒰.card U' (fun i ↦ h𝒰_open _ (e.symm i).property) hU'_cov
  let 𝒱 : Finset (Set X) := Finset.univ.image V
  refine (coverDim_le_iff h𝒰_open h𝒰_cov).mpr ⟨𝒱, ?_, ?_, ?_, ?_⟩
  · rintro W hW; rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩; exact hVo i
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hVc ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨V i, Finset.mem_image_of_mem V (Finset.mem_univ i), hxi⟩
  · rintro W hW; rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩
    exact ⟨U' i, (e.symm i).property, hVs i⟩
  · refine coverOrder_le_of_forall 𝒱 fun x ↦ ?_
    let S : Set (Fin 𝒰.card) := {i : Fin 𝒰.card | x ∈ V i}
    have himg : {W : Set X | W ∈ 𝒱 ∧ x ∈ W} ⊆ V '' S := fun W ⟨hW, hxW⟩ ↦ by
      rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩; exact ⟨i, hxW, rfl⟩
    exact (Set.ncard_le_ncard himg (S.toFinite.image V)).trans
      ((Set.ncard_image_le S.toFinite).trans (hVk x))

end CoverDim

section CoverOperations

/-- Restriction $\mathcal{U}|_Y = \{U \cap Y \mid U \in \mathcal{U}\}$ of a finite collection. -/
noncomputable def coverRestrict (𝒰 : Finset (Set X)) (Y : Set X) : Finset (Set X) :=
  let := Classical.decEq (Set X)
  𝒰.image fun U ↦ U ∩ Y

/-- Definitional formula for `Dynamics.coverRestrict`. -/
theorem coverRestrict_def (𝒰 : Finset (Set X)) (Y : Set X) :
    coverRestrict 𝒰 Y =
      let := Classical.decEq (Set X)
      𝒰.image fun U ↦ U ∩ Y := rfl

/-- Membership characterization for `Dynamics.coverRestrict`. -/
@[simp, grind =]
theorem mem_coverRestrict_iff {𝒰 : Finset (Set X)} {Y V : Set X} :
    V ∈ coverRestrict 𝒰 Y ↔ ∃ U ∈ 𝒰, U ∩ Y = V := by
  classical simp [coverRestrict_def]

/-- Restricting a finite collection to `Set.univ` leaves it unchanged. -/
@[simp]
theorem coverRestrict_univ (𝒰 : Finset (Set X)) : coverRestrict 𝒰 Set.univ = 𝒰 := by
  ext V; simp only [mem_coverRestrict_iff, Set.inter_univ, exists_eq_right]

/-- Group-element translate $g \mathcal{U} = \{g \cdot U \mid U \in \mathcal{U}\}$. -/
noncomputable def coverSmul {G : Type*} [SMul G X] (g : G) (𝒰 : Finset (Set X)) :
    Finset (Set X) :=
  let := Classical.decEq (Set X)
  𝒰.image fun U ↦ g • U

/-- Definitional formula for `Dynamics.coverSmul`. -/
theorem coverSmul_def {G : Type*} [SMul G X] (g : G) (𝒰 : Finset (Set X)) :
    coverSmul g 𝒰 =
      let := Classical.decEq (Set X)
      𝒰.image fun U ↦ g • U := rfl

/-- Membership characterization for `Dynamics.coverSmul`. -/
@[simp, grind =]
theorem mem_coverSmul_iff {G : Type*} [SMul G X] {g : G} {𝒰 : Finset (Set X)} {V : Set X} :
    V ∈ coverSmul g 𝒰 ↔ ∃ U ∈ 𝒰, g • U = V := by
  classical simp [coverSmul_def]

/-- Translating a cover by the identity element leaves it unchanged. -/
@[simp]
theorem coverSmul_one {G : Type*} [Monoid G] [MulAction G X] (𝒰 : Finset (Set X)) :
    coverSmul (1 : G) 𝒰 = 𝒰 := by ext V; simp

/-- Translating a cover respects group multiplication. -/
theorem coverSmul_mul {G : Type*} [Monoid G] [MulAction G X] (g h : G) (𝒰 : Finset (Set X)) :
    coverSmul (g * h) 𝒰 = coverSmul g (coverSmul h 𝒰) := by
  ext V; simp only [mem_coverSmul_iff]
  exact ⟨fun ⟨U, hU, hV⟩ ↦ ⟨h • U, ⟨U, hU, rfl⟩, hV ▸ (mul_smul g h U).symm⟩,
    fun ⟨_, ⟨U, hU, rfl⟩, hV⟩ ↦ ⟨U, hU, hV ▸ mul_smul g h U⟩⟩

/-- For a continuous group action, translating open sets produces open sets. -/
theorem isOpen_mem_coverSmul {G : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X] {g : G} {𝒰 : Finset (Set X)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U)
    {V : Set X} (hV : V ∈ coverSmul g 𝒰) : IsOpen V := by
  rcases mem_coverSmul_iff.mp hV with ⟨U, hU, rfl⟩; exact (h𝒰 U hU).smul g

/-- The finite group-join $\bigvee_{g \in S} g^{-1} \mathcal{U} =
\{\bigcap_{g \in S} g^{-1} \cdot U(g) \mid U : S \to \mathcal{U}\}$. -/
noncomputable def finsetCoverJoin (G : Type*) [Group G] [MulAction G X]
    (S : Finset G) (𝒰 : Finset (Set X)) : Finset (Set X) :=
  let := Classical.decEq (Set X)
  let := Classical.decEq G
  (Fintype.piFinset fun _ : S ↦ 𝒰).image fun f ↦ ⋂ g : S, g.val⁻¹ • f g

/-- Definitional formula for `Dynamics.finsetCoverJoin`. -/
theorem finsetCoverJoin_def (G : Type*) [Group G] [MulAction G X]
    (S : Finset G) (𝒰 : Finset (Set X)) :
    finsetCoverJoin G S 𝒰 =
      let := Classical.decEq (Set X)
      let := Classical.decEq G
      (Fintype.piFinset fun _ : S ↦ 𝒰).image fun f ↦ ⋂ g : S, g.val⁻¹ • f g := rfl

/-- Membership characterization for `Dynamics.finsetCoverJoin`. -/
@[simp, grind =]
theorem mem_finsetCoverJoin_iff {G : Type*} [Group G] [MulAction G X]
    {S : Finset G} {𝒰 : Finset (Set X)} {V : Set X} :
    V ∈ finsetCoverJoin G S 𝒰 ↔
      ∃ f : S → Set X, (∀ g : S, f g ∈ 𝒰) ∧ V = ⋂ g : S, g.val⁻¹ • f g := by
  classical
  simp only [finsetCoverJoin_def, Finset.mem_image, Fintype.mem_piFinset]
  exact ⟨fun ⟨f, hf, hV⟩ ↦ ⟨f, hf, hV.symm⟩,
    fun ⟨f, hf, hV⟩ ↦ ⟨f, hf, hV.symm⟩⟩

/-- For a continuous group action, every member of `finsetCoverJoin G S 𝒰` built from open sets
is open. -/
theorem isOpen_mem_finsetCoverJoin {G : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [ContinuousConstSMul G X] {S : Finset G} {𝒰 : Finset (Set X)}
    (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) {V : Set X} (hV : V ∈ finsetCoverJoin G S 𝒰) :
    IsOpen V := by
  obtain ⟨f, hf, rfl⟩ := mem_finsetCoverJoin_iff.mp hV
  exact isOpen_iInter_of_finite fun g ↦ (h𝒰_open _ (hf g)).smul g.val⁻¹

/-- If $\mathcal{U}$ covers $X$, then `finsetCoverJoin G S 𝒰` also covers $X$. -/
theorem iUnion_finsetCoverJoin_eq_univ {G : Type*} [Group G] [MulAction G X]
    {S : Finset G} {𝒰 : Finset (Set X)} (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) :
    (⋃ V ∈ finsetCoverJoin G S 𝒰, V) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hmem : ∀ g : S, ∃ U, U ∈ 𝒰 ∧ g.val • x ∈ U := fun g ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰_cov ▸ Set.mem_univ (g.val • x))
    exact ⟨U, hU, hxU⟩
  choose f hfU hfg using hmem
  refine Set.mem_iUnion₂.mpr ⟨⋂ g : S, g.val⁻¹ • f g,
    mem_finsetCoverJoin_iff.mpr ⟨f, hfU, rfl⟩, Set.mem_iInter.mpr fun g ↦ ?_⟩
  exact Set.mem_smul_set_iff_inv_smul_mem.mpr (by simpa using hfg g)

end CoverOperations

end CoverOrderAndDim

end Dynamics

namespace MulAction

section MeanDimension

/-- Predicate asserting that the mean topological dimension of $G \curvearrowright X$ is strictly
less than $M$: $0 \le M$ and there exists $\gamma > 0$ such that every finite open cover
$\mathcal{U}$ admits $(F, \varepsilon)$ such that every nonempty $(F, \varepsilon)$-invariant
finite set $S \subseteq G$ satisfies $\dim(\bigvee_{g \in S} g^{-1} \mathcal{U}) < (M - \gamma)
|S|$. -/
def HasMeanDimLT (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] (M : ℝ) : Prop :=
  0 ≤ M ∧ ∃ γ > 0, ∀ (𝒰 : Finset (Set X)), (∀ U ∈ 𝒰, IsOpen U) →
    (⋃ U ∈ 𝒰, U) = Set.univ → ∃ (F : Finset G) (ε : ℝ), 0 < ε ∧
      ∀ S : Finset G, S.Nonempty →
        (F.Nonempty →
          (1 - ε) * (S.card : ℝ) < (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ)) →
        (Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) : ℝ) < (M - γ) * (S.card : ℝ)

/-- Definitional formula for `MulAction.HasMeanDimLT`. -/
theorem hasMeanDimLT_def (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] (M : ℝ) :
    HasMeanDimLT G X M =
      (0 ≤ M ∧ ∃ γ > 0, ∀ (𝒰 : Finset (Set X)), (∀ U ∈ 𝒰, IsOpen U) →
        (⋃ U ∈ 𝒰, U) = Set.univ → ∃ (F : Finset G) (ε : ℝ), 0 < ε ∧
          ∀ S : Finset G, S.Nonempty →
            (F.Nonempty → (1 - ε) * (S.card : ℝ) <
              (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ)) →
            (Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) : ℝ) <
              (M - γ) * (S.card : ℝ)) := rfl

/-- Equivalence characterization for `MulAction.HasMeanDimLT`. -/
@[grind =]
theorem hasMeanDimLT_iff {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {M : ℝ} :
    HasMeanDimLT G X M ↔
      0 ≤ M ∧ ∃ γ > 0, ∀ (𝒰 : Finset (Set X)), (∀ U ∈ 𝒰, IsOpen U) →
        (⋃ U ∈ 𝒰, U) = Set.univ → ∃ (F : Finset G) (ε : ℝ), 0 < ε ∧
          ∀ S : Finset G, S.Nonempty →
            (F.Nonempty → (1 - ε) * (S.card : ℝ) <
              (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ)) →
            (Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) : ℝ) <
              (M - γ) * (S.card : ℝ) := Iff.rfl

/-- The mean topological dimension $\mathrm{mdim}(G \curvearrowright X) \in [0, \infty]$. -/
noncomputable def meanDim (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] :
    ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ M : ℝ, 0 ≤ M ∧ r = ENNReal.ofReal M ∧ HasMeanDimLT G X M}

/-- Definitional formula for `MulAction.meanDim`. -/
theorem meanDim_def (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] :
    meanDim G X = sInf {r : ℝ≥0∞ |
      ∃ M : ℝ, 0 ≤ M ∧ r = ENNReal.ofReal M ∧ HasMeanDimLT G X M} := rfl

/-- Monotonicity of `MulAction.HasMeanDimLT` in the upper bound $M$. -/
theorem HasMeanDimLT.mono {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (h : HasMeanDimLT G X M₁) : HasMeanDimLT G X M₂ := by
  rcases h with ⟨h0, γ, hγ, hspec⟩
  refine ⟨h0.trans hM, γ, hγ, fun 𝒰 h𝒰o h𝒰c ↦ ?_⟩
  obtain ⟨F, ε, hε, hF⟩ := hspec 𝒰 h𝒰o h𝒰c
  exact ⟨F, ε, hε, fun S hS hinv ↦ (hF S hS hinv).trans_le
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hM γ) (Nat.cast_nonneg _))⟩

/-- If $G$ admits counting-measure Følner sets, then `MulAction.HasMeanDimLT G X 0` is false. -/
theorem not_hasMeanDimLT_zero_of_hasFoelnerSets {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] (hG : TauCeti.HasFoelnerSets G) : ¬ HasMeanDimLT G X 0 := by
  classical
  rintro ⟨_, γ, hγ, hspec⟩
  obtain ⟨F, ε, hε, hF⟩ := hspec ({Set.univ} : Finset (Set X))
    (fun U hU ↦ (Finset.mem_singleton.mp hU) ▸ isOpen_univ) (by simp)
  have hex : ∃ S : Finset G, S.Nonempty ∧ (F.Nonempty →
      (1 - ε) * (S.card : ℝ) < (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ)) := by
    rcases F.eq_empty_or_nonempty with rfl | hFnemp
    · exact ⟨{1}, Finset.singleton_nonempty 1, fun h ↦ (Finset.not_nonempty_empty h).elim⟩
    let δ : ℝ := ε / (2 * (F.card : ℝ))
    have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFnemp.card_pos
    obtain ⟨S, hSnemp, hS⟩ := (TauCeti.hasFoelnerSets_iff.mp hG) F δ (by positivity)
    refine ⟨S, hSnemp, fun _ ↦ ?_⟩
    have hdiff_lt : ∀ g ∈ F, ((S \ (g • S)).card : ℝ) < δ * (S.card : ℝ) := fun g hg ↦
      (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦
        Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx)))).trans_lt (hS g hg)
    let I_fin : Finset G := S.filter fun x ↦ ∀ g ∈ F, x ∈ g • S
    have hunion_sub : (S \ I_fin).card ≤ ∑ g ∈ F, (S \ (g • S)).card := by
      refine (Finset.card_le_card fun x hx ↦ ?_).trans Finset.card_biUnion_le
      rw [Finset.mem_sdiff] at hx; by_contra hnot
      exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, fun g hg ↦ by
        by_contra hng
        exact hnot (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_sdiff.mpr ⟨hx.1, hng⟩⟩)⟩)
    have hsum_lt : ((S \ I_fin).card : ℝ) < ε * (S.card : ℝ) := by
      have h1 : ((S \ I_fin).card : ℝ) ≤ ∑ g ∈ F, ((S \ (g • S)).card : ℝ) := by
        exact_mod_cast hunion_sub
      have h2 : ∑ g ∈ F, ((S \ (g • S)).card : ℝ) < ∑ _g ∈ F, δ * (S.card : ℝ) :=
        Finset.sum_lt_sum (fun g hg ↦ (hdiff_lt g hg).le)
          ⟨hFnemp.choose, hFnemp.choose_spec, hdiff_lt _ hFnemp.choose_spec⟩
      have h3 : ∑ _g ∈ F, δ * (S.card : ℝ) = (ε / 2) * (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]; congr 1; dsimp [δ]
        field_simp [hF_pos.ne']
      have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSnemp.card_pos
      linarith
    have hinter_sub : (I_fin : Set G) ⊆ ⋂ g ∈ F, g • (S : Set G) := fun x hx ↦
      Set.mem_iInter₂.mpr fun g hg ↦ by
        have hxg : x ∈ g • S := (Finset.mem_filter.mp hx).2 g hg
        rwa [← Finset.coe_smul_finset]
    have hinter_fin : (⋂ g ∈ F, g • (S : Set G)).Finite :=
      ((hFnemp.choose • S : Finset G).finite_toSet).subset fun x hx ↦ by
        have hxg := Set.mem_iInter₂.mp hx hFnemp.choose hFnemp.choose_spec
        rwa [Finset.coe_smul_finset]
    have hncard_ge : I_fin.card ≤ (⋂ g ∈ F, g • (S : Set G)).ncard := by
      rw [← Set.ncard_coe_finset I_fin]; exact Set.ncard_le_ncard hinter_sub hinter_fin
    have hcard_real : ((S \ I_fin).card : ℝ) + (I_fin.card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
    have hncard_real :
        (I_fin.card : ℝ) ≤ (((⋂ g ∈ F, g • (S : Set G)).ncard : ℕ) : ℝ) := by
      exact_mod_cast hncard_ge
    linarith
  obtain ⟨S, hSnemp, hinv⟩ := hex
  have hlt := hF S hSnemp hinv
  have hnonneg : (0 : ℝ) ≤
      (Dynamics.coverDim (Dynamics.finsetCoverJoin G S ({Set.univ} : Finset (Set X))) : ℝ) :=
    Nat.cast_nonneg _
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSnemp.card_pos
  nlinarith

/-- Unconditionally (without amenability of $G$), for $0 < M$ one has
$\mathrm{mdim}(G \curvearrowright X) < M$ if and only if `MulAction.HasMeanDimLT G X M`. -/
theorem meanDim_lt_ofReal_iff_of_pos {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] {M : ℝ} (hM : 0 < M) :
    meanDim G X < ENNReal.ofReal M ↔ HasMeanDimLT G X M := by
  constructor
  · intro hlt
    rw [meanDim_def, sInf_lt_iff] at hlt
    rcases hlt with ⟨r, ⟨M', _, rfl, hM'⟩, hr⟩
    exact hM'.mono ((ENNReal.ofReal_lt_ofReal_iff hM).mp hr).le
  · rintro ⟨_, γ, hγ, hspec⟩
    let M' : ℝ := max (M / 2) (M - γ / 2)
    have hM'_pos : 0 < M' := lt_max_of_lt_left (half_pos hM)
    have hM'_lt : M' < M := max_lt (half_lt_self hM) (by linarith)
    let γ' : ℝ := M' - (M - γ)
    have hγ'_pos : 0 < γ' :=
      sub_pos.mpr ((by linarith : M - γ < M - γ / 2).trans_le (le_max_right _ _))
    have hM'_pred : HasMeanDimLT G X M' :=
      ⟨hM'_pos.le, γ', hγ'_pos, fun 𝒰 h𝒰o h𝒰c ↦ by
        obtain ⟨F, ε, hε, hF⟩ := hspec 𝒰 h𝒰o h𝒰c
        exact ⟨F, ε, hε, fun S hS hinv ↦ by simpa [γ'] using hF S hS hinv⟩⟩
    have hle : meanDim G X ≤ ENNReal.ofReal M' := sInf_le ⟨M', hM'_pos.le, rfl, hM'_pred⟩
    exact hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hM).mpr hM'_lt)

/-- For an amenable group $G$ (`TauCeti.HasFoelnerSets G`) and $0 \le M$, one has
$\mathrm{mdim}(G \curvearrowright X) < M$ if and only if `MulAction.HasMeanDimLT G X M`. -/
theorem meanDim_lt_ofReal_iff {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    (hG : TauCeti.HasFoelnerSets G) {M : ℝ} (hM : 0 ≤ M) :
    meanDim G X < ENNReal.ofReal M ↔ HasMeanDimLT G X M := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · simp [not_hasMeanDimLT_zero_of_hasFoelnerSets hG]
  · exact meanDim_lt_ofReal_iff_of_pos hM_pos

/-- Any continuous action of an infinite group on a space of finite covering dimension has mean
topological dimension $0$. -/
theorem meanDim_eq_zero_of_hasCoveringDimLE (G X : Type*) [Group G] [Infinite G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {d : ℕ}
    (hdim : HasCoveringDimLE X d) : meanDim G X = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  have hM : HasMeanDimLT G X (ε : ℝ) := by
    refine ⟨hε_pos.le, (ε : ℝ) / 2, half_pos hε_pos, fun 𝒰 h𝒰o h𝒰c ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((d : ℝ) + 1) / (ε : ℝ))
    obtain ⟨F, hF_card⟩ := Infinite.exists_subset_card_eq G (max K 1)
    have hFnemp : F.Nonempty := Finset.card_pos.mp
      (by rw [hF_card]; exact lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1))
    refine ⟨F, 1 / 2, by norm_num, fun S hSnemp hinv ↦ ?_⟩
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSnemp.card_pos
    have hncard_pos : 0 < (⋂ g ∈ F, g • (S : Set G)).ncard := by
      by_contra h0
      have hlt := hinv hFnemp
      rw [Nat.eq_zero_of_not_pos h0] at hlt; norm_num at hlt; linarith
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
    have hFS : F.card ≤ S.card := Finset.card_le_card_of_injOn (fun g ↦ g⁻¹ * x)
      (fun g hg ↦ by
        have hxg : x ∈ g • (S : Set G) := Set.mem_iInter₂.mp hx g hg
        rw [Set.mem_smul_set_iff_inv_smul_mem] at hxg; simpa using hxg)
      (fun _ _ _ _ heq ↦ inv_injective (mul_right_cancel heq))
    have hdim_nat : Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) ≤ d + 1 :=
      Dynamics.coverDim_le_of_hasCoveringDimLE hdim
        (fun _ hV ↦ Dynamics.isOpen_mem_finsetCoverJoin h𝒰o hV)
        (Dynamics.iUnion_finsetCoverJoin_eq_univ h𝒰c)
    have hdim_real :
        (Dynamics.coverDim (Dynamics.finsetCoverJoin G S 𝒰) : ℝ) ≤ (d : ℝ) + 1 := by
      exact_mod_cast hdim_nat
    have hK_real : (K : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr ((le_max_left K 1).trans (hF_card.symm.trans_le hFS))
    have hK_mul : (d : ℝ) + 1 < ((ε : ℝ) - (ε : ℝ) / 2) * (K : ℝ) := by
      rw [div_lt_iff₀ hε_pos] at hK; linarith
    have hle_mul : ((ε : ℝ) - (ε : ℝ) / 2) * (K : ℝ) ≤
        ((ε : ℝ) - (ε : ℝ) / 2) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hK_real (by linarith)
    linarith
  exact ((meanDim_lt_ofReal_iff_of_pos hε_pos).mpr hM).le.trans (by simp)

/-- Trivial action of `Multiplicative ℤ` on `Bool`, used for concrete mean-dimension witnesses. -/
@[instance_reducible]
def boolTrivialAction : MulAction (Multiplicative ℤ) Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The mean dimension of `Multiplicative ℤ` acting trivially on `Bool` is `0`. -/
theorem meanDim_multiplicative_int_bool :
    @meanDim (Multiplicative ℤ) Bool _ _ boolTrivialAction = 0 := by
  let _ : MulAction (Multiplicative ℤ) Bool := boolTrivialAction
  have hcont : ContinuousConstSMul (Multiplicative ℤ) Bool := ⟨fun _ ↦ continuous_id⟩
  exact @meanDim_eq_zero_of_hasCoveringDimLE (Multiplicative ℤ) Bool _ _ _
    boolTrivialAction hcont 0 hasCoveringDimLE_bool_zero

/-- Positive witness: `Multiplicative ℤ` acting trivially on `Bool` satisfies
`HasMeanDimLT _ Bool 1`. -/
theorem hasMeanDimLT_multiplicative_int_bool :
    @HasMeanDimLT (Multiplicative ℤ) Bool _ _ boolTrivialAction 1 :=
  (@meanDim_lt_ofReal_iff (Multiplicative ℤ) Bool _ _ boolTrivialAction
    TauCeti.hasFoelnerSets_multiplicative_int 1 zero_le_one).mp
    (by rw [meanDim_multiplicative_int_bool]; simp)

/-- Negative witness: `Multiplicative ℤ` acting trivially on `Bool` does not satisfy
`HasMeanDimLT _ Bool 0`. -/
theorem not_hasMeanDimLT_multiplicative_int_bool_zero :
    ¬ @HasMeanDimLT (Multiplicative ℤ) Bool _ _ boolTrivialAction 0 :=
  @not_hasMeanDimLT_zero_of_hasFoelnerSets (Multiplicative ℤ) Bool _ _ boolTrivialAction
    TauCeti.hasFoelnerSets_multiplicative_int

end MeanDimension

end MulAction

namespace Dynamics

section HonestPartitionOfUnity

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Continuous bounded distance-to-complement indicator for a subset $U \subseteq Y$: equal to
$1$ if $U = Y$ and $\min(1, \mathrm{infDist}(y, U^c))$ otherwise. -/
noncomputable def openIndicatorFn (U : Set Y) (y : Y) : ℝ :=
  let := Classical.propDecidable
  if U = Set.univ then 1 else min 1 (Metric.infDist y Uᶜ)

/-- Definitional formula for `Dynamics.openIndicatorFn`. -/
theorem openIndicatorFn_def (U : Set Y) (y : Y) :
    openIndicatorFn U y =
      let := Classical.propDecidable
      if U = Set.univ then 1 else min 1 (Metric.infDist y Uᶜ) := rfl

/-- On `Set.univ`, `Dynamics.openIndicatorFn` equals `1`. -/
@[simp, grind =]
theorem openIndicatorFn_univ (y : Y) : openIndicatorFn (Set.univ : Set Y) y = 1 := by
  classical simp [openIndicatorFn_def]

/-- For $U \ne Y$, `Dynamics.openIndicatorFn U y` equals `min 1 (Metric.infDist y Uᶜ)`. -/
theorem openIndicatorFn_of_ne_univ {U : Set Y} (hU : U ≠ Set.univ) (y : Y) :
    openIndicatorFn U y = min 1 (Metric.infDist y Uᶜ) := by
  classical simp [openIndicatorFn_def, hU]

/-- For every subset $U \subseteq Y$, `Dynamics.openIndicatorFn U` is continuous. -/
@[continuity, fun_prop]
theorem continuous_openIndicatorFn (U : Set Y) : Continuous (openIndicatorFn U) := by
  by_cases hU : U = Set.univ
  · subst hU
    exact (funext openIndicatorFn_univ :
      openIndicatorFn (Set.univ : Set Y) = fun _ ↦ (1 : ℝ)) ▸ continuous_const
  · exact (funext (openIndicatorFn_of_ne_univ hU)) ▸
      continuous_const.min (Metric.continuous_infDist_pt Uᶜ)

/-- `Dynamics.openIndicatorFn U y` is nonnegative. -/
theorem openIndicatorFn_nonneg (U : Set Y) (y : Y) : 0 ≤ openIndicatorFn U y := by
  by_cases hU : U = Set.univ
  · subst hU; simp
  · rw [openIndicatorFn_of_ne_univ hU]; exact le_min zero_le_one Metric.infDist_nonneg

/-- `Dynamics.openIndicatorFn U y` is at most $1$. -/
theorem openIndicatorFn_le_one (U : Set Y) (y : Y) : openIndicatorFn U y ≤ 1 := by
  by_cases hU : U = Set.univ
  · subst hU; simp
  · rw [openIndicatorFn_of_ne_univ hU]; exact min_le_left _ _

/-- For an open set $U \subseteq Y$, `0 < Dynamics.openIndicatorFn U y` iff $y \in U$. -/
theorem openIndicatorFn_pos_iff {U : Set Y} (hU : IsOpen U) {y : Y} :
    0 < openIndicatorFn U y ↔ y ∈ U := by
  by_cases hUu : U = Set.univ
  · subst hUu; simp
  · rw [openIndicatorFn_of_ne_univ hUu, lt_min_iff, and_iff_right zero_lt_one,
      ← hU.isClosed_compl.notMem_iff_infDist_pos (Set.nonempty_compl.mpr hUu),
      Set.notMem_compl_iff]

/-- Existence of an honest partition of unity for a finite open cover `U` together with a
secondary finite open family `V` whose total weight is uniformly bounded below `ε`. -/
theorem exists_honest_partitionOfUnity {m k : ℕ} {U : Fin m → Set Y}
    (hU_open : ∀ i, IsOpen (U i)) (hU_cov : (⋃ i, U i) = Set.univ)
    {V : Fin k → Set Y} (hV_open : ∀ j, IsOpen (V j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : Fin m → Y → ℝ) (ψ : Fin k → Y → ℝ),
      (∀ i, Continuous (φ i)) ∧ (∀ j, Continuous (ψ j)) ∧
      (∀ i y, 0 ≤ φ i y) ∧ (∀ j y, 0 ≤ ψ j y) ∧
      (∀ y, ∑ i, φ i y + ∑ j, ψ j y = 1) ∧
      (∀ i y, 0 < φ i y ↔ y ∈ U i) ∧ (∀ j y, 0 < ψ j y ↔ y ∈ V j) ∧
      ∃ c < ε, ∀ y, ∑ j, ψ j y ≤ c := by
  let SU : Y → ℝ := fun y ↦ ∑ i, openIndicatorFn (U i) y
  have hSU_pos : ∀ y, 0 < SU y := fun y ↦ by
    obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp (hU_cov ▸ Set.mem_univ y)
    exact Finset.sum_pos' (fun a _ ↦ openIndicatorFn_nonneg (U a) y)
      ⟨i, Finset.mem_univ i, (openIndicatorFn_pos_iff (hU_open i)).mpr hyi⟩
  have hSU_cont : Continuous SU :=
    continuous_finsetSum _ fun i _ ↦ continuous_openIndicatorFn (U i)
  let δ₀ : ℝ := ε / (2 * ((k : ℝ) + 1))
  have hδ₀_pos : 0 < δ₀ := by positivity
  let ψt : Fin k → Y → ℝ := fun j y ↦ δ₀ * SU y * openIndicatorFn (V j) y
  have hψt_nonneg : ∀ j y, 0 ≤ ψt j y := fun j y ↦
    mul_nonneg (mul_nonneg hδ₀_pos.le (hSU_pos y).le) (openIndicatorFn_nonneg (V j) y)
  have hψt_cont : ∀ j, Continuous (ψt j) := fun j ↦
    (continuous_const.mul hSU_cont).mul (continuous_openIndicatorFn (V j))
  let D : Y → ℝ := fun y ↦ SU y + ∑ j, ψt j y
  have hD_pos : ∀ y, 0 < D y := fun y ↦
    add_pos_of_pos_of_nonneg (hSU_pos y) (Finset.sum_nonneg fun j _ ↦ hψt_nonneg j y)
  have hD_cont : Continuous D := hSU_cont.add (continuous_finsetSum _ fun j _ ↦ hψt_cont j)
  let φ : Fin m → Y → ℝ := fun i y ↦ openIndicatorFn (U i) y / D y
  let ψ : Fin k → Y → ℝ := fun j y ↦ ψt j y / D y
  refine ⟨φ, ψ,
    fun i ↦ (continuous_openIndicatorFn (U i)).div hD_cont fun y ↦ (hD_pos y).ne',
    fun j ↦ (hψt_cont j).div hD_cont fun y ↦ (hD_pos y).ne',
    fun i y ↦ div_nonneg (openIndicatorFn_nonneg (U i) y) (hD_pos y).le,
    fun j y ↦ div_nonneg (hψt_nonneg j y) (hD_pos y).le,
    fun y ↦ ?_, fun i y ↦ ?_, fun j y ↦ ?_, ε / 2, half_lt_self hε, fun y ↦ ?_⟩
  · simp only [φ, ψ, ← Finset.sum_div, ← add_div]; exact div_self (hD_pos y).ne'
  · rw [div_pos_iff_of_pos_right (hD_pos y), openIndicatorFn_pos_iff (hU_open i)]
  · rw [div_pos_iff_of_pos_right (hD_pos y)]; dsimp [ψt]
    rw [mul_pos_iff_of_pos_left (mul_pos hδ₀_pos (hSU_pos y)),
      openIndicatorFn_pos_iff (hV_open j)]
  · have hsum_le : ∑ j, ψt j y ≤ δ₀ * SU y * (k : ℝ) := by
      calc ∑ j : Fin k, δ₀ * SU y * openIndicatorFn (V j) y
          = δ₀ * SU y * ∑ j : Fin k, openIndicatorFn (V j) y := by rw [← Finset.mul_sum]
        _ ≤ δ₀ * SU y * ∑ _j : Fin k, (1 : ℝ) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ openIndicatorFn_le_one (V j) y)
            (mul_nonneg hδ₀_pos.le (hSU_pos y).le)
        _ = δ₀ * SU y * (k : ℝ) := by simp
    have hdiv_le : (∑ j, ψt j y) / D y ≤ (∑ j, ψt j y) / SU y :=
      div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hψt_nonneg j y) (hSU_pos y)
        (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hψt_nonneg j y))
    have hdiv_le2 : (∑ j, ψt j y) / SU y ≤ δ₀ * (k : ℝ) := by
      rw [div_le_iff₀ (hSU_pos y)]; linarith
    have hk_bound : δ₀ * (k : ℝ) ≤ ε / 2 := by
      dsimp [δ₀]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    simpa only [ψ, ← Finset.sum_div] using hdiv_le.trans (hdiv_le2.trans hk_bound)

end HonestPartitionOfUnity

section EncodesAndGeneralPosition

/-- A map $F : Y \to Z$ *encodes* a subset $U \subseteq Y$ if $F(x) \ne F(y)$ whenever $x \in U$
and $y \notin U$. -/
def Encodes {Y Z : Type*} (F : Y → Z) (U : Set Y) : Prop :=
  ∀ x ∈ U, ∀ y ∉ U, F x ≠ F y

/-- Definitional formula for `Dynamics.Encodes`. -/
theorem encodes_def {Y Z : Type*} (F : Y → Z) (U : Set Y) :
    Encodes F U = (∀ x ∈ U, ∀ y ∉ U, F x ≠ F y) := rfl

/-- Equivalence characterization of `Dynamics.Encodes`. -/
@[simp, grind =]
theorem encodes_iff {Y Z : Type*} {F : Y → Z} {U : Set Y} :
    Encodes F U ↔ ∀ x ∈ U, ∀ y ∉ U, F x ≠ F y := Iff.rfl

/-- `Dynamics.Encodes F U` holds iff `F ⁻¹' (F '' U) = U`. -/
theorem encodes_iff_preimage_image {Y Z : Type*} {F : Y → Z} {U : Set Y} :
    Encodes F U ↔ F ⁻¹' (F '' U) = U := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun y ⟨x, hx, hxy⟩ ↦ ?_)
    (Set.subset_preimage_image F U), fun h x hx y hy hxy ↦ hy (h ▸ ⟨x, hx, hxy⟩)⟩
  by_contra hyU; exact h x hx y hyU hxy

/-- If `g ∘ F` encodes `U`, then `F` encodes `U`. -/
theorem Encodes.of_comp {Y Z W : Type*} {F : Y → Z} {g : Z → W} {U : Set Y}
    (h : Encodes (g ∘ F) U) : Encodes F U :=
  fun x hx y hy hxy ↦ h x hx y hy (congrArg g hxy)

/-- Encoding is closed under binary union. -/
theorem Encodes.union {Y Z : Type*} {F : Y → Z} {U V : Set Y}
    (hU : Encodes F U) (hV : Encodes F V) : Encodes F (U ∪ V) := by
  rintro x (hx | hx) y hy
  · exact hU x hx y fun h ↦ hy (Or.inl h)
  · exact hV x hx y fun h ↦ hy (Or.inr h)

/-- Encoding is closed under finite indexed union. -/
theorem Encodes.iUnion_finset {Y Z ι : Type*} {F : Y → Z} {U : ι → Set Y} (s : Finset ι)
    (h : ∀ i ∈ s, Encodes F (U i)) : Encodes F (⋃ i ∈ s, U i) := by
  intro x hx y hy
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
  exact h i hi x hxi y fun hyi ↦ hy (Set.mem_iUnion₂.mpr ⟨i, hi, hyi⟩)

/-- Nontrivial witness for `Dynamics.Encodes`: on any nontrivial space $Y$, the identity map
encodes a singleton while a constant map fails to encode it. -/
theorem exists_encodes_and_not_encodes {Y : Type*} [Nontrivial Y] :
    ∃ (y₀ : Y) (F₁ : Y → Y) (F₂ : Y → ℕ),
      Encodes F₁ {y₀} ∧ ¬ Encodes F₂ {y₀} := by
  obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne Y
  exact ⟨y₀, id, fun _ ↦ 0, fun _ hx _ hy hxy ↦ hy (hx ▸ hxy.symm),
    fun h ↦ h y₀ rfl y₁ hne.symm rfl⟩

private lemma dense_compl_proper_submodule {N : ℕ} (W : Submodule ℝ (Fin N → ℝ))
    (hW : W ≠ ⊤) : Dense ((W : Set (Fin N → ℝ))ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  apply hW; rw [eq_top_iff]; intro v _
  by_cases hv : v = 0
  · subst hv; exact W.zero_mem
  · have hc : 0 < r / (2 * ‖v‖) := by positivity
    let t : ℝ := r / (2 * ‖v‖)
    have hmem : x + t • v ∈ (W : Set (Fin N → ℝ)) := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc]
      have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hdiv : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
      linarith)
    have htv : t • v ∈ W := by simpa using W.sub_mem hmem (interior_subset hx)
    exact (inv_smul_smul₀ hc.ne' v) ▸ W.smul_mem t⁻¹ htv

/-- A nonempty open box in `Fin N → ℝ` is not contained in any finite union of proper linear
subspaces. -/
theorem not_pi_Ioo_subset_biUnion_submodule {N : ℕ} {ι : Type*} (a b : Fin N → ℝ)
    (hab : ∀ i, a i < b i) (s : Finset ι) (W : ι → Submodule ℝ (Fin N → ℝ))
    (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ x ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)), ∀ i ∈ s, x ∉ W i := by
  have h_inter : Dense (⋂ i ∈ s, (W i : Set (Fin N → ℝ))ᶜ) :=
    dense_biInter_of_isOpen (fun i _ ↦ (W i).isClosed_of_finiteDimensional.isOpen_compl)
      s.finite_toSet.countable (fun i hi ↦ dense_compl_proper_submodule (W i) (hW i hi))
  have hbox_open : IsOpen (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hbox_ne : (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)).Nonempty :=
    ⟨fun i ↦ (a i + b i) / 2, fun i _ ↦ ⟨by linarith [hab i], by linarith [hab i]⟩⟩
  obtain ⟨x, hx_box, hx_inter⟩ := h_inter.inter_open_nonempty _ hbox_open hbox_ne
  exact ⟨x, hx_box, fun i hi ↦ Set.mem_iInter₂.mp hx_inter i hi⟩

/-- General-position perturbation in $[0, 1]^N$: any finite family of points in $[0, 1]^N$ can
be perturbed within coordinatewise tolerance $\kappa > 0$ inside $[0, 1]^N$ so that every
projection to at least $|S|$ coordinates makes any subset $S$ linearly independent. -/
theorem exists_linearIndependent_pi_near {N r : ℕ} (center : Fin r → (Fin N → ℝ))
    (hcenter : ∀ t c, center t c ∈ Set.Icc (0 : ℝ) 1) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ξ : Fin r → (Fin N → ℝ),
      (∀ t c, ξ t c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t c, |ξ t c - center t c| < κ) ∧
      ∀ (I : Finset (Fin N)) (S : Finset (Fin r)), S.card ≤ I.card →
        LinearIndependent ℝ (fun t : S ↦ (fun c : I ↦ ξ t.val c.val)) := by
  classical
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ S _ ↦ ?_⟩
    have : IsEmpty S := ⟨fun t ↦ Fin.elim0 t.val⟩
    exact linearIndependent_empty_type
  | succ r ih =>
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_dist, hξ₀_indep⟩ :=
      ih (fun t : Fin r ↦ center t.castSucc) (fun t c ↦ hcenter t.castSucc c)
    let proj (I : Finset (Fin N)) : (Fin N → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun v c ↦ v c.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let idxSet : Finset (Finset (Fin N) × Finset (Fin r)) :=
      Finset.univ.filter fun p ↦ p.2.card < p.1.card
    let W (p : Finset (Fin N) × Finset (Fin r)) : Submodule ℝ (Fin N → ℝ) :=
      (Submodule.span ℝ
        (Set.range fun t : p.2 ↦ (fun c : p.1 ↦ ξ₀ t.val c.val))).comap (proj p.1)
    have hW_proper : ∀ p ∈ idxSet, W p ≠ ⊤ := fun p hp ↦ by
      have hp_lt : p.2.card < p.1.card := (Finset.mem_filter.mp hp).2
      have hspan_lt : Module.finrank ℝ
          (Submodule.span ℝ (Set.range fun t : p.2 ↦ (fun c : p.1 ↦ ξ₀ t.val c.val))) <
          Module.finrank ℝ (p.1 → ℝ) := by
        have hle :=
          finrank_range_le_card (R := ℝ) (fun t : p.2 ↦ (fun c : p.1 ↦ ξ₀ t.val c.val))
        simp only [Fintype.card_coe] at hle
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        exact hle.trans_lt hp_lt
      have hspan_ne : Submodule.span ℝ
          (Set.range fun t : p.2 ↦ (fun c : p.1 ↦ ξ₀ t.val c.val)) ≠ ⊤ := fun htop ↦
        lt_irrefl _ (htop ▸ finrank_top ℝ (p.1 → ℝ) ▸ hspan_lt)
      intro hW_top; apply hspan_ne; rw [eq_top_iff]; intro y _
      let x : Fin N → ℝ := fun c ↦ if hc : c ∈ p.1 then y ⟨c, hc⟩ else 0
      have hx_eq : proj p.1 x = y := by ext c; simp [proj, x, c.property]
      exact hx_eq ▸ Submodule.mem_comap.mp (hW_top ▸ trivial : x ∈ W p)
    let a : Fin N → ℝ := fun c ↦ max 0 (center (Fin.last r) c - κ)
    let b : Fin N → ℝ := fun c ↦ min 1 (center (Fin.last r) c + κ)
    have hab : ∀ c, a c < b c := fun c ↦ by
      have hc0 := (hcenter (Fin.last r) c).1; have hc1 := (hcenter (Fin.last r) c).2
      dsimp [a, b]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨v, hv_box, hv_out⟩ :=
      not_pi_Ioo_subset_biUnion_submodule a b hab idxSet W hW_proper
    let ξ : Fin (r + 1) → (Fin N → ℝ) := Fin.snoc ξ₀ v
    refine ⟨ξ, fun t c ↦ ?_, fun t c ↦ ?_, fun I S hSI ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) t
      · have hvc := hv_box c (Set.mem_univ c)
        simp only [Set.mem_Ioo, a, b, max_lt_iff, lt_min_iff] at hvc
        dsimp [ξ]; rw [Fin.snoc_last]; exact ⟨hvc.1.1.le, hvc.2.1.le⟩
      · dsimp [ξ]; rw [Fin.snoc_castSucc]; exact hξ₀_mem i c
    · refine Fin.lastCases ?_ (fun i ↦ ?_) t
      · have hvc := hv_box c (Set.mem_univ c)
        simp only [Set.mem_Ioo, a, b, max_lt_iff, lt_min_iff] at hvc
        dsimp [ξ]; rw [Fin.snoc_last]
        exact abs_sub_lt_iff.mpr ⟨by linarith [hvc.2.2], by linarith [hvc.1.2]⟩
      · dsimp [ξ]; rw [Fin.snoc_castSucc]; exact hξ₀_dist i c
    · let S₀ : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ i.castSucc ∈ S
      have hmem_S₀ : ∀ i : Fin r, i ∈ S₀ ↔ i.castSucc ∈ S :=
        fun i ↦ Finset.mem_filter_univ i
      by_cases hlast : Fin.last r ∈ S
      · let lastS : S := ⟨Fin.last r, hlast⟩
        have hS_eq : S = insert (Fin.last r)
            (S₀.map ⟨Fin.castSucc, Fin.castSucc_injective r⟩) := by
          ext j; refine Fin.lastCases (by simp [hlast]) (fun i ↦ by simp [hmem_S₀]) j
        have hS₀_lt : S₀.card < I.card := by
          have hcard : S.card = S₀.card + 1 := by
            rw [hS_eq, Finset.card_insert_of_notMem, Finset.card_map]; simp
          omega
        have hv_not_mem : (fun c : I ↦ v c.val) ∉
            Submodule.span ℝ (Set.range fun t : S₀ ↦ (fun c : I ↦ ξ₀ t.val c.val)) :=
          fun hmem ↦ hv_out (I, S₀)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀_lt⟩) hmem
        let f_sub : {x : S // x ≠ lastS} ≃ S₀ :=
          { toFun := fun x ↦ ⟨x.val.val.castPred (fun h ↦ x.property (Subtype.ext h)),
              by rw [hmem_S₀, Fin.castSucc_castPred]; exact x.val.property⟩
            invFun := fun i ↦ ⟨⟨i.val.castSucc, (hmem_S₀ i.val).mp i.property⟩,
              fun h ↦ Fin.castSucc_ne_last i.val (Subtype.mk.inj h)⟩
            left_inv := fun x ↦ by
              ext1; ext1
              exact Fin.castSucc_castPred x.val.val (fun h ↦ x.property (Subtype.ext h))
            right_inv := fun i ↦ by ext1; exact Fin.castPred_castSucc }
        have hcomp : (fun x : {x : S // x ≠ lastS} ↦ (fun c : I ↦ ξ x.val.val c.val)) =
            (fun t : S₀ ↦ (fun c : I ↦ ξ₀ t.val c.val)) ∘ f_sub := by
          funext x c
          have hne : x.val.val ≠ Fin.last r := fun h ↦ x.property (Subtype.ext h)
          exact congr_fun ((congr_arg ξ (Fin.castSucc_castPred x.val.val hne).symm).trans
            (Fin.snoc_castSucc _ _ _)) c.val
        have hsub_indep : LinearIndependent ℝ
            (fun x : {x : S // x ≠ lastS} ↦ (fun c : I ↦ ξ x.val.val c.val)) :=
          hcomp ▸ (hξ₀_indep I S₀ hS₀_lt.le).comp f_sub f_sub.injective
        have hv_not_span : (fun c : I ↦ ξ lastS.val c.val) ∉
            Submodule.span ℝ ((fun t : S ↦ (fun c : I ↦ ξ t.val c.val)) ''
              {x : S | x ≠ lastS}) := by
          have hr : (fun t : S ↦ (fun c : I ↦ ξ t.val c.val)) '' {x : S | x ≠ lastS} =
              Set.range (fun t : S₀ ↦ (fun c : I ↦ ξ₀ t.val c.val)) := by
            have hr' : Set.range (fun x : {x : S // x ≠ lastS} ↦ (fun c : I ↦ ξ x.val.val c.val)) =
                Set.range (fun t : S₀ ↦ (fun c : I ↦ ξ₀ t.val c.val)) := by
              rw [hcomp, Set.range_comp, f_sub.surjective.range_eq, Set.image_univ]
            rw [← hr']; ext y; simp [Set.mem_image, Set.mem_range]
          have hv_eq : (fun c : I ↦ ξ lastS.val c.val) = (fun c : I ↦ v c.val) := by
            ext c; simp [ξ, lastS]
          rwa [hr, hv_eq]
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have hg' : ∑ x : {x : S // x ≠ lastS}, g x.val • (fun c : I ↦ ξ x.val.val c.val) +
            g lastS • (fun c : I ↦ ξ lastS.val c.val) = 0 := by
          rw [add_comm]
          exact (Fintype.sum_eq_add_sum_subtype_ne
            (fun t : S ↦ g t • (fun c : I ↦ ξ t.val c.val)) lastS).symm.trans hg
        have hglast : g lastS = 0 := by
          by_contra hnz
          have h2 : (fun c : I ↦ ξ lastS.val c.val) = (g lastS)⁻¹ •
              (- ∑ x : {x : S // x ≠ lastS}, g x.val • (fun c : I ↦ ξ x.val.val c.val)) := by
            rw [← eq_neg_of_add_eq_zero_right hg', smul_smul, inv_mul_cancel₀ hnz, one_smul]
          exact hv_not_span (h2 ▸ Submodule.smul_mem _ _ (Submodule.neg_mem _
            (Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨x.val, x.property, rfl⟩))))
        rw [hglast, zero_smul, add_zero] at hg'
        have hsub0 := (Fintype.linearIndependent_iff.mp hsub_indep) (fun x ↦ g x.val) hg'
        exact if hi : i = lastS then hi ▸ hglast else hsub0 ⟨i, hi⟩
      · have hS₀_le : S₀.card ≤ I.card := by
          have hsub : S₀.map ⟨Fin.castSucc, Fin.castSucc_injective r⟩ = S := by
            ext j; refine Fin.lastCases (by simp [hlast]) (fun i ↦ by simp [hmem_S₀]) j
          rwa [← hsub, Finset.card_map] at hSI
        let emb : S ↪ S₀ :=
          ⟨fun j ↦ ⟨j.val.castPred (fun h ↦ hlast (h ▸ j.property)), by
              rw [hmem_S₀, Fin.castSucc_castPred]; exact j.property⟩,
            fun _ _ h ↦ Subtype.ext (Fin.castPred_inj.mp (Subtype.mk.inj h))⟩
        have hcomp : ((fun t : S₀ ↦ (fun c : I ↦ ξ₀ t.val c.val)) ∘ emb) =
            fun j : S ↦ (fun c : I ↦ ξ j.val c.val) := by
          funext j c
          have hne : j.val ≠ Fin.last r := fun h ↦ hlast (h ▸ j.property)
          exact (congr_fun ((congr_arg ξ (Fin.castSucc_castPred j.val hne).symm).trans
            (Fin.snoc_castSucc _ _ _)) c.val).symm
        simpa only [hcomp] using (hξ₀_indep I S₀ hS₀_le).comp emb emb.injective

private lemma addCases_filter_card_eq_ncard_add {Y : Type*} {m k : ℕ}
    (U : Fin m → Set Y) (V : Fin k → Set Y) (y : Y)
    [DecidablePred fun t : Fin (m + k) ↦
      y ∈ Fin.addCases (motive := fun _ ↦ Set Y) U V t] :
    (Finset.univ.filter fun t : Fin (m + k) ↦
        y ∈ Fin.addCases (motive := fun _ ↦ Set Y) U V t).card =
      {i : Fin m | y ∈ U i}.ncard + {j : Fin k | y ∈ V j}.ncard := by
  classical
  have hne : ∀ (i : Fin m) (j : Fin k), Fin.castAdd k i ≠ Fin.natAdd m j := fun i j h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  let embU : Fin m ↪ Fin (m + k) := ⟨Fin.castAdd k, Fin.castAdd_injective m k⟩
  let embV : Fin k ↪ Fin (m + k) := ⟨Fin.natAdd m, Fin.natAdd_injective k m⟩
  have hpart : (Finset.univ.filter fun t : Fin (m + k) ↦
        y ∈ Fin.addCases (motive := fun _ ↦ Set Y) U V t) =
      (Finset.univ.filter fun i : Fin m ↦ y ∈ U i).map embU ∪
      (Finset.univ.filter fun j : Fin k ↦ y ∈ V j).map embV := by
    ext t; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
    · simp only [Fin.addCases_left, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, embU, embV, Function.Embedding.coeFn_mk]
      exact ⟨fun h ↦ Or.inl ⟨i, h, rfl⟩, fun h ↦ h.elim
        (fun ⟨i', h', e⟩ ↦ (Fin.castAdd_injective m k e) ▸ h')
        (fun ⟨j', _, e⟩ ↦ absurd e.symm (hne i j'))⟩
    · simp only [Fin.addCases_right, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map, embU, embV, Function.Embedding.coeFn_mk]
      exact ⟨fun h ↦ Or.inr ⟨j, h, rfl⟩, fun h ↦ h.elim
        (fun ⟨i', _, e⟩ ↦ absurd e (hne i' j))
        (fun ⟨j', h', e⟩ ↦ (Fin.natAdd_injective k m e) ▸ h')⟩
  have hdisj : Disjoint ((Finset.univ.filter fun i : Fin m ↦ y ∈ U i).map embU)
      ((Finset.univ.filter fun j : Fin k ↦ y ∈ V j).map embV) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨j, _, he⟩
    exact hne i j he.symm
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  congr 1 <;> congr 1 <;> ext a <;> simp

/-- **Gutman–Tsukamoto function perturbation encoding**: given $F : Y \to [0, 1]^N$ on a
pseudometric space $Y$, a finite open cover $U$ on which $F$ has coordinatewise oscillation at
most $\delta / 2$, and a finite open family $V$ such that the total pointwise multiplicity of $U$
and $V$ is at most $(1 - \gamma) N / 2$, there is a continuous map $\tilde{F} : Y \to [0, 1]^N$
within uniform distance strictly less than $\delta$ of $F$ whose coordinate projections onto any
$I \subseteq \mathrm{Fin}\,N$ of cardinality $|I| > (1 - \gamma) N$ encode every $U_i$ and
every $V_j$. -/
theorem exists_perturbation_encodes {Y : Type*} [PseudoMetricSpace Y] {N m k : ℕ}
    (F : Y → (Fin N → ℝ)) (hF_mem : ∀ y c, F y c ∈ Set.Icc (0 : ℝ) 1)
    {γ δ : ℝ} (hδ : 0 < δ) {U : Fin m → Set Y} (hU_open : ∀ i, IsOpen (U i))
    (hU_cov : (⋃ i, U i) = Set.univ) {V : Fin k → Set Y} (hV_open : ∀ j, IsOpen (V j))
    (h_ord : ∀ y : Y,
      (({i : Fin m | y ∈ U i}.ncard + {j : Fin k | y ∈ V j}.ncard : ℕ) : ℝ) ≤
        (1 - γ) * (N : ℝ) / 2)
    (h_osc : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ∀ c : Fin N, |F x c - F y c| ≤ δ / 2) :
    ∃ Ftilde : Y → (Fin N → ℝ),
      Continuous Ftilde ∧
      (∀ y c, Ftilde y c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ η < δ, ∀ y c, |F y c - Ftilde y c| ≤ η) ∧
      ∀ I : Finset (Fin N), (1 - γ) * (N : ℝ) < (I.card : ℝ) →
        (∀ i, Encodes (fun y (c : I) ↦ Ftilde y c.val) (U i)) ∧
        (∀ j, Encodes (fun y (c : I) ↦ Ftilde y c.val) (V j)) := by
  classical
  obtain ⟨φ, ψ, hφ_cont, hψ_cont, hφ_nonneg, hψ_nonneg, hsum_one, hφ_pos, hψ_pos,
    c₀, hc₀_lt, hc₀_le⟩ := exists_honest_partitionOfUnity hU_open hU_cov hV_open
      (by positivity : 0 < δ / 8)
  let centerU : Fin m → (Fin N → ℝ) := fun i ↦ if h : (U i).Nonempty then F h.some else 0
  let centerV : Fin k → (Fin N → ℝ) := fun _ ↦ 0
  let center : Fin (m + k) → (Fin N → ℝ) := Fin.addCases centerU centerV
  have hcenter_mem : ∀ t c, center t c ∈ Set.Icc (0 : ℝ) 1 := fun t c ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) t
    · dsimp [center]; rw [Fin.addCases_left]; dsimp [centerU]
      split_ifs with h <;> [exact hF_mem h.some c; exact ⟨le_rfl, zero_le_one⟩]
    · dsimp [center]; rw [Fin.addCases_right]; exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨ξ, hξ_mem, hξ_dist, hξ_indep⟩ :=
    exists_linearIndependent_pi_near center hcenter_mem (by positivity : 0 < δ / 4)
  let ξU : Fin m → (Fin N → ℝ) := fun i ↦ ξ (Fin.castAdd k i)
  let ξV : Fin k → (Fin N → ℝ) := fun j ↦ ξ (Fin.natAdd m j)
  let F' : Y → (Fin N → ℝ) :=
    fun y c ↦ ∑ i, φ i y * centerU i c + ∑ j, ψ j y * centerV j c
  let Ftilde : Y → (Fin N → ℝ) :=
    fun y c ↦ ∑ i, φ i y * ξU i c + ∑ j, ψ j y * ξV j c
  refine ⟨Ftilde, continuous_pi fun c ↦ (continuous_finsetSum _ fun i _ ↦
      (hφ_cont i).mul continuous_const).add
      (continuous_finsetSum _ fun j _ ↦ (hψ_cont j).mul continuous_const),
    fun y c ↦ ⟨add_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hφ_nonneg i y) (hξ_mem _ c).1)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hψ_nonneg j y) (hξ_mem _ c).1), ?_⟩,
    ⟨3 * δ / 4 + max c₀ 0, by linarith [max_lt hc₀_lt (by positivity : (0 : ℝ) < δ / 8)],
      fun y c ↦ ?_⟩, fun I hI ↦ ?_⟩
  · have hU1 : ∑ i, φ i y * ξU i c ≤ ∑ i, φ i y := Finset.sum_le_sum fun i _ ↦
      mul_le_of_le_one_right (hφ_nonneg i y) (hξ_mem _ c).2
    have hV1 : ∑ j, ψ j y * ξV j c ≤ ∑ j, ψ j y := Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (hψ_nonneg j y) (hξ_mem _ c).2
    linarith [hsum_one y]
  · have hdiff1 : F y c - F' y c =
        ∑ i, φ i y * (F y c - centerU i c) + ∑ j, ψ j y * (F y c - centerV j c) := by
      have hU_s : ∑ i, φ i y * (F y c - centerU i c) =
          (∑ i, φ i y) * F y c - ∑ i, φ i y * centerU i c := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hV_s : ∑ j, ψ j y * (F y c - centerV j c) =
          (∑ j, ψ j y) * F y c - ∑ j, ψ j y * centerV j c := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : (∑ i, φ i y) * F y c + (∑ j, ψ j y) * F y c = F y c := by
        rw [← add_mul, hsum_one y, one_mul]
      dsimp [F']; linarith
    have habs1 : |F y c - F' y c| ≤ δ / 2 + max c₀ 0 := by
      rw [hdiff1]
      have hU_term : |∑ i, φ i y * (F y c - centerU i c)| ≤ (∑ i, φ i y) * (δ / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hφ_nonneg i y)]
        by_cases hyi : y ∈ U i
        · have hne : (U i).Nonempty := ⟨y, hyi⟩
          have hcent : centerU i c = F hne.some c := by simp [centerU, hne]
          exact hcent ▸ mul_le_mul_of_nonneg_left (h_osc i y hyi hne.some hne.some_mem c)
            (hφ_nonneg i y)
        · have hφ0 : φ i y = 0 :=
            le_antisymm (not_lt.mp fun hlt ↦ hyi ((hφ_pos i y).mp hlt)) (hφ_nonneg i y)
          simp [hφ0]
      have hV_term : |∑ j, ψ j y * (F y c - centerV j c)| ≤ ∑ j, ψ j y := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        dsimp [centerV]
        rw [abs_mul, abs_of_nonneg (hψ_nonneg j y), sub_zero, abs_of_nonneg (hF_mem y c).1]
        exact mul_le_of_le_one_right (hψ_nonneg j y) (hF_mem y c).2
      have hφ_sum_le : ∑ i, φ i y ≤ 1 := by
        linarith [hsum_one y,
          Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hψ_nonneg j y]
      exact (abs_add_le _ _).trans (add_le_add (hU_term.trans (by nlinarith))
        (hV_term.trans ((hc₀_le y).trans (le_max_left _ _))))
    have hdiff2 : F' y c - Ftilde y c =
        ∑ i, φ i y * (centerU i c - ξU i c) + ∑ j, ψ j y * (centerV j c - ξV j c) := by
      simp only [F', Ftilde, mul_sub, Finset.sum_sub_distrib]; ring
    have habs2 : |F' y c - Ftilde y c| ≤ δ / 4 := by
      rw [hdiff2]
      have hU2 : |∑ i, φ i y * (centerU i c - ξU i c)| ≤ (∑ i, φ i y) * (δ / 4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hφ_nonneg i y), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left
          (by simpa [ξU, center] using (hξ_dist (Fin.castAdd k i) c).le) (hφ_nonneg i y)
      have hV2 : |∑ j, ψ j y * (centerV j c - ξV j c)| ≤ (∑ j, ψ j y) * (δ / 4) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hψ_nonneg j y), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left
          (by simpa [ξV, center] using (hξ_dist (Fin.natAdd m j) c).le) (hψ_nonneg j y)
      calc |∑ i, φ i y * (centerU i c - ξU i c) + ∑ j, ψ j y * (centerV j c - ξV j c)|
          ≤ (∑ i, φ i y) * (δ / 4) + (∑ j, ψ j y) * (δ / 4) :=
            (abs_add_le _ _).trans (add_le_add hU2 hV2)
        _ = δ / 4 := by rw [← add_mul, hsum_one y, one_mul]
    linarith [abs_sub_le (F y c) (F' y c) (Ftilde y c)]
  · have hcoeff_eq : ∀ y₁ y₂ : Y,
        (fun c : I ↦ Ftilde y₁ c.val) = (fun c : I ↦ Ftilde y₂ c.val) →
        (∀ i, φ i y₁ = φ i y₂) ∧ (∀ j, ψ j y₁ = ψ j y₂) := by
      intro y₁ y₂ heq
      let W : Fin (m + k) → Set Y := Fin.addCases U V
      let S₁ : Finset (Fin (m + k)) := Finset.univ.filter fun t ↦ y₁ ∈ W t
      let S₂ : Finset (Fin (m + k)) := Finset.univ.filter fun t ↦ y₂ ∈ W t
      let S : Finset (Fin (m + k)) := S₁ ∪ S₂
      have hS_card : S.card ≤ I.card := by
        have hS_real : (S.card : ℝ) < (I.card : ℝ) := by
          have h1 : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
            exact_mod_cast Finset.card_union_le S₁ S₂
          have hS1 : (S₁.card : ℝ) ≤ (1 - γ) * (N : ℝ) / 2 :=
            (congrArg Nat.cast (addCases_filter_card_eq_ncard_add U V y₁)).trans_le (h_ord y₁)
          have hS2 : (S₂.card : ℝ) ≤ (1 - γ) * (N : ℝ) / 2 :=
            (congrArg Nat.cast (addCases_filter_card_eq_ncard_add U V y₂)).trans_le (h_ord y₂)
          linarith
        exact_mod_cast hS_real.le
      let α : Fin (m + k) → ℝ :=
        Fin.addCases (fun i ↦ φ i y₁ - φ i y₂) (fun j ↦ ψ j y₁ - ψ j y₂)
      have hα_zero_of_notMem : ∀ t, t ∉ S → α t = 0 := by
        intro t; refine Fin.addCases (fun i ht ↦ ?_) (fun j ht ↦ ?_) t
        · have hi1 : y₁ ∉ U i := fun hy ↦ ht (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [W] using hy⟩))
          have hi2 : y₂ ∉ U i := fun hy ↦ ht (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [W] using hy⟩))
          have h1 :=
            le_antisymm (not_lt.mp fun h ↦ hi1 ((hφ_pos i y₁).mp h)) (hφ_nonneg i y₁)
          have h2 :=
            le_antisymm (not_lt.mp fun h ↦ hi2 ((hφ_pos i y₂).mp h)) (hφ_nonneg i y₂)
          dsimp [α]; rw [Fin.addCases_left, h1, h2, sub_self]
        · have hj1 : y₁ ∉ V j := fun hy ↦ ht (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [W] using hy⟩))
          have hj2 : y₂ ∉ V j := fun hy ↦ ht (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [W] using hy⟩))
          have h1 :=
            le_antisymm (not_lt.mp fun h ↦ hj1 ((hψ_pos j y₁).mp h)) (hψ_nonneg j y₁)
          have h2 :=
            le_antisymm (not_lt.mp fun h ↦ hj2 ((hψ_pos j y₂).mp h)) (hψ_nonneg j y₂)
          dsimp [α]; rw [Fin.addCases_right, h1, h2, sub_self]
      have hcomb : ∑ t : S, α t.val • (fun c : I ↦ ξ t.val c.val) = 0 := by
        ext c
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Finset.sum_coe_sort S (fun t ↦ α t * ξ t c.val),
          Finset.sum_subset (Finset.subset_univ S)
            (fun t _ ht ↦ by simp [hα_zero_of_notMem t ht]), Fin.sum_univ_add]
        have hF1 := congrFun heq c; dsimp [Ftilde] at hF1
        simp only [α, Fin.addCases_left, Fin.addCases_right, ξU, ξV, sub_mul,
          Finset.sum_sub_distrib] at hF1 ⊢
        linarith
      have hαS := Fintype.linearIndependent_iff.mp (hξ_indep I S hS_card)
        (fun t : S ↦ α t.val) hcomb
      have hα_all : ∀ t : Fin (m + k), α t = 0 := fun t ↦
        if ht : t ∈ S then hαS ⟨t, ht⟩ else hα_zero_of_notMem t ht
      exact ⟨fun i ↦ sub_eq_zero.mp (by simpa [α] using hα_all (Fin.castAdd k i)),
        fun j ↦ sub_eq_zero.mp (by simpa [α] using hα_all (Fin.natAdd m j))⟩
    refine ⟨fun i y₁ hy₁ y₂ hy₂ heq ↦ ?_, fun j y₁ hy₁ y₂ hy₂ heq ↦ ?_⟩
    · have hφeq := (hcoeff_eq y₁ y₂ heq).1 i
      exact hy₂ ((hφ_pos i y₂).mp (hφeq ▸ (hφ_pos i y₁).mpr hy₁))
    · have hψeq := (hcoeff_eq y₁ y₂ heq).2 j
      exact hy₂ ((hψ_pos j y₂).mp (hψeq ▸ (hψ_pos j y₁).mpr hy₁))

/-- `Finset.filter` multiplicity specialization of `Dynamics.exists_perturbation_encodes`. -/
theorem exists_perturbation_encodes_of_filter_card {Y : Type*} [PseudoMetricSpace Y] {N m k : ℕ}
    (F : Y → (Fin N → ℝ)) (hF_mem : ∀ y c, F y c ∈ Set.Icc (0 : ℝ) 1)
    {γ δ : ℝ} (hδ : 0 < δ) {U : Fin m → Set Y} (hU_open : ∀ i, IsOpen (U i))
    (hU_cov : (⋃ i, U i) = Set.univ) {V : Fin k → Set Y} (hV_open : ∀ j, IsOpen (V j))
    [∀ y : Y, DecidablePred fun i : Fin m ↦ y ∈ U i]
    [∀ y : Y, DecidablePred fun j : Fin k ↦ y ∈ V j]
    (h_ord : ∀ y : Y,
      (((Finset.univ.filter fun i ↦ y ∈ U i).card +
        (Finset.univ.filter fun j ↦ y ∈ V j).card : ℕ) : ℝ) ≤ (1 - γ) * (N : ℝ) / 2)
    (h_osc : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ∀ c : Fin N, |F x c - F y c| ≤ δ / 2) :
    ∃ Ftilde : Y → (Fin N → ℝ),
      Continuous Ftilde ∧
      (∀ y c, Ftilde y c ∈ Set.Icc (0 : ℝ) 1) ∧
      (∃ η < δ, ∀ y c, |F y c - Ftilde y c| ≤ η) ∧
      ∀ I : Finset (Fin N), (1 - γ) * (N : ℝ) < (I.card : ℝ) →
        (∀ i, Encodes (fun y (c : I) ↦ Ftilde y c.val) (U i)) ∧
        (∀ j, Encodes (fun y (c : I) ↦ Ftilde y c.val) (V j)) := by
  refine exists_perturbation_encodes F hF_mem hδ hU_open hU_cov hV_open (fun y ↦ ?_) h_osc
  have h1 : {i : Fin m | y ∈ U i}.ncard = (Finset.univ.filter fun i ↦ y ∈ U i).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp
  have h2 : {j : Fin k | y ∈ V j}.ncard = (Finset.univ.filter fun j ↦ y ∈ V j).card := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext j; simp
  simpa only [h1, h2] using h_ord y

end EncodesAndGeneralPosition

end Dynamics
