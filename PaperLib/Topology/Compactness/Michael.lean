module

public import PaperLib.Topology.Metrizable.PiBase
public import Mathlib.Topology.Compactness.Paracompact

import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# $\sigma$-Locally Finite Families and Michael's Characterizations of Paracompactness

This module develops $\sigma$-locally finite indexed set families (`IsSigmaLocallyFinite`) and
$\sigma$-locally finite subset collections (`TopologicalSpace.IsSigmaLocallyFiniteCollection`),
establishes separation-free shrinking and closed-refinement criteria for paracompactness, proves
Ernest Michael's four-way characterization of paracompactness for regular topological spaces
together with paracompactness and normality of regular spaces admitting a $\sigma$-locally finite
topological basis, constructs $\sigma$-locally finite topological bases on arbitrary pseudometric
and pseudometrizable spaces, and exhibits domain-authentic positive, negative, and sharpness
witnesses on metric spaces, $\mathbb{R}$, the cocountable topology on $\mathcal{P}(\mathbb{N})$
(`TopologicalSpace.CocountableSetNat`), and the three-point overlapping open-pair space
(`TopologicalSpace.ThreePointOverlap`).

## Main declarations

- `IsSigmaLocallyFinite`, `isSigmaLocallyFinite_def`, `isSigmaLocallyFinite_iff`:
  $\sigma$-locally finite indexed families $f : \iota \to \mathrm{Set}\,X$, with permanence under
  setwise shrinking (`IsSigmaLocallyFinite.subset`), injective reindexing
  (`IsSigmaLocallyFinite.comp_injective`), equivalences (`Equiv.isSigmaLocallyFinite_comp_iff`),
  continuous preimages (`IsSigmaLocallyFinite.preimage_continuous`), and homeomorphisms
  (`Homeomorph.isSigmaLocallyFinite_preimage_iff`).
- `TopologicalSpace.IsSigmaLocallyFiniteCollection`,
  `TopologicalSpace.isSigmaLocallyFiniteCollection_def`,
  `TopologicalSpace.isSigmaLocallyFiniteCollection_iff`,
  `TopologicalSpace.isSigmaLocallyFiniteCollection_iff_isSigmaLocallyFinite`:
  $\sigma$-locally finite collections $\mathcal{B} \subseteq \mathcal{P}(X)$ and their equivalence
  with tautological indexed families, together with subcollection, countability, and homeomorphism
  transfer lemmas.
- `LocallyFinite.isSigmaLocallyFinite`, `isSigmaLocallyFinite_of_countable`,
  `IsSigmaLocallyFinite.exists_locallyFinite_subset_cover`,
  `paracompactSpace_of_closed_locallyFinite_refinement`:
  separation-free criteria producing $\sigma$-locally finite families from locally finite or
  countable families, shrinking any $\sigma$-locally finite open cover to a precise locally finite
  arbitrary-subset cover, and deducing paracompactness from locally finite closed refinements.
- `paracompactSpace_tfae_of_regularSpace`,
  `paracompactSpace_iff_sigmaLocallyFinite_open_refinement`,
  `paracompactSpace_iff_locallyFinite_refinement`,
  `paracompactSpace_iff_closed_locallyFinite_refinement`,
  `paracompactSpace_of_regularSpace_isSigmaLocallyFinite_basis`,
  `normalSpace_of_regularSpace_isSigmaLocallyFinite_basis`:
  Michael's four-way theorem on regular spaces and the $\sigma$-locally finite basis theorem.
- `Metric.exists_isTopologicalBasis_isSigmaLocallyFiniteCollection`,
  `TopologicalSpace.exists_isTopologicalBasis_isSigmaLocallyFiniteCollection`:
  every pseudometric, metric, pseudometrizable, or metrizable space admits a $\sigma$-locally
  finite topological basis.
- `TopologicalSpace.regularSpace_of_metricSpace`,
  `TopologicalSpace.paracompactSpace_of_metricSpace`,
  `TopologicalSpace.sigmaLocallyFinite_open_refinement_of_metricSpace`,
  `TopologicalSpace.locallyFinite_refinement_of_metricSpace`,
  `TopologicalSpace.closed_locallyFinite_refinement_of_metricSpace`,
  `TopologicalSpace.isSigmaLocallyFiniteCollection_countableBasis_real`,
  `TopologicalSpace.not_isSigmaLocallyFiniteCollection_open_nonempty_cocountableSetNat`,
  `TopologicalSpace.not_paracompactSpace_cocountableSetNat`,
  `exists_nontrivial_isSigmaLocallyFinite`, `exists_nontrivial_not_isSigmaLocallyFinite`,
  `TopologicalSpace.exists_nontrivial_isSigmaLocallyFiniteCollection`,
  `TopologicalSpace.exists_nontrivial_not_isSigmaLocallyFiniteCollection`,
  `TopologicalSpace.ThreePointOverlap`,
  `TopologicalSpace.not_regularSpace_threePointOverlap`,
  `TopologicalSpace.not_exists_closed_refinement_threePointOverlap`:
  positive, negative, and regularity-sharpness witnesses.
-/

@[expose] public section

open Set Function Filter Topology

universe u v w

section SigmaLocallyFinite

variable {X : Type v} {Y : Type w} {ι ι' : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An indexed family $f : \iota \to \mathrm{Set}\,X$ of subsets of a topological space $X$ is
*$\sigma$-locally finite* if the index type $\iota$ is a countable union
$\iota = \bigcup_{n \in \mathbb{N}} S_n$ of slices on each of which the restricted family
$(f(i))_{i \in S_n}$ is locally finite in $X$. -/
def IsSigmaLocallyFinite (f : ι → Set X) : Prop :=
  ∃ S : ℕ → Set ι, (⋃ n, S n = univ) ∧ ∀ n, LocallyFinite (fun i : S n ↦ f i)

lemma isSigmaLocallyFinite_def (f : ι → Set X) :
    IsSigmaLocallyFinite f =
      (∃ S : ℕ → Set ι,
        (⋃ n, S n = univ) ∧ ∀ n, LocallyFinite (fun i : S n ↦ f i)) :=
  rfl

@[simp, grind =]
theorem isSigmaLocallyFinite_iff {f : ι → Set X} :
    IsSigmaLocallyFinite f ↔
      ∃ S : ℕ → Set ι, (⋃ n, S n = univ) ∧ ∀ n, LocallyFinite (fun i : S n ↦ f i) :=
  Iff.rfl

/-- Setwise shrinking preserves $\sigma$-local finiteness: if $f$ is $\sigma$-locally finite and
$g(i) \subseteq f(i)$ for every $i$, then $g$ is $\sigma$-locally finite. -/
theorem IsSigmaLocallyFinite.subset {f g : ι → Set X} (hf : IsSigmaLocallyFinite f)
    (hg : ∀ i, g i ⊆ f i) : IsSigmaLocallyFinite g := by
  rcases hf with ⟨S, hcov, hlf⟩
  exact ⟨S, hcov, fun n ↦ (hlf n).subset fun i ↦ hg i⟩

/-- Reindexing along an injection $g : \iota' \to \iota$ preserves $\sigma$-local finiteness. -/
theorem IsSigmaLocallyFinite.comp_injective {f : ι → Set X} {g : ι' → ι}
    (hf : IsSigmaLocallyFinite f) (hg : Injective g) : IsSigmaLocallyFinite (f ∘ g) := by
  rcases hf with ⟨S, hcov, hlf⟩
  refine ⟨fun n ↦ g ⁻¹' S n, ?_, fun n ↦ ?_⟩
  · rw [← preimage_iUnion, hcov, preimage_univ]
  · let φ : (g ⁻¹' S n) → S n := fun j ↦ ⟨g j.val, j.property⟩
    have hφ : Injective φ := fun a b hab ↦ Subtype.ext (hg (congr_arg Subtype.val hab))
    exact (hlf n).comp_injective hφ

/-- Reindexing along an equivalence $e : \iota' \simeq \iota$ preserves and reflects $\sigma$-local
finiteness. -/
theorem Equiv.isSigmaLocallyFinite_comp_iff {f : ι → Set X} (e : ι' ≃ ι) :
    IsSigmaLocallyFinite (f ∘ e) ↔ IsSigmaLocallyFinite f :=
  ⟨fun h ↦ by simpa only [comp_def, e.apply_symm_apply] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- Pulling back a $\sigma$-locally finite family of subsets along a continuous map $g : Y \to X$
produces a $\sigma$-locally finite family in $Y$. -/
theorem IsSigmaLocallyFinite.preimage_continuous {f : ι → Set X} {g : Y → X}
    (hf : IsSigmaLocallyFinite f) (hg : Continuous g) :
    IsSigmaLocallyFinite (fun i ↦ g ⁻¹' f i) := by
  rcases hf with ⟨S, hcov, hlf⟩
  exact ⟨S, hcov, fun n ↦ (hlf n).preimage_continuous hg⟩

/-- Preimage under a homeomorphism $e : Y \simeq_t X$ preserves and reflects $\sigma$-local
finiteness. -/
theorem Homeomorph.isSigmaLocallyFinite_preimage_iff (e : Y ≃ₜ X) {f : ι → Set X} :
    IsSigmaLocallyFinite (fun i ↦ e ⁻¹' f i) ↔ IsSigmaLocallyFinite f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage_continuous e.continuous⟩
  have hsymm := h.preimage_continuous e.symm.continuous
  have heq : (fun i ↦ e.symm ⁻¹' (e ⁻¹' f i)) = f := by
    ext i x
    simp
  exact heq ▸ hsymm

/-- Every locally finite indexed family of subsets of $X$ is $\sigma$-locally finite. -/
theorem LocallyFinite.isSigmaLocallyFinite {f : ι → Set X} (hf : LocallyFinite f) :
    IsSigmaLocallyFinite f :=
  ⟨fun _ ↦ univ, iUnion_const univ, fun _ ↦ hf.comp_injective Subtype.val_injective⟩

/-- Every countable indexed family of subsets of $X$ is $\sigma$-locally finite. -/
theorem isSigmaLocallyFinite_of_countable [Countable ι] (f : ι → Set X) :
    IsSigmaLocallyFinite f := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact ⟨fun _ ↦ univ, iUnion_const univ, fun _ ↦ locallyFinite_of_finite _⟩
  | inr _ =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine ⟨fun n ↦ {e n}, iUnion_eq_univ_iff.mpr fun i ↦ ?_,
      fun _ ↦ locallyFinite_of_finite _⟩
    obtain ⟨n, rfl⟩ := he i
    exact ⟨n, mem_singleton _⟩

end SigmaLocallyFinite

namespace TopologicalSpace

section SigmaLocallyFiniteCollection

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- A collection $\mathcal{B} \subseteq \mathcal{P}(X)$ of subsets of a topological space $X$ is
*$\sigma$-locally finite* if $\mathcal{B} = \bigcup_{n \in \mathbb{N}} \mathcal{F}_n$ for a
sequence of locally finite subcollections $\mathcal{F}_n \subseteq \mathcal{B}$. -/
def IsSigmaLocallyFiniteCollection (B : Set (Set X)) : Prop :=
  ∃ F : ℕ → Set (Set X),
    (⋃ n, F n = B) ∧ ∀ n, F n ⊆ B ∧ LocallyFinite (fun U : F n ↦ (U : Set X))

lemma isSigmaLocallyFiniteCollection_def (B : Set (Set X)) :
    IsSigmaLocallyFiniteCollection B =
      (∃ F : ℕ → Set (Set X),
        (⋃ n, F n = B) ∧ ∀ n, F n ⊆ B ∧ LocallyFinite (fun U : F n ↦ (U : Set X))) :=
  rfl

@[simp, grind =]
theorem isSigmaLocallyFiniteCollection_iff {B : Set (Set X)} :
    IsSigmaLocallyFiniteCollection B ↔
      ∃ F : ℕ → Set (Set X),
        (⋃ n, F n = B) ∧ ∀ n, F n ⊆ B ∧ LocallyFinite (fun U : F n ↦ (U : Set X)) :=
  Iff.rfl

/-- Bridge between collection and indexed-family formulations: a collection
$\mathcal{B} \subseteq \mathcal{P}(X)$ satisfies `TopologicalSpace.IsSigmaLocallyFiniteCollection`
if and only if the tautological family $(U)_{U \in \mathcal{B}}$ satisfies
`IsSigmaLocallyFinite`. -/
theorem isSigmaLocallyFiniteCollection_iff_isSigmaLocallyFinite {B : Set (Set X)} :
    IsSigmaLocallyFiniteCollection B ↔ IsSigmaLocallyFinite (fun U : B ↦ (U : Set X)) := by
  constructor
  · rintro ⟨F, hFcov, hF⟩
    refine ⟨fun n ↦ Subtype.val ⁻¹' F n, ?_, fun n ↦ ?_⟩
    · ext ⟨U, hU⟩
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      exact mem_iUnion.mp (hFcov.symm ▸ hU)
    · let φ : (Subtype.val ⁻¹' F n : Set B) → F n := fun U ↦ ⟨U.val.val, U.property⟩
      have hφ : Injective φ := fun a b hab ↦
        Subtype.ext (Subtype.ext (congr_arg (fun z : F n ↦ (z : Set X)) hab))
      exact (hF n).2.comp_injective hφ
  · rintro ⟨S, hScov, hSlf⟩
    refine ⟨fun n ↦ Subtype.val '' S n, ?_, fun n ↦ ⟨?_, ?_⟩⟩
    · ext U
      simp only [mem_iUnion, mem_image, Subtype.exists]
      exact ⟨fun ⟨_, _, hVB, _, hVU⟩ ↦ hVU ▸ hVB, fun hUB ↦
        let ⟨n, hn⟩ := iUnion_eq_univ_iff.mp hScov ⟨U, hUB⟩
        ⟨n, U, hUB, hn, rfl⟩⟩
    · rintro U ⟨⟨V, hVB⟩, _, rfl⟩
      exact hVB
    · let ψ : S n → (Subtype.val '' S n) :=
        fun U ↦ ⟨U.val.val, mem_image_of_mem Subtype.val U.property⟩
      have hψ : Surjective ψ := by
        rintro ⟨U, ⟨V, hVB⟩, hVS, rfl⟩
        exact ⟨⟨⟨V, hVB⟩, hVS⟩, rfl⟩
      exact LocallyFinite.of_comp_surjective hψ (hSlf n)

/-- Every subcollection of a $\sigma$-locally finite collection of subsets of $X$ is
$\sigma$-locally finite. -/
theorem IsSigmaLocallyFiniteCollection.subset {B C : Set (Set X)}
    (hB : IsSigmaLocallyFiniteCollection B) (hCB : C ⊆ B) :
    IsSigmaLocallyFiniteCollection C := by
  rw [isSigmaLocallyFiniteCollection_iff_isSigmaLocallyFinite] at hB ⊢
  exact hB.comp_injective (Set.inclusion_injective hCB)

/-- Every locally finite collection of subsets of $X$ is $\sigma$-locally finite. -/
theorem IsSigmaLocallyFiniteCollection.of_locallyFinite {B : Set (Set X)}
    (hB : LocallyFinite (fun U : B ↦ (U : Set X))) :
    IsSigmaLocallyFiniteCollection B :=
  isSigmaLocallyFiniteCollection_iff_isSigmaLocallyFinite.mpr hB.isSigmaLocallyFinite

/-- Every countable collection of subsets of $X$ is $\sigma$-locally finite. -/
theorem IsSigmaLocallyFiniteCollection.of_countable {B : Set (Set X)} (hB : B.Countable) :
    IsSigmaLocallyFiniteCollection B := by
  have : Countable B := hB.to_subtype
  exact isSigmaLocallyFiniteCollection_iff_isSigmaLocallyFinite.mpr
    (isSigmaLocallyFinite_of_countable _)

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ preserves $\sigma$-locally finite
collections of subsets. -/
theorem _root_.Homeomorph.isSigmaLocallyFiniteCollection_image (e : X ≃ₜ Y) {B : Set (Set X)}
    (hB : IsSigmaLocallyFiniteCollection B) :
    IsSigmaLocallyFiniteCollection ((Set.image e) '' B) := by
  rw [isSigmaLocallyFiniteCollection_iff_isSigmaLocallyFinite] at hB ⊢
  have hpre : IsSigmaLocallyFinite (fun U : B ↦ e.symm ⁻¹' (U : Set X)) :=
    hB.preimage_continuous e.symm.continuous
  let ψ : B → (Set.image e) '' B := fun U ↦ ⟨e '' U.val, mem_image_of_mem (Set.image e) U.property⟩
  have hψ_bij : Bijective ψ := by
    refine ⟨fun U₁ U₂ h ↦ ?_, ?_⟩
    · exact Subtype.ext (e.injective.image_injective (congr_arg Subtype.val h))
    · rintro ⟨V, U, hUB, rfl⟩
      exact ⟨⟨U, hUB⟩, rfl⟩
  refine (Equiv.ofBijective ψ hψ_bij).isSigmaLocallyFinite_comp_iff.mp ?_
  convert hpre using 1
  ext U y
  exact e.image_eq_preimage_symm U.val ▸ Iff.rfl

/-- Direct image under a homeomorphism $e : X \simeq_t Y$ preserves and reflects $\sigma$-locally
finite collections of subsets. -/
theorem _root_.Homeomorph.isSigmaLocallyFiniteCollection_image_iff
    (e : X ≃ₜ Y) {B : Set (Set X)} :
    IsSigmaLocallyFiniteCollection ((Set.image e) '' B) ↔ IsSigmaLocallyFiniteCollection B := by
  refine ⟨fun h ↦ ?_, e.isSigmaLocallyFiniteCollection_image⟩
  have hsymm := e.symm.isSigmaLocallyFiniteCollection_image h
  have heq : (Set.image e.symm) '' ((Set.image e) '' B) = B := by
    rw [← image_comp, (by ext s; simp : (Set.image e.symm ∘ Set.image e) = id), image_id]
  exact heq ▸ hsymm

end SigmaLocallyFiniteCollection

end TopologicalSpace

section SeparationFreeCriteria

variable {ι : Type u} {X : Type v} [TopologicalSpace X]

/-- Separation-free shrinking lemma: for any $\sigma$-locally finite open cover
$(V_j)_{j \in \iota}$ of an arbitrary topological space $X$, there exists a locally finite family
$(A_j)_{j \in \iota}$ of subsets of $X$ covering $X$ with $A_j \subseteq V_j$ for every
$j \in \iota$. -/
theorem IsSigmaLocallyFinite.exists_locallyFinite_subset_cover {V : ι → Set X}
    (hV : IsSigmaLocallyFinite V) (hVo : ∀ j, IsOpen (V j)) (hVcov : ⋃ j, V j = univ) :
    ∃ A : ι → Set X, (⋃ j, A j = univ) ∧ LocallyFinite A ∧ ∀ j, A j ⊆ V j := by
  classical
  rcases hV with ⟨S, hScov, hSlf⟩
  have hmemS : ∀ j : ι, ∃ n : ℕ, j ∈ S n := fun j ↦ iUnion_eq_univ_iff.mp hScov j
  let ν : ι → ℕ := fun j ↦ Nat.find (hmemS j)
  have hν_mem : ∀ j : ι, j ∈ S (ν j) := fun j ↦ Nat.find_spec (hmemS j)
  let J : ℕ → Set ι := fun n ↦ {j : ι | ν j = n}
  have hJ_sub : ∀ n : ℕ, J n ⊆ S n := fun n j hj ↦ hj ▸ hν_mem j
  have hJ_lf : ∀ n : ℕ, LocallyFinite (fun j : J n ↦ V j) := fun n ↦
    (hSlf n).comp_injective (Set.inclusion_injective (hJ_sub n))
  let W : ℕ → Set X := fun n ↦ ⋃ j : J n, V j
  have hWo : ∀ n : ℕ, IsOpen (W n) := fun n ↦ isOpen_iUnion fun j ↦ hVo j
  have hW_mem : ∀ x : X, ∃ n : ℕ, x ∈ W n := fun x ↦ by
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hVcov x
    exact ⟨ν j, mem_iUnion.mpr ⟨⟨j, rfl⟩, hj⟩⟩
  let A : ι → Set X := fun j ↦ V j \ ⋃ k < ν j, W k
  refine ⟨A, iUnion_eq_univ_iff.mpr fun x ↦ ?_, fun x ↦ ?_, fun j ↦ sdiff_subset⟩
  · let m := Nat.find (hW_mem x)
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.mp (Nat.find_spec (hW_mem x))
    refine ⟨j, hxj, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro k hk hxk
    exact Nat.find_min (hW_mem x) (hj ▸ hk) hxk
  · obtain ⟨m, hxm⟩ := hW_mem x
    choose N hNx hNfin using fun k : ℕ ↦ hJ_lf k x
    let U : Set X := W m ∩ ⋂ k ≤ m, N k
    have hU_nhds : U ∈ 𝓝 x :=
      Filter.inter_mem ((hWo m).mem_nhds hxm)
        ((biInter_mem (finite_le_nat m)).mpr fun k _ ↦ hNx k)
    refine ⟨U, hU_nhds, ?_⟩
    have hfin : (⋃ k ≤ m, Subtype.val '' {j : J k | (V j ∩ N k).Nonempty}).Finite :=
      (finite_le_nat m).biUnion fun k _ ↦ (hNfin k).image Subtype.val
    refine hfin.subset fun j ⟨y, hyA, hyW, hyN⟩ ↦ ?_
    have hle : ν j ≤ m := by
      by_contra hgt
      exact hyA.2 (mem_iUnion₂.mpr ⟨m, Nat.lt_of_not_ge hgt, hyW⟩)
    exact mem_iUnion₂.mpr ⟨ν j, hle, ⟨j, rfl⟩,
      ⟨y, hyA.1, mem_iInter₂.mp hyN (ν j) hle⟩, rfl⟩

/-- Separation-free closed-refinement criterion: if every open cover of a topological space $X$
admits a locally finite closed refinement covering $X$, then $X$ is paracompact. -/
theorem paracompactSpace_of_closed_locallyFinite_refinement
    (href : ∀ (α : Type v) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a = univ) →
      ∃ (β : Type v) (F : β → Set X),
        (∀ b, IsClosed (F b)) ∧ (⋃ b, F b = univ) ∧ LocallyFinite F ∧
          ∀ b, ∃ a, F b ⊆ U a) :
    ParacompactSpace X where
  locallyFinite_refinement α U hUo hUcov := by
    obtain ⟨β, F, _, hFcov, hFlf, hFref⟩ := href α U hUo hUcov
    choose ind hind using hFref
    have hexG : ∀ x : X,
        ∃ G : Set X, IsOpen G ∧ x ∈ G ∧ {b : β | (F b ∩ G).Nonempty}.Finite :=
      fun x ↦ by
        obtain ⟨N, hNx, hNfin⟩ := hFlf x
        obtain ⟨G, hGN, hGo, hxG⟩ := mem_nhds_iff.mp hNx
        exact ⟨G, hGo, hxG, hNfin.subset fun b ⟨y, hyF, hyG⟩ ↦ ⟨y, hyF, hGN hyG⟩⟩
    choose G hGo hxG hGfin using hexG
    have hGcov : ⋃ x : X, G x = univ := iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, hxG x⟩
    obtain ⟨γ, E, hEc, hEcov, hElf, hEref⟩ := href X G hGo hGcov
    choose ξ hξ using hEref
    have hΦfin : ∀ c : γ, {b : β | (F b ∩ E c).Nonempty}.Finite := fun c ↦
      (hGfin (ξ c)).subset fun b ⟨y, hyF, hyE⟩ ↦ ⟨y, hyF, hξ c hyE⟩
    let H : β → Set X := fun b ↦ ⋃ (c : {c : γ // F b ∩ E c = ∅}), E c.val
    have hHc : ∀ b : β, IsClosed (H b) := fun b ↦
      (hElf.comp_injective Subtype.val_injective).isClosed_iUnion fun c ↦ hEc c.val
    let W : β → Set X := fun b ↦ U (ind b) ∩ (H b)ᶜ
    have hFW : ∀ b : β, F b ⊆ W b := fun b x hxF ↦ by
      refine ⟨hind b hxF, ?_⟩
      simp only [H, mem_compl_iff, mem_iUnion, Subtype.exists, not_exists]
      intro c hdisj hxE
      have hne : (F b ∩ E c).Nonempty := ⟨x, hxF, hxE⟩
      exact absurd hne (not_nonempty_iff_eq_empty.mpr hdisj)
    refine ⟨β, W, fun b ↦ (hUo (ind b)).inter (hHc b).isOpen_compl, ?_, fun x ↦ ?_,
      fun b ↦ ⟨ind b, inter_subset_left⟩⟩
    · exact eq_univ_of_subset (iUnion_mono hFW) hFcov
    · obtain ⟨O, hOx, hOfin⟩ := hElf x
      refine ⟨O, hOx, (hOfin.biUnion fun c _ ↦ hΦfin c).subset ?_⟩
      rintro b ⟨y, ⟨-, hyHc⟩, hyO⟩
      obtain ⟨c, hyEc⟩ := iUnion_eq_univ_iff.mp hEcov y
      have hne : (F b ∩ E c).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact hyHc (mem_iUnion.mpr ⟨⟨c, hemp⟩, hyEc⟩)
      exact mem_iUnion₂.mpr ⟨c, ⟨y, hyEc, hyO⟩, hne⟩

end SeparationFreeCriteria

section MichaelRegularTheorem

variable {X : Type v} [TopologicalSpace X] [RegularSpace X]

/-- **Michael's characterization of regular paracompact spaces**: for a regular topological space
$X$, the following four conditions are equivalent:
1. $X$ is paracompact (`ParacompactSpace X`);
2. every open cover of $X$ admits a $\sigma$-locally finite open refinement covering $X$;
3. every open cover of $X$ admits a locally finite (arbitrary-subset) refinement covering $X$;
4. every open cover of $X$ admits a locally finite closed refinement covering $X$. -/
theorem paracompactSpace_tfae_of_regularSpace :
    List.TFAE
      [ParacompactSpace X,
        ∀ (α : Type v) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a = univ) →
          ∃ (β : Type v) (V : β → Set X),
            (∀ b, IsOpen (V b)) ∧ (⋃ b, V b = univ) ∧ IsSigmaLocallyFinite V ∧
              ∀ b, ∃ a, V b ⊆ U a,
        ∀ (α : Type v) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a = univ) →
          ∃ (β : Type v) (A : β → Set X),
            (⋃ b, A b = univ) ∧ LocallyFinite A ∧ ∀ b, ∃ a, A b ⊆ U a,
        ∀ (α : Type v) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a = univ) →
          ∃ (β : Type v) (F : β → Set X),
            (∀ b, IsClosed (F b)) ∧ (⋃ b, F b = univ) ∧ LocallyFinite F ∧
              ∀ b, ∃ a, F b ⊆ U a] := by
  tfae_have 1 → 2 := fun hpara α U hUo hUcov ↦ by
    obtain ⟨β, V, hVo, hVcov, hVlf, hVref⟩ :=
      hpara.locallyFinite_refinement α U hUo hUcov
    exact ⟨β, V, hVo, hVcov, hVlf.isSigmaLocallyFinite, hVref⟩
  tfae_have 2 → 3 := fun h2 α U hUo hUcov ↦ by
    obtain ⟨β, V, hVo, hVcov, hVslf, hVref⟩ := h2 α U hUo hUcov
    obtain ⟨A, hAcov, hAlf, hAV⟩ := hVslf.exists_locallyFinite_subset_cover hVo hVcov
    exact ⟨β, A, hAcov, hAlf, fun b ↦ let ⟨a, ha⟩ := hVref b; ⟨a, (hAV b).trans ha⟩⟩
  tfae_have 3 → 4 := fun h3 α U hUo hUcov ↦ by
    choose a ha using iUnion_eq_univ_iff.mp hUcov
    choose G hG hGcl using fun x : X ↦
      (hasBasis_opens_closure x).mem_iff.mp ((hUo (a x)).mem_nhds (ha x))
    have hGo : ∀ x : X, IsOpen (G x) := fun x ↦ (hG x).2
    have hGcov : ⋃ x : X, G x = univ := iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, (hG x).1⟩
    obtain ⟨β, B, hBcov, hBlf, hBref⟩ := h3 X G hGo hGcov
    choose ξ hξ using hBref
    refine ⟨β, fun b ↦ closure (B b), fun _ ↦ isClosed_closure, ?_, hBlf.closure,
      fun b ↦ ⟨a (ξ b), (closure_mono (hξ b)).trans (hGcl (ξ b))⟩⟩
    exact eq_univ_of_subset (iUnion_mono fun _ ↦ subset_closure) hBcov
  tfae_have 4 → 1 := paracompactSpace_of_closed_locallyFinite_refinement
  tfae_finish

/-- A regular topological space $X$ is paracompact if and only if every open cover of $X$ admits a
$\sigma$-locally finite open refinement covering $X$. -/
theorem paracompactSpace_iff_sigmaLocallyFinite_open_refinement :
    ParacompactSpace X ↔
      ∀ (α : Type v) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a = univ) →
        ∃ (β : Type v) (V : β → Set X),
          (∀ b, IsOpen (V b)) ∧ (⋃ b, V b = univ) ∧ IsSigmaLocallyFinite V ∧
            ∀ b, ∃ a, V b ⊆ U a :=
  paracompactSpace_tfae_of_regularSpace.out 1 2

/-- A regular topological space $X$ is paracompact if and only if every open cover of $X$ admits a
locally finite (arbitrary-subset) refinement covering $X$. -/
theorem paracompactSpace_iff_locallyFinite_refinement :
    ParacompactSpace X ↔
      ∀ (α : Type v) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a = univ) →
        ∃ (β : Type v) (A : β → Set X),
          (⋃ b, A b = univ) ∧ LocallyFinite A ∧ ∀ b, ∃ a, A b ⊆ U a :=
  paracompactSpace_tfae_of_regularSpace.out 1 3

/-- A regular topological space $X$ is paracompact if and only if every open cover of $X$ admits a
locally finite closed refinement covering $X$. -/
theorem paracompactSpace_iff_closed_locallyFinite_refinement :
    ParacompactSpace X ↔
      ∀ (α : Type v) (U : α → Set X), (∀ a, IsOpen (U a)) → (⋃ a, U a = univ) →
        ∃ (β : Type v) (F : β → Set X),
          (∀ b, IsClosed (F b)) ∧ (⋃ b, F b = univ) ∧ LocallyFinite F ∧
            ∀ b, ∃ a, F b ⊆ U a :=
  paracompactSpace_tfae_of_regularSpace.out 1 4

/-- Every regular topological space $X$ admitting a $\sigma$-locally finite topological basis is
paracompact. -/
theorem paracompactSpace_of_regularSpace_isSigmaLocallyFinite_basis {B : Set (Set X)}
    (hB : TopologicalSpace.IsTopologicalBasis B)
    (hBslf : TopologicalSpace.IsSigmaLocallyFiniteCollection B) :
    ParacompactSpace X := by
  refine paracompactSpace_iff_sigmaLocallyFinite_open_refinement.mpr fun α U hUo hUcov ↦ ?_
  let R : Set (Set X) := {V ∈ B | ∃ a : α, V ⊆ U a}
  have hR_sub : R ⊆ B := fun _ hV ↦ hV.1
  have hR_slf : IsSigmaLocallyFinite (fun V : R ↦ (V : Set X)) :=
    TopologicalSpace.isSigmaLocallyFiniteCollection_iff_isSigmaLocallyFinite.mp
      (hBslf.subset hR_sub)
  refine ⟨R, fun V ↦ (V : Set X), fun V ↦ hB.isOpen V.property.1, ?_, hR_slf, fun V ↦ V.property.2⟩
  refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
  obtain ⟨a, ha⟩ := iUnion_eq_univ_iff.mp hUcov x
  obtain ⟨V, hVB, hxV, hVU⟩ := hB.exists_subset_of_mem_open ha (hUo a)
  exact ⟨⟨V, hVB, a, hVU⟩, hxV⟩

/-- Every regular topological space $X$ admitting a $\sigma$-locally finite topological basis is
normal. -/
theorem normalSpace_of_regularSpace_isSigmaLocallyFinite_basis {B : Set (Set X)}
    (hB : TopologicalSpace.IsTopologicalBasis B)
    (hBslf : TopologicalSpace.IsSigmaLocallyFiniteCollection B) :
    NormalSpace X := by
  have : ParacompactSpace X :=
    paracompactSpace_of_regularSpace_isSigmaLocallyFinite_basis hB hBslf
  exact NormalSpace.of_paracompactSpace_r1Space

end MichaelRegularTheorem

section MetrizableBasis

/-- Every pseudometric space (and in particular every metric space) admits a $\sigma$-locally finite
topological basis. -/
theorem Metric.exists_isTopologicalBasis_isSigmaLocallyFiniteCollection
    (X : Type v) [PseudoMetricSpace X] :
    ∃ B : Set (Set X),
      TopologicalSpace.IsTopologicalBasis B ∧
        TopologicalSpace.IsSigmaLocallyFiniteCollection B := by
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hcov : ∀ n : ℕ, (⋃ x : X, Metric.ball x (1 / ((n : ℝ) + 1))) = univ := fun n ↦
    iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, Metric.mem_ball_self (hr n)⟩
  choose β V hVo hVcov hVlf hVsub using fun n : ℕ ↦
    ParacompactSpace.locallyFinite_refinement X
      (fun x : X ↦ Metric.ball x (1 / ((n : ℝ) + 1)))
      (fun _ ↦ Metric.isOpen_ball) (hcov n)
  have hsurj : ∀ n : ℕ, Surjective (rangeFactorization (V n)) :=
    fun _ ⟨_, b, rfl⟩ ↦ ⟨b, rfl⟩
  refine ⟨⋃ n : ℕ, range (V n),
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_,
    ⟨fun n ↦ range (V n), rfl, fun n ↦ ⟨subset_iUnion (fun k ↦ range (V k)) n,
      LocallyFinite.of_comp_surjective (hsurj n) (hVlf n)⟩⟩⟩
  · rintro U hU
    rcases mem_iUnion.mp hU with ⟨n, b, rfl⟩
    exact hVo n b
  · intro x U hxU hUo
    obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hUo x hxU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨b, hxb⟩ := iUnion_eq_univ_iff.mp (hVcov n) x
    obtain ⟨y, hy⟩ := hVsub n b
    refine ⟨V n b, mem_iUnion.mpr ⟨n, b, rfl⟩, hxb, fun z hz ↦ hballU ?_⟩
    have hzy : dist z y < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp (hy hz)
    have hxy : dist x y < 1 / ((n : ℝ) + 1) := Metric.mem_ball.mp (hy hxb)
    have hzx : dist z x ≤ dist z y + dist x y := dist_triangle_right z x y
    exact Metric.mem_ball.mpr (by linarith)

/-- Every pseudometrizable topological space (and in particular every metrizable space) admits a
$\sigma$-locally finite topological basis. -/
theorem TopologicalSpace.exists_isTopologicalBasis_isSigmaLocallyFiniteCollection
    (X : Type v) [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] :
    ∃ B : Set (Set X),
      TopologicalSpace.IsTopologicalBasis B ∧
        TopologicalSpace.IsSigmaLocallyFiniteCollection B := by
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact Metric.exists_isTopologicalBasis_isSigmaLocallyFiniteCollection X

end MetrizableBasis

namespace TopologicalSpace

section Witnesses

/-- Every metric space $X$ is regular. -/
theorem regularSpace_of_metricSpace (X : Type v) [MetricSpace X] : RegularSpace X :=
  inferInstance

/-- Every metric space $X$ is paracompact, deduced from regularity and the existence of a
$\sigma$-locally finite topological basis. -/
theorem paracompactSpace_of_metricSpace (X : Type v) [MetricSpace X] : ParacompactSpace X := by
  obtain ⟨B, hB, hBslf⟩ := Metric.exists_isTopologicalBasis_isSigmaLocallyFiniteCollection X
  exact paracompactSpace_of_regularSpace_isSigmaLocallyFinite_basis hB hBslf

/-- In any metric space $X$, every open cover admits a $\sigma$-locally finite open refinement
covering $X$. -/
theorem sigmaLocallyFinite_open_refinement_of_metricSpace {X : Type v} [MetricSpace X]
    (α : Type v) (U : α → Set X) (hUo : ∀ a, IsOpen (U a)) (hUcov : ⋃ a, U a = univ) :
    ∃ (β : Type v) (V : β → Set X),
      (∀ b, IsOpen (V b)) ∧ (⋃ b, V b = univ) ∧ IsSigmaLocallyFinite V ∧
        ∀ b, ∃ a, V b ⊆ U a :=
  paracompactSpace_iff_sigmaLocallyFinite_open_refinement.mp
    (paracompactSpace_of_metricSpace X) α U hUo hUcov

/-- In any metric space $X$, every open cover admits a locally finite arbitrary-subset refinement
covering $X$. -/
theorem locallyFinite_refinement_of_metricSpace {X : Type v} [MetricSpace X]
    (α : Type v) (U : α → Set X) (hUo : ∀ a, IsOpen (U a)) (hUcov : ⋃ a, U a = univ) :
    ∃ (β : Type v) (A : β → Set X),
      (⋃ b, A b = univ) ∧ LocallyFinite A ∧ ∀ b, ∃ a, A b ⊆ U a :=
  paracompactSpace_iff_locallyFinite_refinement.mp
    (paracompactSpace_of_metricSpace X) α U hUo hUcov

/-- In any metric space $X$, every open cover admits a locally finite closed refinement covering
$X$. -/
theorem closed_locallyFinite_refinement_of_metricSpace {X : Type v} [MetricSpace X]
    (α : Type v) (U : α → Set X) (hUo : ∀ a, IsOpen (U a)) (hUcov : ⋃ a, U a = univ) :
    ∃ (β : Type v) (F : β → Set X),
      (∀ b, IsClosed (F b)) ∧ (⋃ b, F b = univ) ∧ LocallyFinite F ∧
        ∀ b, ∃ a, F b ⊆ U a :=
  paracompactSpace_iff_closed_locallyFinite_refinement.mp
    (paracompactSpace_of_metricSpace X) α U hUo hUcov

/-- In any second-countable topological space $X$, `TopologicalSpace.countableBasis X` is a
$\sigma$-locally finite topological basis. -/
theorem isSigmaLocallyFiniteCollection_countableBasis (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    IsSigmaLocallyFiniteCollection (countableBasis X) :=
  IsSigmaLocallyFiniteCollection.of_countable (countable_countableBasis X)

/-- Positive witness on $\mathbb{R}$: `TopologicalSpace.countableBasis ℝ` is a $\sigma$-locally
finite topological basis of $\mathbb{R}$. -/
theorem isSigmaLocallyFiniteCollection_countableBasis_real :
    IsSigmaLocallyFiniteCollection (countableBasis ℝ) :=
  isSigmaLocallyFiniteCollection_countableBasis ℝ

/-- Positive witness on $\mathbb{R}$: the Euclidean real line $\mathbb{R}$ is regular. -/
theorem regularSpace_real : RegularSpace ℝ := inferInstance

/-- Positive witness on $\mathbb{R}$: the Euclidean real line $\mathbb{R}$ is paracompact, deduced
from regularity and its $\sigma$-locally finite basis `TopologicalSpace.countableBasis ℝ`. -/
theorem paracompactSpace_real : ParacompactSpace ℝ :=
  paracompactSpace_of_regularSpace_isSigmaLocallyFinite_basis
    (isBasis_countableBasis ℝ) isSigmaLocallyFiniteCollection_countableBasis_real

/-- Positive witness on $\mathbb{R}$: every open cover of $\mathbb{R}$ admits a $\sigma$-locally
finite open refinement covering $\mathbb{R}$. -/
theorem sigmaLocallyFinite_open_refinement_real (α : Type) (U : α → Set ℝ)
    (hUo : ∀ a, IsOpen (U a)) (hUcov : ⋃ a, U a = univ) :
    ∃ (β : Type) (V : β → Set ℝ),
      (∀ b, IsOpen (V b)) ∧ (⋃ b, V b = univ) ∧ IsSigmaLocallyFinite V ∧
        ∀ b, ∃ a, V b ⊆ U a :=
  paracompactSpace_iff_sigmaLocallyFinite_open_refinement.mp paracompactSpace_real α U hUo hUcov

/-- Positive witness on $\mathbb{R}$: every open cover of $\mathbb{R}$ admits a locally finite
arbitrary-subset refinement covering $\mathbb{R}$. -/
theorem locallyFinite_refinement_real (α : Type) (U : α → Set ℝ)
    (hUo : ∀ a, IsOpen (U a)) (hUcov : ⋃ a, U a = univ) :
    ∃ (β : Type) (A : β → Set ℝ),
      (⋃ b, A b = univ) ∧ LocallyFinite A ∧ ∀ b, ∃ a, A b ⊆ U a :=
  paracompactSpace_iff_locallyFinite_refinement.mp paracompactSpace_real α U hUo hUcov

/-- Positive witness on $\mathbb{R}$: every open cover of $\mathbb{R}$ admits a locally finite
closed refinement covering $\mathbb{R}$. -/
theorem closed_locallyFinite_refinement_real (α : Type) (U : α → Set ℝ)
    (hUo : ∀ a, IsOpen (U a)) (hUcov : ⋃ a, U a = univ) :
    ∃ (β : Type) (F : β → Set ℝ),
      (∀ b, IsClosed (F b)) ∧ (⋃ b, F b = univ) ∧ LocallyFinite F ∧
        ∀ b, ∃ a, F b ⊆ U a :=
  paracompactSpace_iff_closed_locallyFinite_refinement.mp paracompactSpace_real α U hUo hUcov

/-- In the uncountable cocountable space `TopologicalSpace.CocountableSetNat`, any locally finite
indexed family of subsets contains only finitely many nonempty open members. -/
theorem finite_of_locallyFinite_open_nonempty_cocountableSetNat {ι : Type*}
    {f : ι → Set CocountableSetNat} (hf : LocallyFinite f) :
    {i : ι | IsOpen (f i) ∧ (f i).Nonempty}.Finite := by
  obtain ⟨N, hN, hNfin⟩ := hf ⟨∅⟩
  obtain ⟨O, hON, hOo, hmemO⟩ := mem_nhds_iff.mp hN
  refine hNfin.subset fun i ⟨hio, hine⟩ ↦ ?_
  have hndisj :=
    not_disjoint_of_isOpen_nonempty_cocountableSetNat hio hine hOo ⟨⟨∅⟩, hmemO⟩
  obtain ⟨y, hyi, hyO⟩ := not_disjoint_iff_nonempty_inter.mp hndisj
  exact ⟨y, hyi, hON hyO⟩

private lemma compl_singleton_mem_open_nonempty_cocountableSetNat (x : CocountableSetNat) :
    ({x}ᶜ : Set CocountableSetNat) ∈ {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty} := by
  refine ⟨isOpen_cocountableSetNat_iff.mpr (Or.inr ?_), exists_ne x⟩
  rw [compl_compl]
  exact countable_singleton x

private lemma nontrivial_open_nonempty_cocountableSetNat :
    {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty}.Nontrivial := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne CocountableSetNat
  exact ⟨{x}ᶜ, compl_singleton_mem_open_nonempty_cocountableSetNat x,
    {y}ᶜ, compl_singleton_mem_open_nonempty_cocountableSetNat y,
    fun h ↦ hxy (singleton_eq_singleton_iff.mp (compl_injective h))⟩

/-- Negative witness on `TopologicalSpace.CocountableSetNat`: the collection of all nonempty open
subsets of `TopologicalSpace.CocountableSetNat` is not $\sigma$-locally finite. -/
theorem not_isSigmaLocallyFiniteCollection_open_nonempty_cocountableSetNat :
    ¬ IsSigmaLocallyFiniteCollection
        {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty} := by
  rintro ⟨F, hFcov, hF⟩
  have hFfin : ∀ n : ℕ, (F n).Finite := fun n ↦ by
    have hfin : {U : F n | IsOpen (U : Set CocountableSetNat) ∧
        (U : Set CocountableSetNat).Nonempty}.Finite :=
      finite_of_locallyFinite_open_nonempty_cocountableSetNat (hF n).2
    have heq : {U : F n | IsOpen (U : Set CocountableSetNat) ∧
        (U : Set CocountableSetNat).Nonempty} = univ :=
      eq_univ_iff_forall.mpr fun U ↦ (hF n).1 U.property
    rw [heq] at hfin
    have : Finite (F n) := finite_univ_iff.mp hfin
    exact toFinite (F n)
  have hcount : {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty}.Countable :=
    hFcov ▸ countable_iUnion fun n ↦ (hFfin n).countable
  let g : CocountableSetNat → Set CocountableSetNat := fun x ↦ {x}ᶜ
  have hg_inj : Injective g := fun x y hxy ↦
    singleton_eq_singleton_iff.mp (compl_injective hxy)
  have hsub : range g ⊆ {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty} :=
    range_subset_iff.mpr compl_singleton_mem_open_nonempty_cocountableSetNat
  have hpre : (g ⁻¹' range g).Countable := (hcount.mono hsub).preimage hg_inj
  have hpre_eq : g ⁻¹' range g = univ := eq_univ_iff_forall.mpr fun x ↦ mem_range_self x
  exact not_countable_univ_cocountableSetNat (hpre_eq ▸ hpre)

/-- Negative witness for `IsSigmaLocallyFinite` on `TopologicalSpace.CocountableSetNat`: the
tautological family of nonempty open subsets is not $\sigma$-locally finite. -/
theorem not_isSigmaLocallyFinite_open_nonempty_cocountableSetNat :
    ¬ IsSigmaLocallyFinite
        (fun U : {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty} ↦
          (U : Set CocountableSetNat)) :=
  fun h ↦ not_isSigmaLocallyFiniteCollection_open_nonempty_cocountableSetNat
    (isSigmaLocallyFiniteCollection_iff_isSigmaLocallyFinite.mpr h)

/-- Negative witness for `ParacompactSpace`: the uncountable cocountable space
`TopologicalSpace.CocountableSetNat` is not paracompact. -/
theorem not_paracompactSpace_cocountableSetNat :
    ¬ ParacompactSpace CocountableSetNat := by
  intro hpara
  let D : Set CocountableSetNat := range fun n : ℕ ↦ CocountableSetNat.mk {n}
  have hDcount : D.Countable := countable_range _
  let U : ℕ → Set CocountableSetNat := fun n ↦ Dᶜ ∪ {CocountableSetNat.mk {n}}
  have hUo : ∀ n : ℕ, IsOpen (U n) := fun n ↦ by
    refine isOpen_cocountableSetNat_iff.mpr (Or.inr (hDcount.mono ?_))
    intro x hx
    simp only [U, mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hx
    exact not_not.mp hx.1
  have hUcov : ⋃ n : ℕ, U n = univ := by
    refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    by_cases hx : x ∈ D
    · rcases hx with ⟨n, rfl⟩
      exact ⟨n, Or.inr (mem_singleton _)⟩
    · exact ⟨0, Or.inl hx⟩
  obtain ⟨β, W, hWo, hWcov, hWlf, hWref⟩ :=
    hpara.locallyFinite_refinement ℕ U hUo hUcov
  choose ind hind using hWref
  have hWfin : {b : β | (W b).Nonempty}.Finite :=
    (finite_of_locallyFinite_open_nonempty_cocountableSetNat hWlf).subset
      fun b hb ↦ ⟨hWo b, hb⟩
  let S : Set ℕ := ind '' {b : β | (W b).Nonempty}
  have hSfin : S.Finite := hWfin.image ind
  obtain ⟨m, hmS⟩ : Sᶜ.Nonempty := hSfin.infinite_compl.nonempty
  obtain ⟨b, hb⟩ := iUnion_eq_univ_iff.mp hWcov (CocountableSetNat.mk {m})
  have hmemU : CocountableSetNat.mk {m} ∈ U (ind b) := hind b hb
  have hindS : ind b ∈ S := mem_image_of_mem ind ⟨CocountableSetNat.mk {m}, hb⟩
  rcases hmemU with hmDc | hmeq
  · exact hmDc ⟨m, rfl⟩
  · have hval : ({m} : Set ℕ) = {ind b} :=
      congr_arg CocountableSetNat.val (mem_singleton_iff.mp hmeq)
    have hmeq' : m = ind b := singleton_eq_singleton_iff.mp hval
    exact hmS (hmeq' ▸ hindS)

/-- Non-vacuity witness for `IsSigmaLocallyFinite`: there exist a nontrivial topological space $X$,
a nontrivial index type $\iota$, and a family of nonempty open subsets
$f : \iota \to \mathrm{Set}\,X$ that is $\sigma$-locally finite. -/
theorem _root_.exists_nontrivial_isSigmaLocallyFinite :
    ∃ (X : Type) (ι : Type) (t : TopologicalSpace X) (f : ι → Set X),
      Nontrivial X ∧ Nontrivial ι ∧ (∀ i, IsOpen[t] (f i) ∧ (f i).Nonempty) ∧
        @IsSigmaLocallyFinite X ι t f :=
  ⟨ℝ, ℤ, inferInstance, fun n : ℤ ↦ Ioo (n : ℝ) ((n : ℝ) + 1),
    inferInstance, inferInstance,
    fun n ↦ ⟨isOpen_Ioo, ⟨(n : ℝ) + 1 / 2, by linarith, by linarith⟩⟩,
    isSigmaLocallyFinite_of_countable _⟩

/-- Non-tautology witness for `IsSigmaLocallyFinite`: there exist a nontrivial topological space
$X$, a nontrivial index type $\iota$, and a family of nonempty open subsets
$f : \iota \to \mathrm{Set}\,X$ that is not $\sigma$-locally finite. -/
theorem _root_.exists_nontrivial_not_isSigmaLocallyFinite :
    ∃ (X : Type) (ι : Type) (t : TopologicalSpace X) (f : ι → Set X),
      Nontrivial X ∧ Nontrivial ι ∧ (∀ i, IsOpen[t] (f i) ∧ (f i).Nonempty) ∧
        ¬ @IsSigmaLocallyFinite X ι t f :=
  ⟨CocountableSetNat, {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty}, inferInstance,
    fun U ↦ (U : Set CocountableSetNat), inferInstance,
    nontrivial_open_nonempty_cocountableSetNat.coe_sort,
    fun U ↦ U.property, not_isSigmaLocallyFinite_open_nonempty_cocountableSetNat⟩

/-- Non-vacuity witness for `TopologicalSpace.IsSigmaLocallyFiniteCollection`: there exist a
nontrivial topological space $X$ and a nontrivial collection $\mathcal{B}$ of subsets of $X$ that
forms a $\sigma$-locally finite topological basis of $X$. -/
theorem exists_nontrivial_isSigmaLocallyFiniteCollection :
    ∃ (X : Type) (t : TopologicalSpace X) (B : Set (Set X)),
      Nontrivial X ∧ B.Nontrivial ∧ @IsTopologicalBasis X t B ∧
        @IsSigmaLocallyFiniteCollection X t B := by
  obtain ⟨U₁, hU₁B, _, hU₁sub⟩ :=
    (isBasis_countableBasis ℝ).exists_subset_of_mem_open
      (zero_ne_one : (0 : ℝ) ∈ ({1}ᶜ : Set ℝ)) isOpen_compl_singleton
  obtain ⟨U₂, hU₂B, h1U₂, -⟩ :=
    (isBasis_countableBasis ℝ).exists_subset_of_mem_open (mem_univ (1 : ℝ)) isOpen_univ
  exact ⟨ℝ, inferInstance, countableBasis ℝ, inferInstance,
    ⟨U₁, hU₁B, U₂, hU₂B, fun h ↦ hU₁sub (h ▸ h1U₂) rfl⟩,
    isBasis_countableBasis ℝ, isSigmaLocallyFiniteCollection_countableBasis_real⟩

/-- Non-tautology witness for `TopologicalSpace.IsSigmaLocallyFiniteCollection`: there exist a
nontrivial topological space $X$ and a nontrivial collection $\mathcal{B}$ of nonempty open subsets
of $X$ that is not $\sigma$-locally finite. -/
theorem exists_nontrivial_not_isSigmaLocallyFiniteCollection :
    ∃ (X : Type) (t : TopologicalSpace X) (B : Set (Set X)),
      Nontrivial X ∧ B.Nontrivial ∧ (∀ U ∈ B, IsOpen[t] U ∧ U.Nonempty) ∧
        ¬ @IsSigmaLocallyFiniteCollection X t B :=
  ⟨CocountableSetNat, inferInstance, {U : Set CocountableSetNat | IsOpen U ∧ U.Nonempty},
    inferInstance, nontrivial_open_nonempty_cocountableSetNat,
    fun _ hU ↦ hU, not_isSigmaLocallyFiniteCollection_open_nonempty_cocountableSetNat⟩

/-- The three-point set $\{0, 1, 2\}$ (`Fin 3`) equipped with the topology generated by $\{0, 1\}$
and $\{1, 2\}$, witnessing that regularity cannot be dropped from Michael's closed-refinement
characterization of paracompactness. -/
@[ext]
structure ThreePointOverlap where
  /-- The underlying element in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

@[simp]
lemma ThreePointOverlap.val_mk (i : Fin 3) : (ThreePointOverlap.mk i).val = i := rfl

@[simp]
lemma ThreePointOverlap.mk_val (x : ThreePointOverlap) : ThreePointOverlap.mk x.val = x := rfl

/-- Canonical bijection between `TopologicalSpace.ThreePointOverlap` and `Fin 3`. -/
def ThreePointOverlap.equivFin3 : ThreePointOverlap ≃ Fin 3 where
  toFun := ThreePointOverlap.val
  invFun := ThreePointOverlap.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma ThreePointOverlap.equivFin3_apply (x : ThreePointOverlap) :
    ThreePointOverlap.equivFin3 x = x.val := rfl

@[simp]
lemma ThreePointOverlap.equivFin3_symm_apply (i : Fin 3) :
    ThreePointOverlap.equivFin3.symm i = ⟨i⟩ := rfl

/-- `TopologicalSpace.ThreePointOverlap` is finite with three elements. -/
instance instFintypeThreePointOverlap : Fintype ThreePointOverlap :=
  Fintype.ofEquiv (Fin 3) ThreePointOverlap.equivFin3.symm

/-- Numeral literals on `TopologicalSpace.ThreePointOverlap`, inherited from `Fin 3`. -/
instance instOfNatThreePointOverlap (n : ℕ) : OfNat ThreePointOverlap n where
  ofNat := ⟨OfNat.ofNat n⟩

@[simp]
lemma ThreePointOverlap.val_ofNat (n : ℕ) :
    (no_index (OfNat.ofNat n) : ThreePointOverlap).val = OfNat.ofNat n := rfl

/-- `TopologicalSpace.ThreePointOverlap` is nontrivial since $0 \ne 1$. -/
instance instNontrivialThreePointOverlap : Nontrivial ThreePointOverlap :=
  ⟨0, 1, by decide⟩

/-- The topology on `TopologicalSpace.ThreePointOverlap` generated by $\{0, 1\}$ and $\{1, 2\}$. -/
instance instTopologicalSpaceThreePointOverlap : TopologicalSpace ThreePointOverlap :=
  generateFrom ({{0, 1}, {1, 2}} : Set (Set ThreePointOverlap))

/-- Being finite, `TopologicalSpace.ThreePointOverlap` is compact. -/
theorem compactSpace_threePointOverlap : CompactSpace ThreePointOverlap := inferInstance

/-- Being compact, `TopologicalSpace.ThreePointOverlap` is paracompact. -/
theorem paracompactSpace_threePointOverlap : ParacompactSpace ThreePointOverlap := inferInstance

private lemma isOpen_threePointOverlap_of_zero_mem {U : Set ThreePointOverlap}
    (hU : IsOpen U) : (0 : ThreePointOverlap) ∈ U → (1 : ThreePointOverlap) ∈ U := by
  induction hU with
  | basic t ht =>
    rcases ht with rfl | rfl
    · exact fun _ ↦ mem_insert_of_mem _ (mem_singleton _)
    · decide
  | univ => exact fun _ ↦ trivial
  | inter s t _ _ ihs iht => exact fun h0 ↦ ⟨ihs h0.1, iht h0.2⟩
  | sUnion S _ ih =>
    rintro ⟨t, htS, h0t⟩
    exact ⟨t, htS, ih t htS h0t⟩

private lemma isOpen_threePointOverlap_of_two_mem {U : Set ThreePointOverlap}
    (hU : IsOpen U) : (2 : ThreePointOverlap) ∈ U → (1 : ThreePointOverlap) ∈ U := by
  induction hU with
  | basic t ht =>
    rcases ht with rfl | rfl
    · decide
    · exact fun _ ↦ mem_insert _ _
  | univ => exact fun _ ↦ trivial
  | inter s t _ _ ihs iht => exact fun h2 ↦ ⟨ihs h2.1, iht h2.2⟩
  | sUnion S _ ih =>
    rintro ⟨t, htS, h2t⟩
    exact ⟨t, htS, ih t htS h2t⟩

/-- Sharpness witness: `TopologicalSpace.ThreePointOverlap` is compact and paracompact, yet not
regular (`¬ RegularSpace ThreePointOverlap`). -/
theorem not_regularSpace_threePointOverlap : ¬ RegularSpace ThreePointOverlap := by
  intro hreg
  have h12_open : IsOpen ({(1 : ThreePointOverlap), 2} : Set ThreePointOverlap) :=
    isOpen_generateFrom_of_mem (mem_insert_of_mem _ (mem_singleton _))
  have h0_closed : IsClosed ({(0 : ThreePointOverlap)} : Set ThreePointOverlap) := by
    have heq : ({(0 : ThreePointOverlap)} : Set ThreePointOverlap) =
        ({(1 : ThreePointOverlap), 2} : Set ThreePointOverlap)ᶜ := by
      ext ⟨⟨v, hv⟩⟩
      simp only [mem_singleton_iff, mem_compl_iff, mem_insert_iff, ThreePointOverlap.ext_iff,
        Fin.ext_iff, ThreePointOverlap.val_ofNat, Fin.val_zero, Fin.val_one, Fin.val_two]
      omega
    rw [heq]
    exact h12_open.isClosed_compl
  have h1_notMem :
      (1 : ThreePointOverlap) ∉ ({(0 : ThreePointOverlap)} : Set ThreePointOverlap) := by
    decide
  have hdisj := hreg.regular h0_closed h1_notMem
  rw [(hasBasis_nhdsSet _).disjoint_iff (nhds_basis_opens _)] at hdisj
  rcases hdisj with ⟨U, ⟨hUo, h0U⟩, V, ⟨h1V, _⟩, hUV⟩
  have h1U : (1 : ThreePointOverlap) ∈ U :=
    isOpen_threePointOverlap_of_zero_mem hUo (h0U (mem_singleton _))
  exact disjoint_left.mp hUV h1U h1V

/-- Each member of the two-set family `Bool.rec {0, 1} {1, 2}` is open in
`TopologicalSpace.ThreePointOverlap`. -/
theorem isOpen_boolRec_threePointOverlap (b : Bool) :
    IsOpen (Bool.rec ({0, 1} : Set ThreePointOverlap) {1, 2} b) := by
  cases b
  · exact isOpen_generateFrom_of_mem (mem_insert _ _)
  · exact isOpen_generateFrom_of_mem (mem_insert_of_mem _ (mem_singleton _))

/-- The two-set open family `Bool.rec {0, 1} {1, 2}` covers `TopologicalSpace.ThreePointOverlap`. -/
theorem iUnion_boolRec_threePointOverlap :
    (⋃ b : Bool, Bool.rec ({0, 1} : Set ThreePointOverlap) {1, 2} b) = univ := by
  ext ⟨⟨v, hv⟩⟩
  simp only [mem_iUnion, Bool.exists_bool, mem_univ, iff_true]
  match v with
  | 0 => exact Or.inl (mem_insert _ _)
  | 1 => exact Or.inl (mem_insert_of_mem _ (mem_singleton _))
  | 2 => exact Or.inr (mem_insert_of_mem _ (mem_singleton _))
  | _ + 3 => omega

/-- Sharpness of regularity in Michael's theorem: although `TopologicalSpace.ThreePointOverlap` is
paracompact, its open cover `Bool.rec {0, 1} {1, 2}` admits no closed refinement covering the
space. -/
theorem not_exists_closed_refinement_threePointOverlap {β : Type*} :
    ¬ ∃ F : β → Set ThreePointOverlap,
        (∀ i, IsClosed (F i)) ∧ (⋃ i, F i = univ) ∧
          ∀ i, ∃ b : Bool, F i ⊆ Bool.rec ({0, 1} : Set ThreePointOverlap) {1, 2} b := by
  rintro ⟨F, hFc, hFcov, hFref⟩
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hFcov 1
  rcases hFref i with ⟨b, hb⟩
  cases b
  · have h2_mem : (2 : ThreePointOverlap) ∈ (F i)ᶜ := fun h2F ↦ by
      have h2_01 : (2 : ThreePointOverlap) ∈ ({0, 1} : Set ThreePointOverlap) := hb h2F
      revert h2_01; decide
    have h1_mem : (1 : ThreePointOverlap) ∈ (F i)ᶜ :=
      isOpen_threePointOverlap_of_two_mem (hFc i).isOpen_compl h2_mem
    exact h1_mem hi
  · have h0_mem : (0 : ThreePointOverlap) ∈ (F i)ᶜ := fun h0F ↦ by
      have h0_12 : (0 : ThreePointOverlap) ∈ ({1, 2} : Set ThreePointOverlap) := hb h0F
      revert h0_12; decide
    have h1_mem : (1 : ThreePointOverlap) ∈ (F i)ᶜ :=
      isOpen_threePointOverlap_of_zero_mem (hFc i).isOpen_compl h0_mem
    exact h1_mem hi

end Witnesses

end TopologicalSpace
