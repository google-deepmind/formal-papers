module

public import PaperLib.Topology.Compactness.Hemicompact
public import PaperLib.Topology.Separation.MysiorPlane
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.ShrinkingLemma

import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Point-Finite Covers, Metacompact Spaces, and the Arens--Dugundji Theorem

This module develops point-finite indexed families of subsets (`PointFinite`), irreducible
(minimal) subcovers (`IsIrreducibleCover`), and metacompact topological spaces
(`MetacompactSpace`), proves the Zorn-lemma irreducible subcover theorem for point-finite covers,
establishes universe-polymorphic precise open refinements and permanence under paracompactness,
closed embeddings, closed subspaces, homeomorphisms, binary and indexed disjoint unions, and
products with compact spaces, proves the separation-free Arens--Dugundji theorem characterizing
compact spaces as countably compact metacompact spaces, and exhibits two strictness witnesses:
Smirnov's $K$-topology on $\mathbb{R}$ (second-countable Hausdorff metacompact yet not
paracompact) and the first uncountable ordinal $\Omega_0 = [0, \omega_1)$
(`TopologicalSpace.FirstUncountableOrdinal`, $T_5$ locally compact sequentially and countably
compact yet neither Lindelöf, compact, $\sigma$-compact, hemicompact, metacompact, nor
paracompact).

## Main declarations

- `PointFinite`, `PointFinite.exists_iUnion_eq_closure_subset`, `exists_nontrivial_pointFinite`,
  `exists_nontrivial_not_pointFinite`: point-finite families, shrinking, and $\mathbb{R}$ witnesses.
- `IsIrreducibleCover`, `isIrreducibleCover_iff_forall_exists_unique_mem`,
  `PointFinite.exists_isIrreducibleCover`, `exists_nontrivial_isIrreducibleCover`,
  `exists_nontrivial_not_isIrreducibleCover`: irreducible subcovers and Zorn existence.
- `MetacompactSpace`, `ParacompactSpace.toMetacompactSpace`, `MetacompactSpace.precise_refinement`,
  `MetacompactSpace.precise_refinement_set`: metacompact spaces and precise open refinements.
- `Topology.IsClosedEmbedding.metacompactSpace`, `IsClosed.metacompactSpace`,
  `Homeomorph.metacompactSpace_iff`, `instMetacompactSpaceSum`, `instMetacompactSpaceSigma`,
  `instMetacompactSpaceProdOfCompactSpaceLeft`, `instMetacompactSpaceProdOfCompactSpaceRight`:
  permanence under closed embeddings, subspaces, homeomorphisms, sums, and compact products.
- `compactSpace_of_countablyCompactSpace_metacompactSpace`,
  `compactSpace_iff_countablyCompactSpace_and_metacompactSpace`,
  `compactSpace_iff_countablyCompactSpace_of_metacompactSpace`,
  `compactSpace_iff_countablyCompactSpace_of_paracompactSpace`: Arens--Dugundji theorem.
- `TopologicalSpace.secondCountableTopology_realK`, `TopologicalSpace.metacompactSpace_realK`,
  `TopologicalSpace.not_paracompactSpace_realK`,
  `exists_nontrivial_metacompactSpace_not_paracompactSpace`: Smirnov's $K$-topology witness.
- `TopologicalSpace.FirstUncountableOrdinal`,
  `TopologicalSpace.instOrderTopologyFirstUncountableOrdinal`,
  `TopologicalSpace.countablyCompactSpace_firstUncountableOrdinal`,
  `TopologicalSpace.not_hemicompactSpace_firstUncountableOrdinal`,
  `TopologicalSpace.not_metacompactSpace_firstUncountableOrdinal`,
  `exists_nontrivial_countablyCompactSpace_not_metacompactSpace`: countable ordinals $\Omega_0$.
-/

public section

open Filter Function Set Topology

universe u v w

/-! ### Point-finite families and irreducible subcovers -/

section PointFinite

variable {X ι : Type*} {f : ι → Set X}

/-- An indexed family $(f_i)_{i \in \iota}$ of subsets of $X$ is *point-finite* if every point
$x \in X$ belongs to $f_i$ for only finitely many indices $i \in \iota$. -/
@[expose] def PointFinite (f : ι → Set X) : Prop :=
  ∀ x : X, {i : ι | x ∈ f i}.Finite

/-- Explicit equational unfolding of `PointFinite`. -/
lemma pointFinite_def (f : ι → Set X) :
    PointFinite f = ∀ x : X, {i : ι | x ∈ f i}.Finite := by
  rfl

@[simp, grind =]
theorem pointFinite_iff :
    PointFinite f ↔ ∀ x : X, {i : ι | x ∈ f i}.Finite := by
  rfl

/-- Every family of subsets indexed by a finite type is point-finite. -/
theorem pointFinite_of_finite [Finite ι] (f : ι → Set X) : PointFinite f :=
  fun _ ↦ toFinite _

namespace PointFinite

/-- A family of subsets pointwisely contained in a point-finite family is point-finite. -/
protected theorem subset {g : ι → Set X} (hf : PointFinite f) (hg : ∀ i, g i ⊆ f i) :
    PointFinite g :=
  fun x ↦ (hf x).subset fun i hx ↦ hg i hx

/-- Precomposing a point-finite family with an injective index map preserves point-finiteness. -/
theorem comp_injective {ι' : Type*} {k : ι' → ι} (hf : PointFinite f) (hk : Injective k) :
    PointFinite (f ∘ k) :=
  fun x ↦ (hf x).preimage hk.injOn

/-- Pulling back a point-finite family of subsets along any map preserves point-finiteness. -/
theorem preimage {Y : Type*} (hf : PointFinite f) (m : Y → X) : PointFinite (fun i ↦ m ⁻¹' f i) :=
  fun y ↦ hf (m y)

/-- Restricting a point-finite family to its range of subsets yields a point-finite family. -/
theorem on_range (hf : PointFinite f) : PointFinite ((↑) : range f → Set X) := by
  intro x
  refine ((hf x).image (rangeFactorization f)).subset ?_
  rintro ⟨_, i, rfl⟩ hx
  exact ⟨i, hx, rfl⟩

/-- **Shrinking lemma** for `PointFinite` open covers of a normal space: every point-finite open
cover $(u_i)_{i \in \iota}$ of a normal space $X$ admits an open cover $(v_i)_{i \in \iota}$ such
that $\overline{v_i} \subseteq u_i$ for all $i \in \iota$. -/
theorem exists_iUnion_eq_closure_subset [TopologicalSpace X] [NormalSpace X] {u : ι → Set X}
    (huo : ∀ i, IsOpen (u i)) (huf : PointFinite u) (huU : ⋃ i, u i = univ) :
    ∃ v : ι → Set X, ⋃ i, v i = univ ∧ (∀ i, IsOpen (v i)) ∧ ∀ i, closure (v i) ⊆ u i :=
  _root_.exists_iUnion_eq_closure_subset huo huf huU

end PointFinite

end PointFinite

section IrreducibleCover

variable {X ι : Type*} {U : ι → Set X} {s : Set ι}

/-- A subset $s \subseteq \iota$ is an *irreducible subcover* (or *minimal subcover*) of $X$ for an
indexed family $(U_i)_{i \in \iota}$ if $\bigcup_{i \in s} U_i = X$ and no proper subset
$t \subsetneq s$ satisfies $\bigcup_{i \in t} U_i = X$. -/
def IsIrreducibleCover (U : ι → Set X) (s : Set ι) : Prop :=
  (⋃ i ∈ s, U i = univ) ∧ ∀ t ⊂ s, ⋃ i ∈ t, U i ≠ univ

/-- Explicit equational unfolding of `IsIrreducibleCover`. -/
lemma isIrreducibleCover_def (U : ι → Set X) (s : Set ι) :
    IsIrreducibleCover U s = ((⋃ i ∈ s, U i = univ) ∧ ∀ t ⊂ s, ⋃ i ∈ t, U i ≠ univ) := by
  rfl

@[simp, grind =]
theorem isIrreducibleCover_iff :
    IsIrreducibleCover U s ↔ (⋃ i ∈ s, U i = univ) ∧ ∀ t ⊂ s, ⋃ i ∈ t, U i ≠ univ := by
  rfl

/-- A subset $s \subseteq \iota$ is an irreducible subcover of $X$ for $(U_i)_{i \in \iota}$ if and
only if $\bigcup_{i \in s} U_i = X$ and every index $i \in s$ admits a point $x \in U_i$ belonging
to no $U_j$ with $j \in s \setminus \{i\}$. -/
theorem isIrreducibleCover_iff_forall_exists_unique_mem :
    IsIrreducibleCover U s ↔
      (⋃ i ∈ s, U i = univ) ∧ ∀ i ∈ s, ∃ x : X, x ∈ U i ∧ ∀ j ∈ s, j ≠ i → x ∉ U j := by
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ⟨hcov, fun i hi ↦ ?_⟩,
    fun ⟨hcov, hex⟩ ↦ ⟨hcov, fun t hts ht_cov ↦ ?_⟩⟩
  · have hss : s \ {i} ⊂ s := ⟨sdiff_subset, fun h ↦ (h hi).2 rfl⟩
    rcases nonempty_compl.mpr (hmin _ hss) with ⟨x, hx⟩
    rw [mem_compl_iff, mem_iUnion₂] at hx
    push Not at hx
    rcases mem_iUnion₂.mp (hcov ▸ mem_univ x) with ⟨j, hjs, hxj⟩
    by_cases hji : j = i
    · subst hji
      exact ⟨x, hxj, fun k hks hki ↦ hx k ⟨hks, hki⟩⟩
    · exact False.elim (hx j ⟨hjs, hji⟩ hxj)
  · rcases exists_of_ssubset hts with ⟨i, his, hit⟩
    rcases hex i his with ⟨x, hxi, huniq⟩
    rcases mem_iUnion₂.mp (ht_cov ▸ mem_univ x) with ⟨j, hjt, hxj⟩
    exact huniq j (hts.1 hjt) (fun hji ↦ hit (hji ▸ hjt)) hxj

/-- Every point-finite cover $(U_i)_{i \in \iota}$ of an arbitrary set $X$ admits an irreducible
subcover $s \subseteq \iota$. -/
theorem PointFinite.exists_isIrreducibleCover (hpf : PointFinite U) (hcov : ⋃ i, U i = univ) :
    ∃ s : Set ι, IsIrreducibleCover U s := by
  let C : Set (Set ι) := {s : Set ι | ⋃ i ∈ s, U i = univ}
  have huniv_mem : (univ : Set ι) ∈ C := by
    change (⋃ i ∈ (univ : Set ι), U i) = univ
    simpa using hcov
  have hzorn : ∃ m : Set ι, Minimal (· ∈ C) m := by
    refine zorn_superset C fun c hcC hchain ↦ ?_
    rcases c.eq_empty_or_nonempty with rfl | hc_ne
    · exact ⟨univ, huniv_mem, fun _ h ↦ False.elim h⟩
    · refine ⟨⋂₀ c, ?_, fun s hs ↦ sInter_subset_of_mem hs⟩
      change (⋃ i ∈ ⋂₀ c, U i) = univ
      refine eq_univ_iff_forall.mpr fun x ↦ ?_
      let Fx : Set ι := {i : ι | x ∈ U i}
      have hFx : Fx.Finite := hpf x
      let K : Set (Set ι) := (fun s ↦ s ∩ Fx) '' c
      have hK_fin : K.Finite := by
        refine hFx.finite_subsets.subset ?_
        rintro _ ⟨s, -, rfl⟩
        exact inter_subset_right
      rcases hK_fin.exists_minimalFor id K (hc_ne.image _) with ⟨_, ⟨s₀, hs₀c, rfl⟩, hmin⟩
      have hs₀_cov : ⋃ i ∈ s₀, U i = univ := hcC hs₀c
      rcases mem_iUnion₂.mp (hs₀_cov ▸ mem_univ x) with ⟨i₀, hi₀s₀, hxi₀⟩
      refine mem_iUnion₂.mpr ⟨i₀, fun s hsc ↦ ?_, hxi₀⟩
      rcases hchain.total hs₀c hsc with hs₀s | hss₀
      · exact hs₀s hi₀s₀
      · have hsub : s₀ ∩ Fx ⊆ s ∩ Fx :=
          hmin ⟨s, hsc, rfl⟩ (inter_subset_inter_left Fx hss₀)
        exact (hsub ⟨hi₀s₀, hxi₀⟩).1
  rcases hzorn with ⟨s, hsC, hs_min⟩
  exact ⟨s, hsC, fun t hts ht_cov ↦ hts.2 (hs_min ht_cov hts.1)⟩

end IrreducibleCover

/-! ### Metacompact spaces, precise refinements, and permanence -/

/-- A topological space $X$ is *metacompact* if every open cover of $X$ admits a point-finite open
refinement covering $X$. Following `ParacompactSpace`, index types in the class definition are
quantified in the same universe as $X$, and `MetacompactSpace.precise_refinement` upgrades this to
arbitrary index universes. -/
class MetacompactSpace (X : Type v) [TopologicalSpace X] : Prop where
  /-- Every open cover of a metacompact space admits a point-finite open refinement. -/
  pointFinite_refinement :
    ∀ (α : Type v) (s : α → Set X), (∀ a, IsOpen (s a)) → (⋃ a, s a = univ) →
      ∃ (β : Type v) (t : β → Set X),
        (∀ b, IsOpen (t b)) ∧ (⋃ b, t b = univ) ∧ PointFinite t ∧ ∀ b, ∃ a, t b ⊆ s a

@[simp, grind =]
theorem metacompactSpace_iff {X : Type v} [TopologicalSpace X] :
    MetacompactSpace X ↔
      ∀ (α : Type v) (s : α → Set X), (∀ a, IsOpen (s a)) → (⋃ a, s a = univ) →
        ∃ (β : Type v) (t : β → Set X),
          (∀ b, IsOpen (t b)) ∧ (⋃ b, t b = univ) ∧ PointFinite t ∧ ∀ b, ∃ a, t b ⊆ s a :=
  ⟨fun h ↦ h.pointFinite_refinement, fun h ↦ ⟨h⟩⟩

/-- Every locally finite family of subsets of a topological space is point-finite. -/
theorem LocallyFinite.pointFinite {X ι : Type*} [TopologicalSpace X] {f : ι → Set X}
    (hf : LocallyFinite f) : PointFinite f :=
  hf.point_finite

/-- Every paracompact topological space is metacompact. -/
instance (priority := 100) ParacompactSpace.toMetacompactSpace {X : Type v} [TopologicalSpace X]
    [ParacompactSpace X] : MetacompactSpace X where
  pointFinite_refinement α s ho hu :=
    let ⟨β, t, hto, htc, htlf, hts⟩ := ParacompactSpace.locallyFinite_refinement α s ho hu
    ⟨β, t, hto, htc, htlf.pointFinite, hts⟩

section Permanence

variable {ι : Type u} {X : Type v} [TopologicalSpace X]

/-- Every open cover $(u_i)_{i \in \iota}$ of a metacompact space $X$ (with $\iota$ in an arbitrary
universe) admits a *precise* point-finite open refinement $(v_i)_{i \in \iota}$ indexed by the same
type $\iota$ with $\bigcup_{i \in \iota} v_i = X$ and $v_i \subseteq u_i$ for all $i \in \iota$. -/
theorem MetacompactSpace.precise_refinement [MetacompactSpace X] (u : ι → Set X)
    (uo : ∀ i, IsOpen (u i)) (uc : ⋃ i, u i = univ) :
    ∃ v : ι → Set X, (∀ i, IsOpen (v i)) ∧ ⋃ i, v i = univ ∧ PointFinite v ∧ ∀ i, v i ⊆ u i := by
  have h := MetacompactSpace.pointFinite_refinement (range u) (fun r ↦ (r : Set X))
    (forall_subtype_range_iff.mpr uo) (by rwa [← sUnion_range, Subtype.range_coe])
  simp only [exists_subtype_range_iff, iUnion_eq_univ_iff] at h
  choose β t hto hXt htf ind hind using h
  choose t_inv ht_inv using hXt
  refine ⟨fun i ↦ ⋃ (b : β) (_ : ind b = i), t b,
    fun _ ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hto b, ?_, ?_, ?_⟩
  · simp only [eq_univ_iff_forall, mem_iUnion]
    exact fun x ↦ ⟨ind (t_inv x), t_inv x, rfl, ht_inv x⟩
  · refine fun x ↦ ((htf x).image ind).subset fun i hi ↦ ?_
    rcases mem_iUnion.mp hi with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨rfl, hxb⟩
    exact mem_image_of_mem ind hxb
  · rintro i x hx
    rcases mem_iUnion.mp hx with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨rfl, hxb⟩
    exact hind b hxb

/-- In a metacompact space $X$, every open family $(u_i)_{i \in \iota}$ covering a closed subset
$s \subseteq X$ admits a precise point-finite open refinement $(v_i)_{i \in \iota}$ covering $s$
with $v_i \subseteq u_i$ for every $i \in \iota$. -/
theorem MetacompactSpace.precise_refinement_set [MetacompactSpace X] {s : Set X} (hs : IsClosed s)
    (u : ι → Set X) (uo : ∀ i, IsOpen (u i)) (us : s ⊆ ⋃ i, u i) :
    ∃ v : ι → Set X, (∀ i, IsOpen (v i)) ∧ s ⊆ ⋃ i, v i ∧ PointFinite v ∧ ∀ i, v i ⊆ u i := by
  have uc : (⋃ i, Option.elim' sᶜ u i) = univ := by
    apply Subset.antisymm (subset_univ _)
    rw [← compl_union_self s, iUnion_option]
    exact union_subset_union_right sᶜ us
  rcases MetacompactSpace.precise_refinement (Option.elim' sᶜ u)
      (Option.forall.mpr ⟨hs.isOpen_compl, uo⟩) uc with ⟨v, vo, vc, vf, vu⟩
  refine ⟨v ∘ some, fun i ↦ vo (some i), ?_, vf.comp_injective (Option.some_injective _),
    fun i ↦ vu (some i)⟩
  rw [iUnion_option, ← compl_subset_iff_union] at vc
  exact (subset_compl_comm.mp (vu none)).trans vc

/-- If $e : X \to Y$ is a closed embedding into a metacompact space $Y$, then $X$ is
metacompact. -/
theorem Topology.IsClosedEmbedding.metacompactSpace {Y : Type w} [TopologicalSpace Y]
    [MetacompactSpace Y] {e : X → Y}
    (he : IsClosedEmbedding e) : MetacompactSpace X where
  pointFinite_refinement α s ho hu := by
    choose U hUo hU using fun a ↦ he.isOpen_iff.mp (ho a)
    simp only [← hU] at hu ⊢
    have heU : range e ⊆ ⋃ a, U a := by
      rintro _ ⟨x, rfl⟩
      rcases iUnion_eq_univ_iff.mp hu x with ⟨a, ha⟩
      exact mem_iUnion.mpr ⟨a, ha⟩
    rcases MetacompactSpace.precise_refinement_set he.isClosed_range U hUo heU with
      ⟨V, hVo, heV, hVf, hVU⟩
    refine ⟨α, fun a ↦ e ⁻¹' V a, fun a ↦ (hVo a).preimage he.continuous, ?_,
      hVf.preimage e, fun a ↦ ⟨a, preimage_mono (hVU a)⟩⟩
    refine iUnion_eq_univ_iff.mpr fun x ↦ ?_
    rcases mem_iUnion.mp (heV (mem_range_self x)) with ⟨a, ha⟩
    exact ⟨a, ha⟩

/-- Every closed subset $s \subseteq X$ of a metacompact space $X$ is metacompact in the subspace
topology. -/
theorem IsClosed.metacompactSpace [MetacompactSpace X] {s : Set X} (hs : IsClosed s) :
    MetacompactSpace s :=
  hs.isClosedEmbedding_subtypeVal.metacompactSpace

/-- Metacompactness is invariant under homeomorphisms $X \simeq_t Y$. -/
theorem Homeomorph.metacompactSpace_iff {Y : Type w} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    MetacompactSpace X ↔ MetacompactSpace Y :=
  ⟨fun _ ↦ e.symm.isClosedEmbedding.metacompactSpace,
    fun _ ↦ e.isClosedEmbedding.metacompactSpace⟩

/-- An arbitrary indexed disjoint union $\bigsqcup_{a \in A} X_a$ of metacompact spaces is
metacompact. -/
instance instMetacompactSpaceSigma {A : Type u} {X : A → Type v} [∀ a, TopologicalSpace (X a)]
    [∀ a, MetacompactSpace (X a)] : MetacompactSpace (Σ a, X a) where
  pointFinite_refinement α s ho hu := by
    have hcov : ∀ a : A, (⋃ i : α, Sigma.mk a ⁻¹' s i) = univ := fun a ↦
      eq_univ_iff_forall.mpr fun x ↦ by
        rcases iUnion_eq_univ_iff.mp hu ⟨a, x⟩ with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨i, hi⟩
    choose V hVo hVc hVf hVs using fun a : A ↦
      MetacompactSpace.precise_refinement (fun i : α ↦ Sigma.mk a ⁻¹' s i)
        (fun i ↦ (ho i).preimage continuous_sigmaMk) (hcov a)
    refine ⟨A × α, fun p ↦ Sigma.mk p.1 '' V p.1 p.2,
      fun p ↦ IsOpenEmbedding.sigmaMk.isOpenMap _ (hVo p.1 p.2), ?_, ?_, ?_⟩
    · refine eq_univ_iff_forall.mpr fun ⟨a, x⟩ ↦ ?_
      rcases iUnion_eq_univ_iff.mp (hVc a) x with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨(a, i), ⟨x, hi, rfl⟩⟩
    · rintro ⟨a, x⟩
      refine ((hVf a x).image (Prod.mk a)).subset ?_
      rintro ⟨a', i⟩ ⟨y, hyV, heq⟩
      cases heq
      exact ⟨i, hyV, rfl⟩
    · rintro ⟨a, i⟩
      exact ⟨i, image_subset_iff.mpr (hVs a i)⟩

/-- The binary disjoint union $X \oplus Y$ of two metacompact spaces is metacompact. -/
instance instMetacompactSpaceSum {Y : Type w} [TopologicalSpace Y] [MetacompactSpace X]
    [MetacompactSpace Y] :
    MetacompactSpace (X ⊕ Y) where
  pointFinite_refinement α s ho hu := by
    have hcovL : (⋃ i : α, Sum.inl ⁻¹' s i) = univ :=
      eq_univ_iff_forall.mpr fun x ↦ by
        rcases iUnion_eq_univ_iff.mp hu (Sum.inl x) with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨i, hi⟩
    have hcovR : (⋃ i : α, Sum.inr ⁻¹' s i) = univ :=
      eq_univ_iff_forall.mpr fun y ↦ by
        rcases iUnion_eq_univ_iff.mp hu (Sum.inr y) with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨i, hi⟩
    rcases MetacompactSpace.precise_refinement (fun i : α ↦ Sum.inl ⁻¹' s i)
        (fun i ↦ (ho i).preimage continuous_inl) hcovL with ⟨VL, hVLo, hVLc, hVLf, hVLs⟩
    rcases MetacompactSpace.precise_refinement (fun i : α ↦ Sum.inr ⁻¹' s i)
        (fun i ↦ (ho i).preimage continuous_inr) hcovR with ⟨VR, hVRo, hVRc, hVRf, hVRs⟩
    let β := ULift.{max v w} α ⊕ ULift.{max v w} α
    let t : β → Set (X ⊕ Y) := Sum.elim
      (fun i ↦ Sum.inl '' VL i.down) (fun i ↦ Sum.inr '' VR i.down)
    refine ⟨β, t, ?_, ?_, ?_, ?_⟩
    · rintro (i | i)
      · exact IsOpenEmbedding.inl.isOpenMap _ (hVLo i.down)
      · exact IsOpenEmbedding.inr.isOpenMap _ (hVRo i.down)
    · refine eq_univ_iff_forall.mpr ?_
      rintro (x | y)
      · rcases iUnion_eq_univ_iff.mp hVLc x with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨Sum.inl (ULift.up i), ⟨x, hi, rfl⟩⟩
      · rcases iUnion_eq_univ_iff.mp hVRc y with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨Sum.inr (ULift.up i), ⟨y, hi, rfl⟩⟩
    · rintro (x | y)
      · refine ((hVLf x).image (Sum.inl ∘ ULift.up)).subset ?_
        rintro (i | i) hmem
        · rcases hmem with ⟨x', hx', hxeq⟩
          cases hxeq
          exact ⟨i.down, hx', rfl⟩
        · rcases hmem with ⟨y', -, hyeq⟩
          cases hyeq
      · refine ((hVRf y).image (Sum.inr ∘ ULift.up)).subset ?_
        rintro (i | i) hmem
        · rcases hmem with ⟨x', -, hxeq⟩
          cases hxeq
        · rcases hmem with ⟨y', hy', hyeq⟩
          cases hyeq
          exact ⟨i.down, hy', rfl⟩
    · rintro (i | i)
      · exact ⟨i.down, image_subset_iff.mpr (hVLs i.down)⟩
      · exact ⟨i.down, image_subset_iff.mpr (hVRs i.down)⟩

/-- The Cartesian product $X \times Y$ of a compact space $X$ and a metacompact space $Y$ is
metacompact. -/
instance (priority := 200) instMetacompactSpaceProdOfCompactSpaceLeft {Y : Type w}
    [TopologicalSpace Y] [CompactSpace X] [MetacompactSpace Y] : MetacompactSpace (X × Y) where
  pointFinite_refinement α s ho hu := by
    have hrect : ∀ (x : X) (y : Y), ∃ (a : α) (U : Set X) (V : Set Y),
        IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ×ˢ V ⊆ s a := fun x y ↦
      (iUnion_eq_univ_iff.mp hu (x, y)).imp fun a ha ↦ isOpen_prod_iff.mp (ho a) x y ha
    choose a U V hUo hVo hxU hyV hUV using hrect
    choose T hT using fun y ↦ CompactSpace.elim_nhds_subcover (U · y) fun x ↦
      (hUo x y).mem_nhds (hxU x y)
    let W : Y → Set Y := fun y ↦ ⋂ x ∈ T y, V x y
    have hWo : ∀ y, IsOpen (W y) := fun y ↦ isOpen_biInter_finset fun x _ ↦ hVo x y
    have hW : ∀ y, y ∈ W y := fun y ↦ mem_iInter₂.mpr fun x _ ↦ hyV x y
    rcases MetacompactSpace.precise_refinement W hWo (iUnion_eq_univ_iff.mpr fun y ↦ ⟨y, hW y⟩)
      with ⟨E, hEo, hE, hEf, hEW⟩
    refine ⟨Σ y : Y, T y, fun z ↦ U z.2.val z.1 ×ˢ E z.1, fun z ↦ (hUo _ _).prod (hEo _),
      iUnion_eq_univ_iff.mpr fun ⟨x, y⟩ ↦ ?_, fun ⟨x, y⟩ ↦ ?_, fun ⟨y, x, hx⟩ ↦ ?_⟩
    · rcases iUnion_eq_univ_iff.mp hE y with ⟨b, hb⟩
      rcases iUnion₂_eq_univ_iff.mp (hT b) x with ⟨x', hx', hxU'⟩
      exact ⟨⟨b, x', hx'⟩, hxU', hb⟩
    · refine ((hEf y).biUnion fun b _ ↦ finite_range (Sigma.mk b)).subset ?_
      rintro ⟨b, x', hx'⟩ ⟨-, hyE⟩
      exact mem_iUnion₂.mpr ⟨b, hyE, mem_range_self _⟩
    · refine ⟨a x y, (Set.prod_mono Subset.rfl ?_).trans (hUV x y)⟩
      exact (hEW y).trans (iInter₂_subset x hx)

/-- The Cartesian product $X \times Y$ of a metacompact space $X$ and a compact space $Y$ is
metacompact. -/
instance (priority := 200) instMetacompactSpaceProdOfCompactSpaceRight {Y : Type w}
    [TopologicalSpace Y] [MetacompactSpace X] [CompactSpace Y] : MetacompactSpace (X × Y) :=
  (Homeomorph.prodComm X Y).metacompactSpace_iff.mpr inferInstance

end Permanence

/-! ### The Arens--Dugundji compactness theorem -/

section ArensDugundji

variable {X : Type u} [TopologicalSpace X]

/-- **Arens--Dugundji theorem** (reverse direction): every countably compact metacompact
topological space is compact, with no separation axioms assumed on $X$. -/
theorem compactSpace_of_countablyCompactSpace_metacompactSpace [CountablyCompactSpace X]
    [MetacompactSpace X] : CompactSpace X := by
  refine isCompact_univ_iff.mp (isCompact_of_finite_subcover fun {ι} U hUo hUcov ↦ ?_)
  have hU_univ : ⋃ i, U i = univ := univ_subset_iff.mp hUcov
  rcases MetacompactSpace.pointFinite_refinement ι U hUo hU_univ with
    ⟨β, V, hVo, hVcov, hVpf, hVref⟩
  choose σ hσ using hVref
  rcases hVpf.exists_isIrreducibleCover hVcov with ⟨S, hS_irr⟩
  rcases isIrreducibleCover_iff_forall_exists_unique_mem.mp hS_irr with ⟨hScov, hSuniq⟩
  have hS_fin : S.Finite := by
    by_contra hS_inf
    have hS_infinite : S.Infinite := hS_inf
    let γ : ℕ ↪ S := hS_infinite.natEmbedding
    let R : Set β := range (Subtype.val ∘ γ)
    let W : ℕ → Set X := fun | 0 => ⋃ k ∈ S \ R, V k | n + 1 => V (γ n).val
    have hWo : ∀ m, IsOpen (W m) := by
      rintro (_ | n)
      · exact isOpen_biUnion fun k _ ↦ hVo k
      · exact hVo (γ n).val
    have hWcov : (univ : Set X) ⊆ ⋃ m, W m := by
      intro x _
      rcases mem_iUnion₂.mp (hScov ▸ mem_univ x) with ⟨k, hkS, hxk⟩
      by_cases hkR : k ∈ R
      · rcases hkR with ⟨n, rfl⟩
        exact mem_iUnion.mpr ⟨n + 1, hxk⟩
      · exact mem_iUnion.mpr ⟨0, mem_iUnion₂.mpr ⟨k, ⟨hkS, hkR⟩, hxk⟩⟩
    rcases CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover hWo hWcov with
      ⟨F, hFcov⟩
    let N : ℕ := F.sup id + 1
    rcases hSuniq (γ N).val (γ N).property with ⟨xN, -, hxN_uniq⟩
    rcases mem_iUnion₂.mp (hFcov (mem_univ xN)) with ⟨m, hmF, hxm⟩
    cases m with
    | zero =>
      rcases mem_iUnion₂.mp hxm with ⟨k, ⟨hkS, hkR⟩, hxk⟩
      have hk_ne : k ≠ (γ N).val := fun h ↦ hkR (h ▸ mem_range_self N)
      exact hxN_uniq k hkS hk_ne hxk
    | succ n =>
      have hn_lt : n < N := by
        have hle : n + 1 ≤ F.sup id := Finset.le_sup (f := id) hmF
        omega
      have hγ_ne : (γ n).val ≠ (γ N).val := fun h ↦ hn_lt.ne (γ.injective (Subtype.ext h))
      exact hxN_uniq (γ n).val (γ n).property hγ_ne hxm
  classical
  refine ⟨hS_fin.toFinset.image σ, fun x _ ↦ ?_⟩
  rcases mem_iUnion₂.mp (hScov ▸ mem_univ x) with ⟨b, hbS, hxb⟩
  exact mem_iUnion₂.mpr
    ⟨σ b, Finset.mem_image.mpr ⟨b, hS_fin.mem_toFinset.mpr hbS, rfl⟩, hσ b hxb⟩

/-- **Arens--Dugundji compactness theorem**: an arbitrary topological space $X$ (with no separation
axioms assumed) is compact if and only if $X$ is both countably compact and metacompact. -/
theorem compactSpace_iff_countablyCompactSpace_and_metacompactSpace :
    CompactSpace X ↔ CountablyCompactSpace X ∧ MetacompactSpace X :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ compactSpace_of_countablyCompactSpace_metacompactSpace⟩

/-- In a metacompact topological space, compactness is equivalent to countable compactness. -/
theorem compactSpace_iff_countablyCompactSpace_of_metacompactSpace [MetacompactSpace X] :
    CompactSpace X ↔ CountablyCompactSpace X :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ compactSpace_of_countablyCompactSpace_metacompactSpace⟩

/-- In a paracompact topological space, compactness is equivalent to countable compactness. -/
theorem compactSpace_iff_countablyCompactSpace_of_paracompactSpace [ParacompactSpace X] :
    CompactSpace X ↔ CountablyCompactSpace X :=
  compactSpace_iff_countablyCompactSpace_of_metacompactSpace

end ArensDugundji

/-! ### Strictness witnesses: Smirnov's $K$-topology and the first uncountable ordinal -/

namespace TopologicalSpace

section SmirnovKTopology

private lemma isClosed_realKSeq_union_zero :
    IsClosed (realKSeq ∪ ({0} : Set ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hxK, hx0⟩
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · refine ⟨Iio 0, ?_, isOpen_Iio, hx_neg⟩
    rintro y (hy : y < 0) (hr | rfl)
    · rcases mem_realKSeq.mp hr with ⟨n, rfl⟩
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    · linarith
  · rcases lt_or_ge 1 x with hx_gt1 | hx_le1
    · refine ⟨Ioi 1, ?_, isOpen_Ioi, hx_gt1⟩
      rintro y (hy : 1 < y) (hr | rfl)
      · rcases mem_realKSeq.mp hr with ⟨n, rfl⟩
        have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      · linarith
    · rcases exists_nat_gt x⁻¹ with ⟨m, hm⟩
      let S : Finset ℝ := (Finset.range m).image fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹
      have hxS : x ∉ (S : Set ℝ) := by
        simp only [S, Finset.coe_image, mem_image]
        rintro ⟨k, -, rfl⟩
        exact hxK (mem_realKSeq.mpr ⟨k, rfl⟩)
      let U : Set ℝ := Ioi (((m : ℝ) + 1)⁻¹) \ (S : Set ℝ)
      have hUo : IsOpen U := isOpen_Ioi.sdiff S.finite_toSet.isClosed
      have hxU : x ∈ U := by
        refine ⟨?_, hxS⟩
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        exact (inv_lt_comm₀ hx_pos hm1_pos).mp (hm.trans (by linarith))
      refine ⟨U, ?_, hUo, hxU⟩
      rintro y ⟨hy_gt : ((m : ℝ) + 1)⁻¹ < y, hy_notS⟩ (hr | rfl)
      · rcases mem_realKSeq.mp hr with ⟨n, rfl⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hnm : (n : ℝ) + 1 < (m : ℝ) + 1 := (inv_lt_inv₀ hm1_pos hn_pos).mp hy_gt
        have hnm_nat : n < m := by exact_mod_cast (by linarith : (n : ℝ) < (m : ℝ))
        exact hy_notS (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnm_nat, rfl⟩))
      · linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)]

private lemma paracompactSpace_realK_nonzero :
    ParacompactSpace ↥({WithTopology.toTopology realKTopology 0}ᶜ :
      Set (WithTopology ℝ realKTopology)) := by
  let e : ↥({WithTopology.toTopology realKTopology 0}ᶜ :
      Set (WithTopology ℝ realKTopology)) ≃ₜ ↥({(0 : ℝ)}ᶜ : Set ℝ) :=
    { toFun := fun z ↦ ⟨z.val.ofTopology, fun h0 ↦ z.property (by
        rw [mem_singleton_iff, ← z.val.toTopology_ofTopology, h0])⟩
      invFun := fun y ↦ ⟨WithTopology.toTopology realKTopology y.val, fun h0 ↦ y.property
        ((WithTopology.toTopology_inj realKTopology).mp h0)⟩
      left_inv := fun z ↦ Subtype.ext z.val.toTopology_ofTopology
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hcont : Continuous (WithTopology.ofTopology (t := realKTopology)) := by
          rw [continuous_def]
          intro U hUo
          rw [WithTopology.isOpen_iff, isOpen_realKTopology_iff]
          exact ⟨U, ∅, hUo, isOpen_empty, by ext; simp⟩
        exact hcont.comp continuous_subtypeVal
      continuous_invFun := by
        rw [continuous_def]
        intro O hOo
        rcases isOpen_induced_iff.mp hOo with ⟨W, hWo, rfl⟩
        rw [WithTopology.isOpen_iff, isOpen_realKTopology_iff] at hWo
        rcases hWo with ⟨U, V, hUo, hVo, hWeq⟩
        have hopen_eucl : IsOpen (U ∪ (V \ (realKSeq ∪ {0}))) :=
          hUo.union (hVo.sdiff isClosed_realKSeq_union_zero)
        convert hopen_eucl.preimage (continuous_subtypeVal :
          Continuous (Subtype.val : ↥({(0 : ℝ)}ᶜ : Set ℝ) → ℝ)) using 1
        ext ⟨y, hy⟩
        have hy0 : y ≠ 0 := hy
        change y ∈ WithTopology.toTopology realKTopology ⁻¹' W ↔
          y ∈ U ∪ (V \ (realKSeq ∪ {0}))
        rw [hWeq]
        simp [hy0] }
  exact e.paracompactSpace_iff.mpr inferInstance

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is second-countable. -/
theorem secondCountableTopology_realK :
    SecondCountableTopology (WithTopology ℝ realKTopology) := by
  let B₀ : Set (Set ℝ) := countableBasis ℝ
  have hB₀_cnt : B₀.Countable := countable_countableBasis ℝ
  have hB₀_bas : IsTopologicalBasis B₀ := isBasis_countableBasis ℝ
  let B₁ : Set (Set (WithTopology ℝ realKTopology)) :=
    (fun s ↦ WithTopology.ofTopology ⁻¹' s) '' B₀ ∪
      (fun s ↦ WithTopology.ofTopology ⁻¹' (s \ realKSeq)) '' B₀
  have hB₁_cnt : B₁.Countable := (hB₀_cnt.image _).union (hB₀_cnt.image _)
  have hB₁_bas : IsTopologicalBasis B₁ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro W (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · rw [WithTopology.isOpen_iff, isOpen_realKTopology_iff]
        exact ⟨s, ∅, hB₀_bas.isOpen hs, isOpen_empty, by ext; simp⟩
      · rw [WithTopology.isOpen_iff, isOpen_realKTopology_iff]
        exact ⟨∅, s, isOpen_empty, hB₀_bas.isOpen hs, by ext; simp⟩
    · intro x W hxW hWo
      rw [WithTopology.isOpen_iff, isOpen_realKTopology_iff] at hWo
      rcases hWo with ⟨U, V, hUo, hVo, hWeq⟩
      have hx_pre : x.ofTopology ∈ U ∪ (V \ realKSeq) := hWeq ▸ hxW
      rcases hx_pre with hxU | ⟨hxV, hxk⟩
      · rcases hB₀_bas.exists_subset_of_mem_open hxU hUo with ⟨b, hbB, hxb, hbU⟩
        refine ⟨WithTopology.ofTopology ⁻¹' b, Or.inl ⟨b, hbB, rfl⟩, hxb, fun y hy ↦ ?_⟩
        change y.ofTopology ∈ WithTopology.toTopology realKTopology ⁻¹' W
        rw [hWeq]
        exact Or.inl (hbU hy)
      · rcases hB₀_bas.exists_subset_of_mem_open hxV hVo with ⟨b, hbB, hxb, hbV⟩
        refine ⟨WithTopology.ofTopology ⁻¹' (b \ realKSeq), Or.inr ⟨b, hbB, rfl⟩, ⟨hxb, hxk⟩,
          fun y hy ↦ ?_⟩
        change y.ofTopology ∈ WithTopology.toTopology realKTopology ⁻¹' W
        rw [hWeq]
        exact Or.inr ⟨hbV hy.1, hy.2⟩
  exact hB₁_bas.secondCountableTopology hB₁_cnt

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is metacompact. -/
theorem metacompactSpace_realK :
    MetacompactSpace (WithTopology ℝ realKTopology) where
  pointFinite_refinement α s ho hu := by
    let z₀ : WithTopology ℝ realKTopology := WithTopology.toTopology realKTopology 0
    have : T2Space (WithTopology ℝ realKTopology) := t2Space_realK
    let Yset : Set (WithTopology ℝ realKTopology) := {z₀}ᶜ
    have hY_open : IsOpen Yset := isClosed_singleton.isOpen_compl
    have : ParacompactSpace ↥Yset := paracompactSpace_realK_nonzero
    rcases iUnion_eq_univ_iff.mp hu z₀ with ⟨a₀, hz₀⟩
    have hcovY : (⋃ a : α, (Subtype.val : ↥Yset → _) ⁻¹' s a) = univ :=
      eq_univ_iff_forall.mpr fun y ↦ by
        rcases iUnion_eq_univ_iff.mp hu y.val with ⟨a, ha⟩
        exact mem_iUnion.mpr ⟨a, ha⟩
    rcases ParacompactSpace.locallyFinite_refinement α
        (fun a ↦ (Subtype.val : ↥Yset → _) ⁻¹' s a)
        (fun a ↦ (ho a).preimage continuous_subtypeVal) hcovY with
      ⟨β, W, hWo, hWc, hWlf, hWs⟩
    refine ⟨Option β, Option.elim' (s a₀) (fun b ↦ Subtype.val '' W b), ?_, ?_, ?_, ?_⟩
    · exact Option.forall.mpr ⟨ho a₀, fun b ↦ hY_open.isOpenMap_subtypeVal _ (hWo b)⟩
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      by_cases hxz₀ : x = z₀
      · subst hxz₀
        exact mem_iUnion.mpr ⟨none, hz₀⟩
      · rcases iUnion_eq_univ_iff.mp hWc ⟨x, hxz₀⟩ with ⟨b, hb⟩
        exact mem_iUnion.mpr ⟨some b, ⟨⟨x, hxz₀⟩, hb, rfl⟩⟩
    · intro x
      by_cases hxz₀ : x = z₀
      · subst hxz₀
        refine (finite_singleton (none : Option β)).subset ?_
        rintro (_ | b) hxmem
        · rfl
        · rcases hxmem with ⟨y, -, hyeq⟩
          exact False.elim (y.property hyeq)
      · refine ((finite_singleton (none : Option β)).union
          ((hWlf.pointFinite ⟨x, hxz₀⟩).image some)).subset ?_
        rintro (_ | b) hxmem
        · exact Or.inl rfl
        · rcases hxmem with ⟨y, hyW, hyeq⟩
          have hy_eq : y = ⟨x, hxz₀⟩ := Subtype.ext hyeq
          exact Or.inr ⟨b, hy_eq ▸ hyW, rfl⟩
    · exact Option.forall.mpr ⟨⟨a₀, Subset.rfl⟩, fun b ↦
        let ⟨a, ha⟩ := hWs b; ⟨a, image_subset_iff.mpr ha⟩⟩

/-- The real line endowed with Smirnov's $K$-topology `realKTopology` is not paracompact, showing
that metacompactness does not imply paracompactness even among second-countable Hausdorff
spaces. -/
theorem not_paracompactSpace_realK :
    ¬ ParacompactSpace (WithTopology ℝ realKTopology) := by
  intro hP
  have := hP
  have : T2Space (WithTopology ℝ realKTopology) := t2Space_realK
  exact not_regularSpace_realK inferInstance

end SmirnovKTopology

section FirstUncountableOrdinal

/-- The initial segment $\Omega_0 := \{\alpha \in \mathrm{Ordinal}_0 \mid \alpha < \omega_1\}$ of
all countable ordinals, equipped with its subtype (equivalently order) topology. -/
abbrev FirstUncountableOrdinal : Type 1 :=
  ↥(Set.Iio ((Cardinal.aleph 1 : Cardinal.{0}).ord))

private lemma zero_lt_aleph_one_ord :
    (0 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.ord_aleph]
  exact Ordinal.omega_pos 1

private lemma one_lt_aleph_one_ord :
    (1 : Ordinal.{0}) < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_one]
  exact (Cardinal.natCast_lt_aleph0 (n := 1)).trans (by simp)

/-- The space `FirstUncountableOrdinal` of countable ordinals is nontrivial ($0 \neq 1$). -/
instance instNontrivialFirstUncountableOrdinal : Nontrivial FirstUncountableOrdinal :=
  ⟨⟨0, zero_lt_aleph_one_ord⟩, ⟨1, one_lt_aleph_one_ord⟩, fun h ↦
    zero_ne_one (congrArg Subtype.val h)⟩

/-- The subtype topology on `FirstUncountableOrdinal` coincides with its intrinsic order
topology. -/
instance instOrderTopologyFirstUncountableOrdinal : OrderTopology FirstUncountableOrdinal :=
  inferInstance

/-- The space `FirstUncountableOrdinal` is completely normal Hausdorff ($T_5$). -/
theorem t5Space_firstUncountableOrdinal : T5Space FirstUncountableOrdinal :=
  inferInstance

/-- The space `FirstUncountableOrdinal` is normal Hausdorff ($T_4$). -/
theorem t4Space_firstUncountableOrdinal : T4Space FirstUncountableOrdinal :=
  inferInstance

/-- The space `FirstUncountableOrdinal` is normal. -/
theorem normalSpace_firstUncountableOrdinal : NormalSpace FirstUncountableOrdinal :=
  inferInstance

/-- The space `FirstUncountableOrdinal` is Hausdorff ($T_2$). -/
theorem t2Space_firstUncountableOrdinal : T2Space FirstUncountableOrdinal :=
  inferInstance

/-- The space `FirstUncountableOrdinal` is locally compact. -/
theorem locallyCompactSpace_firstUncountableOrdinal :
    LocallyCompactSpace FirstUncountableOrdinal := by
  have : WeaklyLocallyCompactSpace Ordinal.{0} := by
    refine ⟨fun a ↦ ⟨Set.Icc 0 (Order.succ a), isCompact_Icc, ?_⟩⟩
    exact mem_of_superset (isOpen_Iio.mem_nhds (Order.lt_succ a))
      fun x hx ↦ ⟨zero_le, le_of_lt hx⟩
  exact isOpen_Iio.locallyCompactSpace

private lemma countable_Icc_of_lt_aleph_one_ord (b : Ordinal.{0})
    (hb : b < (Cardinal.aleph 1 : Cardinal.{0}).ord) :
    Countable ↥(Set.Icc (0 : Ordinal.{0}) b) := by
  have hsucc : Order.succ b < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hb
  have hcard : (Order.succ b).card ≤ Cardinal.aleph0 := by
    have hlt : (Order.succ b).card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hsucc
    rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
  have hmk : Cardinal.mk ↥(Set.Iio (Order.succ b)) ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_le]
    exact hcard
  have hsub : Set.Icc (0 : Ordinal.{0}) b ⊆ Set.Iio (Order.succ b) :=
    fun _ hx ↦ Order.lt_succ_of_le hx.2
  refine Cardinal.mk_le_aleph0_iff.mp ?_
  calc Cardinal.mk ↥(Set.Icc (0 : Ordinal.{0}) b)
      ≤ Cardinal.mk ↥(Set.Iio (Order.succ b)) := Cardinal.mk_le_mk_of_subset hsub
    _ ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := hmk
    _ = Cardinal.aleph0 := Cardinal.lift_aleph0

/-- The space `FirstUncountableOrdinal` is sequentially compact. -/
theorem seqCompactSpace_firstUncountableOrdinal :
    SeqCompactSpace FirstUncountableOrdinal := by
  rw [← isSeqCompact_univ_iff, Subtype.isSeqCompact_iff, image_univ, Subtype.range_coe]
  intro u hu
  let b : Ordinal.{0} := ⨆ n, u n
  have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    refine Ordinal.iSup_lt_omega_one fun n ↦ ?_
    rw [← Cardinal.ord_aleph]
    exact hu n
  have : Countable ↥(Set.Icc (0 : Ordinal.{0}) b) :=
    countable_Icc_of_lt_aleph_one_ord b hb_lt
  have : CompactSpace ↥(Set.Icc (0 : Ordinal.{0}) b) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hseq : IsSeqCompact (Set.Icc (0 : Ordinal.{0}) b) :=
    isSeqCompact_iff_seqCompactSpace.mpr inferInstance
  have hmem : ∀ n, u n ∈ Set.Icc (0 : Ordinal.{0}) b :=
    fun n ↦ ⟨zero_le, le_ciSup Ordinal.bddAbove_of_small n⟩
  rcases hseq hmem with ⟨x, hx, φ, hφ, hlim⟩
  exact ⟨x, lt_of_le_of_lt hx.2 hb_lt, φ, hφ, hlim⟩

/-- The space `FirstUncountableOrdinal` is countably compact. -/
theorem countablyCompactSpace_firstUncountableOrdinal :
    CountablyCompactSpace FirstUncountableOrdinal :=
  have := seqCompactSpace_firstUncountableOrdinal; inferInstance

/-- The space `FirstUncountableOrdinal` is not Lindelöf. -/
theorem not_lindelofSpace_firstUncountableOrdinal :
    ¬ LindelofSpace FirstUncountableOrdinal := by
  intro hL
  let U : FirstUncountableOrdinal → Set FirstUncountableOrdinal := Set.Iio
  have hUo : ∀ a, IsOpen (U a) := fun _ ↦ isOpen_Iio
  have hcov : (Set.univ : Set FirstUncountableOrdinal) ⊆ ⋃ a, U a := by
    rintro ⟨x, hx⟩ -
    have hsucc : Order.succ x < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
      (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hx
    exact mem_iUnion.mpr ⟨⟨Order.succ x, hsucc⟩, Order.lt_succ x⟩
  rcases hL.isLindelof_univ.elim_countable_subcover U hUo hcov with ⟨r, hrc, hr_cov⟩
  have : Countable r := hrc.to_subtype
  let b : Ordinal.{0} := ⨆ i : r, (i.val : Ordinal.{0})
  have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    refine Ordinal.iSup_lt_omega_one fun i ↦ ?_
    rw [← Cardinal.ord_aleph]
    exact i.val.property
  rcases mem_iUnion₂.mp (hr_cov (mem_univ (⟨b, hb_lt⟩ : FirstUncountableOrdinal))) with
    ⟨a, har, hba⟩
  have hle : (a : Ordinal.{0}) ≤ b :=
    le_ciSup Ordinal.bddAbove_of_small (⟨a, har⟩ : r)
  exact not_lt_of_ge hle hba

/-- The space `FirstUncountableOrdinal` is not compact. -/
theorem not_compactSpace_firstUncountableOrdinal :
    ¬ CompactSpace FirstUncountableOrdinal :=
  fun h ↦ not_lindelofSpace_firstUncountableOrdinal (have := h; inferInstance)

/-- The space `FirstUncountableOrdinal` is not $\sigma$-compact. -/
theorem not_sigmaCompactSpace_firstUncountableOrdinal :
    ¬ SigmaCompactSpace FirstUncountableOrdinal :=
  fun h ↦ not_lindelofSpace_firstUncountableOrdinal (have := h; inferInstance)

/-- The space `FirstUncountableOrdinal` is not hemicompact. -/
theorem not_hemicompactSpace_firstUncountableOrdinal :
    ¬ HemicompactSpace FirstUncountableOrdinal :=
  fun h ↦ not_sigmaCompactSpace_firstUncountableOrdinal h.toSigmaCompactSpace

/-- The space `FirstUncountableOrdinal` is not metacompact. -/
theorem not_metacompactSpace_firstUncountableOrdinal :
    ¬ MetacompactSpace FirstUncountableOrdinal := by
  intro hM
  have := hM
  have := countablyCompactSpace_firstUncountableOrdinal
  exact not_compactSpace_firstUncountableOrdinal
    compactSpace_of_countablyCompactSpace_metacompactSpace

/-- The space `FirstUncountableOrdinal` is not paracompact. -/
theorem not_paracompactSpace_firstUncountableOrdinal :
    ¬ ParacompactSpace FirstUncountableOrdinal :=
  fun h ↦ not_metacompactSpace_firstUncountableOrdinal (have := h; inferInstance)

end FirstUncountableOrdinal

end TopologicalSpace

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

private def expandingIntervalCoverReal (n : ℕ) : Set ℝ :=
  Ioo (-(n : ℝ) - 1) ((n : ℝ) + 1)

private lemma nontrivial_expandingIntervalCoverReal (n : ℕ) :
    (expandingIntervalCoverReal n).Nontrivial := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨-(1 / 2 : ℝ), ⟨by linarith, by linarith⟩, 1 / 2, ⟨by linarith, by linarith⟩, by norm_num⟩

private lemma iUnion_expandingIntervalCoverReal : (⋃ n, expandingIntervalCoverReal n) = univ :=
  eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr <| by
    rcases exists_nat_gt |x| with ⟨n, hn⟩
    rcases abs_lt.mp (hn.trans (lt_add_one (n : ℝ))) with ⟨h1, h2⟩
    exact ⟨n, by linarith, h2⟩

private lemma not_isIrreducibleCover_expandingIntervalCoverReal (t : Set ℕ) :
    ¬ IsIrreducibleCover expandingIntervalCoverReal t := fun ht ↦ by
  rcases isIrreducibleCover_iff_forall_exists_unique_mem.mp ht with ⟨htcov, htuniq⟩
  rcases mem_iUnion₂.mp (htcov ▸ mem_univ (0 : ℝ)) with ⟨i, hit, -⟩
  rcases mem_iUnion₂.mp (htcov ▸ mem_univ ((i : ℝ) + 1)) with ⟨j, hjt, hjmem⟩
  have hij : (i : ℝ) < (j : ℝ) := by linarith [hjmem.2]
  rcases htuniq i hit with ⟨x, hxi, hxuniq⟩
  exact hxuniq j hjt (fun h ↦ hij.ne' (congrArg Nat.cast h))
    ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- There exists a family of nontrivial open intervals in $\mathbb{R}$ indexed by $\mathbb{N}$ that
is point-finite. -/
theorem exists_nontrivial_pointFinite :
    ∃ f : ℕ → Set ℝ, (∀ n, IsOpen (f n)) ∧ (∀ n, (f n).Nontrivial) ∧ PointFinite f := by
  refine ⟨fun n ↦ Ioo (n : ℝ) ((n : ℝ) + 1), fun _ ↦ isOpen_Ioo, fun n ↦
    ⟨(n : ℝ) + 1 / 3, ⟨by linarith, by linarith⟩, (n : ℝ) + 2 / 3, ⟨by linarith, by linarith⟩,
      by linarith⟩, fun x ↦ Set.Subsingleton.finite fun n hn m hm ↦ ?_⟩
  have hnm : n < m + 1 := by exact_mod_cast hn.1.trans hm.2
  have hmn : m < n + 1 := by exact_mod_cast hm.1.trans hn.2
  omega

/-- There exists an open cover of $\mathbb{R}$ by nontrivial open sets indexed by $\mathbb{N}$ that
is not point-finite. -/
theorem exists_nontrivial_not_pointFinite :
    ∃ f : ℕ → Set ℝ,
      (∀ n, IsOpen (f n)) ∧ (∀ n, (f n).Nontrivial) ∧ (⋃ n, f n = univ) ∧ ¬ PointFinite f :=
  ⟨expandingIntervalCoverReal, fun _ ↦ isOpen_Ioo, nontrivial_expandingIntervalCoverReal,
    iUnion_expandingIntervalCoverReal, fun hpf ↦ infinite_univ <|
      (eq_univ_iff_forall.mpr fun n ↦
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith [Nat.cast_nonneg (α := ℝ) n]⟩ :
          {n : ℕ | (0 : ℝ) ∈ expandingIntervalCoverReal n} = univ) ▸ hpf 0⟩

/-- There exists a point-finite open cover of $\mathbb{R}$ by nontrivial open intervals indexed by
$\mathbb{Z}$ whose full index set forms a nontrivial irreducible subcover. -/
theorem exists_nontrivial_isIrreducibleCover :
    ∃ (U : ℤ → Set ℝ) (s : Set ℤ),
      s.Nontrivial ∧ (∀ z, IsOpen (U z)) ∧ (∀ z, (U z).Nontrivial) ∧ PointFinite U ∧
        IsIrreducibleCover U s := by
  refine ⟨fun z ↦ Ioo ((z : ℝ) - 1) ((z : ℝ) + 1), univ, nontrivial_univ, fun _ ↦ isOpen_Ioo,
    fun z ↦ ⟨z, ⟨by linarith, by linarith⟩, (z : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩,
      by linarith⟩, fun x ↦ ({⌊x⌋, ⌊x⌋ + 1} : Set ℤ).toFinite.subset fun z hz ↦ ?_,
    isIrreducibleCover_iff_forall_exists_unique_mem.mpr ⟨eq_univ_iff_forall.mpr fun x ↦
      mem_iUnion₂.mpr ⟨⌊x⌋, trivial, by linarith [Int.floor_le x], Int.lt_floor_add_one x⟩,
      fun z _ ↦ ⟨z, ⟨by linarith, by linarith⟩, fun w _ hwz hz_mem ↦ hwz ?_⟩⟩⟩
  · have h1 : z - 1 < ⌊x⌋ + 1 := by exact_mod_cast hz.1.trans (Int.lt_floor_add_one x)
    have h2 : ⌊x⌋ < z + 1 := by exact_mod_cast (Int.floor_le x).trans_lt hz.2
    simp only [mem_insert_iff, mem_singleton_iff]; omega
  · have h1 : w - 1 < z := by exact_mod_cast hz_mem.1
    have h2 : z < w + 1 := by exact_mod_cast hz_mem.2
    omega

/-- There exists an open cover of $\mathbb{R}$ by nontrivial open sets indexed by $\mathbb{N}$ and
a nontrivial covering index set $s \subseteq \mathbb{N}$ that is not an irreducible subcover
(indeed, the cover admits no irreducible subcover at all). -/
theorem exists_nontrivial_not_isIrreducibleCover :
    ∃ (U : ℕ → Set ℝ) (s : Set ℕ),
      s.Nontrivial ∧ (∀ n, IsOpen (U n)) ∧ (∀ n, (U n).Nontrivial) ∧ (⋃ i ∈ s, U i = univ) ∧
        ¬ IsIrreducibleCover U s ∧ ∀ t : Set ℕ, ¬ IsIrreducibleCover U t :=
  ⟨expandingIntervalCoverReal, univ, nontrivial_univ, fun _ ↦ isOpen_Ioo,
    nontrivial_expandingIntervalCoverReal, by simpa using iUnion_expandingIntervalCoverReal,
    not_isIrreducibleCover_expandingIntervalCoverReal univ,
    not_isIrreducibleCover_expandingIntervalCoverReal⟩

/-- There exists a nontrivial Hausdorff, second-countable, metacompact topological space that is
not paracompact, witnessed by Smirnov's $K$-topology on $\mathbb{R}$. -/
theorem exists_nontrivial_metacompactSpace_not_paracompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @T2Space X t ∧ @SecondCountableTopology X t ∧
        @MetacompactSpace X t ∧ ¬ @ParacompactSpace X t :=
  ⟨WithTopology ℝ TopologicalSpace.realKTopology, inferInstance, inferInstance,
    TopologicalSpace.t2Space_realK, TopologicalSpace.secondCountableTopology_realK,
    TopologicalSpace.metacompactSpace_realK, TopologicalSpace.not_paracompactSpace_realK⟩

/-- There exists a nontrivial completely normal Hausdorff ($T_5$), locally compact, sequentially
compact, and countably compact topological space that is neither Lindelöf, hemicompact, nor
metacompact, witnessed by `TopologicalSpace.FirstUncountableOrdinal`. -/
theorem exists_nontrivial_countablyCompactSpace_not_metacompactSpace :
    ∃ (X : Type 1) (t : TopologicalSpace X),
      Nontrivial X ∧ @T5Space X t ∧ @LocallyCompactSpace X t ∧ @SeqCompactSpace X t ∧
        @CountablyCompactSpace X t ∧ ¬ @LindelofSpace X t ∧ ¬ @HemicompactSpace X t ∧
        ¬ @MetacompactSpace X t :=
  ⟨TopologicalSpace.FirstUncountableOrdinal, inferInstance, inferInstance,
    TopologicalSpace.t5Space_firstUncountableOrdinal,
    TopologicalSpace.locallyCompactSpace_firstUncountableOrdinal,
    TopologicalSpace.seqCompactSpace_firstUncountableOrdinal,
    TopologicalSpace.countablyCompactSpace_firstUncountableOrdinal,
    TopologicalSpace.not_lindelofSpace_firstUncountableOrdinal,
    TopologicalSpace.not_hemicompactSpace_firstUncountableOrdinal,
    TopologicalSpace.not_metacompactSpace_firstUncountableOrdinal⟩

end Witnesses

end
