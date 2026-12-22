module

public import PaperLib.GroupTheory.Growth.QuasiIsometry
public import TauCeti.GroupTheory.LocallyFinite

import TauCeti.GroupTheory.Amenable.DirectedUnion

/-!
# FC Groups, Locally Subexponential Word Growth, and Amenability

Finite-conjugacy-class groups (`Group.IsFCGroup`), locally subexponential word growth
(`Group.HasLocallySubexponentialGrowth`), the finite normal radical (`Group.finiteNormalRadical`),
amenability of groups of locally subexponential growth, and `[Nontrivial]` positive and separation
witnesses.

Every finitely generated FC group has a finite-index center
(`Group.IsFCGroup.hasFiniteIndex_center_of_fg`) and therefore has polynomial and subexponential
word growth (`Group.IsFCGroup.hasPolynomialGrowth_of_fg`,
`Group.IsFCGroup.hasSubexponentialGrowth_of_fg`). Passing to finitely generated subgroups yields
locally subexponential word growth (`Group.HasLocallySubexponentialGrowth`) for all FC groups,
locally finite groups (`TauCeti.Group.IsLocallyFinite`), and directed unions thereof. By the
Adel'son-Vel'skii--Shreider theorem (`Group.HasSubexponentialGrowth.amenable`) and directed-union
amenability (`TauCeti.Amenable.of_forall_fg`), every group of locally subexponential growth is
amenable in every topological group topology.

## Main declarations

* `Group.IsFCGroup`, `Group.isFCGroup_def`, `Group.isFCGroup_iff`,
  `Group.isFCGroup_iff_finite_index_centralizer`, `Group.IsFCGroup.exists_conjInvariant_finset`,
  `Group.instIsFCGroupOfCommGroup`, `Group.instIsFCGroupOfFinite`, `Group.IsFCGroup.subgroup`,
  `Group.IsFCGroup.of_surjective`, `Group.instIsFCGroupQuotient`, `Group.isFCGroup_congr`,
  `Group.IsFCGroup.hasFiniteIndex_center_of_fg`, `Group.HasSubexponentialGrowth.of_finiteIndex`,
  `Group.HasPolynomialGrowth.of_finiteIndex`, `Group.IsFCGroup.hasPolynomialGrowth_of_fg`,
  `Group.IsFCGroup.hasSubexponentialGrowth_of_fg`.
* `Group.HasLocallySubexponentialGrowth`, `Group.hasLocallySubexponentialGrowth_def`,
  `Group.hasLocallySubexponentialGrowth_iff`, `Group.hasLocallySubexponentialGrowth_congr`,
  `Group.hasLocallySubexponentialGrowth_iff_hasSubexponentialGrowth_of_fg`,
  `Group.instHasLocallySubexponentialGrowthOfHasSubexponentialGrowth`,
  `Group.instHasLocallySubexponentialGrowthOfIsFCGroup`,
  `Group.hasLocallySubexponentialGrowth_of_locallyFinite`,
  `Group.HasLocallySubexponentialGrowth.subgroup`,
  `Group.HasLocallySubexponentialGrowth.of_surjective`,
  `Group.HasLocallySubexponentialGrowth.of_directed_of_iSup_eq_top`,
  `Group.HasLocallySubexponentialGrowth.amenable`.
* `Group.finiteNormalRadical`, `Group.finiteNormalRadical_def`, `Group.le_finiteNormalRadical`,
  `Group.mem_finiteNormalRadical_iff`, `Group.instNormalFiniteNormalRadical`,
  `Group.finite_of_fg_finiteNormalRadical`, `Group.instIsLocallyFiniteFiniteNormalRadical`,
  `Group.instHasLocallySubexponentialGrowthFiniteNormalRadical`,
  `Group.infinite_finiteNormalRadical`.
* `Group.isFCGroup_multiplicative_int`, `Group.hasLocallySubexponentialGrowth_multiplicative_int`,
  `Group.isFCGroup_multiplicative_zmod_two`,
  `Group.hasLocallySubexponentialGrowth_multiplicative_zmod_two`,
  `Group.not_hasLocallySubexponentialGrowth_baumslagSolitarTwo`,
  `Group.not_isFCGroup_baumslagSolitarTwo`,
  `Group.not_hasLocallySubexponentialGrowth_freeGroup_two`,
  `Group.not_isFCGroup_freeGroup_two`, `Group.exists_nontrivial_isFCGroup`,
  `Group.exists_nontrivial_not_isFCGroup`,
  `Group.exists_nontrivial_hasLocallySubexponentialGrowth`,
  `Group.exists_nontrivial_not_hasLocallySubexponentialGrowth`.

## References

* Petr Naryshkin, *URP, comparison, mean dimension, and sharp shift embeddability*,
  arXiv:2410.01757 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Group

/-! ### 1. FC Groups (Finite Conjugacy Classes) -/

section FCGroup

/-- A group `G` is an **FC group** (finite conjugacy classes) if the conjugacy class
`(ConjClasses.mk g).carrier` of every element `g : G` is finite. -/
class IsFCGroup (G : Type*) [Group G] : Prop where
  /-- Every conjugacy class in `G` is finite. -/
  finite_conjClass : ∀ g : G, (ConjClasses.mk g).carrier.Finite

/-- Definitional characterization of `Group.IsFCGroup`. -/
theorem isFCGroup_def (G : Type*) [Group G] :
    IsFCGroup G ↔ ∀ g : G, (ConjClasses.mk g).carrier.Finite :=
  ⟨fun h ↦ h.finite_conjClass, fun h ↦ ⟨h⟩⟩

/-- `Group.IsFCGroup` holds if and only if every conjugacy class is finite. -/
@[simp, grind =] theorem isFCGroup_iff {G : Type*} [Group G] :
    IsFCGroup G ↔ ∀ g : G, (ConjClasses.mk g).carrier.Finite :=
  isFCGroup_def G

/-- A group `G` is an FC group if and only if the centralizer `Subgroup.centralizer {g}` of every
element `g : G` has finite index in `G`. -/
theorem isFCGroup_iff_finite_index_centralizer {G : Type*} [Group G] :
    IsFCGroup G ↔ ∀ g : G, (Subgroup.centralizer {g}).FiniteIndex := by
  rw [isFCGroup_iff]
  refine forall_congr' fun g ↦ ?_
  have hcarr : (ConjClasses.mk g).carrier = conjugatesOf g := by
    ext x
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
    rfl
  rw [hcarr, Subgroup.finiteIndex_iff, Subgroup.index_centralizer_eq_ncard]
  exact ⟨fun hfin ↦ ((Set.ncard_pos hfin).mpr ⟨g, mem_conjugatesOf_self⟩).ne',
    fun hne ↦ Set.finite_of_ncard_ne_zero hne⟩

/-- Every finite subset `F : Finset G` of an FC group `G` is contained in a finite
conjugation-invariant subset `L : Finset G`. -/
theorem IsFCGroup.exists_conjInvariant_finset {G : Type*} [Group G] [hFC : IsFCGroup G]
    (F : Finset G) :
    ∃ L : Finset G, F ⊆ L ∧ ∀ g : G, ∀ x ∈ L, g * x * g⁻¹ ∈ L := by
  classical
  let S : Set G := ⋃ x ∈ (F : Set G), (ConjClasses.mk x).carrier
  have hSfin : S.Finite := F.finite_toSet.biUnion fun x _ ↦ hFC.finite_conjClass x
  refine ⟨hSfin.toFinset, fun x hx ↦ hSfin.mem_toFinset.mpr ?_, fun g y hy ↦ ?_⟩
  · exact Set.mem_biUnion (Finset.mem_coe.mpr hx) ConjClasses.mem_carrier_mk
  · obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hSfin.mem_toFinset.mp hy)
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hyx
    have hconj : IsConj (g * y * g⁻¹) x :=
      (isConj_iff.mpr ⟨g, rfl⟩).symm.trans hyx
    refine hSfin.mem_toFinset.mpr (Set.mem_biUnion hxF ?_)
    rwa [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]

/-- Every commutative group is an FC group. -/
instance (priority := 100) instIsFCGroupOfCommGroup {G : Type*} [CommGroup G] : IsFCGroup G :=
  ⟨fun g ↦ (Set.finite_singleton g).subset fun x hx ↦ by
    rwa [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq] at hx⟩

/-- Every finite group is an FC group. -/
instance (priority := 100) instIsFCGroupOfFinite {G : Type*} [Group G] [Finite G] : IsFCGroup G :=
  ⟨fun _ ↦ Set.toFinite _⟩

/-- Every subgroup of an FC group is an FC group. -/
theorem IsFCGroup.subgroup {G : Type*} [Group G] [hFC : IsFCGroup G] (H : Subgroup G) :
    IsFCGroup H := by
  refine ⟨fun h ↦ ?_⟩
  refine ((hFC.finite_conjClass (h : G)).subset fun x hx ↦ ?_).of_finite_image
    H.subtype_injective.injOn
  obtain ⟨y, hy, rfl⟩ := hx
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hy ⊢
  exact H.subtype.map_isConj hy

/-- Surjective homomorphic images of FC groups are FC groups. -/
theorem IsFCGroup.of_surjective {G Q : Type*} [Group G] [Group Q] [hFC : IsFCGroup G]
    (f : G →* Q) (hf : Function.Surjective f) : IsFCGroup Q := by
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hf q
  refine (hFC.finite_conjClass g).image f |>.subset fun y hy ↦ ?_
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_comm, isConj_iff] at hy
  obtain ⟨k, rfl⟩ := hy
  obtain ⟨x, rfl⟩ := hf k
  refine ⟨x * g * x⁻¹, ?_, by simp⟩
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_comm, isConj_iff]
  exact ⟨x, rfl⟩

/-- Quotients of FC groups by normal subgroups are FC groups. -/
instance instIsFCGroupQuotient {G : Type*} [Group G] [IsFCGroup G] (N : Subgroup G)
    [N.Normal] : IsFCGroup (G ⧸ N) :=
  IsFCGroup.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Being an FC group is invariant under multiplicative group isomorphism. -/
theorem isFCGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsFCGroup G ↔ IsFCGroup H :=
  ⟨fun _ ↦ IsFCGroup.of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ IsFCGroup.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- **Dietzmann-style centralizer bound**: every finitely generated FC group has a finite-index
center. -/
theorem IsFCGroup.hasFiniteIndex_center_of_fg {G : Type*} [Group G] [hFG : Group.FG G]
    [hFC : IsFCGroup G] : (Subgroup.center G).FiniteIndex := by
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG
  have hcent : Subgroup.center G = ⨅ s : S, Subgroup.centralizer {(s : G)} := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun s x hx ↦ ?_
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      exact Subgroup.mem_center_iff.mp hx s
    · intro x hx
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
      have hsub : Subgroup.closure (S : Set G) ≤ Subgroup.centralizer {x} := by
        rw [Subgroup.closure_le]
        intro s hs y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        have hxs := Subgroup.mem_iInf.mp hx ⟨s, hs⟩
        simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at hxs
        exact hxs.symm
      have hg' := hsub hg
      simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at hg'
      exact hg'.symm
  rw [hcent]
  exact Subgroup.finiteIndex_iInf fun s ↦ isFCGroup_iff_finite_index_centralizer.mp hFC s

/-- If `G` admits a finite-index subgroup `H` of subexponential word growth, then `G` has
subexponential word growth. -/
theorem HasSubexponentialGrowth.of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] [HasSubexponentialGrowth H] : HasSubexponentialGrowth G :=
  (hasSubexponentialGrowth_iff_of_finiteIndex H).mp ‹_›

/-- If `G` admits a finite-index subgroup `H` of polynomial word growth, then `G` has polynomial
word growth. -/
theorem HasPolynomialGrowth.of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] [HasPolynomialGrowth H] : HasPolynomialGrowth G :=
  (hasPolynomialGrowth_iff_of_finiteIndex H).mp ‹_›

/-- Every finitely generated FC group has polynomial word growth. -/
theorem IsFCGroup.hasPolynomialGrowth_of_fg {G : Type*} [Group G] [Group.FG G] [IsFCGroup G] :
    HasPolynomialGrowth G := by
  have : (Subgroup.center G).FiniteIndex := IsFCGroup.hasFiniteIndex_center_of_fg
  have : Group.FG (Subgroup.center G) :=
    (fg_iff_fg_of_finiteIndex (Subgroup.center G)).mp ‹Group.FG G›
  have : HasPolynomialGrowth (Subgroup.center G) := inferInstance
  exact HasPolynomialGrowth.of_finiteIndex (Subgroup.center G)

/-- Every finitely generated FC group has subexponential word growth. -/
theorem IsFCGroup.hasSubexponentialGrowth_of_fg {G : Type*} [Group G] [Group.FG G] [IsFCGroup G] :
    HasSubexponentialGrowth G := by
  have : HasPolynomialGrowth G := IsFCGroup.hasPolynomialGrowth_of_fg
  infer_instance

end FCGroup

/-! ### 2. Locally Subexponential Word Growth and Amenability -/

section LocallySubexponentialGrowth

/-- A group `G` has **locally subexponential word growth** if every finitely generated subgroup
`H : Subgroup G` has subexponential word growth (`Group.HasSubexponentialGrowth H`). -/
class HasLocallySubexponentialGrowth (G : Type*) [Group G] : Prop where
  /-- Every finitely generated subgroup of `G` has subexponential word growth. -/
  hasSubexponentialGrowth_of_fg : ∀ H : Subgroup G, H.FG → HasSubexponentialGrowth H

/-- Definitional characterization of `Group.HasLocallySubexponentialGrowth`. -/
theorem hasLocallySubexponentialGrowth_def (G : Type*) [Group G] :
    HasLocallySubexponentialGrowth G ↔ ∀ H : Subgroup G, H.FG → HasSubexponentialGrowth H :=
  ⟨fun h ↦ h.hasSubexponentialGrowth_of_fg, fun h ↦ ⟨h⟩⟩

/-- `Group.HasLocallySubexponentialGrowth` holds if and only if every finitely generated subgroup
has subexponential word growth. -/
@[simp, grind =] theorem hasLocallySubexponentialGrowth_iff {G : Type*} [Group G] :
    HasLocallySubexponentialGrowth G ↔ ∀ H : Subgroup G, H.FG → HasSubexponentialGrowth H :=
  hasLocallySubexponentialGrowth_def G

private lemma hasLocallySubexponentialGrowth_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (φ : A ≃* B) (hA : HasLocallySubexponentialGrowth A) : HasLocallySubexponentialGrowth B := by
  refine ⟨fun K hK ↦ ?_⟩
  let K' : Subgroup A := K.comap φ.toMonoidHom
  have hK' : K'.FG := by
    have heq : K' = K.map φ.symm.toMonoidHom := by
      ext a; simp [K', Subgroup.mem_map, MulEquiv.symm_apply_eq]
    rw [heq]
    have : IsMulFG K := hK
    infer_instance
  let eK : K' ≃* K :=
    { toFun := fun x ↦ ⟨φ x.val, x.property⟩
      invFun := fun y ↦ ⟨φ.symm y.val, by simp [K']⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val)
      map_mul' := fun x y ↦ Subtype.ext (φ.map_mul x.val y.val) }
  have := hA.hasSubexponentialGrowth_of_fg K' hK'
  exact (hasSubexponentialGrowth_congr eK).mp this

/-- Locally subexponential word growth is invariant under multiplicative group isomorphism. -/
theorem hasLocallySubexponentialGrowth_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasLocallySubexponentialGrowth G ↔ HasLocallySubexponentialGrowth H :=
  ⟨hasLocallySubexponentialGrowth_of_mulEquiv e, hasLocallySubexponentialGrowth_of_mulEquiv e.symm⟩

/-- For finitely generated groups, locally subexponential word growth is equivalent to
subexponential word growth. -/
theorem hasLocallySubexponentialGrowth_iff_hasSubexponentialGrowth_of_fg {G : Type*} [Group G]
    [Group.FG G] : HasLocallySubexponentialGrowth G ↔ HasSubexponentialGrowth G := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun H hH ↦ ?_⟩⟩
  · have htop : (⊤ : Subgroup G).FG := Subgroup.isMulFG_top_iff.mpr ‹Group.FG G›
    have := h.hasSubexponentialGrowth_of_fg ⊤ htop
    exact (hasSubexponentialGrowth_congr Subgroup.topEquiv).mp this
  · have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
    exact @HasSubexponentialGrowth.subgroup G _ H this h

/-- Every group of subexponential word growth has locally subexponential word growth. -/
instance (priority := 100) instHasLocallySubexponentialGrowthOfHasSubexponentialGrowth
    {G : Type*} [Group G] [HasSubexponentialGrowth G] : HasLocallySubexponentialGrowth G :=
  hasLocallySubexponentialGrowth_iff_hasSubexponentialGrowth_of_fg.mpr ‹_›

/-- Every FC group (hence every `CommGroup` and every `Finite` group) has locally subexponential
word growth. -/
instance (priority := 100) instHasLocallySubexponentialGrowthOfIsFCGroup {G : Type*} [Group G]
    [IsFCGroup G] : HasLocallySubexponentialGrowth G :=
  ⟨fun H hH ↦
    have : IsFCGroup H := IsFCGroup.subgroup H
    have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
    IsFCGroup.hasSubexponentialGrowth_of_fg⟩

/-- Every locally finite group (`TauCeti.Group.IsLocallyFinite`) has locally subexponential word
growth. -/
theorem hasLocallySubexponentialGrowth_of_locallyFinite {G : Type*} [Group G]
    [hLF : TauCeti.Group.IsLocallyFinite G] : HasLocallySubexponentialGrowth G :=
  ⟨fun H hH ↦
    have : Finite H :=
      (TauCeti.Group.isLocallyFinite_iff_forall_fg.mp hLF) H ((Group.fg_iff_subgroup_fg H).mpr hH)
    inferInstance⟩

/-- Every subgroup of a group of locally subexponential word growth has locally subexponential word
growth. -/
theorem HasLocallySubexponentialGrowth.subgroup {G : Type*} [Group G]
    [hG : HasLocallySubexponentialGrowth G] (H : Subgroup G) :
    HasLocallySubexponentialGrowth H := by
  refine ⟨fun K hK ↦ ?_⟩
  have : IsMulFG K := hK
  have hmap : (K.map H.subtype).FG := inferInstance
  have := hG.hasSubexponentialGrowth_of_fg (K.map H.subtype) hmap
  exact (hasSubexponentialGrowth_congr
    (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective)).mpr this

/-- Surjective homomorphic images of groups of locally subexponential word growth have locally
subexponential word growth. -/
theorem HasLocallySubexponentialGrowth.of_surjective {G Q : Type*} [Group G] [Group Q]
    [hG : HasLocallySubexponentialGrowth G] (f : G →* Q) (hf : Function.Surjective f) :
    HasLocallySubexponentialGrowth Q := by
  classical
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨T, hT, hTfin⟩ := (Subgroup.fg_iff K).mp hK
  choose σ hσ using hf
  let S : Set G := σ '' T
  have hSfin : S.Finite := hTfin.image σ
  let H : Subgroup G := Subgroup.closure S
  have hHFG : H.FG := (Subgroup.fg_iff H).mpr ⟨S, rfl, hSfin⟩
  have hHsub : HasSubexponentialGrowth H := hG.hasSubexponentialGrowth_of_fg H hHFG
  have hmap : H.map f = K := by
    rw [← hT, MonoidHom.map_closure, Set.image_image]
    congr 1
    ext q
    simp only [Set.mem_image, hσ]
    exact ⟨fun ⟨t, ht, hqt⟩ ↦ hqt ▸ ht, fun hq ↦ ⟨q, hq, rfl⟩⟩
  let g : H →* K :=
      (f.comp H.subtype).codRestrict K fun x ↦ hmap ▸ Subgroup.mem_map_of_mem f x.property
  have hg : Function.Surjective g := fun ⟨q, hq⟩ ↦ by
    have hq' : q ∈ H.map f := hmap.symm ▸ hq
    obtain ⟨x, hx, hfx⟩ := Subgroup.mem_map.mp hq'
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  exact HasSubexponentialGrowth.of_surjective g hg

/-- Directed unions of subgroups of locally subexponential word growth have locally subexponential
word growth. -/
theorem HasLocallySubexponentialGrowth.of_directed_of_iSup_eq_top {G : Type*} [Group G]
    {ι : Type*} [Nonempty ι] {H : ι → Subgroup G} (hH : Directed (· ≤ ·) H)
    (htop : ⨆ i, H i = ⊤) [hloc : ∀ i, HasLocallySubexponentialGrowth (H i)] :
    HasLocallySubexponentialGrowth G := by
  classical
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨s, hs⟩ := Subgroup.isMulFG_iff.mp hK
  have hdir : Directed (· ⊆ ·) fun i ↦ (H i : Set G) :=
    hH.mono_comp _ fun _ _ ↦ SetLike.coe_subset_coe.mpr
  obtain ⟨i, hi⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion (s := s) (by
    rw [← Subgroup.coe_iSup_of_directed hH, htop, Subgroup.coe_top]
    exact Set.subset_univ _)
  have hKle : K ≤ H i := by
    rw [← hs, Subgroup.closure_le]
    exact hi
  let K' : Subgroup (H i) := K.subgroupOf (H i)
  have hK'FG : K'.FG := by
    have : IsMulFG K := hK
    have : IsMulFG K' :=
      (isMulFG_congr (Subgroup.subgroupOfEquivOfLe hKle)).mpr this
    exact this
  have := (hloc i).hasSubexponentialGrowth_of_fg K' hK'FG
  exact (hasSubexponentialGrowth_congr (Subgroup.subgroupOfEquivOfLe hKle)).mp this

/-- Every group of locally subexponential word growth is amenable (`TauCeti.Amenable G`) under
every topological group topology. -/
theorem HasLocallySubexponentialGrowth.amenable {G : Type*} [Group G]
    [hG : HasLocallySubexponentialGrowth G] [TopologicalSpace G] [IsTopologicalGroup G] :
    TauCeti.Amenable G :=
  TauCeti.Amenable.of_forall_fg fun K hK ↦
    have : HasSubexponentialGrowth K := hG.hasSubexponentialGrowth_of_fg K hK
    HasSubexponentialGrowth.amenable

end LocallySubexponentialGrowth

/-! ### 3. Finite Normal Radical -/

section FiniteNormalRadical

/-- The **finite normal radical** of a group `G`: the join (union) of all finite normal subgroups
of `G`. -/
@[expose] def finiteNormalRadical (G : Type*) [Group G] : Subgroup G :=
  ⨆ (N : Subgroup G) (_ : N.Normal) (_ : Finite N), N

/-- Definitional unfolding of `Group.finiteNormalRadical`. -/
theorem finiteNormalRadical_def (G : Type*) [Group G] :
    finiteNormalRadical G = ⨆ (N : Subgroup G) (_ : N.Normal) (_ : Finite N), N := rfl

/-- Every finite normal subgroup `N ≤ G` is contained in `Group.finiteNormalRadical G`. -/
theorem le_finiteNormalRadical {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal]
    [hfin : Finite N] : N ≤ finiteNormalRadical G :=
  le_iSup_of_le N (le_iSup_of_le hN (le_iSup_of_le hfin le_rfl))

private lemma finiteNormalRadical_eq_iSup_subtype (G : Type*) [Group G] :
    finiteNormalRadical G = ⨆ N : {N : Subgroup G // N.Normal ∧ Finite N}, N.val := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun N hN ↦ iSup_le fun hfin ↦ ?_
    exact le_iSup (fun M : {N : Subgroup G // N.Normal ∧ Finite N} ↦ M.val) ⟨N, hN, hfin⟩
  · refine iSup_le fun ⟨N, hN, hfin⟩ ↦ ?_
    exact @le_finiteNormalRadical G _ N hN hfin

private lemma directed_finiteNormalSubgroup (G : Type*) [Group G] :
    Directed (· ≤ ·) (fun N : {N : Subgroup G // N.Normal ∧ Finite N} ↦ N.val) := by
  rintro ⟨N₁, hN₁, hfin₁⟩ ⟨N₂, hN₂, hfin₂⟩
  have hnorm : (N₁ ⊔ N₂).Normal := Subgroup.sup_normal N₁ N₂
  have hset : ((N₁ ⊔ N₂ : Subgroup G) : Set G).Finite := by
    rw [Subgroup.mul_normal N₁ N₂]
    exact (Set.finite_coe_iff.mp hfin₁).mul (Set.finite_coe_iff.mp hfin₂)
  exact ⟨⟨N₁ ⊔ N₂, hnorm, hset.to_subtype⟩, le_sup_left, le_sup_right⟩

/-- An element `x : G` belongs to `Group.finiteNormalRadical G` if and only if it belongs to some
finite normal subgroup of `G`. -/
@[simp, grind =] theorem mem_finiteNormalRadical_iff {G : Type*} [Group G] {x : G} :
    x ∈ finiteNormalRadical G ↔ ∃ N : Subgroup G, N.Normal ∧ Finite N ∧ x ∈ N := by
  let _ : Nonempty {N : Subgroup G // N.Normal ∧ Finite N} :=
    ⟨⟨⊥, inferInstance, inferInstance⟩⟩
  rw [finiteNormalRadical_eq_iSup_subtype, ← SetLike.mem_coe,
    Subgroup.coe_iSup_of_directed (directed_finiteNormalSubgroup G), Set.mem_iUnion]
  exact ⟨fun ⟨⟨N, hN, hfin⟩, hx⟩ ↦ ⟨N, hN, hfin, hx⟩,
    fun ⟨N, hN, hfin, hx⟩ ↦ ⟨⟨N, hN, hfin⟩, hx⟩⟩

/-- `Group.finiteNormalRadical G` is a normal subgroup of `G`. -/
instance instNormalFiniteNormalRadical (G : Type*) [Group G] :
    (finiteNormalRadical G).Normal := by
  rw [finiteNormalRadical_eq_iSup_subtype]
  have : ∀ N : {N : Subgroup G // N.Normal ∧ Finite N}, N.val.Normal := fun N ↦ N.property.1
  exact Subgroup.iSup_normal _

/-- Every finitely generated subgroup of `Group.finiteNormalRadical G` is finite. -/
theorem finite_of_fg_finiteNormalRadical {G : Type*} [Group G]
    (H : Subgroup (finiteNormalRadical G)) (hH : H.FG) : Finite H := by
  classical
  let _ : Nonempty {N : Subgroup G // N.Normal ∧ Finite N} :=
    ⟨⟨⊥, inferInstance, inferInstance⟩⟩
  obtain ⟨s, hs⟩ := Subgroup.isMulFG_iff.mp hH
  have hdir : Directed (· ⊆ ·)
      (fun N : {N : Subgroup G // N.Normal ∧ Finite N} ↦ (N.val : Set G)) :=
    (directed_finiteNormalSubgroup G).mono_comp _ fun _ _ ↦ SetLike.coe_subset_coe.mpr
  have hsub : ((s.image Subtype.val : Finset G) : Set G) ⊆
      ⋃ N : {N : Subgroup G // N.Normal ∧ Finite N}, (N.val : Set G) := by
    rw [Finset.coe_image, ← Subgroup.coe_iSup_of_directed (directed_finiteNormalSubgroup G),
      ← finiteNormalRadical_eq_iSup_subtype]
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  obtain ⟨⟨N, _, hfin⟩, hNs⟩ :=
    hdir.exists_mem_subset_of_finset_subset_biUnion hsub
  have hH'le : H.map (finiteNormalRadical G).subtype ≤ N := by
    rw [← hs, MonoidHom.map_closure, Subgroup.closure_le, ← Finset.coe_image]
    exact hNs
  have hinj : Function.Injective ((Subgroup.inclusion hH'le).comp
      (Subgroup.equivMapOfInjective H (finiteNormalRadical G).subtype
        (finiteNormalRadical G).subtype_injective).toMonoidHom) :=
    (Subgroup.inclusion_injective hH'le).comp (MulEquiv.injective _)
  exact Finite.of_injective _ hinj

/-- `Group.finiteNormalRadical G` is locally finite (`TauCeti.Group.IsLocallyFinite`). -/
instance instIsLocallyFiniteFiniteNormalRadical (G : Type*) [Group G] :
    TauCeti.Group.IsLocallyFinite (finiteNormalRadical G) :=
  TauCeti.Group.isLocallyFinite_iff_forall_fg.mpr fun H hH ↦
    finite_of_fg_finiteNormalRadical H ((Group.fg_iff_subgroup_fg H).mp hH)

/-- `Group.finiteNormalRadical G` has locally subexponential word growth. -/
instance instHasLocallySubexponentialGrowthFiniteNormalRadical (G : Type*) [Group G] :
    HasLocallySubexponentialGrowth (finiteNormalRadical G) :=
  hasLocallySubexponentialGrowth_of_locallyFinite

/-- If `G` admits finite normal subgroups of arbitrarily large finite cardinality, then
`Group.finiteNormalRadical G` is infinite. -/
theorem infinite_finiteNormalRadical {G : Type*} [Group G]
    (h : ∀ n : ℕ, ∃ N : Subgroup G, N.Normal ∧ Finite N ∧ n ≤ Nat.card N) :
    Infinite (finiteNormalRadical G) := by
  refine not_finite_iff_infinite.mp fun hfin ↦ ?_
  obtain ⟨N, hN, hNfin, hle⟩ := h (Nat.card (finiteNormalRadical G) + 1)
  have hsub : N ≤ finiteNormalRadical G := @le_finiteNormalRadical G _ N hN hNfin
  have hcard : Nat.card N ≤ Nat.card (finiteNormalRadical G) :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
  omega

end FiniteNormalRadical

/-! ### 4. Nontrivial Positive and Separation Witnesses -/

section Witnesses

/-- `Multiplicative ℤ` is an infinite nontrivial FC group. -/
theorem isFCGroup_multiplicative_int : IsFCGroup (Multiplicative ℤ) := inferInstance

/-- `Multiplicative ℤ` has locally subexponential word growth. -/
theorem hasLocallySubexponentialGrowth_multiplicative_int :
    HasLocallySubexponentialGrowth (Multiplicative ℤ) := inferInstance

/-- `Multiplicative (ZMod 2)` (and equivalently `Additive.ofMul` / `ZMod 2` viewed as a
multiplicative group) is a finite nontrivial FC group. -/
theorem isFCGroup_multiplicative_zmod_two :
    IsFCGroup (Multiplicative (ZMod 2)) := inferInstance

/-- `Multiplicative (ZMod 2)` has locally subexponential word growth. -/
theorem hasLocallySubexponentialGrowth_multiplicative_zmod_two :
    HasLocallySubexponentialGrowth (Multiplicative (ZMod 2)) := inferInstance

/-- The solvable elementary amenable group `BaumslagSolitarOne 2` does not have locally
subexponential word growth. -/
theorem not_hasLocallySubexponentialGrowth_baumslagSolitarTwo :
    ¬ HasLocallySubexponentialGrowth (BaumslagSolitarOne 2) := fun h ↦
  BaumslagSolitarOne.not_hasSubexponentialGrowth_two
    (hasLocallySubexponentialGrowth_iff_hasSubexponentialGrowth_of_fg.mp h)

/-- `BaumslagSolitarOne 2` is not an FC group. -/
theorem not_isFCGroup_baumslagSolitarTwo : ¬ IsFCGroup (BaumslagSolitarOne 2) := fun _ ↦
  not_hasLocallySubexponentialGrowth_baumslagSolitarTwo inferInstance

/-- The non-abelian free group `FreeGroup (Fin 2)` does not have locally subexponential word
growth. -/
theorem not_hasLocallySubexponentialGrowth_freeGroup_two :
    ¬ HasLocallySubexponentialGrowth (FreeGroup (Fin 2)) := fun h ↦
  not_hasSubexponentialGrowth_freeGroup
    (hasLocallySubexponentialGrowth_iff_hasSubexponentialGrowth_of_fg.mp h)

/-- `FreeGroup (Fin 2)` is not an FC group. -/
theorem not_isFCGroup_freeGroup_two : ¬ IsFCGroup (FreeGroup (Fin 2)) := fun _ ↦
  not_hasLocallySubexponentialGrowth_freeGroup_two inferInstance

/-- Domain-authentic `[Nontrivial]` positive witness for `Group.IsFCGroup` (`Multiplicative ℤ`). -/
theorem exists_nontrivial_isFCGroup :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), IsFCGroup G :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, isFCGroup_multiplicative_int⟩

/-- Domain-authentic `[Nontrivial]` negative witness for `Group.IsFCGroup`
(`BaumslagSolitarOne 2`). -/
theorem exists_nontrivial_not_isFCGroup :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), ¬ IsFCGroup G :=
  ⟨BaumslagSolitarOne 2, inferInstance, inferInstance, not_isFCGroup_baumslagSolitarTwo⟩

/-- Domain-authentic `[Nontrivial]` positive witness for `Group.HasLocallySubexponentialGrowth`
(`Multiplicative ℤ`). -/
theorem exists_nontrivial_hasLocallySubexponentialGrowth :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), HasLocallySubexponentialGrowth G :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance,
    hasLocallySubexponentialGrowth_multiplicative_int⟩

/-- Domain-authentic `[Nontrivial]` negative witness for `Group.HasLocallySubexponentialGrowth`
(`BaumslagSolitarOne 2`, which is nevertheless finitely generated, solvable, and amenable). -/
theorem exists_nontrivial_not_hasLocallySubexponentialGrowth :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G),
      Group.FG G ∧ IsSolvable G ∧ ¬ HasLocallySubexponentialGrowth G :=
  ⟨BaumslagSolitarOne 2, inferInstance, inferInstance, inferInstance, inferInstance,
    not_hasLocallySubexponentialGrowth_baumslagSolitarTwo⟩

end Witnesses

end Group

end
