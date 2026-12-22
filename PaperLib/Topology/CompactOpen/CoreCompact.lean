module

public import PaperLib.Order.Frame.Regular
public import PaperLib.Topology.CompactOpen.SplittingConjoining
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Topology.Order.ScottTopology

import Mathlib.NumberTheory.Real.Irrational

/-!
# Core-Compact Spaces, the Isbell Topology, and the Day--Kelly Theorem

This module develops core-compact topological spaces, dense interpolation and topological
characterizations of the way-below relation `Order.WayBelow` on the open-set frame
`TopologicalSpace.Opens X`, the Hofmann--Lawson equivalence between core-compactness and local
compactness on regular spaces, Isbell's function-space topology
`PaperLib.ContinuousMap.isbellTopology` built from the Scott topology
`Topology.scott (Opens X) Set.univ` on `Opens X`, and the Day--Kelly--Isbell five-way
exponentiability theorem characterizing core-compact spaces via conjoiningness of `isbellTopology`,
Sierpiński function-space admissibility on `C(X, Prop)`, and stability of quotient maps under
`(- × X)`.

## Main declarations

* `PaperLib.OrderIso.wayBelow_iff`, `PaperLib.OrderIso.isContinuousPreorder`,
  `PaperLib.OrderIso.isContinuousPreorder_iff`: invariance of `Order.WayBelow` and
  `Order.IsContinuousPreorder` under order isomorphisms (reusing `Order.wayBelowIoi`,
  `Order.WayBelow.exists_between`, and `Topology.IsScott.isOpen_wayBelowIoi` from
  `PaperLib.Topology.Order.ScottLawson`).
* `PaperLib.Topology.isOpen_scott_univ_iff`: complete-lattice bridge for Scott-open sets in
  `Topology.scott L Set.univ`.
* `PaperLib.CoreCompactSpace`, `PaperLib.instCoreCompactSpaceOfLocallyCompactSpace`,
  `PaperLib.Homeomorph.coreCompactSpace`, `PaperLib.Homeomorph.coreCompactSpace_iff`,
  `PaperLib.IsOpen.coreCompactSpace`: core-compact topological spaces
  (`Order.IsContinuousPreorder (Opens X)`), local-compactness instance, homeomorphism invariance,
  and open-subspace inheritance.
* `PaperLib.TopologicalSpace.Opens.wayBelow_tfae`,
  `PaperLib.TopologicalSpace.Opens.wayBelow_iff_finite_subcover`,
  `PaperLib.TopologicalSpace.Opens.wayBelow_iff_ultrafilter`,
  `PaperLib.TopologicalSpace.Opens.closure_subset_of_wayBelow`,
  `PaperLib.coreCompactSpace_iff_locallyCompactSpace`: finite-subcover and ultrafilter
  characterizations of `Order.WayBelow` in `Opens X` and the Hofmann--Lawson regular equivalence.
* `PaperLib.TopologicalSpace.Opens.isOpen_scott_wayBelowIoi`,
  `PaperLib.TopologicalSpace.Opens.openNhdsOfSet`,
  `PaperLib.TopologicalSpace.Opens.isOpen_scott_openNhdsOfSet`,
  `PaperLib.ContinuousMap.isbellSubbasic`, `PaperLib.ContinuousMap.isbellTopology`,
  `PaperLib.ContinuousMap.setOf_mapsTo_eq_isbellSubbasic`,
  `PaperLib.ContinuousMap.isbellTopology_le_compactOpen`,
  `PaperLib.ContinuousMap.isSplittingTopology_isbellTopology`,
  `PaperLib.ContinuousMap.isbellTopology_eq_compactOpen`,
  `PaperLib.ContinuousMap.isConjoiningTopology_isbellTopology`,
  `PaperLib.ContinuousMap.eq_isbellTopology_of_isSplittingTopology_of_isConjoiningTopology`: open
  neighborhood filters of sets in `Opens X`, the Isbell topology on `C(X, Y)`, unconditional
  splitting, comparison with `compactOpen`, and universal conjoiningness over core-compact domains.
* `PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace`,
  `PaperLib.coreCompactSpace_tfae`,
  `PaperLib.coreCompactSpace_iff_forall_isConjoiningTopology_isbellTopology`,
  `PaperLib.coreCompactSpace_iff_isConjoiningTopology_isbellTopology_prop`,
  `PaperLib.coreCompactSpace_iff_exists_splitting_conjoining_prop`,
  `PaperLib.coreCompactSpace_iff_forall_isQuotientMap_prodMap_id`: the Day--Kelly--Isbell five-way
  exponentiability theorem and universe-polymorphic quotient product stability.
* `PaperLib.coreCompactSpace_real`, `PaperLib.coreCompactSpace_prop`,
  `PaperLib.not_regularSpace_prop`, `PaperLib.Rat.not_locallyCompactSpace`,
  `PaperLib.Rat.not_coreCompactSpace`,
  `PaperLib.exists_nontrivial_coreCompactSpace_not_regularSpace`,
  `PaperLib.exists_nontrivial_not_coreCompactSpace`: `[Nontrivial]` positive, non-regular, and
  negative witnesses on `ℝ`, `Prop`, and `ℚ`.

## References

* Xiaodong Jia, Michael Mislove, Vladimir Zamdzhiev, *The Central Valuations Monad*,
  arXiv:2111.10873 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set TopologicalSpace Topology

universe u v w

namespace PaperLib

/-! ### 1. Order-Isomorphism Invariance and Complete-Lattice Scott Openness -/

namespace OrderIso
section Preorder
variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Order isomorphisms preserve and reflect `Order.WayBelow`. -/
@[simp]
theorem wayBelow_iff (e : P ≃o Q) {a b : P} :
    Order.WayBelow (e a) (e b) ↔ Order.WayBelow a b := by
  rw [Order.wayBelow_iff, Order.wayBelow_iff]
  refine ⟨fun h D u hne hdir hlub hbu ↦ ?_, fun h D u hne hdir hlub hbu ↦ ?_⟩
  · have hdir' : DirectedOn (· ≤ ·) (e '' D) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
      exact ⟨e z, ⟨z, hz, rfl⟩, e.monotone hxz, e.monotone hyz⟩
    obtain ⟨_, ⟨d, hd, rfl⟩, had⟩ :=
      h (e u) (hne.image e) hdir' (e.isLUB_image'.mpr hlub) (e.monotone hbu)
    exact ⟨d, hd, e.le_iff_le.mp had⟩
  · have hdir' : DirectedOn (· ≤ ·) (e.symm '' D) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.symm.monotone hxz, e.symm.monotone hyz⟩
    obtain ⟨_, ⟨d, hd, rfl⟩, had⟩ := h (e.symm u) (hne.image e.symm) hdir'
      (e.symm.isLUB_image'.mpr hlub) (e.le_symm_apply.mpr hbu)
    exact ⟨d, hd, e.le_symm_apply.mp had⟩

/-- Continuous preorders are invariant under order isomorphisms. -/
theorem isContinuousPreorder (e : P ≃o Q) [Order.IsContinuousPreorder P] :
    Order.IsContinuousPreorder Q where
  nonempty_wayBelow q := by
    obtain ⟨p, hp⟩ := Order.IsContinuousPreorder.nonempty_wayBelow (e.symm q)
    refine ⟨e p, ?_⟩
    change Order.WayBelow (e p) q
    rw [← e.apply_symm_apply q, PaperLib.OrderIso.wayBelow_iff]
    exact hp
  directedOn_wayBelow q := by
    rintro x hx y hy
    obtain ⟨z, hz, hxz, hyz⟩ := Order.IsContinuousPreorder.directedOn_wayBelow (e.symm q)
      (e.symm x) ((PaperLib.OrderIso.wayBelow_iff e.symm).mpr hx)
      (e.symm y) ((PaperLib.OrderIso.wayBelow_iff e.symm).mpr hy)
    refine ⟨e z, ?_, e.symm_apply_le.mp hxz, e.symm_apply_le.mp hyz⟩
    change Order.WayBelow (e z) q
    rw [← e.apply_symm_apply q, PaperLib.OrderIso.wayBelow_iff]
    exact hz
  isLUB_wayBelow q := by
    have hlub := e.isLUB_image'.mpr (Order.IsContinuousPreorder.isLUB_wayBelow (e.symm q))
    rw [e.apply_symm_apply] at hlub
    have himg : e '' {p : P | Order.WayBelow p (e.symm q)} = {x : Q | Order.WayBelow x q} := by
      ext x
      refine ⟨?_, fun hx ↦
        ⟨e.symm x, (PaperLib.OrderIso.wayBelow_iff e.symm).mpr hx, e.apply_symm_apply x⟩⟩
      rintro ⟨p, hp, rfl⟩
      change Order.WayBelow (e p) q
      rw [← e.apply_symm_apply q, PaperLib.OrderIso.wayBelow_iff]
      exact hp
    rwa [himg] at hlub

/-- Equivalence of `Order.IsContinuousPreorder` across an order isomorphism. -/
theorem isContinuousPreorder_iff (e : P ≃o Q) :
    Order.IsContinuousPreorder P ↔ Order.IsContinuousPreorder Q :=
  ⟨fun _ ↦ PaperLib.OrderIso.isContinuousPreorder e,
   fun _ ↦ PaperLib.OrderIso.isContinuousPreorder e.symm⟩

end Preorder
end OrderIso

namespace Topology

/-- Characterization of Scott-open subsets `IsOpen[_root_.Topology.scott L Set.univ] H` in a
complete lattice `L`: `H` is upward-closed and inaccessible by nonempty directed suprema. -/
theorem isOpen_scott_univ_iff {L : Type*} [CompleteLattice L] {H : Set L} :
    IsOpen[_root_.Topology.scott L Set.univ] H ↔
      IsUpperSet H ∧
        ∀ ⦃D : Set L⦄, D.Nonempty → DirectedOn (· ≤ ·) D → sSup D ∈ H → (D ∩ H).Nonempty := by
  let : TopologicalSpace L := _root_.Topology.scott L Set.univ
  have : _root_.Topology.IsScott L Set.univ := ⟨rfl⟩
  rw [_root_.Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ),
    dirSupInaccOn_univ, dirSupInacc_iff_forall_sSup]

end Topology

/-! ### 2. Core-Compact Spaces, Ultrafilter Characterization, and Hofmann--Lawson Equivalence -/

/-- A topological space `X` is *core-compact* if its frame `TopologicalSpace.Opens X` of open
subsets ordered by inclusion is a continuous preorder (`Order.IsContinuousPreorder (Opens X)`). -/
class CoreCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- The open-set frame `Opens X` of a core-compact space is a continuous preorder. -/
  isContinuousPreorder_opens : Order.IsContinuousPreorder (Opens X)

attribute [instance] CoreCompactSpace.isContinuousPreorder_opens

section CoreCompactBasic
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

@[grind =] theorem coreCompactSpace_iff :
    CoreCompactSpace X ↔ Order.IsContinuousPreorder (Opens X) :=
  ⟨fun h ↦ h.isContinuousPreorder_opens, fun h ↦ ⟨h⟩⟩

/-- A topological space `X` is core-compact if and only if every open set `U : Opens X` equals the
supremum `sSup {V : Opens X | Order.WayBelow V U}` of the open sets way below `U`. -/
theorem coreCompactSpace_iff_forall_eq_sSup_wayBelow :
    CoreCompactSpace X ↔ ∀ U : Opens X, U = sSup {V : Opens X | Order.WayBelow V U} := by
  rw [coreCompactSpace_iff, Order.isContinuousPreorder_iff]
  refine ⟨fun ⟨_, _, hlub⟩ U ↦ (hlub U).sSup_eq.symm, fun h ↦
    ⟨fun U ↦ ⟨⊥, Order.bot_wayBelow U⟩,
     fun U _ h₁ _ h₂ ↦ ⟨_, h₁.sup_left h₂, le_sup_left, le_sup_right⟩,
     fun U ↦ by
       have hlub := isLUB_sSup {V : Opens X | Order.WayBelow V U}
       rwa [← h U] at hlub⟩⟩

/-- In a core-compact space `X`, every `U : Opens X` equals the join of all `V : Opens X` way below
`U`. -/
theorem CoreCompactSpace.eq_sSup_wayBelow [CoreCompactSpace X] (U : Opens X) :
    U = sSup {V : Opens X | Order.WayBelow V U} :=
  (Order.sSup_wayBelow_eq U).symm

/-- In a core-compact space `X`, for every `U : Opens X` and `x ∈ U`, there exists `V : Opens X`
containing `x` such that `Order.WayBelow V U`. -/
theorem CoreCompactSpace.exists_wayBelow_mem [CoreCompactSpace X] {U : Opens X} {x : X}
    (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ Order.WayBelow V U := by
  have hx' : x ∈ sSup {V : Opens X | Order.WayBelow V U} := by
    rwa [Order.sSup_wayBelow_eq]
  obtain ⟨V, hVU, hxV⟩ := Opens.mem_sSup.mp hx'
  exact ⟨V, hxV, hVU⟩

/-- Core-compactness is invariant under homeomorphisms. -/
theorem Homeomorph.coreCompactSpace [CoreCompactSpace X] (h : X ≃ₜ Y) : CoreCompactSpace Y :=
  ⟨PaperLib.OrderIso.isContinuousPreorder h.opensCongr⟩

/-- Equivalence of `CoreCompactSpace` across a homeomorphism. -/
theorem Homeomorph.coreCompactSpace_iff (h : X ≃ₜ Y) :
    CoreCompactSpace X ↔ CoreCompactSpace Y :=
  ⟨fun _ ↦ PaperLib.Homeomorph.coreCompactSpace h,
   fun _ ↦ PaperLib.Homeomorph.coreCompactSpace h.symm⟩

/-- Core-compactness is inherited by open subspaces. -/
theorem IsOpen.coreCompactSpace [CoreCompactSpace X] {G : Set X} (hG : IsOpen G) :
    CoreCompactSpace G := by
  rw [coreCompactSpace_iff_forall_eq_sSup_wayBelow]
  intro U
  refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
  let U' : Opens X := ⟨Subtype.val '' (U : Set G), hG.isOpenMap_subtypeVal _ U.isOpen⟩
  obtain ⟨V', hxV', hV'U'⟩ := CoreCompactSpace.exists_wayBelow_mem (U := U') ⟨x, hxU, rfl⟩
  let V : Opens G := Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ V'
  have hVU : Order.WayBelow V U := by
    rw [Order.wayBelow_iff_sSup]
    intro D hDne hDdir hUD
    let D' : Set (Opens X) :=
      (fun W : Opens G ↦ ⟨Subtype.val '' (W : Set G), hG.isOpenMap_subtypeVal _ W.isOpen⟩) '' D
    have hD'dir : DirectedOn (· ≤ ·) D' := by
      rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩
      obtain ⟨W₃, hW₃, h₁₃, h₂₃⟩ := hDdir W₁ hW₁ W₂ hW₂
      exact ⟨_, ⟨W₃, hW₃, rfl⟩, Set.image_mono h₁₃, Set.image_mono h₂₃⟩
    have hU'D' : U' ≤ sSup D' := by
      rintro _ ⟨y, hyU, rfl⟩
      obtain ⟨W, hWD, hyW⟩ := Opens.mem_sSup.mp (hUD hyU)
      exact Opens.mem_sSup.mpr ⟨_, ⟨W, hWD, rfl⟩, y, hyW, rfl⟩
    obtain ⟨_, ⟨W, hWD, rfl⟩, hV'W⟩ := Order.wayBelow_iff_sSup.mp hV'U' (hDne.image _) hD'dir hU'D'
    refine ⟨W, hWD, fun y hyV ↦ ?_⟩
    obtain ⟨z, hzW, hzy⟩ := hV'W hyV
    rwa [← Subtype.coe_injective hzy]
  exact Opens.mem_sSup.mpr ⟨V, hVU, hxV'⟩

end CoreCompactBasic

namespace TopologicalSpace.Opens
section WayBelowTFAE
variable {X : Type u} [TopologicalSpace X]

/-- Universe-polymorphic finite-subcover refinement from `Order.WayBelow V U`. -/
theorem elim_finite_subcover_of_wayBelow {V U : Opens X} (hVU : Order.WayBelow V U) {ι : Type v}
    (W : ι → Opens X) (hU : (U : Set X) ⊆ ⋃ i, (W i : Set X)) :
    ∃ F : Finset ι, (V : Set X) ⊆ ⋃ i ∈ F, (W i : Set X) := by
  classical
  let D : Set (Opens X) := Set.range fun F : Finset ι ↦ F.sup W
  have hDne : D.Nonempty := ⟨⊥, ∅, Finset.sup_empty⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
    exact ⟨(F₁ ∪ F₂).sup W, ⟨F₁ ∪ F₂, rfl⟩,
      Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
  have hUsup : U ≤ sSup D := fun x hxU ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hU hxU)
    exact Opens.mem_sSup.mpr ⟨({i} : Finset ι).sup W, ⟨{i}, rfl⟩, by simpa using hxi⟩
  obtain ⟨_, ⟨F, rfl⟩, hVF⟩ := Order.wayBelow_iff_sSup.mp hVU hDne hDdir hUsup
  refine ⟨F, fun x hxV ↦ ?_⟩
  have hxF : x ∈ (F.sup W : Opens X) := hVF hxV
  rw [← SetLike.mem_coe, Opens.coe_finset_sup, Finset.sup_eq_iSup] at hxF
  simpa using hxF

/-- Three-way characterization of the way-below relation `Order.WayBelow V U` in `Opens X`:
1. `Order.WayBelow V U` in `Opens X`;
2. every open cover `(W i)` of `U` admits a finite subfamily covering `V`;
3. every ultrafilter `𝒰` on `X` containing `V` converges to some `y ∈ U`. -/
theorem wayBelow_tfae (V U : Opens X) :
    List.TFAE
      [Order.WayBelow V U,
       ∀ {ι : Type u} (W : ι → Opens X), (U : Set X) ⊆ ⋃ i, (W i : Set X) →
         ∃ F : Finset ι, (V : Set X) ⊆ ⋃ i ∈ F, (W i : Set X),
       ∀ 𝒰 : Ultrafilter X, (V : Set X) ∈ 𝒰 → ∃ y ∈ U, (𝒰 : Filter X) ≤ 𝓝 y] := by
  tfae_have 1 → 2 := fun hVU _ W hU ↦ elim_finite_subcover_of_wayBelow hVU W hU
  tfae_have 2 → 3 := by
    intro hcov 𝒰 hV𝒰
    by_contra! hno
    have hex : ∀ y : U, ∃ O : Opens X, (y : X) ∈ O ∧ (O : Set X) ∉ 𝒰 := fun y ↦ by
      have hnotle : ¬ (𝒰 : Filter X) ≤ 𝓝 (y : X) := hno y y.property
      rw [(nhds_basis_opens (y : X)).ge_iff] at hnotle
      push Not at hnotle
      obtain ⟨O, ⟨hyO, hOo⟩, hO𝒰⟩ := hnotle
      exact ⟨⟨O, hOo⟩, hyO, hO𝒰⟩
    choose O hyO hO𝒰 using hex
    obtain ⟨F, hVF⟩ := hcov O fun x hxU ↦ Set.mem_iUnion.mpr ⟨⟨x, hxU⟩, hyO ⟨x, hxU⟩⟩
    have hmem : (⋃ y ∈ (F : Set U), (O y : Set X)) ∈ 𝒰 := mem_of_superset hV𝒰 hVF
    obtain ⟨y, _, hy⟩ := (Ultrafilter.finite_biUnion_mem_iff F.finite_toSet).mp hmem
    exact hO𝒰 y hy
  tfae_have 3 → 1 := by
    intro hult
    rw [Order.wayBelow_iff_sSup]
    intro D hDne hDdir hUD
    by_contra! hnot
    have hex : ∀ W : D, ((V : Set X) \ (W.val : Set X)).Nonempty := fun W ↦
      Set.not_subset.mp (hnot W W.property)
    obtain ⟨W₀, hW₀⟩ := hDne
    obtain ⟨x₀, _⟩ := hex ⟨W₀, hW₀⟩
    have : Nonempty X := ⟨x₀⟩
    have : Nonempty D := ⟨⟨W₀, hW₀⟩⟩
    let f : D → Filter X := fun W ↦ 𝓟 ((V : Set X) \ (W.val : Set X))
    have hf_dir : Directed (· ≥ ·) f := by
      rintro ⟨W₁, hW₁⟩ ⟨W₂, hW₂⟩
      obtain ⟨W₃, hW₃, h₁₃, h₂₃⟩ := hDdir W₁ hW₁ W₂ hW₂
      exact ⟨⟨W₃, hW₃⟩, principal_mono.mpr (Set.sdiff_subset_sdiff_right h₁₃),
        principal_mono.mpr (Set.sdiff_subset_sdiff_right h₂₃)⟩
    have hf_ne : ∀ W : D, (f W).NeBot := fun W ↦ (hex W).principal_neBot
    have hinf_ne : (⨅ W : D, f W).NeBot := Filter.iInf_neBot_of_directed hf_dir hf_ne
    let 𝒰 : Ultrafilter X := Ultrafilter.of (⨅ W : D, f W)
    have h𝒰_le : (𝒰 : Filter X) ≤ ⨅ W : D, f W := Ultrafilter.of_le _
    have hV𝒰 : (V : Set X) ∈ 𝒰 :=
      mem_of_superset (le_principal_iff.mp (h𝒰_le.trans (iInf_le f ⟨W₀, hW₀⟩))) Set.sdiff_subset
    obtain ⟨y, hyU, hy_nhds⟩ := hult 𝒰 hV𝒰
    obtain ⟨W, hWD, hyW⟩ := Opens.mem_sSup.mp (hUD hyU)
    have hW_mem : (W : Set X) ∈ (𝒰 : Filter X) := hy_nhds (W.isOpen.mem_nhds hyW)
    have hdiff_mem : (V : Set X) \ (W : Set X) ∈ (𝒰 : Filter X) :=
      le_principal_iff.mp (h𝒰_le.trans (iInf_le f ⟨W, hWD⟩))
    obtain ⟨z, hzW, ⟨_, hznotW⟩⟩ := Filter.nonempty_of_mem (inter_mem hW_mem hdiff_mem)
    exact hznotW hzW
  tfae_finish

/-- Finite-subcover characterization of `Order.WayBelow V U` in `Opens X`. -/
theorem wayBelow_iff_finite_subcover {V U : Opens X} :
    Order.WayBelow V U ↔
      ∀ {ι : Type u} (W : ι → Opens X), (U : Set X) ⊆ ⋃ i, (W i : Set X) →
        ∃ F : Finset ι, (V : Set X) ⊆ ⋃ i ∈ F, (W i : Set X) :=
  (wayBelow_tfae V U).out 1 2

/-- Ultrafilter convergence characterization of `Order.WayBelow V U` in `Opens X`. -/
theorem wayBelow_iff_ultrafilter {V U : Opens X} :
    Order.WayBelow V U ↔
      ∀ 𝒰 : Ultrafilter X, (V : Set X) ∈ 𝒰 → ∃ y ∈ U, (𝒰 : Filter X) ≤ 𝓝 y :=
  (wayBelow_tfae V U).out 1 3

/-- In a regular topological space `X`, `Order.WayBelow V U` in `Opens X` implies
`closure (V : Set X) ⊆ (U : Set X)`. -/
theorem closure_subset_of_wayBelow [RegularSpace X] {V U : Opens X} (hVU : Order.WayBelow V U) :
    closure (V : Set X) ⊆ (U : Set X) := by
  have hreg : Order.IsRegularFrame (Opens X) :=
    _root_.TopologicalSpace.Opens.isRegularFrame_iff_regularSpace.mpr ‹_›
  let D : Set (Opens X) := {G : Opens X | Order.RatherBelow G U}
  have hDne : D.Nonempty := ⟨⊥, Order.bot_ratherBelow U⟩
  have hDdir : DirectedOn (· ≤ ·) D := fun _ h₁ _ h₂ ↦
    ⟨_, h₁.sup_left h₂, le_sup_left, le_sup_right⟩
  have hUD : U ≤ sSup D := (hreg.eq_sSup_ratherBelow U).le
  obtain ⟨G, hGU, hVG⟩ := Order.wayBelow_iff_sSup.mp hVU hDne hDdir hUD
  exact (closure_mono hVG).trans (_root_.TopologicalSpace.Opens.ratherBelow_iff.mp hGU)

/-- When `X` is core-compact, `Order.wayBelowIoi V` is Scott-open in
`_root_.Topology.scott (Opens X) Set.univ` for every `V : Opens X`. -/
theorem isOpen_scott_wayBelowIoi [CoreCompactSpace X] (V : Opens X) :
    IsOpen[_root_.Topology.scott (Opens X) Set.univ] (Order.wayBelowIoi V) := by
  let : TopologicalSpace (Opens X) := _root_.Topology.scott (Opens X) Set.univ
  have : _root_.Topology.IsScott (Opens X) Set.univ := ⟨rfl⟩
  exact _root_.Topology.IsScott.isOpen_wayBelowIoi V

/-- The subset `{U : Opens X | S ⊆ (U : Set X)}` of open neighborhoods of a set `S ⊆ X` in
`Opens X`. -/
@[expose]
def openNhdsOfSet (S : Set X) : Set (Opens X) := {U : Opens X | S ⊆ (U : Set X)}

theorem openNhdsOfSet_def (S : Set X) : openNhdsOfSet S = {U : Opens X | S ⊆ (U : Set X)} := rfl

@[simp, grind =] theorem mem_openNhdsOfSet_iff {S : Set X} {U : Opens X} :
    U ∈ openNhdsOfSet S ↔ S ⊆ (U : Set X) := Iff.rfl

/-- For every compact subset `K ⊆ X`, `Opens.openNhdsOfSet K` is Scott-open in
`_root_.Topology.scott (Opens X) Set.univ`. -/
theorem isOpen_scott_openNhdsOfSet {K : Set X} (hK : IsCompact K) :
    IsOpen[_root_.Topology.scott (Opens X) Set.univ] (openNhdsOfSet K) := by
  rw [PaperLib.Topology.isOpen_scott_univ_iff]
  refine ⟨fun U₁ U₂ h₁₂ (hK₁ : K ⊆ U₁) ↦ hK₁.trans h₁₂, fun D hDne hDdir hKD ↦ ?_⟩
  let Dset : Set (Set X) := ((↑) : Opens X → Set X) '' D
  have hDset_open : ∀ u ∈ Dset, IsOpen u := by rintro _ ⟨U, _, rfl⟩; exact U.isOpen
  have hKDset : K ⊆ ⋃₀ Dset := by
    intro x hxK
    obtain ⟨U, hUD, hxU⟩ := Opens.mem_sSup.mp (hKD hxK)
    exact Set.mem_sUnion.mpr ⟨(U : Set X), ⟨U, hUD, rfl⟩, hxU⟩
  have hDset_dir : DirectedOn (· ⊆ ·) Dset := by
    rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩
    obtain ⟨U₃, hU₃, h₁₃, h₂₃⟩ := hDdir U₁ hU₁ U₂ hU₂
    exact ⟨(U₃ : Set X), ⟨U₃, hU₃, rfl⟩, h₁₃, h₂₃⟩
  obtain ⟨_, ⟨U, hUD, rfl⟩, hKU⟩ :=
    hK.elim_directedOn_cover Dset hDset_open hKDset hDset_dir (hDne.image _)
  exact ⟨U, hUD, hKU⟩

end WayBelowTFAE
end TopologicalSpace.Opens

section HofmannLawson
variable {X : Type*} [TopologicalSpace X]

/-- Every locally compact space is core-compact. -/
instance (priority := 100) instCoreCompactSpaceOfLocallyCompactSpace [LocallyCompactSpace X] :
    CoreCompactSpace X := by
  rw [coreCompactSpace_iff_forall_eq_sSup_wayBelow]
  intro U
  refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
  obtain ⟨K, hK_nhds, hKU, hK_comp⟩ := local_compact_nhds (U.isOpen.mem_nhds hxU)
  let V : Opens X := _root_.TopologicalSpace.Opens.interior K
  have hxV : x ∈ V := mem_interior_iff_mem_nhds.mpr hK_nhds
  have hVU : Order.WayBelow V U := by
    rw [PaperLib.TopologicalSpace.Opens.wayBelow_iff_finite_subcover]
    intro ι W hUW
    obtain ⟨F, hKF⟩ := hK_comp.elim_finite_subcover (fun i ↦ (W i : Set X))
      (fun i ↦ (W i).isOpen) (hKU.trans hUW)
    exact ⟨F, interior_subset.trans hKF⟩
  exact _root_.TopologicalSpace.Opens.mem_sSup.mpr ⟨V, hVU, hxV⟩

/-- **Hofmann--Lawson regular equivalence**: on a regular topological space `X`, core-compactness
is equivalent to local compactness. -/
theorem coreCompactSpace_iff_locallyCompactSpace [RegularSpace X] :
    CoreCompactSpace X ↔ LocallyCompactSpace X := by
  refine ⟨fun hcore ↦ ⟨fun x N hN ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨U₀, hU₀N, hU₀o, hxU₀⟩ := mem_nhds_iff.mp hN
  let U : Opens X := ⟨U₀, hU₀o⟩
  obtain ⟨V₀, hxV₀, hV₀U⟩ := CoreCompactSpace.exists_wayBelow_mem (U := U) hxU₀
  obtain ⟨V₁, hV₀V₁, hV₁U⟩ := hV₀U.exists_between
  have hcl_V₁ : closure (V₀ : Set X) ⊆ (V₁ : Set X) :=
    PaperLib.TopologicalSpace.Opens.closure_subset_of_wayBelow hV₀V₁
  have hV₁N : (V₁ : Set X) ⊆ N := Subset.trans hV₁U.le hU₀N
  refine ⟨closure (V₀ : Set X), mem_of_superset (V₀.isOpen.mem_nhds hxV₀) subset_closure,
    hcl_V₁.trans hV₁N, isCompact_iff_ultrafilter_le_nhds'.mpr fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨y, _, hy_nhds⟩ :=
    PaperLib.TopologicalSpace.Opens.wayBelow_iff_ultrafilter.mp hV₁U 𝒰
      (mem_of_superset h𝒰 hcl_V₁)
  refine ⟨y, ?_, hy_nhds⟩
  rw [← isClosed_closure.closure_eq, mem_closure_iff_clusterPt]
  exact ClusterPt.mono (.of_le_nhds hy_nhds) (le_principal_iff.mpr h𝒰)

end HofmannLawson

/-! ### 3. The Isbell Topology, Unconditional Splitting, and Compact-Open Comparison -/

namespace ContinuousMap

open _root_.ContinuousMap

section IsbellTopology
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]

/-- Subbasic set `N(H, W) = {f : C(X, Y) | Opens.comap f W ∈ H}` of the Isbell topology for
`H : Set (Opens X)` and `W : Opens Y`. -/
@[expose]
def isbellSubbasic (H : Set (Opens X)) (W : Opens Y) : Set C(X, Y) :=
  {f : C(X, Y) | _root_.TopologicalSpace.Opens.comap f W ∈ H}

theorem isbellSubbasic_def (H : Set (Opens X)) (W : Opens Y) :
    isbellSubbasic H W = {f : C(X, Y) | _root_.TopologicalSpace.Opens.comap f W ∈ H} := rfl

@[simp, grind =] theorem mem_isbellSubbasic_iff {H : Set (Opens X)} {W : Opens Y} {f : C(X, Y)} :
    f ∈ isbellSubbasic H W ↔ _root_.TopologicalSpace.Opens.comap f W ∈ H := Iff.rfl

/-- The *Isbell topology* `τ_Isb` on `C(X, Y)`, generated by
`PaperLib.ContinuousMap.isbellSubbasic H W` as `H` ranges over Scott-open subsets of `Opens X`
(`IsOpen[_root_.Topology.scott (Opens X) Set.univ] H`) and `W` ranges over `Opens Y`. -/
@[expose, instance_reducible]
def isbellTopology : TopologicalSpace C(X, Y) :=
  _root_.TopologicalSpace.generateFrom
    {S : Set C(X, Y) | ∃ (H : Set (Opens X))
      (_ : IsOpen[_root_.Topology.scott (Opens X) Set.univ] H)
      (W : Opens Y), S = isbellSubbasic H W}

theorem isbellTopology_def :
    (isbellTopology : TopologicalSpace C(X, Y)) =
      _root_.TopologicalSpace.generateFrom
        {S : Set C(X, Y) | ∃ (H : Set (Opens X))
          (_ : IsOpen[_root_.Topology.scott (Opens X) Set.univ] H)
          (W : Opens Y), S = isbellSubbasic H W} :=
  rfl

/-- Every `isbellSubbasic H W` with `H` Scott-open in `Opens X` is open in `isbellTopology`. -/
theorem isOpen_isbellTopology_isbellSubbasic {H : Set (Opens X)}
    (hH : IsOpen[_root_.Topology.scott (Opens X) Set.univ] H) (W : Opens Y) :
    IsOpen[isbellTopology] (isbellSubbasic H W) :=
  isOpen_generateFrom_of_mem ⟨H, hH, W, rfl⟩

/-- Compact-open subbasic sets `{f : C(X, Y) | MapsTo f S W}` coincide with Isbell subbasic sets
`isbellSubbasic (PaperLib.TopologicalSpace.Opens.openNhdsOfSet S) W`. -/
theorem setOf_mapsTo_eq_isbellSubbasic (S : Set X) (W : Opens Y) :
    {f : C(X, Y) | MapsTo f S (W : Set Y)} =
      isbellSubbasic (PaperLib.TopologicalSpace.Opens.openNhdsOfSet S) W :=
  Set.ext fun _ ↦ Iff.rfl

/-- The Isbell topology on `C(X, Y)` refines (is finer than) the compact-open topology
(`isbellTopology ≤ compactOpen`). -/
theorem isbellTopology_le_compactOpen :
    (isbellTopology : TopologicalSpace C(X, Y)) ≤ _root_.ContinuousMap.compactOpen := by
  rw [_root_.ContinuousMap.compactOpen_eq]
  refine le_generateFrom <| forall_mem_image2.2 fun K hK W hW ↦ ?_
  rw [show {f : C(X, Y) | MapsTo f K W} =
      isbellSubbasic (PaperLib.TopologicalSpace.Opens.openNhdsOfSet K) ⟨W, hW⟩ from
    setOf_mapsTo_eq_isbellSubbasic K ⟨W, hW⟩]
  exact isOpen_isbellTopology_isbellSubbasic
    (PaperLib.TopologicalSpace.Opens.isOpen_scott_openNhdsOfSet hK) ⟨W, hW⟩

/-- **Unconditional splitting of the Isbell topology**: `PaperLib.ContinuousMap.isbellTopology` is
splitting on `C(X, Y)` for arbitrary topological spaces `X` and `Y`. -/
@[simp]
theorem isSplittingTopology_isbellTopology :
    IsSplittingTopology (isbellTopology : TopologicalSpace C(X, Y)) := by
  rw [isSplittingTopology_def]
  intro T tT g hg
  rw [isbellTopology_def, continuous_generateFrom_iff]
  rintro _ ⟨H, hH, W, rfl⟩
  rw [PaperLib.Topology.isOpen_scott_univ_iff] at hH
  rcases hH with ⟨hH_up, hH_inacc⟩
  rw [isOpen_iff_forall_mem_open]
  intro t₀ ht₀
  let S : Opens T → Opens X := fun A ↦
    sSup {B : Opens X | (A : Set T) ×ˢ (B : Set X) ⊆ (Function.uncurry fun t x ↦ g t x) ⁻¹' W}
  have hS_sub : ∀ (A : Opens T) {t : T} {x : X}, t ∈ A → x ∈ S A → g t x ∈ W := by
    intro A t x htA hxS
    obtain ⟨B, hB, hxB⟩ := _root_.TopologicalSpace.Opens.mem_sSup.mp hxS
    exact hB (Set.mk_mem_prod htA hxB)
  have hS_anti : Antitone S := fun A₁ A₂ h₁₂ ↦
    sSup_le_sSup fun B hB ↦ Subset.trans (Set.prod_mono_left h₁₂) hB
  let D : Set (Opens X) := S '' {A : Opens T | t₀ ∈ A}
  have hDne : D.Nonempty := ⟨S ⊤, ⊤, trivial, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨A₁, ht₁, rfl⟩ _ ⟨A₂, ht₂, rfl⟩
    exact ⟨S (A₁ ⊓ A₂), ⟨A₁ ⊓ A₂, ⟨ht₁, ht₂⟩, rfl⟩,
      hS_anti inf_le_left, hS_anti inf_le_right⟩
  have hsSupD : sSup D = _root_.TopologicalSpace.Opens.comap (g t₀) W := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨A, ht₀A, rfl⟩ x hxS
      exact hS_sub A ht₀A hxS
    · intro x hxW
      have hopen_pre : IsOpen ((Function.uncurry fun t x ↦ g t x) ⁻¹' W) := W.isOpen.preimage hg
      obtain ⟨u, v, hu, hv, ht₀u, hxv, huv⟩ := isOpen_prod_iff.mp hopen_pre t₀ x hxW
      exact _root_.TopologicalSpace.Opens.mem_sSup.mpr ⟨S ⟨u, hu⟩, ⟨⟨u, hu⟩, ht₀u, rfl⟩,
        _root_.TopologicalSpace.Opens.mem_sSup.mpr ⟨⟨v, hv⟩, huv, hxv⟩⟩
  have hmemH : sSup D ∈ H := by
    rwa [hsSupD]
  obtain ⟨_, ⟨⟨A, ht₀A, rfl⟩, hSA_H⟩⟩ := hH_inacc hDne hDdir hmemH
  refine ⟨A, ?_, A.isOpen, ht₀A⟩
  intro t htA
  have hsub : S A ≤ _root_.TopologicalSpace.Opens.comap (g t) W := fun x hxS ↦ hS_sub A htA hxS
  exact hH_up hsub hSA_H

/-- Whenever `(X, Y)` is a locally compact pair (in particular whenever `X` is locally compact),
the Isbell topology coincides with the compact-open topology on `C(X, Y)`. -/
theorem isbellTopology_eq_compactOpen [LocallyCompactPair X Y] :
    (isbellTopology : TopologicalSpace C(X, Y)) = _root_.ContinuousMap.compactOpen :=
  le_antisymm isbellTopology_le_compactOpen
    (isConjoiningTopology_compactOpen.le_of_isSplittingTopology isSplittingTopology_isbellTopology)

/-- When `X` is core-compact, `PaperLib.ContinuousMap.isbellTopology` is conjoining on `C(X, Y)`
for every topological space `Y`. -/
theorem isConjoiningTopology_isbellTopology [CoreCompactSpace X] :
    IsConjoiningTopology (isbellTopology : TopologicalSpace C(X, Y)) := by
  rw [isConjoiningTopology_iff]
  let : TopologicalSpace C(X, Y) := isbellTopology
  rw [continuous_def]
  intro W₀ hW₀
  rw [isOpen_prod_iff]
  intro f x hfx
  let W : Opens Y := ⟨W₀, hW₀⟩
  obtain ⟨V, hxV, hVW⟩ := CoreCompactSpace.exists_wayBelow_mem
    (U := _root_.TopologicalSpace.Opens.comap f W) hfx
  refine ⟨isbellSubbasic (Order.wayBelowIoi V) W, V,
    isOpen_isbellTopology_isbellSubbasic
      (PaperLib.TopologicalSpace.Opens.isOpen_scott_wayBelowIoi V) W,
    V.isOpen, hVW, hxV, ?_⟩
  rintro ⟨h, y⟩ ⟨hh, hyV⟩
  exact hh.le hyV

/-- When `X` is core-compact, `isbellTopology` is the unique topology on `C(X, Y)` that is
simultaneously splitting and conjoining. -/
theorem eq_isbellTopology_of_isSplittingTopology_of_isConjoiningTopology [CoreCompactSpace X]
    {τ : TopologicalSpace C(X, Y)} (hs : IsSplittingTopology τ) (hc : IsConjoiningTopology τ) :
    τ = isbellTopology :=
  eq_of_isSplittingTopology_of_isConjoiningTopology hs hc
    isSplittingTopology_isbellTopology isConjoiningTopology_isbellTopology

/-- When `X` is core-compact, `isbellTopology` coincides with `splittingTopology` on `C(X, Y)`. -/
theorem isbellTopology_eq_splittingTopology [CoreCompactSpace X] :
    (isbellTopology : TopologicalSpace C(X, Y)) = splittingTopology :=
  eq_splittingTopology_of_isSplittingTopology_of_isConjoiningTopology
    isSplittingTopology_isbellTopology isConjoiningTopology_isbellTopology

end IsbellTopology
end ContinuousMap

/-! ### 4. The Day--Kelly--Isbell Five-Way Exponentiability Theorem -/

/-- Characteristic continuous map `χ_U : C(X, Prop)` into the Sierpiński space `Prop` sending
`x ↦ (x ∈ U)` for `U : Opens X`. -/
private def sierpinskiCharacteristic {X : Type*} [TopologicalSpace X] (U : Opens X) :
    C(X, Prop) :=
  ⟨fun x ↦ x ∈ U, continuous_Prop.mpr U.isOpen⟩

/-- Copy of `C(X, Prop)` carrying a fixed conjoining topology `σ`, used to form the disjoint union
in Day--Kelly `(e) ⇒ (d)` without typeclass diamonds. -/
private structure ConjoiningCopy (X : Type u) [TopologicalSpace X]
    (σ : {τ : TopologicalSpace C(X, Prop) // PaperLib.ContinuousMap.IsConjoiningTopology τ}) where
  val : C(X, Prop)

private instance instTopologicalSpaceConjoiningCopy {X : Type u} [TopologicalSpace X]
    (σ : {τ : TopologicalSpace C(X, Prop) // PaperLib.ContinuousMap.IsConjoiningTopology τ}) :
    TopologicalSpace (ConjoiningCopy X σ) where
  IsOpen U := ∃ V, σ.val.IsOpen V ∧ ConjoiningCopy.val ⁻¹' V = U
  isOpen_univ := ⟨Set.univ, σ.val.isOpen_univ, rfl⟩
  isOpen_inter _ _ := fun ⟨V₁, h₁, e₁⟩ ⟨V₂, h₂, e₂⟩ ↦
    ⟨V₁ ∩ V₂, σ.val.isOpen_inter V₁ V₂ h₁ h₂, by rw [← e₁, ← e₂]; rfl⟩
  isOpen_sUnion S hS := by
    choose V hV hVEq using hS
    refine ⟨⋃ U : S, V U.val U.property,
      σ.val.isOpen_sUnion (Set.range fun U : S ↦ V U.val U.property) ?_, ?_⟩
    · rintro _ ⟨U, rfl⟩
      exact hV U.val U.property
    · ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_sUnion, Subtype.exists]
      refine ⟨fun ⟨U, hUS, hx⟩ ↦ ⟨U, hUS, ?_⟩, fun ⟨U, hUS, hx⟩ ↦ ⟨U, hUS, ?_⟩⟩
      · rwa [← hVEq U hUS]
      · rwa [← hVEq U hUS] at hx

/-- If `C(X, Prop)` admits a splitting-and-conjoining topology, then `X` is core-compact. -/
private theorem coreCompactSpace_of_exists_splitting_conjoining_prop {X : Type u}
    [TopologicalSpace X]
    (h : ∃ τ : TopologicalSpace C(X, Prop),
      PaperLib.ContinuousMap.IsSplittingTopology τ ∧
        PaperLib.ContinuousMap.IsConjoiningTopology τ) :
    CoreCompactSpace X := by
  obtain ⟨τ, hsplit, hconj⟩ := h
  rw [coreCompactSpace_iff_forall_eq_sSup_wayBelow]
  intro U
  refine le_antisymm (fun x hxU ↦ ?_) (sSup_le fun _ hV ↦ hV.le)
  let χU : C(X, Prop) := sierpinskiCharacteristic U
  have hev : @Continuous (C(X, Prop) × X) Prop (@instTopologicalSpaceProd C(X, Prop) X τ _) _
      (fun p ↦ p.1 p.2) := PaperLib.ContinuousMap.isConjoiningTopology_iff.mp hconj
  let : TopologicalSpace C(X, Prop) := τ
  have hopen_ev : IsOpen ((fun p : C(X, Prop) × X ↦ p.1 p.2) ⁻¹' {True}) :=
    isOpen_singleton_true.preimage hev
  obtain ⟨𝒩, V₀, h𝒩_open, hV₀_open, hχ_mem, hxV₀, hprod⟩ :=
    isOpen_prod_iff.mp hopen_ev χU x (by simp [χU, sierpinskiCharacteristic, hxU])
  let V : Opens X := ⟨V₀, hV₀_open⟩
  have hVU : Order.WayBelow V U := by
    rw [Order.wayBelow_iff_sSup]
    intro D hDne hDdir hUD
    let T := Option D
    let tT : TopologicalSpace T :=
      { IsOpen := fun O ↦ (none : T) ∈ O →
          ∃ W₀ : D, ∀ W : D, W₀.val ≤ W.val → (some W : T) ∈ O
        isOpen_univ := fun _ ↦ ⟨⟨hDne.some, hDne.some_mem⟩, fun _ _ ↦ trivial⟩
        isOpen_inter := fun O₁ O₂ h₁ h₂ h12 ↦ by
          obtain ⟨W₁, hW₁⟩ := h₁ h12.1
          obtain ⟨W₂, hW₂⟩ := h₂ h12.2
          obtain ⟨W₃, hW₃, hle₁, hle₂⟩ := hDdir W₁.val W₁.property W₂.val W₂.property
          exact ⟨⟨W₃, hW₃⟩, fun W hW ↦ ⟨hW₁ W (hle₁.trans hW), hW₂ W (hle₂.trans hW)⟩⟩
        isOpen_sUnion := fun S hS ⟨O, hOS, hnone⟩ ↦ by
          obtain ⟨W₀, hW₀⟩ := hS O hOS hnone
          exact ⟨W₀, fun W hW ↦ Set.mem_sUnion.mpr ⟨O, hOS, hW₀ W hW⟩⟩ }
    let g : T → C(X, Prop) := fun t ↦
      match t with
      | none => sierpinskiCharacteristic U
      | some W => sierpinskiCharacteristic (W.val ⊓ U)
    have hg_uncurry : @Continuous (T × X) Prop (@instTopologicalSpaceProd T X tT _) _
        (Function.uncurry fun t y ↦ g t y) := by
      let : TopologicalSpace T := tT
      rw [continuous_Prop, isOpen_prod_iff]
      intro t y hty
      cases t with
      | some W =>
        have hy : y ∈ W.val ⊓ U := by simpa [g, sierpinskiCharacteristic] using hty
        refine ⟨{some W' | (W' : D) (_ : W.val ≤ W'.val)}, (W.val ⊓ U : Set X),
          ?_, (W.val ⊓ U).isOpen, ⟨W, le_rfl, rfl⟩, hy, ?_⟩
        · rintro ⟨_, _, hne⟩; cases hne
        · rintro ⟨_, _⟩ ⟨⟨_, hWW', rfl⟩, hy'⟩; exact ⟨hWW' hy'.1, hy'.2⟩
      | none =>
        have hyU : y ∈ U := by simpa [g, sierpinskiCharacteristic] using hty
        obtain ⟨W₀, hW₀D, hyW₀⟩ := Opens.mem_sSup.mp (hUD hyU)
        refine ⟨insert none {some W' | (W' : D) (_ : W₀ ≤ W')}, (W₀ ⊓ U : Set X),
          fun _ ↦ ⟨⟨W₀, hW₀D⟩, fun W hW ↦ Or.inr ⟨W, hW, rfl⟩⟩,
          (W₀ ⊓ U).isOpen, Or.inl rfl, ⟨hyW₀, hyU⟩, ?_⟩
        rintro ⟨_, _⟩ ⟨rfl | ⟨_, hW₀W', rfl⟩, hy'⟩
        · exact hy'.2
        · exact ⟨hW₀W' hy'.1, hy'.2⟩
    let : TopologicalSpace T := tT
    have hg_cont : Continuous g := hsplit.continuous_of_continuous_uncurry g hg_uncurry
    obtain ⟨W₀, hW₀⟩ := (h𝒩_open.preimage hg_cont) hχ_mem
    have hmem : g (some W₀) ∈ 𝒩 := hW₀ W₀ le_rfl
    refine ⟨W₀.val, W₀.property, fun y hyV ↦ ?_⟩
    have htrue : g (some W₀) y ∈ ({True} : Set Prop) := hprod (Set.mk_mem_prod hmem hyV)
    have hyWU : y ∈ W₀.val ⊓ U := by simpa [g, sierpinskiCharacteristic] using htrue
    exact hyWU.1
  exact Opens.mem_sSup.mpr ⟨V, hVU, hxV₀⟩

/-- **Whitehead--Day--Kelly quotient product theorem** (universe-polymorphic): if `X` is
core-compact and `q : A → B` is a quotient map between topological spaces in arbitrary universes,
then `Prod.map q id : A × X → B × X` is a quotient map. -/
theorem Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace {X : Type u} {A : Type v}
    {B : Type w} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    [CoreCompactSpace X] {q : A → B} (hq : IsQuotientMap q) :
    IsQuotientMap (Prod.map q (id : X → X)) := by
  rw [isQuotientMap_iff]
  refine ⟨?_, hq.surjective.prodMap Function.surjective_id⟩
  rw [isCoinducing_iff]
  intro U
  refine ⟨fun hpre ↦ ?_, fun hU ↦ hU.preimage (hq.continuous.prodMap continuous_id)⟩
  let f : B × X → Prop := fun p ↦ p ∈ U
  have hf_comp : Continuous (f ∘ Prod.map q (id : X → X)) := continuous_Prop.mpr hpre
  let τ : TopologicalSpace C(X, Prop) := PaperLib.ContinuousMap.isbellTopology
  have hsplit : PaperLib.ContinuousMap.IsSplittingTopology τ :=
    PaperLib.ContinuousMap.isSplittingTopology_isbellTopology
  have hconj : PaperLib.ContinuousMap.IsConjoiningTopology τ :=
    PaperLib.ContinuousMap.isConjoiningTopology_isbellTopology
  have hf_slice : ∀ b : B, Continuous fun x ↦ f (b, x) := fun b ↦ by
    obtain ⟨a, rfl⟩ := hq.surjective b
    exact hf_comp.comp (continuous_const.prodMk continuous_id)
  let gB : B → C(X, Prop) := fun b ↦ ⟨fun x ↦ f (b, x), hf_slice b⟩
  have hgA_uncurry : Continuous (Function.uncurry fun a x ↦ (gB ∘ q) a x) := hf_comp
  have hgA_cont : @Continuous A C(X, Prop) _ τ (gB ∘ q) :=
    hsplit.continuous_of_continuous_uncurry (gB ∘ q) hgA_uncurry
  have hgB_cont : @Continuous B C(X, Prop) _ τ gB := by
    let : TopologicalSpace C(X, Prop) := τ
    exact hq.continuous_iff.mpr hgA_cont
  exact continuous_Prop.mp (hconj.continuous_uncurry hgB_cont)

/-- **Day--Kelly--Isbell five-way exponentiability theorem**: for a topological space `X : Type u`,
the following five conditions are equivalent (`Prop` carries Mathlib's Sierpiński topology
`sierpinskiSpace`):
1. `X` is core-compact (`CoreCompactSpace X`);
2. for every topological space `Y : Type u`, the Isbell topology on `C(X, Y)` is conjoining;
3. the Isbell topology on `C(X, Prop)` is conjoining;
4. `C(X, Prop)` admits a topology that is simultaneously splitting and conjoining;
5. for every quotient map `q : A → B` between topological spaces in `Type u`,
   `Prod.map q id : A × X → B × X` is a quotient map. -/
theorem coreCompactSpace_tfae (X : Type u) [TopologicalSpace X] :
    List.TFAE
      [CoreCompactSpace X,
       ∀ (Y : Type u) [TopologicalSpace Y],
         PaperLib.ContinuousMap.IsConjoiningTopology
           (PaperLib.ContinuousMap.isbellTopology : TopologicalSpace C(X, Y)),
       PaperLib.ContinuousMap.IsConjoiningTopology
         (PaperLib.ContinuousMap.isbellTopology : TopologicalSpace C(X, Prop)),
       ∃ τ : TopologicalSpace C(X, Prop),
         PaperLib.ContinuousMap.IsSplittingTopology τ ∧
           PaperLib.ContinuousMap.IsConjoiningTopology τ,
       ∀ (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] {q : A → B},
         IsQuotientMap q → IsQuotientMap (Prod.map q (id : X → X))] := by
  tfae_have 1 → 2 := fun _ _ _ ↦ PaperLib.ContinuousMap.isConjoiningTopology_isbellTopology
  tfae_have 2 → 3 := fun h ↦ by
    let Y : Type u := ULift.{u} Prop
    have hY : PaperLib.ContinuousMap.IsConjoiningTopology
        (PaperLib.ContinuousMap.isbellTopology : TopologicalSpace C(X, Y)) := h Y
    let liftMap : C(X, Prop) → C(X, Y) :=
        fun f ↦ ⟨ULift.up ∘ f, continuous_uliftUp.comp f.continuous_toFun⟩
    have hlift_cont : @Continuous C(X, Prop) C(X, Y)
        PaperLib.ContinuousMap.isbellTopology PaperLib.ContinuousMap.isbellTopology liftMap := by
      rw [PaperLib.ContinuousMap.isbellTopology_def, continuous_generateFrom_iff]
      rintro _ ⟨H, hH, W, rfl⟩
      let W' : Opens Prop := ⟨ULift.up ⁻¹' (W : Set Y), W.isOpen.preimage continuous_uliftUp⟩
      exact PaperLib.ContinuousMap.isOpen_isbellTopology_isbellSubbasic hH W'
    have h_uncurry : @Continuous (C(X, Prop) × X) Y
        (@instTopologicalSpaceProd C(X, Prop) X PaperLib.ContinuousMap.isbellTopology _) _
        (Function.uncurry fun f x ↦ liftMap f x) :=
      @PaperLib.ContinuousMap.IsConjoiningTopology.continuous_uncurry X Y C(X, Prop) _ _
        PaperLib.ContinuousMap.isbellTopology PaperLib.ContinuousMap.isbellTopology
        hY liftMap hlift_cont
    rw [PaperLib.ContinuousMap.isConjoiningTopology_iff]
    let : TopologicalSpace C(X, Prop) := PaperLib.ContinuousMap.isbellTopology
    exact continuous_uliftDown.comp h_uncurry
  tfae_have 3 → 4 := fun h ↦
    ⟨PaperLib.ContinuousMap.isbellTopology,
     PaperLib.ContinuousMap.isSplittingTopology_isbellTopology, h⟩
  tfae_have 4 → 1 := coreCompactSpace_of_exists_splitting_conjoining_prop
  tfae_have 1 → 5 := fun _ _ _ _ _ _ hq ↦
    PaperLib.Topology.IsQuotientMap.prodMap_id_of_coreCompactSpace hq
  tfae_have 5 → 4 := fun hprod ↦ by
    let 𝒯 : Type u :=
      {σ : TopologicalSpace C(X, Prop) // PaperLib.ContinuousMap.IsConjoiningTopology σ}
    let σ_bot : 𝒯 := ⟨⊥, PaperLib.ContinuousMap.isConjoiningTopology_bot⟩
    let A : Type u := Σ σ : 𝒯, ConjoiningCopy X σ
    let q : A → C(X, Prop) := fun a ↦ a.2.val
    let τ_q : TopologicalSpace C(X, Prop) := _root_.TopologicalSpace.coinduced q inferInstance
    have hle_τ_q : ∀ σ : 𝒯, σ.val ≤ τ_q := fun σ U hU ↦ by
      rw [isOpen_coinduced, isOpen_sigma_iff] at hU
      obtain ⟨V, hV, hVU⟩ := hU σ
      have hUV : U = V := Set.ext fun f ↦
        ⟨fun hf ↦ by change (⟨f⟩ : ConjoiningCopy X σ) ∈ ConjoiningCopy.val ⁻¹' V; rwa [hVU],
         fun hf ↦ by have hm : (⟨f⟩ : ConjoiningCopy X σ) ∈ ConjoiningCopy.val ⁻¹' V := hf
                     rwa [hVU] at hm⟩
      exact hUV ▸ hV
    have hq_surj : Function.Surjective q := fun f ↦ ⟨⟨σ_bot, ⟨f⟩⟩, rfl⟩
    have hq_quot : @IsQuotientMap A C(X, Prop) _ τ_q q := ⟨⟨rfl⟩, hq_surj⟩
    let : TopologicalSpace C(X, Prop) := τ_q
    have hprod_quot : IsQuotientMap (Prod.map q (id : X → X)) := hprod A C(X, Prop) hq_quot
    have hconj : PaperLib.ContinuousMap.IsConjoiningTopology τ_q := by
      rw [PaperLib.ContinuousMap.isConjoiningTopology_iff, hprod_quot.continuous_iff,
        continuous_def]
      intro W hW
      rw [isOpen_prod_iff]
      rintro ⟨σ, ⟨f⟩⟩ x hfx
      have hσ : @Continuous (C(X, Prop) × X) Prop (@instTopologicalSpaceProd _ _ σ.val _) _
          (fun p ↦ p.1 p.2) := PaperLib.ContinuousMap.isConjoiningTopology_iff.mp σ.property
      have hopen_σ : @IsOpen (C(X, Prop) × X) (@instTopologicalSpaceProd _ _ σ.val _)
          ((fun p : C(X, Prop) × X ↦ p.1 p.2) ⁻¹' W) :=
        @IsOpen.preimage _ _ (@instTopologicalSpaceProd _ _ σ.val _) _ _ hσ _ hW
      obtain ⟨U, V, hU, hV, hfU, hxV, hUV⟩ :=
        (@isOpen_prod_iff C(X, Prop) X σ.val _ _).mp hopen_σ f x hfx
      let U' : Set (ConjoiningCopy X σ) := ConjoiningCopy.val ⁻¹' U
      have hU' : IsOpen U' := ⟨U, hU, rfl⟩
      refine ⟨Sigma.mk σ '' U', V, isOpenMap_sigmaMk _ hU', hV, ⟨⟨f⟩, hfU, rfl⟩, hxV, ?_⟩
      rintro ⟨⟨_, ⟨g⟩⟩, y⟩ ⟨⟨⟨g'⟩, hg'U, hgg'⟩, hyV⟩
      cases hgg'
      exact hUV (Set.mk_mem_prod hg'U hyV)
    have hsplit : PaperLib.ContinuousMap.IsSplittingTopology τ_q := by
      rw [PaperLib.ContinuousMap.isSplittingTopology_iff_convergesContinuously]
      intro f₀ ℱ hℱ
      let σ₀ : TopologicalSpace C(X, Prop) := nhdsAdjoint f₀ ℱ
      have hσ₀_conj : PaperLib.ContinuousMap.IsConjoiningTopology σ₀ := by
        rw [PaperLib.ContinuousMap.isConjoiningTopology_iff_convergesContinuously_nhds]
        intro h
        rcases eq_or_ne h f₀ with rfl | hh
        · rw [nhds_nhdsAdjoint_same]
          exact (PaperLib.ContinuousMap.convergesContinuously_pure h).sup hℱ
        · rw [nhds_nhdsAdjoint_of_ne ℱ hh]
          exact PaperLib.ContinuousMap.convergesContinuously_pure h
      exact (gc_nhds f₀ ℱ τ_q).mp (hle_τ_q ⟨σ₀, hσ₀_conj⟩)
    exact ⟨τ_q, hsplit, hconj⟩
  tfae_finish

/-- Core-compactness of `X : Type u` is equivalent to universal conjoiningness of the Isbell
topology across all targets `Y : Type u`. -/
theorem coreCompactSpace_iff_forall_isConjoiningTopology_isbellTopology {X : Type u}
    [TopologicalSpace X] :
    CoreCompactSpace X ↔
      ∀ (Y : Type u) [TopologicalSpace Y],
        PaperLib.ContinuousMap.IsConjoiningTopology
          (PaperLib.ContinuousMap.isbellTopology : TopologicalSpace C(X, Y)) :=
  (coreCompactSpace_tfae X).out 1 2

/-- Core-compactness of `X` is equivalent to conjoiningness of `isbellTopology` on `C(X, Prop)`. -/
theorem coreCompactSpace_iff_isConjoiningTopology_isbellTopology_prop {X : Type u}
    [TopologicalSpace X] :
    CoreCompactSpace X ↔
      PaperLib.ContinuousMap.IsConjoiningTopology
        (PaperLib.ContinuousMap.isbellTopology : TopologicalSpace C(X, Prop)) :=
  (coreCompactSpace_tfae X).out 1 3

/-- Core-compactness of `X` is equivalent to the existence of a splitting-and-conjoining topology
on `C(X, Prop)`. -/
theorem coreCompactSpace_iff_exists_splitting_conjoining_prop {X : Type u} [TopologicalSpace X] :
    CoreCompactSpace X ↔
      ∃ τ : TopologicalSpace C(X, Prop),
        PaperLib.ContinuousMap.IsSplittingTopology τ ∧
          PaperLib.ContinuousMap.IsConjoiningTopology τ :=
  (coreCompactSpace_tfae X).out 1 4

/-- Core-compactness of `X : Type u` is equivalent to preservation of quotient maps in `Type u`
under `(- × X)`. -/
theorem coreCompactSpace_iff_forall_isQuotientMap_prodMap_id {X : Type u} [TopologicalSpace X] :
    CoreCompactSpace X ↔
      ∀ (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] {q : A → B},
        IsQuotientMap q → IsQuotientMap (Prod.map q (id : X → X)) :=
  (coreCompactSpace_tfae X).out 1 5

/-! ### 5. Nontrivial Positive, Non-Regular, and Negative Witnesses -/

/-- `ℝ` is core-compact. -/
theorem coreCompactSpace_real : CoreCompactSpace ℝ := inferInstance

/-- The Sierpiński space `Prop` (`sierpinskiSpace`) is core-compact. -/
theorem coreCompactSpace_prop : CoreCompactSpace Prop := inferInstance

/-- The Sierpiński space `Prop` (`sierpinskiSpace`) is not regular (`¬ RegularSpace Prop`). -/
theorem not_regularSpace_prop : ¬ RegularSpace Prop := by
  intro hreg
  obtain ⟨Z, hZ_nhds, hZ_closed, hZ_sub⟩ :=
    exists_mem_nhds_isClosed_subset (isOpen_singleton_true.mem_nhds rfl)
  have hFalse_notMem : False ∉ Z := fun hF ↦ false_ne_true (hZ_sub hF)
  have hZc_nhds : Zᶜ ∈ 𝓝 False := hZ_closed.isOpen_compl.mem_nhds hFalse_notMem
  rw [nhds_false, Filter.mem_top] at hZc_nhds
  have hTrueZ : True ∈ Z := mem_of_mem_nhds hZ_nhds
  have hTrueZc : True ∈ Zᶜ := hZc_nhds.symm ▸ Set.mem_univ True
  exact hTrueZc hTrueZ

/-- The rational space `ℚ` is not locally compact. -/
theorem Rat.not_locallyCompactSpace : ¬ LocallyCompactSpace ℚ := by
  intro hlc
  obtain ⟨K, hK_nhds, _, hK_comp⟩ := local_compact_nhds (univ_mem : (univ : Set ℚ) ∈ 𝓝 (0 : ℚ))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hK_nhds
  have hK_closed : IsClosed (((↑) : ℚ → ℝ) '' K) :=
    (hK_comp.image Rat.continuous_coe_real).isClosed
  obtain ⟨k, hk⟩ := exists_nat_gt (√2 / δ)
  let m : ℕ := k + 2
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := by positivity
  let b : ℝ := √2 / m
  have hb_pos : 0 < b := div_pos (Real.sqrt_pos.mpr zero_lt_two) hm_pos
  have hb_lt_δ : b < δ := by
    have hkm : (k : ℝ) < m := by exact_mod_cast (by omega : k < m)
    have h1 : √2 / δ < m := hk.trans hkm
    have h2 : √2 < m * δ := (div_lt_iff₀ hδ).mp h1
    exact (div_lt_iff₀ hm_pos).mpr (by linarith)
  have hb_irr : Irrational b := irrational_sqrt_two.div_natCast hm_ne
  have hb_cl : b ∈ closure (((↑) : ℚ → ℝ) '' K) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r := min ε (δ - b)
    have hr : 0 < r := lt_min hε (sub_pos.mpr hb_lt_δ)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right b hr)
    have hq_pos : 0 < (q : ℝ) := hb_pos.trans hq1
    have hq_lt_δ : (q : ℝ) < δ := by
      have hr2 : r ≤ δ - b := min_le_right _ _
      linarith
    have hqK : q ∈ K := hball <| by
      rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq_pos]
      exact hq_lt_δ
    refine ⟨(q : ℝ), ⟨q, hqK, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq1), neg_sub]
    have hr1 : r ≤ ε := min_le_left _ _
    linarith
  rw [hK_closed.closure_eq] at hb_cl
  obtain ⟨q, _, hqb⟩ := hb_cl
  exact hb_irr.ne_rat q hqb.symm

/-- The rational space `ℚ` is not core-compact (`¬ CoreCompactSpace ℚ`). -/
theorem Rat.not_coreCompactSpace : ¬ CoreCompactSpace ℚ := by
  rw [coreCompactSpace_iff_locallyCompactSpace]
  exact Rat.not_locallyCompactSpace

/-- Nontrivial witness of a core-compact topological space that is not regular (`Prop` with
`sierpinskiSpace`), showing `RegularSpace X` cannot be omitted in
`coreCompactSpace_iff_locallyCompactSpace` and separating `CoreCompactSpace` from
`RegularSpace`. -/
theorem exists_nontrivial_coreCompactSpace_not_regularSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ CoreCompactSpace X ∧ ¬ RegularSpace X :=
  ⟨Prop, sierpinskiSpace, inferInstance, coreCompactSpace_prop, not_regularSpace_prop⟩

/-- Nontrivial negative witness of a regular topological space (`ℚ`) that is not core-compact. -/
theorem exists_nontrivial_not_coreCompactSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ RegularSpace X ∧ ¬ CoreCompactSpace X :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, Rat.not_coreCompactSpace⟩

end PaperLib
