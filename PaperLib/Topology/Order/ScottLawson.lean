module

public import PaperLib.Order.Frame.Regular
public import PaperLib.Topology.Order.Nachbin
public import Mathlib.Topology.Order.LawsonTopology
public import Mathlib.Topology.Sober

/-!
# Scott and Lawson Topologies on Continuous and Algebraic Posets

This module develops directed-complete preorders (`Order.IsDirectedComplete`), way-below upper
cones (`Order.wayBelowIoi`), the Gierz way-below interpolation property, canonical Scott-open bases
on continuous preorders, the Hoffmann--Lawson sobriety theorem for continuous directed-complete
posets, compact saturated sets in the Scott topology, and the compactness, Hausdorffness, and
Priestley structure of the Lawson topology on complete, continuous, and algebraic lattices.

## Main declarations

- `Order.wayBelowIoi`: the way-below upper cone `{y : P | Order.WayBelow x y}` of `x : P`, with
  upper-set, antitonicity, compact-element collapse
  (`Order.wayBelowIoi_eq_Ici_of_isCompactElement`), and order-inclusion
  (`Order.wayBelowIoi_subset_Ici`) laws.
- `Order.IsDirectedComplete`, `Order.directedSup`: directed-completeness mixin on preorders stating
  that every nonempty upward-directed subset admits a least upper bound, with complete-lattice,
  product (`Prod`, `Pi`), `PUnit`, and order-isomorphism permanence, and `[Nontrivial]` positive
  (`Set ℕ`, `Set.Icc (0 : ℝ) 1`) and negative (`ℕ`, `ℚ`) witnesses.
- `Order.WayBelow.le_of_preorder`, `Order.WayBelow.exists_between`,
  `Order.instIsContinuousPreorderOfCompleteLinearOrder`, `Nat.isCompactElement`,
  `Nat.instIsContinuousPreorder`: preorder-general inequality `WayBelow x y → x ≤ y`, the Gierz
  way-below interpolation theorem on continuous preorders, and continuity of complete linear orders
  and `ℕ`.
- `Topology.IsScott.isOpen_wayBelowIoi`, `Topology.IsScott.isTopologicalBasis_wayBelowIoi`,
  `Topology.IsScott.nhds_hasBasis_wayBelowIoi`, `Topology.IsScott.isOpen_iff_wayBelow`:
  Scott-openness of way-below cones, topological and neighborhood filter bases, and open-set
  characterization on continuous preorders.
- `Topology.IsScott.exists_unique_isGenericPoint_of_isIrreducible_isClosed`,
  `Topology.IsScott.quasiSober`, `Topology.IsScott.sInter_isOpen_superset_eq_of_isUpperSet`,
  `Topology.IsScott.exists_subset_of_directed_isCompact_isUpperSet`,
  `Topology.IsScott.isCompact_sInter_of_directed_isCompact_isUpperSet`,
  `Topology.not_quasiSober_withScott_nat`: the Hoffmann--Lawson sobriety theorem for continuous
  directed-complete posets, Scott-open neighborhood intersection for upper sets, Hofmann--Mislove
  well-filteredness and filtered compactness stability for compact upper sets, and the
  `[Nontrivial]` non-sober witness `Topology.WithScott ℕ`.
- `Topology.IsLawson.compactSpace`, `Topology.WithLawson.instCompactSpace`: unconditional Lawson
  compactness of complete lattices via Alexander's subbasis theorem.
- `Topology.IsLawson.orderClosedTopology`, `Topology.IsLawson.t2Space`,
  `Topology.IsLawson.normalSpace`, `Topology.IsLawson.isNormallyOrderedSpace`,
  `Topology.IsLawson.compact_t2_normal_normallyOrdered`, `Topology.IsLawson.compact_t2_normal`:
  Lawson order-closedness, Hausdorffness on continuous posets, and topological + Nachbin ordered
  normality on continuous complete lattices.
- `Topology.IsLawson.isClopen_Ici_of_isCompactElement`,
  `Topology.IsLawson.priestleySpace_of_isCompactlyGenerated`,
  `Topology.IsLawson.totallySeparatedSpace_of_isCompactlyGenerated`: clopenness of principal upper
  sets of compact elements and Priestley / total-disconnectedness structure on algebraic lattices.
- `Topology.lawson_eq_preorder_topology`, `Topology.instIsLawsonOfCompleteLinearOrder`,
  `Topology.WithLawson.connectedSpace_unitInterval`,
  `Topology.WithLawson.not_priestleySpace_unitInterval`,
  `Topology.WithLawson.priestleySpace_set_nat`,
  `Topology.WithLawson.totallySeparatedSpace_set_nat`: coincidence of the Lawson and order
  topologies on complete linear orders and `[Nontrivial]` witnesses contrasting
  `Set.Icc (0 : ℝ) 1` and `Set ℕ`.

## References

* Tom de Jong, *Apartness, sharp elements, and the Scott topology of domains*, arXiv:2106.05064
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter TopologicalSpace
open scoped Topology

namespace Order

section WayBelowCone
variable {P : Type*} [Preorder P]

/-- The *way-below upper cone* (or way-below filter) `{y : P | WayBelow x y}` of an element `x` in a
preorder `P`. -/
def wayBelowIoi (x : P) : Set P :=
  {y : P | WayBelow x y}

/-- Unfolding equation for `Order.wayBelowIoi`. -/
theorem wayBelowIoi_def (x : P) : wayBelowIoi x = {y : P | WayBelow x y} :=
  rfl

/-- Membership in the way-below cone `Order.wayBelowIoi x` is equivalent to `Order.WayBelow x y`. -/
@[simp, grind =]
theorem mem_wayBelowIoi_iff {x y : P} : y ∈ wayBelowIoi x ↔ WayBelow x y :=
  Iff.rfl

/-- For every `x : P`, the way-below cone `wayBelowIoi x` is an upper set. -/
theorem isUpperSet_wayBelowIoi (x : P) : IsUpperSet (wayBelowIoi x) :=
  fun _ _ hab hxa ↦ hxa.mono le_rfl hab

/-- `wayBelowIoi` is antitone: `x₁ ≤ x₂` implies `wayBelowIoi x₂ ⊆ wayBelowIoi x₁`. -/
theorem wayBelowIoi_antitone : Antitone (wayBelowIoi : P → Set P) :=
  fun _ _ h₁₂ _ h₂y ↦ h₂y.mono h₁₂ le_rfl

/-- In any preorder `P`, `WayBelow x y` implies `x ≤ y`. -/
theorem WayBelow.le_of_preorder {x y : P} (h : WayBelow x y) : x ≤ y := by
  obtain ⟨d, hd, hxd⟩ :=
    (wayBelow_iff.mp h) y ⟨y, mem_singleton y⟩ (directedOn_singleton y) isLUB_singleton le_rfl
  exact hxd.trans (mem_singleton_iff.mp hd).le

/-- Every way-below cone `wayBelowIoi x` is contained in the principal upper set `Set.Ici x`. -/
theorem wayBelowIoi_subset_Ici (x : P) : wayBelowIoi x ⊆ Ici x :=
  fun _ hxy ↦ hxy.le_of_preorder

/-- For a compact element `k`, the way-below cone `wayBelowIoi k` coincides with `Set.Ici k`. -/
@[simp]
theorem wayBelowIoi_eq_Ici_of_isCompactElement {k : P} (hk : IsCompactElement k) :
    wayBelowIoi k = Ici k :=
  Subset.antisymm (wayBelowIoi_subset_Ici k) fun _ hky ↦ hk.wayBelow_of_le hky

/-- **Gierz Way-Below Interpolation Theorem**: in any continuous preorder `P`, if `x` is way below
`z`, then there exists an intermediate element `y : P` with `WayBelow x y` and `WayBelow y z`. -/
theorem WayBelow.exists_between [IsContinuousPreorder P] {x z : P} (hxz : WayBelow x z) :
    ∃ y : P, WayBelow x y ∧ WayBelow y z := by
  obtain ⟨hne, hdir, hlub⟩ := (isContinuousPreorder_iff (P := P)).mp ‹_›
  let S : Set P := {w : P | ∃ y : P, WayBelow w y ∧ WayBelow y z}
  have hSne : S.Nonempty := by
    obtain ⟨y, hyz⟩ := hne z
    obtain ⟨w, hwy⟩ := hne y
    exact ⟨w, y, hwy, hyz⟩
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro w₁ ⟨y₁, hw₁, hy₁⟩ w₂ ⟨y₂, hw₂, hy₂⟩
    obtain ⟨y, hyz, hy₁y, hy₂y⟩ := hdir z y₁ hy₁ y₂ hy₂
    obtain ⟨w, hwy, hw₁w, hw₂w⟩ :=
      hdir y w₁ (hw₁.mono le_rfl hy₁y) w₂ (hw₂.mono le_rfl hy₂y)
    exact ⟨w, ⟨y, hwy, hyz⟩, hw₁w, hw₂w⟩
  have hSlub : IsLUB S z :=
    ⟨fun _ ⟨_, hwy, hyz⟩ ↦ hwy.le_of_preorder.trans hyz.le_of_preorder,
      fun b hb ↦ (hlub z).2 fun y hyz ↦ (hlub y).2 fun w hwy ↦ hb ⟨y, hwy, hyz⟩⟩
  obtain ⟨w, ⟨y, hwy, hyz⟩, hxw⟩ := (wayBelow_iff.mp hxz) z hSne hSdir hSlub le_rfl
  exact ⟨y, hwy.mono hxw le_rfl, hyz⟩

end WayBelowCone

section DirectedComplete

/-- A preorder `P` is *directed-complete* (a *dcpo* when `P` is a partial order) if every nonempty
upward-directed subset `D : Set P` admits a least upper bound in `P`. -/
class IsDirectedComplete (P : Type*) [Preorder P] : Prop where
  /-- Every nonempty upward-directed subset has a least upper bound. -/
  exists_isLUB : ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u : P, IsLUB D u

/-- Unfolding characterization of `Order.IsDirectedComplete`. -/
@[simp, grind =]
theorem isDirectedComplete_iff {P : Type*} [Preorder P] :
    IsDirectedComplete P ↔
      ∀ ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∃ u : P, IsLUB D u :=
  ⟨fun h ↦ h.exists_isLUB, fun h ↦ ⟨h⟩⟩

/-- Choose a least upper bound of a nonempty upward-directed subset in a directed-complete
preorder. -/
noncomputable def directedSup {P : Type*} [Preorder P] [IsDirectedComplete P] (D : Set P)
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) : P :=
  (IsDirectedComplete.exists_isLUB hne hdir).choose

/-- `Order.directedSup D hne hdir` is a least upper bound of `D`. -/
theorem isLUB_directedSup {P : Type*} [Preorder P] [IsDirectedComplete P] {D : Set P}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    IsLUB D (directedSup D hne hdir) :=
  (IsDirectedComplete.exists_isLUB hne hdir).choose_spec

/-- In a directed-complete partial order, a nonempty upward-directed subset has a unique least
upper bound. -/
theorem existsUnique_isLUB_of_directedOn {P : Type*} [PartialOrder P] [IsDirectedComplete P]
    {D : Set P} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃! u : P, IsLUB D u :=
  ⟨directedSup D hne hdir, isLUB_directedSup hne hdir,
    fun _ hu ↦ hu.unique (isLUB_directedSup hne hdir)⟩

/-- Every complete lattice is directed-complete. -/
instance instIsDirectedCompleteOfCompleteLattice {L : Type*} [CompleteLattice L] :
    IsDirectedComplete L where
  exists_isLUB D _ _ := ⟨sSup D, isLUB_sSup D⟩

/-- `PUnit` is directed-complete. -/
instance instIsDirectedCompletePUnit : IsDirectedComplete PUnit where
  exists_isLUB _ _ _ := ⟨PUnit.unit, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- A binary product of directed-complete preorders is directed-complete. -/
instance instIsDirectedCompleteProd {P Q : Type*} [Preorder P] [Preorder Q]
    [IsDirectedComplete P] [IsDirectedComplete Q] : IsDirectedComplete (P × Q) where
  exists_isLUB D hne hdir := by
    obtain ⟨u₁, hu₁⟩ := IsDirectedComplete.exists_isLUB (hne.image Prod.fst)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.1))
    obtain ⟨u₂, hu₂⟩ := IsDirectedComplete.exists_isLUB (hne.image Prod.snd)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h.2))
    refine ⟨(u₁, u₂), ⟨fun p hp ↦ ⟨hu₁.1 ⟨p, hp, rfl⟩, hu₂.1 ⟨p, hp, rfl⟩⟩, ?_⟩⟩
    rintro ⟨b₁, b₂⟩ hb
    refine ⟨hu₁.2 ?_, hu₂.2 ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hb hp).1
    · rintro _ ⟨p, hp, rfl⟩
      exact (hb hp).2

/-- An indexed product of directed-complete preorders is directed-complete. -/
instance instIsDirectedCompletePi {ι : Type*} {P : ι → Type*} [∀ i, Preorder (P i)]
    [∀ i, IsDirectedComplete (P i)] : IsDirectedComplete (∀ i, P i) where
  exists_isLUB D hne hdir := by
    choose u hu using fun i ↦ IsDirectedComplete.exists_isLUB
      (hne.image fun f : ∀ j, P j ↦ f i)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h i))
    refine ⟨u, ⟨fun f hf i ↦ (hu i).1 ⟨f, hf, rfl⟩, fun b hb i ↦ (hu i).2 ?_⟩⟩
    rintro _ ⟨f, hf, rfl⟩
    exact hb hf i

/-- Any preorder order-isomorphic to a directed-complete preorder is directed-complete. -/
theorem IsDirectedComplete.of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    [IsDirectedComplete P] (e : P ≃o Q) : IsDirectedComplete Q where
  exists_isLUB D hne hdir := by
    have hpre_ne : (e.symm '' D).Nonempty := hne.image e.symm
    have hpre_dir : DirectedOn (· ≤ ·) (e.symm '' D) :=
      directedOn_image.mpr (hdir.mono fun _ _ h ↦ e.symm.monotone h)
    obtain ⟨u, hu⟩ := IsDirectedComplete.exists_isLUB hpre_ne hpre_dir
    refine ⟨e u, ⟨fun q hq ↦ ?_, fun b hb ↦ ?_⟩⟩
    · have hmem : e.symm q ∈ e.symm '' D := ⟨q, hq, rfl⟩
      simpa using e.monotone (hu.1 hmem)
    · rw [← e.le_symm_apply]
      refine hu.2 ?_
      rintro _ ⟨q, hq, rfl⟩
      exact e.symm.monotone (hb hq)

/-- Directed-completeness is invariant under order isomorphism. -/
theorem isDirectedComplete_iff_of_orderIso {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : IsDirectedComplete P ↔ IsDirectedComplete Q :=
  ⟨fun h ↦ @IsDirectedComplete.of_orderIso P Q _ _ h e,
    fun h ↦ @IsDirectedComplete.of_orderIso Q P _ _ h e.symm⟩

/-- Positive `[Nontrivial]` witness: `Set ℕ` is a nontrivial directed-complete poset. -/
theorem isDirectedComplete_set_nat : IsDirectedComplete (Set ℕ) :=
  inferInstance

/-- Positive `[Nontrivial]` witness: the compact real unit interval `Set.Icc (0 : ℝ) 1` is a
nontrivial directed-complete poset. -/
theorem isDirectedComplete_unitInterval : IsDirectedComplete (Set.Icc (0 : ℝ) 1) :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `ℕ` is not directed-complete because `Set.univ : Set ℕ` is
nonempty and upward-directed without an upper bound. -/
theorem not_isDirectedComplete_nat : ¬ IsDirectedComplete ℕ := by
  intro h
  have hdir : DirectedOn (· ≤ ·) (univ : Set ℕ) :=
    fun m _ n _ ↦ ⟨max m n, trivial, le_max_left m n, le_max_right m n⟩
  obtain ⟨u, hu⟩ := @IsDirectedComplete.exists_isLUB ℕ _ h univ ⟨0, trivial⟩ hdir
  exact Nat.not_succ_le_self u (hu.1 trivial)

/-- Negative `[Nontrivial]` witness: `ℚ` is not directed-complete because `Set.univ : Set ℚ` is
nonempty and upward-directed without an upper bound. -/
theorem not_isDirectedComplete_rat : ¬ IsDirectedComplete ℚ := by
  intro h
  have hdir : DirectedOn (· ≤ ·) (univ : Set ℚ) :=
    fun p _ q _ ↦ ⟨max p q, trivial, le_max_left p q, le_max_right p q⟩
  obtain ⟨u, hu⟩ := @IsDirectedComplete.exists_isLUB ℚ _ h univ ⟨0, trivial⟩ hdir
  have hle : u + 1 ≤ u := hu.1 trivial
  linarith

end DirectedComplete

end Order

namespace Topology

namespace IsScott

section ContinuousPreorder
variable {P : Type*} [Preorder P] [TopologicalSpace P] [IsScott P univ]
  [Order.IsContinuousPreorder P]

/-- In a continuous preorder equipped with the Scott topology, every way-below cone
`Order.wayBelowIoi x` is Scott-open. -/
theorem isOpen_wayBelowIoi (x : P) : IsOpen (Order.wayBelowIoi x) := by
  rw [isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  refine ⟨Order.isUpperSet_wayBelowIoi x, fun D hDne hDdir u hDlub hxu ↦ ?_⟩
  obtain ⟨y, hxy, hyu⟩ := (Order.mem_wayBelowIoi_iff.mp hxu).exists_between
  obtain ⟨d, hdD, hyd⟩ := (Order.wayBelow_iff.mp hyu) u hDne hDdir hDlub le_rfl
  exact ⟨d, hdD, hxy.mono le_rfl hyd⟩

/-- In a continuous preorder equipped with the Scott topology, the family of way-below cones
`Set.range Order.wayBelowIoi` forms a topological basis. -/
theorem isTopologicalBasis_wayBelowIoi :
    IsTopologicalBasis (range (Order.wayBelowIoi : P → Set P)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun y U hyU hUopen ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact isOpen_wayBelowIoi x
  · obtain ⟨hne, hdir, hlub⟩ := (Order.isContinuousPreorder_iff (P := P)).mp ‹_›
    have hUboth := (isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hUopen
    have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
    obtain ⟨x, hxy, hxU⟩ := hUinacc (hne y) (hdir y) (hlub y) hyU
    exact ⟨Order.wayBelowIoi x, ⟨x, rfl⟩, hxy,
      (Order.wayBelowIoi_subset_Ici x).trans (hUboth.1.Ici_subset hxU)⟩

/-- In a continuous preorder equipped with the Scott topology, the Scott neighborhoods of `y : P`
have a filter basis given by `Order.wayBelowIoi x` for `Order.WayBelow x y`. -/
theorem nhds_hasBasis_wayBelowIoi (y : P) :
    (𝓝 y).HasBasis (fun x : P ↦ Order.WayBelow x y) Order.wayBelowIoi := by
  refine ⟨fun s ↦ ?_⟩
  rw [(isTopologicalBasis_wayBelowIoi (P := P)).mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hxy, hsub⟩
    exact ⟨x, hxy, hsub⟩
  · rintro ⟨x, hxy, hsub⟩
    exact ⟨Order.wayBelowIoi x, ⟨x, rfl⟩, hxy, hsub⟩

/-- Characterization of Scott-open sets in a continuous preorder: `U` is Scott-open if and only if
`U` is an upper set and every `y ∈ U` admits `x ∈ U` with `Order.WayBelow x y`. -/
theorem isOpen_iff_wayBelow {U : Set P} :
    IsOpen U ↔ IsUpperSet U ∧ ∀ y ∈ U, ∃ x ∈ U, Order.WayBelow x y := by
  constructor
  · intro hU
    obtain ⟨hne, hdir, hlub⟩ := (Order.isContinuousPreorder_iff (P := P)).mp ‹_›
    have hUboth := (isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hU
    have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
    refine ⟨hUboth.1, fun y hyU ↦ ?_⟩
    obtain ⟨x, hxy, hxU⟩ := hUinacc (hne y) (hdir y) (hlub y) hyU
    exact ⟨x, hxU, hxy⟩
  · rintro ⟨hUup, hwb⟩
    rw [(isTopologicalBasis_wayBelowIoi (P := P)).isOpen_iff]
    intro y hyU
    obtain ⟨x, hxU, hxy⟩ := hwb y hyU
    exact ⟨Order.wayBelowIoi x, ⟨x, rfl⟩, hxy,
      (Order.wayBelowIoi_subset_Ici x).trans (hUup.Ici_subset hxU)⟩

end ContinuousPreorder

section SobrietyAndCompactSaturated

/-- Any upper set `K` in a preordered space equipped with the Scott topology equals the
intersection of its Scott-open supersets. -/
theorem sInter_isOpen_superset_eq_of_isUpperSet {P : Type*} [Preorder P] [TopologicalSpace P]
    [IsScott P univ] {K : Set P} (hK : IsUpperSet K) :
    ⋂₀ {U : Set P | IsOpen U ∧ K ⊆ U} = K := by
  refine Subset.antisymm (fun y hy ↦ ?_) (subset_sInter fun _ hU ↦ hU.2)
  by_contra hyK
  have hopen : IsOpen (Iic y)ᶜ := isClosed_Iic.isOpen_compl
  have hsub : K ⊆ (Iic y)ᶜ := fun x hxK hxy ↦ hyK (hK hxy hxK)
  exact hy ((Iic y)ᶜ) ⟨hopen, hsub⟩ le_rfl

/-- **Hoffmann--Lawson Sobriety Theorem** (unique generic point form): in a continuous
directed-complete poset equipped with the Scott topology, every irreducible closed set `F` has a
unique generic point. -/
theorem exists_unique_isGenericPoint_of_isIrreducible_isClosed {P : Type*} [PartialOrder P]
    [TopologicalSpace P] [IsScott P univ] [Order.IsDirectedComplete P]
    [Order.IsContinuousPreorder P] {F : Set P} (hFirr : IsIrreducible F) (hFcl : IsClosed F) :
    ∃! x : P, IsGenericPoint x F := by
  obtain ⟨hne_wb, hdir_wb, hlub_wb⟩ := (Order.isContinuousPreorder_iff (P := P)).mp ‹_›
  have hFlower : IsLowerSet F := isLowerSet_of_isClosed hFcl
  have hFdsc : DirSupClosed F := dirSupClosed_of_isClosed hFcl
  let D : Set P := {z : P | ∃ y ∈ F, Order.WayBelow z y}
  have hDne : D.Nonempty := by
    obtain ⟨y₀, hy₀F⟩ := hFirr.nonempty
    obtain ⟨z₀, hz₀⟩ := hne_wb y₀
    exact ⟨z₀, y₀, hy₀F, hz₀⟩
  have hDsub : D ⊆ F := by
    rintro z ⟨y, hyF, hzy⟩
    exact hFlower hzy.le_of_preorder hyF
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro z₁ ⟨y₁, hy₁F, hz₁⟩ z₂ ⟨y₂, hy₂F, hz₂⟩
    have h₁ : (F ∩ Order.wayBelowIoi z₁).Nonempty := ⟨y₁, hy₁F, hz₁⟩
    have h₂ : (F ∩ Order.wayBelowIoi z₂).Nonempty := ⟨y₂, hy₂F, hz₂⟩
    obtain ⟨y, hyF, hyz₁, hyz₂⟩ :=
      hFirr.isPreirreducible (Order.wayBelowIoi z₁) (Order.wayBelowIoi z₂)
        (isOpen_wayBelowIoi z₁) (isOpen_wayBelowIoi z₂) h₁ h₂
    obtain ⟨w, hwy, hz₁w, hz₂w⟩ := hdir_wb y z₁ hyz₁ z₂ hyz₂
    exact ⟨w, ⟨y, hyF, hwy⟩, hz₁w, hz₂w⟩
  obtain ⟨x, hxlub⟩ := Order.IsDirectedComplete.exists_isLUB hDne hDdir
  have hxF : x ∈ F := hFdsc hDsub hDne hDdir hxlub
  have hgen : IsGenericPoint x F := by
    rw [isGenericPoint_def, closure_singleton]
    refine Subset.antisymm (fun y hyx ↦ hFlower hyx hxF) (fun y hyF ↦ ?_)
    exact (hlub_wb y).2 fun z hzy ↦ hxlub.1 ⟨y, hyF, hzy⟩
  exact ⟨x, hgen, fun x' hx' ↦ hx'.eq hgen⟩

/-- **Hoffmann--Lawson Sobriety Theorem**: every continuous directed-complete poset equipped with
the Scott topology is quasi-sober (and hence sober since the Scott topology on a poset is $T_0$). -/
theorem quasiSober (P : Type*) [PartialOrder P] [TopologicalSpace P] [IsScott P univ]
    [Order.IsDirectedComplete P] [Order.IsContinuousPreorder P] : QuasiSober P :=
  ⟨fun hFirr hFcl ↦ (exists_unique_isGenericPoint_of_isIrreducible_isClosed hFirr hFcl).exists⟩

/-- **Hofmann--Mislove Well-Filteredness**: in a continuous directed-complete poset equipped with
the Scott topology, if `ℱ` is a nonempty downward-directed (`DirectedOn (· ⊇ ·)`) family of compact
upper sets whose intersection `⋂₀ ℱ` is contained in a Scott-open set `U`, then some `K ∈ ℱ` is
already contained in `U`. -/
theorem exists_subset_of_directed_isCompact_isUpperSet {P : Type*} [PartialOrder P]
    [TopologicalSpace P] [IsScott P univ] [Order.IsDirectedComplete P]
    [Order.IsContinuousPreorder P] {ℱ : Set (Set P)} (hℱne : ℱ.Nonempty)
    (hℱdir : DirectedOn (· ⊇ ·) ℱ) (hℱcomp : ∀ K ∈ ℱ, IsCompact K)
    (hℱup : ∀ K ∈ ℱ, IsUpperSet K) {U : Set P} (hU : IsOpen U) (hsub : ⋂₀ ℱ ⊆ U) :
    ∃ K ∈ ℱ, K ⊆ U := by
  have hQS : QuasiSober P := quasiSober P
  by_contra! hnot
  have hmeet : ∀ K ∈ ℱ, (K ∩ Uᶜ).Nonempty :=
    fun K hK ↦ inter_compl_nonempty_iff.mpr (hnot K hK)
  let 𝒮 : Set (Set P) := {F : Set P | IsClosed F ∧ F ⊆ Uᶜ ∧ ∀ K ∈ ℱ, (K ∩ F).Nonempty}
  have hUc_mem : Uᶜ ∈ 𝒮 := ⟨hU.isClosed_compl, Subset.rfl, hmeet⟩
  have hzorn : ∃ M, M ⊆ Uᶜ ∧ Minimal (· ∈ 𝒮) M := by
    refine zorn_superset_nonempty 𝒮 (fun 𝒞 h𝒞𝒮 h𝒞chain h𝒞ne ↦ ?_) Uᶜ hUc_mem
    refine ⟨⋂₀ 𝒞, ⟨isClosed_sInter fun F hF ↦ (h𝒞𝒮 hF).1, ?_, fun K hK ↦ ?_⟩,
      fun F hF ↦ sInter_subset_of_mem hF⟩
    · obtain ⟨F₀, hF₀⟩ := h𝒞ne
      exact (sInter_subset_of_mem hF₀).trans (h𝒞𝒮 hF₀).2.1
    · have : Nonempty 𝒞 := h𝒞ne.to_subtype
      rw [sInter_eq_iInter]
      by_contra hdisj
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hdisj
      have hdir𝒞 : Directed (· ⊇ ·) (fun F : 𝒞 ↦ (F : Set P)) := fun F₁ F₂ ↦ by
        rcases h𝒞chain.total F₁.property F₂.property with h | h
        · exact ⟨F₁, Subset.rfl, h⟩
        · exact ⟨F₂, h, Subset.rfl⟩
      obtain ⟨F, hFdisj⟩ := (hℱcomp K hK).elim_directed_family_closed
        (fun F : 𝒞 ↦ (F : Set P)) (fun F ↦ (h𝒞𝒮 F.property).1) hdisj hdir𝒞
      exact not_disjoint_iff_nonempty_inter.mpr ((h𝒞𝒮 F.property).2.2 K hK) hFdisj
  obtain ⟨M, hMUc, hMmin⟩ := hzorn
  have hMmem : M ∈ 𝒮 := hMmin.prop
  obtain ⟨K₀, hK₀⟩ := hℱne
  have hMne : M.Nonempty := (hMmem.2.2 K₀ hK₀).mono inter_subset_right
  have hMirr : IsIrreducible M := by
    refine ⟨hMne, isPreirreducible_iff_isClosed_union_isClosed.mpr fun z₁ z₂ hz₁ hz₂ hMsub ↦ ?_⟩
    by_contra! hneither
    rcases hneither with ⟨hnot₁, hnot₂⟩
    have hn₁ : M ∩ z₁ ∉ 𝒮 := fun h₁ ↦ hnot₁ (by
      have heq : M ∩ z₁ = M := hMmin.eq_of_subset h₁ inter_subset_left
      exact heq ▸ inter_subset_right)
    have hn₂ : M ∩ z₂ ∉ 𝒮 := fun h₂ ↦ hnot₂ (by
      have heq : M ∩ z₂ = M := hMmin.eq_of_subset h₂ inter_subset_left
      exact heq ▸ inter_subset_right)
    have hex₁ : ∃ K₁ ∈ ℱ, ¬(K₁ ∩ (M ∩ z₁)).Nonempty := by
      by_contra! hall₁
      exact hn₁ ⟨hMmem.1.inter hz₁, inter_subset_left.trans hMmem.2.1, hall₁⟩
    have hex₂ : ∃ K₂ ∈ ℱ, ¬(K₂ ∩ (M ∩ z₂)).Nonempty := by
      by_contra! hall₂
      exact hn₂ ⟨hMmem.1.inter hz₂, inter_subset_left.trans hMmem.2.1, hall₂⟩
    obtain ⟨K₁, hK₁, hK₁empty⟩ := hex₁
    obtain ⟨K₂, hK₂, hK₂empty⟩ := hex₂
    obtain ⟨K₃, hK₃, h₃₁, h₃₂⟩ := hℱdir K₁ hK₁ K₂ hK₂
    obtain ⟨y, hyK₃, hyM⟩ := hMmem.2.2 K₃ hK₃
    rcases hMsub hyM with hyz₁ | hyz₂
    · exact hK₁empty ⟨y, h₃₁ hyK₃, hyM, hyz₁⟩
    · exact hK₂empty ⟨y, h₃₂ hyK₃, hyM, hyz₂⟩
  obtain ⟨x, hxgen⟩ := @QuasiSober.sober P _ hQS M hMirr hMmem.1
  have hxM : x ∈ M := hxgen.mem
  have hxF : x ∈ ⋂₀ ℱ := by
    intro K hK
    obtain ⟨y, hyK, hyM⟩ := hMmem.2.2 K hK
    have hyIic : y ∈ Iic x := by
      rw [← closure_singleton, hxgen.def]
      exact hyM
    exact hℱup K hK hyIic hyK
  exact hMUc hxM (hsub hxF)

/-- **Hofmann--Mislove Filtered Intersection Theorem**: in a continuous directed-complete poset
equipped with the Scott topology, the intersection `⋂₀ ℱ` of any nonempty downward-directed family
`ℱ` of compact upper sets is compact. -/
theorem isCompact_sInter_of_directed_isCompact_isUpperSet {P : Type*} [PartialOrder P]
    [TopologicalSpace P] [IsScott P univ] [Order.IsDirectedComplete P]
    [Order.IsContinuousPreorder P] {ℱ : Set (Set P)} (hℱne : ℱ.Nonempty)
    (hℱdir : DirectedOn (· ⊇ ·) ℱ) (hℱcomp : ∀ K ∈ ℱ, IsCompact K)
    (hℱup : ∀ K ∈ ℱ, IsUpperSet K) :
    IsCompact (⋂₀ ℱ) := by
  refine isCompact_of_finite_subcover fun U hUopen hcov ↦ ?_
  have hUunion : IsOpen (⋃ i, U i) := isOpen_iUnion hUopen
  obtain ⟨K, hKℱ, hKU⟩ :=
    exists_subset_of_directed_isCompact_isUpperSet hℱne hℱdir hℱcomp hℱup hUunion hcov
  obtain ⟨t, ht⟩ := (hℱcomp K hKℱ).elim_finite_subcover U hUopen hKU
  exact ⟨t, (sInter_subset_of_mem hKℱ).trans ht⟩

end SobrietyAndCompactSaturated

end IsScott

namespace WithScott

/-- `Topology.WithScott P` inherits `Nontrivial` from `P`. -/
instance instNontrivial {P : Type*} [Nontrivial P] : Nontrivial (WithScott P) :=
  ‹Nontrivial P›

/-- Partial-order instance on `Topology.WithScott P` inherited from `P`. -/
instance instPartialOrder {P : Type*} [PartialOrder P] : PartialOrder (WithScott P) :=
  ‹PartialOrder P›

/-- Directed-completeness on `Topology.WithScott P` inherited from `P`. -/
instance instIsDirectedComplete {P : Type*} [Preorder P] [Order.IsDirectedComplete P] :
    Order.IsDirectedComplete (WithScott P) :=
  ‹Order.IsDirectedComplete P›

/-- Continuous-preorder structure on `Topology.WithScott P` inherited from `P`. -/
instance instIsContinuousPreorder {P : Type*} [Preorder P] [Order.IsContinuousPreorder P] :
    Order.IsContinuousPreorder (WithScott P) :=
  ‹Order.IsContinuousPreorder P›

/-- Every continuous directed-complete poset equipped with `Topology.WithScott` is quasi-sober. -/
instance instQuasiSober {P : Type*} [PartialOrder P] [Order.IsDirectedComplete P]
    [Order.IsContinuousPreorder P] : QuasiSober (WithScott P) :=
  IsScott.quasiSober (WithScott P)

end WithScott

end Topology

namespace Nat

/-- Every natural number `n : ℕ` is a compact element of `(ℕ, ≤)`. -/
theorem isCompactElement (n : ℕ) : IsCompactElement n := by
  intro s u hne _ hlub hnu
  by_contra! hlt
  rcases n with _ | m
  · obtain ⟨x, hx⟩ := hne
    exact Nat.not_lt_zero x (hlt x hx)
  · have hu : u ≤ m := hlub.2 fun x hx ↦ Nat.le_of_lt_succ (hlt x hx)
    omega

/-- The standard linear order `(ℕ, ≤)` is a continuous preorder (every element is compact). -/
instance instIsContinuousPreorder : Order.IsContinuousPreorder ℕ where
  nonempty_wayBelow n := ⟨n, (Nat.isCompactElement n).wayBelow_of_le le_rfl⟩
  directedOn_wayBelow n _ hx _ hy :=
    ⟨n, (Nat.isCompactElement n).wayBelow_of_le le_rfl, hx.le_of_preorder, hy.le_of_preorder⟩
  isLUB_wayBelow n :=
    ⟨fun _ hx ↦ hx.le_of_preorder,
     fun _ hb ↦ hb ((Nat.isCompactElement n).wayBelow_of_le le_rfl)⟩

end Nat

namespace Topology

section NonSoberWitness

/-- On `Topology.WithScott ℕ`, the whole space `Set.univ` is irreducible because any two nonempty
Scott-open sets are upper sets and hence meet at `max m n`. -/
theorem isIrreducible_univ_withScott_nat : IsIrreducible (univ : Set (WithScott ℕ)) := by
  refine ⟨⟨WithScott.toScott 0, trivial⟩, fun U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ ↦ ?_⟩
  have hUup : IsUpperSet U := IsScott.isUpperSet_of_isOpen (D := univ) hU
  have hVup : IsUpperSet V := IsScott.isUpperSet_of_isOpen (D := univ) hV
  let z : WithScott ℕ := WithScott.toScott (max (WithScott.ofScott x) (WithScott.ofScott y))
  have hxz : x ≤ z := le_max_left (WithScott.ofScott x) (WithScott.ofScott y)
  have hyz : y ≤ z := le_max_right (WithScott.ofScott x) (WithScott.ofScott y)
  exact ⟨z, trivial, hUup hxz hxU, hVup hyz hyV⟩

/-- Negative `[Nontrivial]` witness: `Topology.WithScott ℕ` is not quasi-sober (even though `ℕ` is
an algebraic, hence continuous, poset), showing that directed-completeness cannot be omitted from
the Hoffmann--Lawson sobriety theorem. -/
theorem not_quasiSober_withScott_nat : ¬ QuasiSober (WithScott ℕ) := by
  intro hQS
  obtain ⟨x, hx⟩ := @QuasiSober.sober (WithScott ℕ) _ hQS univ
    isIrreducible_univ_withScott_nat isClosed_univ
  rw [isGenericPoint_def, IsScott.closure_singleton] at hx
  have hmem : WithScott.toScott (WithScott.ofScott x + 1) ∈ Iic x :=
    hx.symm ▸ mem_univ _
  exact Nat.not_succ_le_self (WithScott.ofScott x) hmem

end NonSoberWitness

namespace IsLawson

section CompactAndSeparation

/-- **Lawson Compactness Theorem**: every complete lattice equipped with the Lawson topology is
compact, proved via Alexander's subbasis theorem on lower-open complements `(Ici a)ᶜ` and
Scott-open sets. -/
theorem compactSpace (L : Type*) [CompleteLattice L] [TopologicalSpace L] [IsLawson L] :
    CompactSpace L := by
  let S : Set (Set L) := {s | ∃ a : L, (Ici a)ᶜ = s} ∪ {u | IsOpen[scott L univ] u}
  have hTS : ‹TopologicalSpace L› = generateFrom S := by
    calc ‹TopologicalSpace L› = lawson L := IsLawson.topology_eq_lawson (α := L)
      _ = generateFrom {s | ∃ a : L, (Ici a)ᶜ = s} ⊓
            generateFrom {u | IsOpen[scott L univ] u} := by
          rw [lawson, lower, generateFrom_setOfPred_isOpen (scott L univ)]
      _ = generateFrom S := (generateFrom_union _ _).symm
  refine compactSpace_generateFrom hTS fun P hPS hPcov ↦ ?_
  by_contra! hnofin
  let A : Set L := {a : L | (Ici a)ᶜ ∈ P}
  let ℬ : Set (Set L) := {F : Set L | Fᶜ ∈ P ∧ IsOpen[scott L univ] Fᶜ}
  have hscott : ∀ {F : Set L}, F ∈ ℬ → IsLowerSet F ∧ DirSupClosed F := by
    intro F hF
    let tS : TopologicalSpace L := scott L univ
    have hIS : @IsScott L univ _ tS := ⟨rfl⟩
    have hFcl : IsClosed[tS] F := isOpen_compl_iff.mp hF.2
    exact (@IsScott.isClosed_iff_isLowerSet_and_dirSupClosed L _ tS F hIS).mp hFcl
  have hfin_mem : ∀ (A₀ : Set L) (F : Set L),
      A₀ ⊆ A → A₀.Finite → F ∈ ℬ → sSup A₀ ∈ F := by
    intro A₀ F hA₀ hA₀fin hF
    let Q : Set (Set L) := insert Fᶜ ((fun a : L ↦ (Ici a)ᶜ) '' A₀)
    have hQP : Q ⊆ P := by
      refine insert_subset hF.1 ?_
      rintro _ ⟨a, ha, rfl⟩
      exact hA₀ ha
    have hQfin : Q.Finite := (hA₀fin.image _).insert _
    obtain ⟨w, hw⟩ := nonempty_compl.mpr (hnofin Q hQP hQfin)
    rw [mem_compl_iff, mem_sUnion, not_exists] at hw
    have hwF : w ∈ F := by
      by_contra hwF'
      exact hw Fᶜ ⟨mem_insert _ _, hwF'⟩
    have hA₀w : sSup A₀ ≤ w := sSup_le fun a ha ↦ by
      by_contra haw
      exact hw (Ici a)ᶜ ⟨mem_insert_of_mem _ ⟨a, ha, rfl⟩, haw⟩
    exact (hscott hF).1 hA₀w hwF
  let D : Set L := {u : L | ∃ A₀ : Set L, A₀ ⊆ A ∧ A₀.Finite ∧ u = sSup A₀}
  have hDne : D.Nonempty := ⟨⊥, ∅, empty_subset A, finite_empty, sSup_empty.symm⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨A₁, hA₁, hfin₁, rfl⟩ _ ⟨A₂, hA₂, hfin₂, rfl⟩
    refine ⟨sSup (A₁ ∪ A₂), ⟨A₁ ∪ A₂, union_subset hA₁ hA₂, hfin₁.union hfin₂, rfl⟩,
      sSup_le_sSup subset_union_left, sSup_le_sSup subset_union_right⟩
  have hDlub : IsLUB D (sSup A) := by
    refine ⟨?_, fun b hb ↦ sSup_le fun a ha ↦ ?_⟩
    · rintro _ ⟨A₀, hA₀, _, rfl⟩
      exact sSup_le_sSup hA₀
    · simpa only [sSup_singleton] using
        hb ⟨{a}, singleton_subset_iff.mpr ha, finite_singleton a, sSup_singleton.symm⟩
  have hxP : sSup A ∈ ⋃₀ P := hPcov ▸ mem_univ (sSup A)
  obtain ⟨W, hWP, hxW⟩ := mem_sUnion.mp hxP
  rcases hPS hWP with ⟨a, rfl⟩ | hWscott
  · exact hxW (le_sSup hWP)
  · have hWc_mem : Wᶜ ∈ ℬ := ⟨(compl_compl W).symm ▸ hWP, (compl_compl W).symm ▸ hWscott⟩
    have hDsub : D ⊆ Wᶜ := by
      rintro _ ⟨A₀, hA₀, hfin₀, rfl⟩
      exact hfin_mem A₀ Wᶜ hA₀ hfin₀ hWc_mem
    have hxWc : sSup A ∈ Wᶜ := (hscott hWc_mem).2 hDsub hDne hDdir hDlub
    exact hxWc hxW

private lemma isClosed_Ici {P : Type*} [Preorder P] [TopologicalSpace P] [IsLawson P] (a : P) :
    IsClosed (Ici a) := by
  have hcl := lawsonClosed_of_lowerClosed (Ici a) (@_root_.isClosed_Ici (WithLower P) _ _ _ a)
  rwa [WithLawson.isClosed_preimage_ofLawson, ← IsLawson.topology_eq_lawson (α := P)] at hcl

private lemma isOpen_of_isScott_of_isUpperSet {P : Type*} [Preorder P] [TopologicalSpace P]
    [IsLawson P] {s : Set P} (hup : IsUpperSet s) (hs : IsOpen (WithScott.ofScott ⁻¹' s)) :
    IsOpen s := by
  have hL := (lawsonOpen_iff_scottOpen_of_isUpperSet hup).mpr hs
  rwa [WithLawson.isOpen_preimage_ofLawson, ← IsLawson.topology_eq_lawson (α := P)] at hL

/-- Every continuous poset equipped with the Lawson topology has a closed order relation
(`OrderClosedTopology P`), separating any pair `(x, y)` with `¬ x ≤ y` by the disjoint Lawson-open
sets `Order.wayBelowIoi w` and `(Ici w)ᶜ` for a way-below witness `Order.WayBelow w x` with
`¬ w ≤ y`. -/
theorem orderClosedTopology (P : Type*) [PartialOrder P] [TopologicalSpace P] [IsLawson P]
    [Order.IsContinuousPreorder P] : OrderClosedTopology P := by
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_)⟩
  rintro ⟨x, y⟩ hnotle
  change ¬ x ≤ y at hnotle
  have hlub : IsLUB {w : P | Order.WayBelow w x} x :=
    Order.IsContinuousPreorder.isLUB_wayBelow x
  have hex : ∃ w : P, Order.WayBelow w x ∧ ¬ w ≤ y := by
    by_contra! hall
    exact hnotle (hlub.2 hall)
  obtain ⟨w, hwx, hnotwy⟩ := hex
  have hUopen : IsOpen (Order.wayBelowIoi w) :=
    isOpen_of_isScott_of_isUpperSet (Order.isUpperSet_wayBelowIoi w)
      (IsScott.isOpen_wayBelowIoi (P := WithScott P) (WithScott.toScott w))
  have hVopen : IsOpen ((Ici w)ᶜ : Set P) := (isClosed_Ici w).isOpen_compl
  refine ⟨Order.wayBelowIoi w ×ˢ (Ici w)ᶜ, ?_, hUopen.prod hVopen, ⟨hwx, hnotwy⟩⟩
  rintro ⟨a, b⟩ ⟨hwa, hnotwb⟩ hab
  exact hnotwb (hwa.le_of_preorder.trans hab)

/-- Every continuous poset equipped with the Lawson topology is Hausdorff (`T2Space`). -/
theorem t2Space (P : Type*) [PartialOrder P] [TopologicalSpace P] [IsLawson P]
    [Order.IsContinuousPreorder P] : T2Space P :=
  let _ : OrderClosedTopology P := orderClosedTopology P
  OrderClosedTopology.to_t2Space

/-- Every continuous complete lattice equipped with the Lawson topology is a normal topological
space (`NormalSpace`). -/
theorem normalSpace (L : Type*) [CompleteLattice L] [TopologicalSpace L] [IsLawson L]
    [Order.IsContinuousPreorder L] : NormalSpace L :=
  let _ : CompactSpace L := compactSpace L
  let _ : T2Space L := t2Space L
  NormalSpace.of_compactSpace_r1Space

/-- Every continuous complete lattice equipped with the Lawson topology satisfies Nachbin's ordered
normality (`Order.IsNormallyOrderedSpace`). -/
theorem isNormallyOrderedSpace (L : Type*) [CompleteLattice L] [TopologicalSpace L] [IsLawson L]
    [Order.IsContinuousPreorder L] : Order.IsNormallyOrderedSpace L :=
  let _ : CompactSpace L := compactSpace L
  let _ : OrderClosedTopology L := orderClosedTopology L
  Order.isNormallyOrderedSpace_of_compactSpace

/-- Every continuous complete lattice equipped with the Lawson topology is simultaneously compact,
Hausdorff, normal, and normally ordered. -/
theorem compact_t2_normal_normallyOrdered (L : Type*) [CompleteLattice L] [TopologicalSpace L]
    [IsLawson L] [Order.IsContinuousPreorder L] :
    CompactSpace L ∧ T2Space L ∧ NormalSpace L ∧ Order.IsNormallyOrderedSpace L :=
  ⟨compactSpace L, t2Space L, normalSpace L, isNormallyOrderedSpace L⟩

/-- Every continuous complete lattice equipped with the Lawson topology is simultaneously compact,
Hausdorff, and normal. -/
theorem compact_t2_normal (L : Type*) [CompleteLattice L] [TopologicalSpace L] [IsLawson L]
    [Order.IsContinuousPreorder L] : CompactSpace L ∧ T2Space L ∧ NormalSpace L :=
  ⟨compactSpace L, t2Space L, normalSpace L⟩

/-- In any preorder equipped with the Lawson topology, the principal upper set `Set.Ici k` of a
compact element `k` is clopen. -/
theorem isClopen_Ici_of_isCompactElement {P : Type*} [Preorder P] [TopologicalSpace P]
    [IsLawson P] {k : P} (hk : IsCompactElement k) : IsClopen (Ici k) := by
  refine ⟨isClosed_Ici k, isOpen_of_isScott_of_isUpperSet (IsUpperSet.Ici k) ?_⟩
  rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
  exact ⟨IsUpperSet.Ici (WithScott.toScott k), fun D hDne hDdir u hDlub hku ↦
    hk D u hDne hDdir hDlub hku⟩

/-- Every algebraic lattice (`CompleteLattice L` with `IsCompactlyGenerated L`) equipped with the
Lawson topology is a Priestley space (`PriestleySpace L`). -/
theorem priestleySpace_of_isCompactlyGenerated (L : Type*) [CompleteLattice L]
    [TopologicalSpace L] [IsLawson L] [IsCompactlyGenerated L] : PriestleySpace L where
  priestley {x y} hnotle := by
    have hex : ∃ k : L, IsCompactElement k ∧ k ≤ x ∧ ¬ k ≤ y := by
      by_contra! hall
      apply hnotle
      rw [← sSup_compact_le_eq x]
      exact sSup_le fun k hk ↦ hall k hk.1 hk.2
    obtain ⟨k, hk, hkx, hnotky⟩ := hex
    exact ⟨Ici k, isClopen_Ici_of_isCompactElement hk, IsUpperSet.Ici k, hkx, hnotky⟩

/-- Every algebraic lattice (`CompleteLattice L` with `IsCompactlyGenerated L`) equipped with the
Lawson topology is totally separated (`TotallySeparatedSpace L`). -/
theorem totallySeparatedSpace_of_isCompactlyGenerated (L : Type*) [CompleteLattice L]
    [TopologicalSpace L] [IsLawson L] [IsCompactlyGenerated L] : TotallySeparatedSpace L :=
  let _ : PriestleySpace L := priestleySpace_of_isCompactlyGenerated L
  PriestleySpace.toTotallySeparatedSpace

end CompactAndSeparation

end IsLawson

namespace WithLawson

/-- `Topology.WithLawson α` inherits `Nontrivial` from `α`. -/
instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (WithLawson α) :=
  ‹Nontrivial α›

/-- Partial-order instance on `Topology.WithLawson α` inherited from `α`. -/
instance instPartialOrder {α : Type*} [PartialOrder α] : PartialOrder (WithLawson α) :=
  ‹PartialOrder α›

/-- Complete-lattice instance on `Topology.WithLawson L` inherited from `L`. -/
instance instCompleteLattice {L : Type*} [CompleteLattice L] : CompleteLattice (WithLawson L) :=
  ‹CompleteLattice L›

/-- Continuous-preorder instance on `Topology.WithLawson α` inherited from `α`. -/
instance instIsContinuousPreorder {α : Type*} [Preorder α] [Order.IsContinuousPreorder α] :
    Order.IsContinuousPreorder (WithLawson α) :=
  ‹Order.IsContinuousPreorder α›

/-- Compactly-generated-lattice instance on `Topology.WithLawson L` inherited from `L`. -/
instance instIsCompactlyGenerated {L : Type*} [CompleteLattice L] [IsCompactlyGenerated L] :
    IsCompactlyGenerated (WithLawson L) :=
  ‹IsCompactlyGenerated L›

/-- Every complete lattice equipped with `Topology.WithLawson` is compact. -/
instance instCompactSpace {L : Type*} [CompleteLattice L] : CompactSpace (WithLawson L) :=
  IsLawson.compactSpace (WithLawson L)

end WithLawson

end Topology

namespace Order

/-- Every complete linear order `α` is a continuous preorder (`Order.IsContinuousPreorder α`):
any strict predecessor `z < a` is way below `a`, and if `b < a` has no intermediate element then
`a` itself is compact. -/
instance instIsContinuousPreorderOfCompleteLinearOrder {α : Type*}
    [CompleteLinearOrder α] : Order.IsContinuousPreorder α where
  nonempty_wayBelow a := ⟨⊥, Order.bot_wayBelow a⟩
  directedOn_wayBelow a _ hx _ hy := ⟨_, hx.sup_left hy, le_sup_left, le_sup_right⟩
  isLUB_wayBelow a :=
    ⟨fun _ hx ↦ hx.le, fun b hb ↦ by
      by_contra! hlt
      by_cases hd : ∃ z : α, b < z ∧ z < a
      · obtain ⟨z, hbz, hza⟩ := hd
        have hza' : Order.WayBelow z a := by
          rw [Order.wayBelow_iff_sSup]
          intro S _ _ haS
          by_contra! hno
          exact not_le_of_gt hza (haS.trans (sSup_le fun s hs ↦ (hno s hs).le))
        exact not_le_of_gt hbz (hb hza')
      · push Not at hd
        have haa : Order.WayBelow a a := by
          rw [Order.wayBelow_iff_sSup]
          intro S _ _ haS
          by_contra! hno
          have hSb : ∀ s ∈ S, s ≤ b := fun s hs ↦ by
            rcases lt_or_ge b s with hbs | hsb
            · exact absurd (hd s hbs) (not_le_of_gt (hno s hs))
            · exact hsb
          exact not_le_of_gt hlt (haS.trans (sSup_le hSb))
        exact not_le_of_gt hlt (hb haa)⟩

end Order

namespace Topology

section CompleteLinearOrderAndWitnesses

/-- On any complete linear order `α`, the Lawson topology coincides with the order topology
`Preorder.topology α`. -/
theorem lawson_eq_preorder_topology (α : Type*) [CompleteLinearOrder α] :
    lawson α = Preorder.topology α := by
  rw [lawson, IsScott.scott_eq_upper_of_completeLinearOrder, lower_inf_upper_eq_preorderTopology]

/-- Every complete linear order equipped with its order topology (`OrderTopology α`) satisfies
`Topology.IsLawson α`. -/
instance instIsLawsonOfCompleteLinearOrder {α : Type*} [CompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] : IsLawson α where
  topology_eq_lawson :=
    (OrderTopology.topology_eq_generate_intervals (α := α)).trans
      (lawson_eq_preorder_topology α).symm

namespace WithLawson

/-- Positive `[Nontrivial]` witness: on the compact real unit interval `Set.Icc (0 : ℝ) 1`, the
Lawson topology is connected (`ConnectedSpace`). -/
theorem connectedSpace_unitInterval : ConnectedSpace (WithLawson (Set.Icc (0 : ℝ) 1)) :=
  (WithLawson.homeomorph (α := Set.Icc (0 : ℝ) 1)).connectedSpace_iff.mpr inferInstance

/-- Negative `[Nontrivial]` witness: `Topology.WithLawson (Set.Icc (0 : ℝ) 1)` is a compact
Hausdorff continuous lattice that is not a Priestley space (showing that `IsCompactlyGenerated`
cannot be weakened to `Order.IsContinuousPreorder`). -/
theorem not_priestleySpace_unitInterval : ¬ PriestleySpace (WithLawson (Set.Icc (0 : ℝ) 1)) :=
  ((WithLawson.homeomorph (α := Set.Icc (0 : ℝ) 1)).priestleySpace_iff_of_map_le_iff
    fun _ _ ↦ Iff.rfl).not.mpr Order.not_priestleySpace_unitInterval

/-- Positive `[Nontrivial]` witness: on the power-set algebraic lattice `Set ℕ`, the Lawson
topology is a Priestley space. -/
theorem priestleySpace_set_nat : PriestleySpace (WithLawson (Set ℕ)) :=
  IsLawson.priestleySpace_of_isCompactlyGenerated (WithLawson (Set ℕ))

/-- Positive `[Nontrivial]` witness: on the power-set algebraic lattice `Set ℕ`, the Lawson
topology is totally separated. -/
theorem totallySeparatedSpace_set_nat : TotallySeparatedSpace (WithLawson (Set ℕ)) :=
  IsLawson.totallySeparatedSpace_of_isCompactlyGenerated (WithLawson (Set ℕ))

end WithLawson

end CompleteLinearOrderAndWitnesses

end Topology
