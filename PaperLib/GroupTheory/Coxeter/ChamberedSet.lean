module

public import PaperLib.GroupTheory.Coxeter.ParabolicLattice
public import PaperLib.GroupTheory.Coxeter.TitsCone

/-!
# Chambered Sets, Half-Spaces, Convexity, and Hyperplane Arrangements for Coxeter Systems

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B` (with no finiteness assumptions on `W` or `B`). This module develops the abstract
theory of chambered `W`-sets and their Coxeter hyperplane geometry:

1. **Chambered `W`-sets and chamber stabilizers**:
   `CoxeterSystem.ChamberedSet` bundles a left `W`-set `U` together with a fundamental chamber
   `S.fundamental : Set U` of unique orbit representatives whose stabilizers are standard parabolic
   subgroups `cs.parabolic J`. Defines chambers `S.chamber w = w • S.fundamental`, chamber unions
   `S.chamberUnion X`, facetal subsets `S.IsFacetal J`, solid (`S.IsSolid`) and walled
   (`S.IsWalled`) chambered sets, and facets `S.facet J`. Proves the parabolic stabilizer formula
   for intersections of chambers (`ChamberedSet.chamber_inter_chamber_eq_iInter` and
   `ChamberedSet.smul_eq_self_of_mem_chamber_inter`) and simple transitivity on chambers for solid
   chambered sets (`ChamberedSet.chamberUnion_subset_iff`).
2. **Half-spaces, walls, and reflection hyperplanes**:
    defines the root group subsets
   `cs.posRootGroupSet α = {w : W | cs.geometricRepresentation w⁻¹ α ∈ cs.posGeometricRoots}`
   and, for a chambered set `S`, the closed half-spaces `S.posHalfSpace α`, `S.negHalfSpace α`, and
   reflection hyperplanes `S.rootHyperplane α`. Establishes `W`-equivariance, length-comparison
   unions, fixed-point and adjacent-chamber characterizations of `S.rootHyperplane α`, and
   injectivity of `S.rootHyperplane` on `cs.posGeometricRoots` for walled chambered sets.
3. **Convexity and hyperplane arrangements**:
   defines `S.IsConvex`, `S.convexClosure`, hyperplane arrangements `S.arrangement Γ` and
   `S.coxeterArrangement`, the region equivalence relation `cs.regionEquiv Γ`, and closed regions
   `S.closedRegion Γ x`, proving complete-lattice intersection closure of convex sets and the
   half-space intersection and convexity theorems for closed regions.
4. **Canonical chambered sets and `[Nontrivial]` separation witnesses**:
   constructs the regular chambered set `cs.regularChamberedSet`, the parabolic coset chambered
   set `cs.cosetChamberedSet J`, and the Tits cone chambered set `cs.titsConeChamberedSet` (which is
   facetal for every `J : Set B`, hence both solid and walled), together with concrete separation
   witnesses on `TauCeti.permCoxeterSystem 3` and `CoxeterMatrix.infiniteDihedral`.

## Main declarations

* `CoxeterSystem.ChamberedSet`, `CoxeterSystem.ChamberedSet.chamber`,
  `CoxeterSystem.ChamberedSet.chamberUnion`, `CoxeterSystem.ChamberedSet.IsFacetal`,
  `CoxeterSystem.ChamberedSet.IsSolid`, `CoxeterSystem.ChamberedSet.IsWalled`,
  `CoxeterSystem.ChamberedSet.facet`: core chambered-set structure and operations.
* `CoxeterSystem.ChamberedSet.smul_eq_self_of_mem_chamber_inter`,
  `CoxeterSystem.ChamberedSet.chamber_inter_chamber_eq_iInter`,
  `CoxeterSystem.ChamberedSet.chamberUnion_subset_iff`,
  `CoxeterSystem.ChamberedSet.chamber_injective`: chamber intersections, pointwise parabolic
  stabilizers, and simple transitivity for solid chambered sets.
* `CoxeterSystem.posRootGroupSet`, `CoxeterSystem.ChamberedSet.posHalfSpace`,
  `CoxeterSystem.ChamberedSet.negHalfSpace`, `CoxeterSystem.ChamberedSet.rootHyperplane`,
  `CoxeterSystem.ChamberedSet.smul_posHalfSpace`,
  `CoxeterSystem.ChamberedSet.posHalfSpace_eq_iUnion_length_lt`,
  `CoxeterSystem.ChamberedSet.negHalfSpace_eq_iUnion_length_gt`,
  `CoxeterSystem.ChamberedSet.rootHyperplane_eq_fixedPoints`,
  `CoxeterSystem.ChamberedSet.rootHyperplane_eq_iUnion_inter`,
  `CoxeterSystem.ChamberedSet.rootHyperplane_injOn_posGeometricRoots`: half-space and reflection
  hyperplane theory.
* `CoxeterSystem.ChamberedSet.IsConvex`, `CoxeterSystem.ChamberedSet.convexClosure`,
  `CoxeterSystem.ChamberedSet.arrangement`, `CoxeterSystem.ChamberedSet.coxeterArrangement`,
  `CoxeterSystem.regionEquiv`, `CoxeterSystem.ChamberedSet.closedRegion`,
  `CoxeterSystem.ChamberedSet.closedRegion_eq_iInter`,
  `CoxeterSystem.ChamberedSet.isConvex_closedRegion`,
  `CoxeterSystem.ChamberedSet.chamber_subset_closedRegion_iff`: convexity, hyperplane arrangements,
  and closed regions.
* `CoxeterSystem.regularChamberedSet`, `CoxeterSystem.cosetChamberedSet`,
  `CoxeterSystem.titsConeChamberedSet`: canonical regular, parabolic coset, and Tits-cone
  chambered sets.

## References

* Matthew Dyer, Christophe Hohlweg, Susanna Fishel, Alice Mark, *Shi arrangements and low
  elements in Coxeter groups*, arXiv:2303.16569 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function
open scoped Pointwise

namespace CoxeterSystem

/-! ### Chambered `W`-sets and chamber stabilizers -/

/-- A chambered `W`-set for a Coxeter system `cs : CoxeterSystem M W`: a left `W`-set `U` equipped
with a fundamental chamber `fundamental : Set U` of unique `W`-orbit representatives whose
stabilizers are standard parabolic subgroups `cs.parabolic J`. -/
@[ext]
structure ChamberedSet {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    (cs : CoxeterSystem M W) (U : Type*) [MulAction W U] where
  /-- The fundamental chamber of the chambered `W`-set. -/
  fundamental : Set U
  /-- Every point of `U` lies in the `W`-orbit of some element of `fundamental`. -/
  exists_orbit_rep : ∀ a : U, ∃ w : W, ∃ c ∈ fundamental, w • c = a
  /-- Distinct points of `fundamental` lie in distinct `W`-orbits. -/
  orbit_rep_unique :
    ∀ ⦃c₁ c₂ : U⦄, c₁ ∈ fundamental → c₂ ∈ fundamental → ∀ w : W, w • c₁ = c₂ → c₁ = c₂
  /-- The stabilizer in `W` of every point in `fundamental` is a standard parabolic subgroup. -/
  stabilizer_eq_parabolic :
    ∀ ⦃c : U⦄, c ∈ fundamental → ∃ J : Set B, MulAction.stabilizer W c = cs.parabolic J

namespace ChamberedSet

section Basic

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] {cs : CoxeterSystem M W}
  {U : Type*} [MulAction W U] (S : ChamberedSet cs U)

/-- The chamber indexed by `w : W` in a chambered `W`-set `S`, defined as `w • S.fundamental`. -/
def chamber (w : W) : Set U :=
  w • S.fundamental

theorem chamber_def (w : W) : S.chamber w = w • S.fundamental := (rfl)

/-- The chamber indexed by `1 : W` is `S.fundamental`. -/
@[simp]
theorem chamber_one : S.chamber 1 = S.fundamental := by
  simp [chamber_def]

/-- Left multiplication translates chambers equivariantly: `S.chamber (u * v) = u • S.chamber v`. -/
theorem chamber_mul (u v : W) : S.chamber (u * v) = u • S.chamber v := by
  rw [chamber_def, chamber_def, mul_smul]

/-- Pointwise action of `u : W` on `S.chamber v` yields `S.chamber (u * v)`. -/
@[simp]
theorem smul_chamber (u v : W) : u • S.chamber v = S.chamber (u * v) :=
  (S.chamber_mul u v).symm

/-- Membership in `S.chamber w` expressed via `w⁻¹ • a ∈ S.fundamental`. -/
theorem mem_chamber_iff {w : W} {a : U} : a ∈ S.chamber w ↔ w⁻¹ • a ∈ S.fundamental :=
  Set.mem_smul_set_iff_inv_smul_mem

/-- Membership in `S.chamber w` expressed existentially. -/
theorem mem_chamber_iff_exists {w : W} {a : U} :
    a ∈ S.chamber w ↔ ∃ c ∈ S.fundamental, w • c = a :=
  Set.mem_smul_set

/-- The union `⋃ w ∈ X, S.chamber w` of chambers indexed by `X : Set W`. -/
def chamberUnion (X : Set W) : Set U :=
  ⋃ w ∈ X, S.chamber w

theorem chamberUnion_def (X : Set W) : S.chamberUnion X = ⋃ w ∈ X, S.chamber w := (rfl)

/-- Membership in `S.chamberUnion X`. -/
@[simp, grind =]
theorem mem_chamberUnion {X : Set W} {a : U} :
    a ∈ S.chamberUnion X ↔ ∃ w ∈ X, a ∈ S.chamber w := by
  simp [chamberUnion_def]

@[simp]
theorem chamberUnion_empty : S.chamberUnion ∅ = ∅ := by
  simp [chamberUnion_def]

@[simp]
theorem chamberUnion_singleton (w : W) : S.chamberUnion {w} = S.chamber w := by
  simp [chamberUnion_def]

/-- The chambers of `S` cover the entire ambient set `U`. -/
theorem iUnion_chamber_eq_univ : (⋃ w : W, S.chamber w) = Set.univ := by
  refine Set.eq_univ_of_forall fun a ↦ ?_
  obtain ⟨w, c, hc, rfl⟩ := S.exists_orbit_rep a
  exact Set.mem_iUnion.mpr ⟨w, Set.smul_mem_smul_set hc⟩

@[simp]
theorem chamberUnion_univ : S.chamberUnion Set.univ = Set.univ := by
  simpa [chamberUnion_def] using S.iUnion_chamber_eq_univ

/-- Monotonicity of `S.chamberUnion` with respect to subset inclusion. -/
theorem chamberUnion_mono {X Y : Set W} (h : X ⊆ Y) : S.chamberUnion X ⊆ S.chamberUnion Y :=
  Set.biUnion_subset_biUnion_left h

theorem chamberUnion_union (X Y : Set W) :
    S.chamberUnion (X ∪ Y) = S.chamberUnion X ∪ S.chamberUnion Y := by
  ext a
  simp only [mem_chamberUnion, Set.mem_union]
  exact ⟨fun ⟨w, hw, ha⟩ ↦ hw.elim (fun h ↦ Or.inl ⟨w, h, ha⟩) (fun h ↦ Or.inr ⟨w, h, ha⟩),
    fun h ↦ h.elim (fun ⟨w, hw, ha⟩ ↦ ⟨w, Or.inl hw, ha⟩)
      (fun ⟨w, hw, ha⟩ ↦ ⟨w, Or.inr hw, ha⟩)⟩

/-- Pointwise `W`-equivariance of `S.chamberUnion`. -/
theorem smul_chamberUnion (w : W) (X : Set W) :
    w • S.chamberUnion X = S.chamberUnion (w • X) := by
  ext a
  simp only [Set.mem_smul_set_iff_inv_smul_mem, mem_chamberUnion, S.mem_chamber_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, ha⟩
    refine ⟨w * u, ?_, ?_⟩
    · simpa [smul_eq_mul] using hu
    · simpa [mul_inv_rev, mul_smul] using ha
  · rintro ⟨v, hv, ha⟩
    have hv' : w⁻¹ • v ∈ X := by simpa [Set.mem_smul_set_iff_inv_smul_mem] using hv
    exact ⟨w⁻¹ • v, hv', by simpa [mul_inv_rev, mul_smul] using ha⟩

/-- A subset `J : Set B` is facetal for `S` if some point in `S.fundamental` has stabilizer
`cs.parabolic J`. -/
def IsFacetal (J : Set B) : Prop :=
  ∃ c ∈ S.fundamental, MulAction.stabilizer W c = cs.parabolic J

theorem isFacetal_def (J : Set B) :
    S.IsFacetal J = ∃ c ∈ S.fundamental, MulAction.stabilizer W c = cs.parabolic J := (rfl)

theorem isFacetal_iff {J : Set B} :
    S.IsFacetal J ↔ ∃ c ∈ S.fundamental, MulAction.stabilizer W c = cs.parabolic J :=
  Iff.rfl

/-- A chambered `W`-set `S` is solid if `∅` is facetal, i.e., `S.fundamental` contains a point with
trivial stabilizer. -/
def IsSolid : Prop :=
  S.IsFacetal ∅

theorem isSolid_def : S.IsSolid = S.IsFacetal ∅ := (rfl)

/-- Characterization of `S.IsSolid` in terms of a trivial-stabilizer point in `S.fundamental`. -/
theorem isSolid_iff : S.IsSolid ↔ ∃ c ∈ S.fundamental, MulAction.stabilizer W c = ⊥ := by
  simp [IsSolid, IsFacetal]

/-- A chambered `W`-set `S` is walled if every singleton `{i}` (`i : B`) is facetal. -/
def IsWalled : Prop :=
  ∀ i : B, S.IsFacetal {i}

theorem isWalled_def : S.IsWalled = ∀ i : B, S.IsFacetal {i} := (rfl)

/-- Characterization of `S.IsWalled`. -/
theorem isWalled_iff :
    S.IsWalled ↔ ∀ i : B, ∃ c ∈ S.fundamental, MulAction.stabilizer W c = cs.parabolic {i} :=
  Iff.rfl

/-- The facet of `S.fundamental` indexed by `J : Set B`, consisting of points in `S.fundamental`
whose stabilizer equals `cs.parabolic J`. -/
def facet (J : Set B) : Set U :=
  {c ∈ S.fundamental | MulAction.stabilizer W c = cs.parabolic J}

theorem facet_def (J : Set B) :
    S.facet J = {c ∈ S.fundamental | MulAction.stabilizer W c = cs.parabolic J} := (rfl)

@[simp, grind =]
theorem mem_facet {J : Set B} {c : U} :
    c ∈ S.facet J ↔ c ∈ S.fundamental ∧ MulAction.stabilizer W c = cs.parabolic J :=
  Iff.rfl

theorem facet_subset_fundamental (J : Set B) : S.facet J ⊆ S.fundamental :=
  fun _ h ↦ h.1

theorem facet_nonempty_iff {J : Set B} : (S.facet J).Nonempty ↔ S.IsFacetal J :=
  Iff.rfl

/-- Distinct index sets determine disjoint facets of `S.fundamental`. -/
theorem pairwise_disjoint_facet : Pairwise (Disjoint on S.facet) := by
  intro I J hIJ
  rw [Function.onFun, Set.disjoint_left]
  rintro c ⟨-, hI⟩ ⟨-, hJ⟩
  exact hIJ (cs.parabolic_injective (hI.symm.trans hJ))

/-- The facets `S.facet J` indexed by `J : Set B` cover `S.fundamental`. -/
theorem iUnion_facet : (⋃ J : Set B, S.facet J) = S.fundamental := by
  ext c
  simp only [Set.mem_iUnion, mem_facet]
  exact ⟨fun ⟨_, hc, _⟩ ↦ hc, fun hc ↦
    let ⟨J, hJ⟩ := S.stabilizer_eq_parabolic hc
    ⟨J, hc, hJ⟩⟩

private lemma parabolic_support_le_stabilizer_of_mem_inter {x y : W} {a : U}
    (ha : a ∈ S.chamber x ∩ S.chamber y) :
    cs.parabolic (cs.support (x⁻¹ * y)) ≤ MulAction.stabilizer W (x⁻¹ • a) := by
  obtain ⟨hax, hay⟩ := ha
  rw [S.mem_chamber_iff] at hax hay
  have hact : (y⁻¹ * x) • (x⁻¹ • a) = y⁻¹ • a := by simp [mul_smul]
  have heq : x⁻¹ • a = y⁻¹ • a := S.orbit_rep_unique hax hay (y⁻¹ * x) hact
  have hstab : x⁻¹ * y ∈ MulAction.stabilizer W (x⁻¹ • a) := by
    rw [MulAction.mem_stabilizer_iff]
    calc
      (x⁻¹ * y) • (x⁻¹ • a) = x⁻¹ • (y • (y⁻¹ • a)) := by rw [← heq, mul_smul]
      _ = x⁻¹ • a := by simp
  obtain ⟨K, hK⟩ := S.stabilizer_eq_parabolic hax
  rw [hK] at hstab ⊢
  exact cs.parabolic_mono (cs.mem_parabolic_iff_support_subset.mp hstab)

/-- Every element of the `x`-conjugate of `cs.parabolic (cs.support (x⁻¹ * y))` fixes every point
in `S.chamber x ∩ S.chamber y`. -/
theorem smul_eq_self_of_mem_chamber_inter {x y : W} {a : U}
    (ha : a ∈ S.chamber x ∩ S.chamber y) {g : W}
    (hg : g ∈ (cs.parabolic (cs.support (x⁻¹ * y))).map (MulAut.conj x).toMonoidHom) :
    g • a = a := by
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hg
  have hu_stab : u • (x⁻¹ • a) = x⁻¹ • a :=
    MulAction.mem_stabilizer_iff.mp (parabolic_support_le_stabilizer_of_mem_inter S ha hu)
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  calc
    (x * u * x⁻¹) • a = x • (u • (x⁻¹ • a)) := by simp [mul_smul]
    _ = x • (x⁻¹ • a) := by rw [hu_stab]
    _ = a := smul_inv_smul x a

/-- The intersection `S.chamber x ∩ S.chamber y` equals the intersection of `S.chamber (x * u)` as
`u` ranges over `cs.parabolic (cs.support (x⁻¹ * y))`. -/
theorem chamber_inter_chamber_eq_iInter (x y : W) :
    S.chamber x ∩ S.chamber y = ⋂ u ∈ cs.parabolic (cs.support (x⁻¹ * y)), S.chamber (x * u) := by
  refine Set.Subset.antisymm (Set.subset_iInter₂ fun u hu ↦ fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · have hu_stab : u • (x⁻¹ • a) = x⁻¹ • a :=
      MulAction.mem_stabilizer_iff.mp (parabolic_support_le_stabilizer_of_mem_inter S ha hu)
    rw [S.mem_chamber_iff, mul_inv_rev, mul_smul]
    have hinv : u⁻¹ • (x⁻¹ • a) = x⁻¹ • a := by
      simpa using congrArg (fun z ↦ u⁻¹ • z) hu_stab.symm
    rw [hinv]
    exact S.mem_chamber_iff.mp ha.1
  · rw [Set.mem_iInter₂] at ha
    refine ⟨?_, ?_⟩
    · simpa using ha 1 (one_mem _)
    · simpa using ha (x⁻¹ * y) (cs.mem_parabolic_support (x⁻¹ * y))

/-- In a solid chambered `W`-set, inclusion of chamber unions is equivalent to inclusion of index
sets. -/
theorem chamberUnion_subset_iff (hS : S.IsSolid) {X Y : Set W} :
    S.chamberUnion X ⊆ S.chamberUnion Y ↔ X ⊆ Y := by
  refine ⟨fun hsub x hx ↦ ?_, S.chamberUnion_mono⟩
  obtain ⟨c₀, hc₀, hstab⟩ := S.isSolid_iff.mp hS
  have hxmem : x • c₀ ∈ S.chamberUnion X :=
    S.mem_chamberUnion.mpr ⟨x, hx, Set.smul_mem_smul_set hc₀⟩
  obtain ⟨y, hy, c, hc, hyc⟩ := S.mem_chamberUnion.mp (hsub hxmem)
  have hact : (y⁻¹ * x) • c₀ = c := by
    rw [mul_smul, ← hyc, inv_smul_smul]
  have heq : c₀ = c := S.orbit_rep_unique hc₀ hc (y⁻¹ * x) hact
  have hmem : y⁻¹ * x ∈ MulAction.stabilizer W c₀ :=
    MulAction.mem_stabilizer_iff.mpr (hact.trans heq.symm)
  rw [hstab, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  exact hmem ▸ hy

/-- In a solid chambered `W`-set, equality of chamber unions is equivalent to equality of index
sets. -/
theorem chamberUnion_eq_iff (hS : S.IsSolid) {X Y : Set W} :
    S.chamberUnion X = S.chamberUnion Y ↔ X = Y := by
  simp only [Set.Subset.antisymm_iff, S.chamberUnion_subset_iff hS]

/-- In a solid chambered `W`-set, chambers are uniquely indexed by `W`. -/
theorem chamber_injective (hS : S.IsSolid) : Function.Injective S.chamber := by
  intro x y hxy
  have h := (S.chamberUnion_eq_iff hS (X := {x}) (Y := {y})).mp (by simpa using hxy)
  exact Set.singleton_eq_singleton_iff.mp h

/-- In a solid chambered `W`-set, `S.chamber x = S.chamber y` if and only if `x = y`. -/
theorem chamber_eq_iff (hS : S.IsSolid) {x y : W} : S.chamber x = S.chamber y ↔ x = y :=
  (S.chamber_injective hS).eq_iff

/-- In a solid chambered `W`-set, `S.chamber w ⊆ S.chamberUnion X` if and only if `w ∈ X`. -/
theorem chamber_subset_chamberUnion_iff (hS : S.IsSolid) {w : W} {X : Set W} :
    S.chamber w ⊆ S.chamberUnion X ↔ w ∈ X := by
  simpa using S.chamberUnion_subset_iff hS (X := {w}) (Y := X)

end Basic

end ChamberedSet

/-! ### Half-spaces, walls, and reflection hyperplanes -/

section HalfSpaces

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The subset `X_α = {w : W | cs.geometricRepresentation w⁻¹ α ∈ cs.posGeometricRoots}` of `W`
associated with a vector `α : B →₀ ℝ`. -/
def posRootGroupSet (α : B →₀ ℝ) : Set W :=
  {w : W | cs.geometricRepresentation w⁻¹ α ∈ cs.posGeometricRoots}

theorem posRootGroupSet_def (α : B →₀ ℝ) :
    cs.posRootGroupSet α = {w : W | cs.geometricRepresentation w⁻¹ α ∈ cs.posGeometricRoots} :=
  (rfl)

@[simp, grind =]
theorem mem_posRootGroupSet {α : B →₀ ℝ} {w : W} :
    w ∈ cs.posRootGroupSet α ↔ cs.geometricRepresentation w⁻¹ α ∈ cs.posGeometricRoots :=
  Iff.rfl

/-- For every geometric root `α`, `W` is covered by `cs.posRootGroupSet α` and
`cs.posRootGroupSet (-α)`. -/
theorem posRootGroupSet_union_neg {α : B →₀ ℝ} (hα : α ∈ cs.geometricRoots) :
    cs.posRootGroupSet α ∪ cs.posRootGroupSet (-α) = Set.univ := by
  refine Set.eq_univ_of_forall fun w ↦ ?_
  have hroot : cs.geometricRepresentation w⁻¹ α ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hα
  rcases cs.pos_or_neg_of_mem_geometricRoots hroot with hpos | hneg
  · exact Or.inl (cs.mem_posGeometricRoots.mpr ⟨hroot, hpos⟩)
  · refine Or.inr ?_
    rw [mem_posRootGroupSet, map_neg]
    exact cs.mem_posGeometricRoots.mpr ⟨cs.neg_mem_geometricRoots_iff.mpr hroot, neg_pos.mpr hneg⟩

/-- For every `α : B →₀ ℝ`, `cs.posRootGroupSet α` and `cs.posRootGroupSet (-α)` are disjoint. -/
theorem disjoint_posRootGroupSet_neg (α : B →₀ ℝ) :
    Disjoint (cs.posRootGroupSet α) (cs.posRootGroupSet (-α)) := by
  rw [Set.disjoint_left]
  intro w hpos hneg
  simp only [mem_posRootGroupSet, mem_posGeometricRoots, map_neg] at hpos hneg
  exact lt_asymm hpos.2 (neg_pos.mp hneg.2)

/-- For a geometric root `α`, the complement of `cs.posRootGroupSet α` is
`cs.posRootGroupSet (-α)`. -/
theorem compl_posRootGroupSet {α : B →₀ ℝ} (hα : α ∈ cs.geometricRoots) :
    (cs.posRootGroupSet α)ᶜ = cs.posRootGroupSet (-α) := by
  ext w
  refine ⟨fun hw ↦ ?_, fun hneg ↦ ?_⟩
  · have hmem : w ∈ cs.posRootGroupSet α ∪ cs.posRootGroupSet (-α) :=
      (cs.posRootGroupSet_union_neg hα) ▸ Set.mem_univ w
    exact hmem.resolve_left hw
  · exact (cs.disjoint_posRootGroupSet_neg α).notMem_of_mem_right hneg

/-- For a positive geometric root `α`, `w ∈ cs.posRootGroupSet α` if and only if
`α ∉ cs.rootInversions w`. -/
theorem mem_posRootGroupSet_iff_notMem_rootInversions {α : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) {w : W} :
    w ∈ cs.posRootGroupSet α ↔ α ∉ cs.rootInversions w := by
  have hroot : α ∈ cs.geometricRoots := cs.posGeometricRoots_subset_geometricRoots hα
  rw [mem_posRootGroupSet, mem_rootInversions, not_and,
    cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
      ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hroot)]
  exact ⟨fun h _ ↦ h, fun h ↦ h hα⟩

/-- For a positive geometric root `α`, `w ∈ cs.posRootGroupSet (-α)` if and only if
`α ∈ cs.rootInversions w`. -/
theorem mem_posRootGroupSet_neg_iff_mem_rootInversions {α : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) {w : W} :
    w ∈ cs.posRootGroupSet (-α) ↔ α ∈ cs.rootInversions w := by
  rw [mem_posRootGroupSet, map_neg, cs.neg_mem_posGeometricRoots_iff, mem_rootInversions]
  exact (and_iff_right hα).symm

/-- The identity `1` belongs to `cs.posRootGroupSet α` for every positive geometric root `α`. -/
theorem one_mem_posRootGroupSet {α : B →₀ ℝ} (hα : α ∈ cs.posGeometricRoots) :
    1 ∈ cs.posRootGroupSet α := by
  simpa using hα

/-- Length characterization of `cs.posRootGroupSet α.1` for a positive geometric root `α`:
`w ∈ cs.posRootGroupSet α.1` if and only if `cs.length w < cs.length (s_α * w)`. -/
theorem mem_posRootGroupSet_iff_length_lt (α : cs.posGeometricRoots) (w : W) :
    w ∈ cs.posRootGroupSet α.val ↔
        cs.length w < cs.length ((cs.reflectionOfPosRoot α).val * w) := by
  rw [cs.mem_posRootGroupSet_iff_notMem_rootInversions α.property,
    ← cs.mem_leftInversions_reflectionOfPosRoot_iff w α, mem_leftInversions, IsLeftInversion,
    not_and, not_lt]
  have ht : cs.IsReflection (cs.reflectionOfPosRoot α).val := (cs.reflectionOfPosRoot α).property
  refine ⟨fun h ↦ lt_of_le_of_ne (h ht) (ht.length_mul_right_ne w).symm, fun h _ ↦ h.le⟩

/-- Length characterization of `cs.posRootGroupSet (-α.1)` for a positive geometric root `α`:
`w ∈ cs.posRootGroupSet (-α.1)` if and only if `cs.length (s_α * w) < cs.length w`. -/
theorem mem_posRootGroupSet_neg_iff_length_lt (α : cs.posGeometricRoots) (w : W) :
    w ∈ cs.posRootGroupSet (-α.val) ↔
      cs.length ((cs.reflectionOfPosRoot α).val * w) < cs.length w := by
  rw [cs.mem_posRootGroupSet_neg_iff_mem_rootInversions α.property,
    ← cs.mem_leftInversions_reflectionOfPosRoot_iff w α, mem_leftInversions, IsLeftInversion]
  exact and_iff_right (cs.reflectionOfPosRoot α).property

/-- Equivariance of `cs.posRootGroupSet` under `cs.geometricRepresentation`. -/
theorem posRootGroupSet_geometricRepresentation (w : W) (α : B →₀ ℝ) :
    cs.posRootGroupSet (cs.geometricRepresentation w α) = w • cs.posRootGroupSet α := by
  ext u
  simp only [mem_posRootGroupSet, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
    mul_inv_rev, inv_inv, ← mul_apply_eq_comp, ← map_mul]

end HalfSpaces

namespace ChamberedSet

section Hyperplanes

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W] {cs : CoxeterSystem M W}
  {U : Type*} [MulAction W U] (S : ChamberedSet cs U)

/-- The closed positive half-space `H_α^+ = S.chamberUnion (cs.posRootGroupSet α)` associated with
`α : B →₀ ℝ`. -/
def posHalfSpace (α : B →₀ ℝ) : Set U :=
  S.chamberUnion (cs.posRootGroupSet α)

/-- The closed negative half-space `H_α^- = S.posHalfSpace (-α)` associated with `α : B →₀ ℝ`. -/
noncomputable def negHalfSpace (α : B →₀ ℝ) : Set U :=
  S.posHalfSpace (-α)

/-- The reflection hyperplane (wall) `H_α = S.posHalfSpace α ∩ S.negHalfSpace α` associated with
`α : B →₀ ℝ`. -/
noncomputable def rootHyperplane (α : B →₀ ℝ) : Set U :=
  S.posHalfSpace α ∩ S.negHalfSpace α

theorem posHalfSpace_def (α : B →₀ ℝ) :
    S.posHalfSpace α = S.chamberUnion (cs.posRootGroupSet α) := (rfl)

theorem negHalfSpace_def (α : B →₀ ℝ) :
    S.negHalfSpace α = S.posHalfSpace (-α) := (rfl)

theorem rootHyperplane_def (α : B →₀ ℝ) :
    S.rootHyperplane α = S.posHalfSpace α ∩ S.negHalfSpace α := (rfl)

theorem mem_posHalfSpace {α : B →₀ ℝ} {a : U} :
    a ∈ S.posHalfSpace α ↔ ∃ w ∈ cs.posRootGroupSet α, a ∈ S.chamber w :=
  S.mem_chamberUnion

theorem mem_negHalfSpace {α : B →₀ ℝ} {a : U} :
    a ∈ S.negHalfSpace α ↔ ∃ w ∈ cs.posRootGroupSet (-α), a ∈ S.chamber w :=
  S.mem_chamberUnion

theorem mem_rootHyperplane {α : B →₀ ℝ} {a : U} :
    a ∈ S.rootHyperplane α ↔ a ∈ S.posHalfSpace α ∧ a ∈ S.negHalfSpace α :=
  Iff.rfl

@[simp]
theorem rootHyperplane_neg (α : B →₀ ℝ) : S.rootHyperplane (-α) = S.rootHyperplane α := by
  simp [rootHyperplane_def, negHalfSpace_def, Set.inter_comm]

/-- For any geometric root `α`, the two closed half-spaces `S.posHalfSpace α` and
`S.negHalfSpace α` cover `U`. -/
theorem posHalfSpace_union_negHalfSpace {α : B →₀ ℝ} (hα : α ∈ cs.geometricRoots) :
    S.posHalfSpace α ∪ S.negHalfSpace α = Set.univ := by
  rw [posHalfSpace_def, negHalfSpace_def, posHalfSpace_def, ← S.chamberUnion_union,
    cs.posRootGroupSet_union_neg hα, S.chamberUnion_univ]

/-- Equivariance of closed positive half-spaces under the `W`-action. -/
theorem smul_posHalfSpace (w : W) (α : B →₀ ℝ) :
    w • S.posHalfSpace α = S.posHalfSpace (cs.geometricRepresentation w α) := by
  rw [posHalfSpace_def, posHalfSpace_def, S.smul_chamberUnion,
    cs.posRootGroupSet_geometricRepresentation]

/-- Equivariance of closed negative half-spaces under the `W`-action. -/
theorem smul_negHalfSpace (w : W) (α : B →₀ ℝ) :
    w • S.negHalfSpace α = S.negHalfSpace (cs.geometricRepresentation w α) := by
  rw [negHalfSpace_def, negHalfSpace_def, S.smul_posHalfSpace, map_neg]

/-- Equivariance of reflection hyperplanes under the `W`-action. -/
theorem smul_rootHyperplane (w : W) (α : B →₀ ℝ) :
    w • S.rootHyperplane α = S.rootHyperplane (cs.geometricRepresentation w α) := by
  rw [rootHyperplane_def, rootHyperplane_def, Set.smul_set_inter, S.smul_posHalfSpace,
    S.smul_negHalfSpace]

/-- Length-comparison union formula for `S.posHalfSpace α.1` when `α : cs.posGeometricRoots`. -/
theorem posHalfSpace_eq_iUnion_length_lt (α : cs.posGeometricRoots) :
    S.posHalfSpace α.val =
      ⋃ w ∈ {w : W | cs.length w < cs.length
          ((cs.reflectionOfPosRoot α).val * w)}, S.chamber w := by
  rw [posHalfSpace_def, chamberUnion_def]
  simp_rw [cs.mem_posRootGroupSet_iff_length_lt α]
  rfl

/-- Length-comparison union formula for `S.negHalfSpace α.1` when `α : cs.posGeometricRoots`. -/
theorem negHalfSpace_eq_iUnion_length_gt (α : cs.posGeometricRoots) :
    S.negHalfSpace α.val =
      ⋃ w ∈ {w : W | cs.length
          ((cs.reflectionOfPosRoot α).val * w) < cs.length w}, S.chamber w := by
  rw [negHalfSpace_def, posHalfSpace_def, chamberUnion_def]
  simp_rw [cs.mem_posRootGroupSet_neg_iff_length_lt α]
  rfl

/-- For every positive geometric root `α`, the fundamental chamber `S.fundamental` is contained in
`S.posHalfSpace α.1`. -/
theorem fundamental_subset_posHalfSpace (α : cs.posGeometricRoots) :
    S.fundamental ⊆ S.posHalfSpace α.val := by
  rw [← S.chamber_one, ← S.chamberUnion_singleton, posHalfSpace_def]
  exact S.chamberUnion_mono (Set.singleton_subset_iff.mpr (cs.one_mem_posRootGroupSet α.property))

private lemma exists_step_of_not_zero_of_pos {P : ℕ → Prop} :
    ∀ n : ℕ, ¬ P 0 → P n → ∃ k < n, ¬ P k ∧ P (k + 1)
  | 0, h0, hn => absurd hn h0
  | n + 1, h0, hn => by
    by_cases hpn : P n
    · obtain ⟨k, hk, h1, h2⟩ := exists_step_of_not_zero_of_pos n h0 hpn
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, hpn, hn⟩

private lemma fixedPoints_subset_iUnion_inter (α : cs.posGeometricRoots) :
    {a : U | (cs.reflectionOfPosRoot α).val • a = a} ⊆
      ⋃ w : W, S.chamber w ∩ S.chamber ((cs.reflectionOfPosRoot α).val * w) := by
  intro a ha
  rw [Set.mem_ofPred_eq] at ha
  obtain ⟨w, c, hc, rfl⟩ := S.exists_orbit_rep a
  refine Set.mem_iUnion.mpr ⟨w, Set.smul_mem_smul_set hc, ?_⟩
  rw [S.chamber_def, mul_smul]
  exact Set.mem_smul_set.mpr ⟨w • c, Set.smul_mem_smul_set hc, ha⟩

private lemma iUnion_inter_subset_rootHyperplane (α : cs.posGeometricRoots) :
    (⋃ w : W, S.chamber w ∩ S.chamber ((cs.reflectionOfPosRoot α).val * w)) ⊆
      S.rootHyperplane α.val := by
  set t := (cs.reflectionOfPosRoot α).val
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot α).property
  intro a ha
  obtain ⟨w, haw, hatw⟩ := Set.mem_iUnion.mp ha
  have htw_eq : (cs.reflectionOfPosRoot α).val * (t * w) = w := by
    change t * (t * w) = w
    rw [← mul_assoc, ht.mul_self, one_mul]
  rcases lt_or_gt_of_ne (ht.length_mul_right_ne w) with hlt | hlt
  · have hlt' : cs.length (t * w) < cs.length ((cs.reflectionOfPosRoot α).val * (t * w)) := by
      simpa only [htw_eq] using hlt
    exact ⟨S.mem_posHalfSpace.mpr
        ⟨t * w, (cs.mem_posRootGroupSet_iff_length_lt α (t * w)).mpr hlt', hatw⟩,
      S.mem_negHalfSpace.mpr ⟨w, (cs.mem_posRootGroupSet_neg_iff_length_lt α w).mpr hlt, haw⟩⟩
  · have hlt' : cs.length ((cs.reflectionOfPosRoot α).val * (t * w)) < cs.length (t * w) := by
      simpa only [htw_eq] using hlt
    exact ⟨S.mem_posHalfSpace.mpr ⟨w, (cs.mem_posRootGroupSet_iff_length_lt α w).mpr hlt, haw⟩,
      S.mem_negHalfSpace.mpr
        ⟨t * w, (cs.mem_posRootGroupSet_neg_iff_length_lt α (t * w)).mpr hlt', hatw⟩⟩

/-- The reflection hyperplane `S.rootHyperplane α.1` coincides with the fixed-point set of the
reflection `(cs.reflectionOfPosRoot α).1` acting on `U`. -/
theorem rootHyperplane_eq_fixedPoints (α : cs.posGeometricRoots) :
    S.rootHyperplane α.val = {a : U | (cs.reflectionOfPosRoot α).val • a = a} := by
  set t := (cs.reflectionOfPosRoot α).val
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot α).property
  have h3 : S.rootHyperplane α.val ⊆ {a : U | t • a = a} := by
    rintro a ⟨hapos, haneg⟩
    rw [Set.mem_ofPred_eq]
    obtain ⟨x, hx, hax⟩ := S.mem_posHalfSpace.mp hapos
    obtain ⟨y, hy, hay⟩ := S.mem_negHalfSpace.mp haneg
    obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (x⁻¹ * y)
    let P : ℕ → Prop := fun k ↦ cs.length (t * (x * cs.wordProd (ω.take k))) <
      cs.length (x * cs.wordProd (ω.take k))
    have hP0 : ¬ P 0 := by
      simp only [P, List.take_zero, cs.wordProd_nil, mul_one, not_lt]
      exact ((cs.mem_posRootGroupSet_iff_length_lt α x).mp hx).le
    have hPn : P ω.length := by
      have htake : ω.take ω.length = ω := List.take_of_length_le le_rfl
      have hxy : x * cs.wordProd ω = y := by rw [← hprod, mul_inv_cancel_left]
      simp only [P, htake, hxy]
      exact (cs.mem_posRootGroupSet_neg_iff_length_lt α y).mp hy
    obtain ⟨k, hk, hPk, hPk1⟩ := exists_step_of_not_zero_of_pos ω.length hP0 hPn
    set u := cs.wordProd (ω.take k)
    set z := x * u
    set i := ω[k]
    have htake1 : ω.take (k + 1) = ω.take k ++ [i] := List.take_succ_eq_append_getElem hk
    have hz1 : x * cs.wordProd (ω.take (k + 1)) = z * cs.simple i := by
      rw [htake1, cs.wordProd_append, cs.wordProd_singleton, mul_assoc]
    have ht_not_mem : t ∉ cs.leftInversions z := fun hmem ↦
      hPk ((cs.mem_leftInversions.mp hmem).2)
    have ht_mem : t ∈ cs.leftInversions (z * cs.simple i) :=
      cs.mem_leftInversions.mpr ⟨ht, hz1 ▸ hPk1⟩
    have hcocycle : cs.leftInversions (z * cs.simple i) =
        symmDiff (cs.leftInversions z) {z * cs.simple i * z⁻¹} := by
      rw [cs.leftInversions_mul z (cs.simple i), cs.leftInversions_simple, Set.image_singleton]
    rw [hcocycle, Set.mem_symmDiff, Set.mem_singleton_iff] at ht_mem
    have ht_eq : t = z * cs.simple i * z⁻¹ := by
      rcases ht_mem with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h ht_not_mem
      · exact h
    have hsupp : cs.support (x⁻¹ * y) = {j : B | j ∈ ω} := by
      rw [hprod, cs.support_eq_setOf_mem_of_isReduced hω]
    have hu_mem : u ∈ cs.parabolic (cs.support (x⁻¹ * y)) := by
      rw [hsupp]
      exact cs.wordProd_mem_parabolic fun j hj ↦ List.mem_of_mem_take hj
    have hi_mem : cs.simple i ∈ cs.parabolic (cs.support (x⁻¹ * y)) := by
      rw [hsupp]
      exact cs.simple_mem_parabolic (List.getElem_mem hk)
    have hconj_mem : u * cs.simple i * u⁻¹ ∈ cs.parabolic (cs.support (x⁻¹ * y)) :=
      mul_mem (mul_mem hu_mem hi_mem) (inv_mem hu_mem)
    have ht_conj : t ∈ (cs.parabolic (cs.support (x⁻¹ * y))).map (MulAut.conj x).toMonoidHom := by
      refine Subgroup.mem_map.mpr ⟨u * cs.simple i * u⁻¹, hconj_mem, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ht_eq, z]
      group
    exact S.smul_eq_self_of_mem_chamber_inter ⟨hax, hay⟩ ht_conj
  exact Set.Subset.antisymm h3
    ((fixedPoints_subset_iUnion_inter S α).trans (iUnion_inter_subset_rootHyperplane S α))

/-- The reflection hyperplane `S.rootHyperplane α.1` equals the union of
`S.chamber w ∩ S.chamber (s_α * w)` over all `w : W`. -/
theorem rootHyperplane_eq_iUnion_inter (α : cs.posGeometricRoots) :
    S.rootHyperplane α.val =
        ⋃ w : W, S.chamber w ∩ S.chamber ((cs.reflectionOfPosRoot α).val * w) :=
  Set.Subset.antisymm
    (S.rootHyperplane_eq_fixedPoints α ▸ fixedPoints_subset_iUnion_inter S α)
    (iUnion_inter_subset_rootHyperplane S α)

private lemma mem_parabolic_singleton_iff (cs : CoxeterSystem M W) {i : B} {u : W} :
    u ∈ cs.parabolic {i} ↔ u = 1 ∨ u = cs.simple i := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hu
    clear hu
    induction ω with
    | nil => exact Or.inl cs.wordProd_nil
    | cons j ω ih =>
      have hj : j = i := hω j List.mem_cons_self
      subst hj
      rw [cs.wordProd_cons]
      rcases ih (fun k hk ↦ hω k (List.mem_cons_of_mem j hk)) with h1 | hs
      · exact Or.inr (by rw [h1, mul_one])
      · exact Or.inl (by rw [hs, cs.simple_mul_simple_self])
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact cs.simple_mem_parabolic (Set.mem_singleton i)

/-- In a walled chambered `W`-set, distinct positive geometric roots determine distinct reflection
hyperplanes. -/
theorem rootHyperplane_injOn_posGeometricRoots (hS : S.IsWalled) {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) :
    S.rootHyperplane α = S.rootHyperplane β ↔ α = β := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hα_root : α ∈ cs.geometricRoots := cs.posGeometricRoots_subset_geometricRoots hα
  have hβ_root : β ∈ cs.geometricRoots := cs.posGeometricRoots_subset_geometricRoots hβ
  obtain ⟨w, i, hwi⟩ := cs.mem_geometricRoots.mp hα_root
  obtain ⟨c, hc, hstab⟩ := hS i
  have hsi_fix : cs.simple i • c = c := by
    rw [← MulAction.mem_stabilizer_iff, hstab]
    exact cs.simple_mem_parabolic (Set.mem_singleton i)
  have hc_mem_i : c ∈ S.rootHyperplane (Finsupp.single i 1) := by
    rw [S.rootHyperplane_eq_fixedPoints ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩,
      Set.mem_ofPred_eq, cs.reflectionOfPosRoot_single]
    exact hsi_fix
  have hα_inv : cs.geometricRepresentation w⁻¹ α = Finsupp.single i 1 := by
    calc
      cs.geometricRepresentation w⁻¹ α =
          cs.geometricRepresentation w⁻¹ (cs.geometricRepresentation w (Finsupp.single i 1)) := by
        rw [hwi]
      _ = Finsupp.single i 1 := by simp [← mul_apply_eq_comp, ← map_mul]
  have hhyp_eq : S.rootHyperplane (Finsupp.single i 1) =
      S.rootHyperplane (cs.geometricRepresentation w⁻¹ β) := by
    rw [← hα_inv, ← S.smul_rootHyperplane w⁻¹ α, heq, S.smul_rootHyperplane w⁻¹ β]
  have hc_mem_β' : c ∈ S.rootHyperplane (cs.geometricRepresentation w⁻¹ β) :=
    hhyp_eq ▸ hc_mem_i
  have hβ'_root : cs.geometricRepresentation w⁻¹ β ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr hβ_root
  rcases cs.pos_or_neg_of_mem_geometricRoots hβ'_root with hpos | hneg
  · set β' : cs.posGeometricRoots :=
      ⟨cs.geometricRepresentation w⁻¹ β, cs.mem_posGeometricRoots.mpr ⟨hβ'_root, hpos⟩⟩
    have hfix : (cs.reflectionOfPosRoot β').val • c = c := by
      have hc' : c ∈ S.rootHyperplane β'.val := hc_mem_β'
      rwa [S.rootHyperplane_eq_fixedPoints β', Set.mem_ofPred_eq] at hc'
    have hmem : (cs.reflectionOfPosRoot β').val ∈ cs.parabolic {i} := by
      rwa [← hstab, MulAction.mem_stabilizer_iff]
    rcases (mem_parabolic_singleton_iff cs).mp hmem with h1 | hs
    · exfalso
      obtain ⟨u, j, huj⟩ := (cs.reflectionOfPosRoot β').property
      have hsj1 : cs.simple j = 1 := by
        calc
          cs.simple j = u⁻¹ * (u * cs.simple j * u⁻¹) * u := by group
          _ = u⁻¹ * 1 * u := by rw [← huj, h1]
          _ = 1 := by group
      exact cs.simple_ne_one j hsj1
    · have hsub : β' = ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩ :=
        cs.reflectionOfPosRoot.injective (Subtype.ext (by simpa using hs))
      have hval : cs.geometricRepresentation w⁻¹ β = Finsupp.single i 1 :=
        congrArg Subtype.val hsub
      have h' : cs.geometricRepresentation w⁻¹ α = cs.geometricRepresentation w⁻¹ β :=
        hα_inv.trans hval.symm
      have h'' := congrArg (cs.geometricRepresentation w) h'
      simpa [← mul_apply_eq_comp, ← map_mul] using h''
  · set β' : cs.posGeometricRoots :=
      ⟨-cs.geometricRepresentation w⁻¹ β,
        cs.mem_posGeometricRoots.mpr ⟨cs.neg_mem_geometricRoots_iff.mpr hβ'_root, neg_pos.mpr hneg⟩⟩
    have hfix : (cs.reflectionOfPosRoot β').val • c = c := by
      have hc' : c ∈ S.rootHyperplane β'.val := by simpa [β'] using hc_mem_β'
      rwa [S.rootHyperplane_eq_fixedPoints β', Set.mem_ofPred_eq] at hc'
    have hmem : (cs.reflectionOfPosRoot β').val ∈ cs.parabolic {i} := by
      rwa [← hstab, MulAction.mem_stabilizer_iff]
    rcases (mem_parabolic_singleton_iff cs).mp hmem with h1 | hs
    · exfalso
      obtain ⟨u, j, huj⟩ := (cs.reflectionOfPosRoot β').property
      have hsj1 : cs.simple j = 1 := by
        calc
          cs.simple j = u⁻¹ * (u * cs.simple j * u⁻¹) * u := by group
          _ = u⁻¹ * 1 * u := by rw [← huj, h1]
          _ = 1 := by group
      exact cs.simple_ne_one j hsj1
    · have hsub : β' = ⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩ :=
        cs.reflectionOfPosRoot.injective (Subtype.ext (by simpa using hs))
      have hval : -cs.geometricRepresentation w⁻¹ β = Finsupp.single i 1 :=
        congrArg Subtype.val hsub
      have hneg_eq : β = -α := by
        have h' : cs.geometricRepresentation w⁻¹ β = cs.geometricRepresentation w⁻¹ (-α) := by
          rw [map_neg, hα_inv]
          exact neg_eq_iff_eq_neg.mp hval
        have h'' := congrArg (cs.geometricRepresentation w) h'
        simpa [← mul_apply_eq_comp, ← map_mul] using h''
      exfalso
      have hlt : β < 0 := hneg_eq ▸ neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp hα).2
      exact lt_asymm (cs.mem_posGeometricRoots.mp hβ).2 hlt

/-- In a walled chambered `W`-set, `S.rootHyperplane` is injective on `cs.posGeometricRoots`. -/
theorem injOn_rootHyperplane (hS : S.IsWalled) :
    Set.InjOn S.rootHyperplane cs.posGeometricRoots :=
  fun _ hα _ hβ h ↦ (S.rootHyperplane_injOn_posGeometricRoots hS hα hβ).mp h

end Hyperplanes

end ChamberedSet

/-! ### Convex subsets and hyperplane arrangements -/

section ConvexityAndArrangements

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]

namespace ChamberedSet

variable {cs : CoxeterSystem M W} {U : Type*} [MulAction W U] (S : ChamberedSet cs U)

/-- A subset `D : Set U` is convex in `S` if it is an intersection of closed positive half-spaces
`S.posHalfSpace α` over a subset `Γ ⊆ cs.geometricRoots`. -/
def IsConvex (D : Set U) : Prop :=
  ∃ Γ : Set (B →₀ ℝ), Γ ⊆ cs.geometricRoots ∧ D = ⋂ α ∈ Γ, S.posHalfSpace α

theorem isConvex_def (D : Set U) :
    S.IsConvex D = ∃ Γ : Set (B →₀ ℝ), Γ ⊆ cs.geometricRoots ∧ D = ⋂ α ∈ Γ, S.posHalfSpace α :=
  (rfl)

/-- Characterization of convexity via signed half-spaces `H_α^{ε_α}` over
`Γ ⊆ cs.geometricRoots`. -/
theorem isConvex_iff_exists_signs {D : Set U} :
    S.IsConvex D ↔
      ∃ (Γ : Set (B →₀ ℝ)) (ε : (B →₀ ℝ) → Bool),
        Γ ⊆ cs.geometricRoots ∧
          D = ⋂ α ∈ Γ, if ε α then S.posHalfSpace α else S.negHalfSpace α := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Γ, hΓ, rfl⟩
    exact ⟨Γ, fun _ ↦ true, hΓ, rfl⟩
  · rintro ⟨Γ, ε, hΓ, rfl⟩
    refine ⟨(fun α ↦ if ε α then α else -α) '' Γ, ?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      dsimp only
      split_ifs
      · exact hΓ hα
      · exact cs.neg_mem_geometricRoots_iff.mpr (hΓ hα)
    · rw [Set.biInter_image]
      refine Set.iInter₂_congr fun α _ ↦ ?_
      cases ε α <;> rfl

/-- The convex closure of `A : Set U` in `S`, defined as the intersection of all convex subsets of
`S` containing `A`. -/
def convexClosure (A : Set U) : Set U :=
  ⋂ D ∈ {D : Set U | S.IsConvex D ∧ A ⊆ D}, D

theorem convexClosure_def (A : Set U) :
    S.convexClosure A = ⋂ D ∈ {D : Set U | S.IsConvex D ∧ A ⊆ D}, D := (rfl)

/-- The entire ambient set `Set.univ` is convex in `S`. -/
theorem isConvex_univ : S.IsConvex Set.univ :=
  ⟨∅, Set.empty_subset _, by simp⟩

/-- Every closed positive half-space `S.posHalfSpace α` (`α ∈ cs.geometricRoots`) is convex. -/
theorem isConvex_posHalfSpace {α : B →₀ ℝ} (hα : α ∈ cs.geometricRoots) :
    S.IsConvex (S.posHalfSpace α) :=
  ⟨{α}, Set.singleton_subset_iff.mpr hα, by simp⟩

/-- Every closed negative half-space `S.negHalfSpace α` (`α ∈ cs.geometricRoots`) is convex. -/
theorem isConvex_negHalfSpace {α : B →₀ ℝ} (hα : α ∈ cs.geometricRoots) :
    S.IsConvex (S.negHalfSpace α) :=
  S.isConvex_posHalfSpace (cs.neg_mem_geometricRoots_iff.mpr hα)

/-- Every reflection hyperplane `S.rootHyperplane α` (`α ∈ cs.geometricRoots`) is convex. -/
theorem isConvex_rootHyperplane {α : B →₀ ℝ} (hα : α ∈ cs.geometricRoots) :
    S.IsConvex (S.rootHyperplane α) := by
  refine ⟨{α, -α}, ?_, ?_⟩
  · intro β hβ
    rcases hβ with rfl | rfl
    · exact hα
    · exact cs.neg_mem_geometricRoots_iff.mpr hα
  · ext a
    simp [rootHyperplane_def, negHalfSpace_def]

/-- Arbitrary intersections of convex sets are convex. -/
theorem isConvex_sInter {ℱ : Set (Set U)} (hℱ : ∀ D ∈ ℱ, S.IsConvex D) :
    S.IsConvex (⋂₀ ℱ) := by
  classical
  let Γ : Set U → Set (B →₀ ℝ) := fun D ↦
    if h : D ∈ ℱ then Classical.choose (hℱ D h) else ∅
  have hΓ_sub : ∀ D ∈ ℱ, Γ D ⊆ cs.geometricRoots := fun D hD ↦ by
    simpa [Γ, hD] using (Classical.choose_spec (hℱ D hD)).1
  have hΓ_eq : ∀ D ∈ ℱ, D = ⋂ α ∈ Γ D, S.posHalfSpace α := fun D hD ↦ by
    simpa [Γ, hD] using (Classical.choose_spec (hℱ D hD)).2
  refine ⟨⋃ D ∈ ℱ, Γ D, Set.iUnion₂_subset hΓ_sub, ?_⟩
  ext a
  simp only [Set.mem_sInter, Set.mem_iInter, Set.mem_iUnion]
  refine ⟨fun ha α ⟨D, hD, hα⟩ ↦ ?_, fun ha D hD ↦ ?_⟩
  · have haD := ha D hD
    rw [hΓ_eq D hD, Set.mem_iInter₂] at haD
    exact haD α hα
  · rw [hΓ_eq D hD, Set.mem_iInter₂]
    exact fun α hα ↦ ha α ⟨D, hD, hα⟩

/-- Indexed intersections of convex sets are convex. -/
theorem isConvex_iInter {ι : Sort*} {D : ι → Set U} (hD : ∀ i, S.IsConvex (D i)) :
    S.IsConvex (⋂ i, D i) := by
  rw [← Set.sInter_range]
  exact S.isConvex_sInter (Set.forall_mem_range.mpr hD)

/-- Binary intersections of convex sets are convex. -/
theorem isConvex_inter {D₁ D₂ : Set U} (h₁ : S.IsConvex D₁) (h₂ : S.IsConvex D₂) :
    S.IsConvex (D₁ ∩ D₂) := by
  rw [Set.inter_eq_iInter]
  exact S.isConvex_iInter fun b ↦ by cases b <;> assumption

/-- The convex closure `S.convexClosure A` of any subset `A : Set U` is convex. -/
theorem isConvex_convexClosure (A : Set U) : S.IsConvex (S.convexClosure A) := by
  rw [convexClosure_def, ← Set.sInter_eq_biInter]
  exact S.isConvex_sInter fun _ h ↦ h.1

/-- Every subset `A : Set U` is contained in its convex closure `S.convexClosure A`. -/
theorem subset_convexClosure (A : Set U) : A ⊆ S.convexClosure A := by
  simp only [convexClosure_def, Set.subset_iInter_iff]
  exact fun _ h ↦ h.2

/-- `S.convexClosure A` is the smallest convex subset of `S` containing `A`. -/
theorem convexClosure_minimal {A D : Set U} (hA : A ⊆ D) (hD : S.IsConvex D) :
    S.convexClosure A ⊆ D :=
  Set.biInter_subset_of_mem ⟨hD, hA⟩

/-- Monotonicity of `S.convexClosure`. -/
theorem convexClosure_mono {A B : Set U} (h : A ⊆ B) :
    S.convexClosure A ⊆ S.convexClosure B :=
  S.convexClosure_minimal (h.trans (S.subset_convexClosure B)) (S.isConvex_convexClosure B)

/-- A subset `D : Set U` equals its convex closure if and only if `D` is convex. -/
theorem convexClosure_eq_self_iff {D : Set U} : S.convexClosure D = D ↔ S.IsConvex D :=
  ⟨fun h ↦ h ▸ S.isConvex_convexClosure D,
    fun hD ↦ le_antisymm (S.convexClosure_minimal le_rfl hD) (S.subset_convexClosure D)⟩

@[simp]
theorem convexClosure_idem (A : Set U) :
    S.convexClosure (S.convexClosure A) = S.convexClosure A :=
  S.convexClosure_eq_self_iff.mpr (S.isConvex_convexClosure A)

/-- Pointwise `W`-invariance of convexity in `S`. -/
theorem smul_isConvex_iff (w : W) {D : Set U} : S.IsConvex (w • D) ↔ S.IsConvex D := by
  have hfwd : ∀ (u : W) {E : Set U}, S.IsConvex E → S.IsConvex (u • E) := by
    rintro u E ⟨Γ, hΓ, rfl⟩
    refine ⟨cs.geometricRepresentation u '' Γ, ?_, ?_⟩
    · rintro _ ⟨α, hα, rfl⟩
      exact (cs.geometricRepresentation_apply_mem_geometricRoots_iff u).mpr (hΓ hα)
    · ext a
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_iInter, Set.mem_image,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun α _ ↦ ?_
      rw [← S.smul_posHalfSpace u α, Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun h ↦ by simpa using hfwd w⁻¹ h, hfwd w⟩

/-- Equivariance of `S.convexClosure` under the `W`-action. -/
theorem smul_convexClosure (w : W) (A : Set U) :
    w • S.convexClosure A = S.convexClosure (w • A) := by
  refine le_antisymm ?_ ?_
  · rw [Set.smul_set_subset_iff_subset_inv_smul_set]
    refine S.convexClosure_minimal ?_ ((S.smul_isConvex_iff w⁻¹).mpr (S.isConvex_convexClosure _))
    rw [← Set.smul_set_subset_iff_subset_inv_smul_set]
    exact S.subset_convexClosure (w • A)
  · exact S.convexClosure_minimal (Set.smul_set_mono (S.subset_convexClosure A))
      ((S.smul_isConvex_iff w).mpr (S.isConvex_convexClosure A))

/-- The hyperplane arrangement `S.rootHyperplane '' Γ` associated with `Γ : Set (B →₀ ℝ)`. -/
noncomputable def arrangement (Γ : Set (B →₀ ℝ)) : Set (Set U) :=
  S.rootHyperplane '' Γ

/-- The full Coxeter hyperplane arrangement `S.arrangement cs.posGeometricRoots` of `S`. -/
noncomputable def coxeterArrangement : Set (Set U) :=
  S.arrangement cs.posGeometricRoots

theorem arrangement_def (Γ : Set (B →₀ ℝ)) : S.arrangement Γ = S.rootHyperplane '' Γ := (rfl)

theorem coxeterArrangement_def : S.coxeterArrangement = S.arrangement cs.posGeometricRoots := (rfl)

@[simp, grind =]
theorem mem_arrangement {Γ : Set (B →₀ ℝ)} {H : Set U} :
    H ∈ S.arrangement Γ ↔ ∃ α ∈ Γ, S.rootHyperplane α = H :=
  Iff.rfl

@[simp, grind =]
theorem mem_coxeterArrangement {H : Set U} :
    H ∈ S.coxeterArrangement ↔ ∃ α ∈ cs.posGeometricRoots, S.rootHyperplane α = H :=
  Iff.rfl

end ChamberedSet

/-- The `Γ`-region equivalence relation on `W`: two elements `x, y : W` are `Γ`-equivalent if they
lie on the same side `cs.posRootGroupSet α` of every root `α ∈ Γ`. -/
def regionEquiv (cs : CoxeterSystem M W) (Γ : Set (B →₀ ℝ)) (x y : W) : Prop :=
  ∀ α ∈ Γ, x ∈ cs.posRootGroupSet α ↔ y ∈ cs.posRootGroupSet α

theorem regionEquiv_def (cs : CoxeterSystem M W) (Γ : Set (B →₀ ℝ)) (x y : W) :
    cs.regionEquiv Γ x y = ∀ α ∈ Γ, (x ∈ cs.posRootGroupSet α ↔ y ∈ cs.posRootGroupSet α) :=
  (rfl)

/-- For `Γ ⊆ cs.posGeometricRoots`, two elements `x, y : W` are `Γ`-region equivalent if and only if
their geometric root inversion sets have the same intersection with `Γ`. -/
theorem regionEquiv_iff_rootInversions_inter (cs : CoxeterSystem M W) {Γ : Set (B →₀ ℝ)}
    (hΓ : Γ ⊆ cs.posGeometricRoots) {x y : W} :
    cs.regionEquiv Γ x y ↔ cs.rootInversions x ∩ Γ = cs.rootInversions y ∩ Γ := by
  simp only [regionEquiv_def, Set.ext_iff, Set.mem_inter_iff]
  refine forall_congr' fun α ↦ ?_
  refine ⟨fun h ↦ ⟨fun ⟨hx, hα⟩ ↦ ⟨?_, hα⟩, fun ⟨hy, hα⟩ ↦ ⟨?_, hα⟩⟩, fun h hα ↦ ?_⟩
  · have hiff := (h hα).not
    rw [cs.mem_posRootGroupSet_iff_notMem_rootInversions (hΓ hα),
      cs.mem_posRootGroupSet_iff_notMem_rootInversions (hΓ hα), not_not, not_not] at hiff
    exact hiff.mp hx
  · have hiff := (h hα).not
    rw [cs.mem_posRootGroupSet_iff_notMem_rootInversions (hΓ hα),
      cs.mem_posRootGroupSet_iff_notMem_rootInversions (hΓ hα), not_not, not_not] at hiff
    exact hiff.mpr hy
  · rw [cs.mem_posRootGroupSet_iff_notMem_rootInversions (hΓ hα),
      cs.mem_posRootGroupSet_iff_notMem_rootInversions (hΓ hα), not_iff_not]
    exact ⟨fun hx ↦ (h.mp ⟨hx, hα⟩).1, fun hy ↦ (h.mpr ⟨hy, hα⟩).1⟩

/-- `cs.regionEquiv Γ` is an equivalence relation on `W` for every `Γ : Set (B →₀ ℝ)`. -/
theorem equivalence_regionEquiv (cs : CoxeterSystem M W) (Γ : Set (B →₀ ℝ)) :
    Equivalence (cs.regionEquiv Γ) where
  refl _ _ _ := Iff.rfl
  symm h α hα := (h α hα).symm
  trans h₁ h₂ α hα := (h₁ α hα).trans (h₂ α hα)

namespace ChamberedSet

variable {cs : CoxeterSystem M W} {U : Type*} [MulAction W U] (S : ChamberedSet cs U)

/-- The closed region of the arrangement `S.arrangement Γ` containing the chamber `S.chamber x`,
defined as the union of chambers `S.chamber y` with `cs.regionEquiv Γ x y`. -/
def closedRegion (Γ : Set (B →₀ ℝ)) (x : W) : Set U :=
  S.chamberUnion {y : W | cs.regionEquiv Γ x y}

theorem closedRegion_def (Γ : Set (B →₀ ℝ)) (x : W) :
    S.closedRegion Γ x = S.chamberUnion {y : W | cs.regionEquiv Γ x y} := (rfl)

@[simp, grind =]
theorem mem_closedRegion {Γ : Set (B →₀ ℝ)} {x : W} {a : U} :
    a ∈ S.closedRegion Γ x ↔ ∃ y : W, cs.regionEquiv Γ x y ∧ a ∈ S.chamber y :=
  S.mem_chamberUnion

theorem chamber_subset_closedRegion_of_regionEquiv {Γ : Set (B →₀ ℝ)} {x y : W}
    (hxy : cs.regionEquiv Γ x y) : S.chamber y ⊆ S.closedRegion Γ x := by
  rw [closedRegion_def, ← S.chamberUnion_singleton]
  exact S.chamberUnion_mono (Set.singleton_subset_iff.mpr hxy)

theorem chamber_subset_closedRegion_self (Γ : Set (B →₀ ℝ)) (x : W) :
    S.chamber x ⊆ S.closedRegion Γ x :=
  S.chamber_subset_closedRegion_of_regionEquiv ((cs.equivalence_regionEquiv Γ).refl x)

theorem closedRegion_eq_of_regionEquiv {Γ : Set (B →₀ ℝ)} {x y : W}
    (hxy : cs.regionEquiv Γ x y) : S.closedRegion Γ x = S.closedRegion Γ y := by
  have hset : {z : W | cs.regionEquiv Γ x z} = {z : W | cs.regionEquiv Γ y z} := by
    ext z
    exact ⟨fun hxz ↦ (cs.equivalence_regionEquiv Γ).trans
        ((cs.equivalence_regionEquiv Γ).symm hxy) hxz,
      fun hyz ↦ (cs.equivalence_regionEquiv Γ).trans hxy hyz⟩
  rw [closedRegion_def, closedRegion_def, hset]

private lemma mem_rootSubspace_of_mem_parabolic_of_neg (cs : CoxeterSystem M W) {J : Set B}
    {r : W} (hr : r ∈ cs.parabolic J) {δ : B →₀ ℝ} (hδ : δ ∈ cs.posGeometricRoots)
    (hneg : cs.geometricRepresentation r⁻¹ δ < 0) :
    δ ∈ CoxeterSystem.rootSubspace J := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hr
  clear hr
  induction ω generalizing δ with
  | nil =>
    rw [cs.wordProd_nil, inv_one, map_one, one_apply_eq_self] at hneg
    exact absurd hneg (lt_asymm (cs.mem_posGeometricRoots.mp hδ).2)
  | cons j ω ih =>
    have hj : j ∈ J := hω j List.mem_cons_self
    by_cases hsingle : δ = Finsupp.single j 1
    · exact hsingle ▸ single_mem_rootSubspace hj
    · have hmaps := (cs.bijOn_simple_posGeometricRoots_sdiff j).mapsTo ⟨hδ, hsingle⟩
      set δ' := M.geometricReflection j δ
      have hneg' : cs.geometricRepresentation (cs.wordProd ω)⁻¹ δ' < 0 := by
        simpa [δ', cs.wordProd_cons, mul_inv_rev, cs.inv_simple, map_mul,
          mul_apply_eq_comp, cs.geometricRepresentation_simple] using hneg
      have hsub' : δ' ∈ CoxeterSystem.rootSubspace J :=
        ih (Set.mem_sdiff_singleton.mp hmaps).1 (fun k hk ↦ hω k (List.mem_cons_of_mem j hk)) hneg'
      have hrefl : δ = M.geometricReflection j δ' :=
        (LinearMap.congr_fun (M.geometricReflection_mul_self j) δ).symm
      rw [hrefl, M.geometricReflection_apply]
      exact Submodule.sub_mem _ hsub'
        (Submodule.smul_mem _ _ (single_mem_rootSubspace hj))

private lemma mem_posRootGroupSet_mul_of_mem_posHalfSpace {J : Set B} {w u v : W} {c : U}
    (hc : c ∈ S.fundamental) (hstab : MulAction.stabilizer W c = cs.parabolic J)
    (hu : u ∈ cs.parabolic J) (hv : ∀ j ∈ J, ¬ cs.IsLeftDescent v j)
    {β : B →₀ ℝ} (haβ : w • c ∈ S.posHalfSpace β)
    (hxβ : w * (u * v) ∈ cs.posRootGroupSet β) :
    w * u ∈ cs.posRootGroupSet β := by
  obtain ⟨z, hz, c', hc', hzc'⟩ := S.mem_posHalfSpace.mp haβ
  have hzc : z • c' = w • c := hzc'
  have hact : (w⁻¹ * z) • c' = c := by rw [mul_smul, hzc, inv_smul_smul]
  have heq : c' = c := S.orbit_rep_unique hc' hc (w⁻¹ * z) hact
  have hu₁ : w⁻¹ * z ∈ cs.parabolic J := by
    rw [← hstab, MulAction.mem_stabilizer_iff]
    calc
      (w⁻¹ * z) • c = (w⁻¹ * z) • c' := by rw [heq]
      _ = c := hact
  set u₁ := w⁻¹ * z
  set r := u₁⁻¹ * u
  have hr : r ∈ cs.parabolic J := mul_mem (inv_mem hu₁) hu
  have hz_inv : z⁻¹ = r * (w * u)⁻¹ := by
    have hzw : z = w * u₁ := by simp [u₁]
    rw [hzw]
    simp [r, mul_assoc]
  set γ := cs.geometricRepresentation (w * u)⁻¹ β
  have hrγ : cs.geometricRepresentation r γ ∈ cs.posGeometricRoots := by
    have hz' := cs.mem_posRootGroupSet.mp hz
    rwa [hz_inv, map_mul, mul_apply_eq_comp] at hz'
  have hvγ : cs.geometricRepresentation v⁻¹ γ ∈ cs.posGeometricRoots := by
    have hx' := cs.mem_posRootGroupSet.mp hxβ
    have hxw : (w * (u * v))⁻¹ = v⁻¹ * (w * u)⁻¹ := by group
    rwa [hxw, map_mul, mul_apply_eq_comp] at hx'
  have hrγ' := cs.mem_posGeometricRoots.mp hrγ
  have hvγ' := cs.mem_posGeometricRoots.mp hvγ
  have hγ_root : γ ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff r).mp hrγ'.1
  rw [cs.mem_posRootGroupSet]
  by_contra hnot
  have hγ_neg : γ < 0 := (cs.pos_or_neg_of_mem_geometricRoots hγ_root).resolve_left
    fun hpos ↦ hnot (cs.mem_posGeometricRoots.mpr ⟨hγ_root, hpos⟩)
  set δ := -γ
  have hδ : δ ∈ cs.posGeometricRoots :=
    cs.mem_posGeometricRoots.mpr ⟨cs.neg_mem_geometricRoots_iff.mpr hγ_root, neg_pos.mpr hγ_neg⟩
  have hr_neg : cs.geometricRepresentation (r⁻¹)⁻¹ δ < 0 := by
    simpa [δ] using neg_lt_zero.mpr hrγ'.2
  have hδ_sub : δ ∈ CoxeterSystem.rootSubspace J :=
    mem_rootSubspace_of_mem_parabolic_of_neg cs (inv_mem hr) hδ hr_neg
  have hvδ_nonneg : 0 ≤ cs.geometricRepresentation v⁻¹ δ := by
    have hsum : δ.sum (fun j a ↦ a • Finsupp.single j (1 : ℝ)) = δ := by simp
    rw [← hsum, map_finsuppSum, Finsupp.sum]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [map_smul]
    have hjJ : j ∈ J := mem_rootSubspace_iff.mp hδ_sub j hj
    have hnot_r : ¬ cs.IsRightDescent v⁻¹ j :=
      fun hd ↦ hv j hjJ (cs.isRightDescent_inv_iff.mp hd)
    have hj_pos : 0 < cs.geometricRepresentation v⁻¹ (Finsupp.single j 1) :=
      (cs.geometricRepresentation_single_pos_iff v⁻¹ j).mpr hnot_r
    exact smul_nonneg ((cs.mem_posGeometricRoots.mp hδ).2.le j) hj_pos.le
  have hvγ_le : cs.geometricRepresentation v⁻¹ γ ≤ 0 := by
    have hneg_eq : cs.geometricRepresentation v⁻¹ δ = -cs.geometricRepresentation v⁻¹ γ :=
      map_neg _ γ
    have hneg_le : 0 ≤ -cs.geometricRepresentation v⁻¹ γ := hneg_eq ▸ hvδ_nonneg
    exact neg_nonneg.mp hneg_le
  exact not_lt_of_ge hvγ_le hvγ'.2

/-- Half-space intersection characterization of closed regions for `Γ ⊆ cs.posGeometricRoots`. -/
theorem closedRegion_eq_iInter {Γ : Set (B →₀ ℝ)} (hΓ : Γ ⊆ cs.posGeometricRoots) (x : W)
    [DecidablePred (fun α ↦ x ∈ cs.posRootGroupSet α)] :
    S.closedRegion Γ x =
      ⋂ α ∈ Γ, if x ∈ cs.posRootGroupSet α then S.posHalfSpace α else S.negHalfSpace α := by
  refine Set.Subset.antisymm ?_ ?_
  · intro a ha
    obtain ⟨y, hxy, hay⟩ := S.mem_closedRegion.mp ha
    rw [Set.mem_iInter₂]
    intro α hα
    by_cases hx : x ∈ cs.posRootGroupSet α
    · rw [ite_eq_left hx]
      exact S.mem_posHalfSpace.mpr ⟨y, (hxy α hα).mp hx, hay⟩
    · rw [ite_eq_right hx]
      have hy_not : y ∉ cs.posRootGroupSet α := fun hy ↦ hx ((hxy α hα).mpr hy)
      have hy_neg : y ∈ cs.posRootGroupSet (-α) := by
        have hunion :=
          cs.posRootGroupSet_union_neg (cs.posGeometricRoots_subset_geometricRoots (hΓ hα))
        have hmem : y ∈ cs.posRootGroupSet α ∪ cs.posRootGroupSet (-α) := hunion ▸ Set.mem_univ y
        exact hmem.resolve_left hy_not
      exact S.mem_negHalfSpace.mpr ⟨y, hy_neg, hay⟩
  · intro a ha
    rw [Set.mem_iInter₂] at ha
    obtain ⟨w, c, hc, rfl⟩ := S.exists_orbit_rep a
    obtain ⟨J, hstab⟩ := S.stabilizer_eq_parabolic hc
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, -⟩ := cs.existsUnique_mem_parabolic_mul J (w⁻¹ * x)
    dsimp only at hu hv huv
    have hx_eq : x = w * (u * v) := by rw [← huv, mul_inv_cancel_left]
    refine S.mem_closedRegion.mpr ⟨w * u, fun α hα ↦ ?_, ?_⟩
    · have haα := ha α hα
      by_cases hx : x ∈ cs.posRootGroupSet α
      · rw [ite_eq_left hx] at haα
        exact iff_of_true hx (mem_posRootGroupSet_mul_of_mem_posHalfSpace S hc hstab hu hv haα
          (hx_eq ▸ hx))
      · rw [ite_eq_right hx] at haα
        have hx_neg : x ∈ cs.posRootGroupSet (-α) := by
          have hunion :=
            cs.posRootGroupSet_union_neg (cs.posGeometricRoots_subset_geometricRoots (hΓ hα))
          have hmem : x ∈ cs.posRootGroupSet α ∪ cs.posRootGroupSet (-α) := hunion ▸ Set.mem_univ x
          exact hmem.resolve_left hx
        have hy_neg : w * u ∈ cs.posRootGroupSet (-α) :=
          mem_posRootGroupSet_mul_of_mem_posHalfSpace S hc hstab hu hv haα (hx_eq ▸ hx_neg)
        have hy_not : w * u ∉ cs.posRootGroupSet α :=
          (cs.disjoint_posRootGroupSet_neg α).notMem_of_mem_right hy_neg
        exact iff_of_false hx hy_not
    · have hu_fix : u • c = c := MulAction.mem_stabilizer_iff.mp (hstab.symm ▸ hu)
      exact S.mem_chamber_iff_exists.mpr ⟨c, hc, by rw [mul_smul, hu_fix]⟩

/-- Every closed region `S.closedRegion Γ x` (`Γ ⊆ cs.posGeometricRoots`) is convex in `S`. -/
theorem isConvex_closedRegion {Γ : Set (B →₀ ℝ)} (hΓ : Γ ⊆ cs.posGeometricRoots) (x : W) :
    S.IsConvex (S.closedRegion Γ x) := by
  classical
  rw [S.closedRegion_eq_iInter hΓ x, S.isConvex_iff_exists_signs]
  exact ⟨Γ, fun α ↦ decide (x ∈ cs.posRootGroupSet α),
    hΓ.trans cs.posGeometricRoots_subset_geometricRoots, by simp⟩

/-- In a solid chambered `W`-set, `S.chamber y ⊆ S.closedRegion Γ x` if and only if
`cs.regionEquiv Γ x y`. -/
theorem chamber_subset_closedRegion_iff (hS : S.IsSolid) {Γ : Set (B →₀ ℝ)} {x y : W} :
    S.chamber y ⊆ S.closedRegion Γ x ↔ cs.regionEquiv Γ x y := by
  simpa [closedRegion_def] using S.chamber_subset_chamberUnion_iff hS (w := y)
    (X := {z : W | cs.regionEquiv Γ x z})

end ChamberedSet

end ConvexityAndArrangements

/-! ### Canonical chambered `W`-sets: regular, parabolic coset, and Tits cone -/

section CanonicalInstances

variable {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]

/-- The left regular chambered `W`-set `(W, {1})`, with `W` acting by left multiplication. -/
def regularChamberedSet (cs : CoxeterSystem M W) : ChamberedSet cs W where
  fundamental := {1}
  exists_orbit_rep a := ⟨a, 1, Set.mem_singleton 1, mul_one a⟩
  orbit_rep_unique := by
    rintro c₁ c₂ rfl rfl w _
    rfl
  stabilizer_eq_parabolic := by
    rintro c rfl
    refine ⟨∅, ?_⟩
    ext w
    simp

@[simp]
theorem regularChamberedSet_fundamental (cs : CoxeterSystem M W) :
    (cs.regularChamberedSet).fundamental = ({1} : Set W) :=
  (rfl)

@[simp]
theorem regularChamberedSet_chamber (cs : CoxeterSystem M W) (w : W) :
    (cs.regularChamberedSet).chamber w = ({w} : Set W) := by
  ext x
  simp [ChamberedSet.chamber_def, eq_comm]

/-- The left regular chambered `W`-set is solid. -/
theorem regularChamberedSet_isSolid (cs : CoxeterSystem M W) :
    (cs.regularChamberedSet).IsSolid := by
  refine ⟨1, Set.mem_singleton 1, ?_⟩
  ext w
  simp

/-- A subset `J : Set B` is facetal for `cs.regularChamberedSet` if and only if `J = ∅`. -/
theorem regularChamberedSet_isFacetal_iff (cs : CoxeterSystem M W) {J : Set B} :
    (cs.regularChamberedSet).IsFacetal J ↔ J = ∅ := by
  simp only [ChamberedSet.isFacetal_iff, regularChamberedSet_fundamental, Set.mem_singleton_iff,
    exists_eq_left]
  have hbot : MulAction.stabilizer W (1 : W) = cs.parabolic ∅ := by
    ext w
    simp
  rw [hbot, cs.parabolic_inj, eq_comm]

/-- The parabolic coset chambered `W`-set `(W ⧸ cs.parabolic J, {QuotientGroup.mk 1})` associated
with `J : Set B`. -/
def cosetChamberedSet (cs : CoxeterSystem M W) (J : Set B) :
    ChamberedSet cs (W ⧸ cs.parabolic J) where
  fundamental := {(QuotientGroup.mk 1 : W ⧸ cs.parabolic J)}
  exists_orbit_rep a := by
    induction a using Quotient.inductionOn with
    | h w =>
      refine ⟨w, QuotientGroup.mk 1, Set.mem_singleton _, ?_⟩
      change w • (QuotientGroup.mk 1 : W ⧸ cs.parabolic J) = QuotientGroup.mk w
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  orbit_rep_unique := by
    rintro c₁ c₂ rfl rfl w _
    rfl
  stabilizer_eq_parabolic := by
    rintro c rfl
    refine ⟨J, ?_⟩
    ext w
    rw [MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      QuotientGroup.eq, mul_one, inv_mem_iff]

@[simp]
theorem cosetChamberedSet_fundamental (cs : CoxeterSystem M W) (J : Set B) :
    (cs.cosetChamberedSet J).fundamental =
      ({(QuotientGroup.mk 1 : W ⧸ cs.parabolic J)} : Set (W ⧸ cs.parabolic J)) :=
  (rfl)

/-- A subset `K : Set B` is facetal for `cs.cosetChamberedSet J` if and only if `K = J`. -/
theorem cosetChamberedSet_isFacetal_iff (cs : CoxeterSystem M W) (J K : Set B) :
    (cs.cosetChamberedSet J).IsFacetal K ↔ K = J := by
  simp only [ChamberedSet.isFacetal_iff, cosetChamberedSet_fundamental, Set.mem_singleton_iff,
    exists_eq_left]
  have hstab :
      MulAction.stabilizer W (QuotientGroup.mk 1 : W ⧸ cs.parabolic J) = cs.parabolic J := by
    ext w
    rw [MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      QuotientGroup.eq, mul_one, inv_mem_iff]
  rw [hstab, cs.parabolic_inj, eq_comm]

/-- `cs.cosetChamberedSet J` is solid if and only if `J = ∅`. -/
theorem cosetChamberedSet_isSolid_iff (cs : CoxeterSystem M W) (J : Set B) :
    (cs.cosetChamberedSet J).IsSolid ↔ J = ∅ := by
  simpa [ChamberedSet.isSolid_def, eq_comm] using cs.cosetChamberedSet_isFacetal_iff J ∅

/-- The contragredient `W`-action on the Tits cone `cs.titsCone`. -/
noncomputable instance instMulActionTitsCone (cs : CoxeterSystem M W) :
    MulAction W cs.titsCone where
  smul w φ := ⟨cs.dualRepresentation w φ.val, cs.dualRepresentation_mem_titsCone φ.property⟩
  one_smul φ := Subtype.ext (by
    change cs.dualRepresentation 1 φ.val = φ.val
    rw [map_one, one_apply_eq_self])
  mul_smul u v φ := Subtype.ext (by
    change cs.dualRepresentation (u * v) φ.val =
      cs.dualRepresentation u (cs.dualRepresentation v φ.val)
    rw [map_mul, mul_apply_eq_comp])

@[simp]
theorem coe_smul_titsCone (cs : CoxeterSystem M W) (w : W) (φ : cs.titsCone) :
    ((w • φ : cs.titsCone) : Module.Dual ℝ (B →₀ ℝ)) = cs.dualRepresentation w φ.val :=
  (rfl)

private lemma stabilizer_titsCone_eq_dualStabilizer (cs : CoxeterSystem M W) (φ : cs.titsCone) :
    MulAction.stabilizer W φ = cs.dualStabilizer φ.val := by
  ext w
  rw [MulAction.mem_stabilizer_iff, Subtype.ext_iff, cs.coe_smul_titsCone,
    cs.mem_dualStabilizer_iff]

/-- The Tits cone `cs.titsCone` equipped with its contragredient `W`-action and fundamental
chamber `{x : cs.titsCone | x.1 ∈ cs.fundamentalChamber}`, forming a chambered `W`-set. -/
noncomputable def titsConeChamberedSet (cs : CoxeterSystem M W) :
    ChamberedSet cs cs.titsCone where
  fundamental := {x : cs.titsCone | x.val ∈ cs.fundamentalChamber}
  exists_orbit_rep a := by
    obtain ⟨w, hwa⟩ := cs.mem_titsCone.mp a.property
    rw [cs.mem_chamber_iff] at hwa
    have hfund : cs.dualRepresentation w⁻¹ a.val ∈ cs.fundamentalChamber := by
      rw [cs.mem_fundamentalChamber]
      intro i
      simpa using hwa i
    refine ⟨w, ⟨cs.dualRepresentation w⁻¹ a.val, cs.fundamentalChamber_subset_titsCone hfund⟩,
      hfund, Subtype.ext ?_⟩
    change cs.dualRepresentation w (cs.dualRepresentation w⁻¹ a.val) = a.val
    simp [← mul_apply_eq_comp, ← map_mul]
  orbit_rep_unique c₁ c₂ hc₁ hc₂ w hw := by
    have hact : cs.dualRepresentation w c₁.val = c₂.val := congrArg Subtype.val hw
    exact Subtype.ext (cs.eq_and_mem_parabolic_of_dualRepresentation_eq hc₁ hc₂ hact).1.symm
  stabilizer_eq_parabolic c hc := by
    refine ⟨cs.wallStabilizerSet c.val, ?_⟩
    rw [stabilizer_titsCone_eq_dualStabilizer, cs.dualStabilizer_eq_parabolic hc]

@[simp]
theorem titsConeChamberedSet_fundamental (cs : CoxeterSystem M W) :
    (cs.titsConeChamberedSet).fundamental = {x : cs.titsCone | x.val ∈ cs.fundamentalChamber} :=
  (rfl)

/-- Every subset `J : Set B` is facetal for `cs.titsConeChamberedSet`. -/
theorem titsConeChamberedSet_isFacetal (cs : CoxeterSystem M W) (J : Set B) :
    (cs.titsConeChamberedSet).IsFacetal J := by
  obtain ⟨φ, hφ_mem⟩ := cs.fundamentalFace_nonempty J
  obtain ⟨hφ_fund, hφ_wall⟩ := cs.mem_fundamentalFace.mp hφ_mem
  refine ⟨⟨φ, cs.fundamentalChamber_subset_titsCone hφ_fund⟩, hφ_fund, ?_⟩
  rw [stabilizer_titsCone_eq_dualStabilizer, cs.dualStabilizer_eq_parabolic hφ_fund, hφ_wall]

/-- The Tits cone chambered `W`-set `cs.titsConeChamberedSet` is solid. -/
theorem titsConeChamberedSet_isSolid (cs : CoxeterSystem M W) :
    (cs.titsConeChamberedSet).IsSolid :=
  cs.titsConeChamberedSet_isFacetal ∅

/-- The Tits cone chambered `W`-set `cs.titsConeChamberedSet` is walled. -/
theorem titsConeChamberedSet_isWalled (cs : CoxeterSystem M W) :
    (cs.titsConeChamberedSet).IsWalled :=
  fun i ↦ cs.titsConeChamberedSet_isFacetal {i}

end CanonicalInstances

/-! ### Non-vacuity and separation witnesses on `Equiv.Perm (Fin 3)` -/

section NonVacuity

/-- On the nontrivial symmetric group `Equiv.Perm (Fin 3)` (`TauCeti.permCoxeterSystem 3`),
`cs.titsConeChamberedSet` is both solid and walled, `cs.cosetChamberedSet {0}` is neither solid
nor walled, and `cs.regularChamberedSet` admits both convex subsets and a non-convex subset
`{1, s₀ * s₁}`. -/
theorem exists_chamberedSet_witnesses_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      (cs.titsConeChamberedSet).IsSolid ∧
      (cs.titsConeChamberedSet).IsWalled ∧
      ¬ (cs.cosetChamberedSet ({0} : Set (Fin 2))).IsSolid ∧
      ¬ (cs.cosetChamberedSet ({0} : Set (Fin 2))).IsWalled ∧
      (cs.regularChamberedSet).IsConvex (Set.univ : Set (Equiv.Perm (Fin 3))) ∧
      ¬ (cs.regularChamberedSet).IsConvex
        ({1, cs.simple 0 * cs.simple 1} : Set (Equiv.Perm (Fin 3))) := by
  let cs := TauCeti.permCoxeterSystem 3
  refine ⟨inferInstance, cs.titsConeChamberedSet_isSolid, cs.titsConeChamberedSet_isWalled, ?_, ?_,
    (cs.regularChamberedSet).isConvex_univ, ?_⟩
  · rw [cs.cosetChamberedSet_isSolid_iff]
    exact (Set.singleton_nonempty 0).ne_empty
  · intro hwal
    have h10 : ({1} : Set (Fin 2)) = {0} :=
      (cs.cosetChamberedSet_isFacetal_iff {0} {1}).mp (hwal 1)
    have hmem : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h10 ▸ Set.mem_singleton 1
    exact absurd (Set.mem_singleton_iff.mp hmem) (by decide)
  · rintro ⟨Γ, hΓ, hconv⟩
    have h1_mem :
        (1 : Equiv.Perm (Fin 3)) ∈ ({1, cs.simple 0 * cs.simple 1} : Set (Equiv.Perm (Fin 3))) :=
      Set.mem_insert 1 _
    have hs01_mem : cs.simple 0 * cs.simple 1 ∈
        ({1, cs.simple 0 * cs.simple 1} : Set (Equiv.Perm (Fin 3))) :=
      Set.mem_insert_of_mem 1 (Set.mem_singleton _)
    rw [hconv, Set.mem_iInter₂] at h1_mem hs01_mem
    have hs0_mem : cs.simple 0 ∈ ⋂ α ∈ Γ, (cs.regularChamberedSet).posHalfSpace α := by
      rw [Set.mem_iInter₂]
      intro α hα
      have h1α := h1_mem α hα
      have hs01α := hs01_mem α hα
      simp only [ChamberedSet.posHalfSpace_def, ChamberedSet.mem_chamberUnion,
        regularChamberedSet_chamber, Set.mem_singleton_iff] at h1α hs01α ⊢
      rcases h1α with ⟨w₁, hw₁, hw₁_eq⟩
      rcases hs01α with ⟨w₂, hw₂, hw₂_eq⟩
      subst hw₁_eq
      have hw₂_mem : cs.simple 0 * cs.simple 1 ∈ cs.posRootGroupSet α := hw₂_eq ▸ hw₂
      have hα_pos : α ∈ cs.posGeometricRoots := by
        rw [cs.mem_posRootGroupSet, inv_one, map_one, one_apply_eq_self] at hw₁
        exact hw₁
      rw [cs.mem_posRootGroupSet_iff_notMem_rootInversions hα_pos] at hw₂_mem
      refine ⟨cs.simple 0, ?_, rfl⟩
      rw [cs.mem_posRootGroupSet_iff_notMem_rootInversions hα_pos]
      have hle : cs.RightWeakLE (cs.simple 0) (cs.simple 0 * cs.simple 1) := by
        rw [cs.rightWeakLE_iff, inv_mul_cancel_left, cs.length_simple]
        have hlen2 : cs.length (cs.simple 0 * cs.simple 1) = 2 := by
          rcases cs.length_mul_simple (cs.simple 0) 1 with h | h
          · rw [cs.length_simple] at h
            exact h
          · rw [cs.length_simple] at h
            exfalso
            have hs01_eq : cs.simple 0 * cs.simple 1 = 1 :=
              cs.length_eq_zero_iff.mp (by omega)
            have hs_eq : cs.simple 0 = cs.simple 1 := by
              calc
                cs.simple 0 = cs.simple 0 * (cs.simple 1 * cs.simple 1) := by
                  rw [cs.simple_mul_simple_self, mul_one]
                _ = (cs.simple 0 * cs.simple 1) * cs.simple 1 := by rw [mul_assoc]
                _ = cs.simple 1 := by rw [hs01_eq, one_mul]
            exact absurd (cs.simple_injective hs_eq) (by decide)
        rw [hlen2, cs.length_simple]
      exact fun hmem ↦ hw₂_mem (cs.rightWeakLE_iff_rootInversions_subset.mp hle hmem)
    rw [← hconv] at hs0_mem
    rcases hs0_mem with h1 | h01
    · exact cs.simple_ne_one 0 h1
    · have h01' : cs.simple 0 * 1 = cs.simple 0 * cs.simple 1 := (mul_one _).trans h01
      exact cs.simple_ne_one 1 (mul_left_cancel h01').symm

end NonVacuity

end CoxeterSystem

end
