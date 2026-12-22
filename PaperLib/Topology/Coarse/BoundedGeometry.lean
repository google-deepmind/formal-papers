module

public import PaperLib.Topology.Coarse.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Coarse Delone Nets, Uniform Local Finiteness, and Bounded Geometry

This module develops coarse Delone nets, controlled slice capacity, uniform local finiteness, and
bounded geometry on abstract coarse spaces (`CoarseSpace X`) in the sense of Roe, building directly
on `SetRel.IsSeparated`, `SetRel.IsCover`, and `Set.encard`.

We establish:
1. `(U, V)`-Delone nets (`CoarseSpace.IsDeloneNet`), controlled `m`-capacity bounds
   (`CoarseSpace.HasCapacityLE`), uniformly locally finite subsets and spaces
   (`CoarseSpace.IsUniformlyLocallyFiniteSet`, `CoarseSpace.IsUniformlyLocallyFinite`), and
   bounded-geometry coarse spaces (`CoarseSpace.HasBoundedGeometry`), together with `SetRel.IsCover`
   and `Finset` / `Set.ncard` characterizations, subspace equivalence, and discrete/bounded/finite
   instances.
2. Zorn's-lemma existence of maximal `U`-separated supersets and `(U, U)`-Delone nets for reflexive
   symmetric controlled entourages (`CoarseSpace.exists_maximal_isSeparated_superset`,
   `CoarseSpace.isDeloneNet_of_maximal_isSeparated`, `CoarseSpace.exists_isDeloneNet_superset`,
   `CoarseSpace.IsControlled.exists_isDeloneNet`).
3. Separated-subset slice transfer
   (`CoarseSpace.IsUniformlyLocallyFiniteSet.of_isSeparated_inv_comp`) and coarse-embedding pullback
   descent for bounded geometry, plus binary and finite product
   permanence (`Prod.instIsUniformlyLocallyFinite`, `Prod.instHasBoundedGeometry`,
   `Pi.instIsUniformlyLocallyFinite`, `Pi.instHasBoundedGeometry`).
4. Concrete metric coarse witnesses and counterexamples: `ℤ` is uniformly locally finite,
   `ℝ` and `EuclideanSpace ℝ (Fin d)` have bounded geometry while failing uniform local finiteness
   in positive dimension, and `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ, ℝ)`) fails bounded geometry.

## Main declarations

- `CoarseSpace.IsDeloneNet`, `CoarseSpace.HasCapacityLE`,
  `CoarseSpace.IsUniformlyLocallyFiniteSet`, `CoarseSpace.IsUniformlyLocallyFinite`,
  `CoarseSpace.HasBoundedGeometry`.
- `CoarseSpace.exists_maximal_isSeparated_superset`,
  `CoarseSpace.isDeloneNet_of_maximal_isSeparated`, `CoarseSpace.exists_isDeloneNet_superset`,
  `CoarseSpace.IsControlled.exists_isDeloneNet`.
- `CoarseSpace.instIsUniformlyLocallyFiniteOfFinite`, `CoarseSpace.instIsUniformlyLocallyFiniteBot`,
  `CoarseSpace.hasBoundedGeometry_of_isBounded_univ`,
  `CoarseSpace.instHasBoundedGeometryOfBoundedSpace`,
  `CoarseSpace.IsUniformlyLocallyFiniteSet.of_isSeparated_inv_comp`,
  `CoarseSpace.IsUniformlyLocallyFiniteSet.isUniformlyLocallyFinite_subtype`,
  `CoarseSpace.HasBoundedGeometry.exists_isUniformlyLocallyFinite_subtype`,
  `Subtype.instIsUniformlyLocallyFinite`, `Subtype.instHasBoundedGeometry`,
  `Prod.instIsUniformlyLocallyFinite`, `Prod.instHasBoundedGeometry`,
  `Pi.instIsUniformlyLocallyFinite`, `Pi.instHasBoundedGeometry`.
- `CoarseSpace.isUniformlyLocallyFinite_int`, `CoarseSpace.hasBoundedGeometry_int`,
  `CoarseSpace.hasBoundedGeometry_real`, `CoarseSpace.not_isUniformlyLocallyFinite_real`,
  `CoarseSpace.hasBoundedGeometry_euclideanSpace`,
  `CoarseSpace.not_isUniformlyLocallyFinite_euclideanSpace`,
  `CoarseSpace.not_hasBoundedGeometry_boundedContinuousFunction_nat_real`.
-/

@[expose] public section

open Set BoundedContinuousFunction
open scoped SetRel BoundedContinuousFunction symmDiff

namespace CoarseSpace

section DeloneNets

variable {X : Type*} {U U' V V' : SetRel X X} {N : Set X}

/-- A subset `N ⊆ X` is a **(U, V)-Delone net** in `X` if `N` is `U`-separated
(`SetRel.IsSeparated U N`) and `V.image N = Set.univ`. -/
def IsDeloneNet (U V : SetRel X X) (N : Set X) : Prop :=
  U.IsSeparated N ∧ V.image N = Set.univ

theorem isDeloneNet_def (U V : SetRel X X) (N : Set X) :
    IsDeloneNet U V N ↔ U.IsSeparated N ∧ V.image N = Set.univ := Iff.rfl

@[simp, grind =] theorem isDeloneNet_iff :
    IsDeloneNet U V N ↔ U.IsSeparated N ∧ V.image N = Set.univ := Iff.rfl

/-- `V.image N = Set.univ` holds if and only if `N` is a `V.inv`-cover of `Set.univ`. -/
theorem image_eq_univ_iff_inv_isCover :
    V.image N = Set.univ ↔ V.inv.IsCover Set.univ N := by
  simp only [eq_univ_iff_forall, SetRel.mem_image, SetRel.IsCover, mem_univ, forall_const,
    SetRel.mem_inv]

/-- For a symmetric relation `V`, `V.image N = Set.univ` holds iff `N` is a `V`-cover of
`Set.univ`. -/
theorem image_eq_univ_iff_isCover [V.IsSymm] :
    V.image N = Set.univ ↔ V.IsCover Set.univ N := by
  rw [image_eq_univ_iff_inv_isCover, SetRel.inv_eq_self]

/-- Characterization of `CoarseSpace.IsDeloneNet` via `SetRel.IsSeparated` and
`V.inv.IsCover Set.univ N`. -/
theorem isDeloneNet_iff_inv_isCover :
    IsDeloneNet U V N ↔ U.IsSeparated N ∧ V.inv.IsCover Set.univ N := by
  rw [isDeloneNet_iff, image_eq_univ_iff_inv_isCover]

/-- For symmetric `V`, `IsDeloneNet U V N` holds iff `U.IsSeparated N` and
`V.IsCover Set.univ N`. -/
theorem isDeloneNet_iff_isCover [V.IsSymm] :
    IsDeloneNet U V N ↔ U.IsSeparated N ∧ V.IsCover Set.univ N := by
  rw [isDeloneNet_iff, image_eq_univ_iff_isCover]

/-- An `(U, V)`-Delone net is `U`-separated. -/
theorem IsDeloneNet.isSeparated (h : IsDeloneNet U V N) : U.IsSeparated N := h.1

/-- An `(U, V)`-Delone net satisfies `V.image N = Set.univ`. -/
theorem IsDeloneNet.image_eq_univ (h : IsDeloneNet U V N) : V.image N = Set.univ := h.2

/-- Monotonicity of `IsDeloneNet`: shrinking the separation gauge `U' ⊆ U` and enlarging the
covering gauge `V ⊆ V'` preserves the Delone-net property. -/
theorem IsDeloneNet.mono (h : IsDeloneNet U V N) (hU : U' ⊆ U) (hV : V ⊆ V') :
    IsDeloneNet U' V' N :=
  ⟨h.1.mono_left hU, univ_subset_iff.mp (h.2.symm.subset.trans (SetRel.image_subset_image_left hV))⟩

/-- Every `(U, V)`-Delone net with controlled covering gauge `V` is coarsely dense in `X`. -/
theorem IsDeloneNet.isCoarselyDense [CoarseSpace X] (h : IsDeloneNet U V N) (hV : IsControlled V) :
    IsCoarselyDense N :=
  ⟨V, hV, h.2⟩

end DeloneNets

section CapacityAndUniformLocalFiniteness

variable {X Y : Type*}

/-- A subset `S ⊆ X` has **`E`-capacity at most `m`** if every controlled slice
`S ∩ E.image {x}` has extended cardinality at most `m : ℕ∞`. Using `Set.encard` avoids junk values
on infinite slices (`s.encard = ⊤`). -/
def HasCapacityLE (E : SetRel X X) (m : ℕ) (S : Set X) : Prop :=
  ∀ x : X, (S ∩ E.image {x}).encard ≤ m

theorem hasCapacityLE_def (E : SetRel X X) (m : ℕ) (S : Set X) :
    HasCapacityLE E m S ↔ ∀ x : X, (S ∩ E.image {x}).encard ≤ m := Iff.rfl

theorem hasCapacityLE_iff {E : SetRel X X} {m : ℕ} {S : Set X} :
    HasCapacityLE E m S ↔ ∀ x : X, (S ∩ E.image {x}).encard ≤ m := Iff.rfl

/-- `HasCapacityLE E m S` holds iff every slice `S ∩ E.image {x}` is finite and has `Set.ncard`
at most `m`. -/
theorem hasCapacityLE_iff_finite_ncard_le {E : SetRel X X} {m : ℕ} {S : Set X} :
    HasCapacityLE E m S ↔ ∀ x : X, (S ∩ E.image {x}).Finite ∧ (S ∩ E.image {x}).ncard ≤ m := by
  simp_rw [hasCapacityLE_iff, encard_le_coe_iff_finite_ncard_le]

/-- `HasCapacityLE E m S` holds iff every slice `S ∩ E.image {x}` is witnessed by a `Finset X`
of cardinality at most `m`. -/
theorem hasCapacityLE_iff_exists_finset {E : SetRel X X} {m : ℕ} {S : Set X} :
    HasCapacityLE E m S ↔
      ∀ x : X, ∃ F : Finset X, (F : Set X) = S ∩ E.image {x} ∧ F.card ≤ m := by
  rw [hasCapacityLE_iff_finite_ncard_le]
  refine forall_congr' fun x ↦ ⟨fun ⟨hfin, hle⟩ ↦ ⟨hfin.toFinset, hfin.coe_toFinset, ?_⟩, ?_⟩
  · rwa [← ncard_eq_toFinset_card _ hfin]
  · rintro ⟨F, hF, hle⟩
    exact ⟨hF ▸ F.finite_toSet, by rwa [← hF, ncard_coe_finset]⟩

@[simp, grind .] theorem hasCapacityLE_empty (E : SetRel X X) (m : ℕ) :
    HasCapacityLE E m (∅ : Set X) := by
  simp [HasCapacityLE]

/-- Monotonicity of `HasCapacityLE` in subset, relation, and capacity bound. -/
theorem HasCapacityLE.mono {E₁ E₂ : SetRel X X} {m₁ m₂ : ℕ} {S₁ S₂ : Set X}
    (h : HasCapacityLE E₂ m₁ S₂) (hE : E₁ ⊆ E₂) (hm : m₁ ≤ m₂) (hS : S₁ ⊆ S₂) :
    HasCapacityLE E₁ m₂ S₁ := fun x ↦
  (encard_le_encard (inter_subset_inter hS (SetRel.image_subset_image_left hE))).trans
    ((h x).trans (Nat.cast_le.mpr hm))

/-- Under `HasCapacityLE E m S`, every singleton slice `S ∩ E.image {x}` is finite. -/
theorem HasCapacityLE.finite_slice {E : SetRel X X} {m : ℕ} {S : Set X}
    (h : HasCapacityLE E m S) (x : X) : (S ∩ E.image {x}).Finite :=
  finite_of_encard_le_coe (h x)

/-- Under `HasCapacityLE E m S`, `S ∩ E.image F` is finite for every finite `F ⊆ X`. -/
theorem HasCapacityLE.finite_inter_image_of_finite {E : SetRel X X} {m : ℕ} {S F : Set X}
    (h : HasCapacityLE E m S) (hF : F.Finite) : (S ∩ E.image F).Finite := by
  refine (hF.biUnion fun x _ ↦ h.finite_slice x).subset ?_
  rintro y ⟨hyS, x, hxF, hxy⟩
  exact mem_iUnion₂.mpr ⟨x, hxF, hyS, x, mem_singleton x, hxy⟩

/-- Every relation contained in `SetRel.id` has capacity at most `1` on any subset `S ⊆ X`. -/
theorem hasCapacityLE_one_of_subset_id {E : SetRel X X} (hE : E ⊆ SetRel.id) (S : Set X) :
    HasCapacityLE E 1 S := fun x ↦ by
  refine (encard_le_encard (t := {x}) ?_).trans (by simp)
  rintro y ⟨_, z, hz, hzy⟩
  rw [mem_singleton_iff] at hz ⊢
  exact (SetRel.mem_id.mp (hE hzy)).symm.trans hz

/-- A subset `S ⊆ X` is **uniformly locally finite** in `CoarseSpace X` if for every controlled
entourage `E`, `S` has `E`-capacity at most some `m : ℕ`. -/
def IsUniformlyLocallyFiniteSet [CoarseSpace X] (S : Set X) : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ m : ℕ, HasCapacityLE E m S

theorem isUniformlyLocallyFiniteSet_def [CoarseSpace X] (S : Set X) :
    IsUniformlyLocallyFiniteSet S ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ m : ℕ, HasCapacityLE E m S := Iff.rfl

@[simp, grind .] theorem isUniformlyLocallyFiniteSet_empty [CoarseSpace X] :
    IsUniformlyLocallyFiniteSet (∅ : Set X) :=
  fun E _ ↦ ⟨0, hasCapacityLE_empty E 0⟩

/-- Subsets of uniformly locally finite sets are uniformly locally finite. -/
theorem IsUniformlyLocallyFiniteSet.mono [CoarseSpace X] {S T : Set X}
    (hT : IsUniformlyLocallyFiniteSet T) (hST : S ⊆ T) : IsUniformlyLocallyFiniteSet S :=
  fun _ hE ↦ let ⟨m, hm⟩ := hT hE; ⟨m, hm.mono Subset.rfl le_rfl hST⟩

/-- Every finite subset of a coarse space is uniformly locally finite. -/
theorem _root_.Set.Finite.isUniformlyLocallyFiniteSet [CoarseSpace X] {S : Set X} (hS : S.Finite) :
    IsUniformlyLocallyFiniteSet S := by
  obtain ⟨m, hm⟩ := hS.exists_encard_eq_coe
  exact fun E _ ↦ ⟨m, fun x ↦ (encard_le_encard inter_subset_left).trans hm.le⟩

@[simp, grind .] theorem isUniformlyLocallyFiniteSet_singleton [CoarseSpace X] (x : X) :
    IsUniformlyLocallyFiniteSet ({x} : Set X) :=
  (finite_singleton x).isUniformlyLocallyFiniteSet

/-- If `S ⊆ X` is uniformly locally finite and `B ⊆ X` is finitely coarsely bounded, then `S ∩ B`
is finite. -/
theorem IsUniformlyLocallyFiniteSet.finite_inter_isBounded [CoarseSpace X] {S B : Set X}
    (hS : IsUniformlyLocallyFiniteSet S) (hB : IsBounded B) : (S ∩ B).Finite := by
  rcases hB with ⟨F, hF, E, hE, hsub⟩
  obtain ⟨m, hm⟩ := hS hE
  exact (hm.finite_inter_image_of_finite hF).subset (inter_subset_inter_right S hsub)

/-- Antitonicity of `IsUniformlyLocallyFiniteSet` with respect to coarse-structure refinement. -/
theorem IsUniformlyLocallyFiniteSet.anti_coarseSpace {c₁ c₂ : CoarseSpace X} (hle : c₁ ≤ c₂)
    {S : Set X} (hS : @IsUniformlyLocallyFiniteSet X c₂ S) :
    @IsUniformlyLocallyFiniteSet X c₁ S :=
  fun _ hE ↦ hS (hle hE)

/-- Pullback of uniform local finiteness along a map `f : X → Y` that is injective on `N ⊆ X` and
maps `X`-controlled entourages to `Y`-controlled entourages (`cX ≤ comap f cY`). -/
theorem IsUniformlyLocallyFiniteSet.of_injOn_image [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} {N : Set X} (hborn : ∀ ⦃E : SetRel X X⦄, IsControlled E →
      IsControlled (Prod.map f f '' E))
    (hinj : InjOn f N) (hfN : IsUniformlyLocallyFiniteSet (f '' N)) :
    IsUniformlyLocallyFiniteSet N := by
  intro E hE
  obtain ⟨m, hm⟩ := hfN (hborn hE)
  refine ⟨m, fun x ↦ (encard_le_encard_of_injOn ?_ (hinj.mono inter_subset_left)).trans (hm (f x))⟩
  rintro x' ⟨hx'N, z, hz, hzx'⟩
  have hzEq : z = x := mem_singleton_iff.mp hz
  exact ⟨⟨x', hx'N, rfl⟩, f x, mem_singleton (f x), ⟨(x, x'), hzEq ▸ hzx', rfl⟩⟩

variable (X) in
/-- A coarse space `X` is **uniformly locally finite** if `Set.univ : Set X` is uniformly locally
finite in `X`, i.e., every controlled entourage has bounded slice cardinality across `X`. -/
class IsUniformlyLocallyFinite [CoarseSpace X] : Prop where
  /-- Every controlled entourage admits a finite uniform slice capacity bound on `Set.univ`. -/
  exists_hasCapacityLE : ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ m : ℕ, HasCapacityLE E m Set.univ

theorem isUniformlyLocallyFinite_iff [CoarseSpace X] :
    IsUniformlyLocallyFinite X ↔
      ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ m : ℕ, HasCapacityLE E m Set.univ :=
  ⟨fun h ↦ h.exists_hasCapacityLE, fun h ↦ ⟨h⟩⟩

/-- `X` is uniformly locally finite iff `Set.univ : Set X` is a uniformly locally finite subset. -/
theorem isUniformlyLocallyFinite_iff_univ [CoarseSpace X] :
    IsUniformlyLocallyFinite X ↔ IsUniformlyLocallyFiniteSet (Set.univ : Set X) :=
  isUniformlyLocallyFinite_iff

/-- In a uniformly locally finite coarse space, `Set.univ` is a uniformly locally finite subset. -/
@[simp, grind .] theorem isUniformlyLocallyFiniteSet_univ [CoarseSpace X]
    [IsUniformlyLocallyFinite X] : IsUniformlyLocallyFiniteSet (Set.univ : Set X) :=
  IsUniformlyLocallyFinite.exists_hasCapacityLE

/-- In a uniformly locally finite coarse space, every subset is uniformly locally finite. -/
theorem IsUniformlyLocallyFinite.isUniformlyLocallyFiniteSet [CoarseSpace X]
    [IsUniformlyLocallyFinite X] (S : Set X) : IsUniformlyLocallyFiniteSet S :=
  isUniformlyLocallyFiniteSet_univ.mono (subset_univ S)

/-- In a uniformly locally finite coarse space, every finitely coarsely bounded set is finite. -/
theorem IsBounded.finite [CoarseSpace X] [IsUniformlyLocallyFinite X] {B : Set X}
    (hB : IsBounded B) : B.Finite := by
  simpa only [univ_inter] using isUniformlyLocallyFiniteSet_univ.finite_inter_isBounded hB

/-- Every finite coarse space is uniformly locally finite. -/
instance instIsUniformlyLocallyFiniteOfFinite [CoarseSpace X] [Finite X] :
    IsUniformlyLocallyFinite X :=
  ⟨(finite_univ (α := X)).isUniformlyLocallyFiniteSet⟩

/-- The discrete coarse space `(X, ⊥)` is uniformly locally finite (with slice capacity `≤ 1`). -/
instance instIsUniformlyLocallyFiniteBot (X : Type*) : @IsUniformlyLocallyFinite X ⊥ :=
  @IsUniformlyLocallyFinite.mk X ⊥
    fun _ hE ↦ ⟨1, hasCapacityLE_one_of_subset_id (isControlled_bot_iff.mp hE) Set.univ⟩

/-- Subspace characterization of uniform local finiteness: `S ⊆ X` is uniformly locally finite in
`X` if and only if `(S, Subtype.instCoarseSpace)` is a uniformly locally finite coarse space. -/
theorem IsUniformlyLocallyFiniteSet.isUniformlyLocallyFinite_subtype [CoarseSpace X] {S : Set X} :
    IsUniformlyLocallyFiniteSet S ↔ @IsUniformlyLocallyFinite S Subtype.instCoarseSpace := by
  refine ⟨fun hS ↦ ⟨?_⟩, fun hSub E hE ↦ ?_⟩
  · exact IsUniformlyLocallyFiniteSet.of_injOn_image (f := Subtype.val) (N := Set.univ)
      (fun _ hE ↦ hE) Subtype.val_injective.injOn (by simpa [Subtype.range_coe] using hS)
  · let ESub : SetRel S S := Prod.map (Subtype.val : S → X) Subtype.val ⁻¹' (E.inv ○ E)
    have hE_sub : @IsControlled S Subtype.instCoarseSpace ESub :=
      isControlled_comap_preimage (hE.inv.comp hE)
    obtain ⟨m, hm⟩ := hSub.exists_hasCapacityLE hE_sub
    refine ⟨m, fun x ↦ ?_⟩
    rcases (S ∩ E.image {x}).eq_empty_or_nonempty with hempty | ⟨s₀, hs₀S, x', hx', hx's₀⟩
    · rw [hempty]; simp
    · have hxEq : x' = x := mem_singleton_iff.mp hx'
      have hxs₀ : (x, s₀) ∈ E := hxEq ▸ hx's₀
      let u₀ : S := ⟨s₀, hs₀S⟩
      have hsub : S ∩ E.image {x} ⊆ Subtype.val '' (Set.univ ∩ SetRel.image ESub {u₀}) := by
        rintro s ⟨hsS, z, hz, hzs⟩
        have hzEq : z = x := mem_singleton_iff.mp hz
        exact ⟨⟨s, hsS⟩, ⟨trivial, u₀, mem_singleton u₀, ⟨x, hxs₀, hzEq ▸ hzs⟩⟩, rfl⟩
      exact (encard_le_encard hsub).trans ((encard_image_le Subtype.val _).trans (hm u₀))

/-- Every subset of a uniformly locally finite coarse space induces a uniformly locally finite
subspace coarse structure. -/
theorem IsUniformlyLocallyFinite.subtype [CoarseSpace X] [IsUniformlyLocallyFinite X]
    (p : X → Prop) : @IsUniformlyLocallyFinite (Subtype p) Subtype.instCoarseSpace :=
  IsUniformlyLocallyFiniteSet.isUniformlyLocallyFinite_subtype.mp
    (IsUniformlyLocallyFinite.isUniformlyLocallyFiniteSet {x | p x})

variable (X) in
/-- A coarse space `X` has **bounded geometry** if it admits a coarsely dense subset `C ⊆ X`
that is uniformly locally finite in `X`. -/
class HasBoundedGeometry [CoarseSpace X] : Prop where
  /-- Existence of a coarsely dense uniformly locally finite gauge `C ⊆ X`. -/
  exists_gauge : ∃ C : Set X, IsCoarselyDense C ∧ IsUniformlyLocallyFiniteSet C

theorem hasBoundedGeometry_iff [CoarseSpace X] :
    HasBoundedGeometry X ↔ ∃ C : Set X, IsCoarselyDense C ∧ IsUniformlyLocallyFiniteSet C :=
  ⟨fun h ↦ h.exists_gauge, fun h ↦ ⟨h⟩⟩

/-- Every uniformly locally finite coarse space has bounded geometry (witnessed by `Set.univ`). -/
instance IsUniformlyLocallyFinite.hasBoundedGeometry [CoarseSpace X]
    [IsUniformlyLocallyFinite X] : HasBoundedGeometry X :=
  ⟨⟨Set.univ, isCoarselyDense_univ, isUniformlyLocallyFiniteSet_univ⟩⟩

/-- The discrete coarse space `(X, ⊥)` has bounded geometry. -/
instance instHasBoundedGeometryBot (X : Type*) : @HasBoundedGeometry X ⊥ :=
  @IsUniformlyLocallyFinite.hasBoundedGeometry X ⊥ (instIsUniformlyLocallyFiniteBot X)

/-- Every coarsely bounded space (`IsBounded (Set.univ : Set X)`) has bounded geometry: on empty
types `∅` is coarsely dense, and on nonempty types a finite witness `F` covers `Set.univ`. -/
theorem hasBoundedGeometry_of_isBounded_univ [CoarseSpace X]
    (h : IsBounded (Set.univ : Set X)) : HasBoundedGeometry X := by
  rcases isEmpty_or_nonempty X with hEmpty | _
  · exact ⟨⟨∅, isCoarselyDense_empty_iff.mpr hEmpty, isUniformlyLocallyFiniteSet_empty⟩⟩
  · rcases h with ⟨F, hF, E, hE, hcov⟩
    exact ⟨⟨F, ⟨E, hE, univ_subset_iff.mp hcov⟩, hF.isUniformlyLocallyFiniteSet⟩⟩

/-- The indiscrete coarse space `(X, ⊤)` has bounded geometry. -/
instance instHasBoundedGeometryTop (X : Type*) : @HasBoundedGeometry X ⊤ :=
  @hasBoundedGeometry_of_isBounded_univ X ⊤
    ((@IsSmall.isBounded X ⊤ Set.univ) (isControlled_top _))

/-- Every bounded pseudometric space has bounded geometry under `ofPseudoMetricSpace X`. -/
instance instHasBoundedGeometryOfBoundedSpace (X : Type*) [PseudoMetricSpace X] [BoundedSpace X] :
    @HasBoundedGeometry X (ofPseudoMetricSpace X) :=
  @hasBoundedGeometry_of_isBounded_univ X (ofPseudoMetricSpace X)
    (isBounded_ofPseudoMetricSpace_iff.mpr (Bornology.isBounded_univ.mpr ‹_›))

/-- If `X` has bounded geometry, then `X` contains a coarsely dense subset `C` whose subspace
coarse structure is uniformly locally finite. -/
theorem HasBoundedGeometry.exists_isUniformlyLocallyFinite_subtype [CoarseSpace X]
    [HasBoundedGeometry X] :
    ∃ C : Set X, IsCoarselyDense C ∧ @IsUniformlyLocallyFinite C Subtype.instCoarseSpace := by
  obtain ⟨C, hC_dense, hC_ulf⟩ := HasBoundedGeometry.exists_gauge (X := X)
  exact ⟨C, hC_dense, IsUniformlyLocallyFiniteSet.isUniformlyLocallyFinite_subtype.mp hC_ulf⟩

end CapacityAndUniformLocalFiniteness

section ExistenceAndTransfer

variable {X Y : Type*}

/-- **Zorn existence of maximal `U`-separated supersets**: for any binary relation `U : SetRel X X`
and any `U`-separated subset `S₀ ⊆ X`, there exists a maximal `U`-separated subset `N ⊆ X`
containing `S₀`. -/
theorem exists_maximal_isSeparated_superset {U : SetRel X X} {S₀ : Set X}
    (hS₀ : U.IsSeparated S₀) :
    ∃ N : Set X, S₀ ⊆ N ∧ Maximal (fun S ↦ U.IsSeparated S) N := by
  refine zorn_subset_nonempty {S : Set X | U.IsSeparated S} ?_ S₀ hS₀
  intro c hc hchain _
  refine ⟨⋃₀ c, fun x ⟨Sx, hSx, hx⟩ y ⟨Sy, hSy, hy⟩ hne ↦ ?_, fun S hS ↦ subset_sUnion_of_mem hS⟩
  rcases hchain.total hSx hSy with hSub | hSub
  · exact hc hSy (hSub hx) hy hne
  · exact hc hSx hx (hSub hy) hne

/-- Every maximal `U`-separated subset of `X` for a reflexive symmetric relation `U` is a
`(U, U)`-Delone net (`IsDeloneNet U U N`). -/
theorem isDeloneNet_of_maximal_isSeparated {U : SetRel X X} [U.IsRefl] [U.IsSymm] {N : Set X}
    (hN : Maximal (fun S ↦ U.IsSeparated S) N) : IsDeloneNet U U N := by
  rw [isDeloneNet_iff_isCover]
  refine ⟨hN.prop, SetRel.IsCover.of_maximal_isSeparated ⟨⟨subset_univ N, hN.prop⟩, ?_⟩⟩
  rintro S ⟨_, hS⟩ hNS
  exact hN.le_of_ge hS hNS

/-- Given any reflexive symmetric relation `U` and `U`-separated `S₀ ⊆ X`, `S₀` extends to a
`(U, U)`-Delone net `N ⊆ X`. -/
theorem exists_isDeloneNet_superset {U : SetRel X X} [U.IsRefl] [U.IsSymm] {S₀ : Set X}
    (hS₀ : U.IsSeparated S₀) : ∃ N : Set X, S₀ ⊆ N ∧ IsDeloneNet U U N := by
  obtain ⟨N, hS₀N, hmax⟩ := exists_maximal_isSeparated_superset hS₀
  exact ⟨N, hS₀N, isDeloneNet_of_maximal_isSeparated hmax⟩

/-- Every reflexive symmetric controlled entourage `U` in a coarse space `X` admits a
`(U, U)`-Delone net `N ⊆ X` (which is in particular coarsely dense in `X`). -/
theorem IsControlled.exists_isDeloneNet [CoarseSpace X] {U : SetRel X X} [U.IsRefl] [U.IsSymm]
    (hU : IsControlled U) : ∃ N : Set X, IsDeloneNet U U N ∧ IsCoarselyDense N := by
  obtain ⟨N, -, hN⟩ := exists_isDeloneNet_superset (U := U) SetRel.IsSeparated.empty
  exact ⟨N, hN, hN.isCoarselyDense hU⟩

/-- **Separated-subset slice transfer**: if `C ⊆ X` is uniformly locally finite in `X` and covers
`X` at controlled scale `V` (`V.image C = Set.univ`), then every `(V.inv ○ V)`-separated subset
`S ⊆ X` is uniformly locally finite in `X`. -/
theorem IsUniformlyLocallyFiniteSet.of_isSeparated_inv_comp [CoarseSpace X] {C S : Set X}
    {V : SetRel X X} (hV : IsControlled V) (hcov : V.image C = Set.univ)
    (hC : IsUniformlyLocallyFiniteSet C) (hS : (V.inv ○ V).IsSeparated S) :
    IsUniformlyLocallyFiniteSet S := by
  classical
  have hex : ∀ x : X, ∃ c ∈ C, (c, x) ∈ V := fun x ↦ by
    simpa only [SetRel.mem_image] using hcov.symm.subset (mem_univ x)
  choose π hπC hπV using hex
  have hπ_inj : InjOn π S := by
    intro s₁ hs₁ s₂ hs₂ hEq
    by_contra hne
    exact hS hs₁ hs₂ hne ⟨π s₁, hπV s₁, hEq ▸ hπV s₂⟩
  intro E hE
  obtain ⟨m, hm⟩ := hC (hE.comp hV.inv)
  refine ⟨m, fun x ↦ ?_⟩
  have hmaps : MapsTo π (S ∩ E.image {x}) (C ∩ (E ○ V.inv).image {x}) := by
    rintro s ⟨_, z, hz, hzs⟩
    have hzEq : z = x := mem_singleton_iff.mp hz
    exact ⟨hπC s, x, mem_singleton x, ⟨s, hzEq ▸ hzs, hπV s⟩⟩
  exact (encard_le_encard_of_injOn hmaps (hπ_inj.mono inter_subset_left)).trans (hm x)

/-- Coarse-embedding descent helper for `HasBoundedGeometry`: if `f : X → Y` induces `X`'s coarse
structure (`‹CoarseSpace X› = comap f ‹CoarseSpace Y›`) and `Y` has bounded geometry, then `X`
has bounded geometry. This furnishes the core pullback descent step for coarse embeddings. -/
theorem hasBoundedGeometry_of_comap_eq [cX : CoarseSpace X] [cY : CoarseSpace Y] {f : X → Y}
    (hf : cX = comap f cY) [HasBoundedGeometry Y] : HasBoundedGeometry X := by
  obtain ⟨C, ⟨V, hV, hcov⟩, hC⟩ := HasBoundedGeometry.exists_gauge (X := Y)
  let W : SetRel Y Y := SetRel.id ∪ (V.inv ○ V)
  have hW_ctrl : IsControlled W := isControlled_id.union (hV.inv.comp hV)
  have hW_refl : W.IsRefl := ⟨fun _ ↦ Or.inl rfl⟩
  have hW_symm : W.IsSymm := ⟨fun _ _ h ↦ h.elim (fun hid ↦ Or.inl hid.symm)
    fun ⟨z, h₁, h₂⟩ ↦ Or.inr ⟨z, h₂, h₁⟩⟩
  let U : SetRel X X := Prod.map f f ⁻¹' W
  have hU_ctrl : IsControlled U := hf ▸ isControlled_comap_preimage hW_ctrl
  have hU_refl : U.IsRefl := @SetRel.isRefl_preimage Y X W f hW_refl
  have hU_symm : U.IsSymm := @SetRel.isSymm_preimage Y X W f hW_symm
  obtain ⟨N, hN_delone, hN_dense⟩ := @IsControlled.exists_isDeloneNet X cX U hU_refl hU_symm hU_ctrl
  have hinj : InjOn f N := by
    intro x₁ hx₁ x₂ hx₂ hEq
    by_contra hne
    exact hN_delone.isSeparated hx₁ hx₂ hne (Or.inl hEq)
  have hfN_sep : (V.inv ○ V).IsSeparated (f '' N) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne hrel
    exact hN_delone.isSeparated hx₁ hx₂ (fun hEq ↦ hne (congrArg f hEq)) (Or.inr hrel)
  have hfN_ulf : IsUniformlyLocallyFiniteSet (f '' N) :=
    hC.of_isSeparated_inv_comp hV hcov hfN_sep
  have hborn : ∀ ⦃E : SetRel X X⦄, IsControlled E → IsControlled (Prod.map f f '' E) := by
    intro E hE; exact isControlled_comap_iff.mp (hf ▸ hE)
  exact ⟨⟨N, hN_dense, IsUniformlyLocallyFiniteSet.of_injOn_image hborn hinj hfN_ulf⟩⟩

/-- Every subspace `(Subtype p, Subtype.instCoarseSpace)` of a bounded-geometry coarse space has
bounded geometry. -/
theorem HasBoundedGeometry.subtype [CoarseSpace X] [HasBoundedGeometry X] (p : X → Prop) :
    @HasBoundedGeometry (Subtype p) Subtype.instCoarseSpace :=
  hasBoundedGeometry_of_comap_eq (f := Subtype.val) rfl

end ExistenceAndTransfer

section Products

variable {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]

/-- Product of two coarsely dense subsets is coarsely dense in `X × Y`. -/
theorem IsCoarselyDense.prod {C₁ : Set X} {C₂ : Set Y} (h₁ : IsCoarselyDense C₁)
    (h₂ : IsCoarselyDense C₂) : IsCoarselyDense (C₁ ×ˢ C₂) := by
  rcases h₁ with ⟨V₁, hV₁, hcov₁⟩
  rcases h₂ with ⟨V₂, hV₂, hcov₂⟩
  refine ⟨{q : (X × Y) × (X × Y) | (q.1.1, q.2.1) ∈ V₁ ∧ (q.1.2, q.2.2) ∈ V₂}, ?_, ?_⟩
  · rw [isControlled_prod_iff]
    refine ⟨hV₁.mono ?_, hV₂.mono ?_⟩
    · rintro _ ⟨q, hq, rfl⟩; exact hq.1
    · rintro _ ⟨q, hq, rfl⟩; exact hq.2
  · refine eq_univ_of_forall fun ⟨x, y⟩ ↦ ?_
    obtain ⟨c₁, hc₁, hxc₁⟩ : x ∈ V₁.image C₁ := hcov₁.symm ▸ mem_univ x
    obtain ⟨c₂, hc₂, hyc₂⟩ : y ∈ V₂.image C₂ := hcov₂.symm ▸ mem_univ y
    exact ⟨(c₁, c₂), ⟨hc₁, hc₂⟩, hxc₁, hyc₂⟩

/-- Product of two uniformly locally finite subsets is uniformly locally finite in `X × Y`. -/
theorem IsUniformlyLocallyFiniteSet.prod {C₁ : Set X} {C₂ : Set Y}
    (h₁ : IsUniformlyLocallyFiniteSet C₁) (h₂ : IsUniformlyLocallyFiniteSet C₂) :
    IsUniformlyLocallyFiniteSet (C₁ ×ˢ C₂) := by
  intro E hE
  rw [isControlled_prod_iff] at hE
  let E₁ : SetRel X X := Prod.map Prod.fst Prod.fst '' E
  let E₂ : SetRel Y Y := Prod.map Prod.snd Prod.snd '' E
  obtain ⟨m₁, hm₁⟩ := h₁ hE.1
  obtain ⟨m₂, hm₂⟩ := h₂ hE.2
  refine ⟨m₁ * m₂, fun ⟨x, y⟩ ↦ ?_⟩
  have hsub : (C₁ ×ˢ C₂) ∩ E.image {(x, y)} ⊆
      (C₁ ∩ E₁.image {x}) ×ˢ (C₂ ∩ E₂.image {y}) := by
    rintro ⟨c₁, c₂⟩ ⟨⟨hc₁, hc₂⟩, z, hz, hz_rel⟩
    have hzEq : z = (x, y) := mem_singleton_iff.mp hz
    have hrel : ((x, y), (c₁, c₂)) ∈ E := hzEq ▸ hz_rel
    exact ⟨⟨hc₁, x, mem_singleton x, ⟨((x, y), (c₁, c₂)), hrel, rfl⟩⟩,
      ⟨hc₂, y, mem_singleton y, ⟨((x, y), (c₁, c₂)), hrel, rfl⟩⟩⟩
  calc
    ((C₁ ×ˢ C₂) ∩ E.image {(x, y)}).encard
        ≤ ((C₁ ∩ E₁.image {x}) ×ˢ (C₂ ∩ E₂.image {y})).encard := encard_le_encard hsub
    _ = (C₁ ∩ E₁.image {x}).encard * (C₂ ∩ E₂.image {y}).encard := encard_prod
    _ ≤ (m₁ : ℕ∞) * (m₂ : ℕ∞) := mul_le_mul' (hm₁ x) (hm₂ y)
    _ = ((m₁ * m₂ : ℕ) : ℕ∞) := by push_cast; rfl

end Products

end CoarseSpace

/-- Canonical subspace permanence for `CoarseSpace.IsUniformlyLocallyFinite`. -/
instance Subtype.instIsUniformlyLocallyFinite {X : Type*} [CoarseSpace X]
    [CoarseSpace.IsUniformlyLocallyFinite X] {p : X → Prop} :
    CoarseSpace.IsUniformlyLocallyFinite (Subtype p) :=
  CoarseSpace.IsUniformlyLocallyFinite.subtype p

/-- Canonical subspace permanence for `CoarseSpace.HasBoundedGeometry`. -/
instance Subtype.instHasBoundedGeometry {X : Type*} [CoarseSpace X]
    [CoarseSpace.HasBoundedGeometry X] {p : X → Prop} :
    CoarseSpace.HasBoundedGeometry (Subtype p) :=
  CoarseSpace.HasBoundedGeometry.subtype p

/-- Binary product permanence for `CoarseSpace.IsUniformlyLocallyFinite`. -/
instance Prod.instIsUniformlyLocallyFinite {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    [CoarseSpace.IsUniformlyLocallyFinite X] [CoarseSpace.IsUniformlyLocallyFinite Y] :
    CoarseSpace.IsUniformlyLocallyFinite (X × Y) := by
  rw [CoarseSpace.isUniformlyLocallyFinite_iff_univ, ← Set.univ_prod_univ]
  exact CoarseSpace.isUniformlyLocallyFiniteSet_univ.prod
    CoarseSpace.isUniformlyLocallyFiniteSet_univ

/-- Binary product permanence for `CoarseSpace.HasBoundedGeometry`. -/
instance Prod.instHasBoundedGeometry {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    [CoarseSpace.HasBoundedGeometry X] [CoarseSpace.HasBoundedGeometry Y] :
    CoarseSpace.HasBoundedGeometry (X × Y) := by
  obtain ⟨C₁, h₁d, h₁u⟩ := CoarseSpace.HasBoundedGeometry.exists_gauge (X := X)
  obtain ⟨C₂, h₂d, h₂u⟩ := CoarseSpace.HasBoundedGeometry.exists_gauge (X := Y)
  exact ⟨⟨C₁ ×ˢ C₂, h₁d.prod h₂d, h₁u.prod h₂u⟩⟩

namespace CoarseSpace

section PiProducts

/-- Indexed product of coarsely dense subsets is coarsely dense in `∀ i, X i`. -/
theorem IsCoarselyDense.pi {ι : Type*} {X : ι → Type*} [∀ i, CoarseSpace (X i)]
    {C : ∀ i, Set (X i)} (hC : ∀ i, IsCoarselyDense (C i)) :
    IsCoarselyDense (Set.pi Set.univ C) := by
  choose V hV hcov using hC
  refine ⟨{q : (∀ i, X i) × (∀ i, X i) | ∀ i, (q.1 i, q.2 i) ∈ V i}, ?_, ?_⟩
  · rw [isControlled_pi_iff]
    intro i
    refine (hV i).mono ?_
    rintro _ ⟨q, hq, rfl⟩; exact hq i
  · refine eq_univ_of_forall fun x ↦ ?_
    have hex : ∀ i, ∃ c ∈ C i, (c, x i) ∈ V i := fun i ↦ by
      simpa only [SetRel.mem_image] using (hcov i).symm.subset (mem_univ (x i))
    choose c hc hcx using hex
    exact ⟨c, fun i _ ↦ hc i, hcx⟩

/-- Finite indexed product of uniformly locally finite subsets is uniformly locally finite in
`∀ i, X i`. -/
theorem IsUniformlyLocallyFiniteSet.pi {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, CoarseSpace (X i)] {C : ∀ i, Set (X i)}
    (hC : ∀ i, IsUniformlyLocallyFiniteSet (C i)) :
    IsUniformlyLocallyFiniteSet (Set.pi Set.univ C) := by
  cases nonempty_fintype ι
  intro E hE
  rw [isControlled_pi_iff] at hE
  let Ei : ∀ i, SetRel (X i) (X i) := fun i ↦ Prod.map (Function.eval i) (Function.eval i) '' E
  choose m hm using fun i ↦ hC i (hE i)
  refine ⟨∏ i, m i, fun x ↦ ?_⟩
  have hsub : Set.pi Set.univ C ∩ E.image {x} ⊆
      Set.pi Set.univ fun i ↦ C i ∩ (Ei i).image {x i} := by
    rintro c ⟨hc, z, hz, hzc⟩ i -
    have hzEq : z = x := mem_singleton_iff.mp hz
    exact ⟨hc i trivial, x i, mem_singleton (x i), ⟨(x, c), hzEq ▸ hzc, rfl⟩⟩
  calc
    (Set.pi Set.univ C ∩ E.image {x}).encard
        ≤ (Set.pi Set.univ fun i ↦ C i ∩ (Ei i).image {x i}).encard := encard_le_encard hsub
    _ = ∏ i, (C i ∩ (Ei i).image {x i}).encard := encard_pi_eq_prod_encard
    _ ≤ ∏ i, (m i : ℕ∞) := Finset.prod_le_prod fun i _ ↦ hm i (x i)
    _ = ((∏ i, m i : ℕ) : ℕ∞) := by push_cast; rfl

end PiProducts

end CoarseSpace

/-- Finite indexed product permanence for `CoarseSpace.IsUniformlyLocallyFinite`. -/
instance Pi.instIsUniformlyLocallyFinite {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, CoarseSpace (X i)] [∀ i, CoarseSpace.IsUniformlyLocallyFinite (X i)] :
    CoarseSpace.IsUniformlyLocallyFinite (∀ i, X i) := by
  rw [CoarseSpace.isUniformlyLocallyFinite_iff_univ]
  have huniv : (Set.univ : Set (∀ i, X i)) = Set.pi Set.univ (fun _ ↦ Set.univ) := by simp
  rw [huniv]
  exact CoarseSpace.IsUniformlyLocallyFiniteSet.pi fun _ ↦
    CoarseSpace.isUniformlyLocallyFiniteSet_univ

/-- Finite indexed product permanence for `CoarseSpace.HasBoundedGeometry`. -/
instance Pi.instHasBoundedGeometry {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, CoarseSpace (X i)] [∀ i, CoarseSpace.HasBoundedGeometry (X i)] :
    CoarseSpace.HasBoundedGeometry (∀ i, X i) := by
  choose C hCd hCu using fun i ↦ CoarseSpace.HasBoundedGeometry.exists_gauge (X := X i)
  exact ⟨⟨Set.pi Set.univ C, CoarseSpace.IsCoarselyDense.pi hCd,
    CoarseSpace.IsUniformlyLocallyFiniteSet.pi hCu⟩⟩

namespace CoarseSpace

section ExamplesAndCounterexamples

/-- Equipped with its metric coarse structure, `ℤ` is uniformly locally finite. -/
theorem isUniformlyLocallyFinite_int :
    @IsUniformlyLocallyFinite ℤ (ofPseudoMetricSpace ℤ) := by
  rw [@isUniformlyLocallyFinite_iff ℤ (ofPseudoMetricSpace ℤ)]
  intro E hE
  rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
  refine ⟨2 * ⌊R⌋₊ + 3, fun x ↦ ?_⟩
  let box : Finset ℤ := Finset.Icc (x - (⌊R⌋₊ : ℤ) - 1) (x + (⌊R⌋₊ : ℤ) + 1)
  have hsub : Set.univ ∩ E.image {x} ⊆ (box : Set ℤ) := by
    rintro y ⟨-, z, hz, hzy⟩
    have hzEq : z = x := mem_singleton_iff.mp hz
    have hd : dist x y ≤ R := hzEq ▸ hR (z, y) hzy
    rw [Int.dist_eq, abs_sub_comm] at hd
    rcases abs_le.mp hd with ⟨hlo, hhi⟩
    have hR_lt : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
    have hlo' : ((x - (⌊R⌋₊ : ℤ) - 1 : ℤ) : ℝ) < (y : ℝ) := by push_cast; linarith
    have hhi' : (y : ℝ) < ((x + (⌊R⌋₊ : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨(Int.cast_lt.mp hlo').le, Int.lt_add_one_iff.mp (by
      simpa [add_assoc] using Int.cast_lt.mp hhi')⟩
  have hcard : box.card ≤ 2 * ⌊R⌋₊ + 3 := by
    rw [Int.card_Icc]; omega
  exact (encard_le_encard hsub).trans
    ((encard_coe_eq_coe_finsetCard box).trans_le (Nat.cast_le.mpr hcard))

/-- Equipped with its metric coarse structure, `ℤ` has bounded geometry. -/
theorem hasBoundedGeometry_int : @HasBoundedGeometry ℤ (ofPseudoMetricSpace ℤ) :=
  @IsUniformlyLocallyFinite.hasBoundedGeometry ℤ (ofPseudoMetricSpace ℤ)
    isUniformlyLocallyFinite_int

/-- The integer lattice `Set.range ((↑) : ℤ → ℝ)` is uniformly locally finite in `ℝ` under
`ofPseudoMetricSpace ℝ`. -/
theorem isUniformlyLocallyFiniteSet_range_int_real :
    @IsUniformlyLocallyFiniteSet ℝ (ofPseudoMetricSpace ℝ) (range ((↑) : ℤ → ℝ)) := by
  have hrefl : ∀ ⦃F : SetRel ℝ ℝ⦄, @IsControlled ℝ (ofPseudoMetricSpace ℝ) F →
      @IsControlled ℤ (ofPseudoMetricSpace ℤ)
        (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ) ⁻¹' F) := by
    rintro F ⟨R, hR₀, hR⟩
    refine ⟨R, hR₀, fun ⟨k₁, k₂⟩ hk ↦ ?_⟩
    simpa only [Int.dist_eq, ← Real.dist_eq] using hR ((k₁ : ℝ), (k₂ : ℝ)) hk
  intro E hE
  have hEE : @IsControlled ℝ (ofPseudoMetricSpace ℝ) (E.inv ○ E) :=
    @IsControlled.comp ℝ (ofPseudoMetricSpace ℝ) _ _
      (@IsControlled.inv ℝ (ofPseudoMetricSpace ℝ) _ hE) hE
  obtain ⟨m, hm⟩ := isUniformlyLocallyFinite_int.exists_hasCapacityLE (hrefl hEE)
  refine ⟨m, fun x ↦ ?_⟩
  rcases (range ((↑) : ℤ → ℝ) ∩ E.image {x}).eq_empty_or_nonempty with hempty |
    ⟨_, ⟨k₀, rfl⟩, z₀, hz₀, hzk₀⟩
  · rw [hempty]; simp
  · have hz₀Eq : z₀ = x := mem_singleton_iff.mp hz₀
    have hxk₀ : (x, (k₀ : ℝ)) ∈ E := hz₀Eq ▸ hzk₀
    let Eℤ : SetRel ℤ ℤ := Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ) ⁻¹' (E.inv ○ E)
    have hmaps : MapsTo (fun r : ℝ ↦ ⌊r⌋) (range ((↑) : ℤ → ℝ) ∩ E.image {x})
        (Set.univ ∩ Eℤ.image {k₀}) := by
      rintro _ ⟨⟨k, rfl⟩, z, hz, hzk⟩
      have hzEq : z = x := mem_singleton_iff.mp hz
      change ⌊(k : ℝ)⌋ ∈ Set.univ ∩ Eℤ.image {k₀}
      rw [Int.floor_intCast]
      exact ⟨trivial, k₀, mem_singleton k₀, ⟨x, hxk₀, hzEq ▸ hzk⟩⟩
    have hinj : InjOn (fun r : ℝ ↦ ⌊r⌋) (range ((↑) : ℤ → ℝ) ∩ E.image {x}) := by
      rintro _ ⟨⟨k₁, rfl⟩, -⟩ _ ⟨⟨k₂, rfl⟩, -⟩ hEq
      simp only [Int.floor_intCast] at hEq
      exact congrArg ((↑) : ℤ → ℝ) hEq
    exact (encard_le_encard_of_injOn hmaps hinj).trans (hm k₀)

/-- Equipped with its metric coarse structure, `ℝ` has bounded geometry (witnessed by `ℤ ⊆ ℝ`). -/
theorem hasBoundedGeometry_real : @HasBoundedGeometry ℝ (ofPseudoMetricSpace ℝ) :=
  @HasBoundedGeometry.mk ℝ (ofPseudoMetricSpace ℝ)
    ⟨range ((↑) : ℤ → ℝ), isCoarselyDense_range_int_real,
      isUniformlyLocallyFiniteSet_range_int_real⟩

/-- Equipped with its metric coarse structure, `ℝ` is **not** uniformly locally finite: the unit
interval `Icc 0 1` is infinite inside the radius-`1` slice of `0`. -/
theorem not_isUniformlyLocallyFinite_real :
    ¬ @IsUniformlyLocallyFinite ℝ (ofPseudoMetricSpace ℝ) := by
  intro h
  have hB : @IsBounded ℝ (ofPseudoMetricSpace ℝ) (Icc (0 : ℝ) 1) :=
    isBounded_ofPseudoMetricSpace_iff.mpr (Metric.isBounded_Icc 0 1)
  exact Icc_infinite zero_lt_one (@IsBounded.finite ℝ (ofPseudoMetricSpace ℝ) h _ hB)

/-- The standard integer lattice `{y : EuclideanSpace ℝ (Fin d) | ∀ i, ∃ k : ℤ, y.ofLp i = (k : ℝ)}`
in `d`-dimensional Euclidean space. -/
def euclideanIntLattice (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, ∃ k : ℤ, y.ofLp i = (k : ℝ)}

theorem euclideanIntLattice_def (d : ℕ) :
    euclideanIntLattice d = {y | ∀ i, ∃ k : ℤ, y.ofLp i = (k : ℝ)} := rfl

@[simp, grind =] theorem mem_euclideanIntLattice_iff {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ euclideanIntLattice d ↔ ∀ i, ∃ k : ℤ, y.ofLp i = (k : ℝ) := Iff.rfl

/-- `euclideanIntLattice d` is coarsely dense in `EuclideanSpace ℝ (Fin d)` within radius `√d`. -/
theorem isCoarselyDense_euclideanIntLattice (d : ℕ) :
    @IsCoarselyDense (EuclideanSpace ℝ (Fin d))
      (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d))) (euclideanIntLattice d) := by
  refine ⟨{p | dist p.1 p.2 ≤ Real.sqrt d}, ⟨Real.sqrt d, Real.sqrt_nonneg d, fun _ hp ↦ hp⟩, ?_⟩
  refine eq_univ_of_forall fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ (⌊x.ofLp i⌋ : ℝ)
  refine ⟨y, fun i ↦ ⟨⌊x.ofLp i⌋, rfl⟩, ?_⟩
  change dist y x ≤ Real.sqrt d
  rw [PiLp.dist_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin d, dist (y.ofLp i) (x.ofLp i) ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hd0 : 0 ≤ dist (y.ofLp i) (x.ofLp i) := dist_nonneg
          have hd1 : dist (y.ofLp i) (x.ofLp i) ≤ 1 := by
            change dist (⌊x.ofLp i⌋ : ℝ) (x.ofLp i) ≤ 1
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
            exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
          nlinarith
    _ = d := by simp

/-- `euclideanIntLattice d` is uniformly locally finite in `EuclideanSpace ℝ (Fin d)` under the
Euclidean metric coarse structure. -/
theorem isUniformlyLocallyFiniteSet_euclideanIntLattice (d : ℕ) :
    @IsUniformlyLocallyFiniteSet (EuclideanSpace ℝ (Fin d))
      (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d))) (euclideanIntLattice d) := by
  intro E hE
  rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
  refine ⟨(2 * ⌊R⌋₊ + 3) ^ d, fun x ↦ ?_⟩
  let a : Fin d → ℤ := fun i ↦ ⌊x.ofLp i⌋ - (⌊R⌋₊ : ℤ) - 1
  let b : Fin d → ℤ := fun i ↦ ⌊x.ofLp i⌋ + (⌊R⌋₊ : ℤ) + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (a i) (b i)
  let φ : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) := fun y i ↦ ⌊y.ofLp i⌋
  have hmaps : MapsTo φ (euclideanIntLattice d ∩ E.image {x}) (box : Set (Fin d → ℤ)) := by
    rintro y ⟨hyL, x', hx', hxy⟩
    have hxEq : x' = x := mem_singleton_iff.mp hx'
    have hdist : dist x y ≤ R := hxEq ▸ hR (x', y) hxy
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rcases hyL i with ⟨k, hk⟩
    have hcoord : |y.ofLp i - x.ofLp i| ≤ R := by
      have h1 : ‖(x - y).ofLp i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
      rw [← dist_eq_norm] at h1
      simpa [Real.norm_eq_abs, abs_sub_comm] using h1.trans hdist
    have hfl : ⌊y.ofLp i⌋ = k := by rw [hk, Int.floor_intCast]
    rw [Finset.mem_Icc]
    dsimp [φ, a, b]
    rw [hfl]
    have hR_lt : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
    have hx1 : (⌊x.ofLp i⌋ : ℝ) ≤ x.ofLp i := Int.floor_le _
    have hx2 : x.ofLp i < (⌊x.ofLp i⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    rcases abs_le.mp hcoord with ⟨hlo, hhi⟩
    have hlo' : ((⌊x.ofLp i⌋ - (⌊R⌋₊ : ℤ) - 1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have hhi' : (k : ℝ) < ((⌊x.ofLp i⌋ + (⌊R⌋₊ : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨(Int.cast_lt.mp hlo').le, Int.lt_add_one_iff.mp (by
      simpa [add_assoc] using Int.cast_lt.mp hhi')⟩
  have hinj : InjOn φ (euclideanIntLattice d ∩ E.image {x}) := by
    rintro y₁ ⟨hy₁, -⟩ y₂ ⟨hy₂, -⟩ hEq
    ext i
    rcases hy₁ i with ⟨k₁, hk₁⟩
    rcases hy₂ i with ⟨k₂, hk₂⟩
    have h_i := congrFun hEq i
    dsimp [φ] at h_i
    rw [hk₁, hk₂, Int.floor_intCast, Int.floor_intCast] at h_i
    rw [hk₁, hk₂, h_i]
  have hcard : box.card ≤ (2 * ⌊R⌋₊ + 3) ^ d := by
    rw [Fintype.card_piFinset]
    calc
      ∏ i : Fin d, (Finset.Icc (a i) (b i)).card
          ≤ ∏ _i : Fin d, (2 * ⌊R⌋₊ + 3) := by
            refine Finset.prod_le_prod fun i _ ↦ ?_
            rw [Int.card_Icc]; dsimp [a, b]; omega
      _ = (2 * ⌊R⌋₊ + 3) ^ d := by simp
  calc
    (euclideanIntLattice d ∩ E.image {x}).encard
        ≤ (box : Set (Fin d → ℤ)).encard := encard_le_encard_of_injOn hmaps hinj
    _ = box.card := encard_coe_eq_coe_finsetCard box
    _ ≤ ((2 * ⌊R⌋₊ + 3) ^ d : ℕ) := Nat.cast_le.mpr hcard

/-- Every Euclidean space `EuclideanSpace ℝ (Fin d)` (`d : ℕ`) has bounded geometry under its
metric coarse structure. -/
theorem hasBoundedGeometry_euclideanSpace (d : ℕ) :
    @HasBoundedGeometry (EuclideanSpace ℝ (Fin d))
      (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d))) :=
  @HasBoundedGeometry.mk (EuclideanSpace ℝ (Fin d))
    (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d)))
    ⟨euclideanIntLattice d, isCoarselyDense_euclideanIntLattice d,
      isUniformlyLocallyFiniteSet_euclideanIntLattice d⟩

/-- For `d ≥ 1` (`[NeZero d]`), `EuclideanSpace ℝ (Fin d)` is **not** uniformly locally finite
under its metric coarse structure. -/
theorem not_isUniformlyLocallyFinite_euclideanSpace (d : ℕ) [NeZero d] :
    ¬ @IsUniformlyLocallyFinite (EuclideanSpace ℝ (Fin d))
      (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d))) := by
  intro h
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ WithLp.toLp 2 (Function.update 0 i₀ t)
  have hinj : Function.Injective f := fun s t hst ↦ by
    simpa [f] using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z.ofLp i₀) hst
  have hsub : f '' Icc (0 : ℝ) 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin d, ‖(f t).ofLp i‖ ^ 2 = t ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · simp [f, Real.norm_eq_abs, sq_abs]
      · intro j _ hj; simp [f, hj]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    rw [hsum, Real.sqrt_sq ht0]
    exact ht1
  have hB : @IsBounded (EuclideanSpace ℝ (Fin d))
      (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d)))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isBounded_ofPseudoMetricSpace_iff.mpr Metric.isBounded_closedBall
  have hfin : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).Finite :=
    @IsBounded.finite _ (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d))) h _ hB
  exact ((Icc_infinite zero_lt_one).image hinj.injOn) (hfin.subset hsub)

private noncomputable def bcfIndicator (R : ℝ) (hR : 0 ≤ R) (S : Finset ℕ) : ℕ →ᵇ ℝ :=
  mkOfDiscrete (fun n ↦ if n ∈ S then 2 * R + 1 else 0) (2 * R + 1) fun x y ↦ by
    have hpos : 0 ≤ 2 * R + 1 := by linarith
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [hx, hy, hpos]
    · simp [hx, hy, abs_of_nonneg hpos]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, ite_eq_left_iff.mpr fun h ↦ (h hy).elim,
        dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hpos]
    · simp [hx, hy, hpos]

private lemma dist_zero_bcfIndicator_le (R : ℝ) (hR : 0 ≤ R) (S : Finset ℕ) :
    dist (0 : ℕ →ᵇ ℝ) (bcfIndicator R hR S) ≤ 2 * R + 1 := by
  have hpos : 0 ≤ 2 * R + 1 := by linarith
  refine (dist_le hpos).mpr fun n ↦ ?_
  by_cases hn : n ∈ S
  · simp [bcfIndicator, hn, dist_zero_left, abs_of_nonneg hpos]
  · simp [bcfIndicator, hn, hpos]

private lemma two_mul_lt_dist_bcfIndicator (R : ℝ) (hR : 0 ≤ R) {S T : Finset ℕ} (hne : S ≠ T) :
    2 * R < dist (bcfIndicator R hR S) (bcfIndicator R hR T) := by
  have hpos : 0 ≤ 2 * R + 1 := by linarith
  obtain ⟨n, hn⟩ := Finset.ne_empty_iff_nonempty.mp (symmDiff_eq_bot.not.mpr hne)
  have hd : dist (bcfIndicator R hR S n) (bcfIndicator R hR T n) = 2 * R + 1 := by
    rcases Finset.mem_symmDiff.mp hn with ⟨hnS, hnT⟩ | ⟨hnT, hnS⟩
    · simp [bcfIndicator, hnS, hnT, abs_of_nonneg hpos]
    · simp only [bcfIndicator, mkOfDiscrete_apply, ite_eq_right_iff.mpr fun h ↦ (hnS h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hnT).elim, dist_zero_left, Real.norm_eq_abs,
        abs_of_nonneg hpos]
  linarith [dist_coe_le_dist (f := bcfIndicator R hR S) (g := bcfIndicator R hR T) n]

/-- **Banach counterexample**: the space `ℕ →ᵇ ℝ` (`ℓ^∞(ℕ, ℝ)`) of bounded real sequences equipped
with the supremum metric coarse structure does **not** have bounded geometry. -/
theorem not_hasBoundedGeometry_boundedContinuousFunction_nat_real :
    ¬ @HasBoundedGeometry (ℕ →ᵇ ℝ) (ofPseudoMetricSpace (ℕ →ᵇ ℝ)) := by
  classical
  rintro ⟨C, ⟨V, hV, hcov⟩, hC⟩
  rcases isControlled_ofPseudoMetricSpace_iff.mp hV with ⟨R, hR, hVR⟩
  have hex : ∀ f : ℕ →ᵇ ℝ, ∃ c ∈ C, dist c f ≤ R := fun f ↦ by
    obtain ⟨c, hcC, hcf⟩ : f ∈ V.image C := hcov.symm ▸ mem_univ f
    exact ⟨c, hcC, hVR (c, f) hcf⟩
  choose c hcC hcdist using hex
  let B : SetRel (ℕ →ᵇ ℝ) (ℕ →ᵇ ℝ) := {p | dist p.1 p.2 ≤ 3 * R + 1}
  have hB_ctrl : @IsControlled (ℕ →ᵇ ℝ) (ofPseudoMetricSpace (ℕ →ᵇ ℝ)) B :=
    ⟨3 * R + 1, by linarith, fun _ hp ↦ hp⟩
  obtain ⟨m, hm⟩ := hC hB_ctrl
  let P : Finset (Finset ℕ) := (Finset.range (m + 1)).powerset
  let ψ : Finset ℕ → (ℕ →ᵇ ℝ) := fun S ↦ c (bcfIndicator R hR S)
  have hmaps : MapsTo ψ (P : Set (Finset ℕ)) (C ∩ B.image {0}) := by
    intro S _
    refine ⟨hcC _, 0, mem_singleton 0, ?_⟩
    change dist (0 : ℕ →ᵇ ℝ) (c (bcfIndicator R hR S)) ≤ 3 * R + 1
    calc
      dist (0 : ℕ →ᵇ ℝ) (c (bcfIndicator R hR S))
          ≤ dist (0 : ℕ →ᵇ ℝ) (bcfIndicator R hR S) +
              dist (bcfIndicator R hR S) (c (bcfIndicator R hR S)) := dist_triangle _ _ _
      _ ≤ (2 * R + 1) + R := by
            rw [dist_comm (bcfIndicator R hR S)]
            exact add_le_add (dist_zero_bcfIndicator_le R hR S) (hcdist _)
      _ = 3 * R + 1 := by ring
  have hinj : InjOn ψ (P : Set (Finset ℕ)) := by
    intro S _ T _ hEq
    by_contra hne
    have hgt := two_mul_lt_dist_bcfIndicator R hR hne
    have hle : dist (bcfIndicator R hR S) (bcfIndicator R hR T) ≤ 2 * R := by
      calc
        dist (bcfIndicator R hR S) (bcfIndicator R hR T)
            ≤ dist (bcfIndicator R hR S) (ψ S) + dist (ψ S) (bcfIndicator R hR T) :=
              dist_triangle _ _ _
        _ = dist (ψ S) (bcfIndicator R hR S) + dist (ψ T) (bcfIndicator R hR T) := by
              rw [dist_comm (bcfIndicator R hR S), hEq]
        _ ≤ R + R := add_le_add (hcdist _) (hcdist _)
        _ = 2 * R := by ring
    linarith
  have hcardP : P.card = 2 ^ (m + 1) := by simp [P]
  have hle_m : ((2 ^ (m + 1) : ℕ) : ℕ∞) ≤ m := by
    calc
      ((2 ^ (m + 1) : ℕ) : ℕ∞) = P.card := by rw [hcardP]
      _ = (P : Set (Finset ℕ)).encard := (encard_coe_eq_coe_finsetCard P).symm
      _ ≤ (C ∩ B.image {0}).encard := encard_le_encard_of_injOn hmaps hinj
      _ ≤ m := hm 0
  have hgt_m : m < 2 ^ (m + 1) := lt_trans (Nat.lt_succ_self m) (Nat.lt_two_pow_self)
  exact hgt_m.not_ge (Nat.cast_le.mp hle_m)

/-- Positive witness on `ℝ`: the integer lattice `range ((↑) : ℤ → ℝ)` is a Delone net in `ℝ`
with separation gauge `{p : ℝ × ℝ | dist p.1 p.2 < 1}` and covering gauge
`{p : ℝ × ℝ | dist p.1 p.2 ≤ 1}`, whereas `Icc (0 : ℝ) 1` is not a Delone net for the unit
covering gauge. -/
theorem isDeloneNet_range_int_real :
    IsDeloneNet {p : ℝ × ℝ | dist p.1 p.2 < 1} {p : ℝ × ℝ | dist p.1 p.2 ≤ 1}
      (range ((↑) : ℤ → ℝ)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne hlt
    have hk_ne : k₁ ≠ k₂ := fun hEq ↦ hne (congrArg ((↑) : ℤ → ℝ) hEq)
    have hdiff : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk_ne)
    rw [← Real.dist_eq] at hdiff
    exact hlt.not_ge hdiff
  · refine eq_univ_of_forall fun x ↦ ⟨(⌊x⌋ : ℝ), ⟨⌊x⌋, rfl⟩, ?_⟩
    change dist (⌊x⌋ : ℝ) x ≤ 1
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le

/-- Negative witness on `ℝ`: `Icc (0 : ℝ) 1` is not a Delone net for the unit covering gauge
`{p : ℝ × ℝ | dist p.1 p.2 ≤ 1}`. -/
theorem not_isDeloneNet_Icc_real :
    ¬ IsDeloneNet {p : ℝ × ℝ | dist p.1 p.2 < 1} {p : ℝ × ℝ | dist p.1 p.2 ≤ 1}
      (Icc (0 : ℝ) 1) := by
  intro h
  exact not_isCoarselyDense_Icc_real
    (@IsDeloneNet.isCoarselyDense ℝ _ _ _ (ofPseudoMetricSpace ℝ) h
      ⟨1, zero_le_one, fun _ hp ↦ hp⟩)

end ExamplesAndCounterexamples

end CoarseSpace
