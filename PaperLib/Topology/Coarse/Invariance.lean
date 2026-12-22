module

public import PaperLib.Topology.Coarse.AsymptoticDimension
public import PaperLib.Topology.Coarse.BoundedGeometry
public import PaperLib.Topology.Coarse.Maps

/-!
# Coarse Invariance of Bounded Geometry and Gromov Asymptotic Dimension

This module establishes the morphism descent and coarse-equivalence invariance properties of Delone
nets, uniform local finiteness, bounded geometry, and Gromov asymptotic dimension on abstract coarse
spaces (`CoarseSpace X`) in the sense of Roe:

1. **Delone-net coarse equivalences**: every `(U, V)`-Delone net with controlled covering gauge `V`
   (and every maximal `U`-separated subset for reflexive symmetric controlled `U`) induces a coarse
   equivalence `Subtype.val : N → X` (`CoarseSpace.IsDeloneNet.isCoarseEquiv_subtypeVal`,
   `CoarseSpace.isCoarseEquiv_subtypeVal_of_maximal_isSeparated`,
   `CoarseSpace.IsControlled.exists_isDeloneNet_isCoarseEquiv`).
2. **Bounded-geometry descent, coarse invariance, and Roe's characterization**: bounded geometry
   descends along coarse embeddings (`CoarseSpace.IsCoarseEmbedding.hasBoundedGeometry`), is
   invariant under coarse equivalences (`CoarseSpace.IsCoarseEquiv.hasBoundedGeometry_iff`,
   `CoarseSpace.IsCoarselyEquivalent.hasBoundedGeometry_iff`), and holds on `X : Type u` iff `X` is
   coarsely equivalent to a uniformly locally finite coarse space `Z : Type u`
   (`CoarseSpace.hasBoundedGeometry_iff_exists_isUniformlyLocallyFinite`, alongside
   `CoarseSpace.hasBoundedGeometry_of_isCoarselyEquivalent_isUniformlyLocallyFinite`).
3. **Asymptotic-dimension monotonicity and coarse invariance**: Gromov asymptotic dimension pulls
   back monotonically along coarse embeddings (`CoarseSpace.IsCoarseEmbedding.hasAsymptoticDimLE`,
   `CoarseSpace.IsCoarseEmbedding.asymptoticDim_le`), preserves subset dimension on direct images
   (`CoarseSpace.IsCoarseEmbedding.asymptoticDimSet_image`), and is invariant under coarse
   equivalences and coarsely dense subspaces (`CoarseSpace.IsCoarseEquiv.asymptoticDim_eq`,
   `CoarseSpace.IsCoarselyEquivalent.asymptoticDim_eq`,
   `CoarseSpace.IsCoarselyDense.asymptoticDim_subtype_eq`).
4. **Indexed products, Euclidean coarse equivalences, and `[Nontrivial]` witnesses**: `Pi.map`
   permanence for coarse embeddings and equivalences, finite `Pi` metric coarse identification
   (`CoarseSpace.pi_ofPseudoMetricSpace_eq`), the coarse equivalence `WithLp.equiv 2 (Fin d → ℝ)`
   between Euclidean `L²` space and coordinatewise `ℝ^d`
   (`CoarseSpace.isCoarseEquiv_euclideanSpace_pi`), coarse equivalence of `EuclideanSpace ℝ (Fin d)`
   with `Fin d → ℤ`, and `[Nontrivial]` coarse-embedding obstructions on `ℕ →ᵇ ℝ` and `ℝ`.

## Main declarations

- `CoarseSpace.IsDeloneNet.isCoarseEquiv_subtypeVal`,
  `CoarseSpace.isCoarseEquiv_subtypeVal_of_maximal_isSeparated`,
  `CoarseSpace.exists_isDeloneNet_superset_isCoarseEquiv`,
  `CoarseSpace.IsControlled.exists_isDeloneNet_isCoarseEquiv`.
- `CoarseSpace.IsBornologous.isUniformlyLocallyFinite`,
  `CoarseSpace.IsCoarseEmbedding.isUniformlyLocallyFinite`,
  `CoarseSpace.IsCoarseEmbedding.hasBoundedGeometry`,
  `CoarseSpace.IsCoarseEquiv.hasBoundedGeometry_iff`,
  `CoarseSpace.IsCoarselyEquivalent.hasBoundedGeometry_iff`,
  `CoarseSpace.IsCoarselyDense.hasBoundedGeometry_subtype_iff`,
  `CoarseSpace.hasBoundedGeometry_of_isCoarselyEquivalent_isUniformlyLocallyFinite`,
  `CoarseSpace.hasBoundedGeometry_iff_exists_isUniformlyLocallyFinite`.
- `CoarseSpace.IsCoarseEmbedding.hasAsymptoticDimLESet_preimage`,
  `CoarseSpace.IsCoarseEmbedding.hasAsymptoticDimLESet_of_image`,
  `CoarseSpace.IsCoarseEmbedding.hasAsymptoticDimLE`,
  `CoarseSpace.IsCoarseEmbedding.asymptoticDimSet_le_image`,
  `CoarseSpace.IsCoarseEmbedding.asymptoticDimSet_image`,
  `CoarseSpace.IsCoarseEmbedding.asymptoticDim_le`,
  `CoarseSpace.IsCoarseEquiv.hasAsymptoticDimLE_iff`,
  `CoarseSpace.IsCoarseEquiv.asymptoticDim_eq`,
  `CoarseSpace.IsCoarselyEquivalent.hasAsymptoticDimLE_iff`,
  `CoarseSpace.IsCoarselyEquivalent.asymptoticDim_eq`,
  `CoarseSpace.IsCoarselyDense.asymptoticDim_subtype_eq`,
  `CoarseSpace.IsCoarselyDense.asymptoticDimSet_eq`.
- `CoarseSpace.IsCoarseEmbedding.piMap`, `CoarseSpace.IsCoarseEquiv.piMap`,
  `CoarseSpace.IsCoarselyEquivalent.pi`, `CoarseSpace.pi_ofPseudoMetricSpace_eq`,
  `CoarseSpace.isCoarseEquiv_euclideanSpace_pi`,
  `CoarseSpace.isCoarselyEquivalent_euclideanSpace_pi_int`,
  `CoarseSpace.asymptoticDim_euclideanSpace_fin_one`.

## References

* Najmeh Khajoei, *Unified dynamical systems on coarse spaces*, arXiv:2105.02729 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set
open scoped SetRel BoundedContinuousFunction

universe u v

namespace CoarseSpace

section DeloneNetEquivalence

variable {X : Type*} [CoarseSpace X]

/-- Every `(U, V)`-Delone net `N ⊆ X` with controlled covering gauge `V` induces a coarse
equivalence `Subtype.val : N → X`. -/
theorem IsDeloneNet.isCoarseEquiv_subtypeVal {U V : SetRel X X} {N : Set X}
    (h : IsDeloneNet U V N) (hV : IsControlled V) : IsCoarseEquiv (Subtype.val : N → X) :=
  isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr (h.isCoarselyDense hV)

/-- Every `(U, V)`-Delone net `N ⊆ X` with controlled covering gauge `V` is coarsely equivalent to
the ambient coarse space `X`. -/
theorem IsDeloneNet.isCoarselyEquivalent_subtype {U V : SetRel X X} {N : Set X}
    (h : IsDeloneNet U V N) (hV : IsControlled V) : IsCoarselyEquivalent N X :=
  (h.isCoarseEquiv_subtypeVal hV).isCoarselyEquivalent

/-- For any reflexive symmetric controlled entourage `U` on `X`, the subspace inclusion
`Subtype.val : N → X` of every maximal `U`-separated subset `N ⊆ X` is a coarse equivalence. -/
theorem isCoarseEquiv_subtypeVal_of_maximal_isSeparated {U : SetRel X X} [U.IsRefl] [U.IsSymm]
    (hU : IsControlled U) {N : Set X} (hN : Maximal (fun S ↦ U.IsSeparated S) N) :
    IsCoarseEquiv (Subtype.val : N → X) :=
  (isDeloneNet_of_maximal_isSeparated hN).isCoarseEquiv_subtypeVal hU

/-- Every `U`-separated subset `S₀ ⊆ X` for a reflexive symmetric controlled entourage `U` extends
to a `(U, U)`-Delone net `N ⊆ X` whose subspace inclusion `Subtype.val : N → X` is a coarse
equivalence. -/
theorem exists_isDeloneNet_superset_isCoarseEquiv {U : SetRel X X} [U.IsRefl] [U.IsSymm]
    (hU : IsControlled U) {S₀ : Set X} (hS₀ : U.IsSeparated S₀) :
    ∃ N : Set X, S₀ ⊆ N ∧ IsDeloneNet U U N ∧ IsCoarseEquiv (Subtype.val : N → X) := by
  obtain ⟨N, hS₀N, hN⟩ := exists_isDeloneNet_superset hS₀
  exact ⟨N, hS₀N, hN, hN.isCoarseEquiv_subtypeVal hU⟩

/-- Every reflexive symmetric controlled entourage `U` on a coarse space `X` admits a
`(U, U)`-Delone net `N ⊆ X` whose subspace inclusion `Subtype.val : N → X` is a coarse
equivalence. -/
theorem IsControlled.exists_isDeloneNet_isCoarseEquiv {U : SetRel X X} [U.IsRefl] [U.IsSymm]
    (hU : IsControlled U) :
    ∃ N : Set X, IsDeloneNet U U N ∧ IsCoarseEquiv (Subtype.val : N → X) := by
  obtain ⟨N, -, hN, hEqv⟩ :=
    exists_isDeloneNet_superset_isCoarseEquiv hU SetRel.IsSeparated.empty
  exact ⟨N, hN, hEqv⟩

end DeloneNetEquivalence

section BoundedGeometryInvariance

/-- Uniform local finiteness pulls back along any injective bornologous map `f : X → Y`. -/
theorem IsBornologous.isUniformlyLocallyFinite {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsBornologous f) (hf_inj : Function.Injective f)
    [IsUniformlyLocallyFinite Y] : IsUniformlyLocallyFinite X :=
  isUniformlyLocallyFinite_iff_univ.mpr <|
    IsUniformlyLocallyFiniteSet.of_injOn_image ((isBornologous_def f).mp hf) hf_inj.injOn
      (IsUniformlyLocallyFinite.isUniformlyLocallyFiniteSet (f '' Set.univ))

/-- Uniform local finiteness pulls back along any injective coarse embedding `f : X → Y`. -/
theorem IsCoarseEmbedding.isUniformlyLocallyFinite {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) (hf_inj : Function.Injective f)
    [IsUniformlyLocallyFinite Y] : IsUniformlyLocallyFinite X :=
  hf.isBornologous.isUniformlyLocallyFinite hf_inj

/-- **Coarse-embedding descent for bounded geometry**: if `f : X → Y` is a coarse embedding and
`Y` has bounded geometry, then `X` has bounded geometry. -/
theorem IsCoarseEmbedding.hasBoundedGeometry {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) [HasBoundedGeometry Y] : HasBoundedGeometry X :=
  hasBoundedGeometry_of_comap_eq (isCoarseEmbedding_iff_eq_comap.mp hf)

/-- Coarse equivalences preserve and reflect `CoarseSpace.HasBoundedGeometry`. -/
theorem IsCoarseEquiv.hasBoundedGeometry_iff {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEquiv f) : HasBoundedGeometry X ↔ HasBoundedGeometry Y := by
  obtain ⟨g, hg, -, -⟩ := hf.exists_isCoarseEquiv
  exact ⟨fun hX ↦ @IsCoarseEmbedding.hasBoundedGeometry Y X _ _ g hg.isCoarseEmbedding hX,
    fun hY ↦ @IsCoarseEmbedding.hasBoundedGeometry X Y _ _ f hf.isCoarseEmbedding hY⟩

/-- **Coarse-equivalence invariance of bounded geometry**: coarsely equivalent coarse spaces
simultaneously satisfy or fail `CoarseSpace.HasBoundedGeometry`. -/
theorem IsCoarselyEquivalent.hasBoundedGeometry_iff {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    (h : IsCoarselyEquivalent X Y) : HasBoundedGeometry X ↔ HasBoundedGeometry Y :=
  let ⟨_, hf⟩ := isCoarselyEquivalent_iff.mp h; hf.hasBoundedGeometry_iff

/-- A coarsely dense subset `C ⊆ X` has bounded geometry in its subspace coarse structure iff `X`
has bounded geometry. -/
theorem IsCoarselyDense.hasBoundedGeometry_subtype_iff {X : Type*} [CoarseSpace X] {C : Set X}
    (hC : IsCoarselyDense C) : HasBoundedGeometry C ↔ HasBoundedGeometry X :=
  (isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hC).hasBoundedGeometry_iff

/-- An `(U, V)`-Delone net `N ⊆ X` with controlled covering gauge `V` has bounded geometry in its
subspace coarse structure iff `X` has bounded geometry. -/
theorem IsDeloneNet.hasBoundedGeometry_subtype_iff {X : Type*} [CoarseSpace X]
    {U V : SetRel X X} {N : Set X} (h : IsDeloneNet U V N) (hV : IsControlled V) :
    HasBoundedGeometry N ↔ HasBoundedGeometry X :=
  (h.isCoarseEquiv_subtypeVal hV).hasBoundedGeometry_iff

/-- Universe-polymorphic sufficient condition: any coarse space `X : Type u` coarsely equivalent to
a uniformly locally finite coarse space `Z : Type v` has bounded geometry. -/
theorem hasBoundedGeometry_of_isCoarselyEquivalent_isUniformlyLocallyFinite
    {X : Type u} {Z : Type v} [CoarseSpace X] [CoarseSpace Z] [IsUniformlyLocallyFinite Z]
    (h : IsCoarselyEquivalent X Z) : HasBoundedGeometry X :=
  h.hasBoundedGeometry_iff.mpr IsUniformlyLocallyFinite.hasBoundedGeometry

/-- **Roe's characterization of bounded geometry**: a coarse space `X : Type u` has bounded
geometry iff it is coarsely equivalent to a uniformly locally finite coarse space `Z : Type u`. -/
theorem hasBoundedGeometry_iff_exists_isUniformlyLocallyFinite {X : Type u} [CoarseSpace X] :
    HasBoundedGeometry X ↔
      ∃ (Z : Type u) (_ : CoarseSpace Z),
        IsUniformlyLocallyFinite Z ∧ IsCoarselyEquivalent X Z := by
  refine ⟨fun hX ↦ ?_, fun ⟨Z, cZ, hZ_ulf, hXZ⟩ ↦
    @hasBoundedGeometry_of_isCoarselyEquivalent_isUniformlyLocallyFinite X Z _ cZ hZ_ulf hXZ⟩
  obtain ⟨C, hC_dense, hC_ulf⟩ := @HasBoundedGeometry.exists_isUniformlyLocallyFinite_subtype X _ hX
  exact ⟨C, Subtype.instCoarseSpace, hC_ulf,
    (isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hC_dense).isCoarselyEquivalent.symm⟩

end BoundedGeometryInvariance

section AsymptoticDimensionInvariance

/-- Pulling back a uniformly controlled-bounded family `W : ι → Set Y` along a coarse embedding
`f : X → Y` yields a uniformly controlled-bounded family `i ↦ f ⁻¹' W i` on `X`. -/
theorem IsCoarseEmbedding.isUniformlyBoundedFamily_preimage {X Y ι : Type*} [CoarseSpace X]
    [CoarseSpace Y] {f : X → Y} (hf : IsCoarseEmbedding f) {W : ι → Set Y}
    (hW : IsUniformlyBoundedFamily W) : IsUniformlyBoundedFamily (fun i ↦ f ⁻¹' W i) := by
  rw [isUniformlyBoundedFamily_iff] at hW ⊢
  exact (hf.preimage_isControlled hW).mono
    (iUnion_subset fun i ⟨_, _⟩ ⟨hx₁, hx₂⟩ ↦ mem_iUnion.mpr ⟨i, hx₁, hx₂⟩)

/-- Pulling back a family `W : ι → Set Y` of `(f × f)(E)`-multiplicity at most `m` along any map
`f : X → Y` yields a family `i ↦ f ⁻¹' W i` of `E`-multiplicity at most `m`. -/
theorem HasCoarseMultiplicityLE.preimage {X Y ι : Type*} {E : SetRel X X} {m : ℕ} {W : ι → Set Y}
    (f : X → Y) (hW : HasCoarseMultiplicityLE (Prod.map f f '' E) m W) :
    HasCoarseMultiplicityLE E m (fun i ↦ f ⁻¹' W i) := by
  let F : SetRel Y Y := Prod.map f f '' E
  change HasCoarseMultiplicityLE F m W at hW
  rw [hasCoarseMultiplicityLE_def] at hW ⊢
  refine fun x ↦ (Set.encard_mono (b := {i : ι | (F.image {f x} ∩ W i).Nonempty}) ?_).trans
    (hW (f x))
  rintro i ⟨y, ⟨z, hz, hzy⟩, hfy⟩
  exact ⟨f y, ⟨f x, mem_singleton (f x), ⟨(x, y), mem_singleton_iff.mp hz ▸ hzy, rfl⟩⟩, hfy⟩

/-- **Coarse-embedding pullback of subset asymptotic dimension**: if `f : X → Y` is a coarse
embedding and `HasAsymptoticDimLESet n B` for `B ⊆ Y`, then `HasAsymptoticDimLESet n (f ⁻¹' B)`. -/
theorem IsCoarseEmbedding.hasAsymptoticDimLESet_preimage {X Y : Type*} [CoarseSpace X]
    [CoarseSpace Y] {f : X → Y} (hf : IsCoarseEmbedding f) {n : ℕ} {B : Set Y}
    (hB : HasAsymptoticDimLESet n B) : HasAsymptoticDimLESet n (f ⁻¹' B) := by
  rw [hasAsymptoticDimLESet_def] at hB ⊢
  intro E hE
  obtain ⟨𝒞, hBdd, hMult, hCov⟩ := hB (Prod.map f f '' E) (hf.isBornologous hE)
  refine exists_set_cover_of_indexed (fun s : 𝒞 ↦ f ⁻¹' (s : Set Y))
    (hf.isUniformlyBoundedFamily_preimage hBdd) (hMult.preimage f) fun x hx ↦ ?_
  obtain ⟨s, hfs⟩ := mem_iUnion.mp (hCov hx)
  exact mem_iUnion.mpr ⟨s, hfs⟩

/-- If `f : X → Y` is a coarse embedding and `HasAsymptoticDimLESet n (f '' A)` for `A ⊆ X`, then
`HasAsymptoticDimLESet n A`. -/
theorem IsCoarseEmbedding.hasAsymptoticDimLESet_of_image {X Y : Type*} [CoarseSpace X]
    [CoarseSpace Y] {f : X → Y} (hf : IsCoarseEmbedding f) {n : ℕ} {A : Set X}
    (hA : HasAsymptoticDimLESet n (f '' A)) : HasAsymptoticDimLESet n A :=
  (hf.hasAsymptoticDimLESet_preimage hA).mono_set (subset_preimage_image f A)

/-- **Coarse-embedding monotonicity for asymptotic dimension** (`HasAsymptoticDimLE` form): if
`f : X → Y` is a coarse embedding and `HasAsymptoticDimLE n Y`, then `HasAsymptoticDimLE n X`. -/
theorem IsCoarseEmbedding.hasAsymptoticDimLE {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) {n : ℕ} (hY : HasAsymptoticDimLE n Y) :
    HasAsymptoticDimLE n X := by
  rw [hasAsymptoticDimLE_def] at hY ⊢
  simpa only [preimage_univ] using hf.hasAsymptoticDimLESet_preimage hY

/-- Pulling back `B ⊆ Y` along a coarse embedding `f : X → Y` does not increase
`CoarseSpace.asymptoticDimSet`. -/
theorem IsCoarseEmbedding.asymptoticDimSet_preimage_le {X Y : Type*} [CoarseSpace X]
    [CoarseSpace Y] {f : X → Y} (hf : IsCoarseEmbedding f) (B : Set Y) :
    asymptoticDimSet (f ⁻¹' B) ≤ asymptoticDimSet B := by
  cases hB : asymptoticDimSet B with
  | top => exact le_top
  | coe n =>
    exact asymptoticDimSet_le_natCast_iff.mpr
      (hf.hasAsymptoticDimLESet_preimage (asymptoticDimSet_le_natCast_iff.mp (hB ▸ le_rfl)))

/-- Under a coarse embedding `f : X → Y`, `asymptoticDimSet A ≤ asymptoticDimSet (f '' A)` for
every subset `A ⊆ X`. -/
theorem IsCoarseEmbedding.asymptoticDimSet_le_image {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) (A : Set X) :
    asymptoticDimSet A ≤ asymptoticDimSet (f '' A) :=
  (asymptoticDimSet_mono (subset_preimage_image f A)).trans
    (hf.asymptoticDimSet_preimage_le (f '' A))

/-- **Coarse-embedding monotonicity for Gromov asymptotic dimension**: if `f : X → Y` is a coarse
embedding, then `asymptoticDim X ≤ asymptoticDim Y`. -/
theorem IsCoarseEmbedding.asymptoticDim_le {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) : asymptoticDim X ≤ asymptoticDim Y := by
  cases hY : asymptoticDim Y with
  | top => exact le_top
  | coe n =>
    exact asymptoticDim_le_natCast_iff.mpr
      (hf.hasAsymptoticDimLE (asymptoticDim_le_natCast_iff.mp (hY ▸ le_rfl)))

/-- Coarse equivalences preserve and reflect `CoarseSpace.HasAsymptoticDimLE n`. -/
theorem IsCoarseEquiv.hasAsymptoticDimLE_iff {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEquiv f) {n : ℕ} :
    HasAsymptoticDimLE n X ↔ HasAsymptoticDimLE n Y := by
  obtain ⟨g, hg, -, -⟩ := hf.exists_isCoarseEquiv
  exact ⟨hg.isCoarseEmbedding.hasAsymptoticDimLE, hf.isCoarseEmbedding.hasAsymptoticDimLE⟩

/-- **Coarse-equivalence invariance of asymptotic dimension** (map form): if `f : X → Y` is a
coarse equivalence, then `asymptoticDim X = asymptoticDim Y`. -/
theorem IsCoarseEquiv.asymptoticDim_eq {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEquiv f) : asymptoticDim X = asymptoticDim Y := by
  obtain ⟨g, hg, -, -⟩ := hf.exists_isCoarseEquiv
  exact le_antisymm hf.isCoarseEmbedding.asymptoticDim_le hg.isCoarseEmbedding.asymptoticDim_le

/-- Coarse-equivalence invariance of `CoarseSpace.HasAsymptoticDimLE n`. -/
theorem IsCoarselyEquivalent.hasAsymptoticDimLE_iff {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    (h : IsCoarselyEquivalent X Y) {n : ℕ} : HasAsymptoticDimLE n X ↔ HasAsymptoticDimLE n Y :=
  let ⟨_, hf⟩ := isCoarselyEquivalent_iff.mp h; hf.hasAsymptoticDimLE_iff

/-- **Coarse-equivalence invariance of Gromov asymptotic dimension**: coarsely equivalent coarse
spaces have equal asymptotic dimension (`asymptoticDim X = asymptoticDim Y`). -/
theorem IsCoarselyEquivalent.asymptoticDim_eq {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    (h : IsCoarselyEquivalent X Y) : asymptoticDim X = asymptoticDim Y :=
  let ⟨_, hf⟩ := isCoarselyEquivalent_iff.mp h; hf.asymptoticDim_eq

/-- For any coarse embedding `f : X → Y` and subset `A ⊆ X`, the restricted surjection
`Set.imageFactorization f A : A → f '' A` onto the image subspace is a coarse equivalence. -/
theorem IsCoarseEmbedding.isCoarseEquiv_imageFactorization {X Y : Type*} [CoarseSpace X]
    [CoarseSpace Y] {f : X → Y} (hf : IsCoarseEmbedding f) (A : Set X) :
    IsCoarseEquiv (Set.imageFactorization f A) := by
  have hborn : IsBornologous (Set.imageFactorization f A) :=
    (isBornologous_def _).mpr fun E hE ↦ isControlled_subtype_iff.mpr <|
      (hf.isBornologous (isControlled_subtype_iff.mp hE)).mono <| by
        rintro _ ⟨_, ⟨⟨a₁, a₂⟩, ha, rfl⟩, rfl⟩; exact ⟨(a₁.val, a₂.val), ⟨(a₁, a₂), ha, rfl⟩, rfl⟩
  have hemb : IsCoarseEmbedding (Set.imageFactorization f A) :=
    IsCoarseEmbedding.of_comp hborn isBornologous_subtypeVal
      (hf.comp isCoarseEmbedding_subtypeVal)
  refine isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense.mpr ⟨hemb, ?_⟩
  have hsurj : range (Set.imageFactorization f A) = Set.univ :=
    eq_univ_of_forall fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩
  rw [hsurj]
  exact isCoarselyDense_univ

/-- A coarse embedding `f : X → Y` preserves and reflects `HasAsymptoticDimLESet n` on direct
images `f '' A`. -/
theorem IsCoarseEmbedding.hasAsymptoticDimLESet_image_iff {X Y : Type*} [CoarseSpace X]
    [CoarseSpace Y] {f : X → Y} (hf : IsCoarseEmbedding f) {n : ℕ} {A : Set X} :
    HasAsymptoticDimLESet n (f '' A) ↔ HasAsymptoticDimLESet n A := by
  rw [hasAsymptoticDimLESet_iff_subtype, hasAsymptoticDimLESet_iff_subtype]
  exact (hf.isCoarseEquiv_imageFactorization A).hasAsymptoticDimLE_iff.symm

/-- A coarse embedding `f : X → Y` preserves relative asymptotic dimension on direct images:
`asymptoticDimSet (f '' A) = asymptoticDimSet A`. -/
theorem IsCoarseEmbedding.asymptoticDimSet_image {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]
    {f : X → Y} (hf : IsCoarseEmbedding f) (A : Set X) :
    asymptoticDimSet (f '' A) = asymptoticDimSet A := by
  rw [asymptoticDimSet_eq_asymptoticDim_subtype, asymptoticDimSet_eq_asymptoticDim_subtype]
  exact (hf.isCoarseEquiv_imageFactorization A).asymptoticDim_eq.symm

/-- A coarsely dense subset `C ⊆ X` satisfies `HasAsymptoticDimLE n C` in its subspace coarse
structure iff `HasAsymptoticDimLE n X`. -/
theorem IsCoarselyDense.hasAsymptoticDimLE_subtype_iff {X : Type*} [CoarseSpace X] {C : Set X}
    (hC : IsCoarselyDense C) {n : ℕ} : HasAsymptoticDimLE n C ↔ HasAsymptoticDimLE n X :=
  (isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hC).hasAsymptoticDimLE_iff

/-- A coarsely dense subset `C ⊆ X` satisfies `HasAsymptoticDimLESet n C` iff
`HasAsymptoticDimLE n X`. -/
theorem IsCoarselyDense.hasAsymptoticDimLESet_iff {X : Type*} [CoarseSpace X] {C : Set X}
    (hC : IsCoarselyDense C) {n : ℕ} : HasAsymptoticDimLESet n C ↔ HasAsymptoticDimLE n X :=
  hasAsymptoticDimLESet_iff_subtype.trans hC.hasAsymptoticDimLE_subtype_iff

/-- A coarsely dense subset `C ⊆ X` has the same subspace asymptotic dimension as `X`:
`asymptoticDim C = asymptoticDim X`. -/
theorem IsCoarselyDense.asymptoticDim_subtype_eq {X : Type*} [CoarseSpace X] {C : Set X}
    (hC : IsCoarselyDense C) : asymptoticDim C = asymptoticDim X :=
  (isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hC).asymptoticDim_eq

/-- A coarsely dense subset `C ⊆ X` has relative asymptotic dimension equal to `asymptoticDim X`:
`asymptoticDimSet C = asymptoticDim X`. -/
theorem IsCoarselyDense.asymptoticDimSet_eq {X : Type*} [CoarseSpace X] {C : Set X}
    (hC : IsCoarselyDense C) : asymptoticDimSet C = asymptoticDim X :=
  (asymptoticDimSet_eq_asymptoticDim_subtype C).trans hC.asymptoticDim_subtype_eq

/-- Every `(U, V)`-Delone net `N ⊆ X` with controlled covering gauge `V` has the same asymptotic
dimension as the ambient coarse space `X`. -/
theorem IsDeloneNet.asymptoticDim_subtype_eq {X : Type*} [CoarseSpace X]
    {U V : SetRel X X} {N : Set X} (h : IsDeloneNet U V N) (hV : IsControlled V) :
    asymptoticDim N = asymptoticDim X :=
  (h.isCoarseEquiv_subtypeVal hV).asymptoticDim_eq

end AsymptoticDimensionInvariance

section EuclideanAndProductWitnesses

/-- Coordinatewise map `Pi.map f : (∀ i, X i) → (∀ i, Y i)` of bornologous maps is bornologous. -/
theorem IsBornologous.piMap {ι : Type*} {X Y : ι → Type*} [∀ i, CoarseSpace (X i)]
    [∀ i, CoarseSpace (Y i)] {f : ∀ i, X i → Y i} (hf : ∀ i, IsBornologous (f i)) :
    IsBornologous (Pi.map f) :=
  isBornologous_pi fun i ↦ (hf i).comp (isBornologous_eval i)

/-- Coordinatewise map `Pi.map f : (∀ i, X i) → (∀ i, Y i)` of coarse embeddings is a coarse
embedding. -/
theorem IsCoarseEmbedding.piMap {ι : Type*} {X Y : ι → Type*} [∀ i, CoarseSpace (X i)]
    [∀ i, CoarseSpace (Y i)] {f : ∀ i, X i → Y i} (hf : ∀ i, IsCoarseEmbedding (f i)) :
    IsCoarseEmbedding (Pi.map f) := by
  refine isCoarseEmbedding_iff.mpr ⟨IsBornologous.piMap fun i ↦ (hf i).isBornologous, fun F hF ↦ ?_⟩
  rw [isControlled_pi_iff] at hF ⊢
  intro i
  refine ((hf i).preimage_isControlled (hF i)).mono ?_
  rintro _ ⟨q, hq, rfl⟩; exact ⟨Prod.map (Pi.map f) (Pi.map f) q, hq, rfl⟩

/-- Coordinatewise map `Pi.map f : (∀ i, X i) → (∀ i, Y i)` of coarse equivalences is a coarse
equivalence. -/
theorem IsCoarseEquiv.piMap {ι : Type*} {X Y : ι → Type*} [∀ i, CoarseSpace (X i)]
    [∀ i, CoarseSpace (Y i)] {f : ∀ i, X i → Y i} (hf : ∀ i, IsCoarseEquiv (f i)) :
    IsCoarseEquiv (Pi.map f) := by
  classical
  choose g hg hgf hfg using fun i ↦ ((isCoarseEquiv_iff (f := f i)).mp (hf i)).2
  refine isCoarseEquiv_iff.mpr ⟨IsBornologous.piMap fun i ↦ (hf i).isBornologous,
    Pi.map g, IsBornologous.piMap hg, ?_, ?_⟩
  · rw [isCoarselyClose_iff, isControlled_pi_iff]
    exact fun i ↦ (isCoarselyClose_iff.mp (hgf i)).mono
      (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x i, rfl⟩)
  · rw [isCoarselyClose_iff, isControlled_pi_iff]
    exact fun i ↦ (isCoarselyClose_iff.mp (hfg i)).mono
      (by rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y i, rfl⟩)

/-- Indexed product of coarsely equivalent coarse spaces is coarsely equivalent. -/
theorem IsCoarselyEquivalent.pi {ι : Type*} {X Y : ι → Type*} [∀ i, CoarseSpace (X i)]
    [∀ i, CoarseSpace (Y i)] (h : ∀ i, IsCoarselyEquivalent (X i) (Y i)) :
    IsCoarselyEquivalent (∀ i, X i) (∀ i, Y i) := by
  classical
  choose _ hf using fun i ↦ isCoarselyEquivalent_iff.mp (h i)
  exact (IsCoarseEquiv.piMap hf).isCoarselyEquivalent

/-- Finite indexed product of metric coarse structures coincides with the sup-metric coarse
structure `ofPseudoMetricSpace (∀ i, X i)`. -/
theorem pi_ofPseudoMetricSpace_eq {ι : Type*} [Fintype ι] (X : ι → Type*)
    [∀ i, PseudoMetricSpace (X i)] :
    @Pi.instCoarseSpace ι X (fun i ↦ ofPseudoMetricSpace (X i)) =
      ofPseudoMetricSpace (∀ i, X i) := by
  ext E
  rw [@isControlled_pi_iff ι X (fun i ↦ ofPseudoMetricSpace (X i)),
    isControlled_ofPseudoMetricSpace_iff]
  simp_rw [isControlled_ofPseudoMetricSpace_iff]
  refine ⟨fun h ↦ ?_, fun ⟨R, hR₀, hR⟩ i ↦ ⟨R, hR₀, ?_⟩⟩
  · choose R hR₀ hR using h
    refine ⟨∑ i, R i, Finset.sum_nonneg fun i _ ↦ hR₀ i, fun p hp ↦ ?_⟩
    refine (dist_pi_le_iff (Finset.sum_nonneg fun i _ ↦ hR₀ i)).mpr fun i ↦ ?_
    exact (hR i (p.1 i, p.2 i) ⟨p, hp, rfl⟩).trans
      (Finset.single_le_sum (fun j _ ↦ hR₀ j) (Finset.mem_univ i))
  · rintro _ ⟨p, hp, rfl⟩; exact (dist_le_pi_dist p.1 p.2 i).trans (hR p hp)

/-- Pulling back the coordinatewise product metric coarse structure on `Fin d → ℝ` along
`WithLp.equiv 2 (Fin d → ℝ)` recovers `ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d))`. -/
theorem comap_euclideanSpace_pi_eq (d : ℕ) :
    comap (WithLp.equiv 2 (Fin d → ℝ))
        (@Pi.instCoarseSpace (Fin d) (fun _ ↦ ℝ) (fun _ ↦ ofPseudoMetricSpace ℝ)) =
      ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d)) := by
  ext E
  rw [isControlled_comap_iff,
    @isControlled_pi_iff (Fin d) (fun _ ↦ ℝ) (fun _ ↦ ofPseudoMetricSpace ℝ),
    isControlled_ofPseudoMetricSpace_iff]
  simp_rw [isControlled_ofPseudoMetricSpace_iff]
  refine ⟨fun h ↦ ?_, fun ⟨R, hR₀, hR⟩ i ↦ ⟨R, hR₀, ?_⟩⟩
  · choose R hR₀ hR using h
    refine ⟨Real.sqrt (∑ i : Fin d, R i ^ 2), Real.sqrt_nonneg _, fun p hp ↦ ?_⟩
    rw [PiLp.dist_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi : dist (p.1.ofLp i) (p.2.ofLp i) ≤ R i :=
      hR i (p.1.ofLp i, p.2.ofLp i) ⟨(p.1.ofLp, p.2.ofLp), ⟨p, hp, rfl⟩, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg hi 2
  · rintro _ ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, rfl⟩
    change dist (x.ofLp i) (y.ofLp i) ≤ R
    rw [dist_eq_norm, ← PiLp.sub_apply]
    exact (PiLp.norm_apply_le (x - y) i).trans (dist_eq_norm x y ▸ hR (x, y) hxy)

/-- `WithLp.equiv 2 (Fin d → ℝ)` is a coarse embedding from `(EuclideanSpace ℝ (Fin d),
ofPseudoMetricSpace _)` into `Fin d → ℝ` equipped with the product of `ofPseudoMetricSpace ℝ`. -/
theorem isCoarseEmbedding_euclideanSpace_pi (d : ℕ) :
    @IsCoarseEmbedding (EuclideanSpace ℝ (Fin d)) (Fin d → ℝ)
      (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d)))
      (@Pi.instCoarseSpace (Fin d) (fun _ ↦ ℝ) (fun _ ↦ ofPseudoMetricSpace ℝ))
      (WithLp.equiv 2 (Fin d → ℝ)) :=
  (@isCoarseEmbedding_iff_eq_comap _ _ (ofPseudoMetricSpace _)
    (@Pi.instCoarseSpace (Fin d) (fun _ ↦ ℝ) (fun _ ↦ ofPseudoMetricSpace ℝ)) _).mpr
    (comap_euclideanSpace_pi_eq d).symm

/-- `WithLp.equiv 2 (Fin d → ℝ)` is a coarse equivalence between `(EuclideanSpace ℝ (Fin d),
ofPseudoMetricSpace _)` and `Fin d → ℝ` equipped with the product of `ofPseudoMetricSpace ℝ`. -/
theorem isCoarseEquiv_euclideanSpace_pi (d : ℕ) :
    @IsCoarseEquiv (EuclideanSpace ℝ (Fin d)) (Fin d → ℝ)
      (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d)))
      (@Pi.instCoarseSpace (Fin d) (fun _ ↦ ℝ) (fun _ ↦ ofPseudoMetricSpace ℝ))
      (WithLp.equiv 2 (Fin d → ℝ)) := by
  let cPi : CoarseSpace (Fin d → ℝ) :=
    @Pi.instCoarseSpace (Fin d) (fun _ ↦ ℝ) (fun _ ↦ ofPseudoMetricSpace ℝ)
  refine (@isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense _ _
    (ofPseudoMetricSpace _) cPi _).mpr ⟨isCoarseEmbedding_euclideanSpace_pi d, ?_⟩
  rw [Equiv.range_eq_univ]; exact @isCoarselyDense_univ (Fin d → ℝ) cPi

/-- `EuclideanSpace ℝ (Fin d)` with its `L²` metric coarse structure is coarsely equivalent to
`Fin d → ℤ` equipped with the product metric coarse structure (a uniformly locally finite coarse
space in the same universe, `[Nontrivial]` for `[NeZero d]`). -/
theorem isCoarselyEquivalent_euclideanSpace_pi_int (d : ℕ) :
    @IsCoarselyEquivalent (EuclideanSpace ℝ (Fin d)) (Fin d → ℤ)
      (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d)))
      (@Pi.instCoarseSpace (Fin d) (fun _ ↦ ℤ) (fun _ ↦ ofPseudoMetricSpace ℤ)) := by
  let cR := @Pi.instCoarseSpace (Fin d) (fun _ ↦ ℝ) (fun _ ↦ ofPseudoMetricSpace ℝ)
  let cZ := @Pi.instCoarseSpace (Fin d) (fun _ ↦ ℤ) (fun _ ↦ ofPseudoMetricSpace ℤ)
  have hZR : @IsCoarseEquiv (Fin d → ℤ) (Fin d → ℝ) cZ cR (Pi.map fun _ ↦ Int.cast) :=
    @IsCoarseEquiv.piMap (Fin d) (fun _ ↦ ℤ) (fun _ ↦ ℝ)
      (fun _ ↦ ofPseudoMetricSpace ℤ) (fun _ ↦ ofPseudoMetricSpace ℝ)
      (fun _ ↦ Int.cast) fun _ ↦ isCoarseEquiv_intCast_real
  exact @IsCoarselyEquivalent.trans _ _ _ (ofPseudoMetricSpace _) cR cZ
    (@IsCoarseEquiv.isCoarselyEquivalent _ _ (ofPseudoMetricSpace _) cR _
      (isCoarseEquiv_euclideanSpace_pi d))
    (@IsCoarselyEquivalent.symm _ _ cZ cR (@IsCoarseEquiv.isCoarselyEquivalent _ _ cZ cR _ hZR))

/-- Concrete Delone-net coarse-equivalence witness on `ℝ`: the subspace inclusion of the integer
Delone net `Set.range ((↑) : ℤ → ℝ) ⊆ ℝ` is a coarse equivalence. -/
theorem isCoarseEquiv_subtypeVal_range_int_real :
    @IsCoarseEquiv (Set.range ((↑) : ℤ → ℝ)) ℝ
      (@Subtype.instCoarseSpace ℝ (ofPseudoMetricSpace ℝ) _) (ofPseudoMetricSpace ℝ)
      Subtype.val :=
  @IsDeloneNet.isCoarseEquiv_subtypeVal ℝ (ofPseudoMetricSpace ℝ) _ _ _
    isDeloneNet_range_int_real
    (isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ hp ↦ hp⟩)

/-- `EuclideanSpace ℝ (Fin 1)` has exact Gromov asymptotic dimension `1`, transferred from `ℝ`
across `WithLp.equiv 2 (Fin 1 → ℝ)` and `Equiv.funUnique (Fin 1) ℝ`. -/
@[simp] theorem asymptoticDim_euclideanSpace_fin_one :
    @asymptoticDim (EuclideanSpace ℝ (Fin 1))
      (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin 1))) = 1 := by
  let cPi := @Pi.instCoarseSpace (Fin 1) (fun _ ↦ ℝ) (fun _ ↦ ofPseudoMetricSpace ℝ)
  have hEq : comap (Equiv.funUnique (Fin 1) ℝ) (ofPseudoMetricSpace ℝ) = cPi := by
    ext E
    rw [isControlled_comap_iff,
      @isControlled_pi_iff (Fin 1) (fun _ ↦ ℝ) (fun _ ↦ ofPseudoMetricSpace ℝ), Unique.forall_iff]
    rfl
  have hEmb : @IsCoarseEmbedding (Fin 1 → ℝ) ℝ cPi (ofPseudoMetricSpace ℝ)
      (Equiv.funUnique (Fin 1) ℝ) :=
    (@isCoarseEmbedding_iff_eq_comap _ _ cPi (ofPseudoMetricSpace ℝ) _).mpr hEq.symm
  have hEqv1 : @IsCoarseEquiv (Fin 1 → ℝ) ℝ cPi (ofPseudoMetricSpace ℝ)
      (Equiv.funUnique (Fin 1) ℝ) := by
    refine (@isCoarseEquiv_iff_isCoarseEmbedding_and_isCoarselyDense _ _ cPi
      (ofPseudoMetricSpace ℝ) _).mpr ⟨hEmb, ?_⟩
    rw [Equiv.range_eq_univ]; exact @isCoarselyDense_univ ℝ (ofPseudoMetricSpace ℝ)
  have hComp := @IsCoarseEquiv.comp _ _ _ (ofPseudoMetricSpace _) cPi (ofPseudoMetricSpace ℝ) _ _
    hEqv1 (isCoarseEquiv_euclideanSpace_pi 1)
  rw [@IsCoarseEquiv.asymptoticDim_eq _ _ (ofPseudoMetricSpace _) (ofPseudoMetricSpace ℝ) _ hComp]
  exact asymptoticDim_ofPseudoMetricSpace_real

/-- Bounded-geometry coarse-embedding obstruction: `(ℕ →ᵇ ℝ)` (`ℓ^∞(ℕ, ℝ)`) admits **no** coarse
embedding into `EuclideanSpace ℝ (Fin d)` for any `d : ℕ`. -/
theorem not_exists_isCoarseEmbedding_boundedContinuousFunction_euclideanSpace (d : ℕ) :
    ¬ ∃ f : (ℕ →ᵇ ℝ) → EuclideanSpace ℝ (Fin d),
        @IsCoarseEmbedding (ℕ →ᵇ ℝ) (EuclideanSpace ℝ (Fin d))
          (ofPseudoMetricSpace (ℕ →ᵇ ℝ)) (ofPseudoMetricSpace (EuclideanSpace ℝ (Fin d))) f := by
  rintro ⟨f, hf⟩
  exact not_hasBoundedGeometry_boundedContinuousFunction_nat_real
    (@IsCoarseEmbedding.hasBoundedGeometry _ _ (ofPseudoMetricSpace _) (ofPseudoMetricSpace _) f hf
      (hasBoundedGeometry_euclideanSpace d))

/-- Asymptotic-dimension coarse-embedding obstruction: `ℝ` admits **no** coarse embedding into the
bounded interval `Set.Icc (0 : ℝ) 1` (`1 = asdim ℝ ≰ asdim [0, 1] = 0`). -/
theorem not_exists_isCoarseEmbedding_real_Icc :
    ¬ ∃ f : ℝ → Set.Icc (0 : ℝ) 1,
        @IsCoarseEmbedding ℝ (Set.Icc (0 : ℝ) 1) (ofPseudoMetricSpace ℝ)
          (ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)) f := by
  rintro ⟨f, hf⟩
  have hle := @IsCoarseEmbedding.asymptoticDim_le ℝ (Set.Icc (0 : ℝ) 1)
    (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace (Set.Icc (0 : ℝ) 1)) f hf
  rw [asymptoticDim_ofPseudoMetricSpace_real,
    asymptoticDim_ofPseudoMetricSpace_of_boundedSpace] at hle
  exact not_le_of_gt zero_lt_one hle

end EuclideanAndProductWitnesses

end CoarseSpace
