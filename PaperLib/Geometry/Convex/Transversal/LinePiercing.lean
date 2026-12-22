module

public import PaperLib.Geometry.Convex.HyperplaneTransversal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Planar Line Piercing, Property $T(r)$, and Tight Triples

This module develops foundational predicates and geometric reductions for planar line transversals,
property $T(r)$, finite line-piercing numbers, and tight triples in real affine and Euclidean
spaces:

1. **Affine lines**: `Convex.IsAffineLine` characterizes $1$-dimensional affine subspaces of a real
   affine space, together with two-point span, parametric, affine-equivalence invariance, planar
   normal-form (`{z | inner ℝ u z = c}`), and `AffineSubspace.IsTransversal 1` bridge lemmas.
2. **Property $T(r)$, line piercing, and line-piercing number**: `Convex.HasPropertyT r F` asserts
   that every subfamily of `F` of cardinality at most `r` admits a $1$-transversal;
   `Convex.IsPiercedByLines k F` and `Convex.IsPiercedByLinesThrough k q F` formalize covering by
   `k` affine lines (optionally with one line passing through a pinned point `q`); and
   `Convex.linePiercingNumber F` defines the minimum number of piercing lines in `ℕ∞`.
3. **Tight triples**: `Convex.IsTightTriple A B C` requires
   `convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∪ C)` to be nonempty. We prove
   symmetry, diagonal cases, invariance under convex hull, necessity of tightness for triples
   admitting a line transversal (`Convex.isTightTriple_of_hasTransversal`,
   `Convex.isTightTriple_of_hasLineTransversal`), and `AffineEquiv` invariance.
4. **Planar connected-set, compactness, and separation theorems**: any planar line meeting the
   convex hull of a connected set meets the set itself
   (`Convex.nonempty_inter_of_nonempty_inter_convexHull`); a family of compact planar sets is
   pierced by `k` lines whenever every finite subfamily is
   (`Convex.isPiercedByLines_of_forall_finset`); and tightness is strictly weaker than admitting a
   line transversal even for three compact connected planar sets
   (`Convex.exists_isTightTriple_not_hasTransversal`).

## Main declarations

- `Convex.IsAffineLine`, `Convex.isAffineLine_def`, `Convex.isAffineLine_iff`,
  `Convex.isAffineLine_iff_finrank`, `Convex.IsAffineLine.nonempty`,
  `Convex.IsAffineLine.finrank`, `Convex.isAffineLine_affineSpan_pair`,
  `Convex.IsAffineLine.exists_point_dir`, `Convex.isAffineLine_iff_exists_point_dir`,
  `Convex.isAffineLine_map_iff`, `Convex.IsAffineLine.exists_inner_eq`,
  `Convex.isAffineLine_setOf_inner_eq`, `Convex.isTransversal_one_iff_isAffineLine`.
- `Convex.HasPropertyT`, `Convex.hasPropertyT_def`, `Convex.hasPropertyT_iff`,
  `Convex.hasPropertyT_iff_hasLineTransversal`.
- `Convex.IsPiercedByLines`, `Convex.isPiercedByLines_def`, `Convex.isPiercedByLines_iff`,
  `Convex.isPiercedByLines_mono_of_pos`, `Convex.isPiercedByLines_mono`,
  `Convex.isPiercedByLines_subset`.
- `Convex.IsPiercedByLinesThrough`, `Convex.isPiercedByLinesThrough_def`,
  `Convex.isPiercedByLinesThrough_iff`, `Convex.isPiercedByLines_of_isPiercedByLinesThrough`.
- `Convex.linePiercingNumber`, `Convex.linePiercingNumber_def`,
  `Convex.linePiercingNumber_le_of_isPiercedByLines`, `Convex.linePiercingNumber_le_iff`.
- `Convex.IsTightTriple`, `Convex.isTightTriple_def`, `Convex.isTightTriple_iff`,
  `Convex.IsTightTriple.comm_left`, `Convex.IsTightTriple.comm_right`,
  `Convex.isTightTriple_of_eq_left`, `Convex.isTightTriple_of_eq_mid`,
  `Convex.isTightTriple_of_eq_right`, `Convex.isTightTriple_convexHull_iff`,
  `Convex.isTightTriple_of_hasTransversal`, `Convex.isTightTriple_of_hasLineTransversal`.
- `Convex.hasPropertyT_image_iff`, `Convex.isPiercedByLines_image_iff`,
  `Convex.isPiercedByLinesThrough_image_iff`, `Convex.isTightTriple_image_iff`.
- `Convex.nonempty_inter_of_nonempty_inter_convexHull`,
  `Convex.isPiercedByLines_of_forall_finset`, `Convex.exists_isTightTriple_not_hasTransversal`.

## References

* Daniel McGinnis, Shira Zerbib, *Line transversals in families of connected sets in the plane*,
  arXiv:2103.05565 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Convex

open Set

/-! ### 1. Affine lines -/

section AffineLine

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- An affine subspace over `ℝ` is an affine line if it is nonempty and its direction subspace has
`ℝ`-rank `1`. -/
def IsAffineLine (L : AffineSubspace ℝ P) : Prop :=
  (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1

/-- Definitional unfolding of `Convex.IsAffineLine`. -/
theorem isAffineLine_def (L : AffineSubspace ℝ P) :
    IsAffineLine L = ((L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1) := by
  rfl

/-- Characterization of `Convex.IsAffineLine`. -/
theorem isAffineLine_iff {L : AffineSubspace ℝ P} :
    IsAffineLine L ↔ (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1 :=
  Iff.rfl

/-- An affine subspace is an affine line if and only if its direction has `ℝ`-rank `1` (which
automatically implies nonemptiness). -/
theorem isAffineLine_iff_finrank {L : AffineSubspace ℝ P} :
    IsAffineLine L ↔ Module.finrank ℝ L.direction = 1 := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases AffineSubspace.eq_bot_or_nonempty L with rfl | hne
  · exfalso
    rw [AffineSubspace.direction_bot, finrank_bot] at h
    exact Nat.zero_ne_one h
  · exact hne

/-- Every affine line is nonempty as a set of points. -/
theorem IsAffineLine.nonempty {L : AffineSubspace ℝ P} (hL : IsAffineLine L) :
    (L : Set P).Nonempty :=
  hL.1

/-- The direction subspace of every affine line has `ℝ`-rank `1`. -/
theorem IsAffineLine.finrank {L : AffineSubspace ℝ P} (hL : IsAffineLine L) :
    Module.finrank ℝ L.direction = 1 :=
  hL.2

/-- The affine span of two distinct points is an affine line. -/
theorem isAffineLine_affineSpan_pair {p q : P} (hpq : p ≠ q) :
    IsAffineLine (affineSpan ℝ ({p, q} : Set P)) := by
  rw [isAffineLine_iff_finrank, direction_affineSpan, vectorSpan_pair,
    finrank_span_singleton (vsub_ne_zero.mpr hpq)]

/-- Every affine line has a parametric representation `Set.range (fun t : ℝ ↦ (t • v) +ᵥ p)` with
nonzero direction vector `v`. -/
theorem IsAffineLine.exists_point_dir {L : AffineSubspace ℝ P} (hL : IsAffineLine L) :
    ∃ p : P, ∃ v : V, v ≠ 0 ∧ (L : Set P) = Set.range (fun t : ℝ ↦ (t • v) +ᵥ p) := by
  obtain ⟨p, hp⟩ := hL.nonempty
  have hfin : Module.finrank ℝ L.direction = 1 := hL.finrank
  have hne_bot : L.direction ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfin
    exact Nat.zero_ne_one hfin
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have : FiniteDimensional ℝ L.direction :=
    FiniteDimensional.of_finrank_pos (by rw [hfin]; exact Nat.one_pos)
  have hdir : Submodule.span ℝ ({v} : Set V) = L.direction :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      (by rw [finrank_span_singleton hv0, hfin])
  refine ⟨p, v, hv0, ?_⟩
  ext x
  rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hp x, ← hdir,
    Submodule.mem_span_singleton, Set.mem_range]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [ht, vsub_vadd]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, (vadd_vsub _ _).symm⟩

/-- An affine subspace is an affine line if and only if it admits a parametric representation
`Set.range (fun t : ℝ ↦ (t • v) +ᵥ p)` with nonzero direction vector `v`. -/
theorem isAffineLine_iff_exists_point_dir {L : AffineSubspace ℝ P} :
    IsAffineLine L ↔
      ∃ p : P, ∃ v : V, v ≠ 0 ∧ (L : Set P) = Set.range (fun t : ℝ ↦ (t • v) +ᵥ p) := by
  refine ⟨IsAffineLine.exists_point_dir, ?_⟩
  rintro ⟨p, v, hv0, hL⟩
  have hp : p ∈ L := by
    rw [← SetLike.mem_coe, hL, Set.mem_range]
    exact ⟨0, by simp only [zero_smul, zero_vadd]⟩
  have hdir : L.direction = Submodule.span ℝ ({v} : Set V) := by
    ext w
    have hw : w ∈ L.direction ↔ w +ᵥ p ∈ L := by
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp (w +ᵥ p), vadd_vsub]
    rw [hw, ← SetLike.mem_coe, hL, Set.mem_range, Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h := congrArg (fun x : P ↦ x -ᵥ p) ht
      rwa [vadd_vsub, vadd_vsub] at h
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
  rw [isAffineLine_iff_finrank, hdir, finrank_span_singleton hv0]

end AffineLine

/-- An affine equivalence maps an affine subspace to an affine line if and only if the original
subspace is an affine line. -/
theorem isAffineLine_map_iff {V₁ P₁ V₂ P₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddTorsor V₁ P₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddTorsor V₂ P₂]
    (e : P₁ ≃ᵃ[ℝ] P₂) (L : AffineSubspace ℝ P₁) :
    IsAffineLine (L.map (e : P₁ →ᵃ[ℝ] P₂)) ↔ IsAffineLine L := by
  rw [isAffineLine_iff_finrank, isAffineLine_iff_finrank, AffineSubspace.map_direction,
    AffineEquiv.coe_linear,
    ← (L.direction.equivMapOfInjective (e.linear : V₁ →ₗ[ℝ] V₂) e.linear.injective).finrank_eq]

section PlanarLines

/-- Every affine line in `EuclideanSpace ℝ (Fin 2)` is the level set `{z | inner ℝ u z = c}` of a
nonzero normal vector `u`. -/
theorem IsAffineLine.exists_inner_eq {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAffineLine L) :
    ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧
      ∃ c : ℝ, (L : Set (EuclideanSpace ℝ (Fin 2))) = {z | inner ℝ u z = c} := by
  have hsum := Submodule.finrank_add_finrank_orthogonal L.direction
  rw [finrank_euclideanSpace_fin] at hsum
  have horth : Module.finrank ℝ (L.directionᗮ) = 1 := by
    have hLdir : Module.finrank ℝ L.direction = 1 := hL.finrank
    omega
  have hne_bot : L.directionᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at horth
    exact Nat.zero_ne_one horth
  obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hdir : L.direction = (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ := by
    rw [Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
      (by rw [finrank_span_singleton hu0, horth]), Submodule.orthogonal_orthogonal]
  obtain ⟨p, hp⟩ := hL.nonempty
  refine ⟨u, hu0, inner ℝ u p, ?_⟩
  ext z
  rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hp z, hdir,
    Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, inner_sub_right, sub_eq_zero,
    Set.mem_ofPred_eq]

/-- Every nonzero vector `u` and scalar `c` define an affine line `{z | inner ℝ u z = c}` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isAffineLine_setOf_inner_eq {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (c : ℝ) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      IsAffineLine L ∧ (L : Set (EuclideanSpace ℝ (Fin 2))) = {z | inner ℝ u z = c} := by
  let p : EuclideanSpace ℝ (Fin 2) := (c / ‖u‖ ^ 2) • u
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    AffineSubspace.mk' p (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ
  have hu_norm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hinner_p : inner ℝ u p = c := by
    dsimp only [p]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ c hu_norm]
  refine ⟨L, ?_, ?_⟩
  · rw [isAffineLine_iff_finrank]
    dsimp only [L]
    rw [AffineSubspace.direction_mk']
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({u} : Set (EuclideanSpace ℝ (Fin 2))))
    rw [finrank_span_singleton hu, finrank_euclideanSpace_fin] at hsum
    omega
  · ext z
    dsimp only [L]
    rw [SetLike.mem_coe, AffineSubspace.mem_mk',
      Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub, inner_sub_right,
      hinner_p, sub_eq_zero, Set.mem_ofPred_eq]

end PlanarLines

section TransversalBridge

/-- Over `ℝ`, an affine subspace `T` is a `1`-transversal to `𝓕` if and only if `T` is an affine
line meeting every member of `𝓕`. -/
theorem isTransversal_one_iff_isAffineLine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : AffineSubspace ℝ E} {𝓕 : Set (Set E)} :
    T.IsTransversal 1 𝓕 ↔ IsAffineLine T ∧ ∀ A ∈ 𝓕, (A ∩ (T : Set E)).Nonempty := by
  rw [AffineSubspace.isTransversal_iff, isAffineLine_iff]
  constructor
  · rintro ⟨hne, _, hdim, hhit⟩
    exact ⟨⟨hne, hdim⟩, fun A hA ↦ by rw [Set.inter_comm]; exact hhit A hA⟩
  · rintro ⟨⟨hne, hdim⟩, hhit⟩
    refine ⟨hne, FiniteDimensional.of_finrank_eq_succ hdim, hdim, fun A hA ↦ ?_⟩
    rw [Set.inter_comm]
    exact hhit A hA

end TransversalBridge

/-! ### 2. Property $T(r)$, line piercing, line-piercing number, and tight triples -/

section FamilyPredicates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A family `F` has property $T(r)$ if every finite subfamily of cardinality at most `r` admits
a `1`-transversal. -/
def HasPropertyT (r : ℕ) (F : Set (Set E)) : Prop :=
  ∀ G : Finset (Set E), (G : Set (Set E)) ⊆ F → G.card ≤ r →
    AffineSubspace.HasTransversal ℝ 1 (G : Set (Set E))

/-- Definitional unfolding of `Convex.HasPropertyT`. -/
theorem hasPropertyT_def (r : ℕ) (F : Set (Set E)) :
    HasPropertyT r F =
      (∀ G : Finset (Set E), (G : Set (Set E)) ⊆ F → G.card ≤ r →
        AffineSubspace.HasTransversal ℝ 1 (G : Set (Set E))) := by
  rfl

/-- Characterization of `Convex.HasPropertyT`. -/
theorem hasPropertyT_iff {r : ℕ} {F : Set (Set E)} :
    HasPropertyT r F ↔
      ∀ G : Finset (Set E), (G : Set (Set E)) ⊆ F → G.card ≤ r →
        AffineSubspace.HasTransversal ℝ 1 (G : Set (Set E)) :=
  Iff.rfl

/-- Equivalence between `Convex.HasPropertyT` and admitting a `Convex.HasLineTransversal` on
every subfamily of cardinality at most `r`. -/
theorem hasPropertyT_iff_hasLineTransversal {r : ℕ} {F : Set (Set E)} :
    HasPropertyT r F ↔
      ∀ G : Finset (Set E), (G : Set (Set E)) ⊆ F → G.card ≤ r →
        HasLineTransversal (Subtype.val : ↥(G : Set (Set E)) → Set E) := by
  simp only [hasPropertyT_iff, AffineSubspace.hasTransversal_one_iff_hasLineTransversal]

/-- A family `F` is pierced by `k` lines if there exist `k` affine lines whose union intersects
every member of `F`. -/
def IsPiercedByLines (k : ℕ) (F : Set (Set E)) : Prop :=
  ∃ L : Fin k → AffineSubspace ℝ E,
    (∀ i, IsAffineLine (L i)) ∧ ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty

/-- Definitional unfolding of `Convex.IsPiercedByLines`. -/
theorem isPiercedByLines_def (k : ℕ) (F : Set (Set E)) :
    IsPiercedByLines k F =
      (∃ L : Fin k → AffineSubspace ℝ E,
        (∀ i, IsAffineLine (L i)) ∧ ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty) := by
  rfl

/-- Characterization of `Convex.IsPiercedByLines`. -/
theorem isPiercedByLines_iff {k : ℕ} {F : Set (Set E)} :
    IsPiercedByLines k F ↔
      ∃ L : Fin k → AffineSubspace ℝ E,
        (∀ i, IsAffineLine (L i)) ∧ ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty :=
  Iff.rfl

/-- Piercing by `k₁` lines implies piercing by `k₂` lines whenever `k₁ ≤ k₂` and `0 < k₁`. -/
theorem isPiercedByLines_mono_of_pos {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₁ : 0 < k₁)
    {F : Set (Set E)} (hF : IsPiercedByLines k₁ F) : IsPiercedByLines k₂ F := by
  rw [isPiercedByLines_iff] at hF ⊢
  obtain ⟨L, hL, hcov⟩ := hF
  refine ⟨fun i : Fin k₂ ↦ if hi : i.val < k₁ then L ⟨i.val, hi⟩ else L ⟨0, hk₁⟩, fun i ↦ ?_, ?_⟩
  · by_cases hi : i.val < k₁
    · simp only [hi, ↓reduceDIte]
      exact hL _
    · simp only [hi, ↓reduceDIte]
      exact hL _
  · intro S hS
    obtain ⟨i, hi⟩ := hcov S hS
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, ?_⟩
    simpa [i.isLt] using hi

/-- Piercing by `k₁` lines implies piercing by `k₂` lines whenever `k₁ ≤ k₂` in a nontrivial
real vector space. -/
theorem isPiercedByLines_mono [Nontrivial E] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {F : Set (Set E)} (hF : IsPiercedByLines k₁ F) : IsPiercedByLines k₂ F := by
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · rw [isPiercedByLines_iff] at hF ⊢
    obtain ⟨L, -, hcov⟩ := hF
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let L₀ : AffineSubspace ℝ E := affineSpan ℝ ({(0 : E), v} : Set E)
    have hL₀ : IsAffineLine L₀ := isAffineLine_affineSpan_pair hv.symm
    refine ⟨fun _ ↦ L₀, fun _ ↦ hL₀, fun S hS ↦ ?_⟩
    obtain ⟨i, -⟩ := hcov S hS
    exact Fin.elim0 i
  · exact isPiercedByLines_mono_of_pos hk hk₁ hF

/-- A subfamily of a `k`-pierceable family is also `k`-pierceable. -/
theorem isPiercedByLines_subset {k : ℕ} {F₁ F₂ : Set (Set E)}
    (hF : IsPiercedByLines k F₂) (hsub : F₁ ⊆ F₂) : IsPiercedByLines k F₁ := by
  rw [isPiercedByLines_iff] at hF ⊢
  obtain ⟨L, hL, hcov⟩ := hF
  exact ⟨L, hL, fun S hS ↦ hcov S (hsub hS)⟩

/-- A family `F` is pierced by `k` lines with one line passing through `q` if there exist `k`
affine lines, at least one containing `q`, whose union intersects every member of `F`. -/
def IsPiercedByLinesThrough (k : ℕ) (q : E) (F : Set (Set E)) : Prop :=
  ∃ L : Fin k → AffineSubspace ℝ E,
    (∀ i, IsAffineLine (L i)) ∧ (∃ i, q ∈ L i) ∧ ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty

/-- Definitional unfolding of `Convex.IsPiercedByLinesThrough`. -/
theorem isPiercedByLinesThrough_def (k : ℕ) (q : E) (F : Set (Set E)) :
    IsPiercedByLinesThrough k q F =
      (∃ L : Fin k → AffineSubspace ℝ E,
        (∀ i, IsAffineLine (L i)) ∧ (∃ i, q ∈ L i) ∧
          ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty) := by
  rfl

/-- Characterization of `Convex.IsPiercedByLinesThrough`. -/
theorem isPiercedByLinesThrough_iff {k : ℕ} {q : E} {F : Set (Set E)} :
    IsPiercedByLinesThrough k q F ↔
      ∃ L : Fin k → AffineSubspace ℝ E,
        (∀ i, IsAffineLine (L i)) ∧ (∃ i, q ∈ L i) ∧
          ∀ S ∈ F, ∃ i, (S ∩ (L i : Set E)).Nonempty :=
  Iff.rfl

/-- Piercing with a pinned point implies unpinned piercing by the same number of lines. -/
theorem isPiercedByLines_of_isPiercedByLinesThrough {k : ℕ} {q : E} {F : Set (Set E)}
    (hF : IsPiercedByLinesThrough k q F) : IsPiercedByLines k F := by
  rw [isPiercedByLinesThrough_iff] at hF
  rw [isPiercedByLines_iff]
  obtain ⟨L, hL, -, hcov⟩ := hF
  exact ⟨L, hL, hcov⟩

/-- The line-piercing number of a family `F` is the infimum in `ℕ∞` of the numbers `k : ℕ` such
that `F` is pierced by `k` affine lines. -/
noncomputable def linePiercingNumber (F : Set (Set E)) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : IsPiercedByLines k F), (k : ℕ∞)

/-- Definitional unfolding of `Convex.linePiercingNumber`. -/
theorem linePiercingNumber_def (F : Set (Set E)) :
    linePiercingNumber F = ⨅ (k : ℕ) (_ : IsPiercedByLines k F), (k : ℕ∞) := by
  rfl

/-- If `F` is pierced by `k` lines, then its line-piercing number is at most `k`. -/
theorem linePiercingNumber_le_of_isPiercedByLines {k : ℕ} {F : Set (Set E)}
    (hF : IsPiercedByLines k F) : linePiercingNumber F ≤ k :=
  iInf₂_le k hF

/-- In a nontrivial real vector space, a family has line-piercing number at most `k` if and only if
it is pierced by `k` lines. -/
@[simp]
theorem linePiercingNumber_le_iff [Nontrivial E] {k : ℕ} {F : Set (Set E)} :
    linePiercingNumber F ≤ k ↔ IsPiercedByLines k F := by
  refine ⟨fun h ↦ ?_, linePiercingNumber_le_of_isPiercedByLines⟩
  by_contra hnot
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ linePiercingNumber F := by
    rw [linePiercingNumber_def]
    refine le_iInf₂ fun m hm ↦ ?_
    have hkm : k + 1 ≤ m := by
      by_contra hlt
      exact hnot (isPiercedByLines_mono (by omega) hm)
    exact Nat.cast_le.mpr hkm
  have hcontra : k + 1 ≤ k := Nat.cast_le.mp (hle.trans h)
  omega

/-- Three sets `A, B, C` form a tight triple if
`convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∪ C)` is nonempty. -/
def IsTightTriple (A B C : Set E) : Prop :=
  (convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∪ C)).Nonempty

/-- Definitional unfolding of `Convex.IsTightTriple`. -/
theorem isTightTriple_def (A B C : Set E) :
    IsTightTriple A B C =
      (convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∪ C)).Nonempty := by
  rfl

/-- Characterization of `Convex.IsTightTriple`. -/
theorem isTightTriple_iff {A B C : Set E} :
    IsTightTriple A B C ↔
      (convexHull ℝ (A ∪ B) ∩ convexHull ℝ (A ∪ C) ∩ convexHull ℝ (B ∪ C)).Nonempty :=
  Iff.rfl

/-- Symmetry of `Convex.IsTightTriple` under swapping the first two sets. -/
theorem IsTightTriple.comm_left {A B C : Set E} (h : IsTightTriple A B C) :
    IsTightTriple B A C := by
  obtain ⟨x, ⟨hxAB, hxAC⟩, hxBC⟩ := isTightTriple_iff.mp h
  rw [isTightTriple_iff]
  refine ⟨x, ⟨?_, hxBC⟩, hxAC⟩
  rwa [Set.union_comm]

/-- Symmetry of `Convex.IsTightTriple` under swapping the last two sets. -/
theorem IsTightTriple.comm_right {A B C : Set E} (h : IsTightTriple A B C) :
    IsTightTriple A C B := by
  obtain ⟨x, ⟨hxAB, hxAC⟩, hxBC⟩ := isTightTriple_iff.mp h
  rw [isTightTriple_iff]
  refine ⟨x, ⟨hxAC, hxAB⟩, ?_⟩
  rwa [Set.union_comm]

/-- Any triple `(A, B, C)` with `A` nonempty and `A = B` is a tight triple. -/
theorem isTightTriple_of_eq_left {A B C : Set E} (hA : A.Nonempty) (h : A = B) :
    IsTightTriple A B C := by
  subst h
  obtain ⟨a, ha⟩ := hA
  rw [isTightTriple_iff]
  exact ⟨a, ⟨subset_convexHull ℝ _ (Set.mem_union_left _ ha),
    subset_convexHull ℝ _ (Set.mem_union_left _ ha)⟩,
    subset_convexHull ℝ _ (Set.mem_union_left _ ha)⟩

/-- Any triple `(A, B, C)` with `A` nonempty and `A = C` is a tight triple. -/
theorem isTightTriple_of_eq_mid {A B C : Set E} (hA : A.Nonempty) (h : A = C) :
    IsTightTriple A B C := by
  subst h
  obtain ⟨a, ha⟩ := hA
  rw [isTightTriple_iff]
  exact ⟨a, ⟨subset_convexHull ℝ _ (Set.mem_union_left _ ha),
    subset_convexHull ℝ _ (Set.mem_union_left _ ha)⟩,
    subset_convexHull ℝ _ (Set.mem_union_right _ ha)⟩

/-- Any triple `(A, B, C)` with `B` nonempty and `B = C` is a tight triple. -/
theorem isTightTriple_of_eq_right {A B C : Set E} (hB : B.Nonempty) (h : B = C) :
    IsTightTriple A B C := by
  subst h
  obtain ⟨b, hb⟩ := hB
  rw [isTightTriple_iff]
  exact ⟨b, ⟨subset_convexHull ℝ _ (Set.mem_union_right _ hb),
    subset_convexHull ℝ _ (Set.mem_union_right _ hb)⟩,
    subset_convexHull ℝ _ (Set.mem_union_left _ hb)⟩

/-- Three sets form a tight triple if and only if their convex hulls form a tight triple. -/
theorem isTightTriple_convexHull_iff (A B C : Set E) :
    IsTightTriple (convexHull ℝ A) (convexHull ℝ B) (convexHull ℝ C) ↔ IsTightTriple A B C := by
  have hcomb : ∀ X Y : Set E,
      convexHull ℝ (convexHull ℝ X ∪ convexHull ℝ Y) = convexHull ℝ (X ∪ Y) := by
    intro X Y
    rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right]
  rw [isTightTriple_iff, isTightTriple_iff, hcomb A B, hcomb A C, hcomb B C]

private lemma mem_segment_of_mem_Icc_param (p₀ v : E) {t₁ t₂ t₃ : ℝ}
    (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    (t₂ • v +ᵥ p₀) ∈ segment ℝ (t₁ • v +ᵥ p₀) (t₃ • v +ᵥ p₀) := by
  let g : ℝ →ᵃ[ℝ] E :=
    { toFun := fun t ↦ t • v +ᵥ p₀
      linear := LinearMap.id.smulRight v
      map_vadd' := fun p t ↦ by
        simp only [vadd_eq_add, LinearMap.smulRight_apply, LinearMap.id_apply, add_smul]
        abel }
  have ht : t₂ ∈ segment ℝ t₁ t₃ := by
    rw [segment_eq_Icc (h12.trans h23)]
    exact ⟨h12, h23⟩
  have hmem : g t₂ ∈ g '' segment ℝ t₁ t₃ := ⟨t₂, ht, rfl⟩
  rw [image_segment ℝ g t₁ t₃] at hmem
  exact hmem

/-- If three sets `A, B, C` admit a `1`-transversal, then they form a tight triple. -/
theorem isTightTriple_of_hasTransversal {A B C : Set E}
    (h : AffineSubspace.HasTransversal ℝ 1 ({A, B, C} : Set (Set E))) :
    IsTightTriple A B C := by
  rw [AffineSubspace.hasTransversal_iff] at h
  obtain ⟨L, hL⟩ := h
  rw [isTransversal_one_iff_isAffineLine] at hL
  obtain ⟨hL_line, hcov⟩ := hL
  obtain ⟨a, haA, haL⟩ := hcov A (by simp)
  obtain ⟨b, hbB, hbL⟩ := hcov B (by simp)
  obtain ⟨c, hcC, hcL⟩ := hcov C (by simp)
  obtain ⟨p₀, v, -, hL_eq⟩ := hL_line.exists_point_dir
  have haR : a ∈ Set.range (fun t : ℝ ↦ (t • v) +ᵥ p₀) := by rwa [← hL_eq]
  have hbR : b ∈ Set.range (fun t : ℝ ↦ (t • v) +ᵥ p₀) := by rwa [← hL_eq]
  have hcR : c ∈ Set.range (fun t : ℝ ↦ (t • v) +ᵥ p₀) := by rwa [← hL_eq]
  obtain ⟨ta, rfl⟩ := haR
  obtain ⟨tb, rfl⟩ := hbR
  obtain ⟨tc, rfl⟩ := hcR
  rw [isTightTriple_iff]
  rcases le_total ta tb with hab | hba
  · rcases le_total tb tc with hbc | hcb
    · refine ⟨(tb • v) +ᵥ p₀, ⟨?_, ?_⟩, ?_⟩
      · exact subset_convexHull ℝ _ (Set.mem_union_right A hbB)
      · exact convexHull_mono (Set.pair_subset (Set.mem_union_left C haA)
          (Set.mem_union_right A hcC)) (by
            rw [convexHull_pair]
            exact mem_segment_of_mem_Icc_param p₀ v hab hbc)
      · exact subset_convexHull ℝ _ (Set.mem_union_left C hbB)
    · rcases le_total ta tc with hac | hca
      · refine ⟨(tc • v) +ᵥ p₀, ⟨?_, ?_⟩, ?_⟩
        · exact convexHull_mono (Set.pair_subset (Set.mem_union_left B haA)
            (Set.mem_union_right A hbB)) (by
              rw [convexHull_pair]
              exact mem_segment_of_mem_Icc_param p₀ v hac hcb)
        · exact subset_convexHull ℝ _ (Set.mem_union_right A hcC)
        · exact subset_convexHull ℝ _ (Set.mem_union_right B hcC)
      · refine ⟨(ta • v) +ᵥ p₀, ⟨?_, ?_⟩, ?_⟩
        · exact subset_convexHull ℝ _ (Set.mem_union_left B haA)
        · exact subset_convexHull ℝ _ (Set.mem_union_left C haA)
        · exact convexHull_mono (Set.pair_subset (Set.mem_union_right B hcC)
            (Set.mem_union_left C hbB)) (by
              rw [convexHull_pair]
              exact mem_segment_of_mem_Icc_param p₀ v hca hab)
  · rcases le_total ta tc with hac | hca
    · refine ⟨(ta • v) +ᵥ p₀, ⟨?_, ?_⟩, ?_⟩
      · exact subset_convexHull ℝ _ (Set.mem_union_left B haA)
      · exact subset_convexHull ℝ _ (Set.mem_union_left C haA)
      · exact convexHull_mono (Set.pair_subset (Set.mem_union_left C hbB)
          (Set.mem_union_right B hcC)) (by
            rw [convexHull_pair]
            exact mem_segment_of_mem_Icc_param p₀ v hba hac)
    · rcases le_total tb tc with hbc | hcb
      · refine ⟨(tc • v) +ᵥ p₀, ⟨?_, ?_⟩, ?_⟩
        · exact convexHull_mono (Set.pair_subset (Set.mem_union_right A hbB)
            (Set.mem_union_left B haA)) (by
              rw [convexHull_pair]
              exact mem_segment_of_mem_Icc_param p₀ v hbc hca)
        · exact subset_convexHull ℝ _ (Set.mem_union_right A hcC)
        · exact subset_convexHull ℝ _ (Set.mem_union_right B hcC)
      · refine ⟨(tb • v) +ᵥ p₀, ⟨?_, ?_⟩, ?_⟩
        · exact subset_convexHull ℝ _ (Set.mem_union_right A hbB)
        · exact convexHull_mono (Set.pair_subset (Set.mem_union_right A hcC)
            (Set.mem_union_left C haA)) (by
              rw [convexHull_pair]
              exact mem_segment_of_mem_Icc_param p₀ v hcb hba)
        · exact subset_convexHull ℝ _ (Set.mem_union_left C hbB)

/-- If an indexed family `F : ι → Set E` admits a line transversal, then any three members
`F i₁, F i₂, F i₃` form a tight triple. -/
theorem isTightTriple_of_hasLineTransversal {ι : Type*} {F : ι → Set E}
    (h : HasLineTransversal F) (i₁ i₂ i₃ : ι) :
    IsTightTriple (F i₁) (F i₂) (F i₃) := by
  rw [hasLineTransversal_iff] at h
  obtain ⟨L, hLdim, hcov⟩ := h
  refine isTightTriple_of_hasTransversal
    (AffineSubspace.hasTransversal_iff.mpr ⟨L, isTransversal_one_iff_isAffineLine.mpr
      ⟨isAffineLine_iff_finrank.mpr hLdim, ?_⟩⟩)
  rintro S (rfl | rfl | rfl)
  · exact hcov i₁
  · exact hcov i₂
  · exact hcov i₃

end FamilyPredicates

/-! ### 3. Affine invariance -/

section AffineInvariance

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

private lemma image_inter_affineLine_map_nonempty (e : E₁ ≃ᵃ[ℝ] E₂) (S : Set E₁)
    (L : AffineSubspace ℝ E₁) :
    ((e '' S) ∩ (L.map (e : E₁ →ᵃ[ℝ] E₂) : Set E₂)).Nonempty ↔ (S ∩ (L : Set E₁)).Nonempty := by
  rw [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap, ← Set.image_inter e.injective,
    Set.image_nonempty]

private lemma symm_image_image (e : E₁ ≃ᵃ[ℝ] E₂) (S : Set E₁) :
    (e.symm : E₂ → E₁) '' ((e : E₁ → E₂) '' S) = S := by
  ext x
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ by rw [← hy, e.symm_apply_apply]; exact hz,
    fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩

private lemma image_symm_image (e : E₁ ≃ᵃ[ℝ] E₂) (T : Set E₂) :
    (e : E₁ → E₂) '' ((e.symm : E₂ → E₁) '' T) = T := by
  ext y
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hx⟩ ↦ by rw [← hx, e.apply_symm_apply]; exact hz,
    fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

private lemma image_symm_image_family (e : E₁ ≃ᵃ[ℝ] E₂) (F : Set (Set E₁)) :
    (fun T : Set E₂ ↦ (e.symm : E₂ → E₁) '' T) ''
      ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) = F := by
  ext S
  simp only [Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨S₀, hS₀, hS⟩ ↦ by rwa [← hS, symm_image_image],
    fun hS ↦ ⟨S, hS, symm_image_image e S⟩⟩

private lemma hasTransversal_one_image (e : E₁ ≃ᵃ[ℝ] E₂) {G : Set (Set E₁)}
    (hG : AffineSubspace.HasTransversal ℝ 1 G) :
    AffineSubspace.HasTransversal ℝ 1 ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' G) := by
  rw [AffineSubspace.hasTransversal_iff] at hG ⊢
  obtain ⟨L, hL⟩ := hG
  rw [isTransversal_one_iff_isAffineLine] at hL
  obtain ⟨hL_line, hcov⟩ := hL
  refine ⟨L.map (e : E₁ →ᵃ[ℝ] E₂), isTransversal_one_iff_isAffineLine.mpr
    ⟨(isAffineLine_map_iff e L).mpr hL_line, ?_⟩⟩
  rintro T ⟨S, hS, rfl⟩
  exact (image_inter_affineLine_map_nonempty e S L).mpr (hcov S hS)

private lemma hasTransversal_one_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (G : Set (Set E₁)) :
    AffineSubspace.HasTransversal ℝ 1 ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' G) ↔
      AffineSubspace.HasTransversal ℝ 1 G := by
  refine ⟨fun h ↦ ?_, hasTransversal_one_image e⟩
  rw [← image_symm_image_family e G]
  exact hasTransversal_one_image e.symm h

private lemma hasPropertyT_image (e : E₁ ≃ᵃ[ℝ] E₂) {r : ℕ} {F : Set (Set E₁)}
    (hF : HasPropertyT r F) :
    HasPropertyT r ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) := by
  classical
  rw [hasPropertyT_iff] at hF ⊢
  intro G' hG'sub hG'card
  let G : Finset (Set E₁) := G'.image (fun T : Set E₂ ↦ (e.symm : E₂ → E₁) '' T)
  have hGsub : (G : Set (Set E₁)) ⊆ F := by
    intro S hS
    simp only [G, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hS
    obtain ⟨T, hTG', rfl⟩ := hS
    obtain ⟨S₀, hS₀F, rfl⟩ := hG'sub hTG'
    rwa [symm_image_image]
  have hGcard : G.card ≤ r := (Finset.card_image_le).trans hG'card
  have hGtr := hF G hGsub hGcard
  have hGeq : (G' : Set (Set E₂)) =
      (fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' (G : Set (Set E₁)) := by
    ext T
    simp only [G, Finset.coe_image, Set.mem_image, Finset.mem_coe, exists_exists_and_eq_and]
    exact ⟨fun hT ↦ ⟨T, hT, image_symm_image e T⟩,
      fun ⟨T₀, hT₀, hT⟩ ↦ by rwa [← hT, image_symm_image]⟩
  rw [hGeq]
  exact (hasTransversal_one_image_iff e (G : Set (Set E₁))).mpr hGtr

/-- Property $T(r)$ is invariant under affine equivalences. -/
theorem hasPropertyT_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (r : ℕ) (F : Set (Set E₁)) :
    HasPropertyT r ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) ↔ HasPropertyT r F := by
  refine ⟨fun h ↦ ?_, hasPropertyT_image e⟩
  rw [← image_symm_image_family e F]
  exact hasPropertyT_image e.symm h

private lemma isPiercedByLines_image (e : E₁ ≃ᵃ[ℝ] E₂) {k : ℕ} {F : Set (Set E₁)}
    (hF : IsPiercedByLines k F) :
    IsPiercedByLines k ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) := by
  rw [isPiercedByLines_iff] at hF ⊢
  obtain ⟨L, hL, hcov⟩ := hF
  refine ⟨fun i ↦ (L i).map (e : E₁ →ᵃ[ℝ] E₂), fun i ↦ (isAffineLine_map_iff e (L i)).mpr (hL i),
    ?_⟩
  rintro T ⟨S, hS, rfl⟩
  obtain ⟨i, hi⟩ := hcov S hS
  exact ⟨i, (image_inter_affineLine_map_nonempty e S (L i)).mpr hi⟩

/-- Being pierced by `k` lines is invariant under affine equivalences. -/
theorem isPiercedByLines_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (k : ℕ) (F : Set (Set E₁)) :
    IsPiercedByLines k ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) ↔ IsPiercedByLines k F := by
  refine ⟨fun h ↦ ?_, isPiercedByLines_image e⟩
  rw [← image_symm_image_family e F]
  exact isPiercedByLines_image e.symm h

private lemma isPiercedByLinesThrough_image (e : E₁ ≃ᵃ[ℝ] E₂) {k : ℕ} {q : E₁}
    {F : Set (Set E₁)} (hF : IsPiercedByLinesThrough k q F) :
    IsPiercedByLinesThrough k (e q) ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) := by
  rw [isPiercedByLinesThrough_iff] at hF ⊢
  obtain ⟨L, hL, ⟨i₀, hq⟩, hcov⟩ := hF
  refine ⟨fun i ↦ (L i).map (e : E₁ →ᵃ[ℝ] E₂), fun i ↦ (isAffineLine_map_iff e (L i)).mpr (hL i),
    ⟨i₀, AffineSubspace.mem_map_of_mem _ hq⟩, ?_⟩
  rintro T ⟨S, hS, rfl⟩
  obtain ⟨i, hi⟩ := hcov S hS
  exact ⟨i, (image_inter_affineLine_map_nonempty e S (L i)).mpr hi⟩

/-- Being pierced by `k` lines with one line passing through a given point is invariant under affine
equivalences. -/
theorem isPiercedByLinesThrough_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (k : ℕ) (q : E₁)
    (F : Set (Set E₁)) :
    IsPiercedByLinesThrough k (e q) ((fun S : Set E₁ ↦ (e : E₁ → E₂) '' S) '' F) ↔
      IsPiercedByLinesThrough k q F := by
  refine ⟨fun h ↦ ?_, isPiercedByLinesThrough_image e⟩
  have hq : q = e.symm (e q) := (e.symm_apply_apply q).symm
  rw [← image_symm_image_family e F, hq]
  exact isPiercedByLinesThrough_image e.symm h

/-- Forming a tight triple is invariant under affine equivalences. -/
theorem isTightTriple_image_iff (e : E₁ ≃ᵃ[ℝ] E₂) (A B C : Set E₁) :
    IsTightTriple ((e : E₁ → E₂) '' A) ((e : E₁ → E₂) '' B) ((e : E₁ → E₂) '' C) ↔
      IsTightTriple A B C := by
  rw [isTightTriple_iff, isTightTriple_iff]
  have hconv : ∀ X Y : Set E₁,
      convexHull ℝ ((e : E₁ → E₂) '' X ∪ (e : E₁ → E₂) '' Y) =
        (e : E₁ → E₂) '' convexHull ℝ (X ∪ Y) := by
    intro X Y
    rw [← Set.image_union, ← AffineEquiv.coe_toAffineMap e, (e : E₁ →ᵃ[ℝ] E₂).image_convexHull]
  rw [hconv A B, hconv A C, hconv B C, ← Set.image_inter e.injective,
    ← Set.image_inter e.injective, Set.image_nonempty]

end AffineInvariance

/-! ### 4. Planar connected-set and compactness reduction theorems -/

section ConnectedAndCompactness

/-- If `S` is a connected set in `ℝ²` and an affine line `L` intersects `convexHull ℝ S`, then
`L` intersects `S`. -/
theorem nonempty_inter_of_nonempty_inter_convexHull
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsConnected S)
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hL : IsAffineLine L)
    (h : (convexHull ℝ S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    (S ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  obtain ⟨u, _, c, hL_eq⟩ := hL.exists_inner_eq
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  let φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ u
  have hφ_cont : Continuous φ := φ.continuous
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {z | φ z < c}
  let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {z | c < φ z}
  have hU₁ : IsOpen U₁ := isOpen_Iio.preimage hφ_cont
  have hU₂ : IsOpen U₂ := isOpen_Ioi.preimage hφ_cont
  have hsub : S ⊆ U₁ ∪ U₂ := by
    intro z hz
    have hzL : z ∉ (L : Set (EuclideanSpace ℝ (Fin 2))) := fun hzL ↦ by
      have hmem : z ∈ S ∩ (L : Set (EuclideanSpace ℝ (Fin 2))) := ⟨hz, hzL⟩
      rw [hdisj] at hmem
      exact hmem
    rw [hL_eq, Set.mem_ofPred_eq] at hzL
    rcases lt_or_gt_of_ne hzL with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr hgt
  have hU₁_conv : Convex ℝ U₁ := convex_halfSpace_lt φ.toLinearMap.isLinear c
  have hU₂_conv : Convex ℝ U₂ := convex_halfSpace_gt φ.toLinearMap.isLinear c
  have hdisjU : S ∩ (U₁ ∩ U₂) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, U₁, U₂,
      Set.mem_ofPred_eq]
    intro _ h1 h2
    linarith
  obtain ⟨z₀, hz₀⟩ := hS.nonempty
  obtain ⟨x, hxS, hxL⟩ := h
  rw [hL_eq, Set.mem_ofPred_eq] at hxL
  rcases hsub hz₀ with hz₀1 | hz₀2
  · have hS_sub : S ⊆ U₁ := by
      intro z hz
      rcases hsub hz with hz1 | hz2
      · exact hz1
      · exfalso
        have hne := hS.isPreconnected U₁ U₂ hU₁ hU₂ hsub ⟨z₀, hz₀, hz₀1⟩ ⟨z, hz, hz2⟩
        rw [hdisjU] at hne
        exact Set.not_nonempty_empty hne
    have hxc : x ∈ U₁ := convexHull_min hS_sub hU₁_conv hxS
    change φ x < c at hxc
    have hxφ : φ x = c := hxL
    linarith
  · have hS_sub : S ⊆ U₂ := by
      intro z hz
      rcases hsub hz with hz1 | hz2
      · exfalso
        have hne := hS.isPreconnected U₁ U₂ hU₁ hU₂ hsub ⟨z, hz, hz1⟩ ⟨z₀, hz₀, hz₀2⟩
        rw [hdisjU] at hne
        exact Set.not_nonempty_empty hne
      · exact hz2
    have hxc : x ∈ U₂ := convexHull_min hS_sub hU₂_conv hxS
    change c < φ x at hxc
    have hxφ : φ x = c := hxL
    linarith

private lemma inner_euclideanFinTwo_eq (u z : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u z = u 0 * z 0 + u 1 * z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private def hitSet (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {v | ∃ z ∈ S, v.val 0 * z 0 + v.val 1 * z 1 + v.val 2 = 0}

private def pierceSet (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (Fin k → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {w | ∃ i : Fin k, w i ∈ hitSet S}

private lemma isClosed_hitSet {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) :
    IsClosed (hitSet S) := by
  let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ p.1.val 0 * p.2 0 + p.1.val 1 * p.2 1 + p.1.val 2
  have hφ_cont : Continuous φ := by
    have hv : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        EuclideanSpace ℝ (Fin 2) ↦ p.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have h0 : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        EuclideanSpace ℝ (Fin 2) ↦ p.1.val 0) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp hv
    have h1 : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        EuclideanSpace ℝ (Fin 2) ↦ p.1.val 1) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp hv
    have h2 : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        EuclideanSpace ℝ (Fin 2) ↦ p.1.val 2) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).comp hv
    have hz0 : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd
    have hz1 : Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_snd
    exact ((h0.mul hz0).add (h1.mul hz1)).add h2
  have hZ : IsClosed (φ ⁻¹' ({0} : Set ℝ)) := isClosed_singleton.preimage hφ_cont
  have hcomp : IsCompact ((Set.univ ×ˢ S) ∩ (φ ⁻¹' ({0} : Set ℝ))) :=
    (isCompact_univ.prod hS).inter_right hZ
  have himg : hitSet S = Prod.fst '' ((Set.univ ×ˢ S) ∩ (φ ⁻¹' ({0} : Set ℝ))) := by
    ext v
    simp only [hitSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff, Prod.exists]
    constructor
    · rintro ⟨z, hzS, hz0⟩
      exact ⟨v, z, ⟨hzS, hz0⟩, rfl⟩
    · rintro ⟨v', z, ⟨hzS, hz0⟩, rfl⟩
      exact ⟨z, hzS, hz0⟩
  rw [himg]
  exact (hcomp.image continuous_fst).isClosed

private lemma isClosed_pierceSet (k : ℕ) {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) :
    IsClosed (pierceSet k S) := by
  have hEq : pierceSet k S = ⋃ i : Fin k, (fun w : Fin k → _ ↦ w i) ⁻¹' hitSet S := by
    ext w
    simp [pierceSet]
  rw [hEq]
  exact isClosed_iUnion_of_finite fun i ↦ (isClosed_hitSet hS).preimage (continuous_apply i)

private lemma spherePoint_of_isAffineLine {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : IsAffineLine L) :
    ∃ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ L ↔ v.val 0 * z 0 + v.val 1 * z 1 + v.val 2 = 0 := by
  obtain ⟨u, hu, c, hL_eq⟩ := hL.exists_inner_eq
  let v₀ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![u 0, u 1, -c]
  have hv₀_ne : v₀ ≠ 0 := by
    intro hv₀
    have hu0 : u 0 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hv₀
      simpa [v₀] using this
    have hu1 : u 1 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hv₀
      simpa [v₀] using this
    apply hu
    ext i
    fin_cases i
    · simpa using hu0
    · simpa using hu1
  have hv₀_norm : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀_ne
  let v : EuclideanSpace ℝ (Fin 3) := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv₀_norm]
  refine ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩, fun z ↦ ?_⟩
  have hzL : z ∈ L ↔ inner ℝ u z = c := by
    rw [← SetLike.mem_coe, hL_eq, Set.mem_ofPred_eq]
  rw [hzL, inner_euclideanFinTwo_eq]
  have hlin : v 0 * z 0 + v 1 * z 1 + v 2 = ‖v₀‖⁻¹ * (u 0 * z 0 + u 1 * z 1 - c) := by
    have hv0 : v 0 = ‖v₀‖⁻¹ * u 0 := by simp [v, v₀, PiLp.smul_apply, smul_eq_mul]
    have hv1 : v 1 = ‖v₀‖⁻¹ * u 1 := by simp [v, v₀, PiLp.smul_apply, smul_eq_mul]
    have hv2 : v 2 = ‖v₀‖⁻¹ * (-c) := by simp [v, v₀, PiLp.smul_apply, smul_eq_mul]
    rw [hv0, hv1, hv2]
    ring
  rw [hlin, mul_eq_zero, inv_eq_zero]
  simp [hv₀_norm, sub_eq_zero]

private lemma affineLine_of_spherePoint
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      IsAffineLine L ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), v.val 0 * z 0 + v.val 1 * z 1 + v.val 2 = 0 → z ∈ L) := by
  by_cases hdir : v.val 0 ≠ 0 ∨ v.val 1 ≠ 0
  · let u : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v.val 0, v.val 1]
    have hu : u ≠ 0 := by
      intro hu0
      rcases hdir with h0 | h1
      · apply h0
        have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hu0
        simpa [u] using this
      · apply h1
        have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hu0
        simpa [u] using this
    obtain ⟨L, hL, hL_eq⟩ := isAffineLine_setOf_inner_eq hu (-v.val 2)
    refine ⟨L, hL, fun z hz ↦ ?_⟩
    rw [← SetLike.mem_coe, hL_eq, Set.mem_ofPred_eq, inner_euclideanFinTwo_eq]
    have hu0 : u 0 = v.val 0 := by simp [u]
    have hu1 : u 1 = v.val 1 := by simp [u]
    rw [hu0, hu1]
    linarith
  · push Not at hdir
    have hv_sq : v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2 = 1 := by
      have hsum : ∑ i : Fin 3, v.val i ^ 2 = 1 ^ 2 := by
        let x : EuclideanSpace ℝ (Fin 3) := v.val
        have hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := v.property
        rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred_eq] at hx
        exact hx
      rw [Fin.sum_univ_three] at hsum
      linarith
    have hv2_ne : v.val 2 ≠ 0 := by
      rw [hdir.1, hdir.2] at hv_sq
      intro hv2
      rw [hv2] at hv_sq
      norm_num at hv_sq
    let u₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    have hu₀ : u₀ ≠ 0 := by
      intro h0
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
      simp [u₀] at this
    obtain ⟨L, hL, -⟩ := isAffineLine_setOf_inner_eq hu₀ 0
    refine ⟨L, hL, fun z hz ↦ ?_⟩
    exfalso
    rw [hdir.1, hdir.2] at hz
    apply hv2_ne
    linarith

/-- Compactness reduction for planar line piercing: if every member of `F` is compact and every
finite subfamily `G ⊆ F` can be pierced by `k` affine lines, then all of `F` is pierced by `k`
affine lines. -/
theorem isPiercedByLines_of_forall_finset {k : ℕ}
    {F : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    (hF : ∀ S ∈ F, IsCompact S)
    (hfin : ∀ G : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ F →
        IsPiercedByLines k (G : Set (Set (EuclideanSpace ℝ (Fin 2))))) :
    IsPiercedByLines k F := by
  classical
  have hclosed : ∀ S : F, IsClosed (pierceSet k S.val) :=
      fun S ↦ isClosed_pierceSet k (hF S.val S.property)
  have hfip : ∀ u : Finset F, (⋂ S ∈ u, pierceSet k S.val).Nonempty := by
    intro u
    let G : Finset (Set (EuclideanSpace ℝ (Fin 2))) := u.image Subtype.val
    have hGsub : (G : Set (Set (EuclideanSpace ℝ (Fin 2)))) ⊆ F := by
      intro S hS
      simp only [G, Finset.coe_image, Set.mem_image, Finset.mem_coe, Subtype.exists] at hS
      obtain ⟨T, hTF, -, rfl⟩ := hS
      exact hTF
    have hGpierce := hfin G hGsub
    rw [isPiercedByLines_iff] at hGpierce
    obtain ⟨L, hL, hcov⟩ := hGpierce
    choose w hw using fun i : Fin k ↦ spherePoint_of_isAffineLine (hL i)
    refine ⟨w, Set.mem_iInter₂.mpr fun S hSu ↦ ?_⟩
    have hSG : S.val ∈ G := Finset.mem_image_of_mem Subtype.val hSu
    obtain ⟨i, z, hzS, hzL⟩ := hcov S.val (Finset.mem_coe.mpr hSG)
    refine ⟨i, z, hzS, (hw i z).mp hzL⟩
  obtain ⟨w, hw⟩ := CompactSpace.iInter_nonempty hclosed hfip
  choose L hL hL_hit using fun i : Fin k ↦ affineLine_of_spherePoint (w i)
  rw [isPiercedByLines_iff]
  refine ⟨L, hL, fun S hSF ↦ ?_⟩
  have hwS : w ∈ pierceSet k S := Set.mem_iInter.mp hw ⟨S, hSF⟩
  obtain ⟨i, z, hzS, hzw⟩ := hwS
  exact ⟨i, z, hzS, hL_hit i z hzw⟩

end ConnectedAndCompactness

/-! ### 5. Separating tight triples from line transversals in `ℝ²` -/

section Witness

private lemma isCompact_segment_euclidean {p q : EuclideanSpace ℝ (Fin 2)} :
    IsCompact (segment ℝ p q) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

private lemma zero_mem_convexHull_pair_of_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y : E} {X Y : Set E} (hx : x ∈ X) (hy : y ∈ Y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hzero : a • x + b • y = 0) :
    (0 : E) ∈ convexHull ℝ (X ∪ Y) := by
  have hmem : (0 : E) ∈ segment ℝ x y := by
    rw [segment_eq_image']
    refine ⟨b, ⟨hb, by linarith⟩, ?_⟩
    calc
      x + b • (y - x) = (1 - b) • x + b • y := by rw [sub_smul, one_smul, smul_sub]; abel
      _ = a • x + b • y := by rw [show 1 - b = a by linarith]
      _ = 0 := hzero
  rw [← convexHull_pair] at hmem
  exact convexHull_mono (Set.pair_subset (Set.mem_union_left Y hx) (Set.mem_union_right X hy)) hmem

private lemma not_hasTransversal_segment_triple :
    ¬ AffineSubspace.HasTransversal ℝ 1
      ({segment ℝ (!₂[-1 / 2, 1] : EuclideanSpace ℝ (Fin 2)) !₂[1 / 2, 1],
        segment ℝ !₂[-1, -2] !₂[-1, 0],
        segment ℝ !₂[1, -2] !₂[1, 0]} : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro h
  rw [AffineSubspace.hasTransversal_iff] at h
  obtain ⟨L, hL⟩ := h
  rw [isTransversal_one_iff_isAffineLine] at hL
  obtain ⟨hL_line, hcov⟩ := hL
  obtain ⟨a, haA, haL⟩ := hcov (segment ℝ !₂[-1 / 2, 1] !₂[1 / 2, 1]) (by simp)
  obtain ⟨b, hbB, hbL⟩ := hcov (segment ℝ !₂[-1, -2] !₂[-1, 0]) (by simp)
  obtain ⟨c, hcC, hcL⟩ := hcov (segment ℝ !₂[1, -2] !₂[1, 0]) (by simp)
  obtain ⟨u, hu0, d, hL_eq⟩ := hL_line.exists_inner_eq
  have ha_eq : u 0 * a 0 + u 1 * a 1 = d := by
    have : a ∈ (L : Set (EuclideanSpace ℝ (Fin 2))) := haL
    rw [hL_eq, Set.mem_ofPred_eq, inner_euclideanFinTwo_eq] at this
    exact this
  have hb_eq : u 0 * b 0 + u 1 * b 1 = d := by
    have : b ∈ (L : Set (EuclideanSpace ℝ (Fin 2))) := hbL
    rw [hL_eq, Set.mem_ofPred_eq, inner_euclideanFinTwo_eq] at this
    exact this
  have hc_eq : u 0 * c 0 + u 1 * c 1 = d := by
    have : c ∈ (L : Set (EuclideanSpace ℝ (Fin 2))) := hcL
    rw [hL_eq, Set.mem_ofPred_eq, inner_euclideanFinTwo_eq] at this
    exact this
  rw [segment_eq_image'] at haA hbB hcC
  obtain ⟨ta, ⟨hta0, hta1⟩, ha_eq_seg⟩ := haA
  obtain ⟨tb, ⟨htb0, htb1⟩, hb_eq_seg⟩ := hbB
  obtain ⟨tc, ⟨htc0, htc1⟩, hc_eq_seg⟩ := hcC
  have ha0_bd : (-1 / 2 : ℝ) ≤ a 0 ∧ a 0 ≤ 1 / 2 := by
    rw [← ha_eq_seg]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    constructor <;> nlinarith
  have ha1_eq : a 1 = 1 := by
    rw [← ha_eq_seg]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hb0_eq : b 0 = -1 := by
    rw [← hb_eq_seg]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    ring
  have hb1_le : b 1 ≤ 0 := by
    rw [← hb_eq_seg]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  have hc0_eq : c 0 = 1 := by
    rw [← hc_eq_seg]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    ring
  have hc1_le : c 1 ≤ 0 := by
    rw [← hc_eq_seg]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith
  rw [ha1_eq] at ha_eq
  rw [hb0_eq] at hb_eq
  rw [hc0_eq] at hc_eq
  rcases lt_trichotomy (u 1) 0 with hu1_neg | hu1_zero | hu1_pos
  · have hbu : 0 ≤ d + u 0 := by nlinarith
    have hcu : 0 ≤ d - u 0 := by nlinarith
    rcases le_total 0 (u 0) with hu0_nn | hu0_np
    · nlinarith [ha0_bd.1, ha0_bd.2]
    · nlinarith [ha0_bd.1, ha0_bd.2]
  · have hu0_zero : u 0 = 0 := by nlinarith
    apply hu0
    ext i
    fin_cases i
    · exact hu0_zero
    · exact hu1_zero
  · have hbu : d + u 0 ≤ 0 := by nlinarith
    have hcu : d - u 0 ≤ 0 := by nlinarith
    rcases le_total 0 (u 0) with hu0_nn | hu0_np
    · nlinarith [ha0_bd.1, ha0_bd.2]
    · nlinarith [ha0_bd.1, ha0_bd.2]

/-- Tightness does not imply existence of a `1`-transversal, even for three compact connected
subsets of `ℝ²` (witnessed by three closed line segments). -/
theorem exists_isTightTriple_not_hasTransversal :
    ∃ A B C : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact A ∧ IsConnected A ∧
      IsCompact B ∧ IsConnected B ∧
      IsCompact C ∧ IsConnected C ∧
      IsTightTriple A B C ∧
      ¬ AffineSubspace.HasTransversal ℝ 1 ({A, B, C} : Set (Set (EuclideanSpace ℝ (Fin 2)))) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ !₂[-1 / 2, 1] !₂[1 / 2, 1]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ !₂[-1, -2] !₂[-1, 0]
  let C : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ !₂[1, -2] !₂[1, 0]
  refine ⟨A, B, C, isCompact_segment_euclidean,
    (convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩,
    isCompact_segment_euclidean,
    (convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩,
    isCompact_segment_euclidean,
    (convex_segment _ _).isConnected ⟨_, left_mem_segment _ _ _⟩, ?_, ?_⟩
  · rw [isTightTriple_iff]
    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · refine zero_mem_convexHull_pair_of_comb (right_mem_segment ℝ !₂[-1 / 2, 1] !₂[1 / 2, 1])
        (left_mem_segment ℝ !₂[-1, -2] !₂[-1, 0]) (a := 2 / 3) (b := 1 / 3)
        (by norm_num) (by norm_num) (by norm_num) ?_
      ext i
      fin_cases i <;> simp <;> norm_num
    · refine zero_mem_convexHull_pair_of_comb (left_mem_segment ℝ !₂[-1 / 2, 1] !₂[1 / 2, 1])
        (left_mem_segment ℝ !₂[1, -2] !₂[1, 0]) (a := 2 / 3) (b := 1 / 3)
        (by norm_num) (by norm_num) (by norm_num) ?_
      ext i
      fin_cases i <;> simp <;> norm_num
    · refine zero_mem_convexHull_pair_of_comb (right_mem_segment ℝ !₂[-1, -2] !₂[-1, 0])
        (right_mem_segment ℝ !₂[1, -2] !₂[1, 0]) (a := 1 / 2) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) ?_
      ext i
      fin_cases i <;> simp
  · exact not_hasTransversal_segment_triple

end Witness

end Convex
