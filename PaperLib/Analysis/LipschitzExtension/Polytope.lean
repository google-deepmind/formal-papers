module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.Polyhedron.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Simplex
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Convex Polytopes, Bounded Polyhedra, and Closed Simplices

Foundational convex-geometric API in finite-dimensional real inner product spaces for polytopes,
bounded polyhedra, compact polyhedral sets, and closed simplices:

1. **Polytopes, bounded polyhedra, and compact polyhedral sets**:
   `IsPolytope`, `IsBoundedPolyhedron`, `IsCompactPolyhedral`, compactness, closedness, convexity,
   Minkowski sums, intersections, Carathéodory decomposition into closed simplices, Minkowski–Weyl
   equivalence `IsBoundedPolyhedron ↔ IsPolytope`, and the finite-union equivalence between
   `IsPolytope` and `IsBoundedPolyhedron`.
2. **Closed simplices, simplex faces, and full-dimensional simplices**:
   `IsClosedSimplex`, `IsSimplexFace`, `IsFullDimSimplex`, and the vertex-cardinality
   characterization `s.card = Module.finrank ℝ E + 1`.

## Main declarations

- `EuclideanGeometry.IsPolytope`, `EuclideanGeometry.IsBoundedPolyhedron`,
  `EuclideanGeometry.IsCompactPolyhedral`
- `EuclideanGeometry.IsClosedSimplex`, `EuclideanGeometry.IsSimplexFace`,
  `EuclideanGeometry.IsFullDimSimplex`
- `EuclideanGeometry.IsPolytope.exists_finset_isClosedSimplex_union`
- `EuclideanGeometry.isBoundedPolyhedron_iff_isPolytope`
- `EuclideanGeometry.isCompactPolyhedral_iff_exists_boundedPolyhedra`
- `EuclideanGeometry.isFullDimSimplex_iff_card`
-/

@[expose] public section

open Set Finset Filter Topology
open scoped Pointwise InnerProductSpace

namespace EuclideanGeometry

/-! ### Polytopes, bounded polyhedra, and compact polyhedral sets -/

section PolytopesAndPolyhedra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `P` of `E` is a **convex polytope** if it is the convex hull of a finite set of
points in `E`. -/
def IsPolytope (P : Set E) : Prop :=
  ∃ s : Finset E, P = convexHull ℝ (s : Set E)

theorem isPolytope_def (P : Set E) :
    IsPolytope P = ∃ s : Finset E, P = convexHull ℝ (s : Set E) := rfl

@[simp, grind =]
theorem isPolytope_iff {P : Set E} :
    IsPolytope P ↔ ∃ s : Finset E, P = convexHull ℝ (s : Set E) := Iff.rfl

/-- A subset `P` of `E` is a **bounded polyhedron** if it is metrically bounded and equals a finite
intersection of closed affine half-spaces `{x | ⟪h.1, x⟫_ℝ ≤ h.2}`. -/
def IsBoundedPolyhedron (P : Set E) : Prop :=
  Bornology.IsBounded P ∧ ∃ ℋ : Finset (E × ℝ), P = ⋂ h ∈ ℋ, {x : E | ⟪h.1, x⟫_ℝ ≤ h.2}

theorem isBoundedPolyhedron_def (P : Set E) :
    IsBoundedPolyhedron P =
      (Bornology.IsBounded P ∧ ∃ ℋ : Finset (E × ℝ), P = ⋂ h ∈ ℋ, {x : E | ⟪h.1, x⟫_ℝ ≤ h.2}) :=
  rfl

@[simp, grind =]
theorem isBoundedPolyhedron_iff {P : Set E} :
    IsBoundedPolyhedron P ↔
      Bornology.IsBounded P ∧ ∃ ℋ : Finset (E × ℝ), P = ⋂ h ∈ ℋ, {x : E | ⟪h.1, x⟫_ℝ ≤ h.2} :=
  Iff.rfl

/-- A subset `T` of `E` is a **compact polyhedral set** if it is a finite union of convex
polytopes in `E`. -/
def IsCompactPolyhedral (T : Set E) : Prop :=
  ∃ 𝔓 : Finset (Set E), (∀ P ∈ 𝔓, IsPolytope P) ∧ T = ⋃ P ∈ 𝔓, P

theorem isCompactPolyhedral_def (T : Set E) :
    IsCompactPolyhedral T = ∃ 𝔓 : Finset (Set E), (∀ P ∈ 𝔓, IsPolytope P) ∧ T = ⋃ P ∈ 𝔓, P := rfl

@[simp, grind =]
theorem isCompactPolyhedral_iff {T : Set E} :
    IsCompactPolyhedral T ↔ ∃ 𝔓 : Finset (Set E), (∀ P ∈ 𝔓, IsPolytope P) ∧ T = ⋃ P ∈ 𝔓, P :=
  Iff.rfl

/-- The empty set is a convex polytope. -/
theorem isPolytope_empty : IsPolytope (∅ : Set E) := ⟨∅, by simp⟩

/-- Every singleton `{x}` is a convex polytope. -/
theorem isPolytope_singleton (x : E) : IsPolytope ({x} : Set E) := ⟨{x}, by simp⟩

/-- Every closed segment `segment ℝ x y` is a convex polytope. -/
theorem isPolytope_segment (x y : E) : IsPolytope (segment ℝ x y) := by
  classical
  exact ⟨{x, y}, by rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]⟩

/-- The convex hull of any `Finset` in `E` is a convex polytope. -/
theorem isPolytope_convexHull_finset (s : Finset E) : IsPolytope (convexHull ℝ (s : Set E)) :=
  ⟨s, rfl⟩

/-- Every convex polytope is convex. -/
theorem IsPolytope.convex {P : Set E} (hP : IsPolytope P) : Convex ℝ P := by
  obtain ⟨s, rfl⟩ := hP
  exact convex_convexHull ℝ _

/-- Every convex polytope is compact. -/
theorem IsPolytope.isCompact {P : Set E} (hP : IsPolytope P) : IsCompact P := by
  obtain ⟨s, rfl⟩ := hP
  exact s.finite_toSet.isCompact_convexHull ℝ

/-- Every convex polytope is closed. -/
theorem IsPolytope.isClosed {P : Set E} (hP : IsPolytope P) : IsClosed P :=
  hP.isCompact.isClosed

/-- Every convex polytope is metrically bounded. -/
theorem IsPolytope.isBounded {P : Set E} (hP : IsPolytope P) : Bornology.IsBounded P :=
  hP.isCompact.isBounded

/-- The Minkowski sum `P + Q` of two convex polytopes is a convex polytope. -/
theorem IsPolytope.add {P Q : Set E} (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsPolytope (P + Q) := by
  classical
  obtain ⟨s, rfl⟩ := hP
  obtain ⟨t, rfl⟩ := hQ
  exact ⟨s + t, by rw [Finset.coe_add, convexHull_add]⟩

/-- The image of a convex polytope under an affine map into another inner product space is a
convex polytope. -/
theorem IsPolytope.image_affineMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P : Set E} (hP : IsPolytope P) (f : E →ᵃ[ℝ] F) : IsPolytope (f '' P) := by
  classical
  obtain ⟨s, rfl⟩ := hP
  exact ⟨s.image f, by rw [Finset.coe_image, f.image_convexHull]⟩

/-- Every convex polytope is a compact polyhedral set. -/
theorem IsPolytope.isCompactPolyhedral {P : Set E} (hP : IsPolytope P) :
    IsCompactPolyhedral P :=
  ⟨{P}, fun Q hQ ↦ Finset.mem_singleton.mp hQ ▸ hP, by simp⟩

/-- The empty set is a bounded polyhedron. -/
theorem isBoundedPolyhedron_empty : IsBoundedPolyhedron (∅ : Set E) :=
  ⟨Bornology.isBounded_empty, {(0, -1)}, by ext x; simp⟩

/-- Every bounded polyhedron is metrically bounded. -/
theorem IsBoundedPolyhedron.isBounded {P : Set E} (hP : IsBoundedPolyhedron P) :
    Bornology.IsBounded P := hP.1

/-- Every bounded polyhedron is convex. -/
theorem IsBoundedPolyhedron.convex {P : Set E} (hP : IsBoundedPolyhedron P) : Convex ℝ P := by
  obtain ⟨_, ℋ, rfl⟩ := hP
  refine convex_iInter₂ fun h _ ↦ ?_
  exact (convex_Iic h.2).linear_preimage (innerSL ℝ h.1).toLinearMap

/-- Every bounded polyhedron is closed. -/
theorem IsBoundedPolyhedron.isClosed {P : Set E} (hP : IsBoundedPolyhedron P) : IsClosed P := by
  obtain ⟨_, ℋ, rfl⟩ := hP
  exact isClosed_biInter fun h _ ↦ isClosed_le (continuous_const.inner continuous_id)
    continuous_const

/-- The intersection of two bounded polyhedra is a bounded polyhedron. -/
theorem IsBoundedPolyhedron.inter {P Q : Set E} (hP : IsBoundedPolyhedron P)
    (hQ : IsBoundedPolyhedron Q) : IsBoundedPolyhedron (P ∩ Q) := by
  classical
  obtain ⟨hbP, ℋ₁, rfl⟩ := hP
  obtain ⟨_, ℋ₂, rfl⟩ := hQ
  refine ⟨hbP.subset inter_subset_left, ℋ₁ ∪ ℋ₂, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iInter, Finset.mem_union, or_imp, forall_and]

/-- The empty set is a compact polyhedral set. -/
theorem isCompactPolyhedral_empty : IsCompactPolyhedral (∅ : Set E) :=
  ⟨∅, by simp⟩

/-- Every compact polyhedral set is compact. -/
theorem IsCompactPolyhedral.isCompact {T : Set E} (hT : IsCompactPolyhedral T) : IsCompact T := by
  obtain ⟨𝔓, h𝔓, rfl⟩ := hT
  exact 𝔓.finite_toSet.isCompact_biUnion fun P hP ↦ (h𝔓 P hP).isCompact

/-- Every compact polyhedral set is closed. -/
theorem IsCompactPolyhedral.isClosed {T : Set E} (hT : IsCompactPolyhedral T) : IsClosed T :=
  hT.isCompact.isClosed

/-- Every compact polyhedral set is metrically bounded. -/
theorem IsCompactPolyhedral.isBounded {T : Set E} (hT : IsCompactPolyhedral T) :
    Bornology.IsBounded T :=
  hT.isCompact.isBounded

/-- Binary union of compact polyhedral sets is a compact polyhedral set. -/
theorem IsCompactPolyhedral.union {T₁ T₂ : Set E} (h₁ : IsCompactPolyhedral T₁)
    (h₂ : IsCompactPolyhedral T₂) : IsCompactPolyhedral (T₁ ∪ T₂) := by
  classical
  obtain ⟨𝔓₁, h𝔓₁, rfl⟩ := h₁
  obtain ⟨𝔓₂, h𝔓₂, rfl⟩ := h₂
  refine ⟨𝔓₁ ∪ 𝔓₂, fun P hP ↦ ?_, by rw [Finset.set_biUnion_union]⟩
  rcases Finset.mem_union.mp hP with h | h
  · exact h𝔓₁ P h
  · exact h𝔓₂ P h

/-- Finite indexed union of compact polyhedral sets is a compact polyhedral set. -/
theorem IsCompactPolyhedral.biUnion {ι : Type*} (s : Finset ι) {F : ι → Set E}
    (hF : ∀ i ∈ s, IsCompactPolyhedral (F i)) : IsCompactPolyhedral (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hF a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Minkowski sum `T₁ + T₂` of two compact polyhedral sets is a compact polyhedral set. -/
theorem IsCompactPolyhedral.add {T₁ T₂ : Set E} (h₁ : IsCompactPolyhedral T₁)
    (h₂ : IsCompactPolyhedral T₂) : IsCompactPolyhedral (T₁ + T₂) := by
  classical
  obtain ⟨𝔓₁, h𝔓₁, rfl⟩ := h₁
  obtain ⟨𝔓₂, h𝔓₂, rfl⟩ := h₂
  refine ⟨(𝔓₁ ×ˢ 𝔓₂).image fun p ↦ p.1 + p.2, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨P, Q⟩, hpq, rfl⟩ := Finset.mem_image.mp hR
    rw [Finset.mem_product] at hpq
    exact (h𝔓₁ P hpq.1).add (h𝔓₂ Q hpq.2)
  · ext x
    simp only [Set.mem_add, mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    constructor
    · rintro ⟨y, ⟨P, hP, hyP⟩, z, ⟨Q, hQ, hzQ⟩, rfl⟩
      exact ⟨P + Q, ⟨P, Q, ⟨hP, hQ⟩, rfl⟩, y, hyP, z, hzQ, rfl⟩
    · rintro ⟨_, ⟨P, Q, ⟨hP, hQ⟩, rfl⟩, y, hyP, z, hzQ, rfl⟩
      exact ⟨y, ⟨P, hP, hyP⟩, z, ⟨Q, hQ, hzQ⟩, rfl⟩

end PolytopesAndPolyhedra

/-! ### Closed simplices and simplex faces -/

section Simplices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `Δ` of `E` is a **closed simplex** if it is the convex hull of a nonempty affinely
independent finite set of vertices. -/
def IsClosedSimplex (Δ : Set E) : Prop :=
  ∃ s : Finset E, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧ Δ = convexHull ℝ (s : Set E)

theorem isClosedSimplex_def (Δ : Set E) :
    IsClosedSimplex Δ = ∃ s : Finset E,
      s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧ Δ = convexHull ℝ (s : Set E) := rfl

@[simp, grind =]
theorem isClosedSimplex_iff {Δ : Set E} :
    IsClosedSimplex Δ ↔ ∃ s : Finset E,
      s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E) ∧ Δ = convexHull ℝ (s : Set E) := Iff.rfl

/-- `F` is a **face** of a closed simplex `Δ` if `Δ` is the convex hull of an affinely independent
`Finset` `s` and `F` is the convex hull of a subset `t ⊆ s`. -/
def IsSimplexFace (F Δ : Set E) : Prop :=
  ∃ s : Finset E, AffineIndependent ℝ ((↑) : s → E) ∧ Δ = convexHull ℝ (s : Set E) ∧
    ∃ t ⊆ s, F = convexHull ℝ (t : Set E)

theorem isSimplexFace_def (F Δ : Set E) :
    IsSimplexFace F Δ = ∃ s : Finset E, AffineIndependent ℝ ((↑) : s → E) ∧
      Δ = convexHull ℝ (s : Set E) ∧ ∃ t ⊆ s, F = convexHull ℝ (t : Set E) := rfl

@[simp, grind =]
theorem isSimplexFace_iff {F Δ : Set E} :
    IsSimplexFace F Δ ↔ ∃ s : Finset E, AffineIndependent ℝ ((↑) : s → E) ∧
      Δ = convexHull ℝ (s : Set E) ∧ ∃ t ⊆ s, F = convexHull ℝ (t : Set E) := Iff.rfl

/-- A closed simplex `Δ` in `E` is **full-dimensional** if its topological interior in `E` is
nonempty. -/
def IsFullDimSimplex (Δ : Set E) : Prop :=
  IsClosedSimplex Δ ∧ (interior Δ).Nonempty

theorem isFullDimSimplex_def (Δ : Set E) :
    IsFullDimSimplex Δ = (IsClosedSimplex Δ ∧ (interior Δ).Nonempty) := rfl

@[simp, grind =]
theorem isFullDimSimplex_iff {Δ : Set E} :
    IsFullDimSimplex Δ ↔ IsClosedSimplex Δ ∧ (interior Δ).Nonempty := Iff.rfl

/-- Every closed simplex is nonempty. -/
theorem IsClosedSimplex.nonempty {Δ : Set E} (hΔ : IsClosedSimplex Δ) : Δ.Nonempty := by
  obtain ⟨s, hsne, _, rfl⟩ := hΔ
  exact (Finset.coe_nonempty.mpr hsne).convexHull

/-- Every closed simplex is a convex polytope. -/
theorem IsClosedSimplex.isPolytope {Δ : Set E} (hΔ : IsClosedSimplex Δ) : IsPolytope Δ := by
  obtain ⟨s, _, _, rfl⟩ := hΔ
  exact ⟨s, rfl⟩

/-- Every closed simplex is convex. -/
theorem IsClosedSimplex.convex {Δ : Set E} (hΔ : IsClosedSimplex Δ) : Convex ℝ Δ :=
  hΔ.isPolytope.convex

/-- Every closed simplex is compact. -/
theorem IsClosedSimplex.isCompact {Δ : Set E} (hΔ : IsClosedSimplex Δ) : IsCompact Δ :=
  hΔ.isPolytope.isCompact

/-- Every closed simplex is closed. -/
theorem IsClosedSimplex.isClosed {Δ : Set E} (hΔ : IsClosedSimplex Δ) : IsClosed Δ :=
  hΔ.isPolytope.isClosed

/-- Every face of a closed simplex is contained in that simplex. -/
theorem IsSimplexFace.subset {F Δ : Set E} (h : IsSimplexFace F Δ) : F ⊆ Δ := by
  obtain ⟨s, _, rfl, t, hts, rfl⟩ := h
  exact convexHull_mono (Finset.coe_subset.mpr hts)

/-- Every nonempty face of a closed simplex is itself a closed simplex. -/
theorem IsSimplexFace.isClosedSimplex {F Δ : Set E} (h : IsSimplexFace F Δ) (hne : F.Nonempty) :
    IsClosedSimplex F := by
  obtain ⟨s, hind, _, t, hts, rfl⟩ := h
  have htne : t.Nonempty := by
    rwa [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
  exact ⟨t, htne, hind.comp_embedding ⟨_, Set.inclusion_injective (Finset.coe_subset.mpr hts)⟩, rfl⟩

/-- Every convex polytope is a finite union of closed simplices (Carathéodory's theorem). -/
theorem IsPolytope.exists_finset_isClosedSimplex_union {P : Set E} (hP : IsPolytope P) :
    ∃ 𝒮 : Finset (Set E), (∀ Δ ∈ 𝒮, IsClosedSimplex Δ) ∧ P = ⋃ Δ ∈ 𝒮, Δ := by
  classical
  obtain ⟨s, rfl⟩ := hP
  let U : Finset (Finset E) :=
    s.powerset.filter fun t ↦ t.Nonempty ∧ AffineIndependent ℝ ((↑) : t → E)
  refine ⟨U.image fun t : Finset E ↦ convexHull ℝ (t : Set E), ?_, ?_⟩
  · intro Δ hΔ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hΔ
    obtain ⟨_, htne, hind⟩ := Finset.mem_filter.mp ht
    exact ⟨t, htne, hind, rfl⟩
  · ext x
    simp only [mem_iUnion, exists_prop, Finset.mem_image]
    constructor
    · intro hx
      rw [convexHull_eq_union] at hx
      simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨t, hts, hind, hxt⟩ := hx
      have htne : t.Nonempty := by
        rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
        exact ⟨x, hxt⟩
      exact ⟨convexHull ℝ (t : Set E),
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.coe_subset.mp hts), htne, hind⟩,
          rfl⟩, hxt⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hxt⟩
      have hts := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
      exact convexHull_mono (Finset.coe_subset.mpr hts) hxt

end Simplices

/-! ### Finite-dimensional Minkowski–Weyl equivalence and full-dimensional simplices -/

section FiniteDimPolyhedra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every bounded polyhedron in a finite-dimensional real inner product space is compact. -/
theorem IsBoundedPolyhedron.isCompact {P : Set E} (hP : IsBoundedPolyhedron P) : IsCompact P :=
  Metric.isCompact_of_isClosed_isBounded hP.isClosed hP.isBounded

private lemma isBoundedPolyhedron_of_isBounded_isConvexPolyhedron {P : Set E}
    (hb : Bornology.IsBounded P) (hP : TauCeti.IsConvexPolyhedron P) :
    IsBoundedPolyhedron P := by
  classical
  obtain ⟨n, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  let v : Fin n → E := fun i ↦ (InnerProductSpace.toDual ℝ E).symm (g i).contLinear
  refine ⟨hb, Finset.univ.image fun i : Fin n ↦ (v i, -(g i 0)), ?_⟩
  ext x
  simp only [mem_ofPred_eq, mem_iInter, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun i ↦ ?_
  have hlin : (g i).contLinear x = g i x - g i 0 := by
    simpa using (g i).contLinear_apply_vsub x 0
  have hinner : ⟪v i, x⟫_ℝ = (g i).contLinear x :=
    InnerProductSpace.toDual_symm_apply
  rw [hinner, hlin]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every bounded polyhedron in a finite-dimensional real inner product space is a convex polytope
(via Krein–Milman and finiteness of active-set extreme points). -/
theorem IsBoundedPolyhedron.isPolytope {P : Set E} (hP : IsBoundedPolyhedron P) :
    IsPolytope P := by
  classical
  obtain ⟨hb, ℋ, hPeq⟩ := hP
  have hcpt : IsCompact P := IsBoundedPolyhedron.isCompact ⟨hb, ℋ, hPeq⟩
  have hconv : Convex ℝ P := IsBoundedPolyhedron.convex ⟨hb, ℋ, hPeq⟩
  let _ : Fintype ℋ := ℋ.fintypeCoeSort
  let f : ℋ → Module.Dual ℝ E := fun h ↦ -(innerSL ℝ h.val.1).toLinearMap
  let c : ℋ → ℝ := fun h ↦ -h.val.2
  have hpoly : P = TauCeti.polyhedron f c := by
    rw [hPeq]
    ext x
    simp only [mem_iInter, mem_ofPred_eq, TauCeti.mem_polyhedron, Subtype.forall, f, c,
      LinearMap.neg_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, neg_le_neg_iff]
  have hfin : (P.extremePoints ℝ).Finite := by
    rw [hpoly]
    refine (Set.toFinite (Set.univ : Set (Set ℋ))).of_injOn
      (f := fun x ↦ TauCeti.activeSet f c x) (fun _ _ ↦ Set.mem_univ _) ?_
    intro x hx y hy hact
    change TauCeti.activeSet f c x = TauCeti.activeSet f c y at hact
    rw [TauCeti.mem_extremePoints_polyhedron_iff] at hx hy
    refine sub_eq_zero.mp (hx.2 (x - y) fun j hj ↦ ?_)
    have hjy : j ∈ TauCeti.activeSet f c y := hact ▸ hj
    rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp hjy, sub_self]
  have hkm := closure_convexHull_extremePoints hcpt hconv
  rw [(hfin.isClosed_convexHull ℝ).closure_eq] at hkm
  exact ⟨hfin.toFinset, by rw [hfin.coe_toFinset, hkm]⟩

/-- Every bounded polyhedron is a compact polyhedral set. -/
theorem IsBoundedPolyhedron.isCompactPolyhedral {P : Set E} (hP : IsBoundedPolyhedron P) :
    IsCompactPolyhedral P :=
  hP.isPolytope.isCompactPolyhedral

/-- Every closed simplex is a bounded polyhedron (via barycentric coordinates). -/
theorem IsClosedSimplex.isBoundedPolyhedron {Δ : Set E} (hΔ : IsClosedSimplex Δ) :
    IsBoundedPolyhedron Δ := by
  obtain ⟨s, _, hind, rfl⟩ := hΔ
  exact isBoundedPolyhedron_of_isBounded_isConvexPolyhedron
    (s.finite_toSet.isCompact_convexHull ℝ).isBounded hind.isConvexPolyhedron_convexHull

/-- Every convex polytope in a finite-dimensional real inner product space is a bounded
polyhedron. -/
theorem IsPolytope.isBoundedPolyhedron {P : Set E} (hP : IsPolytope P) :
    IsBoundedPolyhedron P := by
  classical
  have hb : Bornology.IsBounded P := hP.isBounded
  obtain ⟨s, rfl⟩ := hP
  let T : Finset (E × ℝ) := s.image fun x ↦ (x, (1 : ℝ))
  let C : PointedCone ℝ (E × ℝ) := PointedCone.hull ℝ (T : Set (E × ℝ))
  obtain ⟨F, hF⟩ := (PointedCone.fg_iff_dualFG (C := C)).mp (Submodule.fg_span T.finite_toSet)
  have hmem (x : E) : x ∈ convexHull ℝ (s : Set E) ↔ (x, (1 : ℝ)) ∈ C := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp hx
      have heq : ∑ z ∈ s, w z • (z, (1 : ℝ)) = (∑ z ∈ s, w z • z, (1 : ℝ)) :=
        Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum, smul_eq_mul] using hw_sum)
      rw [← heq]
      exact C.sum_mem fun z hz ↦ PointedCone.smul_mem C (hw_nn z hz)
        (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)))
    · obtain ⟨w, hsupp, hw_nn, hsum⟩ := PointedCone.mem_hull_set.mp hx
      have hsum_eq : ∑ p ∈ w.support, w p * p.2 = ∑ p ∈ w.support, w p :=
        Finset.sum_congr rfl fun p hp ↦ by
          obtain ⟨z, -, hzp⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsupp hp))
          rw [congrArg Prod.snd hzp.symm, mul_one]
      have hx_eq : ∑ p ∈ w.support, w p • p.1 = x := by
        simpa [Finsupp.sum, Prod.fst_sum] using congrArg Prod.fst hsum
      rw [← hx_eq]
      refine (convex_convexHull ℝ (s : Set E)).sum_mem (fun p _ ↦ hw_nn p)
        (by simpa [Finsupp.sum, Prod.snd_sum, smul_eq_mul, hsum_eq] using congrArg Prod.snd hsum)
        fun p hp ↦ ?_
      obtain ⟨z, hzs, hzp⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsupp hp))
      rw [show p.1 = z from congrArg Prod.fst hzp.symm]
      exact subset_convexHull ℝ (s : Set E) (Finset.mem_coe.mpr hzs)
  refine isBoundedPolyhedron_of_isBounded_isConvexPolyhedron hb ?_
  let _ : Fintype F := F.fintypeCoeSort
  let g : F → (E →ᴬ[ℝ] ℝ) := fun φ ↦
    (-(φ.val.comp (LinearMap.inl ℝ E ℝ))).toContinuousLinearMap.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ E (φ.val (0, 1))
  have hg (φ : F) (x : E) : g φ x = -(φ.val (x, 0)) - φ.val (0, 1) := rfl
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  rw [hmem, ← hF]
  simp only [PointedCone.mem_dual, LinearMap.id_apply, Finset.mem_coe, mem_ofPred_eq, hg,
    Subtype.forall]
  refine forall₂_congr fun φ _ ↦ ?_
  have hdec : φ (x, (1 : ℝ)) = φ (x, 0) + φ (0, 1) := by rw [← map_add]; simp
  rw [hdec]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Minkowski–Weyl equivalence in a finite-dimensional real inner product space: a subset is a
bounded polyhedron if and only if it is a convex polytope. -/
theorem isBoundedPolyhedron_iff_isPolytope {P : Set E} :
    IsBoundedPolyhedron P ↔ IsPolytope P :=
  ⟨IsBoundedPolyhedron.isPolytope, IsPolytope.isBoundedPolyhedron⟩

/-- Every compact polyhedral set is a finite union of bounded polyhedra, and conversely every
finite union of bounded polyhedra is a compact polyhedral set. -/
theorem isCompactPolyhedral_iff_exists_boundedPolyhedra {T : Set E} :
    IsCompactPolyhedral T ↔
      ∃ 𝔓 : Finset (Set E), (∀ P ∈ 𝔓, IsBoundedPolyhedron P) ∧ T = ⋃ P ∈ 𝔓, P := by
  classical
  constructor
  · rintro ⟨𝔓, h𝔓, rfl⟩
    choose 𝒮 h𝒮_simp h𝒮_eq using fun P : 𝔓 ↦
      (h𝔓 P.val P.property).exists_finset_isClosedSimplex_union
    let _ : Fintype 𝔓 := 𝔓.fintypeCoeSort
    refine ⟨Finset.univ.biUnion 𝒮, ?_, ?_⟩
    · intro Δ hΔ
      obtain ⟨P, _, hΔP⟩ := Finset.mem_biUnion.mp hΔ
      exact (h𝒮_simp P Δ hΔP).isBoundedPolyhedron
    · ext x
      simp only [mem_iUnion, exists_prop, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Subtype.exists]
      constructor
      · rintro ⟨P, hP, hxP⟩
        have hP_eq : P = ⋃ Δ ∈ 𝒮 ⟨P, hP⟩, Δ := h𝒮_eq ⟨P, hP⟩
        rw [hP_eq, mem_iUnion₂] at hxP
        obtain ⟨Δ, hΔ, hxΔ⟩ := hxP
        exact ⟨Δ, ⟨P, hP, hΔ⟩, hxΔ⟩
      · rintro ⟨Δ, ⟨P, hP, hΔ⟩, hxΔ⟩
        have hP_eq : P = ⋃ Δ ∈ 𝒮 ⟨P, hP⟩, Δ := h𝒮_eq ⟨P, hP⟩
        exact ⟨P, hP, hP_eq.symm ▸ mem_biUnion hΔ hxΔ⟩
  · rintro ⟨𝔓, h𝔓, rfl⟩
    exact ⟨𝔓, fun P hP ↦ (h𝔓 P hP).isPolytope, rfl⟩

/-- A closed simplex `Δ` in `E` is full-dimensional if and only if it is the convex hull of an
affinely independent `Finset` `s` of cardinality `Module.finrank ℝ E + 1`. -/
theorem isFullDimSimplex_iff_card {Δ : Set E} :
    IsFullDimSimplex Δ ↔
      ∃ s : Finset E, AffineIndependent ℝ ((↑) : s → E) ∧
        s.card = Module.finrank ℝ E + 1 ∧ Δ = convexHull ℝ (s : Set E) := by
  constructor
  · rintro ⟨⟨s, _, hind, rfl⟩, hint⟩
    refine ⟨s, hind, ?_, rfl⟩
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
      ← Subtype.range_coe (s := (s : Set E))] at hint
    let _ : Fintype s := s.fintypeCoeSort
    simpa [Fintype.card_coe] using hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hint
  · rintro ⟨s, hind, hcard, rfl⟩
    have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨⟨s, hsne, hind, rfl⟩, ?_⟩
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
      ← Subtype.range_coe (s := (s : Set E))]
    let _ : Fintype s := s.fintypeCoeSort
    exact hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa [Fintype.card_coe])

end FiniteDimPolyhedra

/-! ### Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Standard 2-simplex `convexHull ℝ {0, e₀, e₁}` in `EuclideanSpace ℝ (Fin 2)` is a
full-dimensional simplex. -/
theorem isFullDimSimplex_stdTriangle_fin2 :
    IsFullDimSimplex (convexHull ℝ ({0, EuclideanSpace.single 0 (1 : ℝ),
      EuclideanSpace.single 1 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀_ne_0 : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀] at this
  have he₁_ne_0 : e₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [e₁] at this
  have he₀_ne_e₁ : e₀ ≠ e₁ := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [e₀, e₁] at this
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {0, e₀, e₁}
  have hs_coe : (s : Set (EuclideanSpace ℝ (Fin 2))) = {0, e₀, e₁} := by simp [s]
  rw [← hs_coe, isFullDimSimplex_iff_card]
  have hs_card : s.card = 3 := by
    simp [s, he₀_ne_e₁, he₀_ne_0.symm, he₁_ne_0.symm]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  refine ⟨s, ?_, by omega, rfl⟩
  let _ : Fintype s := s.fintypeCoeSort
  have hfcard : Fintype.card s = 2 + 1 := by simp [Fintype.card_coe, hs_card]
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ _ hfcard]
  have htop : vectorSpan ℝ (Set.range ((↑) : s → EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    rw [Subtype.range_coe, eq_top_iff]
    intro v _
    have hv : v = v 0 • (e₀ -ᵥ 0) + v 1 • (e₁ -ᵥ 0) := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [s]) (by simp [s])))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp [s]) (by simp [s])))
  rw [htop, finrank_top, hfinrank]

/-- Negative witness: the open unit ball `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin 2)` is not a
compact polyhedral set (hence not a convex polytope). -/
theorem not_isCompactPolyhedral_ball_fin2 :
    ¬ IsCompactPolyhedral (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro h
  have hcl : IsClosed (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := h.isClosed
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hmem : e₀ ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_closedBall,
      dist_zero_right, he₀_norm]
  rw [hcl.closure_eq, Metric.mem_ball, dist_zero_right, he₀_norm] at hmem
  exact lt_irrefl _ hmem

/-- Negative witness: the ambient space `Set.univ` in `EuclideanSpace ℝ (Fin 2)` is not a bounded
polyhedron. -/
theorem not_isBoundedPolyhedron_univ_fin2 :
    ¬ IsBoundedPolyhedron (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro h
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := 0).mp h.isBounded
  let r : ℝ := max R 0 + 1
  let v : EuclideanSpace ℝ (Fin 2) := r • EuclideanSpace.single 0 (1 : ℝ)
  have hv_norm : ‖v‖ = r := by
    have he₀ : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r), he₀, mul_one]
  have hv_le : ‖v‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (Set.mem_univ v)
  linarith [le_max_left R 0]

end Witnesses

end EuclideanGeometry
