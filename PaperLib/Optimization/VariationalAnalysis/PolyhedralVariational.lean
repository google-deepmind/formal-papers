/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.DirectionalTangentCone
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.ErrorBound

/-!
# Polyhedral Sets, Polyhedral Tangent Calculus, LP Attainment, and Robinson Subregularity

Polyhedral variational geometry on top of `TauCeti.IsConvexPolyhedron`, `posTangentConeAt`,
`secondOrderTangentSet`, `innerFrechetNormalCone`, and `TauCeti`'s cone duality and error-bound
machinery:

1. **Polyhedral sets**: `VariationalAnalysis.IsPolyhedralSet` (finite unions of convex polyhedra),
   closure under finite unions, finite intersections, continuous affine preimages, translations,
   and closedness.
2. **Polyhedral first- and second-order tangent calculus**: finite-union rules for
   `posTangentConeAt` and `secondOrderTangentSet`, polyhedral local cone exactness around any
   `z ∈ D`, local tangent/Fréchet-normal transfer, Rockafellar–Wets polyhedral second-order
   tangent exactness `secondOrderTangentSet D z w = posTangentConeAt (posTangentConeAt D z) w`,
   and second-order normal-polar formulas.
3. **Polyhedral LP attainment and Robinson subregularity**:
   bounded-above linear attainment on convex polyhedra (via
   `TauCeti.isConvexPolyhedron_iff_convexHull_add_hull`) and affine preimages of polyhedral sets,
   Hoffman-type polyhedral cone and cone-union preimage error bounds, and Robinson's local metric
   subregularity for `A p + b ∈ D`.
4. **Nontrivial witnesses**: `coordAxesSet` is polyhedral, `parabolaEpiSet` fails polyhedral
   local cone exactness at `0`, and active polyhedral LP attainment and Robinson subregularity
   witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `VariationalAnalysis.IsPolyhedralSet`, `VariationalAnalysis.isPolyhedralSet_def`,
  `VariationalAnalysis.isPolyhedralSet_iff`,
  `VariationalAnalysis.isPolyhedralSet_iff_exists_finite`,
  `VariationalAnalysis.isPolyhedralSet_of_isConvexPolyhedron`,
  `VariationalAnalysis.isPolyhedralSet_empty`, `VariationalAnalysis.isPolyhedralSet_univ`,
  `VariationalAnalysis.IsPolyhedralSet.isClosed`, `VariationalAnalysis.IsPolyhedralSet.union`,
  `VariationalAnalysis.isPolyhedralSet_iUnion`, `VariationalAnalysis.isPolyhedralSet_biUnion`,
  `VariationalAnalysis.IsPolyhedralSet.inter`, `VariationalAnalysis.IsPolyhedralSet.preimage`,
  `VariationalAnalysis.IsPolyhedralSet.translate`.
- `VariationalAnalysis.posTangentConeAt_empty`,
  `VariationalAnalysis.posTangentConeAt_iUnion_finite`,
  `VariationalAnalysis.secondOrderTangentSet_union`,
  `VariationalAnalysis.secondOrderTangentSet_iUnion_finite`,
  `VariationalAnalysis.posTangentConeAt_of_isConvexPolyhedron`,
  `VariationalAnalysis.isPolyhedralSet_posTangentConeAt`,
  `VariationalAnalysis.exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet`,
  `VariationalAnalysis.eventually_posTangentConeAt_eq_posTangentConeAt_of_isPolyhedralSet`,
  `VariationalAnalysis.eventually_innerFrechetNormalCone_eq_of_isPolyhedralSet`,
  `VariationalAnalysis.secondOrderTangentSet_of_isConvexPolyhedron`,
  `VariationalAnalysis.secondOrderTangentSet_of_isPolyhedralSet`,
  `VariationalAnalysis.innerFrechetNormalCone_posTangentConeAt_of_isPolyhedralSet`.
- `VariationalAnalysis.exists_isMaxOn_inner_of_isConvexPolyhedron_of_bddAbove`,
  `VariationalAnalysis.exists_isMaxOn_inner_of_isPolyhedralSet_preimage_of_bddAbove`,
  `VariationalAnalysis.exists_polyhedral_cone_preimage_infDist_le`,
  `VariationalAnalysis.exists_polyhedral_cone_union_preimage_infDist_le`,
  `VariationalAnalysis.exists_pos_infDist_preimage_le_of_isPolyhedralSet`.
- `VariationalAnalysis.isPolyhedralSet_coordAxesSet`,
  `VariationalAnalysis.not_isPolyhedralSet_parabolaEpiSet`,
  `VariationalAnalysis.exists_isMaxOn_inner_polyhedral_witness`,
  `VariationalAnalysis.exists_pos_infDist_preimage_le_coordAxesSet_witness`.

## References

* Matúš Benko, Helmut Gfrerer, Jane J. Ye, Jin Zhang, Jinchuan Zhou, *Second-Order Optimality
  Conditions for General Nonconvex Optimization Problems and Variational Analysis of Disjunctive
  Systems*, arXiv:2203.10015 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace VariationalAnalysis

/-! ### Part 1: Polyhedral Sets -/

section PolyhedralSets

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- A set `D : Set E` in a real topological vector space is a **polyhedral set** if it is a
finite union of convex polyhedra (`TauCeti.IsConvexPolyhedron`). -/
def IsPolyhedralSet (D : Set E) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set E), (∀ i, TauCeti.IsConvexPolyhedron (P i)) ∧ D = ⋃ i, P i

/-- Definitional unfolding of `VariationalAnalysis.IsPolyhedralSet`. -/
theorem isPolyhedralSet_def (D : Set E) :
    IsPolyhedralSet D ↔
      ∃ (n : ℕ) (P : Fin n → Set E), (∀ i, TauCeti.IsConvexPolyhedron (P i)) ∧ D = ⋃ i, P i :=
  Iff.rfl

/-- Characterization of `VariationalAnalysis.IsPolyhedralSet`. -/
@[simp, grind =]
theorem isPolyhedralSet_iff {D : Set E} :
    IsPolyhedralSet D ↔
      ∃ (n : ℕ) (P : Fin n → Set E), (∀ i, TauCeti.IsConvexPolyhedron (P i)) ∧ D = ⋃ i, P i :=
  Iff.rfl

/-- Finite-set-of-sets characterization of `VariationalAnalysis.IsPolyhedralSet`: `D` is polyhedral
iff it is the union of a finite collection of convex polyhedra. -/
theorem isPolyhedralSet_iff_exists_finite {D : Set E} :
    IsPolyhedralSet D ↔
      ∃ s : Set (Set E), s.Finite ∧ (∀ P ∈ s, TauCeti.IsConvexPolyhedron P) ∧ D = ⋃₀ s := by
  constructor
  · rintro ⟨n, P, hP, rfl⟩
    exact ⟨Set.range P, Set.finite_range P, by rintro _ ⟨i, rfl⟩; exact hP i,
      (Set.sUnion_range P).symm⟩
  · rintro ⟨s, hs, hP, rfl⟩
    have := hs.to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
    refine ⟨n, fun i ↦ (e.symm i : Set E), fun i ↦ hP _ (e.symm i).property, ?_⟩
    ext x
    simp only [Set.mem_sUnion, Set.mem_iUnion]
    exact ⟨fun ⟨P, hPs, hxP⟩ ↦ ⟨e ⟨P, hPs⟩, by simpa using hxP⟩,
      fun ⟨i, hxi⟩ ↦ ⟨(e.symm i : Set E), (e.symm i).property, hxi⟩⟩

/-- Every convex polyhedron is a polyhedral set. -/
theorem isPolyhedralSet_of_isConvexPolyhedron {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    IsPolyhedralSet P :=
  ⟨1, fun _ ↦ P, fun _ ↦ hP, by ext x; simp⟩

/-- The empty set is polyhedral. -/
theorem isPolyhedralSet_empty : IsPolyhedralSet (∅ : Set E) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- The whole space is polyhedral. -/
theorem isPolyhedralSet_univ : IsPolyhedralSet (Set.univ : Set E) :=
  isPolyhedralSet_of_isConvexPolyhedron TauCeti.isConvexPolyhedron_univ

/-- Every polyhedral set is closed. -/
theorem IsPolyhedralSet.isClosed {D : Set E} (hD : IsPolyhedralSet D) : IsClosed D := by
  obtain ⟨n, P, hP, rfl⟩ := hD
  exact isClosed_iUnion_of_finite fun i ↦ (hP i).isClosed

/-- A finite union of two polyhedral sets is polyhedral. -/
theorem IsPolyhedralSet.union {D₁ D₂ : Set E} (h₁ : IsPolyhedralSet D₁)
    (h₂ : IsPolyhedralSet D₂) : IsPolyhedralSet (D₁ ∪ D₂) := by
  rw [isPolyhedralSet_iff_exists_finite] at h₁ h₂ ⊢
  obtain ⟨s₁, hs₁, hP₁, rfl⟩ := h₁
  obtain ⟨s₂, hs₂, hP₂, rfl⟩ := h₂
  exact ⟨s₁ ∪ s₂, hs₁.union hs₂, fun P hP ↦ hP.elim (hP₁ P) (hP₂ P), (Set.sUnion_union s₁ s₂).symm⟩

/-- An indexed union of polyhedral sets over a finite index type is polyhedral. -/
theorem isPolyhedralSet_iUnion {ι : Type*} [Finite ι] {D : ι → Set E}
    (hD : ∀ i, IsPolyhedralSet (D i)) : IsPolyhedralSet (⋃ i, D i) := by
  choose s hs hP hEq using fun i ↦ (isPolyhedralSet_iff_exists_finite).mp (hD i)
  refine (isPolyhedralSet_iff_exists_finite).mpr
    ⟨⋃ i, s i, Set.finite_iUnion hs, fun P hP' ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hP'
    exact hP i P hi
  · ext x
    simp only [Set.mem_iUnion, Set.mem_sUnion]
    exact ⟨fun ⟨i, hi⟩ ↦ by obtain ⟨P, hPs, hxP⟩ := (hEq i ▸ hi); exact ⟨P, ⟨i, hPs⟩, hxP⟩,
      fun ⟨P, ⟨i, hPs⟩, hxP⟩ ↦ ⟨i, hEq i ▸ ⟨P, hPs, hxP⟩⟩⟩

/-- A bounded union over a finite index set of polyhedral sets is polyhedral. -/
theorem isPolyhedralSet_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite) {D : ι → Set E}
    (hD : ∀ i ∈ s, IsPolyhedralSet (D i)) : IsPolyhedralSet (⋃ i ∈ s, D i) := by
  have := hs.to_subtype
  rw [Set.biUnion_eq_iUnion]
  exact isPolyhedralSet_iUnion fun i ↦ hD i.val i.property

/-- The intersection of two polyhedral sets is polyhedral. -/
theorem IsPolyhedralSet.inter {D₁ D₂ : Set E} (h₁ : IsPolyhedralSet D₁)
    (h₂ : IsPolyhedralSet D₂) : IsPolyhedralSet (D₁ ∩ D₂) := by
  obtain ⟨n₁, P₁, hP₁, rfl⟩ := h₁
  obtain ⟨n₂, P₂, hP₂, rfl⟩ := h₂
  rw [Set.iUnion_inter]
  refine isPolyhedralSet_iUnion fun i ↦ ?_
  rw [Set.inter_iUnion]
  exact isPolyhedralSet_iUnion fun j ↦ isPolyhedralSet_of_isConvexPolyhedron ((hP₁ i).inter (hP₂ j))

/-- The preimage of a polyhedral set under a continuous affine map is polyhedral. -/
theorem IsPolyhedralSet.preimage {D : Set F} (hD : IsPolyhedralSet D) (A : E →ᴬ[ℝ] F) :
    IsPolyhedralSet (A ⁻¹' D) := by
  obtain ⟨n, P, hP, rfl⟩ := hD
  exact ⟨n, fun i ↦ A ⁻¹' P i, fun i ↦ (hP i).preimage A, Set.preimage_iUnion⟩

/-- A translate of a polyhedral set is polyhedral when addition is continuous. -/
theorem IsPolyhedralSet.translate [ContinuousAdd E] {D : Set E} (hD : IsPolyhedralSet D)
    (a : E) : IsPolyhedralSet ((· + a) '' D) := by
  let A : E →ᴬ[ℝ] E :=
    { toAffineMap := AffineMap.id ℝ E + AffineMap.const ℝ E (-a)
      cont := continuous_id.add continuous_const }
  have hA (y : E) : A y = y + -a := rfl
  have himg : (· + a) '' D = A ⁻¹' D := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, hA]
    refine ⟨fun ⟨x, hx, hxa⟩ ↦ by simpa [← hxa, add_assoc] using hx,
      fun hy ↦ ⟨y + -a, hy, by simp [add_assoc]⟩⟩
  rw [himg]
  exact hD.preimage A

end PolyhedralSets

/-! ### Part 2: Polyhedral First- and Second-Order Tangent Calculus -/

section PolyhedralTangents

private lemma posTangentConeAt_biUnion_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} (s : Finset ι) (S : ι → Set E) (z : E) :
    posTangentConeAt (⋃ i ∈ s, S i) z = ⋃ i ∈ s, posTangentConeAt (S i) z := by
  classical
  refine Finset.induction_on s ?_ fun a s _ ih ↦ ?_
  · simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
    refine Set.eq_empty_of_forall_notMem fun v hv ↦ ?_
    rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, hl, _, _, _, hds, _⟩
    exact hl.ne (Filter.empty_mem_iff_bot.mp hds)
  · simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, posTangentConeAt_union, ih]

/-- The positive tangent cone to the empty set is empty. -/
theorem posTangentConeAt_empty {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (z : E) : posTangentConeAt (∅ : Set E) z = ∅ := by
  simpa using posTangentConeAt_biUnion_finset (∅ : Finset Unit) (fun _ ↦ (∅ : Set E)) z

/-- Finite-union rule for `posTangentConeAt`. -/
theorem posTangentConeAt_iUnion_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ι : Type*} [Finite ι] (S : ι → Set E) (z : E) :
    posTangentConeAt (⋃ i, S i) z = ⋃ i, posTangentConeAt (S i) z := by
  have := Fintype.ofFinite ι
  simpa using posTangentConeAt_biUnion_finset (Finset.univ : Finset ι) S z

section SecondOrderUnions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Binary union rule for `secondOrderTangentSet`. -/
theorem secondOrderTangentSet_union (A B : Set E) (z w : E) :
    secondOrderTangentSet (A ∪ B) z w =
      secondOrderTangentSet A z w ∪ secondOrderTangentSet B z w := by
  refine Subset.antisymm (fun s hs ↦ ?_)
    (Set.union_subset (secondOrderTangentSet_mono Set.subset_union_left z w)
      (secondOrderTangentSet_mono Set.subset_union_right z w))
  rw [mem_secondOrderTangentSet_iff] at hs
  obtain ⟨t, sSeq, ht_pos, ht0, hs_tend, hmem⟩ := hs
  have hfreq : ∃ᶠ k in atTop, z + t k • w + ((1 / 2 : ℝ) * t k ^ 2) • sSeq k ∈ A ∨
      z + t k • w + ((1 / 2 : ℝ) * t k ^ 2) • sSeq k ∈ B :=
    Eventually.frequently (Eventually.of_forall hmem)
  rcases Filter.frequently_or_distrib.mp hfreq with hA | hB
  · obtain ⟨φ, hφ_mono, hφA⟩ := extraction_of_frequently_atTop hA
    exact Or.inl (mem_secondOrderTangentSet_iff.mpr ⟨fun m ↦ t (φ m), fun m ↦ sSeq (φ m),
      fun m ↦ ht_pos (φ m), ht0.comp hφ_mono.tendsto_atTop, hs_tend.comp hφ_mono.tendsto_atTop,
      hφA⟩)
  · obtain ⟨φ, hφ_mono, hφB⟩ := extraction_of_frequently_atTop hB
    exact Or.inr (mem_secondOrderTangentSet_iff.mpr ⟨fun m ↦ t (φ m), fun m ↦ sSeq (φ m),
      fun m ↦ ht_pos (φ m), ht0.comp hφ_mono.tendsto_atTop, hs_tend.comp hφ_mono.tendsto_atTop,
      hφB⟩)

private lemma secondOrderTangentSet_biUnion_finset {ι : Type*} (s : Finset ι) (S : ι → Set E)
    (z w : E) :
    secondOrderTangentSet (⋃ i ∈ s, S i) z w = ⋃ i ∈ s, secondOrderTangentSet (S i) z w := by
  classical
  refine Finset.induction_on s ?_ fun a s _ ih ↦ ?_
  · simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty]
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨_, _, _, _, _, hmem⟩ := mem_secondOrderTangentSet_iff.mp hx
    exact hmem 0
  · simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, secondOrderTangentSet_union, ih]

/-- Finite-union rule for `secondOrderTangentSet`. -/
theorem secondOrderTangentSet_iUnion_finite {ι : Type*} [Finite ι] (S : ι → Set E) (z w : E) :
    secondOrderTangentSet (⋃ i, S i) z w = ⋃ i, secondOrderTangentSet (S i) z w := by
  have := Fintype.ofFinite ι
  simpa using secondOrderTangentSet_biUnion_finset (Finset.univ : Finset ι) S z w

end SecondOrderUnions

private lemma isOpen_add_image_of_isOpen {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [ContinuousSub E] {W : Set E} (hW_open : IsOpen W) (z : E) :
    IsOpen ((fun v ↦ z + v) '' W) := by
  have hU_eq : (fun v ↦ z + v) '' W = (fun y ↦ y - z) ⁻¹' W := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨v, hv, hvy⟩ ↦ by simpa [← hvy] using hv,
      fun hyW ↦ ⟨y - z, hyW, add_sub_cancel z y⟩⟩
  rw [hU_eq]
  exact hW_open.preimage (continuous_id.sub continuous_const)

section PolyhedralLocalCones

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a convex polyhedron `P` and `z ∈ P`, `posTangentConeAt P z` is a closed convex polyhedral
cone and coincides locally near `0` with the translate `(fun y ↦ y - z) '' P`. -/
theorem posTangentConeAt_of_isConvexPolyhedron {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    {z : E} (hz : z ∈ P) :
    TauCeti.IsConvexPolyhedron (posTangentConeAt P z) ∧
      IsClosed (posTangentConeAt P z) ∧
      Convex ℝ (posTangentConeAt P z) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ v ∈ posTangentConeAt P z, c • v ∈ posTangentConeAt P z) ∧
      ∃ W ∈ 𝓝 (0 : E), IsOpen W ∧ ((fun y ↦ y - z) '' P) ∩ W = posTangentConeAt P z ∩ W := by
  obtain ⟨K, hK_poly, hK_cone, hP_sub, hK_near⟩ := hP.exists_cone hz
  obtain ⟨V, hV_sub, hV_open, hzV⟩ := eventually_nhds_iff.mp hK_near
  have hPV : P ∩ V = ((z + ·) '' K) ∩ V := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_image]
    refine ⟨fun ⟨hyP, hyV⟩ ↦ ⟨⟨y - z, hP_sub y hyP, add_sub_cancel z y⟩, hyV⟩,
      fun ⟨⟨k, hk, hky⟩, hyV⟩ ↦ ⟨hV_sub y hyV (by simpa [← hky] using hk), hyV⟩⟩
  have hT_eq : posTangentConeAt P z = K := by
    rw [posTangentConeAt_congr_nhds (hV_open.mem_nhds hzV) hPV,
      posTangentConeAt_cone_eq hK_poly.isClosed hK_cone z]
  rw [hT_eq]
  refine ⟨hK_poly, hK_poly.isClosed, hK_poly.convex, hK_cone,
    (fun v ↦ z + v) ⁻¹' V, (hV_open.preimage (continuous_const.add continuous_id)).mem_nhds
      (by simpa using hzV), hV_open.preimage (continuous_const.add continuous_id), ?_⟩
  ext v
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨⟨y, hyP, hyv⟩, hvV⟩
    have hyz : y = z + v := by rw [← hyv]; abel
    exact ⟨by simpa [hyz] using hP_sub y hyP, hvV⟩
  · rintro ⟨hvK, hvV⟩
    exact ⟨⟨z + v, hV_sub (z + v) hvV (by simpa using hvK), by simp⟩, hvV⟩

/-- The positive tangent cone to a polyhedral set `D` at any point `z` is a polyhedral set. -/
theorem isPolyhedralSet_posTangentConeAt {D : Set E} (hD : IsPolyhedralSet D) (z : E) :
    IsPolyhedralSet (posTangentConeAt D z) := by
  obtain ⟨n, P, hP, rfl⟩ := hD
  rw [posTangentConeAt_iUnion_finite]
  refine isPolyhedralSet_iUnion fun i ↦ ?_
  by_cases hz : z ∈ P i
  · exact isPolyhedralSet_of_isConvexPolyhedron
      (posTangentConeAt_of_isConvexPolyhedron (hP i) hz).1
  · rw [posTangentConeAt_of_notMem_closure (by rwa [(hP i).isClosed.closure_eq])]
    exact isPolyhedralSet_empty

/-- Polyhedral local tangent-cone exactness: for a polyhedral set `D` and `z ∈ D`,
there exists an open neighborhood `W` of `0` such that `(fun y ↦ y - z) '' D` agrees with
`posTangentConeAt D z` on `W`, and equivalently `D` agrees with
`(fun v ↦ z + v) '' posTangentConeAt D z` on `(fun v ↦ z + v) '' W`. -/
theorem exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet {D : Set E}
    (hD : IsPolyhedralSet D) {z : E} (hz : z ∈ D) :
    ∃ W ∈ 𝓝 (0 : E), IsOpen W ∧
      ((fun y ↦ y - z) '' D) ∩ W = posTangentConeAt D z ∩ W ∧
      D ∩ ((fun v ↦ z + v) '' W) =
        ((fun v ↦ z + v) '' posTangentConeAt D z) ∩ ((fun v ↦ z + v) '' W) := by
  obtain ⟨n, P, hP, rfl⟩ := hD
  have hpiece : ∀ i : Fin n, ∃ W : Set E, 0 ∈ W ∧ IsOpen W ∧
      ((fun y ↦ y - z) '' P i) ∩ W = posTangentConeAt (P i) z ∩ W := fun i ↦ by
    by_cases hzi : z ∈ P i
    · obtain ⟨_, _, _, _, W, hW0, hW_open, hW_eq⟩ :=
        posTangentConeAt_of_isConvexPolyhedron (hP i) hzi
      exact ⟨W, mem_of_mem_nhds hW0, hW_open, hW_eq⟩
    · refine ⟨(fun v ↦ z + v) ⁻¹' (P i)ᶜ, by simpa using hzi,
        (hP i).isClosed.isOpen_compl.preimage (continuous_const.add continuous_id), ?_⟩
      rw [posTangentConeAt_of_notMem_closure (by rwa [(hP i).isClosed.closure_eq]),
        Set.empty_inter]
      ext v
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨y, hyP, rfl⟩ hy_not
      exact hy_not (by simpa using hyP)
  choose W hW0 hW_open hW_eq using hpiece
  let W₀ : Set E := ⋂ i, W i
  have hW₀_open : IsOpen W₀ := isOpen_iInter_of_finite hW_open
  have hW₀_mem : W₀ ∈ 𝓝 (0 : E) := hW₀_open.mem_nhds (Set.mem_iInter.mpr hW0)
  have hsub_eq : ((fun y ↦ y - z) '' (⋃ i, P i)) ∩ W₀ = posTangentConeAt (⋃ i, P i) z ∩ W₀ := by
    rw [Set.image_iUnion, Set.iUnion_inter, posTangentConeAt_iUnion_finite, Set.iUnion_inter]
    refine Set.iUnion_congr fun i ↦ ?_
    have hsub : W₀ ⊆ W i := Set.iInter_subset W i
    calc
      ((fun y ↦ y - z) '' P i) ∩ W₀ = (((fun y ↦ y - z) '' P i) ∩ W i) ∩ W₀ := by
        rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hsub]
      _ = (posTangentConeAt (P i) z ∩ W i) ∩ W₀ := by rw [hW_eq i]
      _ = posTangentConeAt (P i) z ∩ W₀ := by
        rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right hsub]
  refine ⟨W₀, hW₀_mem, hW₀_open, hsub_eq, ?_⟩
  have hinj : Function.Injective (fun v : E ↦ z + v) := add_right_injective z
  have himg := congrArg (fun S : Set E ↦ (fun v ↦ z + v) '' S) hsub_eq
  rw [Set.image_inter hinj, Set.image_inter hinj] at himg
  have hD_back : (fun v ↦ z + v) '' ((fun y ↦ y - z) '' ⋃ i, P i) = ⋃ i, P i := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion]
    exact ⟨fun ⟨v, ⟨y', hy', hyv⟩, hvy⟩ ↦ by simpa [← hvy, ← hyv] using hy',
      fun hy ↦ ⟨y - z, ⟨y, hy, rfl⟩, add_sub_cancel z y⟩⟩
  rwa [hD_back] at himg

/-- Local positive tangent cone transfer for a polyhedral set `D` near `z ∈ D`. -/
theorem eventually_posTangentConeAt_eq_posTangentConeAt_of_isPolyhedralSet {D : Set E}
    (hD : IsPolyhedralSet D) {z : E} (hz : z ∈ D) :
    ∀ᶠ z' in 𝓝[D] z, posTangentConeAt D z' = posTangentConeAt (posTangentConeAt D z) (z' - z) := by
  obtain ⟨W, hW0, hW_open, _, hEq⟩ :=
    exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet hD hz
  let U : Set E := (fun v ↦ z + v) '' W
  have hU_open : IsOpen U := isOpen_add_image_of_isOpen hW_open z
  have hzU : z ∈ U := ⟨0, mem_of_mem_nhds hW0, add_zero z⟩
  filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hzU)] with z' hz'U
  rw [posTangentConeAt_congr_nhds (hU_open.mem_nhds hz'U) hEq]
  have hcomm : (fun v : E ↦ z + v) '' posTangentConeAt D z = (· + z) '' posTangentConeAt D z := by
    ext y; simp [add_comm]
  rw [hcomm]
  conv_lhs => rw [show z' = (z' - z) + z by abel]
  exact posTangentConeAt_translate (posTangentConeAt D z) (z' - z) z

private lemma frechetNormalCone_congr_nhds {S₁ S₂ U : Set E} {z : E} (hU : U ∈ 𝓝 z)
    (hEq : S₁ ∩ U = S₂ ∩ U) :
    frechetNormalCone S₁ z = frechetNormalCone S₂ z := by
  have hzU : z ∈ U := mem_of_mem_nhds hU
  have hz_mem : z ∈ S₁ ↔ z ∈ S₂ := by
    have := Set.ext_iff.mp hEq z
    simpa [hzU] using this
  have hnhds : 𝓝[S₁] z = 𝓝[S₂] z := by
    rw [nhdsWithin_restrict' S₁ hU, hEq, ← nhdsWithin_restrict' S₂ hU]
  ext ξ
  simp only [mem_frechetNormalCone_iff, hz_mem, hnhds]

/-- Second-order tangent exactness for convex polyhedra: for a convex polyhedron `P` and `z ∈ P`,
`secondOrderTangentSet P z w = posTangentConeAt (posTangentConeAt P z) w` for every `w`. -/
theorem secondOrderTangentSet_of_isConvexPolyhedron {P : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    {z : E} (hz : z ∈ P) (w : E) :
    secondOrderTangentSet P z w = posTangentConeAt (posTangentConeAt P z) w := by
  obtain ⟨_, _, _, hcone, W, hW0, hW_open, hW_eq⟩ := posTangentConeAt_of_isConvexPolyhedron hP hz
  let U : Set E := (fun v ↦ z + v) '' W
  have hU_open : IsOpen U := isOpen_add_image_of_isOpen hW_open z
  have hzU : z ∈ U := ⟨0, mem_of_mem_nhds hW0, add_zero z⟩
  have hEq : P ∩ U = ((· + z) '' posTangentConeAt P z) ∩ U := by
    have hinj : Function.Injective (fun v : E ↦ z + v) := add_right_injective z
    have himg := congrArg (fun S : Set E ↦ (fun v ↦ z + v) '' S) hW_eq
    rw [Set.image_inter hinj, Set.image_inter hinj] at himg
    have hP_back : (fun v ↦ z + v) '' ((fun y ↦ y - z) '' P) = P := by
      ext y
      simp only [Set.mem_image]
      exact ⟨fun ⟨v, ⟨y', hy', hyv⟩, hvy⟩ ↦ by simpa [← hvy, ← hyv] using hy',
        fun hy ↦ ⟨y - z, ⟨y, hy, rfl⟩, add_sub_cancel z y⟩⟩
    have hcomm : (fun v : E ↦ z + v) '' posTangentConeAt P z = (· + z) '' posTangentConeAt P z := by
      ext y; simp [add_comm]
    rwa [hP_back, hcomm] at himg
  rw [secondOrderTangentSet_congr_nhds (hU_open.mem_nhds hzU) hEq,
    secondOrderTangentSet_translated_cone (fun _ hc _ hv ↦ hcone _ hc.le _ hv) z w]

/-- Polyhedral second-order tangent exactness: for a polyhedral set `D` and
`z ∈ D`, `secondOrderTangentSet D z w = posTangentConeAt (posTangentConeAt D z) w` for every `w`. -/
theorem secondOrderTangentSet_of_isPolyhedralSet {D : Set E} (hD : IsPolyhedralSet D)
    {z : E} (hz : z ∈ D) (w : E) :
    secondOrderTangentSet D z w = posTangentConeAt (posTangentConeAt D z) w := by
  obtain ⟨W, hW0, hW_open, _, hEq⟩ :=
    exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet hD hz
  let U : Set E := (fun v ↦ z + v) '' W
  have hU_open : IsOpen U := isOpen_add_image_of_isOpen hW_open z
  have hzU : z ∈ U := ⟨0, mem_of_mem_nhds hW0, add_zero z⟩
  have hcomm : (fun v : E ↦ z + v) '' posTangentConeAt D z = (· + z) '' posTangentConeAt D z := by
    ext y; simp [add_comm]
  rw [hcomm] at hEq
  rw [secondOrderTangentSet_congr_nhds (hU_open.mem_nhds hzU) hEq]
  exact secondOrderTangentSet_translated_cone
    (fun _ hc _ hv ↦ smul_mem_posTangentConeAt hv hc.le) z w

end PolyhedralLocalCones

section PolyhedralNormals

/-- Local primal Fréchet normal cone transfer for a polyhedral set `D` near `z ∈ D`. -/
theorem eventually_innerFrechetNormalCone_eq_of_isPolyhedralSet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : Set H}
    (hD : IsPolyhedralSet D) {z : H} (hz : z ∈ D) :
    ∀ᶠ z' in 𝓝[D] z,
      innerFrechetNormalCone D z' = innerFrechetNormalCone (posTangentConeAt D z) (z' - z) := by
  obtain ⟨W, hW0, hW_open, _, hEq⟩ :=
    exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet hD hz
  let U : Set H := (fun v ↦ z + v) '' W
  have hU_open : IsOpen U := isOpen_add_image_of_isOpen hW_open z
  have hzU : z ∈ U := ⟨0, mem_of_mem_nhds hW0, add_zero z⟩
  filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hzU)] with z' hz'U
  have hcomm : (fun v : H ↦ z + v) '' posTangentConeAt D z = (· + z) '' posTangentConeAt D z := by
    ext y; simp [add_comm]
  have hfre : innerFrechetNormalCone D z' =
      innerFrechetNormalCone ((· + z) '' posTangentConeAt D z) z' := by
    ext v
    simp only [mem_innerFrechetNormalCone_iff]
    rw [frechetNormalCone_congr_nhds (hU_open.mem_nhds hz'U) (hcomm ▸ hEq)]
  rw [hfre]
  conv_lhs => rw [show z' = (z' - z) + z by abel]
  exact innerFrechetNormalCone_translate (posTangentConeAt D z) (z' - z) z

/-- Polyhedral second-order normal-polar identities: in finite dimension, for a
polyhedral set `D`, `z ∈ D`, and `w ∈ posTangentConeAt D z`, the primal Fréchet normal cone to
`posTangentConeAt D z` at `w` equals both `innerFrechetNormalCone (secondOrderTangentSet D z w) 0`
and `Metric.polarCone (secondOrderTangentSet D z w)`. -/
theorem innerFrechetNormalCone_posTangentConeAt_of_isPolyhedralSet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {D : Set H} (hD : IsPolyhedralSet D) {z w : H} (hz : z ∈ D)
    (hw : w ∈ posTangentConeAt D z) :
    innerFrechetNormalCone (posTangentConeAt D z) w =
        innerFrechetNormalCone (secondOrderTangentSet D z w) 0 ∧
      innerFrechetNormalCone (posTangentConeAt D z) w =
        Metric.polarCone (secondOrderTangentSet D z w) := by
  rw [secondOrderTangentSet_of_isPolyhedralSet hD hz w]
  exact ⟨(innerFrechetNormalCone_posTangentConeAt_zero hw).symm,
    innerFrechetNormalCone_eq_polarCone_posTangentConeAt hw⟩

end PolyhedralNormals

end PolyhedralTangents

/-! ### Part 3: Polyhedral LP Attainment and Robinson Subregularity -/

section PolyhedralDualityAndErrorBounds

/-- Polyhedral LP attainment: in finite dimension, any linear functional bounded above on a nonempty
convex polyhedron attains its maximum on that polyhedron. -/
theorem exists_isMaxOn_inner_of_isConvexPolyhedron_of_bddAbove {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} (hQ : TauCeti.IsConvexPolyhedron Q) (hne : Q.Nonempty) (xStar : E)
    (hbdd : BddAbove ((fun p ↦ ⟪xStar, p⟫_ℝ) '' Q)) :
    ∃ pBar ∈ Q, IsMaxOn (fun p ↦ ⟪xStar, p⟫_ℝ) Q pBar := by
  classical
  obtain ⟨V, R, rfl⟩ := TauCeti.isConvexPolyhedron_iff_convexHull_add_hull.mp hQ
  obtain ⟨M, hM⟩ := hbdd
  have hV_ne : V.Nonempty := by
    by_contra hV_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hV_empty
    simp [hV_empty] at hne
  obtain ⟨v₀, hv₀V⟩ := hV_ne
  have hv₀_conv : v₀ ∈ convexHull ℝ (V : Set E) := subset_convexHull ℝ _ hv₀V
  have hR_le : ∀ r ∈ (PointedCone.hull ℝ (R : Set E) : Set E), ⟪xStar, r⟫_ℝ ≤ 0 := by
    intro r hr
    refine Submodule.span_induction (p := fun y _ ↦ ⟪xStar, y⟫_ℝ ≤ 0) (fun y hyR ↦ ?_)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [inner_add_right]; linarith) (fun c y _ hc ↦ by
        rw [← Nonneg.coe_smul, inner_smul_right]
        exact mul_nonpos_of_nonneg_of_nonpos c.val_nonneg hc) hr
    by_contra! hpos
    let t : ℝ := max 0 ((M - ⟪xStar, v₀⟫_ℝ + 1) / ⟪xStar, y⟫_ℝ)
    have ht_nonneg : 0 ≤ t := le_max_left _ _
    have hmem : v₀ + t • y ∈ convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E) :=
      ⟨v₀, hv₀_conv, t • y, PointedCone.smul_mem _ ht_nonneg (PointedCone.subset_hull hyR), rfl⟩
    have hleM : ⟪xStar, v₀ + t • y⟫_ℝ ≤ M := hM ⟨v₀ + t • y, hmem, rfl⟩
    rw [inner_add_right, inner_smul_right] at hleM
    have ht_ge : (M - ⟪xStar, v₀⟫_ℝ + 1) / ⟪xStar, y⟫_ℝ ≤ t := le_max_right _ _
    have hmul : M - ⟪xStar, v₀⟫_ℝ + 1 ≤ t * ⟪xStar, y⟫_ℝ := (div_le_iff₀ hpos).mp ht_ge
    linarith
  obtain ⟨pBar, hpBarV, hpBar_max⟩ :=
    Finset.exists_max_image V (fun v ↦ ⟪xStar, v⟫_ℝ) ⟨v₀, hv₀V⟩
  have hpBar_mem : pBar ∈ convexHull ℝ (V : Set E) + (PointedCone.hull ℝ (R : Set E) : Set E) :=
    ⟨pBar, subset_convexHull ℝ _ hpBarV, 0, Submodule.zero_mem _, add_zero pBar⟩
  refine ⟨pBar, hpBar_mem, fun p hp ↦ ?_⟩
  obtain ⟨v, hv, r, hr, rfl⟩ := hp
  have hv_le : ⟪xStar, v⟫_ℝ ≤ ⟪xStar, pBar⟫_ℝ := by
    have hconv_half : Convex ℝ {x : E | ⟪xStar, x⟫_ℝ ≤ ⟪xStar, pBar⟫_ℝ} := by
      intro x hx y hy a b ha hb hab
      change ⟪xStar, a • x + b • y⟫_ℝ ≤ ⟪xStar, pBar⟫_ℝ
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left hx ha
      have h2 := mul_le_mul_of_nonneg_left hy hb
      have hsum : a * ⟪xStar, pBar⟫_ℝ + b * ⟪xStar, pBar⟫_ℝ = ⟪xStar, pBar⟫_ℝ := by
        rw [← add_mul, hab, one_mul]
      linarith
    exact convexHull_min (fun x hxV ↦ hpBar_max x hxV) hconv_half hv
  have hr_le : ⟪xStar, r⟫_ℝ ≤ 0 := hR_le r hr
  change ⟪xStar, v + r⟫_ℝ ≤ ⟪xStar, pBar⟫_ℝ
  rw [inner_add_right]
  linarith

/-- Linear attainment on affine preimages of polyhedral sets: if `D` is polyhedral, `A` is
continuous affine, `Q := A ⁻¹' D` is nonempty, and `p ↦ ⟪xStar, p⟫_ℝ` is bounded above on `Q`, then
it attains its maximum on `Q`. -/
theorem exists_isMaxOn_inner_of_isPolyhedralSet_preimage_of_bddAbove {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {D : Set F} (hD : IsPolyhedralSet D) (A : E →ᴬ[ℝ] F) (xStar : E)
    (hne : (A ⁻¹' D).Nonempty) (hbdd : BddAbove ((fun p ↦ ⟪xStar, p⟫_ℝ) '' (A ⁻¹' D))) :
    ∃ pBar ∈ A ⁻¹' D, IsMaxOn (fun p ↦ ⟪xStar, p⟫_ℝ) (A ⁻¹' D) pBar := by
  classical
  obtain ⟨n, P, hP, rfl⟩ := hD
  have hQ_eq : A ⁻¹' (⋃ i, P i) = ⋃ i, A ⁻¹' P i := Set.preimage_iUnion
  rw [hQ_eq] at hne hbdd ⊢
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ (A ⁻¹' P i).Nonempty
  have hI_ne : I.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨q, hi⟩⟩⟩
  have hmax_i : ∀ i : I, ∃ p ∈ A ⁻¹' P i.val, IsMaxOn (fun p ↦ ⟪xStar, p⟫_ℝ) (A ⁻¹' P i.val) p := by
    rintro ⟨i, hi⟩
    have hne_i : (A ⁻¹' P i).Nonempty := (Finset.mem_filter.mp hi).2
    have hbdd_i : BddAbove ((fun p ↦ ⟪xStar, p⟫_ℝ) '' (A ⁻¹' P i)) :=
      hbdd.mono (Set.image_mono (Set.subset_iUnion (fun j ↦ A ⁻¹' P j) i))
    exact exists_isMaxOn_inner_of_isConvexPolyhedron_of_bddAbove ((hP i).preimage A)
      hne_i xStar hbdd_i
  choose p_i hp_i_mem hp_i_max using hmax_i
  have hI_attach_ne : I.attach.Nonempty := Finset.attach_nonempty_iff.mpr hI_ne
  obtain ⟨iBar, _, hiBar_max⟩ :=
    Finset.exists_max_image I.attach (fun i ↦ ⟪xStar, p_i i⟫_ℝ) hI_attach_ne
  refine ⟨p_i iBar, Set.mem_iUnion.mpr ⟨iBar.val, hp_i_mem iBar⟩, fun q hq ↦ ?_⟩
  obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp hq
  have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨q, hqj⟩⟩
  exact (hp_i_max ⟨j, hjI⟩ hqj).trans (hiBar_max ⟨j, hjI⟩ (Finset.mem_attach I _))

/-- **Hoffman-type polyhedral cone preimage error bound**: for a continuous linear map
`A : E →L[ℝ] F` and a finitely generated dual cone `C = {y | ∀ i, l i y ≤ 0}` cut out by
continuous linear functionals `l i : F →L[ℝ] ℝ`,
`Metric.infDist p {q | A q ∈ C} ≤ κ * Metric.infDist (A p) C` holds globally for some `κ > 0`. -/
theorem exists_polyhedral_cone_preimage_infDist_le {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
    (A : E →L[ℝ] F) (l : ι → (F →L[ℝ] ℝ)) :
    ∃ κ > (0 : ℝ), ∀ p : E,
      Metric.infDist p {q | A q ∈ {y | ∀ i, l i y ≤ 0}} ≤
        κ * Metric.infDist (A p) {y | ∀ i, l i y ≤ 0} := by
  classical
  have := Fintype.ofFinite ι
  let e := stdOrthonormalBasis ℝ E
  let a : ι → Module.Dual ℝ E := fun i ↦ -((l i).toLinearMap.comp A.toLinearMap)
  let b : Fin (Module.finrank ℝ E) → Module.Dual ℝ E := fun k ↦ (innerSL ℝ (e k)).toLinearMap
  obtain ⟨C₀, hC₀, hbound⟩ := TauCeti.exists_forall_abs_apply_sub_le_of_forall_neg_le a b
  let L : ℝ := 1 + ∑ i : ι, ‖l i‖
  have hL_pos : 0 < L :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let κ : ℝ := (Module.finrank ℝ E : ℝ) * C₀ * L + 1
  have hκ_pos : 0 < κ :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC₀) hL_pos.le) one_pos
  refine ⟨κ, hκ_pos, fun p ↦ ?_⟩
  let C : Set F := {y | ∀ i, l i y ≤ 0}
  have h0C : (0 : F) ∈ C := fun i ↦ by simp
  set d : ℝ := Metric.infDist (A p) C
  have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
  have hneg_le : ∀ i, -(L * d) ≤ a i p := fun i ↦ by
    change -(L * d) ≤ -(l i (A p))
    rw [neg_le_neg_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hyC, hyd⟩ := (Metric.infDist_lt_iff ⟨0, h0C⟩).mp
      (lt_add_of_pos_right d (div_pos hε hL_pos))
    have hli_le : ‖l i‖ ≤ L := by
      have hsum_le : ‖l i‖ ≤ ∑ j : ι, ‖l j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (l j)) (Finset.mem_univ i)
      linarith
    have hcalc : l i (A p) = l i (A p - y) + l i y := by rw [map_sub]; ring
    calc l i (A p) = l i (A p - y) + l i y := hcalc
      _ ≤ l i (A p - y) + 0 := add_le_add le_rfl (hyC i)
      _ ≤ ‖l i (A p - y)‖ := by rw [add_zero]; exact Real.le_norm_self _
      _ ≤ ‖l i‖ * ‖A p - y‖ := (l i).le_opNorm _
      _ ≤ L * dist (A p) y := by
          rw [dist_eq_norm]
          exact mul_le_mul hli_le le_rfl (norm_nonneg _) hL_pos.le
      _ ≤ L * (d + ε / L) := mul_le_mul_of_nonneg_left hyd.le hL_pos.le
      _ = L * d + ε := by field_simp [hL_pos.ne']
  obtain ⟨q, hq_cone, hq_b⟩ := hbound (L * d) (mul_nonneg hL_pos.le hd_nonneg) p hneg_le
  have hq_mem : q ∈ {q' | A q' ∈ C} := fun i ↦ by
    have hi := hq_cone i
    change 0 ≤ -(l i (A q)) at hi
    linarith
  have hnorm_pq : ‖p - q‖ ≤ κ * d := by
    have hsum : ∑ k, ⟪e k, p - q⟫_ℝ • e k = p - q := e.sum_repr' (p - q)
    calc ‖p - q‖ = ‖∑ k, ⟪e k, p - q⟫_ℝ • e k‖ := by rw [hsum]
      _ ≤ ∑ k, ‖⟪e k, p - q⟫_ℝ • e k‖ := norm_sum_le _ _
      _ = ∑ k, |b k (p - q)| := Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, e.orthonormal.1 k, mul_one]; rfl
      _ ≤ ∑ _k : Fin (Module.finrank ℝ E), C₀ * (L * d) :=
          Finset.sum_le_sum fun k _ ↦ hq_b k
      _ = (Module.finrank ℝ E : ℝ) * C₀ * L * d := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ κ * d := by
          refine mul_le_mul_of_nonneg_right ?_ hd_nonneg
          dsimp [κ]; linarith
  exact (Metric.infDist_le_dist_of_mem hq_mem).trans (by simpa [dist_eq_norm] using hnorm_pq)

private lemma exists_fin_continuousLinearMap_eq_of_isConvexPolyhedron_cone {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {C : Set F} (hC : TauCeti.IsConvexPolyhedron C) (h0 : (0 : F) ∈ C)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ y ∈ C, c • y ∈ C) :
    ∃ (n : ℕ) (l : Fin n → (F →L[ℝ] ℝ)), C = {y | ∀ i, l i y ≤ 0} := by
  rw [TauCeti.isConvexPolyhedron_iff] at hC
  obtain ⟨n, g, rfl⟩ := hC
  refine ⟨n, fun i ↦ (g i).contLinear, ?_⟩
  have hg_eq (i : Fin n) (x : F) : (g i).contLinear x + g i 0 = g i x := by
    have h := (g i).contLinear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at h
    linarith
  ext y
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hy i ↦ ?_, fun hy i ↦ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let c : ℝ := max 1 (|g i 0| / ε)
    have hc1 : 1 ≤ c := le_max_left _ _
    have hc_pos : 0 < c := by positivity
    have hcy := hcone c hc_pos.le y hy i
    have hcy' : c * (g i).contLinear y + g i 0 ≤ 0 := by
      have h := hg_eq i (c • y)
      rw [ContinuousLinearMap.map_smul, smul_eq_mul] at h
      linarith
    have hbd : |g i 0| ≤ c * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
    have hneg : -g i 0 ≤ c * ε := (neg_le_abs _).trans hbd
    have hmul : c * (g i).contLinear y ≤ c * (0 + ε) := by linarith
    exact (mul_le_mul_iff_right₀ hc_pos).mp hmul
  · have h0i : g i 0 ≤ 0 := h0 i
    linarith [hg_eq i y, hy i]

/-- Error bound for preimages of finite unions of convex polyhedral cones. -/
theorem exists_polyhedral_cone_union_preimage_infDist_le {E F ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
    (A : E →L[ℝ] F) (C : ι → Set F)
    (hC : ∀ i, TauCeti.IsConvexPolyhedron (C i))
    (h0 : ∀ i, (0 : F) ∈ C i)
    (hcone : ∀ i, ∀ c : ℝ, 0 ≤ c → ∀ y ∈ C i, c • y ∈ C i) :
    ∃ κ > (0 : ℝ), ∀ p : E,
      Metric.infDist p {q | A q ∈ ⋃ i, C i} ≤ κ * Metric.infDist (A p) (⋃ i, C i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h_empty =>
    refine ⟨1, one_pos, fun p ↦ ?_⟩
    simp [Set.iUnion_of_empty]
  | inr h_ne =>
    have := Fintype.ofFinite ι
    have hpiece : ∀ i : ι, ∃ κ > (0 : ℝ), ∀ p : E,
        Metric.infDist p {q | A q ∈ C i} ≤ κ * Metric.infDist (A p) (C i) := fun i ↦ by
      obtain ⟨n, l, hl⟩ := exists_fin_continuousLinearMap_eq_of_isConvexPolyhedron_cone
        (hC i) (h0 i) (hcone i)
      simpa [← hl] using exists_polyhedral_cone_preimage_infDist_le A l
    choose κ_i hκ_i_pos hκ_i using hpiece
    let κ : ℝ := 1 + ∑ i : ι, κ_i i
    have hκ_pos : 0 < κ := by
      have : 0 ≤ ∑ i : ι, κ_i i := Finset.sum_nonneg fun i _ ↦ (hκ_i_pos i).le
      linarith
    obtain ⟨i₀⟩ := h_ne
    have hU_ne : (⋃ i, C i).Nonempty := ⟨0, Set.mem_iUnion.mpr ⟨i₀, h0 i₀⟩⟩
    refine ⟨κ, hκ_pos, fun p ↦ ?_⟩
    rw [← div_le_iff₀' hκ_pos]
    refine Metric.le_infDist hU_ne |>.mpr fun y hy ↦ ?_
    rw [div_le_iff₀' hκ_pos]
    obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hy
    have h0_pre : (0 : E) ∈ {q | A q ∈ C i} := by simpa using h0 i
    have hsub : {q | A q ∈ C i} ⊆ {q | A q ∈ ⋃ j, C j} :=
      fun q hq ↦ Set.mem_iUnion.mpr ⟨i, hq⟩
    have hle1 : Metric.infDist p {q | A q ∈ ⋃ j, C j} ≤ Metric.infDist p {q | A q ∈ C i} :=
      Metric.infDist_le_infDist_of_subset hsub ⟨0, h0_pre⟩
    have hle2 : Metric.infDist p {q | A q ∈ C i} ≤ κ_i i * Metric.infDist (A p) (C i) := hκ_i i p
    have hκi_le : κ_i i ≤ κ := by
      have hsum : κ_i i ≤ ∑ j : ι, κ_i j :=
        Finset.single_le_sum (fun j _ ↦ (hκ_i_pos j).le) (Finset.mem_univ i)
      dsimp [κ]; linarith
    have hle3 : κ_i i * Metric.infDist (A p) (C i) ≤ κ * Metric.infDist (A p) (C i) :=
      mul_le_mul_of_nonneg_right hκi_le Metric.infDist_nonneg
    have hle4 : κ * Metric.infDist (A p) (C i) ≤ κ * dist (A p) y :=
      mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hyi) hκ_pos.le
    exact hle1.trans (hle2.trans (hle3.trans hle4))

/-- Robinson polyhedral local metric subregularity: for a polyhedral set `D`,
a continuous linear map `A : E →L[ℝ] F`, `b : F`, and `pBar : E` with `A pBar + b ∈ D`, there exist
`δ > 0` and `κ > 0` such that `Metric.infDist p {q | A q + b ∈ D} ≤ κ * Metric.infDist (A p + b) D`
for all `p ∈ Metric.ball pBar δ`. -/
theorem exists_pos_infDist_preimage_le_of_isPolyhedralSet {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set F} (hD : IsPolyhedralSet D) (A : E →L[ℝ] F) (b : F) {pBar : E}
    (hz : A pBar + b ∈ D) :
    ∃ δ > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ p ∈ Metric.ball pBar δ,
      Metric.infDist p {q | A q + b ∈ D} ≤ κ * Metric.infDist (A p + b) D := by
  classical
  obtain ⟨n, P, hP, rfl⟩ := hD
  let z : F := A pBar + b
  have hz_mem : z ∈ ⋃ i, P i := hz
  have hT_eq :
      posTangentConeAt (⋃ i, P i) z =
          ⋃ i : {i : Fin n // z ∈ P i}, posTangentConeAt (P i.val) z := by
    rw [posTangentConeAt_iUnion_finite]
    ext v
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i.val, hi⟩⟩
    by_cases hzi : z ∈ P i
    · exact ⟨⟨i, hzi⟩, hi⟩
    · rw [posTangentConeAt_of_notMem_closure (by rwa [(hP i).isClosed.closure_eq])] at hi
      exact hi.elim
  obtain ⟨κ, hκ_pos, hκ_cone⟩ := exists_polyhedral_cone_union_preimage_infDist_le A
    (fun i : {i : Fin n // z ∈ P i} ↦ posTangentConeAt (P i.val) z)
    (fun i ↦ (posTangentConeAt_of_isConvexPolyhedron (hP i.val) i.property).1)
    (fun i ↦ zero_mem_posTangentConeAt_of_mem i.property)
    (fun i _ hc _ hv ↦ smul_mem_posTangentConeAt hv hc)
  rw [← hT_eq] at hκ_cone
  obtain ⟨W, hW0, hW_open, hW_eq, _⟩ :=
    exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet
      (isPolyhedralSet_iUnion fun i ↦ isPolyhedralSet_of_isConvexPolyhedron (hP i)) hz_mem
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hW_open 0 (mem_of_mem_nhds hW0)
  let M : ℝ := ‖A‖ + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := r / (3 * M)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, κ, hκ_pos, fun p hp ↦ ?_⟩
  have hp_norm : ‖p - pBar‖ < r / (3 * M) := by simpa [δ, Metric.mem_ball, dist_eq_norm] using hp
  have hAp_z : A p + b - z = A (p - pBar) := by
    simp only [z, map_sub]; abel
  have hAp_norm : ‖A (p - pBar)‖ < r / 3 := by
    calc ‖A (p - pBar)‖ ≤ ‖A‖ * ‖p - pBar‖ := A.le_opNorm _
      _ ≤ M * ‖p - pBar‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
      _ < M * (r / (3 * M)) := mul_lt_mul_of_pos_left hp_norm hM_pos
      _ = r / 3 := by field_simp [hM_pos.ne']
  have hstep1 : Metric.infDist (A (p - pBar)) (posTangentConeAt (⋃ i, P i) z) ≤
      Metric.infDist (A p + b) (⋃ i, P i) := by
    refine Metric.le_infDist ⟨z, hz_mem⟩ |>.mpr fun y hy ↦ ?_
    by_cases hy_close : dist (A p + b) y < 2 * r / 3
    · have hyz_ball : y - z ∈ Metric.ball (0 : F) r := by
        rw [Metric.mem_ball, dist_zero_right]
        have htri : dist y z ≤ dist y (A p + b) + dist (A p + b) z := dist_triangle y (A p + b) z
        have hdz : dist (A p + b) z < r / 3 := by rwa [dist_eq_norm, hAp_z]
        rw [dist_comm] at hy_close
        rw [← dist_eq_norm]
        linarith
      have hyz_mem : y - z ∈ posTangentConeAt (⋃ i, P i) z := by
        have h1 : y - z ∈ ((fun y' ↦ y' - z) '' (⋃ i, P i)) ∩ W :=
          ⟨⟨y, hy, rfl⟩, hr_ball hyz_ball⟩
        rw [hW_eq] at h1
        exact h1.1
      have hdist_eq : dist (A (p - pBar)) (y - z) = dist (A p + b) y := by
        rw [dist_eq_norm, dist_eq_norm, ← hAp_z]
        congr 1; abel
      exact hdist_eq ▸ Metric.infDist_le_dist_of_mem hyz_mem
    · have h0_tan : (0 : F) ∈ posTangentConeAt (⋃ i, P i) z :=
        zero_mem_posTangentConeAt_of_mem hz_mem
      have hle0 : Metric.infDist (A (p - pBar)) (posTangentConeAt (⋃ i, P i) z) ≤
          dist (A (p - pBar)) 0 := Metric.infDist_le_dist_of_mem h0_tan
      rw [dist_zero_right] at hle0
      linarith
  have hstep2 : Metric.infDist p {q | A q + b ∈ ⋃ i, P i} ≤
      κ * Metric.infDist (A (p - pBar)) (posTangentConeAt (⋃ i, P i) z) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' : ℝ := min ε (r / (3 * M))
    have hε'_pos : 0 < ε' := lt_min hε hδ_pos
    have h0_pre : (0 : E) ∈ {v | A v ∈ posTangentConeAt (⋃ i, P i) z} := by
      simpa using zero_mem_posTangentConeAt_of_mem hz_mem
    obtain ⟨v, hv_tan, hv_dist⟩ := (Metric.infDist_lt_iff ⟨0, h0_pre⟩).mp
      (lt_add_of_pos_right _ hε'_pos)
    have hinf_le : Metric.infDist (p - pBar) {v | A v ∈ posTangentConeAt (⋃ i, P i) z} ≤
        ‖p - pBar‖ := by
      simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem h0_pre
    have hv_norm : ‖v‖ < r / M := by
      calc ‖v‖ ≤ ‖v - (p - pBar)‖ + ‖p - pBar‖ := by
            simpa [sub_add_cancel] using norm_add_le (v - (p - pBar)) (p - pBar)
        _ = dist (p - pBar) v + ‖p - pBar‖ := by rw [dist_eq_norm, norm_sub_rev]
        _ < (Metric.infDist (p - pBar) {v | A v ∈ posTangentConeAt (⋃ i, P i) z} + ε') +
            r / (3 * M) := add_lt_add hv_dist hp_norm
        _ ≤ (r / (3 * M) + r / (3 * M)) + r / (3 * M) := by
            gcongr
            · exact hinf_le.trans hp_norm.le
            · exact min_le_right _ _
        _ = r / M := by field_simp; ring
    have hAv_ball : A v ∈ Metric.ball (0 : F) r := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
        _ < M * (r / M) := mul_lt_mul_of_pos_left hv_norm hM_pos
        _ = r := by field_simp [hM_pos.ne']
    have hAv_D : z + A v ∈ ⋃ i, P i := by
      have h1 : A v ∈ posTangentConeAt (⋃ i, P i) z ∩ W := ⟨hv_tan, hr_ball hAv_ball⟩
      rw [← hW_eq] at h1
      obtain ⟨y, hy, hyz⟩ := h1.1
      have heq : z + A v = y := by
        have hyz' : y - z = A v := hyz
        rw [← hyz', add_sub_cancel]
      exact heq ▸ hy
    have hq_mem : pBar + v ∈ {q | A q + b ∈ ⋃ i, P i} := by
      simpa [z, map_add, add_assoc, add_left_comm, add_comm] using hAv_D
    have hdist_q : Metric.infDist p {q | A q + b ∈ ⋃ i, P i} ≤ dist (p - pBar) v := by
      have h1 := Metric.infDist_le_dist_of_mem (x := p) hq_mem
      have hdeq : dist p (pBar + v) = dist (p - pBar) v := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1; abel
      exact hdeq ▸ h1
    have hcone_bd := hκ_cone (p - pBar)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    linarith
  exact hstep2.trans (mul_le_mul_of_nonneg_left hstep1 hκ_pos.le)

end PolyhedralDualityAndErrorBounds

/-! ### Part 4: Nontrivial Witnesses -/

section Witnesses

private lemma isConvexPolyhedron_coord_eq_zero (k : Fin 2) :
    TauCeti.IsConvexPolyhedron {u : EuclideanSpace ℝ (Fin 2) | u k = 0} := by
  let g0 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k).toContinuousAffineMap
  let g1 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    (-PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k).toContinuousAffineMap
  have hg0 (u : EuclideanSpace ℝ (Fin 2)) : g0 u = u k := rfl
  have hg1 (u : EuclideanSpace ℝ (Fin 2)) : g1 u = -u k := rfl
  have hset : {u : EuclideanSpace ℝ (Fin 2) | u k = 0} =
      {u : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, ![g0, g1] i u ≤ 0} := by
    ext u
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hg0, hg1, neg_nonpos]
    exact ⟨fun hu ↦ ⟨hu.le, hu.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall ![g0, g1]

/-- Positive polyhedral-set witness: `coordAxesSet` in `EuclideanSpace ℝ (Fin 2)` is polyhedral. -/
theorem isPolyhedralSet_coordAxesSet : IsPolyhedralSet coordAxesSet := by
  refine ⟨2, ![{u : EuclideanSpace ℝ (Fin 2) | u 0 = 0}, {u : EuclideanSpace ℝ (Fin 2) | u 1 = 0}],
    fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact isConvexPolyhedron_coord_eq_zero 0
    · exact isConvexPolyhedron_coord_eq_zero 1
  · ext u
    simp only [mem_coordAxesSet_iff, Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_ofPred_eq]

/-- Negative polyhedral-set witness: `parabolaEpiSet` fails local tangent-cone exactness
at `0`, hence is not a polyhedral set. -/
theorem not_isPolyhedralSet_parabolaEpiSet : ¬ IsPolyhedralSet parabolaEpiSet := by
  intro hpoly
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ parabolaEpiSet := by simp
  have he0_tan : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      posTangentConeAt parabolaEpiSet 0 :=
    mem_posTangentConeAt_of_mem_secondOrderTangentSet
      two_smul_single_one_mem_secondOrderTangentSet_parabolaEpiSet
  obtain ⟨W, hW0, hW_open, hW_eq, _⟩ :=
    exists_nhds_zero_inter_posTangentConeAt_eq_of_isPolyhedralSet hpoly h0_mem
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hW_open 0 (mem_of_mem_nhds hW0)
  let t : ℝ := r / 2
  have ht_pos : 0 < t := half_pos hr
  let v : EuclideanSpace ℝ (Fin 2) := t • EuclideanSpace.single 0 1
  have hv_tan : v ∈ posTangentConeAt parabolaEpiSet 0 :=
    smul_mem_posTangentConeAt he0_tan ht_pos.le
  have hv_ball : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0, mul_one]
    exact half_lt_self hr
  have hv_mem : v ∈ ((fun y ↦ y - 0) '' parabolaEpiSet) ∩ W := by
    rw [hW_eq]
    exact ⟨hv_tan, hr_ball hv_ball⟩
  obtain ⟨y, hy, hy0⟩ := hv_mem.1
  have hyv : y = v := by simpa using hy0
  rw [hyv, mem_parabolaEpiSet_iff] at hy
  have hv0 : v 0 = t := by simp [v]
  have hv1 : v 1 = 0 := by simp [v]
  rw [hv0, hv1] at hy
  nlinarith [sq_pos_of_pos ht_pos]

/-- Active polyhedral LP attainment witness on `EuclideanSpace ℝ (Fin 2)`: maximizing `⟪(1, 1), p⟫`
over the affine preimage `(· + e₀) ⁻¹' (coordAxesSet ∩ {u | u 0 ≤ 2 ∧ u 1 ≤ 2})` attains its
maximum. -/
theorem exists_isMaxOn_inner_polyhedral_witness :
    let box : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 ≤ 2 ∧ u 1 ≤ 2}
    let D : Set (EuclideanSpace ℝ (Fin 2)) := coordAxesSet ∩ box
    let A : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousAffineMap.id ℝ _ + ContinuousAffineMap.const ℝ _ (EuclideanSpace.single 0 1)
    let xStar : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    ∃ pBar ∈ A ⁻¹' D, IsMaxOn (fun p ↦ ⟪xStar, p⟫_ℝ) (A ⁻¹' D) pBar ∧ pBar ≠ 0 := by
  intro box D A xStar
  let g0 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ _ 2
  let g1 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ _ 2
  have hg0 (u : EuclideanSpace ℝ (Fin 2)) : g0 u = u 0 - 2 := rfl
  have hg1 (u : EuclideanSpace ℝ (Fin 2)) : g1 u = u 1 - 2 := rfl
  have hbox_poly : TauCeti.IsConvexPolyhedron box := by
    have hset : box = {u : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, ![g0, g1] i u ≤ 0} := by
      ext u
      simp only [box, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hg0, hg1, sub_nonpos]
    rw [hset]
    exact TauCeti.isConvexPolyhedron_setOf_forall ![g0, g1]
  have hD_poly : IsPolyhedralSet D :=
    isPolyhedralSet_coordAxesSet.inter (isPolyhedralSet_of_isConvexPolyhedron hbox_poly)
  have hne : (A ⁻¹' D).Nonempty := ⟨0, by simp [D, box, A, mem_coordAxesSet_iff]⟩
  have hbdd : BddAbove ((fun p ↦ ⟪xStar, p⟫_ℝ) '' (A ⁻¹' D)) := by
    refine ⟨3, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp_box : A p ∈ box := hp.2
    have hp0 : p 0 + 1 ≤ 2 := by simpa [A] using hp_box.1
    have hp1 : p 1 ≤ 2 := by simpa [A] using hp_box.2
    have hinner : ⟪xStar, p⟫_ℝ = p 0 + p 1 := by
      simp [xStar, inner_add_left, EuclideanSpace.inner_single_left]
    linarith
  obtain ⟨pBar, hpBar_mem, hpBar_max⟩ :=
    exists_isMaxOn_inner_of_isPolyhedralSet_preimage_of_bddAbove hD_poly A xStar hne hbdd
  have he0_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ A ⁻¹' D := by
    refine ⟨Or.inr (by simp [A]), ?_⟩
    simp only [box, Set.mem_ofPred_eq]
    exact ⟨by simp [A]; norm_num, by simp [A]⟩
  have hpBar_ne : pBar ≠ 0 := by
    intro h0
    have hge : ⟪xStar, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ ≤ ⟪xStar, pBar⟫_ℝ :=
      hpBar_max he0_mem
    have hval0 : ⟪xStar, (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := inner_zero_right _
    have hval1 : ⟪xStar, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
      simp [xStar, inner_add_left, EuclideanSpace.inner_single_left]
    rw [h0, hval0, hval1] at hge
    linarith
  exact ⟨pBar, hpBar_mem, hpBar_max, hpBar_ne⟩

/-- Active Robinson subregularity witness on `EuclideanSpace ℝ (Fin 2)` for the nonconvex
polyhedral set `coordAxesSet` and a non-surjective linear map `A : u ↦ u 0 • (e₀ + e₁)`. -/
theorem exists_pos_infDist_preimage_le_coordAxesSet_witness :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight
        (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
    let b : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    ∃ δ > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
      Metric.infDist p {q | A q + b ∈ coordAxesSet} ≤
        κ * Metric.infDist (A p + b) coordAxesSet := by
  intro A b
  have hz : A 0 + b ∈ coordAxesSet := by
    rw [map_zero, zero_add]
    exact Or.inr (by simp [b])
  exact exists_pos_infDist_preimage_le_of_isPolyhedralSet isPolyhedralSet_coordAxesSet A b hz

end Witnesses

end VariationalAnalysis
