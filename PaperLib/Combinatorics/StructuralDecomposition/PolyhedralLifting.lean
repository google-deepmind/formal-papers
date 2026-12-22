module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralSkeleton
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralMap

import PaperLib.Geometry.Convex.Polar
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Dual-Symmetric Polyhedral Realization and Degree-3 Vertex Slicing

Proves the geometric lifting half of Steinitz's polyhedral realization theorem via a dual-symmetric
realization predicate (`SimpleGraph.RealizesMap`):

1. **Exact Polar Duality** (`RealizesMap.dual`): swapping vertex coordinates and face normals turns
   a realization of `M` into a realization of `M.dual` in four lines.
2. **Bipolarity** (`realizesMap_of_bipolar`): the primal half-space description automatically
   implies the dual half-space description via `InnerProductSpace.oneSidedPolar_oneSidedPolar` and
   Hahn–Banach separation.
3. **Tetrahedron Base Case** (`realizesMap_of_card_four`): every $4$-vertex `PolyhedralMap` is
   realized by the regular tetrahedron `{(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)}`.
4. **Unified Degree-$3$ Vertex Slicing** (`realizesMap_of_isDeg3Slice`): lifts a realization across
   any degree-$3$ vertex-slicing step (`IsDeg3Slice`, covering Cases $0, 1, 2, 3$ simultaneously)
   with exact integer weights $c_i \in \{1, 2\}$ and zero perturbation or matrix inversion.
5. **1-Skeleton Extraction** (`RealizesMap.isPolyhedralRealizable`): every realized `PolyhedralMap`
   yields a convex $3$-polytope whose $1$-skeleton is isomorphic to `M.graph`.
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralLifting

open scoped RealInnerProductSpace

/-- Real Euclidean $3$-space abbreviation used throughout polyhedral realization proofs. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Equivalence identifying faces of `M.dual` with vertices of `M`. -/
def PolyhedralMap.dualFaceEquiv {D : Type} [Fintype D] (M : PolyhedralMap D) :
    M.dual.Face ≃ M.Vert :=
  Equiv.cast (congrArg dartVert M.dual_faceRot)

@[simp]
theorem PolyhedralMap.dualFaceEquiv_faceOf {D : Type} [Fintype D] (M : PolyhedralMap D) (d : D) :
    M.dualFaceEquiv (M.dual.faceOf d) = M.vertOf d := by
  have h : ∀ {ρ₁ ρ₂ : Equiv.Perm D} (hEq : ρ₁ = ρ₂),
      Equiv.cast (congrArg dartVert hEq) (dartVertMk ρ₁ d) = dartVertMk ρ₂ d := by
    rintro ρ _ rfl; rfl
  exact h M.dual_faceRot

@[simp]
theorem PolyhedralMap.dual_incident_iff {D : Type} [Fintype D] (M : PolyhedralMap D)
    (y : M.Face) (x : M.dual.Face) :
    M.dual.Incident y x ↔ M.Incident (M.dualFaceEquiv x) y := by
  constructor
  · rintro ⟨d, hdy, hdx⟩
    exact ⟨d, by rw [← M.dualFaceEquiv_faceOf d, hdx], hdy⟩
  · rintro ⟨d, hdx, hdy⟩
    exact ⟨d, hdy, M.dualFaceEquiv.injective (by rw [M.dualFaceEquiv_faceOf d, hdx])⟩

/-- **Dual-Symmetric Polyhedral Realization**: a combinatorial map `M` is realized in $\mathbb{R}^3$
by vertex positions `v` and face normals `f` when `⟪v x, f y⟫ = 1` on incident pairs,
`⟪v x, f y⟫ < 1` on non-incident pairs, and both primal and dual convex hulls equal their
respective half-space intersections. -/
def RealizesMap {D : Type} [Fintype D] (M : PolyhedralMap D) : Prop :=
  ∃ (v : M.Vert → EuclideanSpace ℝ (Fin 3)) (f : M.Face → EuclideanSpace ℝ (Fin 3)),
    (∀ x y, M.Incident x y → ⟪v x, f y⟫ = 1) ∧
    (∀ x y, ¬ M.Incident x y → ⟪v x, f y⟫ < 1) ∧
    convexHull ℝ (Set.range v) =
      {p : EuclideanSpace ℝ (Fin 3) | ∀ y : M.Face, ⟪p, f y⟫ ≤ 1} ∧
    convexHull ℝ (Set.range f) =
      {q : EuclideanSpace ℝ (Fin 3) | ∀ x : M.Vert, ⟪v x, q⟫ ≤ 1}

/-- Definitional unfolding of `SimpleGraph.RealizesMap`. -/
theorem realizesMap_def {D : Type} [Fintype D] (M : PolyhedralMap D) :
    RealizesMap M =
      ∃ (v : M.Vert → EuclideanSpace ℝ (Fin 3)) (f : M.Face → EuclideanSpace ℝ (Fin 3)),
        (∀ x y, M.Incident x y → ⟪v x, f y⟫ = 1) ∧
        (∀ x y, ¬ M.Incident x y → ⟪v x, f y⟫ < 1) ∧
        convexHull ℝ (Set.range v) =
          {p : EuclideanSpace ℝ (Fin 3) | ∀ y : M.Face, ⟪p, f y⟫ ≤ 1} ∧
        convexHull ℝ (Set.range f) =
          {q : EuclideanSpace ℝ (Fin 3) | ∀ x : M.Vert, ⟪v x, q⟫ ≤ 1} := rfl

/-- **Exact Polar Duality**: a dual-symmetric realization of `M` yields a dual-symmetric realization
of `M.dual` by swapping vertex positions and face normals. -/
theorem RealizesMap.dual {D : Type} [Fintype D] {M : PolyhedralMap D} (h : RealizesMap M) :
    RealizesMap M.dual := by
  rcases h with ⟨v, f, hinc, hninc, hP, hQ⟩
  refine ⟨f, fun x ↦ v (M.dualFaceEquiv x), ?_, ?_, ?_, ?_⟩
  · intro y x hyx
    rw [real_inner_comm]
    exact hinc (M.dualFaceEquiv x) y ((M.dual_incident_iff y x).mp hyx)
  · intro y x hyx
    rw [real_inner_comm]
    exact hninc (M.dualFaceEquiv x) y (fun hI ↦ hyx ((M.dual_incident_iff y x).mpr hI))
  · change convexHull ℝ (Set.range (f : M.Face → EuclideanSpace ℝ (Fin 3))) = _
    rw [hQ]
    ext q
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hq x; rw [real_inner_comm]; exact hq (M.dualFaceEquiv x)
    · intro hq x
      have := hq (M.dualFaceEquiv.symm x)
      rw [Equiv.apply_symm_apply, real_inner_comm] at this
      exact this
  · have hrange : Set.range (fun x : M.dual.Face ↦ v (M.dualFaceEquiv x)) = Set.range v := by
      ext p
      simp only [Set.mem_range]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨M.dualFaceEquiv x, hx⟩,
        fun ⟨x, hx⟩ ↦ ⟨M.dualFaceEquiv.symm x, by rwa [Equiv.apply_symm_apply]⟩⟩
    rw [hrange, hP]
    ext p
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun hp y ↦ by rw [real_inner_comm]; exact hp y,
      fun hp y ↦ by rw [real_inner_comm]; exact hp y⟩

/-- **Bipolarity Helper**: the primal realization axioms `(A1)–(A3)` automatically imply the dual
half-space equality `(A4)` via the one-sided Hilbert bipolar theorem and Hahn–Banach separation.
-/
private theorem realizesMap_of_bipolar {D : Type} [Fintype D] {M : PolyhedralMap D}
    (v : M.Vert → E3) (f : M.Face → E3)
    (hinc : ∀ x y, M.Incident x y → ⟪v x, f y⟫ = 1)
    (hninc : ∀ x y, ¬ M.Incident x y → ⟪v x, f y⟫ < 1)
    (hP : convexHull ℝ (Set.range v) = {p : E3 | ∀ y : M.Face, ⟪p, f y⟫ ≤ 1}) :
    RealizesMap M := by
  refine ⟨v, f, hinc, hninc, hP, ?_⟩
  have hfinV : Finite M.Vert := Quotient.finite _
  have hfinF : Finite M.Face := Quotient.finite _
  have hP_polar : convexHull ℝ (Set.range v) = InnerProductSpace.oneSidedPolar (Set.range f) := by
    rw [hP]
    ext p
    simp only [Set.mem_ofPred_eq, InnerProductSpace.mem_oneSidedPolar, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun h y ↦ by rw [real_inner_comm]; exact h y,
      fun h y ↦ by rw [real_inner_comm]; exact h y⟩
  have hQ_closed : IsClosed (convexHull ℝ (Set.range f)) :=
    ((Set.finite_range f).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have h0_mem : (0 : E3) ∈ convexHull ℝ (Set.range f) := by
    by_contra h0
    obtain ⟨ℓ, c, hlt0, hltQ⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ (Set.range f)) hQ_closed h0
    let u : E3 := (InnerProductSpace.toDual ℝ E3).symm ℓ
    have hu_eq : ∀ z : E3, ℓ z = ⟪u, z⟫ := fun z ↦ by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
        LinearIsometryEquiv.apply_symm_apply]
    have hc_pos : 0 < c := by simpa only [map_zero] using hlt0
    have hf_pos : ∀ y : M.Face, 0 < ⟪u, f y⟫ := fun y ↦ by
      have h1 := hltQ (f y) (subset_convexHull ℝ _ ⟨y, rfl⟩); rw [hu_eq] at h1; linarith
    have hu_ne : u ≠ 0 := by
      obtain ⟨d⟩ := M.nonempty_dart
      have hpos := hf_pos (M.faceOf d)
      intro h0u; rw [h0u, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
    have hray : ∀ t : ℝ, 0 ≤ t → (-t) • u ∈ convexHull ℝ (Set.range v) := by
      intro t ht
      rw [hP]; intro y; rw [real_inner_smul_left]
      have := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hf_pos y).le; linarith
    have hbdd : Bornology.IsBounded (convexHull ℝ (Set.range v)) :=
      ((Set.finite_range v).isCompact_convexHull (𝕜 := ℝ)).isBounded
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E3)
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let t : ℝ := (max R 0 + 1) / ‖u‖
    have ht0 : 0 ≤ t := div_nonneg (by positivity) hunorm.le
    have hmem := hR (hray t ht0)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg ht0, div_mul_cancel₀ _ hunorm.ne'] at hmem
    linarith [le_max_left R 0]
  have hins : convexHull ℝ (insert (0 : E3) (Set.range f)) = convexHull ℝ (Set.range f) :=
    le_antisymm
      (convexHull_min (Set.insert_subset h0_mem (subset_convexHull ℝ _))
        (convex_convexHull ℝ _))
      (convexHull_mono (Set.subset_insert 0 _))
  have hcl : closure (convexHull ℝ (insert (0 : E3) (Set.range f))) =
      convexHull ℝ (Set.range f) := by
    rw [hins, hQ_closed.closure_eq]
  have hpol : InnerProductSpace.oneSidedPolar (convexHull ℝ (Set.range v)) =
      convexHull ℝ (Set.range f) := by
    rw [hP_polar, InnerProductSpace.oneSidedPolar_oneSidedPolar, hcl]
  rw [InnerProductSpace.oneSidedPolar_convexHull] at hpol
  rw [← hpol]
  ext q
  simp only [InnerProductSpace.mem_oneSidedPolar, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, Set.mem_ofPred_eq]

/-! ### 1. Combinatorial Helpers on `PolyhedralMap` -/

/-- Every vertex of `M` has an incident face that is not incident to a given distinct vertex. -/
private theorem exists_incident_face_not_incident {D : Type} [Fintype D] (M : PolyhedralMap D)
    {x₁ x₂ : M.Vert} (hne : x₁ ≠ x₂) :
    ∃ y : M.Face, M.Incident x₁ y ∧ ¬ M.Incident x₂ y := by
  classical
  have hdeg : 3 ≤ M.degree x₁ := M.three_le_degree x₁
  let S : Finset D := Finset.univ.filter fun d : D ↦ M.vertOf d = x₁
  have hS_card : S.card = M.degree x₁ := by
    rw [M.degree_def, ← Set.ncard_coe_finset]
    congr 1; ext d; simp [S]
  have hS3 : 3 ≤ S.card := by omega
  obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  have hv1 : M.vertOf d₁ = x₁ := (Finset.mem_filter.mp hd₁).2
  have hv2 : M.vertOf d₂ = x₁ := (Finset.mem_filter.mp hd₂).2
  have hv3 : M.vertOf d₃ = x₁ := (Finset.mem_filter.mp hd₃).2
  have hf12 : M.faceOf d₁ ≠ M.faceOf d₂ := fun h ↦
    h12 (M.same_vert_same_face_eq (hv1.trans hv2.symm) h)
  have hf13 : M.faceOf d₁ ≠ M.faceOf d₃ := fun h ↦
    h13 (M.same_vert_same_face_eq (hv1.trans hv3.symm) h)
  have hf23 : M.faceOf d₂ ≠ M.faceOf d₃ := fun h ↦
    h23 (M.same_vert_same_face_eq (hv2.trans hv3.symm) h)
  by_contra hno
  push Not at hno
  have h2_1 : M.Incident x₂ (M.faceOf d₁) := hno _ ⟨d₁, hv1, rfl⟩
  have h2_2 : M.Incident x₂ (M.faceOf d₂) := hno _ ⟨d₂, hv2, rfl⟩
  have h2_3 : M.Incident x₂ (M.faceOf d₃) := hno _ ⟨d₃, hv3, rfl⟩
  obtain ⟨e₁, he₁u, he₁v, he₁f⟩ := M.exists_shared_edge_of_two_common_verts hf12 hne
    ⟨d₁, hv1, rfl⟩ ⟨d₂, hv2, rfl⟩ h2_1 h2_2
  obtain ⟨e₂, he₂u, he₂v, he₂f⟩ := M.exists_shared_edge_of_two_common_verts hf13 hne
    ⟨d₁, hv1, rfl⟩ ⟨d₃, hv3, rfl⟩ h2_1 h2_3
  have heq : e₁ = e₂ := M.no_parallel e₁ e₂
    (M.vertOf_eq_iff.mp (he₁u.trans he₂u.symm)) (M.vertOf_eq_iff.mp (he₁v.trans he₂v.symm))
  subst heq
  rcases he₁f with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₂f with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hf23 (h2.symm.trans h4)
  · exact hf13 (h1.symm.trans h3)
  · exact hf12 (h3.symm.trans h1)
  · exact hf23 (h1.symm.trans h3)

/-- Every face of `M` misses at least one vertex of `M`. -/
private theorem exists_vert_not_incident_face {D : Type} [Fintype D] (M : PolyhedralMap D)
    (y : M.Face) : ∃ x : M.Vert, ¬ M.Incident x y := by
  classical
  obtain ⟨d, hd⟩ := Quotient.exists_rep y
  have hdy : M.faceOf d = y := hd
  let y' : M.Face := M.faceOf (M.inv d)
  have hyy' : y ≠ y' := fun h ↦ M.dual_no_loops d (M.faceOf_eq_iff.mp (hdy.trans h))
  let S : Finset D := Finset.univ.filter fun e : D ↦ M.faceOf e = y'
  have hS_card : S.card = M.faceSize y' := by
    rw [M.faceSize_def, ← Set.ncard_coe_finset]
    congr 1; ext e; simp [S]
  have hS3 : 3 ≤ S.card := by have := M.three_le_faceSize y'; omega
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  have hf1 : M.faceOf e₁ = y' := (Finset.mem_filter.mp he₁).2
  have hf2 : M.faceOf e₂ = y' := (Finset.mem_filter.mp he₂).2
  have hf3 : M.faceOf e₃ = y' := (Finset.mem_filter.mp he₃).2
  have hv12 : M.vertOf e₁ ≠ M.vertOf e₂ := fun h ↦
    h12 (M.same_vert_same_face_eq h (hf1.trans hf2.symm))
  have hv13 : M.vertOf e₁ ≠ M.vertOf e₃ := fun h ↦
    h13 (M.same_vert_same_face_eq h (hf1.trans hf3.symm))
  have hv23 : M.vertOf e₂ ≠ M.vertOf e₃ := fun h ↦
    h23 (M.same_vert_same_face_eq h (hf2.trans hf3.symm))
  by_contra hall
  push Not at hall
  rcases M.common_verts_subsingleton_or_pair hyy' (hall (M.vertOf e₁)) ⟨e₁, rfl, hf1⟩
      (hall (M.vertOf e₂)) ⟨e₂, rfl, hf2⟩ (hall (M.vertOf e₃)) ⟨e₃, rfl, hf3⟩ with
      h | h | h
  · exact hv12 h
  · exact hv13 h
  · exact hv23 h

/-- Every face of `M` is incident to at least $3$ distinct vertices. -/
private theorem exists_third_vert_incident_face {D : Type} [Fintype D] (M : PolyhedralMap D)
    (y : M.Face) (x₁ x₂ : M.Vert) :
    ∃ x₃ : M.Vert, M.Incident x₃ y ∧ x₃ ≠ x₁ ∧ x₃ ≠ x₂ := by
  classical
  let S : Finset D := Finset.univ.filter fun e : D ↦ M.faceOf e = y
  have hS_card : S.card = M.faceSize y := by
    rw [M.faceSize_def, ← Set.ncard_coe_finset]
    congr 1; ext e; simp [S]
  have hS3 : 3 ≤ S.card := by have := M.three_le_faceSize y; omega
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < S.card)
  have hf1 : M.faceOf e₁ = y := (Finset.mem_filter.mp he₁).2
  have hf2 : M.faceOf e₂ = y := (Finset.mem_filter.mp he₂).2
  have hf3 : M.faceOf e₃ = y := (Finset.mem_filter.mp he₃).2
  have hv12 : M.vertOf e₁ ≠ M.vertOf e₂ := fun h ↦
    h12 (M.same_vert_same_face_eq h (hf1.trans hf2.symm))
  have hv13 : M.vertOf e₁ ≠ M.vertOf e₃ := fun h ↦
    h13 (M.same_vert_same_face_eq h (hf1.trans hf3.symm))
  have hv23 : M.vertOf e₂ ≠ M.vertOf e₃ := fun h ↦
    h23 (M.same_vert_same_face_eq h (hf2.trans hf3.symm))
  by_cases h1 : M.vertOf e₁ ≠ x₁ ∧ M.vertOf e₁ ≠ x₂
  · exact ⟨M.vertOf e₁, ⟨e₁, rfl, hf1⟩, h1.1, h1.2⟩
  · by_cases h2 : M.vertOf e₂ ≠ x₁ ∧ M.vertOf e₂ ≠ x₂
    · exact ⟨M.vertOf e₂, ⟨e₂, rfl, hf2⟩, h2.1, h2.2⟩
    · refine ⟨M.vertOf e₃, ⟨e₃, rfl, hf3⟩, ?_, ?_⟩ <;> push Not at h1 h2 <;> intro h3
      · by_cases h1a : M.vertOf e₁ = x₁
        · exact hv13 (h1a.trans h3.symm)
        · by_cases h2a : M.vertOf e₂ = x₁
          · exact hv23 (h2a.trans h3.symm)
          · exact hv12 ((h1 h1a).trans (h2 h2a).symm)
      · by_cases h1a : M.vertOf e₁ = x₁
        · by_cases h2a : M.vertOf e₂ = x₁
          · exact hv12 (h1a.trans h2a.symm)
          · exact hv23 ((h2 h2a).trans h3.symm)
        · exact hv13 ((h1 h1a).trans h3.symm)

/-! ### 2. Tetrahedron Base Case (`Nat.card M.Vert = 4`) -/

/-- Explicit regular tetrahedron vertex coordinates in $\mathbb{R}^3$. -/
private def tetVert (i : Fin 4) : E3 :=
  match i with
  | ⟨0, _⟩ => !₂[(1 : ℝ), 1, 1]
  | ⟨1, _⟩ => !₂[(1 : ℝ), -1, -1]
  | ⟨2, _⟩ => !₂[(-1 : ℝ), 1, -1]
  | ⟨3, _⟩ => !₂[(-1 : ℝ), -1, 1]

private theorem inner_tetVert_neg (i j : Fin 4) :
    ⟪tetVert i, -tetVert j⟫ = if i = j then -3 else 1 := by
  rw [inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;>
    simp [tetVert, dotProduct, Fin.sum_univ_three] <;> norm_num

private theorem convexHull_tetVert :
    convexHull ℝ (Set.range tetVert) = {p : E3 | ∀ j : Fin 4, ⟪p, -tetVert j⟫ ≤ 1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩ j
      rw [inner_tetVert_neg]
      split_ifs <;> norm_num
    · intro p hp q hq a b ha hb hab j
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [hp j, hq j]
  · intro p hp
    have h0 : -(p 0 + p 1 + p 2) ≤ 1 := by
      have h := hp 0
      rw [inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct] at h
      simp [tetVert, dotProduct, Fin.sum_univ_three] at h
      linarith
    have h1 : -(p 0 - p 1 - p 2) ≤ 1 := by
      have h := hp 1
      rw [inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct] at h
      simp [tetVert, dotProduct, Fin.sum_univ_three] at h
      linarith
    have h2 : -(-p 0 + p 1 - p 2) ≤ 1 := by
      have h := hp 2
      rw [inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct] at h
      simp [tetVert, dotProduct, Fin.sum_univ_three] at h
      linarith
    have h3 : -(-p 0 - p 1 + p 2) ≤ 1 := by
      have h := hp 3
      rw [inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct] at h
      simp [tetVert, dotProduct, Fin.sum_univ_three] at h
      linarith
    let w : Fin 4 → ℝ := ![
      (1 + p 0 + p 1 + p 2) / 4,
      (1 + p 0 - p 1 - p 2) / 4,
      (1 - p 0 + p 1 - p 2) / 4,
      (1 - p 0 - p 1 + p 2) / 4]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := fun i _ ↦ by
      fin_cases i <;> dsimp [w] <;> linarith
    have hw1 : ∑ i : Fin 4, w i = 1 := by
      simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hcomb : (Finset.univ : Finset (Fin 4)).centerMass w tetVert = p := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      ext k
      fin_cases k <;>
        simp [Fin.sum_univ_four, w, tetVert] <;> ring
    rw [← hcomb]
    exact Finset.centerMass_mem_convexHull _ hw0 (by rw [hw1]; exact zero_lt_one)
      (fun i _ ↦ ⟨i, rfl⟩)

/-- **Tetrahedron Base Case**: every $4$-vertex `PolyhedralMap` admits a dual-symmetric
realization in $\mathbb{R}^3$. -/
theorem realizesMap_of_card_four {D : Type} [Fintype D] (M : PolyhedralMap D)
    (h4 : Nat.card M.Vert = 4) : RealizesMap M := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  have hV4 : Fintype.card M.Vert = 4 := by rwa [← Nat.card_eq_fintype_card]
  -- Every vertex has degree 3, so |D| = 12, hence |Face| = 4 and every face has size 3
  have hdeg3 : ∀ x : M.Vert, M.degree x = 3 := fun x ↦ by
    have hge := M.three_le_degree x
    let S : Finset D := Finset.univ.filter fun d : D ↦ M.vertOf d = x
    have hS : S.card = M.degree x := by
      rw [M.degree_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp [S]
    let f : D → M.Vert := fun d ↦ M.vertOf (M.inv d)
    have hinj : Set.InjOn f S := fun d₁ hd₁ d₂ hd₂ hEq ↦
      M.no_parallel d₁ d₂
        (M.vertOf_eq_iff.mp
          ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm))
        (M.vertOf_eq_iff.mp hEq)
    have hsub : S.image f ⊆ Finset.univ.erase x := by
      intro u hu
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      have hdx := (Finset.mem_filter.mp hd).2
      rw [← hdx]
      exact M.vertOf_inv_ne d
    have hle : S.card ≤ 3 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, hV4] at h1
      exact h1
    omega
  have hD12 : Fintype.card D = 12 := by
    have hpart : ∑ x : M.Vert, (Finset.univ.filter fun d : D ↦ M.vertOf d = x).card =
        Fintype.card D := by
      rw [← Finset.card_biUnion]
      · congr 1; ext d; simp
      · intro x _ y _ hxy
        simp only [Function.onFun, Finset.disjoint_left]
        intro d hdx hdy
        exact hxy ((Finset.mem_filter.mp hdx).2.symm.trans (Finset.mem_filter.mp hdy).2)
    have hsum : ∑ x : M.Vert, (Finset.univ.filter fun d : D ↦ M.vertOf d = x).card = 12 := by
      have heq : ∀ x : M.Vert,
          (Finset.univ.filter fun d : D ↦ M.vertOf d = x).card = 3 := fun x ↦ by
        rw [← hdeg3 x, M.degree_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp
      simp [heq, hV4]
    omega
  -- Every face y has a unique non-incident vertex opp y
  have hface_card_le : ∀ y : M.Face,
      (Finset.univ.filter fun x : M.Vert ↦ M.Incident x y).card = M.faceSize y := fun y ↦ by
    let S : Finset D := Finset.univ.filter fun d : D ↦ M.faceOf d = y
    have hS : S.card = M.faceSize y := by
      rw [M.faceSize_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp [S]
    have himg : S.image M.vertOf = Finset.univ.filter fun x : M.Vert ↦ M.Incident x y := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨d, hdy, hdx⟩ ↦ ⟨d, hdx, hdy⟩,
        fun ⟨d, hdx, hdy⟩ ↦ ⟨d, hdy, hdx⟩⟩
    have hinj : Set.InjOn M.vertOf S := fun d₁ hd₁ d₂ hd₂ hEq ↦
      M.same_vert_same_face_eq hEq
        ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm)
    rw [← himg, Finset.card_image_of_injOn hinj, hS]
  have hf3 : ∀ y : M.Face, M.faceSize y = 3 := fun y ↦ by
    have hge := M.three_le_faceSize y
    obtain ⟨x₀, hx₀⟩ := exists_vert_not_incident_face M y
    have hsub : (Finset.univ.filter fun x : M.Vert ↦ M.Incident x y) ⊆
        Finset.univ.erase x₀ := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun hEq ↦ hx₀ (hEq ▸ (Finset.mem_filter.mp hx).2),
        Finset.mem_univ _⟩
    have hle := Finset.card_le_card hsub
    rw [hface_card_le y, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, hV4]
      at hle
    omega
  have hF4 : Fintype.card M.Face = 4 := by
    have hpart : ∑ y : M.Face, (Finset.univ.filter fun d : D ↦ M.faceOf d = y).card =
        Fintype.card D := by
      rw [← Finset.card_biUnion]
      · congr 1; ext d; simp
      · intro y₁ _ y₂ _ h12
        simp only [Function.onFun, Finset.disjoint_left]
        intro d hd1 hd2
        exact h12 ((Finset.mem_filter.mp hd1).2.symm.trans (Finset.mem_filter.mp hd2).2)
    have hsum : ∑ y : M.Face, (Finset.univ.filter fun d : D ↦ M.faceOf d = y).card =
        3 * Fintype.card M.Face := by
      have heq : ∀ y : M.Face,
          (Finset.univ.filter fun d : D ↦ M.faceOf d = y).card = 3 := fun y ↦ by
        rw [← hf3 y, M.faceSize_def, ← Set.ncard_coe_finset]; congr 1; ext d; simp
      simp [heq, mul_comm]
    omega
  -- Map each face to its unique non-incident vertex
  let opp : M.Face → M.Vert := fun y ↦ (exists_vert_not_incident_face M y).choose
  have hopp_not : ∀ y : M.Face, ¬ M.Incident (opp y) y :=
    fun y ↦ (exists_vert_not_incident_face M y).choose_spec
  have hinc_iff : ∀ (x : M.Vert) (y : M.Face), M.Incident x y ↔ x ≠ opp y := fun x y ↦ by
    constructor
    · intro hI hEq; exact hopp_not y (hEq ▸ hI)
    · intro hne
      let A := Finset.univ.filter fun z : M.Vert ↦ M.Incident z y
      have hsub : A ⊆ Finset.univ.erase (opp y) := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun hEq ↦ hopp_not y (hEq ▸ (Finset.mem_filter.mp hz).2),
          Finset.mem_univ _⟩
      have hcardEq : A.card = (Finset.univ.erase (opp y)).card := by
        rw [hface_card_le y, hf3 y, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hV4]
      have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcardEq.symm)
      have hx : x ∈ A := hEq ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
      exact (Finset.mem_filter.mp hx).2
  have hopp_inj : Function.Injective opp := by
    intro y₁ y₂ hEq
    by_contra hne
    have hsub : (Finset.univ.erase (opp y₁)).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hV4]
    obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (Finset.univ.erase (opp y₁)).card)
    have hu1 : M.Incident u y₁ := (hinc_iff u y₁).mpr (Finset.mem_erase.mp hu).1
    have hu2 : M.Incident u y₂ := (hinc_iff u y₂).mpr (hEq ▸ (Finset.mem_erase.mp hu).1)
    have hv1 : M.Incident v y₁ := (hinc_iff v y₁).mpr (Finset.mem_erase.mp hv).1
    have hv2 : M.Incident v y₂ := (hinc_iff v y₂).mpr (hEq ▸ (Finset.mem_erase.mp hv).1)
    have hw1 : M.Incident w y₁ := (hinc_iff w y₁).mpr (Finset.mem_erase.mp hw).1
    have hw2 : M.Incident w y₂ := (hinc_iff w y₂).mpr (hEq ▸ (Finset.mem_erase.mp hw).1)
    rcases M.common_verts_subsingleton_or_pair hne hu1 hu2 hv1 hv2 hw1 hw2 with h | h | h
    · exact huv h
    · exact huw h
    · exact hvw h
  have hopp_bij : Function.Bijective opp :=
    (Fintype.bijective_iff_injective_and_card opp).mpr ⟨hopp_inj, by omega⟩
  let eV : M.Vert ≃ Fin 4 := Fintype.equivFinOfCardEq hV4
  let v : M.Vert → E3 := fun x ↦ tetVert (eV x)
  let f : M.Face → E3 := fun y ↦ -tetVert (eV (opp y))
  apply realizesMap_of_bipolar v f
  · intro x y hI
    have hne : eV x ≠ eV (opp y) := fun h ↦ ((hinc_iff x y).mp hI) (eV.injective h)
    change ⟪tetVert (eV x), -tetVert (eV (opp y))⟫ = 1
    rw [inner_tetVert_neg]; simp [hne]
  · intro x y hnI
    have hEq : eV x = eV (opp y) := by
      have : x = opp y := by by_contra h; exact hnI ((hinc_iff x y).mpr h)
      rw [this]
    change ⟪tetVert (eV x), -tetVert (eV (opp y))⟫ < 1
    rw [inner_tetVert_neg]; simp [hEq]; norm_num
  · have hrangeV : Set.range v = Set.range tetVert := by
      ext p
      simp only [Set.mem_range, v]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨eV x, hx⟩,
        fun ⟨i, hi⟩ ↦ ⟨eV.symm i, by simpa using hi⟩⟩
    rw [hrangeV, convexHull_tetVert]
    ext p
    simp only [Set.mem_ofPred_eq, f]
    constructor
    · intro hp y; exact hp (eV (opp y))
    · intro hp j
      obtain ⟨y, hy⟩ := hopp_bij.2 (eV.symm j)
      have := hp y
      rwa [hy, Equiv.apply_symm_apply] at this

/-! ### 3. Unified Degree-3 Vertex Slicing Theorem (`IsDeg3Slice`) -/

/-- **Degree-$3$ Vertex-Slicing Relation**: `N` is obtained from `N'` by slicing off a degree-$3$
vertex `w` of `N'` along a plane passing through each neighbor `g i` with `cut i = false` and
cutting the edge `w (g i)` at its midpoint when `cut i = true`. -/
def IsDeg3Slice {D' D : Type} [Fintype D'] [Fintype D]
    (N' : PolyhedralMap D') (N : PolyhedralMap D) : Prop :=
  ∃ (w : N'.Vert) (g : Fin 3 → N'.Vert) (U : Fin 3 → N'.Face) (cut : Fin 3 → Bool)
    (eF : N.Face ≃ Option N'.Face)
    (eV : N.Vert ≃ {z : N'.Vert // z ≠ w} ⊕ {i : Fin 3 // cut i = true}),
    Function.Injective g ∧
    (∀ i, g i ≠ w) ∧
    Function.Injective U ∧
    (∀ y : N'.Face, N'.Incident w y ↔ ∃ j : Fin 3, y = U j) ∧
    (∀ i j : Fin 3, N'.Incident (g i) (U j) ↔ i ≠ j) ∧
    (∀ (x : N.Vert) (y : N'.Face),
      N.Incident x (eF.symm (some y)) ↔
        match eV x with
        | Sum.inl z => N'.Incident z.val y
        | Sum.inr i => ∃ j : Fin 3, j ≠ i.val ∧ y = U j) ∧
    (∀ (x : N.Vert),
      N.Incident x (eF.symm none) ↔
        match eV x with
        | Sum.inl z => ∃ i : Fin 3, cut i = false ∧ z.val = g i
        | Sum.inr _ => True)

/-- Definitional unfolding of `SimpleGraph.IsDeg3Slice`. -/
theorem isDeg3Slice_def {D' D : Type} [Fintype D'] [Fintype D]
    (N' : PolyhedralMap D') (N : PolyhedralMap D) :
    IsDeg3Slice N' N =
      ∃ (w : N'.Vert) (g : Fin 3 → N'.Vert) (U : Fin 3 → N'.Face) (cut : Fin 3 → Bool)
        (eF : N.Face ≃ Option N'.Face)
        (eV : N.Vert ≃ {z : N'.Vert // z ≠ w} ⊕ {i : Fin 3 // cut i = true}),
        Function.Injective g ∧
        (∀ i, g i ≠ w) ∧
        Function.Injective U ∧
        (∀ y : N'.Face, N'.Incident w y ↔ ∃ j : Fin 3, y = U j) ∧
        (∀ i j : Fin 3, N'.Incident (g i) (U j) ↔ i ≠ j) ∧
        (∀ (x : N.Vert) (y : N'.Face),
          N.Incident x (eF.symm (some y)) ↔
            match eV x with
            | Sum.inl z => N'.Incident z.val y
            | Sum.inr i => ∃ j : Fin 3, j ≠ i.val ∧ y = U j) ∧
        (∀ (x : N.Vert),
          N.Incident x (eF.symm none) ↔
            match eV x with
            | Sum.inl z => ∃ i : Fin 3, cut i = false ∧ z.val = g i
            | Sum.inr _ => True) := rfl

/-- **Unified Vertex-Slicing Lift**: any dual-symmetric realization of `N'` lifts across an
`IsDeg3Slice N' N` step using exact integer weights $c_i \in \{1, 2\}$ (zero perturbation). -/
theorem realizesMap_of_isDeg3Slice {D' D : Type} [Fintype D'] [Fintype D]
    {N' : PolyhedralMap D'} {N : PolyhedralMap D}
    (hslice : IsDeg3Slice N' N) (hreal : RealizesMap N') : RealizesMap N := by
  classical
  let : Fintype N'.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype N'.Face := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype N.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype N.Face := @Fintype.ofFinite _ (Quotient.finite _)
  rcases hslice with ⟨w, g, U, cut, eF, eV, hg_inj, hg_ne, hU_inj, hw_inc, hgU_inc,
    hinc_some, hinc_none⟩
  rcases hreal with ⟨v', f', hinc', hninc', hP', _⟩
  let P' : Set E3 := convexHull ℝ (Set.range v')
  have hP'_eq : P' = {p : E3 | ∀ y : N'.Face, ⟪p, f' y⟫ ≤ 1} := hP'
  -- Step 1: Explicit affine cone coordinates α i (x) centered at v' w
  let δ : Fin 3 → ℝ := fun i ↦ 1 - ⟪v' (g i), f' (U i)⟫
  have hδ_pos : ∀ i : Fin 3, 0 < δ i := fun i ↦ by
    have hnot : ¬ N'.Incident (g i) (U i) := by rw [hgU_inc]; exact fun h ↦ h rfl
    exact sub_pos.mpr (hninc' (g i) (U i) hnot)
  let α : Fin 3 → E3 → ℝ := fun i x ↦ (1 - ⟪x, f' (U i)⟫) / δ i
  have hα_w : ∀ i : Fin 3, α i (v' w) = 0 := fun i ↦ by
    have h1 : ⟪v' w, f' (U i)⟫ = 1 := hinc' w (U i) ((hw_inc (U i)).mpr ⟨i, rfl⟩)
    simp [α, h1]
  have hα_g : ∀ i j : Fin 3, α i (v' (g j)) = if i = j then 1 else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [α, δ, ↓reduceIte]
      exact div_self (hδ_pos i).ne'
    · have h1 : ⟪v' (g j), f' (U i)⟫ = 1 :=
        hinc' (g j) (U i) ((hgU_inc j i).mpr (Ne.symm hij))
      simp [α, hij, h1]
  have hα_nonneg : ∀ {x : E3}, x ∈ P' → ∀ i : Fin 3, 0 ≤ α i x := fun hx i ↦ by
    rw [hP'_eq] at hx
    exact div_nonneg (sub_nonneg.mpr (hx (U i))) (hδ_pos i).le
  -- Linear dual functionals φ i (z) = -⟪z, f' (U i)⟫ / δ i and basis expansion
  let φ : Fin 3 → E3 →ₗ[ℝ] ℝ := fun i ↦
    { toFun := fun z ↦ -⟪z, f' (U i)⟫ / δ i
      map_add' := fun a b ↦ by rw [inner_add_left]; ring
      map_smul' := fun r a ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, smul_eq_mul]; ring }
  have hα_eq_φ : ∀ i : Fin 3, ∀ x : E3, α i x = φ i (x - v' w) := fun i x ↦ by
    have h1 : ⟪v' w, f' (U i)⟫ = 1 := hinc' w (U i) ((hw_inc (U i)).mpr ⟨i, rfl⟩)
    change (1 - ⟪x, f' (U i)⟫) / δ i = -⟪x - v' w, f' (U i)⟫ / δ i
    rw [inner_sub_left, h1]; ring
  let e : Fin 3 → E3 := fun i ↦ v' (g i) - v' w
  have hφ_e : ∀ i j : Fin 3, φ i (e j) = if i = j then 1 else 0 := fun i j ↦ by
    rw [← hα_eq_φ i (v' (g j)), hα_g i j]
  have he_li : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0 := congrArg (φ i) ha
    rw [map_sum, map_zero] at h0
    simp only [map_smul, smul_eq_mul, hφ_e, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  have he_span : Submodule.span ℝ (Set.range e) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card he_li, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hbasis : ∀ x : E3, x = v' w + ∑ i : Fin 3, α i x • e i := fun x ↦ by
    have hmem : x - v' w ∈ Submodule.span ℝ (Set.range e) := he_span ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨r, hr⟩ := hmem
    have hr_eq : ∀ i : Fin 3, r i = α i x := fun i ↦ by
      rw [hα_eq_φ i x, ← hr, map_sum]
      simp only [map_smul, smul_eq_mul, hφ_e, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsub : x - v' w = ∑ i : Fin 3, α i x • e i := by
      rw [← hr]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hr_eq i]
    exact eq_add_of_sub_eq' hsub
  -- Step 2: Every vertex z ∉ {w, g 0, g 1, g 2} strictly satisfies 1 < ∑ i, α i (v' z)
  have hsum_gt_one : ∀ z : N'.Vert, z ≠ w → (∀ i : Fin 3, z ≠ g i) →
      1 < ∑ i : Fin 3, α i (v' z) := fun z hzw hzg ↦ by
    by_contra hle
    push Not at hle
    let Fz : Finset N'.Face := Finset.univ.filter fun y : N'.Face ↦ N'.Incident z y
    let Lz : E3 → ℝ := fun p ↦ ∑ y ∈ Fz, ⟪p, f' y⟫
    have hLz_z : Lz (v' z) = (Fz.card : ℝ) := by
      change ∑ y ∈ Fz, ⟪v' z, f' y⟫ = (Fz.card : ℝ)
      rw [Finset.sum_congr rfl fun y hy ↦ hinc' z y (Finset.mem_filter.mp hy).2]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hLz_lt : ∀ u : N'.Vert, u ≠ z → Lz (v' u) < (Fz.card : ℝ) := fun u huz ↦ by
      obtain ⟨y₀, hy₀z, hy₀u⟩ := exists_incident_face_not_incident N' huz.symm
      have hy₀_mem : y₀ ∈ Fz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀z⟩
      have hle_all : ∀ y ∈ Fz, ⟪v' u, f' y⟫ ≤ 1 := fun y _ ↦ by
        by_cases hI : N'.Incident u y
        · exact (hinc' u y hI).le
        · exact (hninc' u y hI).le
      have hlt_y0 : ⟪v' u, f' y₀⟫ < 1 := hninc' u y₀ hy₀u
      have hsum_lt : ∑ y ∈ Fz, ⟪v' u, f' y⟫ < ∑ _y ∈ Fz, (1 : ℝ) :=
        Finset.sum_lt_sum hle_all ⟨y₀, hy₀_mem, hlt_y0⟩
      simpa [Lz] using hsum_lt
    have hvz_comb : v' z = (1 - ∑ i : Fin 3, α i (v' z)) • v' w +
        ∑ i : Fin 3, α i (v' z) • v' (g i) := by
      have hb := hbasis (v' z)
      calc v' z = v' w + ∑ i : Fin 3, α i (v' z) • (v' (g i) - v' w) := hb
        _ = v' w + (∑ i : Fin 3, α i (v' z) • v' (g i) -
              ∑ i : Fin 3, α i (v' z) • v' w) := by
            rw [← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ smul_sub _ _ _
        _ = (1 - ∑ i : Fin 3, α i (v' z)) • v' w +
              ∑ i : Fin 3, α i (v' z) • v' (g i) := by
            rw [← Finset.sum_smul, sub_smul, one_smul]; abel
    have hLz_lin : Lz (v' z) = (1 - ∑ i : Fin 3, α i (v' z)) * Lz (v' w) +
        ∑ i : Fin 3, α i (v' z) * Lz (v' (g i)) := by
      conv_lhs => rw [hvz_comb]
      simp only [Lz, inner_add_left, real_inner_smul_left, sum_inner, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    have hαz : ∀ i : Fin 3, 0 ≤ α i (v' z) :=
      hα_nonneg (subset_convexHull ℝ _ ⟨z, rfl⟩)
    have ht0 : 0 ≤ 1 - ∑ i : Fin 3, α i (v' z) := sub_nonneg.mpr hle
    have hstrict : (1 - ∑ i : Fin 3, α i (v' z)) * Lz (v' w) +
        ∑ i : Fin 3, α i (v' z) * Lz (v' (g i)) < (Fz.card : ℝ) := by
      have h1 : (1 - ∑ i : Fin 3, α i (v' z)) * Lz (v' w) ≤
          (1 - ∑ i : Fin 3, α i (v' z)) * (Fz.card : ℝ) :=
        mul_le_mul_of_nonneg_left (hLz_lt w hzw.symm).le ht0
      have h2 : ∑ i : Fin 3, α i (v' z) * Lz (v' (g i)) ≤
          ∑ i : Fin 3, α i (v' z) * (Fz.card : ℝ) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hLz_lt (g i) (hzg i).symm).le (hαz i)
      by_cases hpos0 : 0 < 1 - ∑ i : Fin 3, α i (v' z)
      · have h1s : (1 - ∑ i : Fin 3, α i (v' z)) * Lz (v' w) <
            (1 - ∑ i : Fin 3, α i (v' z)) * (Fz.card : ℝ) :=
          mul_lt_mul_of_pos_left (hLz_lt w hzw.symm) hpos0
        have hsum_eq : (1 - ∑ i : Fin 3, α i (v' z)) * (Fz.card : ℝ) +
            ∑ i : Fin 3, α i (v' z) * (Fz.card : ℝ) = (Fz.card : ℝ) := by
          rw [← Finset.sum_mul]; ring
        linarith
      · have hS1 : ∑ i : Fin 3, α i (v' z) = 1 := by linarith
        have hex_pos : ∃ i : Fin 3, 0 < α i (v' z) := by
          by_contra hno
          push Not at hno
          have h0 : ∑ i : Fin 3, α i (v' z) ≤ 0 := Finset.sum_nonpos fun i _ ↦ hno i
          linarith
        obtain ⟨i₀, hi₀⟩ := hex_pos
        have h2s : ∑ i : Fin 3, α i (v' z) * Lz (v' (g i)) <
            ∑ i : Fin 3, α i (v' z) * (Fz.card : ℝ) :=
          Finset.sum_lt_sum
            (fun i _ ↦ mul_le_mul_of_nonneg_left (hLz_lt (g i) (hzg i).symm).le (hαz i))
            ⟨i₀, Finset.mem_univ _,
              mul_lt_mul_of_pos_left (hLz_lt (g i₀) (hzg i₀).symm) hi₀⟩
        have hsum_eq : (1 - ∑ i : Fin 3, α i (v' z)) * (Fz.card : ℝ) +
            ∑ i : Fin 3, α i (v' z) * (Fz.card : ℝ) = (Fz.card : ℝ) := by
          rw [← Finset.sum_mul]; ring
        linarith
    linarith [hLz_z, hLz_lin, hstrict]
  -- Step 3: Exact integer weights c i ∈ {1, 2}, cutting functional ℓ, and cut points q i
  let c : Fin 3 → ℝ := fun i ↦ if cut i then 2 else 1
  have hc_ge1 : ∀ i : Fin 3, 1 ≤ c i := fun i ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hc_pos : ∀ i : Fin 3, 0 < c i := fun i ↦ by linarith [hc_ge1 i]
  let ℓ : E3 → ℝ := fun x ↦ ∑ i : Fin 3, c i * α i x
  let aNew : E3 := ∑ i : Fin 3, (c i / δ i) • f' (U i)
  let bNew : ℝ := (∑ i : Fin 3, c i / δ i) - 1
  have hℓ_inner : ∀ x : E3, 1 - ℓ x = ⟪x, aNew⟫ - bNew := fun x ↦ by
    have hinner : ⟪x, aNew⟫ = ∑ i : Fin 3, (c i / δ i) * ⟪x, f' (U i)⟫ := by
      simp only [aNew, inner_sum, real_inner_smul_right]
    rw [hinner]
    dsimp only [ℓ, α, bNew]
    calc 1 - ∑ i : Fin 3, c i * ((1 - ⟪x, f' (U i)⟫) / δ i)
        = 1 - (∑ i : Fin 3, c i / δ i - ∑ i : Fin 3, c i / δ i * ⟪x, f' (U i)⟫) := by
          rw [← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin 3, c i / δ i * ⟪x, f' (U i)⟫ -
            ((∑ i : Fin 3, c i / δ i) - 1) := by ring
  let q : Fin 3 → E3 := fun i ↦ v' w + (1 / c i) • e i
  have hq_false : ∀ i : Fin 3, cut i = false → q i = v' (g i) := fun i hi ↦ by
    simp [q, c, hi, e]
  have hq_true : ∀ i : Fin 3, cut i = true →
      q i = (1 / 2 : ℝ) • v' w + (1 / 2 : ℝ) • v' (g i) :=
    fun i hi ↦ by
      simp only [q, c, hi, ↓reduceIte, e, smul_sub]
      rw [← sub_eq_zero]
      have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      calc v' w + ((1 / 2 : ℝ) • v' (g i) - (1 / 2 : ℝ) • v' w) -
            ((1 / 2 : ℝ) • v' w + (1 / 2 : ℝ) • v' (g i))
          = ((1 : ℝ) - 1 / 2 - 1 / 2) • v' w := by
            rw [sub_smul, sub_smul, one_smul]; abel
        _ = 0 := by norm_num
  have hq_mem_P' : ∀ i : Fin 3, q i ∈ P' := fun i ↦ by
    cases hci : cut i
    · rw [hq_false i hci]; exact subset_convexHull ℝ _ ⟨g i, rfl⟩
    · rw [hq_true i hci]
      exact (convex_convexHull ℝ (Set.range v'))
        (subset_convexHull ℝ _ ⟨w, rfl⟩) (subset_convexHull ℝ _ ⟨g i, rfl⟩)
        (by norm_num) (by norm_num) (by norm_num)
  have hℓ_q : ∀ i : Fin 3, ℓ (q i) = 1 := fun i ↦ by
    have hαq : ∀ j : Fin 3, α j (q i) = if j = i then 1 / c i else 0 := fun j ↦ by
      rw [hα_eq_φ j (q i)]
      have hsub : q i - v' w = (1 / c i) • e i := by simp [q]
      rw [hsub, map_smul, hφ_e j i, smul_eq_mul]
      split_ifs <;> ring
    dsimp only [ℓ]
    simp only [hαq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_one_div_cancel (hc_pos i).ne'
  -- Vertex and face assignments (before recentering)
  let v₀ : N.Vert → E3 := fun x ↦
    match eV x with
    | Sum.inl z => v' z.val
    | Sum.inr i => q i.val
  let a₀ : N.Face → E3 := fun F ↦
    match eF F with
    | some y => f' y
    | none => aNew
  let b₀ : N.Face → ℝ := fun F ↦
    match eF F with
    | some _ => 1
    | none => bNew
  have hP''_def :
      {p : E3 | ∀ F : N.Face, ⟪p, a₀ F⟫ ≤ b₀ F} = {p ∈ P' | 1 ≤ ℓ p} := by
    ext p
    simp only [Set.mem_ofPred_eq, hP'_eq]
    constructor
    · intro hp
      refine ⟨fun y ↦ ?_, ?_⟩
      · have h := hp (eF.symm (some y))
        simpa [a₀, b₀] using h
      · have h := hp (eF.symm none)
        simp only [a₀, b₀, Equiv.apply_symm_apply] at h
        linarith [hℓ_inner p]
    · rintro ⟨hp', hℓp⟩ F
      cases hF : eF F with
      | some y =>
        simp only [a₀, b₀, hF]; exact hp' y
      | none =>
        simp only [a₀, b₀, hF]; linarith [hℓ_inner p]
  -- Check exact incidence (= b₀) and strict non-incidence (< b₀)
  have hinc₀ : ∀ (x : N.Vert) (F : N.Face),
      N.Incident x F → ⟪v₀ x, a₀ F⟫ = b₀ F := by
    intro x F hI
    cases hF : eF F with
    | some y =>
      have hFeq : F = eF.symm (some y) := eF.injective (by simp [hF])
      rw [hFeq] at hI
      have hmatch := (hinc_some x y).mp hI
      simp only [a₀, b₀, hF]
      cases hx : eV x with
      | inl z =>
        simp only [hx] at hmatch
        simpa [v₀, hx] using hinc' z.val y hmatch
      | inr i =>
        simp only [hx] at hmatch
        obtain ⟨j, hji, rfl⟩ := hmatch
        simp only [v₀, hx]
        rw [hq_true i.val i.property, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hinc' w (U j) ((hw_inc (U j)).mpr ⟨j, rfl⟩),
          hinc' (g i.val) (U j) ((hgU_inc i.val j).mpr (Ne.symm hji))]
        ring
    | none =>
      have hFeq : F = eF.symm none := eF.injective (by simp [hF])
      rw [hFeq] at hI
      have hmatch := (hinc_none x).mp hI
      simp only [a₀, b₀, hF]
      have hℓ1 : ℓ (v₀ x) = 1 := by
        cases hx : eV x with
        | inl z =>
          simp only [hx] at hmatch
          obtain ⟨i, hci, hzg⟩ := hmatch
          simp only [v₀, hx, hzg, ← hq_false i hci, hℓ_q i]
        | inr i =>
          simp only [v₀, hx, hℓ_q i.val]
      linarith [hℓ_inner (v₀ x)]
  have hninc₀ : ∀ (x : N.Vert) (F : N.Face),
      ¬ N.Incident x F → ⟪v₀ x, a₀ F⟫ < b₀ F := by
    intro x F hnI
    cases hF : eF F with
    | some y =>
      have hFeq : F = eF.symm (some y) := eF.injective (by simp [hF])
      rw [hFeq] at hnI
      have hmatch : ¬ (match eV x with
          | Sum.inl z => N'.Incident z.val y
          | Sum.inr i => ∃ j : Fin 3, j ≠ i.val ∧ y = U j) :=
        fun h ↦ hnI ((hinc_some x y).mpr h)
      simp only [a₀, b₀, hF]
      cases hx : eV x with
      | inl z =>
        simp only [hx] at hmatch
        simpa [v₀, hx] using hninc' z.val y hmatch
      | inr i =>
        simp only [hx] at hmatch
        simp only [v₀, hx]
        rw [hq_true i.val i.property, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        by_cases hyw : N'.Incident w y
        · obtain ⟨j, rfl⟩ := (hw_inc y).mp hyw
          have hji : j = i.val := by by_contra hne; exact hmatch ⟨j, hne, rfl⟩
          rw [hji]
          have h1 : ⟪v' w, f' (U i.val)⟫ = 1 :=
            hinc' w (U i.val) ((hw_inc (U i.val)).mpr ⟨i.val, rfl⟩)
          have h2 : ⟪v' (g i.val), f' (U i.val)⟫ < 1 :=
            hninc' (g i.val) (U i.val) (by rw [hgU_inc]; exact fun h ↦ h rfl)
          linarith
        · have h1 : ⟪v' w, f' y⟫ < 1 := hninc' w y hyw
          have h2 : ⟪v' (g i.val), f' y⟫ ≤ 1 := by
            by_cases hI : N'.Incident (g i.val) y
            · exact (hinc' _ _ hI).le
            · exact (hninc' _ _ hI).le
          linarith
    | none =>
      have hFeq : F = eF.symm none := eF.injective (by simp [hF])
      rw [hFeq] at hnI
      have hmatch : ¬ (match eV x with
          | Sum.inl z => ∃ i : Fin 3, cut i = false ∧ z.val = g i
          | Sum.inr _ => True) :=
        fun h ↦ hnI ((hinc_none x).mpr h)
      simp only [a₀, b₀, hF]
      have hℓ_gt : 1 < ℓ (v₀ x) := by
        cases hx : eV x with
        | inl z =>
          simp only [hx] at hmatch
          simp only [v₀, hx]
          by_cases hzg : ∃ i : Fin 3, z.val = g i
          · obtain ⟨i, hzi⟩ := hzg
            have hct : cut i = true := by
              cases hci : cut i
              · exfalso; exact hmatch ⟨i, hci, hzi⟩
              · rfl
            rw [hzi]
            dsimp only [ℓ]
            simp only [hα_g, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, c, hct]
            norm_num
          · push Not at hzg
            have h1 := hsum_gt_one z.val z.property hzg
            have h2 : ∑ i : Fin 3, α i (v' z.val) ≤ ∑ i : Fin 3, c i * α i (v' z.val) :=
              Finset.sum_le_sum fun i _ ↦
                le_mul_of_one_le_left
                  (hα_nonneg (subset_convexHull ℝ _ ⟨z.val, rfl⟩) i) (hc_ge1 i)
            linarith
        | inr i =>
          simp only [hx] at hmatch
          exact absurd trivial hmatch
      linarith [hℓ_inner (v₀ x)]
  -- Step 4: Prove convexHull ℝ (Set.range v₀) = {p | ∀ F, ⟪p, a₀ F⟫ ≤ b₀ F}
  have hP''_eq :
      convexHull ℝ (Set.range v₀) = {p : E3 | ∀ F : N.Face, ⟪p, a₀ F⟫ ≤ b₀ F} := by
    let P'' : Set E3 := {p : E3 | ∀ F : N.Face, ⟪p, a₀ F⟫ ≤ b₀ F}
    have hP''_mem : ∀ p : E3, p ∈ P'' ↔ p ∈ P' ∧ 1 ≤ ℓ p := fun p ↦ by
      change p ∈ {p : E3 | ∀ F : N.Face, ⟪p, a₀ F⟫ ≤ b₀ F} ↔ _
      rw [hP''_def]; rfl
    have hP''_conv : Convex ℝ P'' := by
      intro p hp q' hq' a b ha hb hab F
      have hpF : ⟪p, a₀ F⟫ ≤ b₀ F := hp F
      have hqF : ⟪q', a₀ F⟫ ≤ b₀ F := hq' F
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc a * ⟪p, a₀ F⟫ + b * ⟪q', a₀ F⟫
          ≤ a * b₀ F + b * b₀ F :=
            add_le_add (mul_le_mul_of_nonneg_left hpF ha) (mul_le_mul_of_nonneg_left hqF hb)
        _ = b₀ F := by rw [← add_mul, hab, one_mul]
    have hsub : convexHull ℝ (Set.range v₀) ⊆ P'' :=
      convexHull_min (by
        rintro _ ⟨x, rfl⟩ F
        by_cases hI : N.Incident x F
        · exact (hinc₀ x F hI).le
        · exact (hninc₀ x F hI).le) hP''_conv
    have hP''_cpt : IsCompact P'' := by
      have hP'_cpt : IsCompact P' := (Set.finite_range v').isCompact_convexHull (𝕜 := ℝ)
      have hclosed : IsClosed P'' := by
        have hEq : P'' = ⋂ F : N.Face, {p : E3 | ⟪p, a₀ F⟫ ≤ b₀ F} := by
          ext p; simp [P'']
        rw [hEq]
        exact isClosed_iInter fun F ↦
          isClosed_le (continuous_id.inner continuous_const) continuous_const
      exact hP'_cpt.of_isClosed_subset hclosed (fun p hp ↦ ((hP''_mem p).mp hp).1)
    have hq_in_range : ∀ i : Fin 3, q i ∈ Set.range v₀ := fun i ↦ by
      cases hci : cut i
      · refine ⟨eV.symm (Sum.inl ⟨g i, hg_ne i⟩), ?_⟩
        simp [v₀, hq_false i hci]
      · refine ⟨eV.symm (Sum.inr ⟨i, hci⟩), ?_⟩
        simp [v₀]
    have hext : P''.extremePoints ℝ ⊆ Set.range v₀ := by
      intro x hx
      have hx_mem : x ∈ P' ∧ 1 ≤ ℓ x := (hP''_mem x).mp hx.1
      by_cases hℓ1 : ℓ x = 1
      · -- Case 1: x lies on the cutting plane ℓ x = 1, so x ∈ conv{q 0, q 1, q 2}
        have hx_comb : x = ∑ i : Fin 3, (c i * α i x) • q i := by
          have hb := hbasis x
          have hqe' : ∀ i : Fin 3,
              α i x • e i = (c i * α i x) • q i - (c i * α i x) • v' w :=
            fun i ↦ by
              have h1 : q i - v' w = (1 / c i) • e i := by simp [q]
              rw [← smul_sub, h1, smul_smul]
              congr 1
              field_simp [(hc_pos i).ne']
          calc x = v' w + ∑ i : Fin 3, α i x • e i := hb
            _ = v' w + (∑ i : Fin 3, (c i * α i x) • q i -
                  ∑ i : Fin 3, (c i * α i x) • v' w) := by
                rw [← Finset.sum_sub_distrib]
                congr 1; exact Finset.sum_congr rfl fun i _ ↦ hqe' i
            _ = (1 - ℓ x) • v' w + ∑ i : Fin 3, (c i * α i x) • q i := by
                rw [← Finset.sum_smul, sub_smul, one_smul]; dsimp only [ℓ]; abel
            _ = ∑ i : Fin 3, (c i * α i x) • q i := by
                rw [hℓ1, sub_self, zero_smul, zero_add]
        have hx_hull : x ∈ convexHull ℝ (Set.range q) := by
          have hcm : (Finset.univ : Finset (Fin 3)).centerMass (fun i ↦ c i * α i x) q = x := by
            rw [Finset.centerMass_eq_of_sum_1 _ _ hℓ1, ← hx_comb]
          rw [← hcm]
          exact Finset.centerMass_mem_convexHull _
            (fun i _ ↦ mul_nonneg (hc_pos i).le (hα_nonneg hx_mem.1 i))
            (show 0 < ℓ x by rw [hℓ1]; exact zero_lt_one) (fun i _ ↦ ⟨i, rfl⟩)
        have hq_sub : convexHull ℝ (Set.range q) ⊆ P'' :=
          convexHull_min
            (fun _ ⟨i, hi⟩ ↦ hi ▸ hsub (subset_convexHull ℝ _ (hq_in_range i))) hP''_conv
        have hx_ext_q : x ∈ (convexHull ℝ (Set.range q)).extremePoints ℝ :=
          ⟨hx_hull, fun y hy z hz hopen ↦ hx.2 (hq_sub hy) (hq_sub hz) hopen⟩
        obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx_ext_q
        exact hq_in_range i
      · -- Case 2: 1 < ℓ x, so x is an extreme point of P'
        have hℓ_gt : 1 < ℓ x := lt_of_le_of_ne hx_mem.2 (Ne.symm hℓ1)
        have hx_ext_P' : x ∈ P'.extremePoints ℝ := by
          refine ⟨hx_mem.1, fun y hy z hz hopen ↦ ?_⟩
          rcases hopen with ⟨a, b, ha, hb, hab, hcomb⟩
          have hden_pos : 0 < |ℓ y - ℓ x| + |ℓ z - ℓ x| + 1 := by positivity
          let ε : ℝ := min (1 / 2) ((ℓ x - 1) / (|ℓ y - ℓ x| + |ℓ z - ℓ x| + 1))
          have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hℓ_gt) hden_pos)
          have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
          have hε_bd : ε * (|ℓ y - ℓ x| + |ℓ z - ℓ x| + 1) ≤ ℓ x - 1 := by
            have hle := min_le_right (1 / 2) ((ℓ x - 1) / (|ℓ y - ℓ x| + |ℓ z - ℓ x| + 1))
            exact (le_div_iff₀ hden_pos).mp hle
          let y' : E3 := (1 - ε) • x + ε • y
          let z' : E3 := (1 - ε) • x + ε • z
          have hℓ_aff : ∀ (t : ℝ) (u : E3),
              ℓ ((1 - t) • x + t • u) = ℓ x + t * (ℓ u - ℓ x) := by
            intro t u
            have h1 := hℓ_inner ((1 - t) • x + t • u)
            have h2 : ⟪x, aNew⟫ = 1 - ℓ x + bNew := by linarith [hℓ_inner x]
            have h3 : ⟪u, aNew⟫ = 1 - ℓ u + bNew := by linarith [hℓ_inner u]
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h2, h3] at h1
            linarith
          have hstep_mem : ∀ u ∈ P',
              |ℓ u - ℓ x| ≤ |ℓ y - ℓ x| + |ℓ z - ℓ x| + 1 →
              (1 - ε) • x + ε • u ∈ P'' := fun u hu hle ↦ by
            rw [hP''_mem]
            refine ⟨(convex_convexHull ℝ _) hx_mem.1 hu (by linarith) hε_pos.le
              (by ring), ?_⟩
            rw [hℓ_aff ε u]
            have h1 : -(ε * |ℓ u - ℓ x|) ≤ ε * (ℓ u - ℓ x) := by
              nlinarith [neg_abs_le (ℓ u - ℓ x)]
            have h2 : ε * |ℓ u - ℓ x| ≤ ε * (|ℓ y - ℓ x| + |ℓ z - ℓ x| + 1) :=
              mul_le_mul_of_nonneg_left hle hε_pos.le
            linarith
          have hy'_mem : y' ∈ P'' :=
            hstep_mem y hy (by linarith [abs_nonneg (ℓ z - ℓ x)])
          have hz'_mem : z' ∈ P'' :=
            hstep_mem z hz (by linarith [abs_nonneg (ℓ y - ℓ x)])
          have hopen' : x ∈ openSegment ℝ y' z' := by
            refine ⟨a, b, ha, hb, hab, ?_⟩
            calc a • y' + b • z'
                = a • ((1 - ε) • x + ε • y) + b • ((1 - ε) • x + ε • z) := rfl
              _ = ((a + b) * (1 - ε)) • x + ε • (a • y + b • z) := by
                  simp only [smul_add, smul_smul, add_mul, add_smul, mul_comm ε]; abel
              _ = x := by rw [hab, one_mul, hcomb, ← add_smul]; norm_num
          have hxy' : y' = x := hx.2 hy'_mem hz'_mem hopen'
          have h0 : ε • (y - x) = 0 := by
            rw [smul_sub, sub_eq_zero]
            have hu : (1 - ε) • x + ε • y = x := hxy'
            rw [sub_smul, one_smul] at hu
            calc ε • y = x - (x - ε • x) := eq_sub_of_add_eq' hu
              _ = ε • x := by abel
          exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hε_pos.ne')
        obtain ⟨z, rfl⟩ := extremePoints_convexHull_subset hx_ext_P'
        have hzw : z ≠ w := by
          intro hEq
          subst hEq
          have hℓw : ℓ (v' z) = 0 := by simp [ℓ, hα_w]
          linarith
        exact ⟨eV.symm (Sum.inl ⟨z, hzw⟩), by simp [v₀]⟩
    apply Set.Subset.antisymm hsub
    have hcl := closure_convexHull_extremePoints hP''_cpt hP''_conv
    have hcl_v0 : IsClosed (convexHull ℝ (Set.range v₀)) :=
      ((Set.finite_range v₀).isCompact_convexHull (𝕜 := ℝ)).isClosed
    calc P'' = closure (convexHull ℝ (P''.extremePoints ℝ)) := hcl.symm
      _ ⊆ closure (convexHull ℝ (Set.range v₀)) := closure_mono (convexHull_mono hext)
      _ = convexHull ℝ (Set.range v₀) := hcl_v0.closure_eq
  -- Step 5: Recenter at the vertex barycenter o and normalize every face RHS to 1
  have hcard_pos : (0 : ℝ) < (Fintype.card N.Vert : ℝ) := by
    have h4 := N.four_le_natCard_vert
    rw [Nat.card_eq_fintype_card] at h4
    exact_mod_cast (by omega : 0 < Fintype.card N.Vert)
  let o : E3 := (1 / (Fintype.card N.Vert : ℝ)) • ∑ x : N.Vert, v₀ x
  have ho_lt : ∀ F : N.Face, ⟪o, a₀ F⟫ < b₀ F := fun F ↦ by
    obtain ⟨x₀, hx₀⟩ := exists_vert_not_incident_face N F
    have hle_all : ∀ x ∈ (Finset.univ : Finset N.Vert), ⟪v₀ x, a₀ F⟫ ≤ b₀ F := by
      intro x _
      by_cases hI : N.Incident x F
      · exact (hinc₀ x F hI).le
      · exact (hninc₀ x F hI).le
    have hlt_x0 : ⟪v₀ x₀, a₀ F⟫ < b₀ F := hninc₀ x₀ F hx₀
    have hsum_lt : ∑ x : N.Vert, ⟪v₀ x, a₀ F⟫ < ∑ _x : N.Vert, b₀ F :=
      Finset.sum_lt_sum hle_all ⟨x₀, Finset.mem_univ _, hlt_x0⟩
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    dsimp only [o]
    rw [real_inner_smul_left, sum_inner, one_div, inv_mul_lt_iff₀ hcard_pos]
    exact hsum_lt
  let s : N.Face → ℝ := fun F ↦ b₀ F - ⟪o, a₀ F⟫
  have hs_pos : ∀ F : N.Face, 0 < s F := fun F ↦ sub_pos.mpr (ho_lt F)
  let v : N.Vert → E3 := fun x ↦ v₀ x - o
  let f : N.Face → E3 := fun F ↦ (1 / s F) • a₀ F
  have hinner_shift : ∀ (p : E3) (F : N.Face),
      ⟪p - o, f F⟫ = (⟪p, a₀ F⟫ - ⟪o, a₀ F⟫) / s F := fun p F ↦ by
    dsimp only [f]
    rw [real_inner_smul_right, inner_sub_left]
    ring
  apply realizesMap_of_bipolar v f
  · intro x F hI
    rw [hinner_shift, hinc₀ x F hI]
    exact div_self (hs_pos F).ne'
  · intro x F hnI
    rw [hinner_shift, div_lt_one (hs_pos F)]
    exact sub_lt_sub_right (hninc₀ x F hnI) _
  · let T : E3 →ᵃ[ℝ] E3 := AffineMap.id ℝ E3 - AffineMap.const ℝ E3 o
    have hT_apply : ∀ p : E3, T p = p - o := fun _ ↦ rfl
    have hrange : Set.range v = T '' Set.range v₀ := by
      ext p
      simp only [Set.mem_range, Set.mem_image, v, hT_apply]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨v₀ x, ⟨x, rfl⟩, hx⟩,
        fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
    rw [hrange, ← AffineMap.image_convexHull, hP''_eq]
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, hT_apply]
    constructor
    · rintro ⟨q', hq', rfl⟩ F
      rw [hinner_shift, div_le_one (hs_pos F)]
      exact sub_le_sub_right (hq' F) _
    · intro hp
      refine ⟨p + o, fun F ↦ ?_, add_sub_cancel_right p o⟩
      have h1 := hp F
      have h2 : p = (p + o) - o := (add_sub_cancel_right p o).symm
      rw [h2, hinner_shift, div_le_one (hs_pos F)] at h1
      linarith

/-! ### 4. Extraction of `M.graph.IsPolyhedralRealizable` from `RealizesMap M` -/

/-- **1-Skeleton Extraction**: every dual-symmetric realization of `M` yields a convex $3$-polytope
in $\mathbb{R}^3$ whose $1$-skeleton is isomorphic to `M.graph`. -/
theorem RealizesMap.isPolyhedralRealizable {D : Type} [Fintype D] {M : PolyhedralMap D}
    (hreal : RealizesMap M) : M.graph.IsPolyhedralRealizable := by
  classical
  let : Fintype M.Vert := @Fintype.ofFinite _ (Quotient.finite _)
  let : Fintype M.Face := @Fintype.ofFinite _ (Quotient.finite _)
  rcases hreal with ⟨v, f, hinc, hninc, hP_eq, hQ_eq⟩
  let P : Set E3 := convexHull ℝ (Set.range v)
  have hP_half : P = {p : E3 | ∀ y : M.Face, ⟪p, f y⟫ ≤ 1} := hP_eq
  -- Helper: convex combination weights vanish wherever a supporting functional is strictly below c
  have hsupp_zero : ∀ {S : Finset E3} {ℓ : StrongDual ℝ E3} {c : ℝ} {p : E3},
      p ∈ convexHull ℝ (S : Set E3) → ℓ p = c → (∀ u ∈ S, ℓ u ≤ c) →
      ∃ w : E3 → ℝ, (∀ u ∈ S, 0 ≤ w u) ∧ (∑ u ∈ S, w u = 1) ∧
        (∑ u ∈ S, w u • u = p) ∧ (∀ u ∈ S, ℓ u < c → w u = 0) := by
    intro S ℓ c p hp hpc hle
    obtain ⟨w, hw0, hw1, hwp⟩ := Finset.mem_convexHull'.mp hp
    have hmap : ℓ p = ∑ u ∈ S, w u * ℓ u := by
      rw [← hwp, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, smul_eq_mul]
    have hdiff0 : ∑ u ∈ S, w u * (c - ℓ u) = 0 := by
      calc ∑ u ∈ S, w u * (c - ℓ u)
          = (∑ u ∈ S, w u) * c - ∑ u ∈ S, w u * ℓ u := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hw1, one_mul, ← hmap, hpc, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦
      mul_nonneg (hw0 u hu) (sub_nonneg.mpr (hle u hu))).mp hdiff0
    exact ⟨w, hw0, hw1, hwp, fun u hu hlt ↦
      (mul_eq_zero.mp (hterm u hu)).resolve_right (sub_pos.mpr hlt).ne'⟩
  -- 1. P contains a small closed ball around 0, hence has finrank 3 and is a convex 3-polytope
  let r : ℝ := 1 / (1 + ∑ y : M.Face, ‖f y‖)
  have hr_pos : 0 < r := by
    have hsum : 0 ≤ ∑ y : M.Face, ‖f y‖ := Finset.sum_nonneg fun y _ ↦ norm_nonneg _
    exact one_div_pos.mpr (by linarith)
  have hball_sub : Metric.closedBall (0 : E3) r ⊆ P := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    rw [hP_half]
    intro y
    have hle : ‖f y‖ ≤ ∑ z : M.Face, ‖f z‖ :=
      Finset.single_le_sum (fun z _ ↦ norm_nonneg (f z)) (Finset.mem_univ y)
    have hden : 0 < 1 + ∑ z : M.Face, ‖f z‖ := by linarith [norm_nonneg (f y)]
    calc ⟪p, f y⟫ ≤ ‖p‖ * ‖f y‖ := real_inner_le_norm p (f y)
      _ ≤ r * (1 + ∑ z : M.Face, ‖f z‖) :=
        mul_le_mul hp (by linarith) (norm_nonneg _) hr_pos.le
      _ = 1 := one_div_mul_cancel hden.ne'
  have hP_poly : IsConvexThreePolytope P := by
    refine ⟨Finset.univ.image v, by simp [P, Finset.coe_image], ?_⟩
    have hspan_top : vectorSpan ℝ P = ⊤ := by
      rw [eq_top_iff]
      intro u _
      by_cases hu : u = 0
      · rw [hu]; exact Submodule.zero_mem _
      · have h0P : (0 : E3) ∈ P := hball_sub (Metric.mem_closedBall_self hr_pos.le)
        let s : ℝ := r / ‖u‖
        have hs_pos : 0 < s := div_pos hr_pos (norm_pos_iff.mpr hu)
        have hsuP : s • u ∈ P := hball_sub (by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
            div_mul_cancel₀ _ (norm_pos_iff.mpr hu).ne'])
        have hmem : s • u ∈ vectorSpan ℝ P := by
          simpa using vsub_mem_vectorSpan ℝ hsuP h0P
        have hEq : u = s⁻¹ • (s • u) := by
          rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
        rw [hEq]
        exact Submodule.smul_mem _ _ hmem
    rw [hspan_top, finrank_top, finrank_euclideanSpace_fin]
  -- 2. Every v x is a 0-face of P (and v is injective)
  have h0face_v : ∀ x : M.Vert, IsPolytopeZeroFace P (v x) := fun x ↦ by
    let Fx : Finset M.Face := Finset.univ.filter fun y : M.Face ↦ M.Incident x y
    let qx : E3 := ∑ y ∈ Fx, f y
    let ℓ : StrongDual ℝ E3 := InnerProductSpace.toDual ℝ E3 qx
    have hℓ_apply : ∀ p : E3, ℓ p = ∑ y ∈ Fx, ⟪p, f y⟫ := fun p ↦ by
      simp only [ℓ, InnerProductSpace.toDual_apply_apply, qx, sum_inner]
      exact Finset.sum_congr rfl fun y _ ↦ real_inner_comm p (f y)
    have hℓ_x : ℓ (v x) = (Fx.card : ℝ) := by
      rw [hℓ_apply, Finset.sum_congr rfl fun y hy ↦ hinc x y (Finset.mem_filter.mp hy).2]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hℓ_lt : ∀ x' : M.Vert, x' ≠ x → ℓ (v x') < (Fx.card : ℝ) := fun x' hx' ↦ by
      obtain ⟨y₀, hy₀x, hy₀x'⟩ := exists_incident_face_not_incident M hx'.symm
      have hy₀_mem : y₀ ∈ Fx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀x⟩
      rw [hℓ_apply]
      have hle_all : ∀ y ∈ Fx, ⟪v x', f y⟫ ≤ 1 := fun y _ ↦ by
        by_cases hI : M.Incident x' y
        · exact (hinc x' y hI).le
        · exact (hninc x' y hI).le
      have hsum := Finset.sum_lt_sum hle_all ⟨y₀, hy₀_mem, hninc x' y₀ hy₀x'⟩
      simpa using hsum
    have hFx_pos : 0 < Fx.card := by
      obtain ⟨d, hd⟩ := Quotient.exists_rep x
      exact Finset.card_pos.mpr
        ⟨M.faceOf d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, hd, rfl⟩⟩
    have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
      have h1 := hℓ_x
      rw [h0] at h1
      simp only [zero_apply] at h1
      have : (0 : ℝ) < (Fx.card : ℝ) := Nat.cast_pos.mpr hFx_pos
      linarith
    rw [isPolytopeZeroFace_iff, isSupportingHyperplaneFace_iff]
    refine ⟨ℓ, (Fx.card : ℝ), hℓ_ne, fun p hp ↦ ?_, ?_⟩
    · rw [hP_half] at hp
      rw [hℓ_apply]
      have hsum : ∑ y ∈ Fx, ⟪p, f y⟫ ≤ ∑ _y ∈ Fx, (1 : ℝ) :=
        Finset.sum_le_sum fun y _ ↦ hp y
      simpa using hsum
    · ext p
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; exact ⟨subset_convexHull ℝ _ ⟨x, rfl⟩, hℓ_x⟩
      · rintro ⟨hp, hp_eq⟩
        have hp_fin : p ∈ convexHull ℝ ((Finset.univ.image v : Finset E3) : Set E3) := by
          simpa [P, Finset.coe_image] using hp
        have hle_u : ∀ u ∈ Finset.univ.image v, ℓ u ≤ (Fx.card : ℝ) := fun u hu ↦ by
          obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hu
          by_cases hEq : x' = x
          · rw [hEq, hℓ_x]
          · exact (hℓ_lt x' hEq).le
        obtain ⟨w, _, hw1, hwp, hwz⟩ := hsupp_zero hp_fin hp_eq hle_u
        have hw_other : ∀ u ∈ Finset.univ.image v, u ≠ v x → w u = 0 := fun u hu hne ↦ by
          obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hu
          exact hwz _ hu (hℓ_lt x' fun h ↦ hne (congrArg v h))
        have hvx_mem : v x ∈ Finset.univ.image v :=
          Finset.mem_image_of_mem v (Finset.mem_univ x)
        have hwvx : w (v x) = 1 := by
          rw [← hw1, ← Finset.add_sum_erase _ w hvx_mem,
            Finset.sum_eq_zero fun u hu ↦ hw_other u (Finset.mem_of_mem_erase hu)
              (Finset.ne_of_mem_erase hu), add_zero]
        rw [← hwp, ← Finset.add_sum_erase _ (fun u ↦ w u • u) hvx_mem, hwvx, one_smul,
          Finset.sum_eq_zero fun u hu ↦ by
            rw [hw_other u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu), zero_smul],
          add_zero]
  have hv_inj : Function.Injective v := fun x₁ x₂ hEq ↦ by
    by_contra hne
    obtain ⟨y, hy1, hy2⟩ := exists_incident_face_not_incident M hne
    have h1 := hinc x₁ y hy1
    have h2 := hninc x₂ y hy2
    rw [hEq] at h1
    linarith
  -- Bijection M.Vert ≃ {p : E3 // IsPolytopeZeroFace P p}
  have hv_bij : Function.Bijective (fun x : M.Vert ↦ (⟨v x, h0face_v x⟩ :
      {p : E3 // IsPolytopeZeroFace P p})) := by
    constructor
    · intro x₁ x₂ h; exact hv_inj (congrArg Subtype.val h)
    · rintro ⟨p, hp⟩
      obtain ⟨x, rfl⟩ := extremePoints_convexHull_subset hp.mem_extremePoints
      exact ⟨x, rfl⟩
  let eVert : M.Vert ≃ {p : E3 // IsPolytopeZeroFace P p} := Equiv.ofBijective _ hv_bij
  -- 3. Graph isomorphism M.graph ≃g polytopeOneSkeleton P
  refine ⟨P, hP_poly, ⟨{
    toEquiv := eVert
    map_rel_iff' := fun {x₁ x₂} ↦ by
      rw [polytopeOneSkeleton_adj]
      change IsPolytopeOneFace P (v x₁) (v x₂) ↔ M.graph.Adj x₁ x₂
      constructor
      · -- Non-edge exclusion via (A4)
        intro h1face
        rw [isPolytopeOneFace_iff, isSupportingHyperplaneFace_iff] at h1face
        rcases h1face with ⟨hne_v, ℓ, c, hℓne, hℓ_le, hseg_eq⟩
        have hx12 : x₁ ≠ x₂ := fun h ↦ hne_v (congrArg v h)
        let q₀ : E3 := (InnerProductSpace.toDual ℝ E3).symm ℓ
        have hℓ_eq : ∀ p : E3, ℓ p = ⟪p, q₀⟫ := fun p ↦ by
          rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
            LinearIsometryEquiv.apply_symm_apply]
        have hq₀_ne : q₀ ≠ 0 := fun h0 ↦
          hℓne (by ext p; rw [hℓ_eq, h0, inner_zero_right]; rfl)
        have hc_pos : 0 < c := by
          have hmem : (r / ‖q₀‖) • q₀ ∈ P := hball_sub (by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (div_nonneg hr_pos.le (norm_nonneg _)),
              div_mul_cancel₀ _ (norm_pos_iff.mpr hq₀_ne).ne'])
          have h1 := hℓ_le _ hmem
          rw [hℓ_eq, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
          have hpos : 0 < r / ‖q₀‖ * ‖q₀‖ ^ 2 := by positivity
          linarith
        let q : E3 := (1 / c) • q₀
        have hq_mem : q ∈ convexHull ℝ (Set.range f) := by
          rw [hQ_eq]
          intro x
          dsimp only [q]
          rw [real_inner_smul_right, ← hℓ_eq]
          have h1 := hℓ_le (v x) (subset_convexHull ℝ _ ⟨x, rfl⟩)
          rw [one_div, inv_mul_le_iff₀ hc_pos, mul_one]
          exact h1
        have hq_fin : q ∈ convexHull ℝ ((Finset.univ.image f : Finset E3) : Set E3) := by
          simpa [Finset.coe_image] using hq_mem
        obtain ⟨w, hw0, hw1, hwq⟩ := Finset.mem_convexHull'.mp hq_fin
        have hq_v1 : ⟪v x₁, q⟫ = 1 := by
          have h1 : v x₁ ∈ {p ∈ P | ℓ p = c} :=
            hseg_eq ▸ left_mem_segment ℝ (v x₁) (v x₂)
          dsimp only [q]
          rw [real_inner_smul_right, ← hℓ_eq, h1.2, one_div_mul_cancel hc_pos.ne']
        have hq_v2 : ⟪v x₂, q⟫ = 1 := by
          have h2 : v x₂ ∈ {p ∈ P | ℓ p = c} :=
            hseg_eq ▸ right_mem_segment ℝ (v x₁) (v x₂)
          dsimp only [q]
          rw [real_inner_smul_right, ← hℓ_eq, h2.2, one_div_mul_cancel hc_pos.ne']
        -- Every face normal u in the support of w must be incident to any x with ⟪v x, q⟫ = 1
        have hinc_of_pos : ∀ (x : M.Vert) (y : M.Face),
            ⟪v x, q⟫ = 1 → f y ∈ Finset.univ.image f → 0 < w (f y) →
            M.Incident x y := by
          intro x y hxq hu hwu
          by_contra hnI
          have hle_all : ∀ z ∈ Finset.univ.image f, w z * ⟪v x, z⟫ ≤ w z := by
            intro z hz
            obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hz
            have h1 : ⟪v x, f y'⟫ ≤ 1 := by
              by_cases hI : M.Incident x y'
              · exact (hinc x y' hI).le
              · exact (hninc x y' hI).le
            exact mul_le_of_le_one_right (hw0 _ hz) h1
          have hlt : w (f y) * ⟪v x, f y⟫ < w (f y) :=
            mul_lt_of_lt_one_right hwu (hninc x y hnI)
          have hsum_lt := Finset.sum_lt_sum hle_all ⟨f y, hu, hlt⟩
          have hinner_eq : ⟪v x, q⟫ = ∑ z ∈ Finset.univ.image f, w z * ⟪v x, z⟫ := by
            rw [← hwq, inner_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by rw [real_inner_smul_right]
          linarith
        have hsupp_inc : ∀ u ∈ Finset.univ.image f, 0 < w u →
            ∃ y : M.Face, f y = u ∧ M.Incident x₁ y ∧ M.Incident x₂ y := by
          intro u hu hwu
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
          exact ⟨y, rfl, hinc_of_pos x₁ y hq_v1 hu hwu, hinc_of_pos x₂ y hq_v2 hu hwu⟩
        let supp : Finset E3 := (Finset.univ.image f).filter fun u ↦ 0 < w u
        have hsupp_ne : supp.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have h0 : ∑ u ∈ Finset.univ.image f, w u = 0 := Finset.sum_eq_zero fun u hu ↦ by
            have hnot : u ∉ supp := hempty ▸ Finset.notMem_empty u
            have hle : w u ≤ 0 := by
              by_contra hgt; push Not at hgt
              exact hnot (Finset.mem_filter.mpr ⟨hu, hgt⟩)
            exact le_antisymm hle (hw0 u hu)
          linarith
        by_cases htwo : 1 < supp.card
        · obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp htwo
          obtain ⟨y₁, hy₁, hx1y1, hx2y1⟩ :=
            hsupp_inc u₁ (Finset.mem_filter.mp hu₁).1 (Finset.mem_filter.mp hu₁).2
          obtain ⟨y₂, hy₂, hx1y2, hx2y2⟩ :=
            hsupp_inc u₂ (Finset.mem_filter.mp hu₂).1 (Finset.mem_filter.mp hu₂).2
          have hy12 : y₁ ≠ y₂ := fun h ↦ hu12 (hy₁.symm.trans (h ▸ hy₂))
          obtain ⟨d, hd1, hd2, _⟩ :=
            M.exists_shared_edge_of_two_common_verts hy12 hx12 hx1y1 hx1y2 hx2y1 hx2y2
          exact M.graph_adj_iff.mpr ⟨hx12, d, hd1, hd2⟩
        · exfalso
          have hcard1 : supp.card = 1 := by
            have := Finset.card_pos.mpr hsupp_ne; omega
          obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hcard1
          have hu₀_mem : u₀ ∈ supp := hu₀_eq ▸ Finset.mem_singleton_self u₀
          have hu₀_img : u₀ ∈ Finset.univ.image f := (Finset.mem_filter.mp hu₀_mem).1
          obtain ⟨y₀, hy₀_eq, _, _⟩ :=
            hsupp_inc u₀ hu₀_img (Finset.mem_filter.mp hu₀_mem).2
          have hw_zero : ∀ u ∈ Finset.univ.image f, u ≠ u₀ → w u = 0 := by
            intro u hu hne
            by_contra hnz
            have hpos : 0 < w u := lt_of_le_of_ne (hw0 u hu) (Ne.symm hnz)
            have hmem : u ∈ supp := Finset.mem_filter.mpr ⟨hu, hpos⟩
            rw [hu₀_eq, Finset.mem_singleton] at hmem
            exact hne hmem
          have hwu0 : w u₀ = 1 := by
            rw [← hw1, ← Finset.add_sum_erase _ w hu₀_img,
              Finset.sum_eq_zero fun u hu ↦ hw_zero u (Finset.mem_of_mem_erase hu)
                (Finset.ne_of_mem_erase hu), add_zero]
          have hq_eq_f : q = f y₀ := by
            rw [← hwq, ← Finset.add_sum_erase _ (fun u ↦ w u • u) hu₀_img, hwu0, one_smul,
              Finset.sum_eq_zero fun u hu ↦ by
                rw [hw_zero u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu), zero_smul],
              add_zero, hy₀_eq]
          obtain ⟨x₃, hx3_inc, hx31, hx32⟩ := exists_third_vert_incident_face M y₀ x₁ x₂
          have hℓ_x3 : ℓ (v x₃) = c := by
            have h1 : ⟪v x₃, q⟫ = 1 := by rw [hq_eq_f]; exact hinc x₃ y₀ hx3_inc
            dsimp only [q] at h1
            rw [real_inner_smul_right, ← hℓ_eq, one_div, inv_mul_eq_one₀ hc_pos.ne'] at h1
            exact h1.symm
          have hx3_seg : v x₃ ∈ segment ℝ (v x₁) (v x₂) := by
            rw [hseg_eq]
            exact ⟨subset_convexHull ℝ _ ⟨x₃, rfl⟩, hℓ_x3⟩
          rcases hx3_seg with ⟨a, b, ha, hb, hab, hcomb⟩
          have ha_pos : 0 < a := by
            by_contra h0
            have ha0 : a = 0 := le_antisymm (not_lt.mp h0) ha
            have hb1 : b = 1 := by linarith
            rw [ha0, hb1, zero_smul, one_smul, zero_add] at hcomb
            exact hx32 (hv_inj hcomb.symm)
          have hb_pos : 0 < b := by
            by_contra h0
            have hb0 : b = 0 := le_antisymm (not_lt.mp h0) hb
            have ha1 : a = 1 := by linarith
            rw [ha1, hb0, zero_smul, one_smul, add_zero] at hcomb
            exact hx31 (hv_inj hcomb.symm)
          have hext3 := (h0face_v x₃).mem_extremePoints
          have hEq := hext3.2 (subset_convexHull ℝ _ ⟨x₁, rfl⟩)
            (subset_convexHull ℝ _ ⟨x₂, rfl⟩) ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
          exact hx31 (hv_inj hEq.symm)
      · -- Every edge of M is a 1-face of P
        intro hadj
        obtain ⟨hx12, d, hd1, hd2⟩ := M.graph_adj_iff.mp hadj
        let y₁ : M.Face := M.faceOf d
        let y₂ : M.Face := M.faceOf (M.inv d)
        have hy12 : y₁ ≠ y₂ := fun h ↦ M.dual_no_loops d (M.faceOf_eq_iff.mp h)
        have h11 : M.Incident x₁ y₁ := ⟨d, hd1, rfl⟩
        have h21 : M.Incident x₂ y₁ := hd2 ▸ M.incident_vertOf_inv_faceOf d
        have h12 : M.Incident x₁ y₂ := hd1 ▸ M.incident_vertOf_faceOf_inv d
        have h22 : M.Incident x₂ y₂ := ⟨M.inv d, hd2, rfl⟩
        let ℓ : StrongDual ℝ E3 := InnerProductSpace.toDual ℝ E3 (f y₁ + f y₂)
        have hℓ_apply : ∀ p : E3, ℓ p = ⟪p, f y₁⟫ + ⟪p, f y₂⟫ := fun p ↦ by
          simp only [ℓ, InnerProductSpace.toDual_apply_apply, inner_add_left]
          rw [real_inner_comm (f y₁), real_inner_comm (f y₂)]
        have hℓ_x1 : ℓ (v x₁) = 2 := by
          rw [hℓ_apply, hinc x₁ y₁ h11, hinc x₁ y₂ h12]; norm_num
        have hℓ_x2 : ℓ (v x₂) = 2 := by
          rw [hℓ_apply, hinc x₂ y₁ h21, hinc x₂ y₂ h22]; norm_num
        have hℓ_lt : ∀ x : M.Vert, x ≠ x₁ → x ≠ x₂ → ℓ (v x) < 2 := by
          intro x hx1 hx2
          rw [hℓ_apply]
          by_cases hIx1 : M.Incident x y₁
          · have hIx2 : ¬ M.Incident x y₂ := fun hI ↦ by
              rcases M.common_verts_subsingleton_or_pair hy12 h11 h12 h21 h22 hIx1 hI with
                h | h | h
              · exact hx12 h
              · exact hx1 h.symm
              · exact hx2 h.symm
            linarith [hinc x y₁ hIx1, hninc x y₂ hIx2]
          · have hle2 : ⟪v x, f y₂⟫ ≤ 1 := by
              by_cases hI : M.Incident x y₂
              · exact (hinc x y₂ hI).le
              · exact (hninc x y₂ hI).le
            linarith [hninc x y₁ hIx1]
        have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ by
          have h1 := hℓ_x1; rw [h0] at h1; simp only [zero_apply] at h1; norm_num at h1
        rw [isPolytopeOneFace_iff, isSupportingHyperplaneFace_iff]
        refine ⟨fun h ↦ hx12 (hv_inj h), ℓ, 2, hℓ_ne, fun p hp ↦ ?_, ?_⟩
        · rw [hP_half] at hp; rw [hℓ_apply]; linarith [hp y₁, hp y₂]
        · ext p; simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨a, b, ha, hb, hab, rfl⟩
            refine ⟨(convex_convexHull ℝ (Set.range v))
              (subset_convexHull ℝ _ ⟨x₁, rfl⟩)
              (subset_convexHull ℝ _ ⟨x₂, rfl⟩) ha hb hab, ?_⟩
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hℓ_x1, hℓ_x2]; linarith
          · rintro ⟨hp, hp_eq⟩
            have hp_fin : p ∈ convexHull ℝ ((Finset.univ.image v : Finset E3) : Set E3) := by
              simpa [P, Finset.coe_image] using hp
            have hle_u : ∀ u ∈ Finset.univ.image v, ℓ u ≤ 2 := fun u hu ↦ by
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
              by_cases hx1 : x = x₁
              · rw [hx1, hℓ_x1]
              · by_cases hx2 : x = x₂
                · rw [hx2, hℓ_x2]
                · exact (hℓ_lt x hx1 hx2).le
            obtain ⟨w, hw0, hw1, hwp, hwz⟩ := hsupp_zero hp_fin hp_eq hle_u
            have hw_other :
                ∀ u ∈ Finset.univ.image v, u ≠ v x₁ → u ≠ v x₂ → w u = 0 := by
              intro u hu hne1 hne2
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
              exact hwz _ hu (hℓ_lt x (fun h ↦ hne1 (congrArg v h))
                (fun h ↦ hne2 (congrArg v h)))
            have hv1_mem : v x₁ ∈ Finset.univ.image v :=
              Finset.mem_image_of_mem v (Finset.mem_univ x₁)
            have hv2_mem : v x₂ ∈ (Finset.univ.image v).erase (v x₁) :=
              Finset.mem_erase.mpr ⟨fun h ↦ hx12 (hv_inj h).symm,
                Finset.mem_image_of_mem v (Finset.mem_univ x₂)⟩
            have hz : ∀ u ∈ ((Finset.univ.image v).erase (v x₁)).erase (v x₂), w u = 0 :=
              fun u hu ↦ hw_other u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
                (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu)
            have hsum_w : w (v x₁) + w (v x₂) = 1 := by
              rw [← hw1, ← Finset.add_sum_erase _ w hv1_mem,
                ← Finset.add_sum_erase _ w hv2_mem, Finset.sum_eq_zero hz, add_zero]
            have hcomb_p : w (v x₁) • v x₁ + w (v x₂) • v x₂ = p := by
              rw [← hwp, ← Finset.add_sum_erase _ (fun u ↦ w u • u) hv1_mem,
                ← Finset.add_sum_erase _ (fun u ↦ w u • u) hv2_mem,
                Finset.sum_eq_zero fun u hu ↦ by rw [hz u hu, zero_smul], add_zero]
            exact ⟨w (v x₁), w (v x₂), hw0 _ hv1_mem,
              hw0 _ (Finset.mem_of_mem_erase hv2_mem), hsum_w, hcomb_p⟩ }⟩⟩

end PolyhedralLifting

end SimpleGraph
