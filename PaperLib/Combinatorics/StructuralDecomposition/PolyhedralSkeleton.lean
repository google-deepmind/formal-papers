module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import Mathlib.Analysis.Convex.Exposed

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Convex Three-Polytopes and Polyhedral Skeletons

Core definitions and basic convex-geometric properties of convex $3$-polytopes
(`SimpleGraph.IsConvexThreePolytope`), supporting-hyperplane faces
(`SimpleGraph.IsSupportingHyperplaneFace`, `SimpleGraph.IsPolytopeZeroFace`,
`SimpleGraph.IsPolytopeOneFace`), polyhedral $1$-skeletons (`SimpleGraph.polytopeOneSkeleton`),
and $3$-polyhedral graph realizability (`SimpleGraph.IsPolyhedralRealizable`).
-/

@[expose] public section

namespace SimpleGraph

section ConvexThreePolytope

variable {V W : Type*}

/-- A subset $P \subseteq \mathbb{R}^3$ is a *convex $3$-polytope* if it is the convex hull of a
finite set of points in `EuclideanSpace ℝ (Fin 3)` and has affine dimension $3$. -/
def IsConvexThreePolytope (P : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ X : Finset (EuclideanSpace ℝ (Fin 3)),
    P = convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3))) ∧
      Module.finrank ℝ (vectorSpan ℝ P) = 3

/-- Definitional expansion of `SimpleGraph.IsConvexThreePolytope`. -/
theorem isConvexThreePolytope_def (P : Set (EuclideanSpace ℝ (Fin 3))) :
    IsConvexThreePolytope P =
      ∃ X : Finset (EuclideanSpace ℝ (Fin 3)),
        P = convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3))) ∧
          Module.finrank ℝ (vectorSpan ℝ P) = 3 := rfl

@[simp, grind =]
theorem isConvexThreePolytope_iff {P : Set (EuclideanSpace ℝ (Fin 3))} :
    IsConvexThreePolytope P ↔
      ∃ X : Finset (EuclideanSpace ℝ (Fin 3)),
        P = convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3))) ∧
          Module.finrank ℝ (vectorSpan ℝ P) = 3 := Iff.rfl

/-- Every convex $3$-polytope is a convex subset of $\mathbb{R}^3$. -/
theorem IsConvexThreePolytope.convex {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) : Convex ℝ P :=
  let ⟨X, hX, _⟩ := hP; hX ▸ convex_convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3)))

/-- Every convex $3$-polytope is compact. -/
theorem IsConvexThreePolytope.isCompact {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) : IsCompact P :=
  let ⟨X, hX, _⟩ := hP; hX ▸ X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

/-- Every convex $3$-polytope is nonempty. -/
theorem IsConvexThreePolytope.nonempty {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) : P.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  rintro rfl
  rcases hP with ⟨_, _, hdim⟩
  rw [vectorSpan_empty, finrank_bot] at hdim
  omega

/-- Every convex $3$-polytope spans all of $\mathbb{R}^3$ affinely. -/
theorem IsConvexThreePolytope.affineSpan_eq_top {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) : affineSpan ℝ P = ⊤ := by
  have hne : P.Nonempty := hP.nonempty
  rcases hP with ⟨_, _, hdim⟩
  have hdir : (affineSpan ℝ P).direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((direction_affineSpan ℝ P).symm ▸
        hdim.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty
    (hne.mono (subset_affineSpan ℝ P))).mp hdir

/-- A subset $F \subseteq \mathbb{R}^3$ is a *supporting-hyperplane face* of $P$ if there exist a
nonzero continuous linear functional $\ell$ and $c \in \mathbb{R}$ such that $\ell(x) \le c$ on
$P$ and $F = \{x \in P \mid \ell(x) = c\}$. -/
def IsSupportingHyperplaneFace (P F : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) (c : ℝ),
    ℓ ≠ 0 ∧ (∀ x ∈ P, ℓ x ≤ c) ∧ F = {x ∈ P | ℓ x = c}

/-- Definitional expansion of `SimpleGraph.IsSupportingHyperplaneFace`. -/
theorem isSupportingHyperplaneFace_def (P F : Set (EuclideanSpace ℝ (Fin 3))) :
    IsSupportingHyperplaneFace P F =
      ∃ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) (c : ℝ),
        ℓ ≠ 0 ∧ (∀ x ∈ P, ℓ x ≤ c) ∧ F = {x ∈ P | ℓ x = c} := rfl

@[simp, grind =]
theorem isSupportingHyperplaneFace_iff {P F : Set (EuclideanSpace ℝ (Fin 3))} :
    IsSupportingHyperplaneFace P F ↔
      ∃ (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) (c : ℝ),
        ℓ ≠ 0 ∧ (∀ x ∈ P, ℓ x ≤ c) ∧ F = {x ∈ P | ℓ x = c} := Iff.rfl

/-- Every supporting-hyperplane face of `P` is a subset of `P`. -/
theorem IsSupportingHyperplaneFace.subset {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSupportingHyperplaneFace P F) : F ⊆ P := by
  rcases hF with ⟨_, _, _, _, rfl⟩
  exact fun _ hx ↦ hx.1

/-- Every supporting-hyperplane face of `P` is an exposed subset of `P` (`IsExposed ℝ P F`). -/
theorem IsSupportingHyperplaneFace.isExposed {P F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSupportingHyperplaneFace P F) : IsExposed ℝ P F := by
  rcases hF with ⟨ℓ, c, _, hle, rfl⟩
  rintro ⟨x₀, hx₀P, hx₀c⟩
  refine ⟨ℓ, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hxP, hxc⟩ ↦ ⟨hxP, fun y hyP ↦ (hle y hyP).trans_eq hxc.symm⟩,
    fun ⟨hxP, hmax⟩ ↦ ⟨hxP, le_antisymm (hle x hxP) (hx₀c ▸ hmax x₀ hx₀P)⟩⟩

/-- A point $v \in \mathbb{R}^3$ is a *$0$-face* (vertex) of $P$ if $\{v\}$ is a
supporting-hyperplane face of $P$. -/
def IsPolytopeZeroFace (P : Set (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsSupportingHyperplaneFace P {v}

/-- Definitional expansion of `SimpleGraph.IsPolytopeZeroFace`. -/
theorem isPolytopeZeroFace_def (P : Set (EuclideanSpace ℝ (Fin 3)))
    (v : EuclideanSpace ℝ (Fin 3)) :
    IsPolytopeZeroFace P v = IsSupportingHyperplaneFace P {v} := rfl

@[simp, grind =]
theorem isPolytopeZeroFace_iff {P : Set (EuclideanSpace ℝ (Fin 3))}
    {v : EuclideanSpace ℝ (Fin 3)} :
    IsPolytopeZeroFace P v ↔ IsSupportingHyperplaneFace P {v} := Iff.rfl

/-- Every $0$-face of `P` belongs to `P`. -/
theorem IsPolytopeZeroFace.mem {P : Set (EuclideanSpace ℝ (Fin 3))}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : IsPolytopeZeroFace P v) : v ∈ P :=
  hv.subset rfl

/-- Every $0$-face of `P` is an extreme point of `P`. -/
theorem IsPolytopeZeroFace.mem_extremePoints {P : Set (EuclideanSpace ℝ (Fin 3))}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : IsPolytopeZeroFace P v) : v ∈ P.extremePoints ℝ :=
  isExtreme_singleton.mp hv.isExposed.isExtreme

/-- Two points $u, v \in \mathbb{R}^3$ span a *$1$-face* (edge) of $P$ if $u \ne v$ and the
closed segment `segment ℝ u v` is a supporting-hyperplane face of $P$. -/
def IsPolytopeOneFace (P : Set (EuclideanSpace ℝ (Fin 3)))
    (u v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  u ≠ v ∧ IsSupportingHyperplaneFace P (segment ℝ u v)

/-- Definitional expansion of `SimpleGraph.IsPolytopeOneFace`. -/
theorem isPolytopeOneFace_def (P : Set (EuclideanSpace ℝ (Fin 3)))
    (u v : EuclideanSpace ℝ (Fin 3)) :
    IsPolytopeOneFace P u v = (u ≠ v ∧ IsSupportingHyperplaneFace P (segment ℝ u v)) := rfl

@[simp, grind =]
theorem isPolytopeOneFace_iff {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u v : EuclideanSpace ℝ (Fin 3)} :
    IsPolytopeOneFace P u v ↔ u ≠ v ∧ IsSupportingHyperplaneFace P (segment ℝ u v) := Iff.rfl

/-- Endpoints of a $1$-face are distinct. -/
theorem IsPolytopeOneFace.ne {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u v : EuclideanSpace ℝ (Fin 3)} (h : IsPolytopeOneFace P u v) : u ≠ v := h.1

/-- `IsPolytopeOneFace P` is symmetric in its endpoints. -/
theorem IsPolytopeOneFace.symm {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u v : EuclideanSpace ℝ (Fin 3)} (h : IsPolytopeOneFace P u v) :
    IsPolytopeOneFace P v u :=
  ⟨h.1.symm, segment_symm ℝ u v ▸ h.2⟩

/-- The closed segment of a $1$-face is a supporting-hyperplane face of `P`. -/
theorem IsPolytopeOneFace.isSupportingHyperplaneFace {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u v : EuclideanSpace ℝ (Fin 3)} (h : IsPolytopeOneFace P u v) :
    IsSupportingHyperplaneFace P (segment ℝ u v) := h.2

/-- The left endpoint of a $1$-face of `P` belongs to `P`. -/
theorem IsPolytopeOneFace.left_mem {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u v : EuclideanSpace ℝ (Fin 3)} (h : IsPolytopeOneFace P u v) : u ∈ P :=
  h.2.subset (left_mem_segment ℝ u v)

/-- The right endpoint of a $1$-face of `P` belongs to `P`. -/
theorem IsPolytopeOneFace.right_mem {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u v : EuclideanSpace ℝ (Fin 3)} (h : IsPolytopeOneFace P u v) : v ∈ P :=
  h.2.subset (right_mem_segment ℝ u v)

/-- The polyhedral $1$-skeleton $\mathrm{skel}_1(P)$ of $P \subseteq \mathbb{R}^3$: the simple
graph on the $0$-faces `{v // IsPolytopeZeroFace P v}` in which two $0$-faces are adjacent if and
only if they span a $1$-face `IsPolytopeOneFace P u.1 v.1`. -/
def polytopeOneSkeleton (P : Set (EuclideanSpace ℝ (Fin 3))) :
    SimpleGraph {v : EuclideanSpace ℝ (Fin 3) // IsPolytopeZeroFace P v} where
  Adj u v := IsPolytopeOneFace P u.val v.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Definitional expansion of `SimpleGraph.polytopeOneSkeleton`. -/
theorem polytopeOneSkeleton_def (P : Set (EuclideanSpace ℝ (Fin 3))) :
    polytopeOneSkeleton P =
      SimpleGraph.mk
        (fun u v : {v : EuclideanSpace ℝ (Fin 3) // IsPolytopeZeroFace P v} ↦
          IsPolytopeOneFace P u.val v.val)
        ⟨fun _ _ h ↦ h.symm⟩ ⟨fun _ h ↦ h.ne rfl⟩ := rfl

@[simp, grind =]
theorem polytopeOneSkeleton_adj {P : Set (EuclideanSpace ℝ (Fin 3))}
    {u v : {v : EuclideanSpace ℝ (Fin 3) // IsPolytopeZeroFace P v}} :
    (polytopeOneSkeleton P).Adj u v ↔ IsPolytopeOneFace P u.val v.val := Iff.rfl

/-- For every convex $3$-polytope `P`, a point is a supporting-hyperplane $0$-face if and only if
it is an extreme point of `P`. -/
theorem IsConvexThreePolytope.isPolytopeZeroFace_iff_mem_extremePoints
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsConvexThreePolytope P)
    {v : EuclideanSpace ℝ (Fin 3)} :
    IsPolytopeZeroFace P v ↔ v ∈ P.extremePoints ℝ := by
  classical
  refine ⟨IsPolytopeZeroFace.mem_extremePoints, fun hv ↦ ?_⟩
  rcases hP with ⟨X, rfl, hdim⟩
  have hvX : v ∈ X := extremePoints_convexHull_subset hv
  have hsdiff : Convex ℝ (convexHull ℝ (X : Set _) \ {v}) :=
    (isExtreme_singleton.mpr hv).convex_sdiff (convex_convexHull ℝ _)
  let Q : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ ((X.erase v : Finset _) : Set _)
  have hQsub : Q ⊆ convexHull ℝ (X : Set _) \ {v} :=
    convexHull_min (fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_erase] at hx
      exact ⟨subset_convexHull ℝ _ hx.2, hx.1⟩) hsdiff
  have hvQ : v ∉ Q := fun hmem ↦ (hQsub hmem).2 rfl
  have hQne : Q.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, convexHull_eq_empty, Finset.coe_eq_empty] at hne
    have hPsub : convexHull ℝ (X : Set _) ⊆ {v} := convexHull_min (fun x hx ↦ by
      by_contra hxv; exact Finset.notMem_empty x (hne ▸ Finset.mem_erase.mpr ⟨hxv, hx⟩))
      (convex_singleton v)
    have hle := Submodule.finrank_mono (vectorSpan_mono ℝ hPsub)
    rw [vectorSpan_singleton, finrank_bot] at hle; omega
  obtain ⟨ℓ, u, hltQ, hltv⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((X.erase v).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hvQ
  have hℓne : ℓ ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := hQne
    have h1 := hltQ q hq
    rw [h0] at h1 hltv; simp only [zero_apply] at h1 hltv; linarith
  have hXle : ∀ x ∈ (X : Set _), ℓ x ≤ ℓ v := fun x hx ↦ by
    by_cases hxv : x = v
    · exact hxv ▸ le_rfl
    · exact le_of_lt (lt_trans (hltQ x (subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hx⟩)))) hltv)
  refine ⟨ℓ, ℓ v, hℓne,
    convexHull_min (𝕜 := ℝ) (t := {y | ℓ y ≤ ℓ v}) hXle (convex_halfSpace_le ℓ.isLinear (ℓ v)), ?_⟩
  ext y
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨by rintro rfl; exact ⟨subset_convexHull ℝ _ hvX, rfl⟩, fun ⟨hy, hyc⟩ ↦ ?_⟩
  obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.mp hy
  have hdiff0 : ∑ x ∈ X, w x * (ℓ v - ℓ x) = 0 := by
    have hmap : ℓ y = ∑ x ∈ X, w x * ℓ x := by
      rw [← hwy, map_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [map_smul, smul_eq_mul]
    calc ∑ x ∈ X, w x * (ℓ v - ℓ x)
        = (∑ x ∈ X, w x) * ℓ v - ∑ x ∈ X, w x * ℓ x := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hw1, one_mul, ← hmap, hyc, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
    mul_nonneg (hw0 x hx) (sub_nonneg.mpr (hXle x hx))).mp hdiff0
  have hw_other : ∀ x ∈ X, x ≠ v → w x = 0 := fun x hx hxv ↦
    (mul_eq_zero.mp (hterm x hx)).resolve_right (sub_pos.mpr (lt_trans (hltQ x
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hx⟩)))) hltv)).ne'
  have hwv : w v = 1 := by
    rw [← hw1, ← Finset.add_sum_erase X w hvX,
      Finset.sum_eq_zero fun x hx ↦ hw_other x (Finset.mem_of_mem_erase hx)
        (Finset.ne_of_mem_erase hx), add_zero]
  rw [← hwy, ← Finset.add_sum_erase X (fun x ↦ w x • x) hvX, hwv, one_smul,
    Finset.sum_eq_zero fun x hx ↦ by
      rw [hw_other x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx), zero_smul],
    add_zero]

/-- Every convex $3$-polytope has finitely many $0$-faces. -/
theorem IsConvexThreePolytope.finite_isPolytopeZeroFace {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) :
    {v : EuclideanSpace ℝ (Fin 3) | IsPolytopeZeroFace P v}.Finite := by
  rcases hP with ⟨X, hX, _⟩
  refine X.finite_toSet.subset fun v hv ↦ ?_
  have hv' : v ∈ (convexHull ℝ (X : Set (EuclideanSpace ℝ (Fin 3)))).extremePoints ℝ :=
    hX ▸ hv.mem_extremePoints
  exact extremePoints_convexHull_subset hv'

/-- Every convex $3$-polytope equals the convex hull of its $0$-faces. -/
theorem IsConvexThreePolytope.convexHull_zeroFaces_eq {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) :
    convexHull ℝ {v : EuclideanSpace ℝ (Fin 3) | IsPolytopeZeroFace P v} = P := by
  have heq : {v : EuclideanSpace ℝ (Fin 3) | IsPolytopeZeroFace P v} = P.extremePoints ℝ := by
    ext v; exact hP.isPolytopeZeroFace_iff_mem_extremePoints
  rw [heq]
  have hfin : (P.extremePoints ℝ).Finite := heq ▸ hP.finite_isPolytopeZeroFace
  have hcl : closure (convexHull ℝ (P.extremePoints ℝ)) = P :=
    closure_convexHull_extremePoints hP.isCompact hP.convex
  rwa [(hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hcl

/-- Every convex $3$-polytope has at least $4$ distinct $0$-faces. -/
theorem four_le_ncard_zeroFaces_of_isConvexThreePolytope {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : IsConvexThreePolytope P) :
    4 ≤ {v : EuclideanSpace ℝ (Fin 3) | IsPolytopeZeroFace P v}.ncard := by
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := {v | IsPolytopeZeroFace P v}
  have hZfin : Z.Finite := hP.finite_isPolytopeZeroFace
  have hZne : Z.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hPempty : P = ∅ := by
      rw [← hP.convexHull_zeroFaces_eq]; change convexHull ℝ Z = ∅; rw [hne, convexHull_empty]
    exact Set.not_nonempty_empty (hPempty ▸ hP.nonempty)
  have hspan : vectorSpan ℝ P = vectorSpan ℝ Z := by
    rw [← direction_affineSpan, ← hP.convexHull_zeroFaces_eq, affineSpan_convexHull,
      direction_affineSpan]
  have hdim : Module.finrank ℝ (vectorSpan ℝ Z) = 3 := by
    rcases hP with ⟨_, _, hd⟩; rwa [← hspan]
  let : Fintype Z := hZfin.fintype
  let : Nonempty Z := hZne.to_subtype
  have hle := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : Z → EuclideanSpace ℝ (Fin 3))
  rw [Subtype.range_coe, hdim, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'] at hle
  exact hle

/-- A simple graph `G` is *polyhedrally realizable* (a $3$-polytopal graph) if it is isomorphic to
the $1$-skeleton `polytopeOneSkeleton P` of some convex $3$-polytope
$P \subseteq \mathbb{R}^3$. -/
def IsPolyhedralRealizable (G : SimpleGraph V) : Prop :=
  ∃ P : Set (EuclideanSpace ℝ (Fin 3)),
    IsConvexThreePolytope P ∧ Nonempty (G ≃g polytopeOneSkeleton P)

/-- Definitional expansion of `SimpleGraph.IsPolyhedralRealizable`. -/
theorem isPolyhedralRealizable_def (G : SimpleGraph V) :
    G.IsPolyhedralRealizable =
      ∃ P : Set (EuclideanSpace ℝ (Fin 3)),
        IsConvexThreePolytope P ∧ Nonempty (G ≃g polytopeOneSkeleton P) := rfl

@[simp, grind =]
theorem isPolyhedralRealizable_iff {G : SimpleGraph V} :
    G.IsPolyhedralRealizable ↔
      ∃ P : Set (EuclideanSpace ℝ (Fin 3)),
        IsConvexThreePolytope P ∧ Nonempty (G ≃g polytopeOneSkeleton P) := Iff.rfl

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsPolyhedralRealizable`. -/
theorem Iso.isPolyhedralRealizable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsPolyhedralRealizable ↔ H.IsPolyhedralRealizable :=
  ⟨fun ⟨P, hP, ⟨f⟩⟩ ↦ ⟨P, hP, ⟨e.symm.trans f⟩⟩,
    fun ⟨P, hP, ⟨f⟩⟩ ↦ ⟨P, hP, ⟨e.trans f⟩⟩⟩

/-- Every polyhedrally realizable simple graph has a finite vertex type. -/
theorem IsPolyhedralRealizable.finite {G : SimpleGraph V} (hG : G.IsPolyhedralRealizable) :
    Finite V := by
  rcases hG with ⟨P, hP, ⟨e⟩⟩
  have : Finite {v : EuclideanSpace ℝ (Fin 3) // IsPolytopeZeroFace P v} :=
    hP.finite_isPolytopeZeroFace.to_subtype
  exact Finite.of_equiv _ e.toEquiv.symm

/-- Every polyhedrally realizable simple graph has at least $4$ vertices. -/
theorem IsPolyhedralRealizable.four_le_natCard {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : 4 ≤ Nat.card V := by
  rcases hG with ⟨P, hP, ⟨e⟩⟩
  have hcard : Nat.card V = {v : EuclideanSpace ℝ (Fin 3) | IsPolytopeZeroFace P v}.ncard := by
    rw [Nat.card_congr e.toEquiv]
    exact Nat.card_coe_set_eq {v : EuclideanSpace ℝ (Fin 3) | IsPolytopeZeroFace P v}
  rw [hcard]
  exact four_le_ncard_zeroFaces_of_isConvexThreePolytope hP

/-- No simple graph with `Nat.card V ≤ 3` is polyhedrally realizable. -/
theorem not_isPolyhedralRealizable_of_card_le_three (G : SimpleGraph V)
    (hcard : Nat.card V ≤ 3) : ¬ G.IsPolyhedralRealizable := fun hG ↦ by
  have := hG.four_le_natCard; omega

end ConvexThreePolytope

end SimpleGraph
