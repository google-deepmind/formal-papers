module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.ExtremalContraction
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Geometry.Convex.Cone.Basic
import TauCeti.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.Face.Generation
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Cones: Adjacent Extremal Rays, Ewald's Lemma, and Facet Separation

Algebraic geometry of pointed polyhedral cones over any linearly ordered field $K$, without
topological or Archimedean hypotheses: linear spans, adjacent extremal rays, facets, three-ray
linear independence, Krein–Milman generation, quotient cones modulo a ray, Ewald's lemma, facet
codimension-$1$ and separation, Casagrande's two-positive-rays theorem, and concrete witnesses.

## Main declarations

- `linearSpan`, `AreAdjacentExtremalRays`, `IsFacetOf`, `IsFaceOf.fg`,
  `linearIndependent_three_extremalRayGens`,
  `finrank_inf_ker_add_three_eq_of_three_extremalRayGens`, `FG.eq_hull_extremalRayGens`,
  `FG.exists_extremalRayGen_pos_of_exists_pos`, `FG.fg_map_mkQ_ray`, `FG.salient_map_mkQ_ray`,
  `FG.exists_areAdjacentExtremalRays_map_eq`, `FG.linearSpan_eq_sup_adjacentExtremalRays`,
  `FG.finrank_linearSpan_le_sup_adjacentExtremalRays_add_one`,
  `IsFacetOf.finrank_linearSpan_add_one_eq`, `IsFacetOf.linearSpan_eq_inf_ker`,
  `FG.exists_isFacetOf_le_not_le`, `FG.exists_two_pos_extremalRayGens`,
  `finThreeOrthantCone`, `finThreeSquarePyramidGen`, `finThreeSquarePyramidCone`.

## References

* Cinzia Casagrande, *Fano 4-folds with $b_2>12$ are products of surfaces*, arXiv:2301.11953
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PointedCone

/-! ### 1. Linear span, adjacent extremal rays, and facets -/

section LinearSpanAndDefs

variable {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommMonoid V] [Module R V]

/-- The $R$-linear span of a pointed cone $C \subseteq V$, namely `Submodule.span R (C : Set V)`. -/
def linearSpan (C : PointedCone R V) : Submodule R V := Submodule.span R (C : Set V)

/-- Definitional unfolding of `PointedCone.linearSpan`. -/
theorem linearSpan_def (C : PointedCone R V) : C.linearSpan = Submodule.span R (C : Set V) := rfl

/-- Every pointed cone is contained in its linear span. -/
theorem subset_linearSpan (C : PointedCone R V) : (C : Set V) ⊆ C.linearSpan :=
  Submodule.subset_span

/-- Membership in a pointed cone implies membership in its linear span. -/
theorem mem_linearSpan_of_mem {C : PointedCone R V} {x : V} (hx : x ∈ C) : x ∈ C.linearSpan :=
  C.subset_linearSpan hx

/-- Passing to the linear span is monotone with respect to cone inclusion. -/
theorem linearSpan_mono {C₁ C₂ : PointedCone R V} (h : C₁ ≤ C₂) : C₁.linearSpan ≤ C₂.linearSpan :=
  Submodule.span_mono h

/-- The linear span of the zero cone is `⊥`. -/
@[simp, grind =] theorem linearSpan_bot : (⊥ : PointedCone R V).linearSpan = ⊥ := by
  simp [linearSpan]

/-- The linear span of a conic hull `hull R s` equals the `R`-linear span of `s`. -/
@[simp, grind =] theorem linearSpan_hull (s : Set V) : (hull R s).linearSpan = Submodule.span R s :=
  Submodule.span_span_of_tower (Nonneg R) R s

/-- The linear span of a conic ray `R ∙₊ v` is the line `R ∙ v`. -/
theorem linearSpan_ray (v : V) : (R ∙₊ v).linearSpan = R ∙ v := linearSpan_hull {v}

/-- The linear span of a supremum of pointed cones equals the supremum of their linear spans. -/
@[simp] theorem linearSpan_sup (C₁ C₂ : PointedCone R V) :
    (C₁ ⊔ C₂).linearSpan = C₁.linearSpan ⊔ C₂.linearSpan := by
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
    (sup_le (linearSpan_mono le_sup_left) (linearSpan_mono le_sup_right))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_linearSpan_of_mem hy))
    (Submodule.mem_sup_right (mem_linearSpan_of_mem hz))

/-- Linear span commutes with mapping a pointed cone along an `R`-linear map. -/
theorem linearSpan_map {W : Type*} [AddCommMonoid W] [Module R W] (f : V →ₗ[R] W)
    (C : PointedCone R V) : (C.map f).linearSpan = C.linearSpan.map f := by
  rw [linearSpan, linearSpan, Submodule.map_span]; rfl

/-- The linear span of a finitely generated pointed cone is finitely generated as an `R`-module. -/
theorem FG.linearSpan_fg {C : PointedCone R V} (hC : C.FG) : C.linearSpan.FG := by
  obtain ⟨s, hs⟩ := hC; rw [← hs, linearSpan_hull]; exact Submodule.fg_span s.finite_toSet

end LinearSpanAndDefs

/-- For a nonzero vector $v \in V$, the linear span of $R \cdot_+ v$ has dimension $1$. -/
theorem finrank_linearSpan_ray_eq_one {R V : Type*} [DivisionRing R] [PartialOrder R]
    [IsOrderedRing R] [AddCommGroup V] [Module R V] {v : V} (hv : v ≠ 0) :
    Module.finrank R (R ∙₊ v).linearSpan = 1 := by
  rw [linearSpan_ray, finrank_span_singleton hv]

section AdjacencyAndFacetDefs

variable {R V : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup V] [Module R V]

/-- An extremal ray generator of a face $\tau$ of $C$ is an extremal ray generator of $C$. -/
theorem IsExtremalRayGen.of_isFaceOf {C τ : PointedCone R V} {v : V}
    (hτ : τ.IsFaceOf C) (hv : τ.IsExtremalRayGen v) : C.IsExtremalRayGen v := ⟨hv.1, hv.2.trans hτ⟩

/-- An extremal ray of a face $\tau$ of $C$ is an extremal ray of $C$. -/
theorem IsExtremalRay.of_isFaceOf {C τ F : PointedCone R V}
    (hτ : τ.IsFaceOf C) (hF : τ.IsExtremalRay F) : C.IsExtremalRay F := by
  obtain ⟨v, rfl, hv⟩ := hF; exact ⟨v, rfl, hv.of_isFaceOf hτ⟩

/-- Two subcones $R_1, R_2$ of $C$ are **adjacent extremal rays** of $C$ if both are extremal rays
of $C$, $R_1 \ne R_2$, and their conic join $R_1 \sqcup R_2$ is a face of $C$. -/
def AreAdjacentExtremalRays (C R₁ R₂ : PointedCone R V) : Prop :=
  C.IsExtremalRay R₁ ∧ C.IsExtremalRay R₂ ∧ R₁ ≠ R₂ ∧ (R₁ ⊔ R₂).IsFaceOf C

/-- Definitional unfolding of `PointedCone.AreAdjacentExtremalRays`. -/
theorem areAdjacentExtremalRays_def (C R₁ R₂ : PointedCone R V) :
    C.AreAdjacentExtremalRays R₁ R₂ =
      (C.IsExtremalRay R₁ ∧ C.IsExtremalRay R₂ ∧ R₁ ≠ R₂ ∧ (R₁ ⊔ R₂).IsFaceOf C) := rfl

/-- Characterization of `PointedCone.AreAdjacentExtremalRays`. -/
@[grind =] theorem areAdjacentExtremalRays_iff {C R₁ R₂ : PointedCone R V} :
    C.AreAdjacentExtremalRays R₁ R₂ ↔
      C.IsExtremalRay R₁ ∧ C.IsExtremalRay R₂ ∧ R₁ ≠ R₂ ∧ (R₁ ⊔ R₂).IsFaceOf C := Iff.rfl

/-- The left ray of an adjacent pair is an extremal ray of $C$. -/
theorem AreAdjacentExtremalRays.isExtremalRay_left {C R₁ R₂ : PointedCone R V}
    (h : C.AreAdjacentExtremalRays R₁ R₂) : C.IsExtremalRay R₁ := h.1

/-- The right ray of an adjacent pair is an extremal ray of $C$. -/
theorem AreAdjacentExtremalRays.isExtremalRay_right {C R₁ R₂ : PointedCone R V}
    (h : C.AreAdjacentExtremalRays R₁ R₂) : C.IsExtremalRay R₂ := h.2.1

/-- Adjacent extremal rays are distinct. -/
theorem AreAdjacentExtremalRays.ne {C R₁ R₂ : PointedCone R V}
    (h : C.AreAdjacentExtremalRays R₁ R₂) : R₁ ≠ R₂ := h.2.2.1

/-- The conic join $R_1 \sqcup R_2$ of adjacent extremal rays is a face of $C$. -/
theorem AreAdjacentExtremalRays.sup_isFaceOf {C R₁ R₂ : PointedCone R V}
    (h : C.AreAdjacentExtremalRays R₁ R₂) : (R₁ ⊔ R₂).IsFaceOf C := h.2.2.2

/-- Adjacency of extremal rays is symmetric. -/
theorem AreAdjacentExtremalRays.symm {C R₁ R₂ : PointedCone R V}
    (h : C.AreAdjacentExtremalRays R₁ R₂) : C.AreAdjacentExtremalRays R₂ R₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, sup_comm R₁ R₂ ▸ h.2.2.2⟩

/-- Adjacency of extremal rays transfers from a face $\tau$ of $C$ to $C$. -/
theorem AreAdjacentExtremalRays.of_isFaceOf {C τ R₁ R₂ : PointedCone R V}
    (hτ : τ.IsFaceOf C) (h : τ.AreAdjacentExtremalRays R₁ R₂) : C.AreAdjacentExtremalRays R₁ R₂ :=
  ⟨h.1.of_isFaceOf hτ, h.2.1.of_isFaceOf hτ, h.2.2.1, h.2.2.2.trans hτ⟩

/-- A subcone $\tau$ is a **facet** of a pointed cone $C$ if it is a maximal proper face of $C$. -/
def IsFacetOf (C τ : PointedCone R V) : Prop :=
  τ.IsFaceOf C ∧ τ ≠ C ∧ ∀ F : PointedCone R V, F.IsFaceOf C → τ ≤ F → F = τ ∨ F = C

/-- Definitional unfolding of `PointedCone.IsFacetOf`. -/
theorem isFacetOf_def (C τ : PointedCone R V) :
    C.IsFacetOf τ =
      (τ.IsFaceOf C ∧ τ ≠ C ∧ ∀ F : PointedCone R V, F.IsFaceOf C → τ ≤ F → F = τ ∨ F = C) := rfl

/-- Characterization of `PointedCone.IsFacetOf`. -/
@[grind =] theorem isFacetOf_iff {C τ : PointedCone R V} :
    C.IsFacetOf τ ↔
      τ.IsFaceOf C ∧ τ ≠ C ∧ ∀ F : PointedCone R V, F.IsFaceOf C → τ ≤ F → F = τ ∨ F = C := Iff.rfl

/-- Every facet of $C$ is a face of $C$. -/
theorem IsFacetOf.isFaceOf {C τ : PointedCone R V} (h : C.IsFacetOf τ) : τ.IsFaceOf C := h.1

/-- Every facet of $C$ is a proper subcone of $C$. -/
theorem IsFacetOf.ne {C τ : PointedCone R V} (h : C.IsFacetOf τ) : τ ≠ C := h.2.1

/-- Any face of $C$ containing a facet $\tau$ equals either $\tau$ or $C$. -/
theorem IsFacetOf.eq_or_eq_of_le {C τ F : PointedCone R V} (h : C.IsFacetOf τ)
    (hF : F.IsFaceOf C) (hle : τ ≤ F) : F = τ ∨ F = C := h.2.2 F hF hle

/-- Every face of a finitely generated pointed cone is finitely generated. -/
theorem IsFaceOf.fg {C F : PointedCone R V} (hF : F.IsFaceOf C) (hC : C.FG) : F.FG := by
  obtain ⟨s, hs⟩ := hC; rw [hF.eq_hull_inter_of_eq_hull hs.symm]
  exact Submodule.fg_span (s.finite_toSet.inter_of_left _)

end AdjacencyAndFacetDefs

/-! ### 2. Three-ray linear independence and Krein–Milman generation -/

section FieldCones

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

private lemma not_mem_ray_of_ne {C : PointedCone K V} {u v : V}
    (hu : C.IsExtremalRayGen u) (hne : (K ∙₊ u) ≠ (K ∙₊ v)) : u ∉ K ∙₊ v := fun hmem ↦ by
  obtain ⟨r, hr, hr_eq⟩ := mem_hull_singleton.mp hmem
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp at hr_eq; exact hu.ne_zero hr_eq.symm
  · exact hne (by rw [← hr_eq, hull_singleton_smul_of_pos hr_pos])

private lemma eq_zero_of_smul_add_eq_zero {C : PointedCone K V}
    (hC : (C : ConvexCone K V).Salient) {x y : V} (hx : x ∈ C) (hx0 : x ≠ 0) (hy : y ∈ C)
    {p : K} (hp : 0 ≤ p) (hs : p • x + y = 0) : p = 0 := by
  by_contra hp0
  exact hC (p • x) (C.smul_mem hp hx) (smul_ne_zero hp0 hx0) ((neg_eq_iff_add_eq_zero.mpr hs) ▸ hy)

private lemma eq_zero_of_add_add_eq_zero {C : PointedCone K V} (hC : (C : ConvexCone K V).Salient)
    {u v w : V} (hu : C.IsExtremalRayGen u) (hv : C.IsExtremalRayGen v) (hw : C.IsExtremalRayGen w)
    {a b d : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hsum : a • u + b • v + d • w = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 :=
  ⟨eq_zero_of_smul_add_eq_zero hC hu.mem hu.ne_zero (C.add_mem (C.smul_mem hb hv.mem)
      (C.smul_mem hd hw.mem)) ha (by rw [← add_assoc]; exact hsum),
    eq_zero_of_smul_add_eq_zero hC hv.mem hv.ne_zero (C.add_mem (C.smul_mem ha hu.mem)
      (C.smul_mem hd hw.mem)) hb (by rw [← add_assoc, add_comm (b • v)]; exact hsum),
    eq_zero_of_smul_add_eq_zero hC hw.mem hw.ne_zero (C.add_mem (C.smul_mem ha hu.mem)
      (C.smul_mem hb hv.mem)) hd (by rw [add_comm]; exact hsum)⟩

private lemma eq_zero_of_add_eq_smul {C : PointedCone K V}
    {u v w : V} (hu : C.IsExtremalRayGen u) (hv : C.IsExtremalRayGen v) (hw : C.IsExtremalRayGen w)
    (huw : (K ∙₊ u) ≠ (K ∙₊ w)) (hvw : (K ∙₊ v) ≠ (K ∙₊ w))
    {a b d : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (heq : a • u + b • v = d • w) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  have h0 {x y : V} {p q : K} (hx : C.IsExtremalRayGen x) (hy : y ∈ C)
      (hne : (K ∙₊ x) ≠ (K ∙₊ w)) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p • x + q • y = d • w) :
      p = 0 :=
    by_contra fun hp0 ↦ not_mem_ray_of_ne hx hne (hw.isFaceOf.mem_of_smul_add_mem hx.mem
      (C.smul_mem hq hy) (lt_of_le_of_ne hp (Ne.symm hp0))
      (hs ▸ mem_hull_singleton.mpr ⟨d, hd, rfl⟩))
  have ha0 : a = 0 := h0 hu hv.mem huw ha hb heq
  have hb0 : b = 0 := h0 hv hu.mem hvw hb ha (by rw [add_comm]; exact heq)
  rw [ha0, hb0, zero_smul, zero_smul, add_zero] at heq
  exact ⟨ha0, hb0, (smul_eq_zero.mp heq.symm).resolve_right hw.ne_zero⟩

/-- **Three-distinct-extremal-rays linear independence.** For any salient pointed cone $C$ over a
linearly ordered field $K$, any three extremal ray generators spanning pairwise distinct rays of $C$
are $K$-linearly independent. -/
theorem linearIndependent_three_extremalRayGens {C : PointedCone K V}
    (hC : (C : ConvexCone K V).Salient) {v₁ v₂ v₃ : V}
    (h₁ : C.IsExtremalRayGen v₁) (h₂ : C.IsExtremalRayGen v₂) (h₃ : C.IsExtremalRayGen v₃)
    (h₁₂ : (K ∙₊ v₁) ≠ (K ∙₊ v₂)) (h₁₃ : (K ∙₊ v₁) ≠ (K ∙₊ v₃))
    (h₂₃ : (K ∙₊ v₂) ≠ (K ∙₊ v₃)) : LinearIndependent K ![v₁, v₂, v₃] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hc
  have hcase (a b d : K) (hd : 0 ≤ d) (hs : a • v₁ + b • v₂ + d • v₃ = 0) :
      a = 0 ∧ b = 0 ∧ d = 0 := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · exact eq_zero_of_add_add_eq_zero hC h₁ h₂ h₃ ha hb hd hs
    · obtain ⟨x, y, z⟩ := eq_zero_of_add_eq_smul h₁ h₃ h₂ h₁₂ h₂₃.symm ha hd (neg_nonneg.mpr hb)
        (by rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add, add_right_comm]; exact hs)
      exact ⟨x, neg_eq_zero.mp z, y⟩
    · obtain ⟨x, y, z⟩ := eq_zero_of_add_eq_smul h₂ h₃ h₁ h₁₂.symm h₁₃.symm hb hd
        (neg_nonneg.mpr ha)
        (by rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add, add_comm, ← add_assoc]; exact hs)
      exact ⟨neg_eq_zero.mp z, x, y⟩
    · obtain ⟨x, y, z⟩ := eq_zero_of_add_eq_smul h₁ h₂ h₃ h₁₃ h₂₃ (neg_nonneg.mpr ha)
        (neg_nonneg.mpr hb) hd (by
          rw [neg_smul, neg_smul, ← sub_eq_zero,
            show -(a • v₁) + -(b • v₂) - d • v₃ = -(a • v₁ + b • v₂ + d • v₃) by abel, hs,
            neg_zero])
      exact ⟨neg_eq_zero.mp x, neg_eq_zero.mp y, z⟩
  have h012 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    rcases le_total 0 (c 2) with h2 | h2
    · exact hcase (c 0) (c 1) (c 2) h2 hc
    · obtain ⟨x, y, z⟩ := hcase (-c 0) (-c 1) (-c 2) (neg_nonneg.mpr h2) (by
        rw [neg_smul, neg_smul, neg_smul, show -(c 0 • v₁) + -(c 1 • v₂) + -(c 2 • v₃) =
          -(c 0 • v₁ + c 1 • v₂ + c 2 • v₃) by abel, hc, neg_zero])
      exact ⟨neg_eq_zero.mp x, neg_eq_zero.mp y, neg_eq_zero.mp z⟩
  intro i; fin_cases i <;> simp [h012]

/-- **Codimension-3 hyperplane intersection.** For `[Module.Finite K V]` and three functionals
$\varphi_1, \varphi_2, \varphi_3 \in V^*$ generating pairwise distinct extremal rays of a salient
cone in $V^*$, $\dim_K (\ker \varphi_1 \sqcap \ker \varphi_2 \sqcap \ker \varphi_3) + 3 =
\dim_K V$. -/
theorem finrank_inf_ker_add_three_eq_of_three_extremalRayGens [Module.Finite K V]
    {C : PointedCone K (Module.Dual K V)} (hC : (C : ConvexCone K (Module.Dual K V)).Salient)
    {φ₁ φ₂ φ₃ : Module.Dual K V}
    (h₁ : C.IsExtremalRayGen φ₁) (h₂ : C.IsExtremalRayGen φ₂) (h₃ : C.IsExtremalRayGen φ₃)
    (h₁₂ : (K ∙₊ φ₁) ≠ (K ∙₊ φ₂)) (h₁₃ : (K ∙₊ φ₁) ≠ (K ∙₊ φ₃))
    (h₂₃ : (K ∙₊ φ₂) ≠ (K ∙₊ φ₃)) :
    Module.finrank K (LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ ⊓ LinearMap.ker φ₃ : Submodule K V) + 3 =
      Module.finrank K V := by
  have hli := linearIndependent_three_extremalRayGens hC h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  let T : V →ₗ[K] (Fin 3 → K) := LinearMap.pi ![φ₁, φ₂, φ₃]
  have hker : LinearMap.ker T = LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂ ⊓ LinearMap.ker φ₃ := by
    ext v; simp only [LinearMap.mem_ker, Submodule.mem_inf, T]
    exact ⟨fun h ↦ ⟨⟨congrFun h 0, congrFun h 1⟩, congrFun h 2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
  have hrange : LinearMap.range T = ⊤ := by
    by_contra hne
    obtain ⟨ψ, hψ_ne, hψ_map⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    have hcoeff := Fintype.linearIndependent_iff.mp hli (fun i ↦ ψ (Pi.single i 1)) <| by
      ext v
      have hv0 : ψ (T v) = 0 :=
        (Submodule.mem_bot K).mp (hψ_map ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self T v))
      rw [show T v = ∑ i : Fin 3, (![φ₁, φ₂, φ₃] i v) • Pi.single i (1 : K) by
        ext j; simp [T, Pi.single_apply], map_sum] at hv0
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
        map_smul, mul_comm (ψ (Pi.single _ 1))] using hv0
    refine hψ_ne (LinearMap.ext fun y ↦ ?_)
    rw [show y = ∑ i : Fin 3, y i • Pi.single i (1 : K) by ext j; simp [Pi.single_apply], map_sum]
    simp [map_smul, hcoeff]
  have hrn := T.finrank_range_add_finrank_ker
  rw [hker, hrange, finrank_top, Module.finrank_fin_fun] at hrn; omega

/-- **Krein–Milman generation of salient `FG` cones by extremal rays.** Every salient finitely
generated pointed cone $C$ over a linearly ordered field $K$ is the conic hull of finitely many
extremal ray generators of $C$. -/
theorem FG.eq_hull_extremalRayGens {C : PointedCone K V} (hfg : C.FG)
    (hC : (C : ConvexCone K V).Salient) :
    ∃ s : Finset V, (∀ v ∈ s, C.IsExtremalRayGen v) ∧ C = PointedCone.hull K (s : Set V) := by
  obtain ⟨s, hs, hgen⟩ := FG.exists_finset_hull_eq_isFaceOf hfg hC; exact ⟨s, hgen, hs.symm⟩

/-- If $\varphi \in V^*$ is strictly positive at some point of a salient `FG` cone $C$, then
$\varphi$ is strictly positive at some extremal ray generator of $C$. -/
theorem FG.exists_extremalRayGen_pos_of_exists_pos {C : PointedCone K V} (hfg : C.FG)
    (hC : (C : ConvexCone K V).Salient) {φ : Module.Dual K V} (hpos : ∃ x ∈ C, 0 < φ x) :
    ∃ v : V, C.IsExtremalRayGen v ∧ 0 < φ v := by
  obtain ⟨s, hgen, hC_eq⟩ := FG.eq_hull_extremalRayGens hfg hC; obtain ⟨x, hxC, hx_pos⟩ := hpos
  by_contra hno; push Not at hno
  have hle : ∀ y ∈ C, φ y ≤ 0 := fun y hy ↦ by
    rw [hC_eq] at hy
    induction hy using Submodule.span_induction with
    | mem v hv => exact hno v (hgen v hv) | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_nonpos ha hb
    | smul c _ _ ha =>
      rw [← Nonneg.coe_smul, map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos c.val_nonneg ha
  exact not_lt_of_ge (hle x hxC) hx_pos

/-! ### 3. Quotient cone modulo an extremal ray and Ewald's Lemma -/

private lemma finite_linearSpan_of_fg {C : PointedCone K V} (hfg : C.FG) :
    Module.Finite K C.linearSpan := Module.Finite.iff_fg.mpr (FG.linearSpan_fg hfg)

/-- Projecting a finitely generated cone modulo the line of a vector preserves finite generation. -/
theorem FG.fg_map_mkQ_ray {C : PointedCone K V} (hfg : C.FG) (v₀ : V) :
    (C.map (K ∙ v₀).mkQ).FG := hfg.map ((K ∙ v₀).mkQ.restrictScalars (Nonneg K))

/-- Projecting a salient finitely generated cone $C$ modulo the line $K \cdot v_0$ of an extremal
ray generator $v_0$ produces a salient quotient cone. -/
theorem FG.salient_map_mkQ_ray {C : PointedCone K V} (hfg : C.FG)
    {v₀ : V} (hv₀ : C.IsExtremalRayGen v₀) :
    ((C.map (K ∙ v₀).mkQ : PointedCone K (V ⧸ (K ∙ v₀))) :
      ConvexCone K (V ⧸ (K ∙ v₀))).Salient := by
  obtain ⟨f, hf_nn, hf_zero⟩ := hv₀.isFaceOf.exists_nonneg_linear_zero_iff hfg
  have hfv₀ : f v₀ = 0 := (hf_zero v₀ hv₀.mem).mpr (subset_hull (Set.mem_singleton v₀))
  rintro _ hy hy_ne hny
  obtain ⟨x₁, hx₁, rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := Submodule.mem_map.mp hny
  have hsum_ker : x₁ + x₂ ∈ LinearMap.ker (K ∙ v₀).mkQ := by
    rw [LinearMap.mem_ker, map_add]; change (K ∙ v₀).mkQ x₁ + (K ∙ v₀).mkQ x₂ = 0
    change (K ∙ v₀).mkQ x₂ = -(K ∙ v₀).mkQ x₁ at hx₂_eq; rw [hx₂_eq, add_neg_cancel]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.ker_mkQ (K ∙ v₀) ▸ hsum_ker)
  have hfx₁ : f x₁ = 0 := ((add_eq_zero_iff_of_nonneg (hf_nn x₁ hx₁) (hf_nn x₂ hx₂)).mp
    (by rw [← map_add, ← hc, map_smul, smul_eq_mul, hfv₀, mul_zero])).1
  exact hy_ne ((Submodule.Quotient.mk_eq_zero (K ∙ v₀)).mpr
    (hull_le_span K {v₀} ((hf_zero x₁ hx₁).mp hfx₁)))

/-- **Lifting extremal rays of the quotient cone.** Let $C$ be a salient finitely generated cone and
let $v_0$ generate an extremal ray $R_0 = K \cdot_+ v_0$. Every extremal ray $Q$ of the quotient
cone $C / (K \cdot v_0)$ equals the image of an extremal ray $R$ of $C$ adjacent to $R_0$. -/
theorem FG.exists_areAdjacentExtremalRays_map_eq {C : PointedCone K V} (hfg : C.FG)
    (hC : (C : ConvexCone K V).Salient) {v₀ : V} (hv₀ : C.IsExtremalRayGen v₀)
    {Q : PointedCone K (V ⧸ (K ∙ v₀))} (hQ : (C.map (K ∙ v₀).mkQ).IsExtremalRay Q) :
    ∃ R : PointedCone K V, C.AreAdjacentExtremalRays (K ∙₊ v₀) R ∧ R.map (K ∙ v₀).mkQ = Q := by
  let L : Submodule K V := K ∙ v₀; let q : V →ₗ[K] V ⧸ L := L.mkQ
  obtain ⟨u, rfl, hu⟩ := hQ
  let F : PointedCone K V := C ⊓ (K ∙₊ u).comap q
  have hF_face : F.IsFaceOf C :=
    (hu.isFaceOf.comap q).inf_of_le fun _ hx ↦ Submodule.mem_map_of_mem hx
  have hR₀_le_F : (K ∙₊ v₀) ≤ F := le_inf hv₀.isFaceOf.le fun x hx ↦ by
    change Submodule.Quotient.mk x ∈ K ∙₊ u
    rw [(Submodule.Quotient.mk_eq_zero L).mpr (hull_le_span K {v₀} hx)]; exact zero_mem _
  have hF_fg : F.FG := hF_face.fg hfg
  have hF_sal : (F : ConvexCone K V).Salient := hC.anti hF_face.le
  have hF_map : F.map q = K ∙₊ u := le_antisymm (by rintro _ ⟨_, ⟨_, hxq⟩, rfl⟩; exact hxq)
    fun y hy ↦ by
      obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.mp (hu.isFaceOf.le hy); exact ⟨x, ⟨hxC, hy⟩, rfl⟩
  have hL_le_Fspan : L ≤ F.linearSpan := (linearSpan_ray (R := K) v₀).symm.le.trans
    (linearSpan_mono hR₀_le_F)
  have _ : Module.Finite K F.linearSpan := finite_linearSpan_of_fg hF_fg
  let qF : F.linearSpan →ₗ[K] V ⧸ L := q.domRestrict F.linearSpan
  have hfin_F : Module.finrank K F.linearSpan = 2 := by
    have hrn := qF.finrank_range_add_finrank_ker
    have h1 : Module.finrank K (LinearMap.range qF) = 1 := by
      rw [LinearMap.range_domRestrict, ← linearSpan_map, hF_map, linearSpan_ray,
        finrank_span_singleton hu.ne_zero]
    have hker : (LinearMap.ker qF).map F.linearSpan.subtype = L := by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, qF,
        LinearMap.domRestrict_apply]
      exact ⟨fun ⟨⟨_, _⟩, hy0, h⟩ ↦ h ▸ (Submodule.Quotient.mk_eq_zero L).mp hy0,
        fun hxL ↦ ⟨⟨x, hL_le_Fspan hxL⟩, (Submodule.Quotient.mk_eq_zero L).mpr hxL, rfl⟩⟩
    have h2 : Module.finrank K (LinearMap.ker qF) = 1 := by
      rw [(Submodule.equivMapOfInjective F.linearSpan.subtype (Submodule.subtype_injective _)
        (LinearMap.ker qF)).finrank_eq, hker, finrank_span_singleton hv₀.ne_zero]
    omega
  obtain ⟨s, hs_gen, hF_hull⟩ := FG.eq_hull_extremalRayGens hF_fg hF_sal
  obtain ⟨v₁, hv₁s, hv₁_not_R₀⟩ : ∃ v₁ ∈ s, v₁ ∉ (K ∙₊ v₀) := by
    by_contra hall; push Not at hall
    have hF_le : F ≤ K ∙₊ v₀ := by rw [hF_hull]; exact Submodule.span_le.mpr fun v hv ↦ hall v hv
    obtain ⟨x, hxF, hx_eq⟩ := Submodule.mem_map.mp (hF_map.symm ▸ subset_hull (Set.mem_singleton u))
    exact hu.ne_zero
      (hx_eq ▸ (Submodule.Quotient.mk_eq_zero L).mpr (hull_le_span K {v₀} (hF_le hxF)))
  have hv₁_F := hs_gen v₁ hv₁s
  have hv₀_F : F.IsExtremalRayGen v₀ :=
    ⟨hv₀.ne_zero, (IsFaceOf.isFaceOf_iff_le hv₀.isFaceOf hF_face).mpr hR₀_le_F⟩
  have hR₀_ne_R : (K ∙₊ v₀) ≠ (K ∙₊ v₁) := fun h ↦ hv₁_not_R₀ (h ▸ subset_hull rfl)
  have hs_two : ∀ v ∈ s, (K ∙₊ v) = (K ∙₊ v₀) ∨ (K ∙₊ v) = (K ∙₊ v₁) := fun v hvs ↦ by
    by_contra hneither; push Not at hneither
    have hli := linearIndependent_three_extremalRayGens hF_sal hv₀_F hv₁_F (hs_gen v hvs)
      hR₀_ne_R (Ne.symm hneither.1) (Ne.symm hneither.2)
    let f_sub : Fin 3 → F.linearSpan := fun i ↦ ⟨![v₀, v₁, v] i, by
      fin_cases i <;> exact mem_linearSpan_of_mem (by
        first | exact hv₀_F.mem | exact hv₁_F.mem | exact (hs_gen v hvs).mem)⟩
    have hle3 : 3 ≤ Module.finrank K F.linearSpan := by
      simpa using (LinearIndependent.of_comp F.linearSpan.subtype hli :
        LinearIndependent K f_sub).fintype_card_le_finrank
    omega
  have hF_eq_sup : F = (K ∙₊ v₀) ⊔ (K ∙₊ v₁) := le_antisymm
    (hF_hull ▸ Submodule.span_le.mpr fun v hv ↦ (hs_two v hv).elim
      (fun h ↦ Submodule.mem_sup_left (h ▸ subset_hull rfl))
      (fun h ↦ Submodule.mem_sup_right (h ▸ subset_hull rfl)))
    (sup_le hR₀_le_F hv₁_F.isFaceOf.le)
  have hqv₁_ne : q v₁ ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L).mp h0)
    rcases le_total 0 c with hc0 | hc0
    · exact hv₁_not_R₀ (mem_hull_singleton.mpr ⟨c, hc0, hc⟩)
    · exact hC v₁ (hF_face.le hv₁_F.mem) hv₁_F.ne_zero
        (by rw [← hc, ← neg_smul]; exact C.smul_mem (neg_nonneg.mpr hc0) hv₀.mem)
  have hR_map : (K ∙₊ v₁).map q = K ∙₊ u := by
    have hqv₁_mem : q v₁ ∈ K ∙₊ u := by rw [← hF_map]; exact Submodule.mem_map_of_mem hv₁_F.mem
    obtain ⟨r, hr0, hru⟩ := mem_hull_singleton.mp hqv₁_mem
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h ↦ hqv₁_ne (by rw [← hru, ← h, zero_smul])
    rw [show (K ∙₊ v₁).map q = K ∙₊ (q v₁) by
      change Submodule.map (q : V →ₗ[Nonneg K] V ⧸ L) (Submodule.span (Nonneg K) {v₁}) = _
      rw [Submodule.map_span, Set.image_singleton]; rfl, ← hru, hull_singleton_smul_of_pos hr_pos]
  exact ⟨K ∙₊ v₁, ⟨hv₀.isExtremalRay, (hv₁_F.of_isFaceOf hF_face).isExtremalRay,
    hR₀_ne_R, hF_eq_sup ▸ hF_face⟩, hR_map⟩

/-- **Ewald's Lemma.** For any salient finitely generated pointed cone $C$ over a linearly ordered
field $K$ and any extremal ray $R_0$ of $C$, the linear span of $C$ is generated by $R_0$ together
with all extremal rays of $C$ adjacent to $R_0$. -/
theorem FG.linearSpan_eq_sup_adjacentExtremalRays {C R₀ : PointedCone K V} (hfg : C.FG)
    (hC : (C : ConvexCone K V).Salient) (hR₀ : C.IsExtremalRay R₀) :
    R₀.linearSpan ⊔
        (⨆ R ∈ {R : PointedCone K V | C.AreAdjacentExtremalRays R₀ R}, R.linearSpan) =
      C.linearSpan := by
  obtain ⟨v₀, rfl, hv₀⟩ := hR₀
  let L : Submodule K V := K ∙ v₀; let q : V →ₗ[K] V ⧸ L := L.mkQ
  let W : Submodule K V :=
    ⨆ R ∈ {R : PointedCone K V | C.AreAdjacentExtremalRays (K ∙₊ v₀) R}, R.linearSpan
  refine le_antisymm (sup_le (linearSpan_mono hv₀.isFaceOf.le)
    (iSup₂_le fun R hR ↦ linearSpan_mono hR.isExtremalRay_right.isFaceOf.le)) ?_
  obtain ⟨s', hs'_gen, hq_hull⟩ :=
    FG.eq_hull_extremalRayGens (FG.fg_map_mkQ_ray hfg v₀) (FG.salient_map_mkQ_ray hfg hv₀)
  have hmap_le : (C.map q).linearSpan ≤ ((K ∙₊ v₀).linearSpan ⊔ W).map q := by
    rw [hq_hull, linearSpan_hull, Submodule.span_le]; intro u hu
    obtain ⟨R, hR_adj, hR_map⟩ :=
      FG.exists_areAdjacentExtremalRays_map_eq hfg hC hv₀ (hs'_gen u hu).isExtremalRay
    obtain ⟨y, hyR, rfl⟩ := Submodule.mem_map.mp (hR_map.symm ▸ subset_hull (Set.mem_singleton u))
    exact ⟨y, Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem R (Submodule.mem_iSup_of_mem hR_adj (mem_linearSpan_of_mem hyR))),
      rfl⟩
  refine Submodule.span_le.mpr fun x hxC ↦ ?_
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    Submodule.mem_map.mp (hmap_le (mem_linearSpan_of_mem (Submodule.mem_map_of_mem hxC)))
  have hsub : x - y ∈ (K ∙₊ v₀).linearSpan ⊔ W := Submodule.mem_sup_left (by
    rw [linearSpan_ray]
    exact (Submodule.Quotient.mk_eq_zero L).mp
      (show q (x - y) = 0 by rw [map_sub, sub_eq_zero]; exact hy_eq.symm))
  rw [show x = y + (x - y) by abel]; exact Submodule.add_mem _ hy_mem hsub

/-- **Codimension-1 corollary of Ewald's Lemma.** For any salient finitely generated cone $C$ and
extremal ray $R_0$ of $C$, letting $W$ be the supremum of the linear spans of all extremal rays
adjacent to $R_0$, we have $\dim_K C^{\mathrm{lin}} \le \dim_K W + 1$. -/
theorem FG.finrank_linearSpan_le_sup_adjacentExtremalRays_add_one {C R₀ : PointedCone K V}
    (hfg : C.FG) (hC : (C : ConvexCone K V).Salient) (hR₀ : C.IsExtremalRay R₀) :
    Module.finrank K C.linearSpan ≤
      Module.finrank K
        (⨆ R ∈ {R : PointedCone K V | C.AreAdjacentExtremalRays R₀ R}, R.linearSpan :
          Submodule K V) + 1 := by
  let W : Submodule K V :=
    ⨆ R ∈ {R : PointedCone K V | C.AreAdjacentExtremalRays R₀ R}, R.linearSpan
  have _ : Module.Finite K C.linearSpan := finite_linearSpan_of_fg hfg
  have _ : Module.Finite K R₀.linearSpan := FiniteDimensional.of_injective
    (Submodule.inclusion (linearSpan_mono hR₀.isFaceOf.le)) (Submodule.inclusion_injective _)
  have _ : Module.Finite K W := FiniteDimensional.of_injective
    (Submodule.inclusion (iSup₂_le fun R hR ↦ linearSpan_mono hR.isExtremalRay_right.isFaceOf.le))
    (Submodule.inclusion_injective _)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq R₀.linearSpan W
  rw [FG.linearSpan_eq_sup_adjacentExtremalRays hfg hC hR₀] at hsup
  obtain ⟨v₀, rfl, hv₀⟩ := hR₀
  have h1 := finrank_linearSpan_ray_eq_one (R := K) hv₀.ne_zero
  change Module.finrank K C.linearSpan ≤ Module.finrank K W + 1; omega

/-! ### 4. Irredundant H-representations, facet separation, and Casagrande's theorem -/

private lemma exists_pos_smul_add_nonneg {W : Type*} [AddCommGroup W] [Module K W]
    (S : Finset (Module.Dual K W)) {z : W} (hz : ∀ g ∈ S, 0 < g z) (u : W) :
    ∃ t : K, 0 < t ∧ ∀ g ∈ S, 0 ≤ g (t • z + u) := by
  let f : Module.Dual K W → K := fun g ↦ max 0 (-g u / g z)
  have hnn : ∀ g ∈ S, 0 ≤ f g := fun _ _ ↦ le_max_left 0 _
  refine ⟨1 + ∑ g ∈ S, f g, by linarith [Finset.sum_nonneg hnn], fun g hg ↦ ?_⟩
  have hle : -g u / g z ≤ ∑ g' ∈ S, f g' := (le_max_right 0 _).trans (Finset.single_le_sum hnn hg)
  have hmul : -g u ≤ (1 + ∑ g' ∈ S, f g') * g z := (div_le_iff₀ (hz g hg)).mp (by linarith)
  simp only [map_add, map_smul, smul_eq_mul]; linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma finrank_ker_add_one_of_ne_zero {W : Type*} [AddCommGroup W] [Module K W]
    [Module.Finite K W] {f : Module.Dual K W} (hf : f ≠ 0) :
    Module.finrank K (LinearMap.ker f) + 1 = Module.finrank K W := by
  obtain ⟨u, hu⟩ : ∃ u : W, f u ≠ 0 := by by_contra h; push Not at h; exact hf (LinearMap.ext h)
  have hrange : LinearMap.range f = ⊤ :=
    eq_top_iff.mpr fun r _ ↦ ⟨(r / f u) • u, by simp [div_mul_cancel₀ r hu]⟩
  have hrn := f.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_self] at hrn; omega

private lemma exists_irredundant_facets_of_linearSpan_eq_top {W : Type*} [AddCommGroup W]
    [Module K W] [Module.Finite K W] {C : PointedCone K W} (hfg : C.FG)
    (hspan : C.linearSpan = ⊤) :
    ∃ S : Finset (Module.Dual K W),
      C = PointedCone.dual (LinearMap.id : Module.Dual K W →ₗ[K] Module.Dual K W) (S : Set _) ∧
      (∀ f ∈ S, f ≠ 0 ∧ C.IsFacetOf (C ⊓ PointedCone.ofSubmodule (LinearMap.ker f)) ∧
        (C ⊓ PointedCone.ofSubmodule (LinearMap.ker f)).linearSpan = LinearMap.ker f) ∧
      (∀ f : Module.Dual K W, (∀ x ∈ C, 0 ≤ f x) →
        f ∈ PointedCone.hull K (S : Set (Module.Dual K W))) := by
  classical
  let p : Module.Dual K W →ₗ[K] Module.Dual K W := LinearMap.id
  have hex : ∃ n, ∃ S : Finset (Module.Dual K W),
      S.card = n ∧ C = PointedCone.dual p (S : Set _) := by
    obtain ⟨S, hS⟩ := (PointedCone.fg_iff_dualFG (C := C)).mp hfg; exact ⟨S.card, S, rfl, hS.symm⟩
  obtain ⟨S, hSn, hCS⟩ := Nat.find_spec hex
  have hS_min : ∀ T : Finset (Module.Dual K W), T.card < S.card → C ≠ PointedCone.dual p T :=
    fun T hc hEq ↦ Nat.find_min hex (hSn ▸ hc) ⟨T, rfl, hEq⟩
  have hbipolar : ∀ f : Module.Dual K W, (∀ x ∈ C, 0 ≤ f x) →
      f ∈ PointedCone.hull K (S : Set (Module.Dual K W)) := fun f hf_nn ↦ by
    by_contra hf_not
    obtain ⟨Ψ, hΨ_nn, hΨ_neg⟩ :=
      (Submodule.fg_span S.finite_toSet).exists_cone_dual_nonneg_and_lt_zero hf_not
    let x : W := (Module.evalEquiv K W).symm Ψ
    have hxC : x ∈ C := hCS.symm ▸ fun g hg ↦ by simpa [x, p] using hΨ_nn g (subset_hull hg)
    have hΨf : Ψ f = f x := by simp [x]
    linarith [hf_nn x hxC]
  obtain ⟨G, hG⟩ := hfg; let x₀ : W := ∑ v ∈ G, v
  have hx₀C : x₀ ∈ C := C.sum_mem fun v hv ↦ hG ▸ subset_hull hv
  have hx₀_pos : ∀ f : Module.Dual K W, (∀ x ∈ C, 0 ≤ f x) → f ≠ 0 → 0 < f x₀ :=
    fun f hf_nn hf_ne ↦ by
      obtain ⟨v, hvG, hfv⟩ : ∃ v ∈ G, 0 < f v := by
        by_contra hall; push Not at hall; apply hf_ne; ext w
        have hw : w ∈ Submodule.span K (G : Set W) := by
          rw [← linearSpan_hull, show hull K (G : Set W) = C from hG, hspan]; trivial
        induction hw using Submodule.span_induction with
        | mem v hv => exact le_antisymm (hall v hv) (hf_nn v (hG ▸ subset_hull hv))
        | zero => simp | add _ _ _ _ ha hb => simp [ha, hb] | smul _ _ _ ha => simp [ha]
      rw [map_sum]; exact lt_of_lt_of_le hfv
        (Finset.single_le_sum (fun u hu ↦ hf_nn u (hG ▸ subset_hull hu)) hvG)
  have hS_nn : ∀ f ∈ S, ∀ x ∈ C, 0 ≤ f x := fun f hf x hx ↦ (hCS ▸ hx) hf
  have hS_ne_zero : ∀ f ∈ S, f ≠ 0 := fun f hf h0 ↦
    hS_min (S.erase f) (Finset.card_erase_lt_of_mem hf) <| by
      rw [hCS]; ext x; simp only [PointedCone.mem_dual, Finset.mem_coe, Finset.mem_erase, p,
        LinearMap.id_apply]
      exact ⟨fun h _ hg ↦ h hg.2, fun h g hg ↦
        (eq_or_ne g f).elim (fun hgf ↦ by subst hgf; simp [h0]) fun hne ↦ h ⟨hne, hg⟩⟩
  refine ⟨S, hCS, fun f hf ↦ ?_, hbipolar⟩
  have hf_ne : f ≠ 0 := hS_ne_zero f hf
  obtain ⟨y, hfy, hgy⟩ : ∃ y : W, f y < 0 ∧ ∀ g ∈ S, g ≠ f → 0 ≤ g y := by
    have hnot : ¬ PointedCone.dual p ((S.erase f : Finset (Module.Dual K W)) : Set _) ≤ C :=
      fun h ↦ hS_min (S.erase f) (Finset.card_erase_lt_of_mem hf)
        (le_antisymm (hCS ▸ PointedCone.dual_anti (Finset.coe_subset.mpr (Finset.erase_subset f S)))
          h)
    obtain ⟨y, hy_er, hy_not⟩ := not_le_iff_exists_mem_notMem.mp hnot
    have hgy : ∀ g ∈ S, g ≠ f → 0 ≤ g y := fun g hg hne ↦
      hy_er (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, hg⟩))
    refine ⟨y, ?_, hgy⟩; by_contra hge; push Not at hge
    exact hy_not (hCS.symm ▸ fun g hg ↦ (eq_or_ne g f).elim (fun hgf ↦ hgf ▸ hge) (hgy g hg))
  have hfx₀ : 0 < f x₀ := hx₀_pos f (hS_nn f hf) hf_ne
  let z : W := (-f y) • x₀ + (f x₀) • y
  have hfz : f z = 0 := by simp only [z, map_add, map_smul, smul_eq_mul]; ring
  have hgz : ∀ g ∈ S, g ≠ f → 0 < g z := fun g hg hne ↦ by
    simp only [z, map_add, map_smul, smul_eq_mul]
    linarith [mul_pos (neg_pos.mpr hfy) (hx₀_pos g (hS_nn g hg) (hS_ne_zero g hg)),
      mul_nonneg hfx₀.le (hgy g hg hne)]
  have hzC : z ∈ C := hCS.symm ▸ fun g hg ↦
    (eq_or_ne g f).elim (fun hgf ↦ hgf ▸ hfz.ge) fun hne ↦ (hgz g hg hne).le
  let τ : PointedCone K W := C ⊓ PointedCone.ofSubmodule (LinearMap.ker f)
  have hzτ : z ∈ τ := ⟨hzC, hfz⟩
  refine ⟨hf_ne, ⟨PointedCone.isFaceOf_inf_ker (hS_nn f hf), fun hEq ↦ hfx₀.ne'
    (LinearMap.mem_ker.mp (show x₀ ∈ τ by rw [show τ = C from hEq]; exact hx₀C).2),
    fun F hF hτF ↦ if hFτ : F = τ then Or.inl hFτ else Or.inr <| le_antisymm hF.le fun v hvC ↦ by
      obtain ⟨w, hwF, hw_notτ⟩ :=
        not_le_iff_exists_mem_notMem.mp fun h ↦ hFτ (le_antisymm h hτF)
      have hfw_pos : 0 < f w :=
        lt_of_le_of_ne (hS_nn f hf w (hF.le hwF)) fun h0 ↦ hw_notτ ⟨hF.le hwF, h0.symm⟩
      have hgqpt : ∀ g ∈ S, 0 < g (z + w) := fun g hg ↦ by
        rw [map_add]
        exact (eq_or_ne g f).elim (fun hgf ↦ by subst hgf; rw [hfz, zero_add]; exact hfw_pos)
          fun hne ↦ add_pos_of_pos_of_nonneg (hgz g hg hne) (hS_nn g hg w (hF.le hwF))
      obtain ⟨t, ht_pos, ht_nn⟩ := exists_pos_smul_add_nonneg S hgqpt (-v)
      exact hF.mem_of_add_mem_left hvC (by rw [hCS]; exact fun g hg ↦ ht_nn g hg) (by
        rw [show v + (t • (z + w) + -v) = t • (z + w) by abel]
        exact F.smul_mem ht_pos.le (F.add_mem (hτF hzτ) hwF))⟩, ?_⟩
  refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.2) fun u hu ↦ ?_
  obtain ⟨t, _, ht_nn⟩ := exists_pos_smul_add_nonneg (S.erase f)
    (fun g hg ↦ hgz g (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg)) u
  have htz_mem : t • z + u ∈ τ := ⟨by
    change t • z + u ∈ C; rw [hCS]; intro g hg
    exact (eq_or_ne g f).elim (fun hgf ↦ by subst hgf; simp [p, hfz, LinearMap.mem_ker.mp hu])
      (fun hne ↦ ht_nn g (Finset.mem_erase.mpr ⟨hne, hg⟩)),
    by simp [LinearMap.mem_ker.mp hu, hfz]⟩
  rw [show u = (t • z + u) - t • z by abel]
  exact Submodule.sub_mem _ (mem_linearSpan_of_mem htz_mem)
    (Submodule.smul_mem _ t (mem_linearSpan_of_mem hzτ))

private lemma map_comap_subtype {C F : PointedCone K V} (hFC : F ≤ C) :
    (F.comap C.linearSpan.subtype).map C.linearSpan.subtype = F := by
  ext x; simp only [PointedCone.map, Submodule.mem_map]
  exact ⟨fun ⟨⟨_, _⟩, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, mem_linearSpan_of_mem (hFC hx)⟩, hx, rfl⟩⟩

private lemma comap_subtype_fg_and_span {C : PointedCone K V} (hfg : C.FG) :
    (C.comap C.linearSpan.subtype).FG ∧ (C.comap C.linearSpan.subtype).linearSpan = ⊤ := by
  classical
  have hinj := Submodule.subtype_injective C.linearSpan; have hmap := map_comap_subtype (le_refl C)
  obtain ⟨s, hs⟩ := hfg
  let sW : Finset C.linearSpan :=
    s.attach.image fun v ↦ ⟨v.val, mem_linearSpan_of_mem (hs ▸ subset_hull v.property)⟩
  refine ⟨⟨sW, Submodule.map_injective_of_injective
      (f := (C.linearSpan.subtype : C.linearSpan →ₗ[Nonneg K] V)) hinj ?_⟩, eq_top_iff.mpr fun x _ ↦
    let ⟨y, hy, hyx⟩ := Submodule.mem_map.mp
      (show C.linearSpan.subtype x ∈ (C.comap C.linearSpan.subtype).linearSpan.map
          C.linearSpan.subtype by rw [← linearSpan_map, hmap]; exact x.property)
    (hinj hyx) ▸ hy⟩
  change (hull K (sW : Set C.linearSpan)).map C.linearSpan.subtype =
    (C.comap C.linearSpan.subtype).map C.linearSpan.subtype
  rw [hmap, PointedCone.map, Submodule.map_span]
  have himg : (C.linearSpan.subtype : C.linearSpan →ₗ[Nonneg K] V) ''
      (sW : Set C.linearSpan) = (s : Set V) := by
    ext y; refine ⟨fun ⟨_, hx, h⟩ ↦ let ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        h ▸ hv ▸ v.property,
      fun hy ↦ ⟨⟨y, mem_linearSpan_of_mem (hs ▸ subset_hull hy)⟩,
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩⟩
  rw [himg, hs]

private lemma isFacetOf_map_subtype {C : PointedCone K V} {Ff : PointedCone K C.linearSpan}
    (hFf : (C.comap C.linearSpan.subtype).IsFacetOf Ff) :
    C.IsFacetOf (Ff.map C.linearSpan.subtype) := by
  have hmap := map_comap_subtype (le_refl C); have hinj := Submodule.subtype_injective C.linearSpan
  refine ⟨by have := hFf.isFaceOf.map C.linearSpan.subtype hinj; rwa [hmap] at this,
    fun hEq ↦ hFf.ne (Submodule.map_injective_of_injective
      (f := (C.linearSpan.subtype : C.linearSpan →ₗ[Nonneg K] V)) hinj (hEq.trans hmap.symm)),
    fun F hF hle ↦ ?_⟩
  have hF_map := map_comap_subtype hF.le
  have hFW_face : (F.comap C.linearSpan.subtype).IsFaceOf (C.comap C.linearSpan.subtype) :=
    (isFaceOf_map_iff hinj).mp (by rw [hF_map, hmap]; exact hF)
  exact (hFf.eq_or_eq_of_le hFW_face fun x hx ↦ hle ⟨x, hx, rfl⟩).imp
    (fun h ↦ by rw [← hF_map, h]) (fun h ↦ by rw [← hF_map, h, hmap])

private lemma exists_irredundant_facet_sep {C F : PointedCone K V} (hfg : C.FG)
    (hF : F.IsFaceOf C) {v : V} (hvC : v ∈ C) (hvF : v ∉ F) :
    ∃ f : Module.Dual K C.linearSpan, f ≠ 0 ∧
      let τ := (C.comap C.linearSpan.subtype ⊓ PointedCone.ofSubmodule (LinearMap.ker f)).map
        C.linearSpan.subtype
      C.IsFacetOf τ ∧ τ.linearSpan = (LinearMap.ker f).map C.linearSpan.subtype ∧
        F ≤ τ ∧ v ∉ τ := by
  have _ : Module.Finite K C.linearSpan := finite_linearSpan_of_fg hfg
  have hmap := map_comap_subtype (le_refl C); have hF_map := map_comap_subtype hF.le
  have hinj := Submodule.subtype_injective C.linearSpan
  obtain ⟨hCW_fg, hCW_span⟩ := comap_subtype_fg_and_span hfg
  obtain ⟨S, hCS, hS_fac, hS_bip⟩ := exists_irredundant_facets_of_linearSpan_eq_top hCW_fg hCW_span
  have hFW_face : (F.comap C.linearSpan.subtype).IsFaceOf (C.comap C.linearSpan.subtype) :=
    (isFaceOf_map_iff hinj).mp (by rw [hF_map, hmap]; exact hF)
  let x₁ : C.linearSpan := ⟨v, mem_linearSpan_of_mem hvC⟩
  have hx₁_CW : x₁ ∈ C.comap C.linearSpan.subtype := hvC
  obtain ⟨h, hh_nn, hh_zero⟩ := hFW_face.exists_nonneg_linear_zero_iff hCW_fg
  have hhx₁_pos : 0 < h x₁ :=
    lt_of_le_of_ne (hh_nn x₁ hx₁_CW) (fun h0 ↦ hvF ((hh_zero x₁ hx₁_CW).mp h0.symm))
  obtain ⟨c, hc_supp, hc_nn, hc_sum⟩ := mem_hull_set.mp (hS_bip h hh_nn)
  have hsum_eval (z : C.linearSpan) : h z = ∑ g ∈ S, c g * g z := by
    have hev := congrArg (fun φ : Module.Dual K _ ↦ φ z) hc_sum.symm
    rw [Finsupp.sum_of_support_subset c hc_supp (fun m r ↦ r • m) (fun _ _ ↦ zero_smul K _)] at hev
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hev
  obtain ⟨f, hfS, hpos_term⟩ : ∃ f ∈ S, 0 < c f * f x₁ := by
    by_contra hall; push Not at hall; linarith [Finset.sum_nonpos hall, hsum_eval x₁]
  have hcf_pos : 0 < c f := lt_of_le_of_ne (hc_nn f) fun h0 ↦ by simp [← h0] at hpos_term
  have hfx₁_pos : 0 < f x₁ :=
    lt_of_le_of_ne ((hCS ▸ hx₁_CW) hfS) fun h0 ↦ by simp [← h0] at hpos_term
  obtain ⟨hf_ne, hFf_fac, hFf_span⟩ := hS_fac f hfS
  refine ⟨f, hf_ne, isFacetOf_map_subtype hFf_fac, by rw [linearSpan_map, hFf_span], ?_, ?_⟩
  · rw [← hF_map]; refine Submodule.map_mono fun x hxFW ↦ ⟨hFW_face.le hxFW, ?_⟩
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun g hg ↦
      mul_nonneg (hc_nn g) ((hCS ▸ hFW_face.le hxFW) hg)).mp
        ((hsum_eval x).symm.trans ((hh_zero x (hFW_face.le hxFW)).mpr hxFW)) f hfS
    exact (mul_eq_zero.mp hzero).resolve_left hcf_pos.ne'
  · rintro ⟨y, hyFf, hy_eq⟩; exact hfx₁_pos.ne' ((hinj hy_eq : y = x₁) ▸ hyFf.2)

/-- **Facet codimension-1 theorem.** For any finitely generated pointed cone $C$ over a linearly
ordered field $K$, every facet $\tau$ of $C$ has linear span of codimension $1$ in
$C^{\mathrm{lin}}$: $\dim_K \tau^{\mathrm{lin}} + 1 = \dim_K C^{\mathrm{lin}}$. -/
theorem IsFacetOf.finrank_linearSpan_add_one_eq {C τ : PointedCone K V} (hfg : C.FG)
    (hτ : C.IsFacetOf τ) :
    Module.finrank K τ.linearSpan + 1 = Module.finrank K C.linearSpan := by
  have _ : Module.Finite K C.linearSpan := finite_linearSpan_of_fg hfg
  obtain ⟨v, hvC, hvτ⟩ :=
    not_le_iff_exists_mem_notMem.mp fun h ↦ hτ.ne (le_antisymm hτ.isFaceOf.le h)
  obtain ⟨f, hf_ne, hFf_fac, hFf_span, hτ_le, _⟩ :=
    exists_irredundant_facet_sep hfg hτ.isFaceOf hvC hvτ
  have hτ_eq := (hτ.eq_or_eq_of_le hFf_fac.isFaceOf hτ_le).resolve_right hFf_fac.ne
  rw [← hτ_eq, hFf_span, ← (Submodule.equivMapOfInjective C.linearSpan.subtype
    (Submodule.subtype_injective _) (LinearMap.ker f)).finrank_eq]
  exact finrank_ker_add_one_of_ne_zero hf_ne

/-- **Linear span of a facet equals the kernel of any exposing functional.** For any finitely
generated pointed cone $C$, facet $\tau$ of $C$, and supporting functional $\psi \in V^*$ cutting
out $\tau$, we have $\tau^{\mathrm{lin}} = C^{\mathrm{lin}} \sqcap \ker \psi$. -/
theorem IsFacetOf.linearSpan_eq_inf_ker {C τ : PointedCone K V} (hfg : C.FG)
    (hτ : C.IsFacetOf τ) {ψ : Module.Dual K V} (hψ : C.IsSupportingFunctional ψ τ) :
    τ.linearSpan = C.linearSpan ⊓ LinearMap.ker ψ := by
  have _ : Module.Finite K C.linearSpan := finite_linearSpan_of_fg hfg
  have hle : τ.linearSpan ≤ C.linearSpan ⊓ LinearMap.ker ψ := Submodule.span_le.mpr fun x hx ↦
    ⟨mem_linearSpan_of_mem (hτ.isFaceOf.le hx), (hψ.mem_face_iff (hτ.isFaceOf.le hx)).mp hx⟩
  have hlt : C.linearSpan ⊓ LinearMap.ker ψ < C.linearSpan :=
    lt_of_le_of_ne inf_le_left fun hEq ↦ hτ.ne (le_antisymm hτ.isFaceOf.le fun x hxC ↦
      (hψ.mem_face_iff hxC).mpr (hEq.symm ▸ mem_linearSpan_of_mem hxC).2)
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_τ := hτ.finrank_linearSpan_add_one_eq hfg
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

/-- **Facet separation of distinct extremal rays.** For any finitely generated pointed cone $C$ over
a linearly ordered field $K$ and any two distinct extremal rays $R \ne R_1$ of $C$, there exists a
facet $\tau$ of $C$ such that $R \le \tau$ and $\neg (R_1 \le \tau)$. -/
theorem FG.exists_isFacetOf_le_not_le {C R R₁ : PointedCone K V} (hfg : C.FG)
    (hR : C.IsExtremalRay R) (hR₁ : C.IsExtremalRay R₁) (hne : R ≠ R₁) :
    ∃ τ : PointedCone K V, C.IsFacetOf τ ∧ R ≤ τ ∧ ¬ R₁ ≤ τ := by
  obtain ⟨v₁, rfl, hv₁⟩ := hR₁
  have hv₁_not_R : v₁ ∉ R := fun hmem ↦ by
    obtain ⟨v, rfl, _⟩ := hR; exact not_mem_ray_of_ne hv₁ hne.symm hmem
  obtain ⟨_, _, hfac, _, hR_le, hv₁_not⟩ :=
    exists_irredundant_facet_sep hfg hR.isFaceOf hv₁.mem hv₁_not_R
  exact ⟨_, hfac, hR_le, fun hle ↦ hv₁_not (hle (subset_hull (Set.mem_singleton v₁)))⟩

/-- **Casagrande's Two-Positive-Rays Cone Theorem.** For a salient `FG` cone $C$, extremal ray
$R_1 = K \cdot_+ v_1$, and $\varphi_1 \in V^*$ with $\varphi_1(v_1) < 0$, $\varphi_1 \ge 0$ on all
other extremal rays, $\varphi_1(x) > 0$ for some $x \in C$, and $\varphi_1 = 0$ on every ray
adjacent to $R_1$: if every extremal ray $R_2 \ne R_1$ with $\varphi_1 > 0$ admits $\varphi_2 \in
V^*$ vanishing on all rays adjacent to $R_2$ and non-proportional to $\varphi_1$ on
$C^{\mathrm{lin}}$, then $\varphi_1$ is positive on at least two distinct extremal rays. -/
theorem FG.exists_two_pos_extremalRayGens {C : PointedCone K V} (hfg : C.FG)
    (hC : (C : ConvexCone K V).Salient) {v₁ : V} (hv₁ : C.IsExtremalRayGen v₁)
    {φ₁ : Module.Dual K V} (hφ₁_neg : φ₁ v₁ < 0)
    (hφ₁_nonneg : ∀ v, C.IsExtremalRayGen v → (K ∙₊ v) ≠ (K ∙₊ v₁) → 0 ≤ φ₁ v)
    (hφ₁_pos : ∃ x ∈ C, 0 < φ₁ x)
    (hφ₁_adj : ∀ R, C.AreAdjacentExtremalRays (K ∙₊ v₁) R → ∀ x ∈ R, φ₁ x = 0)
    (hφ₂ : ∀ R₂, C.IsExtremalRay R₂ → R₂ ≠ (K ∙₊ v₁) → (∃ v ∈ R₂, 0 < φ₁ v) →
      ∃ φ₂ : Module.Dual K V,
        (∀ R, C.AreAdjacentExtremalRays R₂ R → ∀ x ∈ R, φ₂ x = 0) ∧
        ¬ ∃ c : K, ∀ x ∈ C.linearSpan, φ₂ x = c * φ₁ x) :
    ∃ v₂ v₃ : V, C.IsExtremalRayGen v₂ ∧ C.IsExtremalRayGen v₃ ∧
      (K ∙₊ v₂) ≠ (K ∙₊ v₃) ∧ 0 < φ₁ v₂ ∧ 0 < φ₁ v₃ := by
  obtain ⟨v₂, hv₂, hφ₁_v₂⟩ := FG.exists_extremalRayGen_pos_of_exists_pos hfg hC hφ₁_pos
  by_contra hno; push Not at hno
  have hR₂_ne_R₁ : (K ∙₊ v₂) ≠ (K ∙₊ v₁) := fun hEq ↦ by
    obtain ⟨r, hr0, hr_eq⟩ := mem_hull_singleton.mp (hEq ▸ subset_hull (Set.mem_singleton v₂))
    rw [← hr_eq, map_smul, smul_eq_mul] at hφ₁_v₂
    linarith [mul_nonpos_of_nonneg_of_nonpos hr0 hφ₁_neg.le]
  obtain ⟨φ₂, hφ₂_adj, hφ₂_not_prop⟩ :=
    hφ₂ (K ∙₊ v₂) hv₂.isExtremalRay hR₂_ne_R₁ ⟨v₂, subset_hull (Set.mem_singleton v₂), hφ₁_v₂⟩
  have _ : Module.Finite K C.linearSpan := finite_linearSpan_of_fg hfg
  let W₂ : Submodule K V :=
    ⨆ R ∈ {R : PointedCone K V | C.AreAdjacentExtremalRays (K ∙₊ v₂) R}, R.linearSpan
  have hW₂_le_C : W₂ ≤ C.linearSpan :=
    iSup₂_le fun R hR ↦ linearSpan_mono hR.isExtremalRay_right.isFaceOf.le
  have hW₂_le_ker₂ : W₂ ≤ C.linearSpan ⊓ LinearMap.ker φ₂ :=
    le_inf hW₂_le_C (iSup₂_le fun R hR ↦ Submodule.span_le.mpr fun x hx ↦ hφ₂_adj R hR x hx)
  have hker₁_lt : C.linearSpan ⊓ LinearMap.ker φ₁ < C.linearSpan := lt_of_le_of_ne inf_le_left
    fun hEq ↦ hφ₁_neg.ne (LinearMap.mem_ker.mp (hEq.symm ▸ mem_linearSpan_of_mem hv₁.mem).2)
  have hker₂_lt : C.linearSpan ⊓ LinearMap.ker φ₂ < C.linearSpan := lt_of_le_of_ne inf_le_left
    fun hEq ↦ hφ₂_not_prop ⟨0, fun x hx ↦ by simp [LinearMap.mem_ker.mp (hEq.symm ▸ hx).2]⟩
  have hfin_W₂ : Module.finrank K C.linearSpan ≤ Module.finrank K W₂ + 1 :=
    FG.finrank_linearSpan_le_sup_adjacentExtremalRays_add_one hfg hC hv₂.isExtremalRay
  have hW₂_not_le_ker₁ : ¬ W₂ ≤ LinearMap.ker φ₁ := fun hle ↦ by
    have hlt₁ := Submodule.finrank_lt_finrank_of_lt hker₁_lt
    have hlt₂ := Submodule.finrank_lt_finrank_of_lt hker₂_lt
    have hker_eq : C.linearSpan ⊓ LinearMap.ker φ₁ = C.linearSpan ⊓ LinearMap.ker φ₂ :=
      (Submodule.eq_of_le_of_finrank_le (le_inf hW₂_le_C hle) (by omega)).symm.trans
        (Submodule.eq_of_le_of_finrank_le hW₂_le_ker₂ (by omega))
    refine hφ₂_not_prop ⟨φ₂ v₁ / φ₁ v₁, fun x hx ↦ ?_⟩
    have hy_ker₁ : x - (φ₁ x / φ₁ v₁) • v₁ ∈ C.linearSpan ⊓ LinearMap.ker φ₁ :=
      ⟨Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (mem_linearSpan_of_mem hv₁.mem)),
        by simp [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφ₁_neg.ne]⟩
    have hy_ker₂ : φ₂ (x - (φ₁ x / φ₁ v₁) • v₁) = 0 := (hker_eq ▸ hy_ker₁).2
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hy_ker₂
    rw [hy_ker₂, div_mul_eq_mul_div, mul_comm (φ₁ x), ← div_mul_eq_mul_div]
  obtain ⟨R, hR_adj, hR_not_ker⟩ :
      ∃ R, C.AreAdjacentExtremalRays (K ∙₊ v₂) R ∧ ¬ R.linearSpan ≤ LinearMap.ker φ₁ := by
    by_contra hall; push Not at hall; exact hW₂_not_le_ker₁ (iSup₂_le fun R hR ↦ hall R hR)
  obtain ⟨w, rfl, hw⟩ := hR_adj.isExtremalRay_right
  have hφ₁_w_ne : φ₁ w ≠ 0 := fun h0 ↦
    hR_not_ker (by rw [linearSpan_ray, Submodule.span_singleton_le_iff_mem]; exact h0)
  have hR_eq_R₁ : (K ∙₊ w) = (K ∙₊ v₁) := by
    by_contra hne₁
    linarith [hno v₂ w hv₂ hw hR_adj.ne hφ₁_v₂, lt_of_le_of_ne (hφ₁_nonneg w hw hne₁) hφ₁_w_ne.symm]
  linarith [hφ₁_adj (K ∙₊ v₂) (hR_eq_R₁ ▸ hR_adj).symm v₂ (subset_hull (Set.mem_singleton v₂))]

end FieldCones

/-! ### 5. Concrete witnesses and sharpness counterexamples on `Fin 3 → ℝ` -/

section ConcreteWitnesses

/-- The standard nonnegative orthant in `Fin 3 → ℝ` (positive `[Nontrivial]` witness). -/
def finThreeOrthantCone : PointedCone ℝ (Fin 3 → ℝ) := PointedCone.positive ℝ (Fin 3 → ℝ)

/-- Definitional unfolding of `finThreeOrthantCone`. -/
theorem finThreeOrthantCone_def : finThreeOrthantCone = PointedCone.positive ℝ (Fin 3 → ℝ) := rfl

/-- Membership characterization of `finThreeOrthantCone`. -/
@[simp, grind =] theorem mem_finThreeOrthantCone_iff {x : Fin 3 → ℝ} :
    x ∈ finThreeOrthantCone ↔ ∀ i : Fin 3, 0 ≤ x i := Iff.rfl

private lemma finThreeOrthantCone_eq_hull :
    finThreeOrthantCone = hull ℝ (Set.range fun i : Fin 3 ↦ Pi.single i (1 : ℝ)) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun _ ⟨i, hi⟩ j ↦ by
    subst hi; by_cases h : j = i <;> simp [h])
  rw [← Finset.univ_sum_single x]; refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hsmul := PointedCone.smul_mem _ (hx i)
    (subset_hull (s := Set.range fun j : Fin 3 ↦ Pi.single j (1 : ℝ)) ⟨i, rfl⟩)
  rwa [show x i • Pi.single i (1 : ℝ) = Pi.single i (x i) by
    ext j; by_cases h : j = i <;> simp [h]] at hsmul

/-- `finThreeOrthantCone` is finitely generated by the three standard basis vectors. -/
theorem fg_finThreeOrthantCone : finThreeOrthantCone.FG :=
  finThreeOrthantCone_eq_hull ▸ Submodule.fg_span (Set.finite_range _)

/-- `finThreeOrthantCone` is salient. -/
theorem salient_finThreeOrthantCone :
    (finThreeOrthantCone : ConvexCone ℝ (Fin 3 → ℝ)).Salient := fun x hx hne hnx ↦ hne <| by
  ext i; have h1 : 0 ≤ x i := hx i; have h2 : 0 ≤ -x i := hnx i; change x i = 0; linarith

/-- Each standard basis vector `Pi.single i 1` is an extremal ray generator of the orthant. -/
theorem isExtremalRayGen_finThreeOrthantCone (i : Fin 3) :
    finThreeOrthantCone.IsExtremalRayGen (Pi.single i (1 : ℝ)) := by
  have hne : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h i
  have hmem : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ∈ finThreeOrthantCone := fun j ↦ by
    by_cases h : j = i <;> simp [h]
  rw [isExtremalRayGen_iff_forall_add_mem hmem hne]; intro x y hx hy hxy
  obtain ⟨r, _, hr_eq⟩ := mem_hull_singleton.mp hxy
  have hcoord : ∀ j : Fin 3, j ≠ i → x j = 0 ∧ y j = 0 := fun j hj ↦ by
    have hsum : x j + y j = 0 := by simpa [hj] using (congrFun hr_eq j).symm
    have hxj : 0 ≤ x j := hx j; have hyj : 0 ≤ y j := hy j; exact ⟨by linarith, by linarith⟩
  refine ⟨mem_hull_singleton.mpr ⟨x i, hx i, ?_⟩, mem_hull_singleton.mpr ⟨y i, hy i, ?_⟩⟩
  · ext j; by_cases h : j = i <;> simp [h, fun h' ↦ (hcoord j h').1]
  · ext j; by_cases h : j = i <;> simp [h, fun h' ↦ (hcoord j h').2]

private lemma finThreeOrthantCone_ray_ne {i j : Fin 3} (hij : i ≠ j) :
    (ℝ ∙₊ (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) ≠ (ℝ ∙₊ (Pi.single j (1 : ℝ) : Fin 3 → ℝ)) := by
  intro hEq; obtain ⟨r, _, hr⟩ := mem_hull_singleton.mp (hEq ▸ subset_hull (Set.mem_singleton _))
  simpa [hij] using congrFun hr i

private lemma finThreeOrthantCone_sup_01_eq_inf_ker :
    finThreeOrthantCone ⊓ PointedCone.ofSubmodule (LinearMap.ker (LinearMap.proj (2 : Fin 3) :
      (Fin 3 → ℝ) →ₗ[ℝ] ℝ)) =
      (ℝ ∙₊ (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)) ⊔ (ℝ ∙₊ (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) := by
  have hface := PointedCone.isFaceOf_inf_ker (C := finThreeOrthantCone)
    (φ := (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)) fun x hx ↦ hx 2
  refine le_antisymm ?_ (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ⟨(isExtremalRayGen_finThreeOrthantCone 0).mem, by simp⟩))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ⟨(isExtremalRayGen_finThreeOrthantCone 1).mem, by simp⟩)))
  rw [hface.eq_hull_inter_of_eq_hull finThreeOrthantCone_eq_hull]
  refine Submodule.span_le.mpr fun _ ⟨⟨j, hj⟩, _, hj2⟩ ↦ by
    subst hj; match j with
    | 0 => exact Submodule.mem_sup_left (subset_hull rfl)
    | 1 => exact Submodule.mem_sup_right (subset_hull rfl) | 2 => simp at hj2

/-- The first two coordinate rays of `finThreeOrthantCone` are adjacent extremal rays. -/
theorem areAdjacentExtremalRays_finThreeOrthantCone_01 :
    finThreeOrthantCone.AreAdjacentExtremalRays
      (ℝ ∙₊ (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)) (ℝ ∙₊ (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ)) :=
  ⟨(isExtremalRayGen_finThreeOrthantCone 0).isExtremalRay,
    (isExtremalRayGen_finThreeOrthantCone 1).isExtremalRay,
    finThreeOrthantCone_ray_ne (by decide),
    finThreeOrthantCone_sup_01_eq_inf_ker ▸ PointedCone.isFaceOf_inf_ker fun x hx ↦ hx 2⟩

/-- The coordinate wall spanned by the first two rays is a facet of `finThreeOrthantCone`. -/
theorem isFacetOf_finThreeOrthantCone_01 :
    finThreeOrthantCone.IsFacetOf
      ((ℝ ∙₊ (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)) ⊔ (ℝ ∙₊ (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ))) := by
  refine ⟨areAdjacentExtremalRays_finThreeOrthantCone_01.sup_isFaceOf, fun hEq ↦ by
    have h2 := ((finThreeOrthantCone_sup_01_eq_inf_ker.trans hEq).symm ▸
      (isExtremalRayGen_finThreeOrthantCone 2).mem).2
    norm_num at h2, fun F hF hle ↦ ?_⟩
  by_cases hF2 : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ∈ F
  · exact Or.inr <| le_antisymm hF.le (finThreeOrthantCone_eq_hull ▸ Submodule.span_le.mpr
      fun _ ⟨j, hj⟩ ↦ by subst hj; match j with
        | 0 => exact hle (Submodule.mem_sup_left (subset_hull rfl))
        | 1 => exact hle (Submodule.mem_sup_right (subset_hull rfl)) | 2 => exact hF2)
  · exact Or.inl <| le_antisymm (hF.eq_hull_inter_of_eq_hull finThreeOrthantCone_eq_hull ▸
      Submodule.span_le.mpr fun _ ⟨⟨j, hj⟩, hjF⟩ ↦ by subst hj; match j with
        | 0 => exact Submodule.mem_sup_left (subset_hull rfl)
        | 1 => exact Submodule.mem_sup_right (subset_hull rfl) | 2 => exact (hF2 hjF).elim) hle

/-- Positive witness of 3-ray linear independence on `finThreeOrthantCone`. -/
theorem linearIndependent_finThreeOrthantCone_rays :
    LinearIndependent ℝ
      ![(Pi.single 0 (1 : ℝ) : Fin 3 → ℝ), Pi.single 1 1, Pi.single 2 1] :=
  linearIndependent_three_extremalRayGens salient_finThreeOrthantCone
    (isExtremalRayGen_finThreeOrthantCone 0) (isExtremalRayGen_finThreeOrthantCone 1)
    (isExtremalRayGen_finThreeOrthantCone 2) (finThreeOrthantCone_ray_ne (by decide))
    (finThreeOrthantCone_ray_ne (by decide)) (finThreeOrthantCone_ray_ne (by decide))

/-- Positive witness of Ewald's lemma at the first coordinate ray of `finThreeOrthantCone`. -/
theorem ewald_finThreeOrthantCone_0 :
    (ℝ ∙₊ (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)).linearSpan ⊔
        (⨆ R ∈ {R : PointedCone ℝ (Fin 3 → ℝ) |
          finThreeOrthantCone.AreAdjacentExtremalRays
            (ℝ ∙₊ (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)) R}, R.linearSpan) =
      finThreeOrthantCone.linearSpan :=
  FG.linearSpan_eq_sup_adjacentExtremalRays fg_finThreeOrthantCone salient_finThreeOrthantCone
    (isExtremalRayGen_finThreeOrthantCone 0).isExtremalRay

/-- The four extremal ray generators of the square-pyramid cone in `Fin 3 → ℝ`. -/
def finThreeSquarePyramidGen : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1, 0, 1] | 1 => ![0, 1, 1] | 2 => ![-1, 0, 1] | 3 => ![0, -1, 1]

/-- The square-pyramid cone in `Fin 3 → ℝ` (4 extremal rays, opposite rays non-adjacent). -/
def finThreeSquarePyramidCone : PointedCone ℝ (Fin 3 → ℝ) :=
  PointedCone.hull ℝ (Set.range finThreeSquarePyramidGen)

/-- Definitional unfolding of `finThreeSquarePyramidCone`. -/
theorem finThreeSquarePyramidCone_def :
    finThreeSquarePyramidCone = PointedCone.hull ℝ (Set.range finThreeSquarePyramidGen) := rfl

/-- `finThreeSquarePyramidCone` is finitely generated. -/
theorem fg_finThreeSquarePyramidCone : finThreeSquarePyramidCone.FG :=
  Submodule.fg_span (Set.finite_range finThreeSquarePyramidGen)

/-- `finThreeSquarePyramidCone` is salient. -/
theorem salient_finThreeSquarePyramidCone :
    (finThreeSquarePyramidCone : ConvexCone ℝ (Fin 3 → ℝ)).Salient := by
  have hle : ∀ x ∈ finThreeSquarePyramidCone, |x 0| ≤ x 2 ∧ |x 1| ≤ x 2 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hv => obtain ⟨i, rfl⟩ := hv; fin_cases i <;> simp [finThreeSquarePyramidGen]
    | zero => simp
    | add a b _ _ ha hb => exact ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1),
        (abs_add_le _ _).trans (add_le_add ha.2 hb.2)⟩
    | smul c a _ ha =>
      simp only [← Nonneg.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg c.val_nonneg]
      exact ⟨mul_le_mul_of_nonneg_left ha.1 c.val_nonneg,
        mul_le_mul_of_nonneg_left ha.2 c.val_nonneg⟩
  intro x hx hne hnx
  have h1 := hle x hx; have h2 := hle (-x) hnx; simp only [Pi.neg_apply, abs_neg] at h2
  have hx2 : x 2 = 0 := by linarith [abs_nonneg (x 0)]
  have hx0 : x 0 = 0 := abs_eq_zero.mp (le_antisymm (hx2 ▸ h1.1) (abs_nonneg _))
  have hx1 : x 1 = 0 := abs_eq_zero.mp (le_antisymm (hx2 ▸ h1.2) (abs_nonneg _))
  apply hne; ext j; fin_cases j <;> simp [hx0, hx1, hx2]

/-- All four generators of `finThreeSquarePyramidCone` are extremal ray generators. -/
theorem isExtremalRayGen_finThreeSquarePyramidCone (i : Fin 4) :
    finThreeSquarePyramidCone.IsExtremalRayGen (finThreeSquarePyramidGen i) := by
  let p (k : Fin 3) : Module.Dual ℝ (Fin 3 → ℝ) := LinearMap.proj k
  let l : Fin 4 → Module.Dual ℝ (Fin 3 → ℝ)
    | 0 => p 2 - p 0 | 1 => p 2 - p 1 | 2 => p 2 + p 0 | 3 => p 2 + p 1
  have hl_gen : ∀ j : Fin 4, 0 ≤ l i (finThreeSquarePyramidGen j) := fun j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [l, p, finThreeSquarePyramidGen]
  have hl_zero : ∀ j : Fin 4, l i (finThreeSquarePyramidGen j) = 0 ↔ j = i := fun j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [l, p, finThreeSquarePyramidGen]
  have hne : finThreeSquarePyramidGen i ≠ 0 := fun h ↦ by
    have := congrFun h 2; fin_cases i <;> norm_num [finThreeSquarePyramidGen] at this
  have hface_ker :
      (finThreeSquarePyramidCone ⊓ PointedCone.ofSubmodule (LinearMap.ker (l i))).IsFaceOf
        finThreeSquarePyramidCone := PointedCone.isFaceOf_inf_ker fun y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hv => obtain ⟨j, rfl⟩ := hv; exact hl_gen j
    | zero => simp | add _ _ _ _ ha hb => rw [map_add]; exact add_nonneg ha hb
    | smul c _ _ ha =>
      rw [← Nonneg.coe_smul, map_smul, smul_eq_mul]
      exact mul_nonneg c.val_nonneg ha
  have hEq : finThreeSquarePyramidCone ⊓ PointedCone.ofSubmodule (LinearMap.ker (l i)) =
      ℝ ∙₊ finThreeSquarePyramidGen i := le_antisymm
    (hface_ker.eq_hull_inter_of_eq_hull finThreeSquarePyramidCone_def ▸ Submodule.span_le.mpr
      fun _ ⟨⟨j, hj⟩, _, hv0⟩ ↦ by subst hj; rw [(hl_zero j).mp hv0]; exact subset_hull rfl)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ⟨subset_hull ⟨i, rfl⟩, (hl_zero i).mpr rfl⟩))
  exact ⟨hne, hEq ▸ hface_ker⟩

/-- The four extremal rays of `finThreeSquarePyramidCone` are pairwise distinct. -/
theorem finThreeSquarePyramid_rays_pairwise_ne {i j : Fin 4} (hij : i ≠ j) :
    (ℝ ∙₊ finThreeSquarePyramidGen i) ≠ (ℝ ∙₊ finThreeSquarePyramidGen j) := fun hEq ↦ by
  obtain ⟨r, _, hr⟩ := mem_hull_singleton.mp (hEq ▸ subset_hull (Set.mem_singleton _))
  have h0 := congrFun hr 0; have h1 := congrFun hr 1; have h2 := congrFun hr 2
  fin_cases i <;> fin_cases j <;> simp_all [finThreeSquarePyramidGen] <;> linarith

/-- The opposite extremal rays `![1, 0, 1]` and `![-1, 0, 1]` are not adjacent. -/
theorem not_areAdjacentExtremalRays_finThreeSquarePyramid_02 :
    ¬ finThreeSquarePyramidCone.AreAdjacentExtremalRays
        (ℝ ∙₊ finThreeSquarePyramidGen 0) (ℝ ∙₊ finThreeSquarePyramidGen 2) := fun hadj ↦ by
  have hsum : finThreeSquarePyramidGen 1 + finThreeSquarePyramidGen 3 =
      finThreeSquarePyramidGen 0 + finThreeSquarePyramidGen 2 := by
    ext j; fin_cases j <;> norm_num [finThreeSquarePyramidGen]
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp <|
    hadj.sup_isFaceOf.mem_of_add_mem_left (isExtremalRayGen_finThreeSquarePyramidCone 1).mem
      (isExtremalRayGen_finThreeSquarePyramidCone 3).mem (hsum ▸ Submodule.add_mem _
        (Submodule.mem_sup_left (subset_hull rfl)) (Submodule.mem_sup_right (subset_hull rfl)))
  obtain ⟨a, _, rfl⟩ := mem_hull_singleton.mp hu; obtain ⟨b, _, rfl⟩ := mem_hull_singleton.mp hv
  have h1 := congrFun huv 1; norm_num [finThreeSquarePyramidGen] at h1

/-- **Sharpness counterexample to 3-ray linear independence.** The four extremal ray generators
of `finThreeSquarePyramidCone` are linearly dependent. -/
theorem not_linearIndependent_finThreeSquarePyramidGen :
    ¬ LinearIndependent ℝ finThreeSquarePyramidGen := fun hli ↦ by
  have hcomb : ∑ i : Fin 4, (![1, -1, 1, -1] : Fin 4 → ℝ) i • finThreeSquarePyramidGen i = 0 := by
    ext j; rw [Fin.sum_univ_four]; fin_cases j <;> norm_num [finThreeSquarePyramidGen]
  have h0 := Fintype.linearIndependent_iff.mp hli ![1, -1, 1, -1] hcomb 0; norm_num at h0

end ConcreteWitnesses

end PointedCone
