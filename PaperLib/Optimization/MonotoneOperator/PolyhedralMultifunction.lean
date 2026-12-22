module

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint

import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Multifunctions and Robinson's Error Bound Theorem

Polyhedral multifunctions (Robinson 1981) on real topological vector and finite-dimensional real
inner product spaces, closure properties under affine maps, inversion, sums, products, convex
normal cones, indicator subdifferentials, and the composite proximal ALM KKT operator, together
with Robinson's local linear metric subregularity error bound and nontrivial sharpness witnesses.

## Main declarations

- Definition & closure: `IsPolyhedralMultifunction`, `isPolyhedralMultifunction_def`,
  `isPolyhedralMultifunction_ofFun_continuousAffineMap`, `IsPolyhedralMultifunction.opInv`,
  `IsPolyhedralMultifunction.add_continuousAffineMap`, `IsPolyhedralMultifunction.prod`,
  `isPolyhedralMultifunction_convexNormalCone`,
  `isPolyhedralMultifunction_subdifferential_indicatorEReal`,
  `isPolyhedralMultifunction_compositeKKTOp`.
- Robinson's Error Bound Theorem (1981):
  `exists_metricSubregularity_of_isPolyhedralMultifunction`,
  `exists_infDist_metricSubregularity_of_isPolyhedralMultifunction`.
- Witnesses: `not_metricSubregular_cube_real`, `not_isPolyhedralMultifunction_cube_real`,
  `exists_nontrivial_isPolyhedralMultifunction_witness`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace MonotoneOperator

/-! ### Polyhedral Multifunctions and Robinson's Error Bound Theorem (1981) -/

section PolyhedralMultifunction

/-- A set-valued operator $F : E \to \mathcal{P}(G)$ is a *polyhedral multifunction* (Robinson
1981) if its graph is a finite union of convex polyhedra in $E \times G$. -/
def IsPolyhedralMultifunction {E G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] (F : E → Set G) : Prop :=
  ∃ s : Finset (Set (E × G)), (∀ P ∈ s, TauCeti.IsConvexPolyhedron P) ∧ graph F = ⋃ P ∈ s, P

theorem isPolyhedralMultifunction_def {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] (F : E → Set G) :
    IsPolyhedralMultifunction F = (∃ s : Finset (Set (E × G)),
      (∀ P ∈ s, TauCeti.IsConvexPolyhedron P) ∧ graph F = ⋃ P ∈ s, P) := rfl

private lemma isConvexPolyhedron_affine_eq_zero {E G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] (L : E →ᴬ[ℝ] G) :
    TauCeti.IsConvexPolyhedron {x : E | L x = 0} :=
  (show TauCeti.IsConvexPolyhedron ({y : G | y = 0}) by
    simpa [Set.inter_def] using TauCeti.isConvexPolyhedron_inter_affine
      TauCeti.isConvexPolyhedron_univ (ContinuousLinearMap.id ℝ G) 0).preimage L

/-- Every continuous affine map into a finite-dimensional real inner product space has a polyhedral
graph. -/
theorem isPolyhedralMultifunction_ofFun_continuousAffineMap {E G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (L : E →ᴬ[ℝ] G) : IsPolyhedralMultifunction (ofFun (fun x ↦ L x)) := by
  let diff : E × G →ᴬ[ℝ] G := L.comp (ContinuousLinearMap.fst ℝ E G).toContinuousAffineMap -
    (ContinuousLinearMap.snd ℝ E G).toContinuousAffineMap
  refine ⟨{graph (ofFun fun x ↦ L x)}, fun P hP ↦ ?_, by simp⟩
  rw [Finset.mem_singleton.mp hP, show graph (ofFun fun x ↦ L x) = {p : E × G | diff p = 0} by
    ext ⟨x, y⟩; simp only [mem_graph_iff, mem_ofFun_iff, Set.mem_ofPred_eq, diff,
      ContinuousAffineMap.sub_apply, ContinuousAffineMap.comp_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', sub_eq_zero]; exact eq_comm]
  exact isConvexPolyhedron_affine_eq_zero diff

/-- Relational inversion preserves `IsPolyhedralMultifunction`. -/
theorem IsPolyhedralMultifunction.opInv {E G : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {F : E → Set G} (hF : IsPolyhedralMultifunction F) :
    IsPolyhedralMultifunction (MonotoneOperator.opInv F) := by
  classical obtain ⟨s, hs, hgr⟩ := hF
  let swap : G × E →ᴬ[ℝ] E × G :=
    ((ContinuousLinearMap.snd ℝ G E).prod (ContinuousLinearMap.fst ℝ G E)).toContinuousAffineMap
  refine ⟨s.image (fun P ↦ swap ⁻¹' P), fun Q hQ ↦
    let ⟨P, hP, hPQ⟩ := Finset.mem_image.mp hQ; hPQ ▸ (hs P hP).preimage swap, ?_⟩
  ext ⟨y, x⟩; have hm : (x, y) ∈ graph F ↔ ∃ P ∈ s, (x, y) ∈ P := by rw [hgr]; simp
  simp only [mem_graph_iff, mem_opInv_iff, Finset.mem_image, Set.mem_iUnion, exists_prop]
  exact ⟨fun h ↦ let ⟨P, hP, hx⟩ := hm.mp h; ⟨swap ⁻¹' P, ⟨P, hP, rfl⟩, hx⟩,
    fun ⟨_, ⟨P, hP, heq⟩, hx⟩ ↦ hm.mpr ⟨P, hP, by rwa [← heq] at hx⟩⟩

/-- Adding a continuous affine map preserves `IsPolyhedralMultifunction`. -/
theorem IsPolyhedralMultifunction.add_continuousAffineMap {E G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {F : E → Set G} (hF : IsPolyhedralMultifunction F) (L : E →ᴬ[ℝ] G) :
    IsPolyhedralMultifunction (opAdd F (ofFun fun x ↦ L x)) := by
  classical obtain ⟨s, hs, hgr⟩ := hF
  let shift : E × G →ᴬ[ℝ] E × G :=
    ContinuousAffineMap.prod (ContinuousLinearMap.fst ℝ E G).toContinuousAffineMap
      ((ContinuousLinearMap.snd ℝ E G).toContinuousAffineMap -
        L.comp (ContinuousLinearMap.fst ℝ E G).toContinuousAffineMap)
  refine ⟨s.image (fun P ↦ shift ⁻¹' P), fun Q hQ ↦
    let ⟨P, hP, hPQ⟩ := Finset.mem_image.mp hQ; hPQ ▸ (hs P hP).preimage shift, ?_⟩
  ext ⟨x, y⟩; have hm : (x, y - L x) ∈ graph F ↔ ∃ P ∈ s, (x, y - L x) ∈ P := by rw [hgr]; simp
  simp only [mem_graph_iff, mem_opAdd_iff, mem_ofFun_iff, Finset.mem_image, Set.mem_iUnion,
    exists_prop]
  exact ⟨fun ⟨u, hu, _, h1, h2⟩ ↦ let ⟨P, hP, hx⟩ := hm.mp (by subst h1 h2; simpa using hu)
      ⟨shift ⁻¹' P, ⟨P, hP, rfl⟩, by simpa [shift] using hx⟩,
    fun ⟨_, ⟨P, hP, heq⟩, hx⟩ ↦
      ⟨y - L x, hm.mpr ⟨P, hP, by rwa [← heq] at hx⟩, L x, rfl, sub_add_cancel _ _⟩⟩

/-- Cartesian product of two polyhedral multifunctions is a polyhedral multifunction. -/
theorem IsPolyhedralMultifunction.prod {E₁ G₁ E₂ G₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup G₁] [Module ℝ G₁] [TopologicalSpace G₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    [AddCommGroup G₂] [Module ℝ G₂] [TopologicalSpace G₂]
    {F₁ : E₁ → Set G₁} {F₂ : E₂ → Set G₂}
    (h₁ : IsPolyhedralMultifunction F₁) (h₂ : IsPolyhedralMultifunction F₂) :
    IsPolyhedralMultifunction (fun p : E₁ × E₂ ↦ F₁ p.1 ×ˢ F₂ p.2) := by
  classical obtain ⟨s₁, hs₁, hgr₁⟩ := h₁; obtain ⟨s₂, hs₂, hgr₂⟩ := h₂
  let π₁ : (E₁ × E₂) × (G₁ × G₂) →ᴬ[ℝ] E₁ × G₁ :=
    (((ContinuousLinearMap.fst ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.fst ℝ G₁ G₂).comp
        (ContinuousLinearMap.snd ℝ _ _))).toContinuousAffineMap
  let π₂ : (E₁ × E₂) × (G₁ × G₂) →ᴬ[ℝ] E₂ × G₂ :=
    (((ContinuousLinearMap.snd ℝ E₁ E₂).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((ContinuousLinearMap.snd ℝ G₁ G₂).comp
        (ContinuousLinearMap.snd ℝ _ _))).toContinuousAffineMap
  refine ⟨(s₁ ×ˢ s₂).image (fun PQ ↦ π₁ ⁻¹' PQ.1 ∩ π₂ ⁻¹' PQ.2), fun Q hQ ↦ ?_, ?_⟩
  · obtain ⟨⟨P₁, P₂⟩, hP, rfl⟩ := Finset.mem_image.mp hQ; rw [Finset.mem_product] at hP
    exact ((hs₁ P₁ hP.1).preimage π₁).inter ((hs₂ P₂ hP.2).preimage π₂)
  · ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    have hm₁ : (x₁, y₁) ∈ graph F₁ ↔ ∃ P₁ ∈ s₁, (x₁, y₁) ∈ P₁ := by rw [hgr₁]; simp
    have hm₂ : (x₂, y₂) ∈ graph F₂ ↔ ∃ P₂ ∈ s₂, (x₂, y₂) ∈ P₂ := by rw [hgr₂]; simp
    simp only [mem_graph_iff, Set.mem_prod, Finset.mem_image, Finset.mem_product, Set.mem_iUnion,
      exists_prop, Prod.exists]
    exact ⟨fun ⟨hx₁, hx₂⟩ ↦ let ⟨P₁, hP₁, h1⟩ := hm₁.mp hx₁; let ⟨P₂, hP₂, h2⟩ := hm₂.mp hx₂
        ⟨π₁ ⁻¹' P₁ ∩ π₂ ⁻¹' P₂, ⟨P₁, P₂, ⟨hP₁, hP₂⟩, rfl⟩, h1, h2⟩,
      fun ⟨_, ⟨P₁, P₂, ⟨hP₁, hP₂⟩, heq⟩, h12⟩ ↦ by
        rw [← heq] at h12; exact ⟨hm₁.mpr ⟨P₁, hP₁, h12.1⟩, hm₂.mpr ⟨P₂, hP₂, h12.2⟩⟩⟩

private lemma isConvexPolyhedron_of_pointedCone_fg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : PointedCone ℝ E} (hC : C.FG) : TauCeti.IsConvexPolyhedron (C : Set E) := by
  obtain ⟨s, hs⟩ := hC.cone_dualFG
  let g : s → (E →ᴬ[ℝ] ℝ) := fun f ↦ (-f.val.toContinuousLinearMap).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext v; have hmem : v ∈ C ↔ ∀ f ∈ s, 0 ≤ f v := by rw [← hs]; exact Iff.rfl
  simp only [SetLike.mem_coe, hmem, Set.mem_ofPred_eq, Subtype.forall, g,
    ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply,
    LinearMap.coe_toContinuousLinearMap', neg_nonpos]

/-- The convex normal cone of any convex polyhedron in a finite-dimensional real inner product
space is a polyhedral multifunction. -/
theorem isPolyhedralMultifunction_convexNormalCone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : TauCeti.IsConvexPolyhedron D) :
    IsPolyhedralMultifunction (VariationalAnalysis.convexNormalCone D) := by
  classical obtain ⟨m, a, b, rfl⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hD
  let face (I : Finset (Fin m)) : Set E :=
    {x : E | (∀ i, ⟪a i, x⟫_ℝ ≤ b i) ∧ ∀ i ∈ I, b i ≤ ⟪a i, x⟫_ℝ}
  let cone (I : Finset (Fin m)) : PointedCone ℝ E := PointedCone.hull ℝ (a '' (I : Set (Fin m)))
  have hface (I : Finset (Fin m)) : TauCeti.IsConvexPolyhedron (face I) := by
    let g₁ : Fin m → (E →ᴬ[ℝ] ℝ) := fun i ↦
      (innerSL ℝ (a i)).toContinuousAffineMap - ContinuousAffineMap.const ℝ E (b i)
    let g₂ : I → (E →ᴬ[ℝ] ℝ) := fun i ↦
      ContinuousAffineMap.const ℝ E (b i.val) - (innerSL ℝ (a i.val)).toContinuousAffineMap
    convert TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim g₁ g₂) using 1
    ext x; simp [face, g₁, g₂, Sum.forall]
  have hcone (I : Finset (Fin m)) : TauCeti.IsConvexPolyhedron (cone I : Set E) :=
    isConvexPolyhedron_of_pointedCone_fg (Submodule.fg_span (I.finite_toSet.image a))
  let piece (I : Finset (Fin m)) : Set (E × E) :=
    (ContinuousLinearMap.fst ℝ E E) ⁻¹' face I ∩
      (ContinuousLinearMap.snd ℝ E E) ⁻¹' (cone I : Set E)
  refine ⟨Finset.univ.image piece, fun P hP ↦ let ⟨I, _, hPI⟩ := Finset.mem_image.mp hP; hPI ▸
    ((hface I).preimage (ContinuousLinearMap.fst ℝ E E).toContinuousAffineMap).inter
      ((hcone I).preimage (ContinuousLinearMap.snd ℝ E E).toContinuousAffineMap), ?_⟩
  ext ⟨x, v⟩
  simp only [mem_graph_iff, VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_ofPred_eq,
    Finset.mem_image, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨hx, hnorm⟩ ↦ ?_, fun ⟨_, ⟨I, rfl⟩, ⟨hx, hI⟩, hv⟩ ↦ ?_⟩
  · obtain ⟨c, hc_nn, hc_supp, hv⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero a b hx hnorm
    let I : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, x⟫_ℝ = b i
    refine ⟨piece I, ⟨I, rfl⟩, ⟨hx, fun i hi ↦ (Finset.mem_filter.mp hi).2.ge⟩, ?_⟩
    change v ∈ cone I
    rw [hv, (Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
      simp [hc_supp i (lt_of_le_of_ne (hx i) fun h ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))]).symm]
    exact (cone I).sum_mem fun i hi ↦
      PointedCone.smul_mem (cone I) (hc_nn i) (PointedCone.subset_hull ⟨i, hi, rfl⟩)
  · simp only [ContinuousLinearMap.coe_fst'] at hx hI; refine ⟨hx, fun y hy ↦ ?_⟩
    change v ∈ cone I at hv
    rw [show cone I = PointedCone.hull ℝ (Set.range fun j : I ↦ a j.val) by
      simp [cone, show a '' (I : Set (Fin m)) =
          Set.range (fun j : I ↦ a j.val) by ext u; simp]] at hv
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hv
    rw [← hw, sum_inner]; refine Finset.sum_nonpos fun j _ ↦ ?_
    change ⟪(w j : ℝ) • a j.val, y - x⟫_ℝ ≤ 0; rw [real_inner_smul_left, inner_sub_right]
    exact mul_nonpos_of_nonneg_of_nonpos (w j).val_nonneg
        (by linarith [hy j.val, hI j.val j.property])

/-- The indicator subdifferential of any convex polyhedron is a polyhedral multifunction. -/
theorem isPolyhedralMultifunction_subdifferential_indicatorEReal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} (hD : TauCeti.IsConvexPolyhedron D) :
    IsPolyhedralMultifunction (TauCeti.subdifferential (innerₗ E) (indicatorEReal D)) := by
  rw [subdifferential_indicatorEReal_eq_convexNormalCone]
  exact isPolyhedralMultifunction_convexNormalCone hD

/-- When $\nabla f$ is continuous affine and $\partial p$, $\partial q$ are polyhedral
multifunctions, `compositeKKTOp` is a polyhedral multifunction. -/
theorem isPolyhedralMultifunction_compositeKKTOp {X₁ X₂ W : Type*}
    [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [FiniteDimensional ℝ X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [FiniteDimensional ℝ X₂]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (grad_f : X₁ →ᴬ[ℝ] X₁) {p : X₂ → EReal} {q : W → EReal} (A : X₁ →L[ℝ] W) (B : X₂ →L[ℝ] W)
    (hp : IsPolyhedralMultifunction (TauCeti.subdifferential (innerₗ X₂) p))
    (hq : IsPolyhedralMultifunction (TauCeti.subdifferential (innerₗ W) q)) :
    IsPolyhedralMultifunction (compositeKKTOp (fun x ↦ grad_f x) p q A B) := by
  classical obtain ⟨sp, hsp, hgrp⟩ := hp; obtain ⟨sq, hsq, hgrq⟩ := hq
  let Z := CompositeState X₁ X₂ W
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X₁ × X₂))
    (WithLp 2 (W × X₂))).toContinuousLinearMap
  let e₁ := (WithLp.prodContinuousLinearEquiv 2 ℝ X₁ X₂).toContinuousLinearMap
  let e₂ := (WithLp.prodContinuousLinearEquiv 2 ℝ W X₂).toContinuousLinearMap
  let x₁p : Z →L[ℝ] X₁ := (ContinuousLinearMap.fst ℝ X₁ X₂).comp
    (e₁.comp ((ContinuousLinearMap.fst ℝ _ _).comp e))
  let x₂p : Z →L[ℝ] X₂ := (ContinuousLinearMap.snd ℝ X₁ X₂).comp
    (e₁.comp ((ContinuousLinearMap.fst ℝ _ _).comp e))
  let up : Z →L[ℝ] W := (ContinuousLinearMap.fst ℝ W X₂).comp
    (e₂.comp ((ContinuousLinearMap.snd ℝ _ _).comp e))
  let vp : Z →L[ℝ] X₂ := (ContinuousLinearMap.snd ℝ W X₂).comp
    (e₂.comp ((ContinuousLinearMap.snd ℝ _ _).comp e))
  let c₁ := ContinuousLinearMap.fst ℝ Z Z; let c₂ := ContinuousLinearMap.snd ℝ Z Z
  let eq₁ : Z × Z →ᴬ[ℝ] X₁ := (x₁p.comp c₂).toContinuousAffineMap -
    grad_f.comp (x₁p.comp c₁).toContinuousAffineMap +
    (A.adjoint.comp (up.comp c₁)).toContinuousAffineMap
  let eq₂ : Z × Z →ᴬ[ℝ] X₂ :=
    (x₂p.comp c₂ + B.adjoint.comp (up.comp c₁) + vp.comp c₁).toContinuousAffineMap
  let mapQ : Z × Z →ᴬ[ℝ] W × W :=
    ((A.comp (x₁p.comp c₁) + B.comp (x₂p.comp c₁) - up.comp c₂).prod
      (-(up.comp c₁))).toContinuousAffineMap
  let mapP : Z × Z →ᴬ[ℝ] X₂ × X₂ :=
    ((x₂p.comp c₁ - vp.comp c₂).prod (-(vp.comp c₁))).toContinuousAffineMap
  let P₀ : Set (Z × Z) := {r | eq₁ r = 0} ∩ {r | eq₂ r = 0}
  have hP₀ : TauCeti.IsConvexPolyhedron P₀ :=
    (isConvexPolyhedron_affine_eq_zero eq₁).inter (isConvexPolyhedron_affine_eq_zero eq₂)
  refine ⟨(sq ×ˢ sp).image (fun QP ↦ P₀ ∩ mapQ ⁻¹' QP.1 ∩ mapP ⁻¹' QP.2), fun R hR ↦ ?_, ?_⟩
  · obtain ⟨⟨Q, P⟩, hQP, rfl⟩ := Finset.mem_image.mp hR; rw [Finset.mem_product] at hQP
    exact (hP₀.inter ((hsq Q hQP.1).preimage mapQ)).inter ((hsp P hQP.2).preimage mapP)
  · ext ⟨z, z'⟩
    have hmQ : mapQ (z, z') ∈ graph (TauCeti.subdifferential (innerₗ W) q) ↔
        ∃ Q ∈ sq, mapQ (z, z') ∈ Q := by rw [hgrq]; simp
    have hmP : mapP (z, z') ∈ graph (TauCeti.subdifferential (innerₗ X₂) p) ↔
        ∃ P ∈ sp, mapP (z, z') ∈ P := by rw [hgrp]; simp
    have heq1 : eq₁ (z, z') = 0 ↔
        z'.ofLp.1.ofLp.1 = grad_f z.ofLp.1.ofLp.1 - A.adjoint z.ofLp.2.ofLp.1 := by
      change z'.ofLp.1.ofLp.1 - grad_f z.ofLp.1.ofLp.1 + A.adjoint z.ofLp.2.ofLp.1 = 0 ↔ _
      exact ⟨fun h ↦ by rw [← zero_add (grad_f _ - _), ← h]; abel, fun h ↦ by rw [h]; abel⟩
    have heq2 : eq₂ (z, z') = 0 ↔
        z'.ofLp.1.ofLp.2 = -(B.adjoint z.ofLp.2.ofLp.1 + z.ofLp.2.ofLp.2) := by
      change z'.ofLp.1.ofLp.2 + B.adjoint z.ofLp.2.ofLp.1 + z.ofLp.2.ofLp.2 = 0 ↔ _
      exact ⟨fun h ↦ eq_neg_of_add_eq_zero_left (by rwa [← add_assoc]), fun h ↦ by rw [h]; abel⟩
    simp only [mem_graph_iff, mem_compositeKKTOp_iff, Finset.mem_image, Finset.mem_product,
      Set.mem_iUnion, exists_prop, Prod.exists]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ let ⟨Q, hQ, hQm⟩ := hmQ.mp h3; let ⟨P, hP, hPm⟩ := hmP.mp h4
        ⟨_, ⟨Q, P, ⟨hQ, hP⟩, rfl⟩, ⟨⟨heq1.mpr h1, heq2.mpr h2⟩, hQm⟩, hPm⟩,
      fun ⟨_, ⟨Q, P, ⟨hQ, hP⟩, rfl⟩, ⟨⟨h1, h2⟩, hQm⟩, hPm⟩ ↦
        ⟨heq1.mp h1, heq2.mp h2, hmQ.mpr ⟨Q, hQ, hQm⟩, hmP.mpr ⟨P, hP, hPm⟩⟩⟩

private lemma exists_norm_snd_mul_ge_one_of_disjoint_zero {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {P : Set (E × G)} (hP : TauCeti.IsConvexPolyhedron P) (hdisj : ∀ x : E, (x, (0 : G)) ∉ P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ P, 1 ≤ M * ‖p.2‖ := by
  classical let e := WithLp.prodContinuousLinearEquiv 2 ℝ E G
  obtain ⟨m, a, b, hP₂_eq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp
    (hP.preimage e.toContinuousLinearMap.toContinuousAffineMap)
  let a₁ : Fin m → E := fun i ↦ (a i).ofLp.1; let a₂ : Fin m → G := fun i ↦ (a i).ofLp.2
  let gen : Option (Fin m) → E × ℝ := Option.elim' (0, 1) (fun i ↦ (a₁ i, b i))
  have hmem : ((0 : E), (-1 : ℝ)) ∈ PointedCone.hull ℝ (Set.range gen) := by
    by_contra hnot
    obtain ⟨f, hfC, hf_neg⟩ :=
      (Submodule.fg_span (Set.finite_range gen)).exists_cone_dual_nonneg_and_lt_zero hnot
    have hf1_pos : 0 < f (0, 1) := by
      have : f (0, -1) = -f (0, 1) := by simpa using map_neg f ((0 : E), (1 : ℝ))
      linarith
    let g : E →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ -(f (0, 1))⁻¹ * f (u, 0)
        map_add' := fun u₁ u₂ ↦ by
          rw [show (u₁ + u₂, (0 : ℝ)) = (u₁, 0) + (u₂, 0) by ext <;> simp, map_add]; ring
        map_smul' := fun r u ↦ by
          rw [show (r • u, (0 : ℝ)) = r • (u, (0 : ℝ)) by ext <;> simp, map_smul]
          simp only [smul_eq_mul, RingHom.id_apply]; ring }
    let x : E := (InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap
    refine hdisj x (show WithLp.toLp 2 (x, (0 : G)) ∈
        e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P by
      rw [hP₂_eq]; intro i
      have hge : 0 ≤ f (a₁ i, b i) := hfC _ (PointedCone.subset_hull ⟨some i, rfl⟩)
      have hsplit : f (a₁ i, b i) = f (a₁ i, 0) + b i * f (0, 1) := by
        rw [show (a₁ i, b i) = (a₁ i, 0) + b i • ((0 : E), (1 : ℝ)) by ext <;> simp,
          map_add, map_smul, smul_eq_mul]
      have hinner : ⟪a i, WithLp.toLp 2 (x, (0 : G))⟫_ℝ = -(f (0, 1))⁻¹ * f (a₁ i, 0) := by
        rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_right, add_zero, real_inner_comm]
        simp [x, g, a₁]
      rw [hinner]; have hdiv := mul_nonneg (inv_nonneg.mpr hf1_pos.le) (hsplit ▸ hge)
      rw [mul_add, ← mul_assoc, mul_comm (f (0, 1))⁻¹ (b i), mul_assoc,
        inv_mul_cancel₀ hf1_pos.ne', mul_one] at hdiv; linarith)
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmem
  have hw_fst : ∑ i : Fin m, (w (some i) : ℝ) • a₁ i = 0 := by
    simpa [Fintype.sum_option, gen, Prod.fst_sum, Nonneg.coe_smul] using congrArg Prod.fst hw
  have hw_snd : (w none : ℝ) + ∑ i : Fin m, (w (some i) : ℝ) * b i = -1 := by
    have h2 := congrArg Prod.snd hw
    simp only [Fintype.sum_option, gen, Option.elim'_none, Option.elim'_some, Prod.snd_add,
      Prod.snd_sum, Prod.smul_snd] at h2
    change (w none : ℝ) * 1 + ∑ i : Fin m, (w (some i) : ℝ) * b i = -1 at h2; linarith
  let v : G := ∑ i : Fin m, (w (some i) : ℝ) • a₂ i
  refine ⟨‖v‖, norm_nonneg v, fun ⟨x, y⟩ hxy ↦ ?_⟩
  have hxy₂ : WithLp.toLp 2 (x, y) ∈ e.toContinuousLinearMap.toContinuousAffineMap ⁻¹' P := hxy
  rw [hP₂_eq] at hxy₂
  have hsum : ∑ i : Fin m, (w (some i) : ℝ) * (⟪a₁ i, x⟫_ℝ + ⟪a₂ i, y⟫_ℝ) ≤
      ∑ i : Fin m, (w (some i) : ℝ) * b i := Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (by simpa [WithLp.prod_inner_apply, a₁, a₂] using hxy₂ i)
      (w (some i)).val_nonneg
  have hlhs : ∑ i : Fin m, (w (some i) : ℝ) * (⟪a₁ i, x⟫_ℝ + ⟪a₂ i, y⟫_ℝ) = ⟪v, y⟫_ℝ := by
    simp only [mul_add, Finset.sum_add_distrib, v, sum_inner, real_inner_smul_left]
    have h0 := congrArg (fun u : E ↦ ⟪u, x⟫_ℝ) hw_fst
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h0; rw [h0, zero_add]
  have hcs : -⟪v, y⟫_ℝ ≤ ‖v‖ * ‖y‖ := by
    simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-v) y
  linarith [(w none).val_nonneg]

/-- **Robinson's Error Bound Theorem (1981)** for polyhedral multifunctions: if $F : E \to
\mathcal{P}(G)$ is a polyhedral multifunction between finite-dimensional real inner product spaces,
then for every $r \ge 0$ there exists $\kappa > 0$ such that
$\mathrm{dist}(x, \mathrm{zer}(F)) \le \kappa \|y\|$ whenever
$\mathrm{dist}(x, \mathrm{zer}(F)) \le r$ and $y \in F(x)$. -/
theorem exists_metricSubregularity_of_isPolyhedralMultifunction {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {F : E → Set G} (hF : IsPolyhedralMultifunction F) {r : ℝ} (hr : 0 ≤ r) :
    ∃ κ > 0, ∀ x : E, Metric.infDist x (zeroSet F) ≤ r →
      ∀ y ∈ F x, Metric.infDist x (zeroSet F) ≤ κ * ‖y‖ := by
  classical obtain ⟨s, hs, hgr⟩ := hF
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E G
  let π₂ : WithLp 2 (E × G) →L[ℝ] G := (ContinuousLinearMap.snd ℝ E G).comp e.toContinuousLinearMap
  have hpiece : ∀ P : Set (E × G), ∃ c > 0, P ∈ s → ∀ x : E, Metric.infDist x (zeroSet F) ≤ r →
      ∀ y : G, (x, y) ∈ P → Metric.infDist x (zeroSet F) ≤ c * ‖y‖ := fun P ↦ by
    by_cases hP : P ∈ s
    · have hP₂ : TauCeti.IsConvexPolyhedron (e ⁻¹' P) :=
        (hs P hP).preimage e.toContinuousLinearMap.toContinuousAffineMap
      by_cases hmeet : ({z ∈ e ⁻¹' P | π₂ z = 0}).Nonempty
      · obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound_inter_affine hP₂ π₂ 0 hmeet
        have hpoly := TauCeti.isConvexPolyhedron_inter_affine hP₂ π₂ 0
        refine ⟨c, hc_pos, fun _ x _ y hxy ↦ ?_⟩
        set z := GameTheory.hilbertProjection {z ∈ e ⁻¹' P | π₂ z = 0} hmeet
          hpoly.isClosed.isComplete hpoly.convex (WithLp.toLp 2 (x, y))
        have hz := GameTheory.hilbertProjection_mem {z ∈ e ⁻¹' P | π₂ z = 0} hmeet
          hpoly.isClosed.isComplete hpoly.convex (WithLp.toLp 2 (x, y))
        have hz_zer : z.ofLp.1 ∈ zeroSet F := by
          change (z.ofLp.1, (0 : G)) ∈ graph F; rw [hgr, Set.mem_iUnion₂]
          refine ⟨P, hP, ?_⟩
          have h2 : z.ofLp.2 = 0 := hz.2
          have h1 : (z.ofLp.1, z.ofLp.2) ∈ P := hz.1
          rwa [h2] at h1
        have hnorm : ‖x - z.ofLp.1‖ ≤ ‖WithLp.toLp 2 (x, y) - z‖ := by
          have hsq : ‖x - z.ofLp.1‖ ^ 2 ≤ ‖WithLp.toLp 2 (x, y) - z‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]
            have : (WithLp.toLp 2 (x, y) - z).fst = x - z.ofLp.1 := rfl
            rw [this]; linarith [sq_nonneg ‖(WithLp.toLp 2 (x, y) - z).snd‖]
          nlinarith [norm_nonneg (x - z.ofLp.1), norm_nonneg (WithLp.toLp 2 (x, y) - z)]
        exact ((Metric.infDist_le_dist_of_mem hz_zer).trans_eq (dist_eq_norm _ _)).trans <|
          hnorm.trans (by simpa [z, π₂, e, sub_zero] using hc (WithLp.toLp 2 (x, y)) hxy)
      · obtain ⟨M, hM_nn, hM⟩ := exists_norm_snd_mul_ge_one_of_disjoint_zero (hs P hP)
          (fun x hx ↦ hmeet ⟨WithLp.toLp 2 (x, (0 : G)), hx, rfl⟩)
        refine ⟨r * M + 1, by positivity, fun _ x hxr y hxy ↦ ?_⟩
        have := mul_le_mul_of_nonneg_left (hM (x, y) hxy) hr; nlinarith [norm_nonneg y]
    · exact ⟨1, zero_lt_one, fun h ↦ (hP h).elim⟩
  choose c hc_pos hc using hpiece
  refine ⟨1 + ∑ P ∈ s, c P, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun P _ ↦ (hc_pos P).le), fun x hxr y hy ↦ ?_⟩
  have hxy_gr : (x, y) ∈ graph F := hy; rw [hgr, Set.mem_iUnion₂] at hxy_gr
  obtain ⟨P, hP, hxyP⟩ := hxy_gr
  exact (hc P hP x hxr y hxyP).trans (mul_le_mul_of_nonneg_right
    (by linarith [Finset.single_le_sum (fun Q _ ↦ (hc_pos Q).le) hP]) (norm_nonneg y))

/-- Infimal-distance corollary of Robinson's Error Bound Theorem. -/
theorem exists_infDist_metricSubregularity_of_isPolyhedralMultifunction {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    {F : E → Set G} (hF : IsPolyhedralMultifunction F) {r : ℝ} (hr : 0 ≤ r) :
    ∃ κ > 0, ∀ x : E, Metric.infDist x (zeroSet F) ≤ r → (F x).Nonempty →
      Metric.infDist x (zeroSet F) ≤ κ * Metric.infDist 0 (F x) := by
  obtain ⟨κ, hκ, hbd⟩ := exists_metricSubregularity_of_isPolyhedralMultifunction hF hr
  refine ⟨κ, hκ, fun x hxr hFx ↦ (div_le_iff₀' hκ).mp <| (Metric.le_infDist hFx).mpr fun y hy ↦ ?_⟩
  rw [div_le_iff₀' hκ, dist_zero_left]; exact hbd x hxr y hy

end PolyhedralMultifunction

/-! ### Domain-Authentic Nontrivial Sharpness Witnesses -/

section Witnesses

/-- The monotone cubic operator $x \mapsto \{x^3\}$ on $\mathbb{R}$ fails linear metric
subregularity at $0$ on the unit ball. -/
theorem not_metricSubregular_cube_real :
    ¬ ∃ κ > 0, ∀ x : ℝ, Metric.infDist x (zeroSet (ofFun fun t : ℝ ↦ t ^ 3)) ≤ 1 →
      ∀ y ∈ ofFun (fun t : ℝ ↦ t ^ 3) x,
        Metric.infDist x (zeroSet (ofFun fun t : ℝ ↦ t ^ 3)) ≤ κ * ‖y‖ := by
  have hzer : zeroSet (ofFun fun t : ℝ ↦ t ^ 3) = {0} := by ext x; simp [pow_eq_zero_iff]
  rintro ⟨κ, hκ, hbd⟩
  let x : ℝ := 1 / (κ + 2); have hx_pos : 0 < x := by positivity
  have hdist : Metric.infDist x (zeroSet (ofFun fun t : ℝ ↦ t ^ 3)) = x := by
    rw [hzer, Metric.infDist_singleton, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx_pos]
  have hineq := hbd x (hdist.le.trans ((div_le_one (by linarith)).mpr (by linarith))) (x ^ 3) rfl
  rw [hdist, Real.norm_eq_abs, abs_of_pos (pow_pos hx_pos 3)] at hineq
  have h2 : κ * x ^ 2 < 1 := by
    dsimp only [x]; rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]; nlinarith
  nlinarith

/-- By Robinson's theorem, $x \mapsto \{x^3\}$ on $\mathbb{R}$ is not a polyhedral multifunction. -/
theorem not_isPolyhedralMultifunction_cube_real :
    ¬ IsPolyhedralMultifunction (ofFun fun t : ℝ ↦ t ^ 3) := fun hpoly ↦
  not_metricSubregular_cube_real
    (exists_metricSubregularity_of_isPolyhedralMultifunction hpoly zero_le_one)

/-- Nontrivial positive and negative witnesses for `IsPolyhedralMultifunction` on `ℝ`. -/
theorem exists_nontrivial_isPolyhedralMultifunction_witness :
    (∃ F : ℝ → Set ℝ, (zeroSet F).Nonempty ∧ IsPolyhedralMultifunction F) ∧
      (∃ G : ℝ → Set ℝ, (zeroSet G).Nonempty ∧ ¬ IsPolyhedralMultifunction G) :=
  ⟨⟨ofFun (fun x : ℝ ↦ x), ⟨0, rfl⟩,
      isPolyhedralMultifunction_ofFun_continuousAffineMap
        (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap⟩,
    ⟨ofFun (fun x : ℝ ↦ x ^ 3), ⟨0, by simp⟩, not_isPolyhedralMultifunction_cube_real⟩⟩

end Witnesses

end MonotoneOperator
