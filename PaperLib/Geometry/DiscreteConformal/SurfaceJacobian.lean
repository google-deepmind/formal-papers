/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.DiscreteConformal.SurfaceCurvature
public import PaperLib.Analysis.Convex.ConvexExtension

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Surface Jacobians, Glickenstein--Thomas Boundary Estimate, and Calabi Potentials

Global differential and variational foundations for discrete conformal curvatures on finite closed
connected triangulated surfaces $(M, \mathcal{T})$ with $\mathcal{T} = (V, E, F)$ in both
hyperbolic and Euclidean background geometries:

1. **Global surface Jacobians & definiteness**: `DiscreteConformal.hyperSurfaceJacobian` and
   `DiscreteConformal.euclidSurfaceJacobian`, symmetry, face quadratic-form decompositions,
   strict positive definiteness in hyperbolic geometry (`hyperSurfaceJacobian_posDef`),
   positive semi-definiteness with kernel $\mathbb{R}\mathbf{1}$ and strict positive definiteness
   on the zero-sum hyperplane in Euclidean geometry (`euclidSurfaceJacobian_posSemidef`,
   `euclidSurfaceJacobian_mulVec_one`, `euclidSurfaceJacobian_quadForm_pos_of_mem_zeroSumSubspace`),
   and off-diagonal / diagonal sign properties (`hyperSurfaceJacobian_offDiag_nonpos`,
   `hyperSurfaceJacobian_offDiag_neg_of_adj`, `hyperSurfaceJacobian_diag_pos`).
2. **Smoothness & Glickenstein--Thomas boundary estimate**: Fréchet derivatives
   `hasFDerivAt_hyperSurfaceCurvature`, `hasFDerivAt_euclidSurfaceCurvature`, $C^\infty$
   regularity (`contDiffOn_hyperSurfaceCurvature`, `contDiffOn_hyperSurfaceJacobian`,
   `contDiff_euclidSurfaceCurvature`, `contDiff_euclidSurfaceJacobian`), and the uniform boundary
   slope estimate (`exists_radius_hyperSurfaceJacobian_bound`).
3. **Calabi potentials, strict convexity & global injectivity**:
   `DiscreteConformal.hyperCalabiPotential` and `DiscreteConformal.euclidCalabiPotential`, exact
   gradients $K(u) - k$, $C^\infty$ regularity, strict convexity on $\mathbb{R}_-^V$ and on
   constant-sum hyperplanes $\Upsilon_d$, and global injectivity of the curvature maps
   (`hyperSurfaceCurvature_injective`, `euclidSurfaceCurvature_eq_iff_exists_add_const`).

## Main declarations

* `DiscreteConformal.hyperSurfaceJacobian`, `DiscreteConformal.euclidSurfaceJacobian`,
  `DiscreteConformal.hyperSurfaceJacobian_isSymm`, `DiscreteConformal.euclidSurfaceJacobian_isSymm`,
  `DiscreteConformal.hyperSurfaceJacobian_posDef`,
  `DiscreteConformal.euclidSurfaceJacobian_posSemidef`,
  `DiscreteConformal.euclidSurfaceJacobian_mulVec_one`,
  `DiscreteConformal.euclidSurfaceJacobian_quadForm_pos_of_mem_zeroSumSubspace`,
  `DiscreteConformal.hyperSurfaceJacobian_offDiag_nonpos`,
  `DiscreteConformal.hyperSurfaceJacobian_offDiag_neg_of_adj`,
  `DiscreteConformal.hyperSurfaceJacobian_diag_pos`
* `DiscreteConformal.hasFDerivAt_hyperSurfaceCurvature`,
  `DiscreteConformal.contDiffOn_hyperSurfaceCurvature`,
  `DiscreteConformal.contDiffOn_hyperSurfaceJacobian`,
  `DiscreteConformal.hasFDerivAt_euclidSurfaceCurvature`,
  `DiscreteConformal.contDiff_euclidSurfaceCurvature`,
  `DiscreteConformal.contDiff_euclidSurfaceJacobian`,
  `DiscreteConformal.exists_radius_hyperSurfaceJacobian_bound`
* `DiscreteConformal.hyperCalabiPotential`, `DiscreteConformal.euclidCalabiPotential`,
  `DiscreteConformal.hasFDerivAt_hyperCalabiPotential`,
  `DiscreteConformal.contDiffOn_hyperCalabiPotential`,
  `DiscreteConformal.hasFDerivAt_euclidCalabiPotential`,
  `DiscreteConformal.contDiff_euclidCalabiPotential`,
  `DiscreteConformal.strictConvexOn_hyperCalabiPotential`,
  `DiscreteConformal.strictConvexOn_euclidCalabiPotential_on_hyperplane`,
  `DiscreteConformal.hyperSurfaceCurvature_injective`,
  `DiscreteConformal.euclidSurfaceCurvature_eq_iff_exists_add_const`

## References

* Shengyu Li, Zhigang Wang, *Combinatorial Calabi flow for ideal circle pattern*,
  arXiv:2501.01678 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped ContDiff Matrix Topology

namespace DiscreteConformal

/-! ### Global Surface Jacobians, Symmetry, and Definiteness -/

section SurfaceJacobians

private lemma sum_pos_of_mem {α : Type*} {s : Finset α} {f : α → ℝ}
    (hnn : ∀ x ∈ s, 0 ≤ f x) (x₀ : α) (hx₀ : x₀ ∈ s) (hpos : 0 < f x₀) :
    0 < ∑ x ∈ s, f x :=
  lt_of_lt_of_le hpos (Finset.single_le_sum hnn hx₀)

private lemma sum_neg_of_mem {α : Type*} {s : Finset α} {f : α → ℝ}
    (hnp : ∀ x ∈ s, f x ≤ 0) (x₀ : α) (hx₀ : x₀ ∈ s) (hneg : f x₀ < 0) :
    ∑ x ∈ s, f x < 0 :=
  neg_pos.mp <| by
    rw [← Finset.sum_neg_distrib]
    exact sum_pos_of_mem (fun x hx ↦ neg_nonneg.mpr (hnp x hx)) x₀ hx₀ (neg_pos.mpr hneg)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Global hyperbolic curvature-variation Jacobian matrix
$L^H_{ij}(u) = \frac{\partial K_i^H}{\partial u_j}(u) = \sum_{f \ni i, j} (L_f^H(u))_{ij}$
assembled by summing single-triangle Jacobians over all triangular faces of `T`. -/
noncomputable def hyperSurfaceJacobian (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ∑ f ∈ T.faces.attach, ∑ a : Fin 3, ∑ b : Fin 3,
    if faceVerts f.val (T.face_card f.val f.property) a = i ∧
        faceVerts f.val (T.face_card f.val f.property) b = j then
      hyperTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) ε)
        (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
        (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b
    else 0

lemma hyperSurfaceJacobian_apply (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) (i j : V) :
    hyperSurfaceJacobian T ε η u i j =
      ∑ f ∈ T.faces.attach, ∑ a : Fin 3, ∑ b : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i ∧
            faceVerts f.val (T.face_card f.val f.property) b = j then
          hyperTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) ε)
            (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b
        else 0 := rfl

/-- Global Euclidean curvature-variation Jacobian matrix
$L^E_{ij}(u) = \frac{\partial K_i^E}{\partial u_j}(u) = \sum_{f \ni i, j} (L_f^E(u))_{ij}$
assembled by summing single-triangle Jacobians over all triangular faces of `T`. -/
noncomputable def euclidSurfaceJacobian (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ∑ f ∈ T.faces.attach, ∑ a : Fin 3, ∑ b : Fin 3,
    if faceVerts f.val (T.face_card f.val f.property) a = i ∧
        faceVerts f.val (T.face_card f.val f.property) b = j then
      euclidTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) ε)
        (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
        (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b
    else 0

lemma euclidSurfaceJacobian_apply (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) (i j : V) :
    euclidSurfaceJacobian T ε η u i j =
      ∑ f ∈ T.faces.attach, ∑ a : Fin 3, ∑ b : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i ∧
            faceVerts f.val (T.face_card f.val f.property) b = j then
          euclidTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) ε)
            (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b
        else 0 := rfl

private lemma sum_faces_isSymm (T : TriangulatedSurface V)
    (F : {f // f ∈ T.faces} → Matrix (Fin 3) (Fin 3) ℝ) (hF : ∀ f, (F f).IsSymm) :
    (Matrix.of fun i j ↦ ∑ f ∈ T.faces.attach, ∑ a : Fin 3, ∑ b : Fin 3,
      if faceVerts f.val (T.face_card f.val f.property) a = i ∧
          faceVerts f.val (T.face_card f.val f.property) b = j then F f a b else 0).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h₁ : faceVerts f.val (T.face_card f.val f.property) a = j ∧
      faceVerts f.val (T.face_card f.val f.property) b = i
  · simp [h₁, (hF f).apply a b]
  · have h₂ : ¬ (faceVerts f.val (T.face_card f.val f.property) b = i ∧
        faceVerts f.val (T.face_card f.val f.property) a = j) := fun h ↦ h₁ ⟨h.2, h.1⟩
    simp [h₁, h₂]

/-- Symmetry of the global hyperbolic surface Jacobian matrix. -/
theorem hyperSurfaceJacobian_isSymm (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) : (hyperSurfaceJacobian T ε η u).IsSymm :=
  sum_faces_isSymm T _ fun _ ↦ hyperTriJacobian_isSymm _ _ _

/-- Symmetry of the global Euclidean surface Jacobian matrix. -/
theorem euclidSurfaceJacobian_isSymm (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) : (euclidSurfaceJacobian T ε η u).IsSymm :=
  sum_faces_isSymm T _ fun _ ↦ euclidTriJacobian_isSymm _ _ _

private lemma face_quadForm_sum (g : Fin 3 ↪ V) (M : Matrix (Fin 3) (Fin 3) ℝ) (x : V → ℝ) :
    (∑ i : V, ∑ j : V, x i * ((∑ a : Fin 3, ∑ b : Fin 3,
      if g a = i ∧ g b = j then M a b else 0) * x j)) =
    dotProduct (triVert g x) (M.mulVec (triVert g x)) := by
  have h1 : (∑ i : V, ∑ j : V, x i * ((∑ a : Fin 3, ∑ b : Fin 3,
      if g a = i ∧ g b = j then M a b else 0) * x j)) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : V, ∑ j : V,
        x i * ((if g a = i ∧ g b = j then M a b else 0) * x j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans ?_
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
  rw [h1]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (g a) (fun i _ hi ↦ by
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]])
      (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (g b) (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [triVert_apply]

private lemma sum_faces_quadForm (T : TriangulatedSurface V)
    (F : {f // f ∈ T.faces} → Matrix (Fin 3) (Fin 3) ℝ) (x : V → ℝ) :
    dotProduct x ((Matrix.of fun i j ↦ ∑ f ∈ T.faces.attach, ∑ a : Fin 3, ∑ b : Fin 3,
      if faceVerts f.val (T.face_card f.val f.property) a = i ∧
          faceVerts f.val (T.face_card f.val f.property) b = j then F f a b else 0).mulVec x) =
      ∑ f ∈ T.faces.attach,
        dotProduct (triVert (faceVerts f.val (T.face_card f.val f.property)) x)
          ((F f).mulVec (triVert (faceVerts f.val (T.face_card f.val f.property)) x)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  have hrow : ∀ i : V,
      x i * ∑ j : V, (∑ f ∈ T.faces.attach, ∑ a : Fin 3, ∑ b : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i ∧
            faceVerts f.val (T.face_card f.val f.property) b = j then F f a b else 0) * x j =
      ∑ f ∈ T.faces.attach, ∑ j : V, x i * ((∑ a : Fin 3, ∑ b : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i ∧
            faceVerts f.val (T.face_card f.val f.property) b = j then
          F f a b else 0) * x j) := fun i ↦ by
    simp_rw [Finset.sum_mul (s := T.faces.attach)]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hrow]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ ↦
    face_quadForm_sum (faceVerts f.val (T.face_card f.val f.property)) (F f) x

/-- Face quadratic-form decomposition of `hyperSurfaceJacobian`. -/
theorem hyperSurfaceJacobian_quadForm (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u x : V → ℝ) :
    dotProduct x ((hyperSurfaceJacobian T ε η u).mulVec x) =
      ∑ f ∈ T.faces.attach,
        dotProduct (triVert (faceVerts f.val (T.face_card f.val f.property)) x)
          ((hyperTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) ε)
            (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (triVert (faceVerts f.val (T.face_card f.val f.property)) u)).mulVec
            (triVert (faceVerts f.val (T.face_card f.val f.property)) x)) :=
  sum_faces_quadForm T _ x

/-- Face quadratic-form decomposition of `euclidSurfaceJacobian`. -/
theorem euclidSurfaceJacobian_quadForm (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u x : V → ℝ) :
    dotProduct x ((euclidSurfaceJacobian T ε η u).mulVec x) =
      ∑ f ∈ T.faces.attach,
        dotProduct (triVert (faceVerts f.val (T.face_card f.val f.property)) x)
          ((euclidTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) ε)
            (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (triVert (faceVerts f.val (T.face_card f.val f.property)) u)).mulVec
            (triVert (faceVerts f.val (T.face_card f.val f.property)) x)) :=
  sum_faces_quadForm T _ x

/-- Strict positive definiteness of the global hyperbolic surface Jacobian
$L^H(u)$ under generalized Thurston circle-packing weights and $u \in \mathbb{R}_-^V$. -/
theorem hyperSurfaceJacobian_posDef {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    (hyperSurfaceJacobian T (fun _ ↦ 1) η u).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hyperSurfaceJacobian_isSymm T (fun _ ↦ 1) η u, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [hyperSurfaceJacobian_quadForm]
  have hne_pt : ∃ v₀ : V, x v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨v₀, hv₀⟩ := hne_pt
  obtain ⟨f₀, hf₀, _⟩ := T.vertex_in_face v₀
  have hface_nn : ∀ f ∈ T.faces.attach,
      0 ≤ dotProduct (triVert (faceVerts f.val (T.face_card f.val f.property)) x)
        ((hyperTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) (fun _ ↦ 1))
          (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
          (triVert (faceVerts f.val (T.face_card f.val f.property)) u)).mulVec
          (triVert (faceVerts f.val (T.face_card f.val f.property)) x)) := fun f _ ↦ by
    let g := faceVerts f.val (T.face_card f.val f.property)
    have hadm := isHyperTriAdmissible_of_thurston
      (fun k ↦ hη _ (face_triEdge_mem_edges T f.property k))
      (hS.hyperTriStructCond f.property g (image_faceVerts f.val _))
      (u := triVert g u) (fun a ↦ hu (g a))
    have hpd := hyperTriJacobian_posDef
      (hS.hyperTriStructCond f.property g (image_faceVerts f.val _)) hadm
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpd.posSemidef).2 (triVert g x)
    simpa [star_trivial] using hnn
  refine sum_pos_of_mem hface_nn ⟨f₀, hf₀⟩ (Finset.mem_attach T.faces ⟨f₀, hf₀⟩) ?_
  let g₀ := faceVerts f₀ (T.face_card f₀ hf₀)
  have hadm₀ := isHyperTriAdmissible_of_thurston
    (fun k ↦ hη _ (face_triEdge_mem_edges T hf₀ k))
    (hS.hyperTriStructCond hf₀ g₀ (image_faceVerts f₀ _))
    (u := triVert g₀ u) (fun a ↦ hu (g₀ a))
  have hpd₀ := hyperTriJacobian_posDef
    (hS.hyperTriStructCond hf₀ g₀ (image_faceVerts f₀ _)) hadm₀
  have hx₀_ne : triVert g₀ x ≠ 0 := by
    have hmem : v₀ ∈ Finset.univ.image g₀ := by rwa [image_faceVerts]
    obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp hmem
    intro hzero
    exact hv₀ (ha₀ ▸ congrFun hzero a₀)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd₀).2 hx₀_ne
  simpa [star_trivial] using hpos

/-- Positive semi-definiteness of the global Euclidean surface Jacobian $L^E(u)$. -/
theorem euclidSurfaceJacobian_posSemidef {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (u : V → ℝ) :
    (euclidSurfaceJacobian T (fun _ ↦ 1) η u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨euclidSurfaceJacobian_isSymm T (fun _ ↦ 1) η u, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [euclidSurfaceJacobian_quadForm]
  refine Finset.sum_nonneg fun f _ ↦ ?_
  let g := faceVerts f.val (T.face_card f.val f.property)
  have hadm := isEuclidTriAdmissible_of_thurston
    (fun k ↦ hη _ (face_triEdge_mem_edges T f.property k))
    (hS.euclidTriStructCond f.property g (image_faceVerts f.val _))
    (triVert g u)
  have hpsd := euclidTriJacobian_posSemidef
    (hS.euclidTriStructCond f.property g (image_faceVerts f.val _)) hadm
  simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (triVert g x)

/-- The all-ones vector $\mathbf{1}$ lies in the kernel of `euclidSurfaceJacobian`. -/
theorem euclidSurfaceJacobian_mulVec_one (T : TriangulatedSurface V) (ε : V → ℝ)
    (η : Sym2 V → ℝ) (u : V → ℝ) :
    (euclidSurfaceJacobian T ε η u).mulVec (fun _ ↦ 1) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, euclidSurfaceJacobian_apply, mul_one, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  let g := faceVerts f.val (T.face_card f.val f.property)
  rw [Finset.sum_comm]
  have hswap : (∑ a : Fin 3, ∑ j : V, ∑ b : Fin 3,
      if g a = i ∧ g b = j then
        euclidTriJacobian (triVert g ε) (triEdge g η) (triVert g u) a b
      else 0) =
    ∑ a : Fin 3, if g a = i then
      ∑ b : Fin 3, euclidTriJacobian (triVert g ε) (triEdge g η) (triVert g u) a b else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    by_cases ha : g a = i
    · simp only [ha, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp
    · simp [ha]
  rw [hswap]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  split_ifs with ha
  · have h1 := congrFun (euclidTriJacobian_mulVec_one (triVert g ε) (triEdge g η) (triVert g u)) a
    simpa [Matrix.mulVec, dotProduct] using h1
  · rfl

/-- Strict positive definiteness of `euclidSurfaceJacobian` restricted to nonzero vectors in
`zeroSumSubspace V` ($\sum_{i \in V} x_i = 0$, $x \ne 0$). -/
theorem euclidSurfaceJacobian_quadForm_pos_of_mem_zeroSumSubspace {T : TriangulatedSurface V}
    {η : Sym2 V → ℝ} (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1)
    (hS : IsStructCond T (fun _ ↦ 1) η) (u : V → ℝ)
    {x : V → ℝ} (hx_sum : x ∈ zeroSumSubspace V) (hx_ne : x ≠ 0) :
    0 < dotProduct x ((euclidSurfaceJacobian T (fun _ ↦ 1) η u).mulVec x) := by
  have hnot_const : ¬ ∃ c : ℝ, x = fun _ ↦ c := by
    rintro ⟨c, rfl⟩
    have hsum : ∑ _i : V, c = 0 := hx_sum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_eq_zero] at hsum
    have hne_card : (Fintype.card V : ℝ) ≠ 0 := by
      have := T.connected.nonempty
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rcases hsum with h0 | rfl
    · exact absurd h0 hne_card
    · exact hx_ne rfl
  have hex_edge : ∃ i j : V, s(i, j) ∈ T.edges ∧ x i ≠ x j := by
    by_contra hall; push Not at hall
    obtain ⟨c, hc⟩ := T.exists_const_of_eq_on_edges x fun i j hij ↦ hall i j hij
    exact hnot_const ⟨c, funext hc⟩
  obtain ⟨i, j, hijE, hxij⟩ := hex_edge
  obtain ⟨f₀, hf₀, hsub₀⟩ := T.exists_face_of_mem_edges hijE
  rw [euclidSurfaceJacobian_quadForm]
  have hface_nn : ∀ f ∈ T.faces.attach,
      0 ≤ dotProduct (triVert (faceVerts f.val (T.face_card f.val f.property)) x)
        ((euclidTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) (fun _ ↦ 1))
          (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
          (triVert (faceVerts f.val (T.face_card f.val f.property)) u)).mulVec
          (triVert (faceVerts f.val (T.face_card f.val f.property)) x)) := fun f _ ↦ by
    let g := faceVerts f.val (T.face_card f.val f.property)
    have hadm := isEuclidTriAdmissible_of_thurston
      (fun k ↦ hη _ (face_triEdge_mem_edges T f.property k))
      (hS.euclidTriStructCond f.property g (image_faceVerts f.val _))
      (triVert g u)
    have hpsd := euclidTriJacobian_posSemidef
      (hS.euclidTriStructCond f.property g (image_faceVerts f.val _)) hadm
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (triVert g x)
  refine sum_pos_of_mem hface_nn ⟨f₀, hf₀⟩ (Finset.mem_attach T.faces ⟨f₀, hf₀⟩) ?_
  let g₀ := faceVerts f₀ (T.face_card f₀ hf₀)
  have hadm₀ := isEuclidTriAdmissible_of_thurston
    (fun k ↦ hη _ (face_triEdge_mem_edges T hf₀ k))
    (hS.euclidTriStructCond hf₀ g₀ (image_faceVerts f₀ _))
    (triVert g₀ u)
  have hnot_const₀ : ∃ a b : Fin 3, triVert g₀ x a ≠ triVert g₀ x b := by
    have hmi : i ∈ Finset.univ.image g₀ := by
      rw [image_faceVerts]; exact hsub₀ i (Sym2.mem_mk_left i j)
    have hmj : j ∈ Finset.univ.image g₀ := by
      rw [image_faceVerts]; exact hsub₀ j (Sym2.mem_mk_right i j)
    obtain ⟨ai, _, hai⟩ := Finset.mem_image.mp hmi
    obtain ⟨aj, _, haj⟩ := Finset.mem_image.mp hmj
    exact ⟨ai, aj, by simp [triVert_apply, hai, haj, hxij]⟩
  exact euclidTriJacobian_quadForm_pos_of_not_const
    (hS.euclidTriStructCond hf₀ g₀ (image_faceVerts f₀ _)) hadm₀ hnot_const₀

/-! ### Off-Diagonal Signs, Diagonal Positivity, and Glickenstein--Thomas Boundary Estimate -/

lemma hyperSurfaceJacobian_offDiag_eq_zero_of_not_mem_edges (T : TriangulatedSurface V)
    (ε : V → ℝ) (η : Sym2 V → ℝ) (u : V → ℝ) {i j : V} (hij : i ≠ j)
    (he : s(i, j) ∉ T.edges) :
    hyperSurfaceJacobian T ε η u i j = 0 := by
  rw [hyperSurfaceJacobian_apply]
  refine Finset.sum_eq_zero fun f _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  split_ifs with h
  · exfalso
    apply he
    rw [← h.1, ← h.2]
    exact T.edge_mem_of_face f.val f.property _ (faceVerts_mem f.val _ a) _
      (faceVerts_mem f.val _ b) (fun hab ↦ hij (by rw [← h.1, ← h.2, hab]))
  · rfl

/-- Under generalized Thurston circle-packing weights and $u \in \mathbb{R}_-^V$, all off-diagonal
entries of `hyperSurfaceJacobian` are nonpositive ($L^H_{ij}(u) \le 0$ for $i \ne j$). -/
theorem hyperSurfaceJacobian_offDiag_nonpos {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) {i j : V} (hij : i ≠ j) :
    hyperSurfaceJacobian T (fun _ ↦ 1) η u i j ≤ 0 := by
  rw [hyperSurfaceJacobian_apply]
  refine Finset.sum_nonpos fun f _ ↦ Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦ ?_
  split_ifs with h
  · have hab : a ≠ b := fun heq ↦ hij (h.1 ▸ h.2 ▸ congrArg _ heq)
    let g := faceVerts f.val (T.face_card f.val f.property)
    exact hyperTriJacobian_offDiag_nonpos_of_thurston
      (fun k ↦ hη _ (face_triEdge_mem_edges T f.property k))
      (hS.hyperTriStructCond f.property g (image_faceVerts f.val _))
      (fun c ↦ hu (g c)) hab
  · exact le_rfl

/-- Under strictly sub-tangential Thurston circle-packing weights ($\eta(e) \in (-1, 1)$) and
$u \in \mathbb{R}_-^V$, adjacent off-diagonal entries of `hyperSurfaceJacobian` are strictly
negative ($L^H_{ij}(u) < 0$ whenever $\{i, j\} \in E$). -/
theorem hyperSurfaceJacobian_offDiag_neg_of_adj {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e < 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) {i j : V} (he : s(i, j) ∈ T.edges) :
    hyperSurfaceJacobian T (fun _ ↦ 1) η u i j < 0 := by
  have hij : i ≠ j := T.ne_of_mem_edges he
  have hη' : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1 := fun e heE ↦ ⟨(hη e heE).1, (hη e heE).2.le⟩
  have hnp : ∀ (f : {f // f ∈ T.faces}) (a b : Fin 3),
      (if faceVerts f.val (T.face_card f.val f.property) a = i ∧
          faceVerts f.val (T.face_card f.val f.property) b = j then
        hyperTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) (fun _ ↦ 1))
          (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
          (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b else 0) ≤ 0 := by
    intro f a b; split_ifs with h
    · have hab : a ≠ b := fun heq ↦ hij (h.1 ▸ h.2 ▸ congrArg _ heq)
      let g := faceVerts f.val (T.face_card f.val f.property)
      exact hyperTriJacobian_offDiag_nonpos_of_thurston
        (fun k ↦ hη' _ (face_triEdge_mem_edges T f.property k))
        (hS.hyperTriStructCond f.property g (image_faceVerts f.val _)) (fun c ↦ hu (g c)) hab
    · exact le_rfl
  obtain ⟨f₀, hf₀, hsub₀⟩ := T.exists_face_of_mem_edges he
  let g₀ := faceVerts f₀ (T.face_card f₀ hf₀)
  have hmi : i ∈ Finset.univ.image g₀ := by
    rw [image_faceVerts]; exact hsub₀ i (Sym2.mem_mk_left i j)
  have hmj : j ∈ Finset.univ.image g₀ := by
    rw [image_faceVerts]; exact hsub₀ j (Sym2.mem_mk_right i j)
  obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp hmi
  obtain ⟨b₀, _, hb₀⟩ := Finset.mem_image.mp hmj
  have hab₀ : a₀ ≠ b₀ := fun heq ↦ hij (ha₀ ▸ hb₀ ▸ congrArg g₀ heq)
  rw [hyperSurfaceJacobian_apply]
  refine sum_neg_of_mem (fun f _ ↦ Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b _ ↦
      hnp f a b) ⟨f₀, hf₀⟩ (Finset.mem_attach T.faces ⟨f₀, hf₀⟩) ?_
  refine sum_neg_of_mem (fun a _ ↦ Finset.sum_nonpos fun b _ ↦ hnp ⟨f₀, hf₀⟩ a b)
    a₀ (Finset.mem_univ a₀) ?_
  refine sum_neg_of_mem (fun b _ ↦ hnp ⟨f₀, hf₀⟩ a₀ b) b₀ (Finset.mem_univ b₀) ?_
  rw [ite_eq_left ⟨ha₀, hb₀⟩]
  exact hyperTriJacobian_offDiag_neg_of_thurston_lt_one
    (fun k ↦ hη _ (face_triEdge_mem_edges T hf₀ k))
    (hS.hyperTriStructCond hf₀ g₀ (image_faceVerts f₀ _)) (fun c ↦ hu (g₀ c)) hab₀

/-- Every diagonal entry $L^H_{ii}(u)$ of `hyperSurfaceJacobian` is strictly positive. -/
theorem hyperSurfaceJacobian_diag_pos {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) (i : V) :
    0 < hyperSurfaceJacobian T (fun _ ↦ 1) η u i i := by
  have hpd := hyperSurfaceJacobian_posDef hη hS hu
  have hne : (Pi.single i (1 : ℝ) : V → ℝ) ≠ 0 := fun h0 ↦ by
    have h0i := congrFun h0 i; simp at h0i
  have h := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
  simpa [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply] using h

private lemma sum_univ_face_matrix (g : Fin 3 ↪ V) (M : Matrix (Fin 3) (Fin 3) ℝ)
    {i : V} {a₀ : Fin 3} (ha₀ : g a₀ = i) :
    (∑ j : V, ∑ a : Fin 3, ∑ b : Fin 3, if g a = i ∧ g b = j then M a b else 0) =
      ∑ b : Fin 3, M a₀ b := by
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single a₀ (fun a _ ha ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero
    fun b _ ↦ ite_eq_right fun h ↦ absurd (g.injective (h.1.trans ha₀.symm)) ha)
    (fun h ↦ absurd (Finset.mem_univ a₀) h)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [Finset.sum_eq_single (g b) (fun j _ hj ↦ ite_eq_right fun h ↦ hj h.2.symm)
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left ⟨ha₀, rfl⟩]

private lemma sum_univ_erase_face_matrix (g : Fin 3 ↪ V) (M : Matrix (Fin 3) (Fin 3) ℝ)
    {i : V} {a₀ : Fin 3} (ha₀ : g a₀ = i) :
    (∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3, ∑ b : Fin 3,
        if g a = i ∧ g b = j then M a b else 0) =
      ∑ b ∈ Finset.univ.erase a₀, M a₀ b := by
  have hsub := Finset.add_sum_erase Finset.univ
    (fun j ↦ ∑ a : Fin 3, ∑ b : Fin 3, if g a = i ∧ g b = j then M a b else 0) (Finset.mem_univ i)
  have htot := sum_univ_face_matrix g M ha₀
  have hdiag : (∑ a : Fin 3, ∑ b : Fin 3, if g a = i ∧ g b = i then M a b else 0) = M a₀ a₀ := by
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single a₀]
      · exact ite_eq_left ⟨ha₀, ha₀⟩
      · intro b _ hb; exact ite_eq_right fun h ↦ absurd (g.injective (h.2.trans ha₀.symm)) hb
      · intro h; exact absurd (Finset.mem_univ a₀) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦
        absurd (g.injective (h.1.trans ha₀.symm)) ha
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have h3 := Finset.add_sum_erase Finset.univ (fun b ↦ M a₀ b) (Finset.mem_univ a₀)
  linarith

private lemma min_one_add_mul_cosh_sub_one_le_hyperCoshEdgeLen {η u : Fin 3 → ℝ}
    (hu : ∀ a, u a < 0) {k : Fin 3} (hηk : -1 < η k ∧ η k ≤ 1) :
    min 1 (1 + η k) * Real.cosh (hyperRadiusOfU (u (triNext k))) - 1 ≤
      hyperCoshEdgeLen (fun _ ↦ 1) η u k - 1 := by
  rw [hyperCoshEdgeLen_one_eq_radius hu k]
  set ri := hyperRadiusOfU (u (triNext k))
  set rj := hyperRadiusOfU (u (triPrev k))
  have hri : 0 < ri := hyperRadiusOfU_pos (hu _)
  have hrj : 0 < rj := hyperRadiusOfU_pos (hu _)
  have hCi : 0 < Real.cosh ri := Real.cosh_pos ri
  have hCj : 1 ≤ Real.cosh rj := Real.one_le_cosh rj
  have hSi : 0 ≤ Real.sinh ri := (Real.sinh_pos_iff.mpr hri).le
  have hSj : 0 ≤ Real.sinh rj := (Real.sinh_pos_iff.mpr hrj).le
  have hSCi : Real.sinh ri ≤ Real.cosh ri := (Real.sinh_lt_cosh ri).le
  have hSCj : Real.sinh rj ≤ Real.cosh rj := (Real.sinh_lt_cosh rj).le
  rcases le_or_gt 0 (η k) with hnonneg | hneg
  · rw [min_eq_left (by linarith), one_mul]
    have hCi_le : Real.cosh ri ≤ Real.cosh ri * Real.cosh rj :=
      le_mul_of_one_le_right hCi.le hCj
    linarith [mul_nonneg hnonneg (mul_nonneg hSi hSj)]
  · rw [min_eq_right (by linarith)]
    have hp : 0 < 1 + η k := by linarith
    have hCi_le : Real.cosh ri ≤ Real.cosh ri * Real.cosh rj :=
      le_mul_of_one_le_right hCi.le hCj
    have hprod : Real.sinh ri * Real.sinh rj ≤ Real.cosh ri * Real.cosh rj :=
      mul_le_mul hSCi hSCj hSj hCi.le
    nlinarith [mul_le_mul_of_nonneg_left hCi_le hp.le, mul_le_mul_of_nonpos_left hprod hneg.le]

private noncomputable def faceVertIdx {W : Type*} [DecidableEq W] (f : Finset W)
    (hf : f.card = 3) (i : W) (hi : i ∈ f) : Fin 3 :=
  Classical.choose (Finset.mem_image.mp ((image_faceVerts f hf).symm ▸ hi))

private lemma faceVerts_faceVertIdx {W : Type*} [DecidableEq W] (f : Finset W)
    (hf : f.card = 3) (i : W) (hi : i ∈ f) :
    faceVerts f hf (faceVertIdx f hf i hi) = i :=
  (Classical.choose_spec (Finset.mem_image.mp ((image_faceVerts f hf).symm ▸ hi))).2

private lemma triNext_or_triPrev_of_ne {a₀ b : Fin 3} (hba₀ : b ≠ a₀) :
    triNext (triOther a₀ b) = a₀ ∨ triPrev (triOther a₀ b) = a₀ := by
  fin_cases a₀ <;> fin_cases b <;> first | exact absurd rfl hba₀ | decide

/-- **Glickenstein--Thomas boundary slope estimate**: for any $\rho > 1$ and vertex $i \in V$,
there exists $M > 0$ such that whenever $r_i = \mathrm{hyperSurfaceRadiusOfU}(u)_i > M$,
$$\rho \sum_{j \sim i} L^H_{ji}(u) + (\rho - 1) L^H_{ii}(u) > 0.$$ -/
theorem exists_radius_hyperSurfaceJacobian_bound {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e < 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (i : V) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ M > 0, ∀ u ∈ hyperSurfaceUDom V, M < hyperSurfaceRadiusOfU u i →
      0 < ρ * (∑ j ∈ Finset.univ.filter (fun j ↦ s(i, j) ∈ T.edges),
            hyperSurfaceJacobian T (fun _ ↦ 1) η u j i) +
          (ρ - 1) * hyperSurfaceJacobian T (fun _ ↦ 1) η u i i := by
  obtain ⟨f₀, hf₀, hif₀⟩ := T.vertex_in_face i
  have he_ne : T.edges.Nonempty := T.edges_nonempty
  set c_min : ℝ := T.edges.inf' he_ne (fun e ↦ min 1 (1 + η e))
  have hc_min_pos : 0 < c_min := by
    obtain ⟨e, he, hce⟩ := Finset.exists_mem_eq_inf' he_ne (fun e ↦ min 1 (1 + η e))
    change 0 < T.edges.inf' he_ne (fun e ↦ min 1 (1 + η e))
    rw [hce]
    exact lt_min zero_lt_one (by linarith [(hη e he).1])
  have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  set B : ℝ := 2 * ((1 / (ρ - 1) + 1) / c_min)
  have hB_pos : 0 < B := by positivity
  set M : ℝ := max 1 (Real.log B) + 1
  refine ⟨M, by linarith [le_max_left (1 : ℝ) (Real.log B)], fun u hu hrM ↦ ?_⟩
  have hB_lt_exp : B < Real.exp (hyperSurfaceRadiusOfU u i) := by
    rw [← Real.exp_log hB_pos]
    exact Real.exp_lt_exp.mpr (by linarith [le_max_right (1 : ℝ) (Real.log B)])
  have hB_lt_two_cosh : B / 2 < Real.cosh (hyperSurfaceRadiusOfU u i) := by
    have hce : Real.exp (hyperSurfaceRadiusOfU u i) ≤
        2 * Real.cosh (hyperSurfaceRadiusOfU u i) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-hyperSurfaceRadiusOfU u i)]
    linarith
  have hc_min_step : 1 < (ρ - 1) * (c_min * Real.cosh (hyperSurfaceRadiusOfU u i) - 1) := by
    have h1 : 1 / (ρ - 1) + 1 < c_min * Real.cosh (hyperSurfaceRadiusOfU u i) := by
      have hmul := mul_lt_mul_of_pos_left hB_lt_two_cosh hc_min_pos
      have hB2 : c_min * (B / 2) = 1 / (ρ - 1) + 1 := by
        dsimp [B]; field_simp [hc_min_pos.ne']
      linarith
    have hmul2 := mul_lt_mul_of_pos_left
      (show 1 / (ρ - 1) < c_min * Real.cosh (hyperSurfaceRadiusOfU u i) - 1 by linarith) hρ1
    rwa [mul_one_div_cancel hρ1.ne'] at hmul2
  have hsym : ∑ j ∈ Finset.univ.filter (fun j ↦ s(i, j) ∈ T.edges),
      hyperSurfaceJacobian T (fun _ ↦ 1) η u j i =
      ∑ j ∈ Finset.univ.erase i, hyperSurfaceJacobian T (fun _ ↦ 1) η u i j := by
    rw [← Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
      ⟨(T.ne_of_mem_edges (Finset.mem_filter.mp hj).2).symm, Finset.mem_univ j⟩)]
    · exact Finset.sum_congr rfl fun j _ ↦
        (hyperSurfaceJacobian_isSymm T (fun _ ↦ 1) η u).apply i j
    · intro j hj hnot
      exact hyperSurfaceJacobian_offDiag_eq_zero_of_not_mem_edges T _ _ _
        (Finset.ne_of_mem_erase hj).symm
        (fun he ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, he⟩))
  rw [hsym, show ρ * (∑ j ∈ Finset.univ.erase i, hyperSurfaceJacobian T (fun _ ↦ 1) η u i j) +
      (ρ - 1) * hyperSurfaceJacobian T (fun _ ↦ 1) η u i i =
      (ρ - 1) * (∑ j : V, hyperSurfaceJacobian T (fun _ ↦ 1) η u i j) +
        ∑ j ∈ Finset.univ.erase i, hyperSurfaceJacobian T (fun _ ↦ 1) η u i j by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring]
  let faceTerm : {f // f ∈ T.faces} → ℝ := fun f ↦
    if hi : i ∈ f.val then
      let g := faceVerts f.val (T.face_card f.val f.property)
      let a₀ := faceVertIdx f.val (T.face_card f.val f.property) i hi
      ∑ b ∈ Finset.univ.erase a₀,
        (-hyperTriJacobian (triVert g (fun _ ↦ 1)) (triEdge g η) (triVert g u) a₀ b) *
          ((ρ - 1) * (hyperCoshEdgeLen (fun _ ↦ 1) (triEdge g η) (triVert g u)
            (triOther a₀ b) - 1) - 1)
    else 0
  have hface_term : ∀ f : {f // f ∈ T.faces},
      (ρ - 1) * (∑ j : V, ∑ a : Fin 3, ∑ b : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i ∧
            faceVerts f.val (T.face_card f.val f.property) b = j then
          hyperTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) (fun _ ↦ 1))
            (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b else 0) +
      (∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3, ∑ b : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i ∧
            faceVerts f.val (T.face_card f.val f.property) b = j then
          hyperTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) (fun _ ↦ 1))
            (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b else 0) =
        faceTerm f := by
    intro f
    let g := faceVerts f.val (T.face_card f.val f.property)
    dsimp only [faceTerm]
    by_cases hi : i ∈ f.val
    · rw [dite_eq_left hi]
      set a₀ := faceVertIdx f.val (T.face_card f.val f.property) i hi
      have ha₀ : g a₀ = i := faceVerts_faceVertIdx f.val _ i hi
      rw [sum_univ_face_matrix g _ ha₀, sum_univ_erase_face_matrix g _ ha₀,
        hyperTriJacobian_rowSum_eq_sum_offDiag, Finset.mul_sum, ← Finset.sum_add_distrib]
      have htri1 : triVert g (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ 1 := rfl
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show hyperCoshEdgeLen (triVert g (fun _ ↦ 1)) (triEdge g η) (triVert g u)
          (triOther a₀ b) = hyperCoshEdgeLen (fun _ ↦ 1) (triEdge g η) (triVert g u)
          (triOther a₀ b) by rw [htri1]]
      ring
    · rw [dite_eq_right hi]
      have h0 : ∀ j : V, (∑ a : Fin 3, ∑ b : Fin 3,
          if faceVerts f.val (T.face_card f.val f.property) a = i ∧
              faceVerts f.val (T.face_card f.val f.property) b = j then
            hyperTriJacobian (triVert (faceVerts f.val (T.face_card f.val f.property)) (fun _ ↦ 1))
              (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
              (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b else 0) = 0 := by
        intro j
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ite_eq_right ?_
        intro h
        exact hi (h.1 ▸ faceVerts_mem f.val _ a)
      simp only [h0, Finset.sum_const_zero, mul_zero, add_zero]
  have htotal : (ρ - 1) * (∑ j : V, hyperSurfaceJacobian T (fun _ ↦ 1) η u i j) +
      ∑ j ∈ Finset.univ.erase i, hyperSurfaceJacobian T (fun _ ↦ 1) η u i j =
      ∑ f ∈ T.faces.attach, faceTerm f := by
    simp only [hyperSurfaceJacobian_apply]
    conv_lhs => arg 1; arg 2; rw [Finset.sum_comm]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ hface_term f
  rw [htotal]
  have hface_pos : ∀ f : {f // f ∈ T.faces}, ∀ hi : i ∈ f.val, 0 < faceTerm f := by
    intro f hi
    dsimp only [faceTerm]
    rw [dite_eq_left hi]
    let g := faceVerts f.val (T.face_card f.val f.property)
    set a₀ := faceVertIdx f.val (T.face_card f.val f.property) i hi
    have ha₀ : g a₀ = i := faceVerts_faceVertIdx f.val _ i hi
    have hne_erase : (Finset.univ.erase a₀).Nonempty := ⟨triNext a₀, Finset.mem_erase.mpr
      ⟨triNext_ne_self a₀, Finset.mem_univ _⟩⟩
    refine Finset.sum_pos (fun b hb ↦ ?_) hne_erase
    have hba₀ : b ≠ a₀ := Finset.ne_of_mem_erase hb
    have hneg_off :
        0 < -hyperTriJacobian (triVert g (fun _ ↦ 1)) (triEdge g η) (triVert g u) a₀ b :=
      neg_pos.mpr (hyperTriJacobian_offDiag_neg_of_thurston_lt_one
        (fun k ↦ hη _ (face_triEdge_mem_edges T f.property k))
        (hS.hyperTriStructCond f.property g (image_faceVerts f.val _))
        (fun c ↦ hu (g c)) hba₀.symm)
    set k := triOther a₀ b
    have hnext_eq : triNext k = a₀ ∨ triPrev k = a₀ := triNext_or_triPrev_of_ne hba₀
    have hc_ge : c_min * Real.cosh (hyperSurfaceRadiusOfU u i) - 1 ≤
        hyperCoshEdgeLen (fun _ ↦ 1) (triEdge g η) (triVert g u) k - 1 := by
      have he_mem : triEdge g id k ∈ T.edges := face_triEdge_mem_edges T f.property k
      have hmin_le : c_min ≤ min 1 (1 + triEdge g η k) :=
        Finset.inf'_le (fun e ↦ min 1 (1 + η e)) he_mem
      have hcosh_pos : 0 ≤ Real.cosh (hyperSurfaceRadiusOfU u i) := (Real.cosh_pos _).le
      rcases hnext_eq with hn | hp
      · have h1 := min_one_add_mul_cosh_sub_one_le_hyperCoshEdgeLen
          (η := triEdge g η) (u := triVert g u) (fun c ↦ hu (g c))
          ⟨(hη _ he_mem).1, (hη _ he_mem).2.le⟩
        rw [triVert_apply, hn, ha₀, ← hyperSurfaceRadiusOfU_apply u i] at h1
        exact le_trans (by nlinarith) h1
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap (triNext k) (triPrev k)
        have hperm := hyperCoshEdgeLen_perm σ (fun _ ↦ 1) (triEdge g η) (triVert g u) k
        have hσk : σ k = k := Equiv.swap_apply_of_ne_of_ne
          (triNext_ne_self k).symm (triPrev_ne_self k).symm
        rw [hσk] at hperm
        have hσ_next : σ (triNext k) = triPrev k := Equiv.swap_apply_left _ _
        have hσ_edge : triEdge g η (σ k) = triEdge g η k := by rw [hσk]
        have h1 := min_one_add_mul_cosh_sub_one_le_hyperCoshEdgeLen
          (η := triEdge g η ∘ σ) (u := triVert g u ∘ σ) (k := k)
          (fun c ↦ hu (g (σ c)))
          ⟨by simpa [hσk] using (hη _ he_mem).1, by simpa [hσk] using (hη _ he_mem).2.le⟩
        rw [Function.comp_apply, Function.comp_apply, triVert_apply, hσ_next, hσ_edge, hp, ha₀,
          ← hyperSurfaceRadiusOfU_apply u i,
          show (fun _ : Fin 3 ↦ (1 : ℝ)) = (fun _ ↦ 1) ∘ σ from rfl, hperm] at h1
        exact le_trans (by nlinarith) h1
    change 0 < -hyperTriJacobian (triVert g (fun _ ↦ 1)) (triEdge g η) (triVert g u) a₀ b *
      ((ρ - 1) * (hyperCoshEdgeLen (fun _ ↦ 1) (triEdge g η) (triVert g u) k - 1) - 1)
    have hmul : (ρ - 1) * (c_min * Real.cosh (hyperSurfaceRadiusOfU u i) - 1) ≤
        (ρ - 1) * (hyperCoshEdgeLen (fun _ ↦ 1) (triEdge g η) (triVert g u) k - 1) :=
      mul_le_mul_of_nonneg_left hc_ge hρ1.le
    exact mul_pos hneg_off (by linarith)
  refine sum_pos_of_mem ?_ ⟨f₀, hf₀⟩ (Finset.mem_attach T.faces ⟨f₀, hf₀⟩) ?_
  · intro f _
    by_cases hi : i ∈ f.val
    · exact (hface_pos f hi).le
    · dsimp only [faceTerm]; rw [dite_eq_right hi]
  · exact hface_pos ⟨f₀, hf₀⟩ hif₀

end SurfaceJacobians

/-! ### Fréchet Derivatives and $C^\infty$ Smoothness of Curvature and Jacobian -/

section Smoothness

private noncomputable def faceRestrictCLM {V : Type*} (g : Fin 3 ↪ V) :
    (V → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun a : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (g a)

@[simp]
private lemma faceRestrictCLM_apply {V : Type*} (g : Fin 3 ↪ V) (u : V → ℝ) :
    faceRestrictCLM g u = triVert g u := rfl

private lemma contDiff_faceRestrictCLM {V : Type*} [Fintype V] (g : Fin 3 ↪ V) {n : ℕ∞ω} :
    ContDiff ℝ n (faceRestrictCLM g) :=
  (faceRestrictCLM g).contDiff

private lemma contDiffOn_hyperVertexCosh_one (a : Fin 3) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun u : Fin 3 → ℝ ↦ hyperVertexCosh 1 (u a)) {u | ∀ c, u c < 0} :=
  fun u hu ↦ by
    have hcoord : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ v a) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).contDiff.contDiffAt
    have hexp2 : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ Real.exp (2 * v a)) u :=
      ((contDiffAt_const (c := (2 : ℝ))).mul hcoord).exp
    have h2u : 2 * u a < 0 := by linarith [hu a]
    have hd : 1 - Real.exp (2 * u a) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr h2u]
    exact (((contDiffAt_const (c := (1 : ℝ))).add hexp2).div
      ((contDiffAt_const (c := (1 : ℝ))).sub hexp2) hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by simp [hyperVertexCosh_one]) |>.contDiffWithinAt

private lemma contDiffOn_hyperVertexSinh_one (a : Fin 3) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun u : Fin 3 → ℝ ↦ hyperVertexSinh 1 (u a)) {u | ∀ c, u c < 0} :=
  fun u hu ↦ by
    have hcoord : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ v a) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a).contDiff.contDiffAt
    have hexp2 : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ Real.exp (2 * v a)) u :=
      ((contDiffAt_const (c := (2 : ℝ))).mul hcoord).exp
    have h2u : 2 * u a < 0 := by linarith [hu a]
    have hd : 1 - Real.exp (2 * u a) ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr h2u]
    exact (((contDiffAt_const (c := (2 : ℝ))).mul hcoord.exp).div
      ((contDiffAt_const (c := (1 : ℝ))).sub hexp2) hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ by simp [hyperVertexSinh_one]) |>.contDiffWithinAt

private lemma contDiffOn_hyperCoshEdgeLen_one (η : Fin 3 → ℝ) {n : ℕ∞ω} (k : Fin 3) :
    ContDiffOn ℝ n (fun u : Fin 3 → ℝ ↦ hyperCoshEdgeLen (fun _ ↦ 1) η u k)
      {u | ∀ a, u a < 0} :=
  (((contDiffOn_hyperVertexCosh_one (triNext k) (n := n)).mul
      (contDiffOn_hyperVertexCosh_one (triPrev k) (n := n))).add
    (((contDiffOn_const (c := η k)).mul
      (contDiffOn_hyperVertexSinh_one (triNext k) (n := n))).mul
      (contDiffOn_hyperVertexSinh_one (triPrev k) (n := n)))).congr fun u _ ↦ by
    simp [hyperCoshEdgeLen_def]

private lemma contDiffOn_hyperGramDet_one (η : Fin 3 → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun u : Fin 3 → ℝ ↦ hyperGramDet (fun _ ↦ 1) η u)
      {u | ∀ a, u a < 0} := by
  have hc0 := contDiffOn_hyperCoshEdgeLen_one η (n := n) 0
  have hc1 := contDiffOn_hyperCoshEdgeLen_one η (n := n) 1
  have hc2 := contDiffOn_hyperCoshEdgeLen_one η (n := n) 2
  refine (((((contDiffOn_const (c := (1 : ℝ))).add
    ((((contDiffOn_const (c := (2 : ℝ))).mul hc0).mul hc1).mul hc2)).sub
    (hc0.pow 2)).sub (hc1.pow 2)).sub (hc2.pow 2)).congr fun u _ ↦ ?_
  simp [hyperGramDet_def]

private lemma contDiffOn_hyperAngle_one (η : Fin 3 → ℝ) (i : Fin 3) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun u : Fin 3 → ℝ ↦ hyperAngle (fun _ ↦ 1) η u i)
      {u | IsHyperTriAdmissible (fun _ ↦ 1) η u} := by
  have hopen := isOpen_hyperTriAdmissible (fun _ ↦ Or.inr rfl) η
  have hsub : {u : Fin 3 → ℝ | IsHyperTriAdmissible (fun _ ↦ 1) η u} ⊆ {u | ∀ a, u a < 0} :=
    fun _ hu a ↦ hu.1 a rfl
  intro u hu
  have hc_at : ∀ k : Fin 3, ContDiffAt ℝ n (fun v ↦ hyperCoshEdgeLen (fun _ ↦ 1) η v k) u :=
    fun k ↦ ((contDiffOn_hyperCoshEdgeLen_one η (n := n) k).mono hsub).contDiffAt
      (hopen.mem_nhds hu)
  have h1 : 0 < hyperCoshEdgeLen (fun _ ↦ 1) η u (triNext i) ^ 2 - 1 := by
    nlinarith [hu.2.1 (triNext i)]
  have h2 : 0 < hyperCoshEdgeLen (fun _ ↦ 1) η u (triPrev i) ^ 2 - 1 := by
    nlinarith [hu.2.1 (triPrev i)]
  have hcos : ContDiffAt ℝ n (fun v ↦ hyperCosAngle (fun _ ↦ 1) η v i) u :=
    ((((hc_at (triNext i)).mul (hc_at (triPrev i))).sub (hc_at i)).div
      ((((hc_at (triNext i)).pow 2 |>.sub contDiffAt_const).sqrt h1.ne').mul
        (((hc_at (triPrev i)).pow 2 |>.sub contDiffAt_const).sqrt h2.ne')) (by positivity)
    ).congr_of_eventuallyEq (by
      filter_upwards [hopen.mem_nhds hu] with v hv; exact hv.hyperCosAngle_eq_coshEdge i)
  have habs := abs_lt.mp (hu.abs_hyperCosAngle_lt_one i)
  exact ((Real.contDiffAt_arccos habs.1.ne' habs.2.ne).comp u hcos).contDiffWithinAt

open scoped Matrix.Norms.Elementwise in
private lemma contDiffOn_hyperTriJacobian_one (η : Fin 3 → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (hyperTriJacobian (fun _ ↦ 1) η)
      {u | IsHyperTriAdmissible (fun _ ↦ 1) η u} := by
  have hsub : {u : Fin 3 → ℝ | IsHyperTriAdmissible (fun _ ↦ 1) η u} ⊆ {u | ∀ a, u a < 0} :=
    fun _ hu a ↦ hu.1 a rfl
  have hS : ∀ a : Fin 3, ContDiffOn ℝ n (fun u : Fin 3 → ℝ ↦ hyperVertexSinh 1 (u a))
      {u | IsHyperTriAdmissible (fun _ ↦ 1) η u} :=
    fun a ↦ (contDiffOn_hyperVertexSinh_one a (n := n)).mono hsub
  have hC : ∀ a : Fin 3, ContDiffOn ℝ n (fun u : Fin 3 → ℝ ↦ hyperVertexCosh 1 (u a))
      {u | IsHyperTriAdmissible (fun _ ↦ 1) η u} :=
    fun a ↦ (contDiffOn_hyperVertexCosh_one a (n := n)).mono hsub
  have hweight : ∀ k : Fin 3,
      ContDiffOn ℝ n (fun u ↦ hyperEdgeWeight (fun _ ↦ 1) η u k)
        {u | IsHyperTriAdmissible (fun _ ↦ 1) η u} := by
    intro k; set i := triNext k; set j := triPrev k
    have hnum : ContDiffOn ℝ n (fun u ↦ hyperEdgeWeightNum (fun _ ↦ 1) η u k)
        {u | IsHyperTriAdmissible (fun _ ↦ 1) η u} := by
      refine (((((hC k).mul ((hS i).pow 2)).mul ((hS j).pow 2)).mul
          (contDiffOn_const (c := 1 - η k ^ 2))).add
        (((((hC i).mul (hS i)).mul ((hS j).pow 2)).mul (hS k)).mul
          (contDiffOn_const (c := η j + η k * η i)))).add
        (((((hC j).mul ((hS i).pow 2)).mul (hS j)).mul (hS k)).mul
          (contDiffOn_const (c := η i + η k * η j))) |>.congr fun u _ ↦ ?_
      simp [hyperEdgeWeightNum_def, i, j, one_mul]
    have hck := (contDiffOn_hyperCoshEdgeLen_one η (n := n) k).mono hsub
    have hsqrtG := ContDiffOn.sqrt ((contDiffOn_hyperGramDet_one η (n := n)).mono hsub)
      fun _ hu ↦ hu.hyperGramDet_pos.ne'
    exact (hnum.div (((hck.pow 2).sub (contDiffOn_const (c := (1 : ℝ)))).mul hsqrtG) fun u hu ↦
      mul_ne_zero (by nlinarith [hu.2.1 k]) (Real.sqrt_pos.mpr hu.hyperGramDet_pos).ne').congr
      fun u _ ↦ by simp [hyperEdgeWeight_def]
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  simp only [hyperTriJacobian_apply]; split_ifs with hij
  · exact (((contDiffOn_hyperCoshEdgeLen_one η (n := n) (triNext i)).mono hsub).mul
        (hweight (triNext i))).add
      (((contDiffOn_hyperCoshEdgeLen_one η (n := n) (triPrev i)).mono hsub).mul
        (hweight (triPrev i)))
  · exact (hweight (triOther i j)).neg

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hasFDerivAt_surfaceCurvature_of_faces {T : TriangulatedSurface V}
    (K : (V → ℝ) → V → ℝ)
    (ang : {f // f ∈ T.faces} → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (jac : {f // f ∈ T.faces} → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (D : {f // f ∈ T.faces} → Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)
    (M : Matrix V V ℝ) {u : V → ℝ}
    (hK : ∀ v i, K v i = 2 * Real.pi - ∑ f ∈ T.faces.attach, ∑ a : Fin 3,
      if faceVerts f.val (T.face_card f.val f.property) a = i then
        ang f (faceRestrictCLM (faceVerts f.val (T.face_card f.val f.property)) v) a else 0)
    (hM : ∀ i j, M i j = ∑ f ∈ T.faces.attach, ∑ a : Fin 3, ∑ b : Fin 3,
      if faceVerts f.val (T.face_card f.val f.property) a = i ∧
          faceVerts f.val (T.face_card f.val f.property) b = j then
        jac f (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b else 0)
    (hang : ∀ (f : {f // f ∈ T.faces}) (a : Fin 3),
      HasFDerivAt (fun w : Fin 3 → ℝ ↦ ang f w a) (D f a)
        (triVert (faceVerts f.val (T.face_card f.val f.property)) u))
    (hD : ∀ (f : {f // f ∈ T.faces}) (a : Fin 3) (h : Fin 3 → ℝ),
      D f a h =
        -dotProduct (jac f (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a) h) :
    HasFDerivAt K (M.toLin'.toContinuousLinearMap) u := by
  let term : V → {f // f ∈ T.faces} → Fin 3 → (V → ℝ) → ℝ := fun i f a v ↦
    if faceVerts f.val (T.face_card f.val f.property) a = i then
      ang f (faceRestrictCLM (faceVerts f.val (T.face_card f.val f.property)) v) a else 0
  let Dterm : V → {f // f ∈ T.faces} → Fin 3 → (V → ℝ) →L[ℝ] ℝ := fun i f a ↦
    if faceVerts f.val (T.face_card f.val f.property) a = i then
      (D f a).comp (faceRestrictCLM (faceVerts f.val (T.face_card f.val f.property))) else 0
  have hd_term : ∀ i f a, HasFDerivAt (term i f a) (Dterm i f a) u := by
    intro i f a; dsimp only [term, Dterm]; split_ifs with ha
    · exact (hang f a).comp u
        (faceRestrictCLM (faceVerts f.val (T.face_card f.val f.property))).hasFDerivAt
    · exact hasFDerivAt_const (0 : ℝ) u
  have hpi : ∀ i : V, HasFDerivAt (fun v : V → ℝ ↦ K v i)
      (-(∑ f ∈ T.faces.attach, ∑ a : Fin 3, Dterm i f a)) u := by
    intro i
    have hfun : (fun v : V → ℝ ↦ K v i) = fun v ↦ 2 * Real.pi -
        ∑ f ∈ T.faces.attach, ∑ a : Fin 3, term i f a v := funext fun v ↦ hK v i
    rw [hfun]
    have hd_sum : HasFDerivAt (fun v : V → ℝ ↦ ∑ f ∈ T.faces.attach, ∑ a : Fin 3, term i f a v)
        (∑ f ∈ T.faces.attach, ∑ a : Fin 3, Dterm i f a) u :=
      HasFDerivAt.fun_sum fun f _ ↦ HasFDerivAt.fun_sum fun a _ ↦ hd_term i f a
    exact ((hasFDerivAt_const (2 * Real.pi) u).fun_sub hd_sum).congr_fderiv (zero_sub _)
  refine (hasFDerivAt_pi.mpr hpi).congr_fderiv ?_
  ext h i
  rw [ContinuousLinearMap.pi_apply, neg_apply, LinearMap.coe_toContinuousLinearMap',
    show (Matrix.toLin' M) h = M.mulVec h from rfl,
    Matrix.mulVec, dotProduct, sum_apply, ← Finset.sum_neg_distrib]
  conv_rhs => arg 2; ext j; rw [hM i j]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [sum_apply, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [Dterm]; split_ifs with ha
  · rw [ContinuousLinearMap.comp_apply, faceRestrictCLM_apply, hD, neg_neg, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (faceVerts f.val (T.face_card f.val f.property) b)]
    · split_ifs with h <;> [rw [triVert_apply, mul_comm]; exact absurd ⟨ha, rfl⟩ h]
    · intro j _ hj; split_ifs with h <;> [exact absurd h.2.symm hj; rw [zero_mul]]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · simp [ha]

/-- Fréchet derivative of `hyperSurfaceCurvature T (fun _ ↦ 1) η` at $u \in \mathbb{R}_-^V$:
$DK^H(u)(h) = L^H(u) h$. -/
theorem hasFDerivAt_hyperSurfaceCurvature {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    HasFDerivAt (hyperSurfaceCurvature T (fun _ ↦ 1) η)
      ((hyperSurfaceJacobian T (fun _ ↦ 1) η u).toLin'.toContinuousLinearMap) u := by
  refine hasFDerivAt_surfaceCurvature_of_faces (hyperSurfaceCurvature T (fun _ ↦ 1) η)
    (fun f w a ↦ hyperAngle (fun _ ↦ 1)
      (triEdge (faceVerts f.val (T.face_card f.val f.property)) η) w a)
    (fun f w ↦
      hyperTriJacobian (fun _ ↦ 1) (triEdge (faceVerts f.val (T.face_card f.val f.property)) η) w)
    (fun f a ↦ hyperAngleFDeriv (fun _ ↦ 1)
      (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
      (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a)
    (hyperSurfaceJacobian T (fun _ ↦ 1) η u)
    (fun v i ↦ hyperSurfaceCurvature_eq_sum_faces T (fun _ ↦ 1) η v i)
    (fun i j ↦ hyperSurfaceJacobian_apply T (fun _ ↦ 1) η u i j)
    (fun f a ↦ by
      let g := faceVerts f.val (T.face_card f.val f.property)
      have hadm := isHyperTriAdmissible_of_thurston
        (fun k ↦ hη _ (face_triEdge_mem_edges T f.property k))
        (hS.hyperTriStructCond f.property g (image_faceVerts f.val _))
        (u := triVert g u) (fun c ↦ hu (g c))
      exact hasFDerivAt_hyperAngle (fun _ ↦ Or.inr rfl) hadm a)
    (fun f a h ↦ hyperAngleFDeriv_apply _ _ _ h a)

private lemma mapsTo_faceRestrictCLM_hyper {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (f : {f // f ∈ T.faces}) :
    MapsTo (faceRestrictCLM (faceVerts f.val (T.face_card f.val f.property))) (hyperSurfaceUDom V)
      {w | IsHyperTriAdmissible (fun _ ↦ 1)
        (triEdge (faceVerts f.val (T.face_card f.val f.property)) η) w} := fun u hu ↦
  let g := faceVerts f.val (T.face_card f.val f.property)
  isHyperTriAdmissible_of_thurston (fun k ↦ hη _ (face_triEdge_mem_edges T f.property k))
    (hS.hyperTriStructCond f.property g (image_faceVerts f.val _))
    (u := triVert g u) (fun c ↦ hu (g c))

private lemma isEuclidTriAdmissible_faceRestrictCLM {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (f : {f // f ∈ T.faces}) (v : V → ℝ) :
    IsEuclidTriAdmissible (fun _ ↦ 1) (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
      (faceRestrictCLM (faceVerts f.val (T.face_card f.val f.property)) v) :=
  let g := faceVerts f.val (T.face_card f.val f.property)
  isEuclidTriAdmissible_of_thurston (fun k ↦ hη _ (face_triEdge_mem_edges T f.property k))
    (hS.euclidTriStructCond f.property g (image_faceVerts f.val _)) (triVert g v)

/-- $C^\infty$ smoothness (`ContDiffOn ℝ ⊤`) of `hyperSurfaceCurvature` on `hyperSurfaceUDom V`. -/
theorem contDiffOn_hyperSurfaceCurvature {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η) {n : ℕ∞ω} :
    ContDiffOn ℝ n (hyperSurfaceCurvature T (fun _ ↦ 1) η) (hyperSurfaceUDom V) := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have hfun : (fun v : V → ℝ ↦ hyperSurfaceCurvature T (fun _ ↦ 1) η v i) =
      fun v ↦ 2 * Real.pi - ∑ f ∈ T.faces.attach, ∑ a : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i then
          hyperAngle (fun _ ↦ 1) (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (faceRestrictCLM (faceVerts f.val (T.face_card f.val f.property)) v) a
        else 0 := funext fun v ↦ hyperSurfaceCurvature_eq_sum_faces T (fun _ ↦ 1) η v i
  rw [hfun]
  refine contDiffOn_const.sub (ContDiffOn.sum fun f _ ↦ ContDiffOn.sum fun a _ ↦ ?_)
  split_ifs with ha
  · let g := faceVerts f.val (T.face_card f.val f.property)
    exact (contDiffOn_hyperAngle_one (triEdge g η) a (n := n)).comp
      (contDiff_faceRestrictCLM g).contDiffOn (mapsTo_faceRestrictCLM_hyper hη hS f)
  · exact contDiffOn_const

open scoped Matrix.Norms.Elementwise in
/-- $C^\infty$ smoothness (`ContDiffOn ℝ ⊤`) of `hyperSurfaceJacobian` on `hyperSurfaceUDom V`. -/
theorem contDiffOn_hyperSurfaceJacobian {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η) {n : ℕ∞ω} :
    ContDiffOn ℝ n (hyperSurfaceJacobian T (fun _ ↦ 1) η) (hyperSurfaceUDom V) := by
  refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
  simp only [hyperSurfaceJacobian_apply]
  refine ContDiffOn.sum fun f _ ↦ ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_
  split_ifs with h
  · let g := faceVerts f.val (T.face_card f.val f.property)
    have hcd := (contDiffOn_hyperTriJacobian_one (triEdge g η) (n := n)).comp
      (contDiff_faceRestrictCLM g).contDiffOn (mapsTo_faceRestrictCLM_hyper hη hS f)
    exact contDiffOn_pi.mp (contDiffOn_pi.mp hcd a) b
  · exact contDiffOn_const

/-- Fréchet derivative of `euclidSurfaceCurvature T (fun _ ↦ 1) η` at any $u \in \mathbb{R}^V$:
$DK^E(u)(h) = L^E(u) h$. -/
theorem hasFDerivAt_euclidSurfaceCurvature {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (u : V → ℝ) :
    HasFDerivAt (euclidSurfaceCurvature T (fun _ ↦ 1) η)
      ((euclidSurfaceJacobian T (fun _ ↦ 1) η u).toLin'.toContinuousLinearMap) u := by
  refine hasFDerivAt_surfaceCurvature_of_faces (euclidSurfaceCurvature T (fun _ ↦ 1) η)
    (fun f w a ↦ euclidAngle (fun _ ↦ 1)
      (triEdge (faceVerts f.val (T.face_card f.val f.property)) η) w a)
    (fun f w ↦
      euclidTriJacobian (fun _ ↦ 1) (triEdge (faceVerts f.val (T.face_card f.val f.property)) η) w)
    (fun f a ↦ -(∑ b : Fin 3,
      euclidTriJacobian (fun _ ↦ 1) (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
        (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a b •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) b))
    (euclidSurfaceJacobian T (fun _ ↦ 1) η u)
    (fun v i ↦ euclidSurfaceCurvature_eq_sum_faces T (fun _ ↦ 1) η v i)
    (fun i j ↦ euclidSurfaceJacobian_apply T (fun _ ↦ 1) η u i j)
    (fun f a ↦ by
      let g := faceVerts f.val (T.face_card f.val f.property)
      exact hasFDerivAt_euclidAngle (isEuclidTriAdmissible_of_thurston
        (fun k ↦ hη _ (face_triEdge_mem_edges T f.property k))
        (hS.euclidTriStructCond f.property g (image_faceVerts f.val _)) (triVert g u)) a)
    (fun f a h ↦ by simp [dotProduct, smul_eq_mul])

/-- $C^\infty$ smoothness (`ContDiff ℝ ⊤`) of `euclidSurfaceCurvature` on $\mathbb{R}^V$. -/
theorem contDiff_euclidSurfaceCurvature {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η) {n : ℕ∞ω} :
    ContDiff ℝ n (euclidSurfaceCurvature T (fun _ ↦ 1) η) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  have hfun : (fun v : V → ℝ ↦ euclidSurfaceCurvature T (fun _ ↦ 1) η v i) =
      fun v ↦ 2 * Real.pi - ∑ f ∈ T.faces.attach, ∑ a : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i then
          euclidAngle (fun _ ↦ 1) (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (faceRestrictCLM (faceVerts f.val (T.face_card f.val f.property)) v) a
        else 0 := funext fun v ↦ euclidSurfaceCurvature_eq_sum_faces T (fun _ ↦ 1) η v i
  rw [hfun]
  refine contDiff_const.sub (ContDiff.sum fun f _ ↦ ContDiff.sum fun a _ ↦ ?_)
  split_ifs with ha
  · let g := faceVerts f.val (T.face_card f.val f.property)
    rw [← contDiffOn_univ]
    exact (contDiffOn_pi.mp (contDiffOn_euclidAngle (fun _ ↦ 1) (triEdge g η) (n := n)) a).comp
      ((contDiff_faceRestrictCLM g).contDiffOn (s := univ))
      (fun v _ ↦ isEuclidTriAdmissible_faceRestrictCLM hη hS f v)
  · exact contDiff_const

open scoped Matrix.Norms.Elementwise in
/-- $C^\infty$ smoothness (`ContDiff ℝ ⊤`) of `euclidSurfaceJacobian` on $\mathbb{R}^V$. -/
theorem contDiff_euclidSurfaceJacobian {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η) {n : ℕ∞ω} :
    ContDiff ℝ n (euclidSurfaceJacobian T (fun _ ↦ 1) η) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  simp only [euclidSurfaceJacobian_apply]
  refine ContDiff.sum fun f _ ↦ ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_
  split_ifs with h
  · let g := faceVerts f.val (T.face_card f.val f.property)
    rw [← contDiffOn_univ]
    have hcd := (contDiffOn_euclidTriJacobian (fun _ ↦ 1) (triEdge g η) (n := n)).comp
      ((contDiff_faceRestrictCLM g).contDiffOn (s := univ))
      (fun v _ ↦ isEuclidTriAdmissible_faceRestrictCLM hη hS f v)
    exact contDiffOn_pi.mp (contDiffOn_pi.mp hcd a) b
  · exact contDiff_const

end Smoothness

/-! ### Combinatorial Calabi Potentials, Strict Convexity, and Global Injectivity -/

section CalabiPotentials

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hyperbolic curvature `1`-form $\alpha_H(u) = \sum_{i \in V} (K_i^H(u) - k_i)\,\mathrm{d}u_i$. -/
noncomputable def hyperCurvatureForm (T : TriangulatedSurface V) (η : Sym2 V → ℝ)
    (k u : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ i : V, (hyperSurfaceCurvature T (fun _ ↦ 1) η u i - k i) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i

@[simp, grind =]
lemma hyperCurvatureForm_apply (T : TriangulatedSurface V) (η : Sym2 V → ℝ) (k u h : V → ℝ) :
    hyperCurvatureForm T η k u h =
      ∑ i : V, (hyperSurfaceCurvature T (fun _ ↦ 1) η u i - k i) * h i := by
  simp [hyperCurvatureForm, smul_eq_mul]

/-- Euclidean curvature `1`-form $\alpha_E(u) = \sum_{i \in V} (K_i^E(u) - k_i)\,\mathrm{d}u_i$. -/
noncomputable def euclidCurvatureForm (T : TriangulatedSurface V) (η : Sym2 V → ℝ)
    (k u : V → ℝ) : (V → ℝ) →L[ℝ] ℝ :=
  ∑ i : V, (euclidSurfaceCurvature T (fun _ ↦ 1) η u i - k i) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i

@[simp, grind =]
lemma euclidCurvatureForm_apply (T : TriangulatedSurface V) (η : Sym2 V → ℝ) (k u h : V → ℝ) :
    euclidCurvatureForm T η k u h =
      ∑ i : V, (euclidSurfaceCurvature T (fun _ ↦ 1) η u i - k i) * h i := by
  simp [euclidCurvatureForm, smul_eq_mul]

/-- Hyperbolic combinatorial Calabi potential
$\Psi_H(u) = \int_{u_0}^u \sum_{i \in V} (K_i^H - k_i)\,\mathrm{d}u_i$. -/
noncomputable def hyperCalabiPotential (T : TriangulatedSurface V) (η : Sym2 V → ℝ)
    (k u₀ u : V → ℝ) : ℝ :=
  Convex.segmentPotential (hyperCurvatureForm T η k) u₀ u

lemma hyperCalabiPotential_def (T : TriangulatedSurface V) (η : Sym2 V → ℝ)
    (k u₀ u : V → ℝ) :
    hyperCalabiPotential T η k u₀ u = Convex.segmentPotential (hyperCurvatureForm T η k) u₀ u := rfl

@[simp, grind =]
lemma hyperCalabiPotential_self (T : TriangulatedSurface V) (η : Sym2 V → ℝ) (k u₀ : V → ℝ) :
    hyperCalabiPotential T η k u₀ u₀ = 0 := by
  rw [hyperCalabiPotential_def]
  exact Convex.segmentPotential_self _ u₀

/-- Euclidean combinatorial Calabi potential
$\Psi_E(u) = \int_{u_0}^u \sum_{i \in V} (K_i^E - k_i)\,\mathrm{d}u_i$. -/
noncomputable def euclidCalabiPotential (T : TriangulatedSurface V) (η : Sym2 V → ℝ)
    (k u₀ u : V → ℝ) : ℝ :=
  Convex.segmentPotential (euclidCurvatureForm T η k) u₀ u

lemma euclidCalabiPotential_def (T : TriangulatedSurface V) (η : Sym2 V → ℝ)
    (k u₀ u : V → ℝ) :
    euclidCalabiPotential T η k u₀ u =
      Convex.segmentPotential (euclidCurvatureForm T η k) u₀ u := rfl

@[simp, grind =]
lemma euclidCalabiPotential_self (T : TriangulatedSurface V) (η : Sym2 V → ℝ) (k u₀ : V → ℝ) :
    euclidCalabiPotential T η k u₀ u₀ = 0 := by
  rw [euclidCalabiPotential_def]
  exact Convex.segmentPotential_self _ u₀

private lemma hasFDerivAt_poincare_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {r : ℝ} (hr : 0 < r)
    {α : E → E →L[ℝ] ℝ} (hα : ContDiffOn ℝ 1 α (Metric.ball p r))
    (hsym : ∀ z ∈ Metric.ball p r, ∀ u v : E, (fderiv ℝ α z u) v = (fderiv ℝ α z v) u) :
    ∀ x ∈ Metric.ball p r, HasFDerivAt (Convex.segmentPotential α p) (α x) x := by
  intro x₀ hx₀
  let f : E → ℝ → ℝ := fun x t ↦ α (p + t • (x - p)) (x - p)
  let df : E → ℝ → (E →L[ℝ] ℝ) := fun x t ↦
    ((fderiv ℝ α (p + t • (x - p))).flip (x - p)).comp (t • ContinuousLinearMap.id ℝ E) +
      α (p + t • (x - p))
  rw [show Convex.segmentPotential α p = fun x ↦ ∫ t in (0 : ℝ)..1, f x t from
    funext fun x ↦ Convex.segmentPotential_def α p x]
  have hmem_seg : ∀ x ∈ Metric.ball p r, ∀ t ∈ uIcc (0 : ℝ) 1,
      p + t • (x - p) ∈ Metric.ball p r := fun x hx t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact (show (1 - t) • p + t • x = p + t • (x - p) by module) ▸
      (convex_ball p r) (Metric.mem_ball_self hr) hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hderiv_x₀ : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasFDerivAt (fun y ↦ f y t) (df x₀ t) x₀ := fun t ht ↦ by
    have hz := hmem_seg x₀ hx₀ t ht
    have hα_d :=
      (hα.differentiableOn one_ne_zero _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have haff : HasFDerivAt (fun y ↦ p + t • (y - p)) (t • ContinuousLinearMap.id ℝ E) x₀ :=
      (((hasFDerivAt_id x₀).sub_const p).const_smul t).const_add p
    exact ((hα_d.hasFDerivAt.comp x₀ haff).clm_apply
      ((hasFDerivAt_id x₀).sub_const p)).congr_fderiv (by
        ext w
        dsimp only [df]
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          smul_apply, ContinuousLinearMap.id_apply, Function.comp_apply, id_eq, add_comm])
  let seg : E × ℝ → E := fun q ↦ p + q.2 • (q.1 - p)
  have hseg_cd : ContDiff ℝ 1 seg :=
    contDiff_const.add
      ((contDiff_snd : ContDiff ℝ 1 (Prod.snd : E × ℝ → ℝ)).smul
        (contDiff_fst.sub contDiff_const))
  have hf_cd : ContDiffOn ℝ 1 f.uncurry (Metric.ball p r ×ˢ uIcc (0 : ℝ) 1) :=
    (hα.comp (hseg_cd.contDiffOn (s := Metric.ball p r ×ˢ uIcc (0 : ℝ) 1))
      fun q hq ↦ hmem_seg q.1 hq.1 q.2 hq.2).clm_apply
      ((contDiff_fst.sub contDiff_const).contDiffOn (s := Metric.ball p r ×ˢ uIcc (0 : ℝ) 1))
  refine (hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (Metric.isOpen_ball.mem_nhds hx₀) hf_cd).congr_fderiv ?_
  ext v
  have hα_fd := hα.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hline_cont : Continuous (fun t : ℝ ↦ p + t • (x₀ - p)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline_mem : MapsTo (fun t : ℝ ↦ p + t • (x₀ - p)) (Icc (0 : ℝ) 1) (Metric.ball p r) :=
    fun t ht ↦ hmem_seg x₀ hx₀ t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)
  have hcont_t : ContinuousOn (fun t ↦ fderiv ℝ (fun x ↦ f x t) x₀) (Icc (0 : ℝ) 1) := by
    refine ContinuousOn.congr ?_ fun t ht ↦
      (hderiv_x₀ t (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).fderiv
    have h1 : ContinuousOn (fun t : ℝ ↦ (fderiv ℝ α (p + t • (x₀ - p))).flip (x₀ - p))
        (Icc (0 : ℝ) 1) :=
      ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn
        (hα_fd.comp hline_cont.continuousOn hline_mem)).clm_apply continuousOn_const
    exact (h1.clm_comp (continuousOn_id.smul continuousOn_const)).add
      (hα.continuousOn.comp hline_cont.continuousOn hline_mem)
  change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x t) x₀) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
    (hcont_t.intervalIntegrable_of_Icc zero_le_one)]
  simp only [ContinuousLinearMap.apply_apply]
  have hftc : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s * α (p + s • (x₀ - p)) v)
      ((fderiv ℝ (fun x ↦ f x t) x₀) v) t := fun t ht ↦ by
    have hz := hmem_seg x₀ hx₀ t ht
    have hα_d :=
      (hα.differentiableOn one_ne_zero _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hz_t : HasDerivAt (fun s : ℝ ↦ p + s • (x₀ - p)) (x₀ - p) t :=
      (((hasDerivAt_id' t).smul_const (x₀ - p)).const_add p).congr_deriv (one_smul _ _)
    have hval_t : HasDerivAt (fun s : ℝ ↦ α (p + s • (x₀ - p)) v)
        ((fderiv ℝ α (p + t • (x₀ - p)) (x₀ - p)) v) t :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
        (hα_d.hasFDerivAt.comp_hasDerivAt t hz_t)
    refine ((hasDerivAt_id' t).mul hval_t).congr_deriv ?_
    rw [(hderiv_x₀ t ht).fderiv]
    simp only [df, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_id', id_eq, one_mul, add_apply, smul_apply, map_smul, smul_eq_mul]
    rw [hsym _ hz v (x₀ - p)]; ring
  have hcont_iv : IntervalIntegrable (fun t ↦ (fderiv ℝ (fun x ↦ f x t) x₀) v) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      hcont_t).intervalIntegrable_of_Icc zero_le_one
  rw [integral_eq_sub_of_hasDerivAt hftc hcont_iv]
  simp only [one_mul, one_smul, add_sub_cancel, zero_mul, sub_zero]

private lemma fderiv_curvatureForm_apply_of (F : (V → ℝ) → (V → ℝ) →L[ℝ] ℝ)
    (K : (V → ℝ) → V → ℝ) (M : Matrix V V ℝ) (k z u v : V → ℝ)
    (hF : F = fun w ↦ ∑ i : V, (K w i - k i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i)
    (hK : HasFDerivAt K (M.toLin'.toContinuousLinearMap) z) :
    fderiv ℝ F z u v = dotProduct v (M.mulVec u) := by
  subst hF
  let proj : V → (V → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
  have hderiv : HasFDerivAt
      (fun w : V → ℝ ↦ ∑ i : V, (K w i - k i) • proj i)
      (∑ i : V, ContinuousLinearMap.smulRight (∑ j : V, M i j • proj j) (proj i)) z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hi : HasFDerivAt (fun w : V → ℝ ↦ K w i - k i) (∑ j : V, M i j • proj j) z := by
      refine (((proj i).hasFDerivAt.comp z hK).sub_const (k i)).congr_fderiv ?_
      ext h; simp [proj, Matrix.mulVec, dotProduct]
    exact hi.smul_const (proj i)
  rw [hderiv.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul, proj]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_comm_of_isSymm {W : Type*} [Fintype W] {M : Matrix W W ℝ}
    (hsym : M.IsSymm) (a b : W → ℝ) :
    dotProduct b (M.mulVec a) = dotProduct a (M.mulVec b) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [hsym.apply j i]; ring

private lemma contDiffOn_hyperCurvatureForm {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (k : V → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (hyperCurvatureForm T η k) (hyperSurfaceUDom V) :=
  ContDiffOn.sum fun i _ ↦
    ((contDiffOn_pi.mp (contDiffOn_hyperSurfaceCurvature hη hS (n := n)) i).sub
      contDiffOn_const).smul contDiffOn_const

private lemma contDiff_euclidCurvatureForm {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (k : V → ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (euclidCurvatureForm T η k) :=
  ContDiff.sum fun i _ ↦
    ((contDiff_pi.mp (contDiff_euclidSurfaceCurvature hη hS (n := n)) i).sub
      contDiff_const).smul contDiff_const

private lemma hyperCalabi_local_primitives {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (k : V → ℝ) :
    ∀ p ∈ hyperSurfaceUDom V, ∃ V_loc, IsOpen V_loc ∧ p ∈ V_loc ∧ ∃ F_V : (V → ℝ) → ℝ,
      ∀ y ∈ hyperSurfaceUDom V ∩ V_loc, HasFDerivAt F_V (hyperCurvatureForm T η k y) y := by
  intro p hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_hyperSurfaceUDom V) p hp
  refine ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    Convex.segmentPotential (hyperCurvatureForm T η k) p, fun y hy ↦ ?_⟩
  refine hasFDerivAt_poincare_ball hr
    ((contDiffOn_hyperCurvatureForm hη hS k (n := 1)).mono hball) (fun z hz a b ↦ ?_) y hy.2
  have hfz := fderiv_curvatureForm_apply_of (hyperCurvatureForm T η k)
    (hyperSurfaceCurvature T (fun _ ↦ 1) η) (hyperSurfaceJacobian T (fun _ ↦ 1) η z) k z
  rw [hfz a b rfl (hasFDerivAt_hyperSurfaceCurvature hη hS (hball hz)),
    hfz b a rfl (hasFDerivAt_hyperSurfaceCurvature hη hS (hball hz)),
    dotProduct_mulVec_comm_of_isSymm (hyperSurfaceJacobian_isSymm T (fun _ ↦ 1) η z)]

omit [DecidableEq V] in
private lemma contDiffOn_of_hasFDerivAt_open {F : (V → ℝ) → ℝ}
    {DF : (V → ℝ) → (V → ℝ) →L[ℝ] ℝ} {s : Set (V → ℝ)} (hs : IsOpen s)
    (hfd : ∀ x ∈ s, HasFDerivAt F (DF x) x) (hDF : ∀ m : ℕ, ContDiffOn ℝ m DF s) {n : ℕ∞} :
    ContDiffOn ℝ n F s := by
  have hnat : ∀ m : ℕ, ContDiffOn ℝ m F s := fun m ↦ by
    cases m with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx ↦ (hfd x hx).continuousAt.continuousWithinAt
    | succ k' =>
      rw [Nat.cast_succ]
      refine contDiffOn_succ_of_fderivWithin
        (fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt) (fun h ↦ by simp at h) ?_
      exact (hDF k').congr fun x hx ↦ by
        rw [fderivWithin_eq_fderiv (hs.uniqueDiffWithinAt hx) (hfd x hx).differentiableAt,
          (hfd x hx).fderiv]
  induction n using ENat.nat_induction with
  | zero => exact hnat 0
  | succ m _ => exact hnat (m + 1)
  | top =>
    rw [show ((⊤ : ℕ∞) : ℕ∞ω) = ∞ from rfl, contDiffOn_infty]
    exact hnat

/-- Fréchet derivative of `hyperCalabiPotential T η k u₀` at every $u \in \mathbb{R}_-^V$:
$D\Psi_H(u)(h) = \sum_{i \in V} (K_i^H(u) - k_i) h_i$. -/
theorem hasFDerivAt_hyperCalabiPotential {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (k : V → ℝ) {u₀ : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V)
    {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    HasFDerivAt (hyperCalabiPotential T η k u₀) (hyperCurvatureForm T η k u) u :=
  Convex.hasFDerivAt_segmentPotential_of_locally_hasFDerivAt
    (isOpen_hyperSurfaceUDom V) (convex_hyperSurfaceUDom V) hu₀
    (contDiffOn_hyperCurvatureForm hη hS k (n := 1)).continuousOn
    (hyperCalabi_local_primitives hη hS k) hu

/-- $C^\infty$ smoothness (`ContDiffOn ℝ ⊤`) of `hyperCalabiPotential` on `hyperSurfaceUDom V`. -/
theorem contDiffOn_hyperCalabiPotential {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (k : V → ℝ) {u₀ : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V) {n : ℕ∞} :
    ContDiffOn ℝ n (hyperCalabiPotential T η k u₀) (hyperSurfaceUDom V) :=
  contDiffOn_of_hasFDerivAt_open (isOpen_hyperSurfaceUDom V)
    (fun _ hx ↦ hasFDerivAt_hyperCalabiPotential hη hS k hu₀ hx)
    (fun m ↦ contDiffOn_hyperCurvatureForm hη hS k (n := m))

/-- Fréchet derivative of `euclidCalabiPotential T η k u₀` at every $u \in \mathbb{R}^V$:
$D\Psi_E(u)(h) = \sum_{i \in V} (K_i^E(u) - k_i) h_i$. -/
theorem hasFDerivAt_euclidCalabiPotential {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (k u₀ u : V → ℝ) :
    HasFDerivAt (euclidCalabiPotential T η k u₀) (euclidCurvatureForm T η k u) u := by
  refine Convex.hasFDerivAt_segmentPotential_of_locally_hasFDerivAt
    isOpen_univ convex_univ (mem_univ u₀)
    (contDiff_euclidCurvatureForm hη hS k (n := 1)).continuous.continuousOn (fun p _ ↦ ?_)
    (mem_univ u)
  refine ⟨Metric.ball p 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one,
    Convex.segmentPotential (euclidCurvatureForm T η k) p, fun y hy ↦ ?_⟩
  refine hasFDerivAt_poincare_ball zero_lt_one
    (contDiff_euclidCurvatureForm hη hS k (n := 1)).contDiffOn (fun z _ a b ↦ ?_) y hy.2
  have hfz := fderiv_curvatureForm_apply_of (euclidCurvatureForm T η k)
    (euclidSurfaceCurvature T (fun _ ↦ 1) η) (euclidSurfaceJacobian T (fun _ ↦ 1) η z) k z
  rw [hfz a b rfl (hasFDerivAt_euclidSurfaceCurvature hη hS z),
    hfz b a rfl (hasFDerivAt_euclidSurfaceCurvature hη hS z),
    dotProduct_mulVec_comm_of_isSymm (euclidSurfaceJacobian_isSymm T (fun _ ↦ 1) η z)]

/-- $C^\infty$ smoothness (`ContDiff ℝ ⊤`) of `euclidCalabiPotential` on $\mathbb{R}^V$. -/
theorem contDiff_euclidCalabiPotential {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (k u₀ : V → ℝ) {n : ℕ∞} :
    ContDiff ℝ n (euclidCalabiPotential T η k u₀) :=
  contDiffOn_univ.mp (contDiffOn_of_hasFDerivAt_open isOpen_univ
    (fun x _ ↦ hasFDerivAt_euclidCalabiPotential hη hS k u₀ x)
    (fun m ↦ (contDiff_euclidCurvatureForm hη hS k (n := m)).contDiffOn))

/-- Strict convexity of `hyperCalabiPotential T η k u₀` on `hyperSurfaceUDom V`
($\mathbb{R}_-^V$). -/
theorem strictConvexOn_hyperCalabiPotential {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (k : V → ℝ) {u₀ : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V) :
    StrictConvexOn ℝ (hyperSurfaceUDom V) (hyperCalabiPotential T η k u₀) := by
  refine Convex.strictConvexOn_of_hessian_pos (isOpen_hyperSurfaceUDom V)
    (convex_hyperSurfaceUDom V)
    ((contDiffOn_hyperCalabiPotential hη hS k hu₀ (n := 2)).of_le (by simp))
    fun z hz v hv ↦ ?_
  have hev : fderiv ℝ (hyperCalabiPotential T η k u₀) =ᶠ[𝓝 z] hyperCurvatureForm T η k :=
    eventually_of_mem ((isOpen_hyperSurfaceUDom V).mem_nhds hz) fun x hx ↦
      (hasFDerivAt_hyperCalabiPotential hη hS k hu₀ hx).fderiv
  rw [hev.fderiv_eq, fderiv_curvatureForm_apply_of (hyperCurvatureForm T η k)
    (hyperSurfaceCurvature T (fun _ ↦ 1) η) (hyperSurfaceJacobian T (fun _ ↦ 1) η z) k z v v rfl
    (hasFDerivAt_hyperSurfaceCurvature hη hS hz)]
  have hpd := hyperSurfaceJacobian_posDef hη hS hz
  simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv

/-- Strict convexity of `euclidCalabiPotential T η k u₀` restricted to any constant-sum hyperplane
$\Upsilon_d = \{u : V \to \mathbb{R} \mid \sum_{i \in V} u_i = d\}$. -/
theorem strictConvexOn_euclidCalabiPotential_on_hyperplane {T : TriangulatedSurface V}
    {η : Sym2 V → ℝ} (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1)
    (hS : IsStructCond T (fun _ ↦ 1) η) (k u₀ : V → ℝ) (d : ℝ) :
    StrictConvexOn ℝ {u : V → ℝ | ∑ i : V, u i = d} (euclidCalabiPotential T η k u₀) := by
  have hconv : Convex ℝ {u : V → ℝ | ∑ i : V, u i = d} := fun x hx y hy a b _ _ hab ↦ by
    change ∑ i : V, (a • x + b • y) i = d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i : V, x i = d from hx, show ∑ i : V, y i = d from hy]
    linear_combination d * hab
  refine ⟨hconv, fun y hy x hx hne a b ha hb hab ↦ ?_⟩
  let v : V → ℝ := x - y
  have hv_sum : v ∈ zeroSumSubspace V := mem_zeroSumSubspace_iff.mpr <| by
    simp only [v, Pi.sub_apply, Finset.sum_sub_distrib, show ∑ i : V, x i = d from hx,
      show ∑ i : V, y i = d from hy, sub_self]
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne.symm
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ y + t • v) v s := fun s ↦
    (((hasDerivAt_id s).smul_const v).const_add y).congr_deriv (by simp)
  have hsc1d :
      StrictConvexOn ℝ Set.univ (fun t : ℝ ↦ euclidCalabiPotential T η k u₀ (y + t • v)) := by
    refine strictConvexOn_of_deriv2_pos' convex_univ
      (fun t _ ↦ ((hasFDerivAt_euclidCalabiPotential hη hS k u₀ (y + t • v)).comp_hasDerivAt t
        (hline t)).continuousAt.continuousWithinAt)
      fun t _ ↦ ?_
    have hcurv_d := (hasFDerivAt_euclidSurfaceCurvature hη hS (y + t • v)).comp_hasDerivAt t
      (hline t)
    have hev : deriv (fun s : ℝ ↦ euclidCalabiPotential T η k u₀ (y + s • v)) =
        fun s : ℝ ↦ euclidCurvatureForm T η k (y + s • v) v := funext fun s ↦
      ((hasFDerivAt_euclidCalabiPotential hη hS k u₀ (y + s • v)).comp_hasDerivAt s
        (hline s)).deriv
    change 0 < deriv (deriv (fun s : ℝ ↦ euclidCalabiPotential T η k u₀ (y + s • v))) t
    rw [hev]
    have hcomp : ∀ i : V, HasDerivAt
        (fun s : ℝ ↦ (euclidSurfaceCurvature T (fun _ ↦ 1) η (y + s • v) i - k i) * v i)
        (((euclidSurfaceJacobian T (fun _ ↦ 1) η (y + t • v)).mulVec v i) * v i) t := fun i ↦
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
        i).hasFDerivAt.comp_hasDerivAt t hcurv_d).sub_const (k i)).mul_const (v i)).congr_deriv
        (by simp)
    have hd2 : HasDerivAt (fun s : ℝ ↦ euclidCurvatureForm T η k (y + s • v) v)
        (dotProduct v ((euclidSurfaceJacobian T (fun _ ↦ 1) η (y + t • v)).mulVec v)) t := by
      simp_rw [euclidCurvatureForm_apply]
      exact (HasDerivAt.fun_sum fun i _ ↦ hcomp i).congr_deriv
        (by simp [dotProduct, mul_comm])
    rw [hd2.deriv]
    exact euclidSurfaceJacobian_quadForm_pos_of_mem_zeroSumSubspace hη hS (y + t • v) hv_sum hv_ne
  simpa [smul_eq_mul, v, show y + b • (x - y) = a • y + b • x by
    rw [show a = 1 - b by linarith]; module] using
    hsc1d.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one ha hb hab

/-- Global injectivity of the hyperbolic curvature map $u \mapsto K^H(u)$ on $\mathbb{R}_-^V$. -/
theorem hyperSurfaceCurvature_injective {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    {u₁ u₂ : V → ℝ} (hu₁ : u₁ ∈ hyperSurfaceUDom V) (hu₂ : u₂ ∈ hyperSurfaceUDom V)
    (heq : hyperSurfaceCurvature T (fun _ ↦ 1) η u₁ = hyperSurfaceCurvature T (fun _ ↦ 1) η u₂) :
    u₁ = u₂ := by
  set k := hyperSurfaceCurvature T (fun _ ↦ 1) η u₁
  have hsc := strictConvexOn_hyperCalabiPotential hη hS k hu₁
  have hd₁ : HasFDerivAt (hyperCalabiPotential T η k u₁) (0 : (V → ℝ) →L[ℝ] ℝ) u₁ := by
    convert hasFDerivAt_hyperCalabiPotential hη hS k hu₁ hu₁ using 1
    ext h; simp [k]
  have hd₂ : HasFDerivAt (hyperCalabiPotential T η k u₁) (0 : (V → ℝ) →L[ℝ] ℝ) u₂ := by
    convert hasFDerivAt_hyperCalabiPotential hη hS k hu₁ hu₂ using 1
    ext h; simp [k, heq]
  exact (hsc.eq_of_isMinOn (hsc.convexOn.isMinOn_of_hasFDerivAt_zero hu₂ hd₂)
    (hsc.convexOn.isMinOn_of_hasFDerivAt_zero hu₁ hd₁) hu₂ hu₁).symm

/-- Global injectivity up to uniform additive scaling of the Euclidean curvature map
$u \mapsto K^E(u)$ on $\mathbb{R}^V$:
$K^E(u_1) = K^E(u_2) \iff \exists c \in \mathbb{R},\ u_1 = u_2 + c\mathbf{1}$. -/
theorem euclidSurfaceCurvature_eq_iff_exists_add_const {T : TriangulatedSurface V}
    {η : Sym2 V → ℝ} (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1)
    (hS : IsStructCond T (fun _ ↦ 1) η) (u₁ u₂ : V → ℝ) :
    euclidSurfaceCurvature T (fun _ ↦ 1) η u₁ = euclidSurfaceCurvature T (fun _ ↦ 1) η u₂ ↔
      ∃ c : ℝ, u₁ = fun i ↦ u₂ i + c := by
  constructor
  · intro heq
    have := T.connected.nonempty
    have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let c : ℝ := (∑ i : V, u₁ i - ∑ i : V, u₂ i) / (Fintype.card V : ℝ)
    let u₂' : V → ℝ := fun i ↦ u₂ i + c
    have hsum_eq : ∑ i : V, u₂' i = ∑ i : V, u₁ i := by
      simp only [u₂', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
      field_simp [hcard_ne]
      ring
    have hcurv_eq : euclidSurfaceCurvature T (fun _ ↦ 1) η u₂' =
        euclidSurfaceCurvature T (fun _ ↦ 1) η u₁ := by
      rw [euclidSurfaceCurvature_add_const, heq]
    set d : ℝ := ∑ i : V, u₁ i
    set k := euclidSurfaceCurvature T (fun _ ↦ 1) η u₁
    have hsc := strictConvexOn_euclidCalabiPotential_on_hyperplane hη hS k u₁ d
    have hd₁ : HasFDerivAt (euclidCalabiPotential T η k u₁) (0 : (V → ℝ) →L[ℝ] ℝ) u₁ := by
      convert hasFDerivAt_euclidCalabiPotential hη hS k u₁ u₁ using 1
      ext h; simp [k]
    have hd₂ : HasFDerivAt (euclidCalabiPotential T η k u₁) (0 : (V → ℝ) →L[ℝ] ℝ) u₂' := by
      convert hasFDerivAt_euclidCalabiPotential hη hS k u₁ u₂' using 1
      ext h; simp [k, hcurv_eq]
    refine ⟨c, ?_⟩
    exact (hsc.eq_of_isMinOn (hsc.convexOn.isMinOn_of_hasFDerivAt_zero hsum_eq hd₂)
      (hsc.convexOn.isMinOn_of_hasFDerivAt_zero rfl hd₁) hsum_eq rfl).symm
  · rintro ⟨c, rfl⟩
    exact euclidSurfaceCurvature_add_const T (fun _ ↦ 1) η u₂ c

end CalabiPotentials

end DiscreteConformal
