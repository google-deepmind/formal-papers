/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.DiscreteConformal.HyperbolicCirclePacking
public import PaperLib.Geometry.DiscreteConformal.Surface
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Global Surface Curvature, Gauss--Bonnet, and Polytope Inequalities

Global discrete conformal geometry on finite closed connected triangulated surfaces
$(M, \mathcal{T})$ with $\mathcal{T} = (V, E, F)$ in both hyperbolic and Euclidean background
geometries:

1. **Conformal domains & radius reparameterizations**: `DiscreteConformal.hyperSurfaceUDom`
   ($\mathbb{R}_-^V$) and coordinate bijections `hyperSurfaceRadiusOfU`, `hyperSurfaceUOfRadius`,
   `euclidSurfaceRadiusOfU`, `euclidSurfaceUOfRadius`, together with the zero-sum linear
   hyperplane `DiscreteConformal.zeroSumSubspace`.
2. **Global surface curvature & polytope necessity**: `DiscreteConformal.hyperSurfaceCurvature` and
   `DiscreteConformal.euclidSurfaceCurvature`, discrete Gauss--Bonnet identities and inequalities,
   uniform upper bound $K_i < 2\pi$, Euclidean scale invariance, and the Bobenko--Springborn
   polytope inequalities (`hyperSurfaceCurvature_polytope_ineq`,
   `euclidSurfaceCurvature_polytope_ineq`) under the ideal angle condition $\mathbf{(C1)}$
   (`DiscreteConformal.IsIdealAngleCond`).

## Main declarations

* `DiscreteConformal.hyperSurfaceUDom`, `DiscreteConformal.convex_hyperSurfaceUDom`,
  `DiscreteConformal.nonempty_hyperSurfaceUDom`, `DiscreteConformal.isOpen_hyperSurfaceUDom`,
  `DiscreteConformal.hyperSurfaceRadiusOfU`, `DiscreteConformal.hyperSurfaceUOfRadius`,
  `DiscreteConformal.euclidSurfaceRadiusOfU`, `DiscreteConformal.euclidSurfaceUOfRadius`,
  `DiscreteConformal.zeroSumSubspace`
* `DiscreteConformal.hyperCornerKernel`, `DiscreteConformal.euclidCornerKernel`,
  `DiscreteConformal.hyperFaceCornerAngle`, `DiscreteConformal.euclidFaceCornerAngle`,
  `DiscreteConformal.hyperSurfaceCurvature`, `DiscreteConformal.euclidSurfaceCurvature`,
  `DiscreteConformal.IsIdealAngleCond`, `DiscreteConformal.IsIdealAngleCond.isGeneralizedThurston`
* `DiscreteConformal.hyperSurfaceCurvature_lt_two_pi`,
  `DiscreteConformal.euclidSurfaceCurvature_lt_two_pi`,
  `DiscreteConformal.sum_euclidSurfaceCurvature_eq_two_pi_eulerChar`,
  `DiscreteConformal.two_pi_eulerChar_lt_sum_hyperSurfaceCurvature`,
  `DiscreteConformal.euclidSurfaceCurvature_add_const`,
  `DiscreteConformal.hyperSurfaceCurvature_polytope_ineq`,
  `DiscreteConformal.euclidSurfaceCurvature_polytope_ineq`

## References

* Shengyu Li, Zhigang Wang, *Combinatorial Calabi flow for ideal circle pattern*,
  arXiv:2501.01678 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped ContDiff Matrix Topology

namespace DiscreteConformal

/-! ### Conformal Domains and Radius Reparameterizations on `V → ℝ` -/

section SurfaceDomains

variable {V : Type*}

/-- The open convex domain $\mathbb{R}_-^V = \{u : V \to \mathbb{R} \mid \forall i, u_i < 0\}$
of logarithmic conformal factors for hyperbolic circle packings. -/
def hyperSurfaceUDom (V : Type*) : Set (V → ℝ) := {u | ∀ i : V, u i < 0}

lemma hyperSurfaceUDom_def (V : Type*) : hyperSurfaceUDom V = {u | ∀ i : V, u i < 0} := rfl

@[simp, grind =]
lemma mem_hyperSurfaceUDom_iff {u : V → ℝ} : u ∈ hyperSurfaceUDom V ↔ ∀ i : V, u i < 0 := Iff.rfl

/-- `hyperSurfaceUDom V` is convex. -/
lemma convex_hyperSurfaceUDom (V : Type*) : Convex ℝ (hyperSurfaceUDom V) := by
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢
    rw [hab, one_mul]
    exact hy i
  · linarith [mul_neg_of_pos_of_neg ha' (hx i), mul_nonpos_of_nonneg_of_nonpos hb (hy i).le]

/-- `hyperSurfaceUDom V` is nonempty, containing the constant `-1` vector. -/
lemma nonempty_hyperSurfaceUDom (V : Type*) : (hyperSurfaceUDom V).Nonempty :=
  ⟨fun _ ↦ -1, fun _ ↦ by norm_num⟩

/-- `hyperSurfaceUDom V` is open when `V` is finite. -/
lemma isOpen_hyperSurfaceUDom (V : Type*) [Finite V] : IsOpen (hyperSurfaceUDom V) := by
  rw [show hyperSurfaceUDom V = ⋂ i : V, {u : V → ℝ | u i < 0} by ext u; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const

/-- Vertexwise map from $u \in \mathbb{R}_-^V$ to positive hyperbolic circle radii
$r_i = \mathrm{arsinh}\!\left(\frac{2 e^{u_i}}{1 - e^{2 u_i}}\right)$. -/
noncomputable def hyperSurfaceRadiusOfU (u : V → ℝ) : V → ℝ := fun i ↦ hyperRadiusOfU (u i)

lemma hyperSurfaceRadiusOfU_def (u : V → ℝ) :
    hyperSurfaceRadiusOfU u = fun i ↦ hyperRadiusOfU (u i) := rfl

@[simp, grind =]
lemma hyperSurfaceRadiusOfU_apply (u : V → ℝ) (i : V) :
    hyperSurfaceRadiusOfU u i = hyperRadiusOfU (u i) := rfl

/-- Vertexwise map from positive hyperbolic circle radii $r \in \mathbb{R}_+^V$ to
$u_i = \log \tanh(r_i / 2) \in \mathbb{R}_-^V$. -/
noncomputable def hyperSurfaceUOfRadius (r : V → ℝ) : V → ℝ := fun i ↦ hyperUOfRadius (r i)

lemma hyperSurfaceUOfRadius_def (r : V → ℝ) :
    hyperSurfaceUOfRadius r = fun i ↦ hyperUOfRadius (r i) := rfl

@[simp, grind =]
lemma hyperSurfaceUOfRadius_apply (r : V → ℝ) (i : V) :
    hyperSurfaceUOfRadius r i = hyperUOfRadius (r i) := rfl

lemma hyperSurfaceRadiusOfU_pos {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) (i : V) :
    0 < hyperSurfaceRadiusOfU u i :=
  hyperRadiusOfU_pos (hu i)

lemma hyperSurfaceUOfRadius_mem {r : V → ℝ} (hr : ∀ i : V, 0 < r i) :
    hyperSurfaceUOfRadius r ∈ hyperSurfaceUDom V :=
  fun i ↦ hyperUOfRadius_neg (hr i)

@[simp, grind =]
lemma hyperSurfaceRadiusOfU_hyperSurfaceUOfRadius {r : V → ℝ} (hr : ∀ i : V, 0 < r i) :
    hyperSurfaceRadiusOfU (hyperSurfaceUOfRadius r) = r :=
  funext fun i ↦ hyperRadiusOfU_hyperUOfRadius (hr i)

@[simp, grind =]
lemma hyperSurfaceUOfRadius_hyperSurfaceRadiusOfU {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    hyperSurfaceUOfRadius (hyperSurfaceRadiusOfU u) = u :=
  funext fun i ↦ hyperUOfRadius_hyperRadiusOfU (hu i)

/-- Vertexwise map from Euclidean logarithmic conformal factors $u \in \mathbb{R}^V$ to positive
radii $r_i = e^{u_i}$. -/
noncomputable def euclidSurfaceRadiusOfU (u : V → ℝ) : V → ℝ := fun i ↦ Real.exp (u i)

lemma euclidSurfaceRadiusOfU_def (u : V → ℝ) :
    euclidSurfaceRadiusOfU u = fun i ↦ Real.exp (u i) := rfl

@[simp, grind =]
lemma euclidSurfaceRadiusOfU_apply (u : V → ℝ) (i : V) :
    euclidSurfaceRadiusOfU u i = Real.exp (u i) := rfl

/-- Vertexwise map from positive Euclidean radii $r \in \mathbb{R}_+^V$ to logarithmic conformal
factors $u_i = \log r_i$. -/
noncomputable def euclidSurfaceUOfRadius (r : V → ℝ) : V → ℝ := fun i ↦ Real.log (r i)

lemma euclidSurfaceUOfRadius_def (r : V → ℝ) :
    euclidSurfaceUOfRadius r = fun i ↦ Real.log (r i) := rfl

@[simp, grind =]
lemma euclidSurfaceUOfRadius_apply (r : V → ℝ) (i : V) :
    euclidSurfaceUOfRadius r i = Real.log (r i) := rfl

lemma euclidSurfaceRadiusOfU_pos (u : V → ℝ) (i : V) : 0 < euclidSurfaceRadiusOfU u i :=
  Real.exp_pos (u i)

@[simp, grind =]
lemma euclidSurfaceRadiusOfU_euclidSurfaceUOfRadius {r : V → ℝ} (hr : ∀ i : V, 0 < r i) :
    euclidSurfaceRadiusOfU (euclidSurfaceUOfRadius r) = r :=
  funext fun i ↦ Real.exp_log (hr i)

@[simp, grind =]
lemma euclidSurfaceUOfRadius_euclidSurfaceRadiusOfU (u : V → ℝ) :
    euclidSurfaceUOfRadius (euclidSurfaceRadiusOfU u) = u :=
  funext fun i ↦ Real.log_exp (u i)

/-- Zero-sum linear hyperplane $W_0 = \{v : V \to \mathbb{R} \mid \sum_{i \in V} v_i = 0\}$. -/
def zeroSumSubspace (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) where
  carrier := {v | ∑ i : V, v i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i : V, (a + b) i = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    rw [show ∑ i : V, a i = 0 from ha, show ∑ i : V, b i = 0 from hb, add_zero]
  zero_mem' := by simp
  smul_mem' c x hx := by
    change ∑ i : V, (c • x) i = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [show ∑ i : V, x i = 0 from hx, mul_zero]

@[simp, grind =]
lemma mem_zeroSumSubspace_iff [Fintype V] {v : V → ℝ} :
    v ∈ zeroSumSubspace V ↔ ∑ i : V, v i = 0 := Iff.rfl

end SurfaceDomains

/-! ### Global Surface Curvature, Gauss--Bonnet, and Polytope Inequalities -/

section SurfaceCurvature

section CornerKernels

variable {V : Type*}

/-- Hyperbolic corner angle kernel $\theta_i(u)$ for ordered triple $(i, j, k)$. -/
noncomputable def hyperCornerKernel (ε : V → ℝ) (η : Sym2 V → ℝ) (u : V → ℝ)
    (i j k : V) : ℝ :=
  hyperAngle (fun a ↦ ε (![i, j, k] a))
    (fun a ↦ η s(![i, j, k] (triNext a), ![i, j, k] (triPrev a)))
    (fun a ↦ u (![i, j, k] a)) 0

lemma hyperCornerKernel_symm (ε : V → ℝ) (η : Sym2 V → ℝ) (u : V → ℝ) (i j k : V) :
    hyperCornerKernel ε η u i j k = hyperCornerKernel ε η u i k j := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 1 := by decide
  have hperm := hyperAngle_perm σ
    (fun a ↦ ε (![i, j, k] a))
    (fun a ↦ η s(![i, j, k] (triNext a), ![i, j, k] (triPrev a)))
    (fun a ↦ u (![i, j, k] a)) 0
  rw [hσ0] at hperm
  dsimp only [hyperCornerKernel]
  rw [← hperm]
  congr 1
  · ext a; fin_cases a <;> rfl
  · ext a
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) a with rfl | rfl | rfl
    · exact congrArg η Sym2.eq_swap
    · rw [Function.comp_apply, hσ1]; exact congrArg η Sym2.eq_swap
    · rw [Function.comp_apply, hσ2]; exact congrArg η Sym2.eq_swap
  · ext a; fin_cases a <;> rfl

/-- Euclidean corner angle kernel $\theta_i(u)$ for ordered triple $(i, j, k)$. -/
noncomputable def euclidCornerKernel (ε : V → ℝ) (η : Sym2 V → ℝ) (u : V → ℝ)
    (i j k : V) : ℝ :=
  euclidAngle (fun a ↦ ε (![i, j, k] a))
    (fun a ↦ η s(![i, j, k] (a + 1), ![i, j, k] (a + 2)))
    (fun a ↦ u (![i, j, k] a)) 0

lemma euclidCornerKernel_symm (ε : V → ℝ) (η : Sym2 V → ℝ) (u : V → ℝ) (i j k : V) :
    euclidCornerKernel ε η u i j k = euclidCornerKernel ε η u i k j := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 1 := by decide
  have hperm := euclidAngle_comp_perm
    (fun a ↦ ε (![i, j, k] a))
    (fun a ↦ η s(![i, j, k] (a + 1), ![i, j, k] (a + 2)))
    (fun a ↦ u (![i, j, k] a)) σ 0
  rw [hσ0] at hperm
  dsimp only [euclidCornerKernel]
  rw [← hperm]
  congr 1
  · ext a; fin_cases a <;> rfl
  · ext a
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) a with rfl | rfl | rfl
    · exact congrArg η Sym2.eq_swap
    · rw [Function.comp_apply, hσ1]; exact congrArg η Sym2.eq_swap
    · rw [Function.comp_apply, hσ2]; exact congrArg η Sym2.eq_swap
  · ext a; fin_cases a <;> rfl

end CornerKernels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Hyperbolic interior corner angle $\theta_v^f(u)$ at vertex $v \in f$ of face $f$. -/
noncomputable def hyperFaceCornerAngle (ε : V → ℝ) (η : Sym2 V → ℝ) (u : V → ℝ)
    (f : Finset V) (hf : f.card = 3) (v : V) (hv : v ∈ f) : ℝ :=
  cornerAngle (hyperCornerKernel ε η u) f hf v hv

/-- Euclidean interior corner angle $\theta_v^f(u)$ at vertex $v \in f$ of face $f$. -/
noncomputable def euclidFaceCornerAngle (ε : V → ℝ) (η : Sym2 V → ℝ) (u : V → ℝ)
    (f : Finset V) (hf : f.card = 3) (v : V) (hv : v ∈ f) : ℝ :=
  cornerAngle (euclidCornerKernel ε η u) f hf v hv

omit [Fintype V] in
lemma hyperFaceCornerAngle_faceVerts (ε : V → ℝ) (η : Sym2 V → ℝ) (u : V → ℝ)
    (f : Finset V) (hf : f.card = 3) (a : Fin 3) :
    hyperFaceCornerAngle ε η u f hf (faceVerts f hf a) (faceVerts_mem f hf a) =
      hyperAngle (triVert (faceVerts f hf) ε) (triEdge (faceVerts f hf) η)
        (triVert (faceVerts f hf) u) a := by
  let g := faceVerts f hf
  have h01 : g a ≠ g (triNext a) := fun h ↦ (triNext_ne_self a).symm (g.injective h)
  have h02 : g a ≠ g (triPrev a) := fun h ↦ (triPrev_ne_self a).symm (g.injective h)
  have h12 : g (triNext a) ≠ g (triPrev a) := fun h ↦ triNext_ne_triPrev a (g.injective h)
  have hfeq : f = {g a, g (triNext a), g (triPrev a)} := by
    rw [face_eq_triple_faceVerts f hf]
    ext x
    fin_cases a <;>
      simp [g, triNext_zero, triNext_one, triNext_two, triPrev_zero, triPrev_one, triPrev_two] <;>
      tauto
  have hca : hyperFaceCornerAngle ε η u f hf (g a) (faceVerts_mem f hf a) =
      hyperCornerKernel ε η u (g a) (g (triNext a)) (g (triPrev a)) := by
    have hcard3 : ({g a, g (triNext a), g (triPrev a)} : Finset V).card = 3 := hfeq ▸ hf
    have hmem3 : g a ∈ ({g a, g (triNext a), g (triPrev a)} : Finset V) := by simp
    have hcongr : cornerAngle (hyperCornerKernel ε η u) f hf (g a) (faceVerts_mem f hf a) =
        cornerAngle (hyperCornerKernel ε η u) {g a, g (triNext a), g (triPrev a)} hcard3
          (g a) hmem3 := by
      simp only [hfeq]
    rw [hyperFaceCornerAngle, hcongr]
    exact cornerAngle_triple (hyperCornerKernel_symm ε η u) h01 h02 h12 hcard3 hmem3
  rw [hca]
  clear h01 h02 h12 hfeq hca
  have hσ0 : Equiv.addLeft a 0 = a := by fin_cases a <;> rfl
  have hperm := hyperAngle_perm (Equiv.addLeft a) (triVert g ε) (triEdge g η) (triVert g u) 0
  rw [hσ0] at hperm
  dsimp only [hyperCornerKernel]
  rw [← hperm]
  have hfin3 : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  have h_idx : ∀ b : Fin 3, ![g a, g (triNext a), g (triPrev a)] b = g (a + b) := fun b ↦ by
    rcases hfin3 a with rfl | rfl | rfl <;>
      [rw [triNext_zero, triPrev_zero]; rw [triNext_one, triPrev_one];
        rw [triNext_two, triPrev_two]] <;>
      rcases hfin3 b with rfl | rfl | rfl <;> rfl
  simp_rw [h_idx]
  congr 1
  ext b; rw [Function.comp_apply, Equiv.coe_addLeft, triEdge_apply]
  rcases hfin3 b with rfl | rfl | rfl <;>
    [rw [triNext_zero, triPrev_zero]; rw [triNext_one, triPrev_one];
      rw [triNext_two, triPrev_two]] <;>
    rcases hfin3 a with rfl | rfl | rfl <;> rfl

omit [Fintype V] in
lemma euclidFaceCornerAngle_faceVerts (ε : V → ℝ) (η : Sym2 V → ℝ) (u : V → ℝ)
    (f : Finset V) (hf : f.card = 3) (a : Fin 3) :
    euclidFaceCornerAngle ε η u f hf (faceVerts f hf a) (faceVerts_mem f hf a) =
      euclidAngle (triVert (faceVerts f hf) ε) (triEdge (faceVerts f hf) η)
        (triVert (faceVerts f hf) u) a := by
  let g := faceVerts f hf
  have h01 : g a ≠ g (a + 1) := fun h ↦ by
    have := g.injective h; fin_cases a <;> cases this
  have h02 : g a ≠ g (a + 2) := fun h ↦ by
    have := g.injective h; fin_cases a <;> cases this
  have h12 : g (a + 1) ≠ g (a + 2) := fun h ↦ by
    have := g.injective h; fin_cases a <;> cases this
  have hfeq : f = {g a, g (a + 1), g (a + 2)} := by
    rw [face_eq_triple_faceVerts f hf]
    ext x
    fin_cases a <;> simp [g] <;> tauto
  have hca : euclidFaceCornerAngle ε η u f hf (g a) (faceVerts_mem f hf a) =
      euclidCornerKernel ε η u (g a) (g (a + 1)) (g (a + 2)) := by
    have hcard3 : ({g a, g (a + 1), g (a + 2)} : Finset V).card = 3 := hfeq ▸ hf
    have hmem3 : g a ∈ ({g a, g (a + 1), g (a + 2)} : Finset V) := by simp
    have hcongr : cornerAngle (euclidCornerKernel ε η u) f hf (g a) (faceVerts_mem f hf a) =
        cornerAngle (euclidCornerKernel ε η u) {g a, g (a + 1), g (a + 2)} hcard3
          (g a) hmem3 := by
      simp only [hfeq]
    rw [euclidFaceCornerAngle, hcongr]
    exact cornerAngle_triple (euclidCornerKernel_symm ε η u) h01 h02 h12 hcard3 hmem3
  rw [hca]
  clear h01 h02 h12 hfeq hca
  have hσ0 : Equiv.addLeft a 0 = a := by fin_cases a <;> rfl
  have hperm := euclidAngle_comp_perm (triVert g ε) (triEdge g η) (triVert g u) (Equiv.addLeft a) 0
  rw [hσ0] at hperm
  dsimp only [euclidCornerKernel]
  rw [← hperm]
  have hfin3 : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases hfin3 a with rfl | rfl | rfl <;>
    (congr 1
     · (ext b; simp only [Function.comp_apply, Equiv.coe_addLeft, triVert_def]
        rcases hfin3 b with rfl | rfl | rfl <;> rfl)
     · (ext b; simp only [Function.comp_apply, Equiv.coe_addLeft, triEdge_apply]
        rcases hfin3 b with rfl | rfl | rfl <;> rfl)
     · (ext b; simp only [Function.comp_apply, Equiv.coe_addLeft, triVert_def]
        rcases hfin3 b with rfl | rfl | rfl <;> rfl))

/-- Discrete hyperbolic combinatorial curvature $K_i^H(u) = 2\pi - \sum_{f \ni i} \theta_i^f(u)$ at
vertex $i \in V$. -/
noncomputable def hyperSurfaceCurvature (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) : ℝ :=
  T.combinatorialCurvature (fun f hf v hv ↦ hyperFaceCornerAngle ε η u f (T.face_card f hf) v hv) i

lemma hyperSurfaceCurvature_def (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) :
    hyperSurfaceCurvature T ε η u i =
      T.combinatorialCurvature
        (fun f hf v hv ↦ hyperFaceCornerAngle ε η u f (T.face_card f hf) v hv) i := rfl

/-- Discrete Euclidean combinatorial curvature $K_i^E(u) = 2\pi - \sum_{f \ni i} \theta_i^f(u)$ at
vertex $i \in V$. -/
noncomputable def euclidSurfaceCurvature (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) : ℝ :=
  T.combinatorialCurvature (fun f hf v hv ↦ euclidFaceCornerAngle ε η u f (T.face_card f hf) v hv) i

lemma euclidSurfaceCurvature_def (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) :
    euclidSurfaceCurvature T ε η u i =
      T.combinatorialCurvature
        (fun f hf v hv ↦ euclidFaceCornerAngle ε η u f (T.face_card f hf) v hv) i := rfl

lemma hyperSurfaceCurvature_eq_sum_faces (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) :
    hyperSurfaceCurvature T ε η u i =
      2 * Real.pi - ∑ f ∈ T.faces.attach, ∑ a : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i then
          hyperAngle (triVert (faceVerts f.val (T.face_card f.val f.property)) ε)
            (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a
        else 0 := by
  rw [hyperSurfaceCurvature_def, TriangulatedSurface.combinatorialCurvature_def,
    TriangulatedSurface.coneAngle_def]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let g := faceVerts f.val (T.face_card f.val f.property)
  by_cases hi : i ∈ f.val
  · rw [dite_eq_left hi]
    have hmem : i ∈ Finset.univ.image g := by rwa [image_faceVerts]
    obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp hmem
    have hsingle : (∑ a : Fin 3, if g a = i then
        hyperAngle (triVert g ε) (triEdge g η) (triVert g u) a else 0) =
        hyperAngle (triVert g ε) (triEdge g η) (triVert g u) a₀ := by
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro b _ hb
        rw [ite_eq_right]; intro h; exact hb (g.injective (h.trans ha₀.symm))
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [hsingle]
    have hca := hyperFaceCornerAngle_faceVerts ε η u f.val (T.face_card f.val f.property) a₀
    subst ha₀
    exact hca
  · rw [dite_eq_right hi, eq_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [ite_eq_right]; intro h; exact hi (h ▸ faceVerts_mem f.val (T.face_card f.val f.property) a)

lemma euclidSurfaceCurvature_eq_sum_faces (T : TriangulatedSurface V) (ε : V → ℝ) (η : Sym2 V → ℝ)
    (u : V → ℝ) (i : V) :
    euclidSurfaceCurvature T ε η u i =
      2 * Real.pi - ∑ f ∈ T.faces.attach, ∑ a : Fin 3,
        if faceVerts f.val (T.face_card f.val f.property) a = i then
          euclidAngle (triVert (faceVerts f.val (T.face_card f.val f.property)) ε)
            (triEdge (faceVerts f.val (T.face_card f.val f.property)) η)
            (triVert (faceVerts f.val (T.face_card f.val f.property)) u) a
        else 0 := by
  rw [euclidSurfaceCurvature_def, TriangulatedSurface.combinatorialCurvature_def,
    TriangulatedSurface.coneAngle_def]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  let g := faceVerts f.val (T.face_card f.val f.property)
  by_cases hi : i ∈ f.val
  · rw [dite_eq_left hi]
    have hmem : i ∈ Finset.univ.image g := by rwa [image_faceVerts]
    obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp hmem
    have hsingle : (∑ a : Fin 3, if g a = i then
        euclidAngle (triVert g ε) (triEdge g η) (triVert g u) a else 0) =
        euclidAngle (triVert g ε) (triEdge g η) (triVert g u) a₀ := by
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro b _ hb
        rw [ite_eq_right]; intro h; exact hb (g.injective (h.trans ha₀.symm))
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [hsingle]
    have hca := euclidFaceCornerAngle_faceVerts ε η u f.val (T.face_card f.val f.property) a₀
    subst ha₀
    exact hca
  · rw [dite_eq_right hi, eq_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [ite_eq_right]; intro h; exact hi (h ▸ faceVerts_mem f.val (T.face_card f.val f.property) a)

lemma face_triEdge_mem_edges (T : TriangulatedSurface V) {f : Finset V} (hf : f ∈ T.faces)
    (k : Fin 3) : triEdge (faceVerts f (T.face_card f hf)) id k ∈ T.edges := by
  let g := faceVerts f (T.face_card f hf)
  exact T.edge_mem_of_face f hf _ (faceVerts_mem f _ _) _ (faceVerts_mem f _ _)
    (fun h ↦ by have := g.injective h; fin_cases k <;> cases this)

/-- Under generalized Thurston circle-packing weights, every vertex curvature in hyperbolic
background geometry satisfies $K_i^H(u) < 2\pi$ for all $u \in \mathbb{R}_-^V$. -/
theorem hyperSurfaceCurvature_lt_two_pi {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) (i : V) :
    hyperSurfaceCurvature T (fun _ ↦ 1) η u i < 2 * Real.pi := by
  rw [hyperSurfaceCurvature_def, TriangulatedSurface.combinatorialCurvature_def,
    TriangulatedSurface.coneAngle_def]
  obtain ⟨f₀, hf₀, hif₀⟩ := T.vertex_in_face i
  have hface_pos : ∀ (f : Finset V) (hf : f ∈ T.faces) (h : i ∈ f),
      0 < hyperFaceCornerAngle (fun _ ↦ 1) η u f (T.face_card f hf) i h := by
    intro f hf h
    let g := faceVerts f (T.face_card f hf)
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ((image_faceVerts f (T.face_card f hf)).symm ▸ h)
    have hadm := isHyperTriAdmissible_of_thurston
      (fun k ↦ hη _ (face_triEdge_mem_edges T hf k))
      (hS.hyperTriStructCond hf g (image_faceVerts f _)) (fun c ↦ hu (g c))
    have hca := hyperFaceCornerAngle_faceVerts (fun _ ↦ 1) η u f (T.face_card f hf) a
    have hswap : hyperFaceCornerAngle (fun _ ↦ 1) η u f (T.face_card f hf) i h =
        hyperFaceCornerAngle (fun _ ↦ 1) η u f (T.face_card f hf) (g a)
          (faceVerts_mem f (T.face_card f hf) a) := by
      revert h; rw [← ha]; intro; rfl
    rw [hswap, hca]; exact hyperAngle_pos hadm a
  have hpos : 0 < ∑ f ∈ T.faces.attach, if h : i ∈ f.val then
      hyperFaceCornerAngle (fun _ ↦ 1) η u f.val (T.face_card f.val f.property) i h else 0 :=
    lt_of_lt_of_le (by rw [dite_eq_left hif₀]; exact hface_pos f₀ hf₀ hif₀)
      (Finset.single_le_sum (fun f _ ↦ by
        split_ifs with h; exacts [(hface_pos f.val f.property h).le, le_rfl])
        (Finset.mem_attach T.faces ⟨f₀, hf₀⟩))
  linarith

/-- Under generalized Thurston circle-packing weights, every vertex curvature in Euclidean
background geometry satisfies $K_i^E(u) < 2\pi$ for all $u \in \mathbb{R}^V$. -/
theorem euclidSurfaceCurvature_lt_two_pi {T : TriangulatedSurface V} {η : Sym2 V → ℝ}
    (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1) (hS : IsStructCond T (fun _ ↦ 1) η)
    (u : V → ℝ) (i : V) :
    euclidSurfaceCurvature T (fun _ ↦ 1) η u i < 2 * Real.pi := by
  rw [euclidSurfaceCurvature_def, TriangulatedSurface.combinatorialCurvature_def,
    TriangulatedSurface.coneAngle_def]
  obtain ⟨f₀, hf₀, hif₀⟩ := T.vertex_in_face i
  have hface_pos : ∀ (f : Finset V) (hf : f ∈ T.faces) (h : i ∈ f),
      0 < euclidFaceCornerAngle (fun _ ↦ 1) η u f (T.face_card f hf) i h := by
    intro f hf h
    let g := faceVerts f (T.face_card f hf)
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp ((image_faceVerts f (T.face_card f hf)).symm ▸ h)
    have hadm := isEuclidTriAdmissible_of_thurston
      (fun k ↦ hη _ (face_triEdge_mem_edges T hf k))
      (hS.euclidTriStructCond hf g (image_faceVerts f _)) (triVert g u)
    have hca := euclidFaceCornerAngle_faceVerts (fun _ ↦ 1) η u f (T.face_card f hf) a
    have hswap : euclidFaceCornerAngle (fun _ ↦ 1) η u f (T.face_card f hf) i h =
        euclidFaceCornerAngle (fun _ ↦ 1) η u f (T.face_card f hf) (g a)
          (faceVerts_mem f (T.face_card f hf) a) := by
      revert h; rw [← ha]; intro; rfl
    rw [hswap, hca]; exact euclidAngle_pos hadm a
  have hpos : 0 < ∑ f ∈ T.faces.attach, if h : i ∈ f.val then
      euclidFaceCornerAngle (fun _ ↦ 1) η u f.val (T.face_card f.val f.property) i h else 0 :=
    lt_of_lt_of_le (by rw [dite_eq_left hif₀]; exact hface_pos f₀ hf₀ hif₀)
      (Finset.single_le_sum (fun f _ ↦ by
        split_ifs with h; exacts [(hface_pos f.val f.property h).le, le_rfl])
        (Finset.mem_attach T.faces ⟨f₀, hf₀⟩))
  linarith

/-- Euclidean discrete Gauss--Bonnet theorem on a closed triangulated surface:
$\sum_{i \in V} K_i^E(u) = 2\pi \chi(M)$. -/
theorem sum_euclidSurfaceCurvature_eq_two_pi_eulerChar {T : TriangulatedSurface V}
    {η : Sym2 V → ℝ} (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1)
    (hS : IsStructCond T (fun _ ↦ 1) η) (u : V → ℝ) :
    ∑ i : V, euclidSurfaceCurvature T (fun _ ↦ 1) η u i = 2 * Real.pi * (T.eulerChar : ℝ) := by
  refine T.sum_combinatorialCurvature_eq_two_pi_eulerChar _ fun f hf ↦ ?_
  let g := faceVerts f (T.face_card f hf)
  rw [← sum_faceVerts_attach_eq f (T.face_card f hf)]
  simp_rw [euclidFaceCornerAngle_faceVerts]
  have hadm := isEuclidTriAdmissible_of_thurston
    (fun k ↦ hη _ (face_triEdge_mem_edges T hf k))
    (hS.euclidTriStructCond hf g (image_faceVerts f _))
    (triVert g u)
  exact euclidAngleSum_eq_pi hadm

/-- Strict hyperbolic discrete Gauss--Bonnet inequality on a closed triangulated surface:
$\sum_{i \in V} K_i^H(u) > 2\pi \chi(M)$. -/
theorem two_pi_eulerChar_lt_sum_hyperSurfaceCurvature {T : TriangulatedSurface V}
    {η : Sym2 V → ℝ} (hη : ∀ e ∈ T.edges, -1 < η e ∧ η e ≤ 1)
    (hS : IsStructCond T (fun _ ↦ 1) η) {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V) :
    2 * Real.pi * (T.eulerChar : ℝ) < ∑ i : V, hyperSurfaceCurvature T (fun _ ↦ 1) η u i := by
  refine T.two_pi_eulerChar_lt_sum_combinatorialCurvature _ fun f hf ↦ ?_
  let g := faceVerts f (T.face_card f hf)
  rw [← sum_faceVerts_attach_eq f (T.face_card f hf)]
  simp_rw [hyperFaceCornerAngle_faceVerts]
  have hadm := isHyperTriAdmissible_of_thurston
    (fun k ↦ by simpa [triEdge_apply] using hη _ (face_triEdge_mem_edges T hf k))
    (hS.hyperTriStructCond hf g (image_faceVerts f _))
    (fun a ↦ hu (g a))
  have harea := hyperArea_pos hadm
  rw [hyperArea_def, Fin.sum_univ_three] at harea
  rw [Fin.sum_univ_three]
  dsimp only [g] at harea
  simp only [triVert_def] at harea ⊢
  linarith

/-- Scale invariance of Euclidean surface curvature under uniform shifts
$u \mapsto u + c \mathbf{1}$. -/
theorem euclidSurfaceCurvature_add_const (T : TriangulatedSurface V) (ε : V → ℝ)
    (η : Sym2 V → ℝ) (u : V → ℝ) (c : ℝ) :
    euclidSurfaceCurvature T ε η (fun i ↦ u i + c) = euclidSurfaceCurvature T ε η u := by
  ext i
  simp only [euclidSurfaceCurvature_eq_sum_faces, triVert_def]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with h
  · exact congrFun (euclidAngle_add_const _ _ _ c) a
  · rfl

/-- Ideal circle-pattern exterior angle condition $\mathbf{(C1)}$ on a triangulated surface:
around every triangular face $f$, the three exterior intersection angles sum to $\pi$. -/
def IsIdealAngleCond (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) : Prop :=
  (∀ e ∈ T.edges, 0 < Θ e ∧ Θ e < Real.pi) ∧
    ∀ f ∈ T.faces, ∑ e ∈ T.edges.filter (fun e ↦ ∀ v ∈ e, v ∈ f), Θ e = Real.pi

lemma isIdealAngleCond_def (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) :
    IsIdealAngleCond T Θ =
      ((∀ e ∈ T.edges, 0 < Θ e ∧ Θ e < Real.pi) ∧
        ∀ f ∈ T.faces, ∑ e ∈ T.edges.filter (fun e ↦ ∀ v ∈ e, v ∈ f), Θ e = Real.pi) := rfl

@[simp, grind =]
lemma isIdealAngleCond_iff {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ} :
    IsIdealAngleCond T Θ ↔
      (∀ e ∈ T.edges, 0 < Θ e ∧ Θ e < Real.pi) ∧
        ∀ f ∈ T.faces, ∑ e ∈ T.edges.filter (fun e ↦ ∀ v ∈ e, v ∈ f), Θ e = Real.pi := Iff.rfl

private lemma filter_edges_in_triple_eq {T : TriangulatedSurface V} {f : Finset V}
    (hf : f ∈ T.faces) {q s t : V} (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    (hfeq : f = {q, s, t}) :
    T.edges.filter (fun e ↦ ∀ v ∈ e, v ∈ f) = {s(q, s), s(q, t), s(s, t)} := by
  have hq : q ∈ f := by simp [hfeq]
  have hs : s ∈ f := by simp [hfeq]
  have ht : t ∈ f := by simp [hfeq]
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hsub⟩
      have hxy : x ≠ y := T.ne_of_mem_edges he
      have hx := hsub x (Sym2.mem_mk_left x y)
      have hy := hsub y (Sym2.mem_mk_right x y)
      simp only [hfeq, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact absurd rfl hxy | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
        exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
        exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap)
    · rintro (heq | heq | heq) <;> rw [heq] <;>
        first
        | exact ⟨T.edge_mem_of_face f hf q hq s hs hqs, fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
        | exact ⟨T.edge_mem_of_face f hf q hq t ht hqt, fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
        | exact ⟨T.edge_mem_of_face f hf s hs t ht hst, fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩

private lemma sum_edges_in_triple_eq {T : TriangulatedSurface V} {f : Finset V}
    (hf : f ∈ T.faces) {q s t : V} (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    (hfeq : f = {q, s, t}) (w : Sym2 V → ℝ) :
    ∑ e ∈ T.edges.filter (fun e ↦ ∀ v ∈ e, v ∈ f), w e = w s(q, s) + w s(q, t) + w s(s, t) := by
  have hne1 : s(q, s) ≠ s(q, t) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> [exact hst h1; exact hqt h1]
  have hne2 : s(q, s) ≠ s(s, t) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hqs h1; exact hqt h1]
  have hne3 : s(q, t) ≠ s(s, t) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> [exact hqs h1; exact hst h1.symm]
  rw [filter_edges_in_triple_eq hf hqs hqt hst hfeq,
    Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton, add_assoc]

private lemma neg_one_lt_cos_of_mem_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    -1 < Real.cos θ :=
  Real.cos_pi ▸ Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩)
    (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hpi

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    Real.cos θ < 1 :=
  Real.cos_zero ▸ Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
    (Set.mem_Icc.mpr ⟨h0.le, hpi.le⟩) h0

/-- Exterior intersection angles $\Theta(e) \in (0, \pi)$ satisfying condition $\mathbf{(C1)}$
induce generalized Thurston circle-packing weights $\eta(e) = \cos \Theta(e) \in (-1, 1)$
satisfying `IsStructCond`. -/
theorem IsIdealAngleCond.isGeneralizedThurston {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) :
    IsGeneralizedThurstonCirclePacking T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) := by
  have hcos_bounds : ∀ e ∈ T.edges, -1 < Real.cos (Θ e) ∧ Real.cos (Θ e) < 1 := fun e he ↦ by
    obtain ⟨h0, hpi⟩ := hΘ.1 e he
    exact ⟨neg_one_lt_cos_of_mem_Ioo h0 hpi, cos_lt_one_of_mem_Ioo h0 hpi⟩
  refine ⟨fun _ ↦ rfl, fun e he ↦ ⟨(hcos_bounds e he).1, (hcos_bounds e he).2.le⟩,
    ⟨fun _ ↦ Or.inr rfl, fun i j hij ↦ ?_, fun f hf q hq s hs t ht hqs hqt hst ↦ ?_⟩⟩
  · linarith [(hcos_bounds s(i, j) hij).1]
  · have hfeq : f = {q, s, t} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [T.face_card f hf, Finset.card_insert_of_notMem (by simp [hqs, hqt]),
          Finset.card_pair hst]
    have hsum := hΘ.2 f hf
    rw [sum_edges_in_triple_eq hf hqs hqt hst hfeq Θ] at hsum
    have hsin1 := Real.sin_pos_of_pos_of_lt_pi
      (hΘ.1 s(q, s) (T.edge_mem_of_face f hf q hq s hs hqs)).1
      (hΘ.1 s(q, s) (T.edge_mem_of_face f hf q hq s hs hqs)).2
    have hsin2 := Real.sin_pos_of_pos_of_lt_pi
      (hΘ.1 s(q, t) (T.edge_mem_of_face f hf q hq t ht hqt)).1
      (hΘ.1 s(q, t) (T.edge_mem_of_face f hf q hq t ht hqt)).2
    have hcos_st : Real.cos (Θ s(s, t)) = -Real.cos (Θ s(q, s) + Θ s(q, t)) := by
      have heq : Θ s(s, t) = Real.pi - (Θ s(q, s) + Θ s(q, t)) := by linarith
      rw [heq, Real.cos_pi_sub]
    dsimp only
    rw [one_mul, hcos_st, Real.cos_add]
    have hpos : 0 < Real.sin (Θ s(q, s)) * Real.sin (Θ s(q, t)) := mul_pos hsin1 hsin2
    linarith

private lemma ideal_cos_bounds {Θ0 Θ1 Θ2 : ℝ}
    (hΘ0 : 0 < Θ0 ∧ Θ0 < Real.pi) (hΘ1 : 0 < Θ1 ∧ Θ1 < Real.pi) (hΘ2 : 0 < Θ2 ∧ Θ2 < Real.pi)
    (k : Fin 3) :
    -1 < ![Real.cos Θ0, Real.cos Θ1, Real.cos Θ2] k ∧
      ![Real.cos Θ0, Real.cos Θ1, Real.cos Θ2] k ≤ 1 := by
  fin_cases k
  · exact ⟨neg_one_lt_cos_of_mem_Ioo hΘ0.1 hΘ0.2, (cos_lt_one_of_mem_Ioo hΘ0.1 hΘ0.2).le⟩
  · exact ⟨neg_one_lt_cos_of_mem_Ioo hΘ1.1 hΘ1.2, (cos_lt_one_of_mem_Ioo hΘ1.1 hΘ1.2).le⟩
  · exact ⟨neg_one_lt_cos_of_mem_Ioo hΘ2.1 hΘ2.2, (cos_lt_one_of_mem_Ioo hΘ2.1 hΘ2.2).le⟩

private lemma ideal_cos_face_nonneg {Θ0 Θ1 Θ2 : ℝ}
    (hΘ0 : 0 < Θ0 ∧ Θ0 < Real.pi) (hΘ1 : 0 < Θ1 ∧ Θ1 < Real.pi)
    (hsum : Θ0 + Θ1 + Θ2 = Real.pi) :
    0 ≤ Real.cos Θ2 + Real.cos Θ0 * Real.cos Θ1 := by
  have h : Θ2 = Real.pi - (Θ0 + Θ1) := by linarith
  rw [h, Real.cos_pi_sub, Real.cos_add]
  nlinarith [Real.sin_pos_of_pos_of_lt_pi hΘ0.1 hΘ0.2,
    Real.sin_pos_of_pos_of_lt_pi hΘ1.1 hΘ1.2]

private lemma ideal_hyperTriStructCond {Θ0 Θ1 Θ2 : ℝ}
    (hΘ0 : 0 < Θ0 ∧ Θ0 < Real.pi) (hΘ1 : 0 < Θ1 ∧ Θ1 < Real.pi) (hΘ2 : 0 < Θ2 ∧ Θ2 < Real.pi)
    (hsum : Θ0 + Θ1 + Θ2 = Real.pi) :
    HyperTriStructCond (fun _ ↦ 1) ![Real.cos Θ0, Real.cos Θ1, Real.cos Θ2] := by
  refine HyperTriStructCond.of_mul_pos_and_face_nonneg (fun _ ↦ Or.inr rfl)
    (fun k ↦ by linarith [(ideal_cos_bounds hΘ0 hΘ1 hΘ2 k).1]) (fun k ↦ ?_)
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, triNext_zero, triNext_one,
      triNext_two, triPrev_zero, triPrev_one, triPrev_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul]
  · exact ideal_cos_face_nonneg hΘ1 hΘ2 (by linarith)
  · exact ideal_cos_face_nonneg hΘ2 hΘ0 (by linarith)
  · exact ideal_cos_face_nonneg hΘ0 hΘ1 hsum

private lemma ideal_euclidTriStructCond {Θ0 Θ1 Θ2 : ℝ}
    (hΘ0 : 0 < Θ0 ∧ Θ0 < Real.pi) (hΘ1 : 0 < Θ1 ∧ Θ1 < Real.pi) (hΘ2 : 0 < Θ2 ∧ Θ2 < Real.pi)
    (hsum : Θ0 + Θ1 + Θ2 = Real.pi) :
    EuclidTriStructCond (fun _ ↦ 1) ![Real.cos Θ0, Real.cos Θ1, Real.cos Θ2] := by
  refine ⟨fun _ ↦ Or.inr rfl,
    fun k ↦ by linarith [(ideal_cos_bounds hΘ0 hΘ1 hΘ2 k).1], fun k ↦ ?_⟩
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.zero_add,
      Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
  · exact ideal_cos_face_nonneg hΘ1 hΘ2 (by linarith)
  · exact ideal_cos_face_nonneg hΘ2 hΘ0 (by linarith)
  · exact ideal_cos_face_nonneg hΘ0 hΘ1 hsum

private lemma hyper_aux_angle_lt {r0 r1 Θ : ℝ} (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hΘ0 : 0 < Θ) (hΘpi : Θ < Real.pi) :
    let X0 := Real.cosh r0
    let X1 := Real.cosh r1
    let Y0 := Real.sinh r0
    let Y1 := Real.sinh r1
    let c := X0 * X1 + Real.cos Θ * Y0 * Y1
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ < Θ ∧
      Real.cos ϑ = (X0 * c - X1) / (Y0 * Real.sqrt (c ^ 2 - 1)) ∧
      Real.sin ϑ = (Y1 * Real.sin Θ) / Real.sqrt (c ^ 2 - 1) := by
  intro X0 X1 Y0 Y1 c
  have hcos_gt : -1 < Real.cos Θ := neg_one_lt_cos_of_mem_Ioo hΘ0 hΘpi
  have hcos_lt : Real.cos Θ < 1 := cos_lt_one_of_mem_Ioo hΘ0 hΘpi
  have hsin_pos : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  have hX0 : 1 < X0 := Real.one_lt_cosh.mpr hr0.ne'
  have hX1 : 1 < X1 := Real.one_lt_cosh.mpr hr1.ne'
  have hY0 : 0 < Y0 := Real.sinh_pos_iff.mpr hr0
  have hY1 : 0 < Y1 := Real.sinh_pos_iff.mpr hr1
  have hC0_sq : X0 ^ 2 - Y0 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r0
  have hC1_sq : X1 ^ 2 - Y1 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r1
  have hc_gt : 1 < c := by
    have hsub : X0 * X1 - Y0 * Y1 = Real.cosh (r0 - r1) := (Real.cosh_sub r0 r1).symm
    have h1 : 1 ≤ X0 * X1 - Y0 * Y1 := hsub ▸ Real.one_le_cosh (r0 - r1)
    have h1c : 0 < 1 + Real.cos Θ := by linarith
    have hprod : 0 < (1 + Real.cos Θ) * Y0 * Y1 := by positivity
    dsimp [c]; linarith
  have hc2_pos : 0 < c ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < Real.sqrt (c ^ 2 - 1) := Real.sqrt_pos.mpr hc2_pos
  have hs_sq : Real.sqrt (c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt hc2_pos.le
  have hc_eq : c = X0 * X1 + Real.cos Θ * Y0 * Y1 := rfl
  have hnum_id : (X0 * c - X1) ^ 2 + (Y0 * Y1 * Real.sin Θ) ^ 2 = Y0 ^ 2 * (c ^ 2 - 1) := by
    have h1 : (X0 * c - X1) ^ 2 - Y0 ^ 2 * (c ^ 2 - 1) =
        (c - X0 * X1) ^ 2 - Y0 ^ 2 * (X1 ^ 2 - 1) := by
      linear_combination (c ^ 2 - X1 ^ 2) * hC0_sq
    have h2 : c - X0 * X1 = Real.cos Θ * Y0 * Y1 := by rw [hc_eq]; ring
    have h3 : (c - X0 * X1) ^ 2 - Y0 ^ 2 * (X1 ^ 2 - 1) + (Y0 * Y1 * Real.sin Θ) ^ 2 = 0 := by
      rw [h2]
      linear_combination -Y0 ^ 2 * hC1_sq + (Y0 * Y1) ^ 2 * Real.cos_sq_add_sin_sq Θ
    linarith
  have hpyth : ((X0 * c - X1) / (Y0 * Real.sqrt (c ^ 2 - 1))) ^ 2 +
      ((Y1 * Real.sin Θ) / Real.sqrt (c ^ 2 - 1)) ^ 2 = 1 := by
    rw [div_pow, div_pow, mul_pow, hs_sq]
    have hden_ne : Y0 ^ 2 * (c ^ 2 - 1) ≠ 0 := by positivity
    rw [div_add_div _ _ hden_ne hc2_pos.ne']
    rw [div_eq_one_iff_eq (mul_ne_zero hden_ne hc2_pos.ne')]
    linear_combination (c ^ 2 - 1) * hnum_id
  have hsin_sq_pos : 0 < ((Y1 * Real.sin Θ) / Real.sqrt (c ^ 2 - 1)) ^ 2 := by positivity
  have hsq_lt : ((X0 * c - X1) / (Y0 * Real.sqrt (c ^ 2 - 1))) ^ 2 < 1 := by linarith
  have hcos_bounds : -1 < (X0 * c - X1) / (Y0 * Real.sqrt (c ^ 2 - 1)) ∧
      (X0 * c - X1) / (Y0 * Real.sqrt (c ^ 2 - 1)) < 1 :=
    ⟨by nlinarith, by nlinarith⟩
  refine ⟨Real.arccos ((X0 * c - X1) / (Y0 * Real.sqrt (c ^ 2 - 1))),
    Real.arccos_pos.mpr hcos_bounds.2, ?_,
    Real.cos_arccos hcos_bounds.1.le hcos_bounds.2.le, ?_⟩
  · have hcos_cmp : Real.cos Θ < (X0 * c - X1) / (Y0 * Real.sqrt (c ^ 2 - 1)) := by
      rw [lt_div_iff₀ (mul_pos hY0 hs_pos)]
      have hdiff_sq : (X0 * c - X1) ^ 2 - (Real.cos Θ * (Y0 * Real.sqrt (c ^ 2 - 1))) ^ 2 =
          Y0 ^ 2 * Real.sin Θ ^ 2 * (c ^ 2 - X1 ^ 2) := by
        rw [mul_pow, mul_pow, hs_sq]
        linear_combination hnum_id - Y0 ^ 2 * (c ^ 2 - 1) * Real.cos_sq_add_sin_sq Θ +
          (Y0 ^ 2 * Real.sin Θ ^ 2) * hC1_sq
      rcases lt_or_ge 0 (Real.cos Θ) with hcp | hcn
      · have hlhs_pos : 0 < X0 * c - X1 := by
          have : X0 * c - X1 = Y0 * (Y0 * X1 + Real.cos Θ * X0 * Y1) := by
            rw [hc_eq]; linear_combination X1 * hC0_sq
          rw [this]; positivity
        have hcX1 : X1 < c := by
          have : X1 < X0 * X1 := lt_mul_of_one_lt_left (zero_lt_one.trans hX1) hX0
          have : 0 < Real.cos Θ * Y0 * Y1 := by positivity
          rw [hc_eq]; linarith
        have hsq_gt : (Real.cos Θ * (Y0 * Real.sqrt (c ^ 2 - 1))) ^ 2 < (X0 * c - X1) ^ 2 := by
          have hc2_X1 : 0 < c ^ 2 - X1 ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hcX1)
          have : 0 < Y0 ^ 2 * Real.sin Θ ^ 2 * (c ^ 2 - X1 ^ 2) := by positivity
          linarith
        exact (sq_lt_sq₀ (by positivity) hlhs_pos.le).mp hsq_gt
      · rcases le_or_gt 0 (X0 * c - X1) with hpos | hneg
        · rcases eq_or_lt_of_le hcn with hc0 | hc_neg
          · have : X0 * c - X1 = Y0 ^ 2 * X1 := by
              rw [hc_eq, hc0]; linear_combination X1 * hC0_sq
            rw [hc0, zero_mul, this]; positivity
          · have : Real.cos Θ * (Y0 * Real.sqrt (c ^ 2 - 1)) < 0 :=
              mul_neg_of_neg_of_pos hc_neg (mul_pos hY0 hs_pos)
            linarith
        · have hc_neg : Real.cos Θ < 0 := by
            by_contra! hc_nn
            have : X0 * c - X1 = Y0 * (Y0 * X1 + Real.cos Θ * X0 * Y1) := by
              rw [hc_eq]; linear_combination X1 * hC0_sq
            have : 0 < X0 * c - X1 := by rw [this]; positivity
            linarith
          have hc_lt_X1 : c < X1 := by
            have h1 : c < X0 * c := lt_mul_of_one_lt_left (zero_lt_one.trans hc_gt) hX0
            linarith
          have hc2_X1 : c ^ 2 - X1 ^ 2 < 0 := sub_neg.mpr (sq_lt_sq' (by linarith) hc_lt_X1)
          have hsq_lt' : (X0 * c - X1) ^ 2 < (Real.cos Θ * (Y0 * Real.sqrt (c ^ 2 - 1))) ^ 2 := by
            have : Y0 ^ 2 * Real.sin Θ ^ 2 * (c ^ 2 - X1 ^ 2) < 0 :=
              mul_neg_of_pos_of_neg (by positivity) hc2_X1
            linarith
          have hneg_rhs : Real.cos Θ * (Y0 * Real.sqrt (c ^ 2 - 1)) < 0 :=
            mul_neg_of_neg_of_pos hc_neg (mul_pos hY0 hs_pos)
          have hsq_neg : (-(X0 * c - X1)) ^ 2 <
              (-(Real.cos Θ * (Y0 * Real.sqrt (c ^ 2 - 1)))) ^ 2 := by nlinarith
          linarith [(sq_lt_sq₀ (by linarith) (by linarith)).mp hsq_neg]
    conv_rhs => rw [← Real.arccos_cos hΘ0.le hΘpi.le]
    exact Real.arccos_lt_arccos hcos_gt.le hcos_cmp hcos_bounds.2.le
  · have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi
      (Real.arccos_nonneg ((X0 * c - X1) / (Y0 * Real.sqrt (c ^ 2 - 1))))
      (Real.arccos_le_pi ((X0 * c - X1) / (Y0 * Real.sqrt (c ^ 2 - 1))))
    refine (sq_eq_sq₀ hnonneg (by positivity)).mp ?_
    rw [Real.sin_sq, Real.cos_arccos hcos_bounds.1.le hcos_bounds.2.le]
    linarith

private lemma single_tri_hyperAngle_lt_extAngle {Θ0 Θ1 Θ2 : ℝ}
    (hΘ0 : 0 < Θ0 ∧ Θ0 < Real.pi) (hΘ1 : 0 < Θ1 ∧ Θ1 < Real.pi) (hΘ2 : 0 < Θ2 ∧ Θ2 < Real.pi)
    (hsum : Θ0 + Θ1 + Θ2 = Real.pi) (u : Fin 3 → ℝ) (hu : ∀ a, u a < 0) :
    let η : Fin 3 → ℝ := ![Real.cos Θ0, Real.cos Θ1, Real.cos Θ2]
    hyperAngle (fun _ ↦ 1) η u 0 < Real.pi - Θ0 := by
  intro η
  have hstruct := ideal_hyperTriStructCond hΘ0 hΘ1 hΘ2 hsum
  have hadm := isHyperTriAdmissible_of_thurston (ideal_cos_bounds hΘ0 hΘ1 hΘ2) hstruct hu
  set r0 := hyperRadiusOfU (u 0); set r1 := hyperRadiusOfU (u 1); set r2 := hyperRadiusOfU (u 2)
  have hr0 := hyperRadiusOfU_pos (hu 0)
  have hr1 := hyperRadiusOfU_pos (hu 1)
  have hr2 := hyperRadiusOfU_pos (hu 2)
  obtain ⟨ϑ2, hϑ2_pos, hϑ2_lt, hcos2, hsin2⟩ := hyper_aux_angle_lt hr0 hr1 hΘ2.1 hΘ2.2
  obtain ⟨ϑ1, hϑ1_pos, hϑ1_lt, hcos1, hsin1⟩ := hyper_aux_angle_lt hr0 hr2 hΘ1.1 hΘ1.2
  set X0 := Real.cosh r0; set X1 := Real.cosh r1; set X2 := Real.cosh r2
  set Y0 := Real.sinh r0; set Y1 := Real.sinh r1; set Y2 := Real.sinh r2
  set c0 := hyperCoshEdgeLen (fun _ ↦ 1) η u 0
  set c1 := hyperCoshEdgeLen (fun _ ↦ 1) η u 1
  set c2 := hyperCoshEdgeLen (fun _ ↦ 1) η u 2
  have hc0_gt : 1 < c0 := hadm.2.1 0
  have hc1_gt : 1 < c1 := hadm.2.1 1
  have hc2_gt : 1 < c2 := hadm.2.1 2
  have hc0_eq : c0 = X1 * X2 + Real.cos Θ0 * Y1 * Y2 := by
    simpa [c0, X1, X2, Y1, Y2, r1, r2, η, triNext_zero, triPrev_zero] using
      hyperCoshEdgeLen_one_eq_radius (η := η) hu 0
  have hc1_eq : c1 = X0 * X2 + Real.cos Θ1 * Y0 * Y2 := by
    dsimp only [c1, X0, X2, Y0, Y2, r0, r2]
    rw [hyperCoshEdgeLen_one_eq_radius (η := η) hu 1, triNext_one, triPrev_one]
    have hη1 : η 1 = Real.cos Θ1 := rfl; rw [hη1]; ring
  have hc2_eq : c2 = X0 * X1 + Real.cos Θ2 * Y0 * Y1 := by
    simpa [c2, X0, X1, Y0, Y1, r0, r1, η, triNext_two, triPrev_two] using
      hyperCoshEdgeLen_one_eq_radius (η := η) hu 2
  have hC0_sq : X0 ^ 2 - Y0 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r0
  have hY0 : 0 < Y0 := Real.sinh_pos_iff.mpr hr0
  have hs1 : 0 < Real.sqrt (c1 ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hs2 : 0 < Real.sqrt (c2 ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hΘ_id0 : Real.cos Θ0 = Real.sin Θ1 * Real.sin Θ2 - Real.cos Θ1 * Real.cos Θ2 := by
    have : Θ0 = Real.pi - (Θ1 + Θ2) := by linarith
    rw [this, Real.cos_pi_sub, Real.cos_add]; ring
  have hcos_θ0 : Real.cos (hyperAngle (fun _ ↦ 1) η u 0) =
      (c1 * c2 - c0) / (Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1)) := by
    have h := hadm.hyperCosAngle_eq_coshEdge 0
    simp only [triNext_zero, triPrev_zero] at h
    rw [hadm.cos_hyperAngle 0, h]
  have hcos_eq : Real.cos (ϑ1 + ϑ2) = Real.cos (hyperAngle (fun _ ↦ 1) η u 0) := by
    rw [Real.cos_add, hcos1, hcos2, hsin1, hsin2, hcos_θ0, ← hc1_eq, ← hc2_eq]
    have hnum : (X0 * c1 - X2) * (X0 * c2 - X1) - Y0 ^ 2 * Y1 * Y2 * (Real.sin Θ1 * Real.sin Θ2) =
        Y0 ^ 2 * (c1 * c2 - c0) := by
      have h12 : (c1 - X0 * X2) * (c2 - X0 * X1) =
          Y0 ^ 2 * Y1 * Y2 * (Real.cos Θ1 * Real.cos Θ2) := by
        rw [hc1_eq, hc2_eq]; ring
      rw [hc0_eq, hΘ_id0]
      linear_combination h12 + (c1 * c2 - X1 * X2) * hC0_sq
    field_simp [hY0.ne', hs1.ne', hs2.ne']
    linear_combination hnum
  have hθ0_pos : 0 < hyperAngle (fun _ ↦ 1) η u 0 := hyperAngle_pos hadm 0
  have hθ0_lt : hyperAngle (fun _ ↦ 1) η u 0 < Real.pi := hyperAngle_lt_pi hadm 0
  have hsum_lt_pi : ϑ1 + ϑ2 < Real.pi := by linarith
  have heq_ang : ϑ1 + ϑ2 = hyperAngle (fun _ ↦ 1) η u 0 :=
    Real.strictAntiOn_cos.injOn
      (Set.mem_Icc.mpr ⟨by linarith, hsum_lt_pi.le⟩)
      (Set.mem_Icc.mpr ⟨hθ0_pos.le, hθ0_lt.le⟩) hcos_eq
  linarith

private lemma euclid_aux_angle_lt {r0 r1 Θ : ℝ} (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hΘ0 : 0 < Θ) (hΘpi : Θ < Real.pi) :
    let l := Real.sqrt (r0 ^ 2 + r1 ^ 2 + 2 * Real.cos Θ * r0 * r1)
    ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ < Θ ∧
      Real.cos ϑ = (r0 + r1 * Real.cos Θ) / l ∧
      Real.sin ϑ = (r1 * Real.sin Θ) / l := by
  intro l
  have hcos_gt : -1 < Real.cos Θ := neg_one_lt_cos_of_mem_Ioo hΘ0 hΘpi
  have hcos_lt : Real.cos Θ < 1 := cos_lt_one_of_mem_Ioo hΘ0 hΘpi
  have hsin_pos : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi hΘ0 hΘpi
  have hs_pos : 0 < r0 ^ 2 + r1 ^ 2 + 2 * Real.cos Θ * r0 * r1 := by
    nlinarith [sq_nonneg (r0 - r1), mul_pos hr0 hr1]
  have hl_pos : 0 < l := Real.sqrt_pos.mpr hs_pos
  have hl_sq : l ^ 2 = r0 ^ 2 + r1 ^ 2 + 2 * Real.cos Θ * r0 * r1 := Real.sq_sqrt hs_pos.le
  have hpyth : ((r0 + r1 * Real.cos Θ) / l) ^ 2 + ((r1 * Real.sin Θ) / l) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_iff (sq_pos_of_pos hl_pos).ne', one_mul, hl_sq]
    linear_combination r1 ^ 2 * Real.cos_sq_add_sin_sq Θ
  have hsin_sq_pos : 0 < ((r1 * Real.sin Θ) / l) ^ 2 := by positivity
  have hsq_lt : ((r0 + r1 * Real.cos Θ) / l) ^ 2 < 1 := by linarith
  have hcos_bounds : -1 < (r0 + r1 * Real.cos Θ) / l ∧ (r0 + r1 * Real.cos Θ) / l < 1 :=
    ⟨by nlinarith, by nlinarith⟩
  refine ⟨Real.arccos ((r0 + r1 * Real.cos Θ) / l),
    Real.arccos_pos.mpr hcos_bounds.2, ?_,
    Real.cos_arccos hcos_bounds.1.le hcos_bounds.2.le, ?_⟩
  · have hcos_cmp : Real.cos Θ < (r0 + r1 * Real.cos Θ) / l := by
      rw [lt_div_iff₀ hl_pos]
      rcases le_or_gt (Real.cos Θ) 0 with hc | hc
      · have hdiff_lt_l : r1 - r0 < l := by
          rcases le_or_gt r1 r0 with hle | hlt
          · linarith
          · have hsq : (r1 - r0) ^ 2 < l ^ 2 := by
              rw [hl_sq]; nlinarith [mul_pos hr0 hr1]
            exact (sq_lt_sq₀ (by linarith) hl_pos.le).mp hsq
        have hpos_a : 0 < r0 * (1 + Real.cos Θ) := mul_pos hr0 (by linarith)
        have hnn_b : 0 ≤ (-Real.cos Θ) * (r0 + l - r1) :=
          mul_nonneg (by linarith) (by linarith)
        have hid : r0 + r1 * Real.cos Θ - Real.cos Θ * l =
            r0 * (1 + Real.cos Θ) + (-Real.cos Θ) * (r0 + l - r1) := by ring
        linarith
      · have hpos1 : 0 < r0 + r1 * Real.cos Θ := by positivity
        have hpos2 : 0 < Real.cos Θ * l := by positivity
        refine (sq_lt_sq₀ hpos2.le hpos1.le).mp ?_
        rw [mul_pow, hl_sq]
        have hid : (r0 + r1 * Real.cos Θ) ^ 2 - Real.cos Θ ^ 2 *
            (r0 ^ 2 + r1 ^ 2 + 2 * Real.cos Θ * r0 * r1) =
            r0 * (r0 + 2 * r1 * Real.cos Θ) * Real.sin Θ ^ 2 := by
          linear_combination -(r0 ^ 2 + 2 * r0 * r1 * Real.cos Θ) * Real.cos_sq_add_sin_sq Θ
        have hsin_sq : 0 < Real.sin Θ ^ 2 := sq_pos_of_pos hsin_pos
        have hr_term : 0 < r0 * (r0 + 2 * r1 * Real.cos Θ) := by positivity
        nlinarith
    conv_rhs => rw [← Real.arccos_cos hΘ0.le hΘpi.le]
    exact Real.arccos_lt_arccos hcos_gt.le hcos_cmp hcos_bounds.2.le
  · have hnonneg := Real.sin_nonneg_of_nonneg_of_le_pi
      (Real.arccos_nonneg ((r0 + r1 * Real.cos Θ) / l))
      (Real.arccos_le_pi ((r0 + r1 * Real.cos Θ) / l))
    refine (sq_eq_sq₀ hnonneg (by positivity)).mp ?_
    rw [Real.sin_sq, Real.cos_arccos hcos_bounds.1.le hcos_bounds.2.le]
    linarith

private lemma single_tri_euclidAngle_lt_extAngle {Θ0 Θ1 Θ2 : ℝ}
    (hΘ0 : 0 < Θ0 ∧ Θ0 < Real.pi) (hΘ1 : 0 < Θ1 ∧ Θ1 < Real.pi) (hΘ2 : 0 < Θ2 ∧ Θ2 < Real.pi)
    (hsum : Θ0 + Θ1 + Θ2 = Real.pi) (u : Fin 3 → ℝ) :
    let η : Fin 3 → ℝ := ![Real.cos Θ0, Real.cos Θ1, Real.cos Θ2]
    euclidAngle (fun _ ↦ 1) η u 0 < Real.pi - Θ0 := by
  intro η
  have hstruct := ideal_euclidTriStructCond hΘ0 hΘ1 hΘ2 hsum
  have hadm := isEuclidTriAdmissible_of_thurston (ideal_cos_bounds hΘ0 hΘ1 hΘ2) hstruct u
  set r0 := Real.exp (u 0); set r1 := Real.exp (u 1); set r2 := Real.exp (u 2)
  have hr0 := Real.exp_pos (u 0); have hr1 := Real.exp_pos (u 1); have hr2 := Real.exp_pos (u 2)
  obtain ⟨ϑ2, hϑ2_pos, hϑ2_lt, hcos2, hsin2⟩ := euclid_aux_angle_lt hr0 hr1 hΘ2.1 hΘ2.2
  obtain ⟨ϑ1, hϑ1_pos, hϑ1_lt, hcos1, hsin1⟩ := euclid_aux_angle_lt hr0 hr2 hΘ1.1 hΘ1.2
  set l1 := Real.sqrt (r0 ^ 2 + r2 ^ 2 + 2 * Real.cos Θ1 * r0 * r2)
  set l2 := Real.sqrt (r0 ^ 2 + r1 ^ 2 + 2 * Real.cos Θ2 * r0 * r1)
  have hη1 : η 1 = Real.cos Θ1 := rfl
  have hη2 : η 2 = Real.cos Θ2 := rfl
  have hs1_exp : euclidEdgeLenSq (fun _ ↦ 1) η u 1 =
      r0 ^ 2 + r2 ^ 2 + 2 * Real.cos Θ1 * r0 * r2 := by
    rw [euclidEdgeLenSq_eq_exp]; dsimp only [r0, r2]; rw [hη1]
    change 1 * Real.exp (u 2) ^ 2 + 1 * Real.exp (u 0) ^ 2 +
      2 * Real.cos Θ1 * Real.exp (u 2) * Real.exp (u 0) = _; ring
  have hs2_exp : euclidEdgeLenSq (fun _ ↦ 1) η u 2 =
      r0 ^ 2 + r1 ^ 2 + 2 * Real.cos Θ2 * r0 * r1 := by
    rw [euclidEdgeLenSq_eq_exp]; dsimp only [r0, r1]; rw [hη2]
    change 1 * Real.exp (u 0) ^ 2 + 1 * Real.exp (u 1) ^ 2 +
      2 * Real.cos Θ2 * Real.exp (u 0) * Real.exp (u 1) = _; ring
  have hl1_eq : euclidEdgeLen (fun _ ↦ 1) η u 1 = l1 := by
    rw [euclidEdgeLen_def, hs1_exp]
  have hl2_eq : euclidEdgeLen (fun _ ↦ 1) η u 2 = l2 := by
    rw [euclidEdgeLen_def, hs2_exp]
  have hl1_pos : 0 < l1 := hl1_eq ▸ euclidEdgeLen_pos_iff.mpr (hadm.1 1)
  have hl2_pos : 0 < l2 := hl2_eq ▸ euclidEdgeLen_pos_iff.mpr (hadm.1 2)
  have hs0_exp : euclidEdgeLenSq (fun _ ↦ 1) η u 0 =
      r1 ^ 2 + r2 ^ 2 + 2 * Real.cos Θ0 * r1 * r2 := by
    simpa [r1, r2, η] using euclidEdgeLenSq_eq_exp (fun _ ↦ 1) η u 0
  have hΘ_id0 : Real.cos Θ0 = Real.sin Θ1 * Real.sin Θ2 - Real.cos Θ1 * Real.cos Θ2 := by
    have : Θ0 = Real.pi - (Θ1 + Θ2) := by linarith
    rw [this, Real.cos_pi_sub, Real.cos_add]; ring
  have hcos_eq : Real.cos (ϑ1 + ϑ2) = Real.cos (euclidAngle (fun _ ↦ 1) η u 0) := by
    have hcos_ang : Real.cos (euclidAngle (fun _ ↦ 1) η u 0) =
        (euclidEdgeLen (fun _ ↦ 1) η u 1 ^ 2 + euclidEdgeLen (fun _ ↦ 1) η u 2 ^ 2 -
          euclidEdgeLen (fun _ ↦ 1) η u 0 ^ 2) /
          (2 * euclidEdgeLen (fun _ ↦ 1) η u 1 * euclidEdgeLen (fun _ ↦ 1) η u 2) := by
      have h01 : (0 : Fin 3) + 1 = 1 := rfl
      have h02 : (0 : Fin 3) + 2 = 2 := rfl
      have hden_pos : 0 < 2 * euclidEdgeLen (fun _ ↦ 1) η u 1 *
          euclidEdgeLen (fun _ ↦ 1) η u 2 := by
        have h1 := hadm.edgeLen_pos 1; have h2 := hadm.edgeLen_pos 2; positivity
      have htri0 := hadm.2 0; have htri1 := hadm.2 1; have htri2 := hadm.2 2
      simp only [h01, h02, Fin.isValue, show (1 : Fin 3) + 1 = 2 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl] at htri0 htri1 htri2
      rw [euclidAngle_eq_arccos hadm 0, h01, h02, Real.cos_arccos]
      · rw [le_div_iff₀ hden_pos]
        nlinarith [sq_nonneg (euclidEdgeLen (fun _ ↦ 1) η u 1 -
          euclidEdgeLen (fun _ ↦ 1) η u 2)]
      · rw [div_le_iff₀ hden_pos]
        nlinarith [sq_nonneg (euclidEdgeLen (fun _ ↦ 1) η u 1 +
          euclidEdgeLen (fun _ ↦ 1) η u 2 - euclidEdgeLen (fun _ ↦ 1) η u 0)]
    rw [hcos_ang, sq_euclidEdgeLen (hadm.1 0).le, sq_euclidEdgeLen (hadm.1 1).le,
      sq_euclidEdgeLen (hadm.1 2).le, hl1_eq, hl2_eq, Real.cos_add,
      hcos1, hcos2, hsin1, hsin2, hs1_exp, hs2_exp, hs0_exp, hΘ_id0]
    field_simp
    ring
  have hθ0_pos : 0 < euclidAngle (fun _ ↦ 1) η u 0 := euclidAngle_pos hadm 0
  have hθ0_lt : euclidAngle (fun _ ↦ 1) η u 0 < Real.pi := euclidAngle_lt_pi hadm 0
  have hsum_lt_pi : ϑ1 + ϑ2 < Real.pi := by linarith
  have heq_ang : ϑ1 + ϑ2 = euclidAngle (fun _ ↦ 1) η u 0 :=
    Real.strictAntiOn_cos.injOn
      (Set.mem_Icc.mpr ⟨by linarith, hsum_lt_pi.le⟩)
      (Set.mem_Icc.mpr ⟨hθ0_pos.le, hθ0_lt.le⟩) hcos_eq
  linarith

private lemma two_mul_sum_edges_meeting_eq_sum_faces (T : TriangulatedSurface V)
    (Θ : Sym2 V → ℝ) (A : Finset V) :
    2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e =
      ∑ f ∈ T.faces.attach, ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.val) ∧ ∃ v ∈ e, v ∈ A),
        Θ e := by
  classical
  let E_A := T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A)
  have hleft : 2 * ∑ e ∈ E_A, Θ e =
      ∑ e ∈ E_A, ∑ _f ∈ T.faces.attach.filter (fun f ↦ ∀ v ∈ e, v ∈ f.val), Θ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have heE : e ∈ T.edges := (Finset.mem_filter.mp he).1
    have hcard : (T.faces.attach.filter (fun f ↦ ∀ v ∈ e, v ∈ f.val)).card = 2 := by
      rw [← T.card_incidentFaces heE, TriangulatedSurface.incidentFaces_def]
      refine Finset.card_bij (fun f _ ↦ f.val) ?_ ?_ ?_
      · intro f hf
        have h2 := (Finset.mem_filter.mp hf).2
        exact Finset.mem_filter.mpr ⟨f.property, h2⟩
      · intro f₁ _ f₂ _ h; exact Subtype.ext h
      · intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfF, hsub⟩
        exact ⟨⟨f, hfF⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hsub⟩, rfl⟩
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hleft]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [E_A, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases heE : e ∈ T.edges <;> by_cases hA : ∃ v ∈ e, v ∈ A <;>
    by_cases hf : ∀ v ∈ e, v ∈ f.val <;> simp [hA, hf]

private lemma sum_subset_curvature_decomp (T : TriangulatedSurface V)
    (θ : ∀ f ∈ T.faces, ∀ v ∈ f, ℝ) (Θ : Sym2 V → ℝ) (A : Finset V) :
    ∑ i ∈ A, T.combinatorialCurvature θ i -
        (2 * Real.pi * (A.card : ℝ) -
          2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e) =
      ∑ f ∈ T.faces.attach,
        (∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.val) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ v ∈ f.val.attach, if v.val ∈ A then θ f.val f.property v.val v.property else 0) := by
  have hcurv : ∑ i ∈ A, T.combinatorialCurvature θ i =
      2 * Real.pi * (A.card : ℝ) -
        ∑ f ∈ T.faces.attach,
          ∑ v ∈ f.val.attach, if v.val ∈ A then θ f.val f.property v.val v.property else 0 := by
    simp only [TriangulatedSurface.combinatorialCurvature_def, TriangulatedSurface.coneAngle_def,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (A.card : ℝ)]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hlhs : (∑ x ∈ A, if h : x ∈ f.val then θ f.val f.property x h else 0) =
        ∑ x ∈ A.filter (· ∈ f.val), if h : x ∈ f.val then θ f.val f.property x h else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> rfl
    rw [hlhs, ← Finset.sum_filter (p := fun v : f.val ↦ v.val ∈ A)]
    refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hx).1⟩
    · intro x₁ _ x₂ _ h
      exact congrArg Subtype.val h
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, hvA⟩
      exact ⟨v.val, Finset.mem_filter.mpr ⟨hvA, v.property⟩, Subtype.ext rfl⟩
    · intro x hx
      rw [dite_eq_left (Finset.mem_filter.mp hx).2]
  rw [hcurv, two_mul_sum_edges_meeting_eq_sum_faces, Finset.sum_sub_distrib]
  ring

private lemma face_polytope_terms (T : TriangulatedSurface V) {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {f : Finset V} (hf : f ∈ T.faces) (A : Finset V) :
    (∀ u ∈ hyperSurfaceUDom V,
      0 ≤ ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ v ∈ f.attach, if v.val ∈ A then
            hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
                (T.face_card f hf) v.val v.property
          else 0) ∧
    (∀ u ∈ hyperSurfaceUDom V, (f ∩ A).Nonempty →
      0 < ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ v ∈ f.attach, if v.val ∈ A then
            hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
                (T.face_card f hf) v.val v.property
          else 0) ∧
    (∀ u : V → ℝ,
      0 ≤ ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ v ∈ f.attach, if v.val ∈ A then
            euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))
              u f (T.face_card f hf) v.val v.property
          else 0) ∧
    (∀ u : V → ℝ, (f ∩ A).Nonempty → ¬ f ⊆ A →
      0 < ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ v ∈ f.attach, if v.val ∈ A then
            euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))
              u f (T.face_card f hf) v.val v.property
          else 0) ∧
    (∀ u : V → ℝ, f ⊆ A →
      ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e -
        (∑ v ∈ f.attach, if v.val ∈ A then
          euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
              (T.face_card f hf) v.val v.property
        else 0) = 0) := by
  let g := faceVerts f (T.face_card f hf)
  have hfeq : f = {g 0, g 1, g 2} := face_eq_triple_faceVerts f (T.face_card f hf)
  have h01 : g 0 ≠ g 1 := fun h ↦ by have := g.injective h; cases this
  have h02 : g 0 ≠ g 2 := fun h ↦ by have := g.injective h; cases this
  have h12 : g 1 ≠ g 2 := fun h ↦ by have := g.injective h; cases this
  have he0 : s(g 1, g 2) ∈ T.edges := face_triEdge_mem_edges T hf 0
  have he1 : s(g 0, g 2) ∈ T.edges := Sym2.eq_swap ▸ face_triEdge_mem_edges T hf 1
  have he2 : s(g 0, g 1) ∈ T.edges := face_triEdge_mem_edges T hf 2
  have hΘsum : Θ s(g 1, g 2) + Θ s(g 0, g 2) + Θ s(g 0, g 1) = Real.pi := by
    have h := hΘ.2 f hf
    rw [sum_edges_in_triple_eq hf h01 h02 h12 hfeq Θ] at h
    linarith
  have hsum_v_hyper : ∀ u : V → ℝ,
      (∑ v ∈ f.attach, if v.val ∈ A then
        hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
            (T.face_card f hf) v.val v.property
      else 0) =
      ∑ k : Fin 3, if g k ∈ A then
        hyperAngle (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e))) (triVert g u) k else 0 :=
    fun u ↦ by
      rw [← sum_faceVerts_attach_eq f (T.face_card f hf) (fun x hx ↦ if x ∈ A then
        hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f (T.face_card f hf) x hx
      else 0)]
      simp only [hyperFaceCornerAngle_faceVerts, triVert_def]; rfl
  have hsum_v_euclid : ∀ u : V → ℝ,
      (∑ v ∈ f.attach, if v.val ∈ A then
        euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
            (T.face_card f hf) v.val v.property
      else 0) =
      ∑ k : Fin 3, if g k ∈ A then
        euclidAngle (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e))) (triVert g u) k else 0 :=
    fun u ↦ by
      rw [← sum_faceVerts_attach_eq f (T.face_card f hf) (fun x hx ↦ if x ∈ A then
        euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f (T.face_card f hf) x hx
      else 0)]
      simp only [euclidFaceCornerAngle_faceVerts, triVert_def]; rfl
  have hsum_e : (∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e) =
      (if g 1 ∈ A ∨ g 2 ∈ A then Θ s(g 1, g 2) else 0) +
      (if g 0 ∈ A ∨ g 2 ∈ A then Θ s(g 0, g 2) else 0) +
      (if g 0 ∈ A ∨ g 1 ∈ A then Θ s(g 0, g 1) else 0) := by
    have hfilt : T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A) =
        ({s(g 0, g 1), s(g 0, g 2), s(g 1, g 2)} : Finset (Sym2 V)).filter
          (fun e ↦ ∃ v ∈ e, v ∈ A) := by
      rw [← Finset.filter_filter, filter_edges_in_triple_eq hf h01 h02 h12 hfeq]
    have hne1 : s(g 0, g 1) ≠ s(g 0, g 2) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> [exact h12 h1; exact h02 h1]
    have hne2 : s(g 0, g 1) ≠ s(g 1, g 2) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h01 h1; exact h02 h1]
    have hne3 : s(g 0, g 2) ≠ s(g 1, g 2) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> [exact h01 h1; exact h12 h1.symm]
    rw [hfilt, Finset.sum_filter, Finset.sum_insert (by simp [hne1, hne2]),
      Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
    simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left]
    ring
  have htri_eq : triEdge g (fun e ↦ Real.cos (Θ e)) =
      ![Real.cos (Θ s(g 1, g 2)), Real.cos (Θ s(g 0, g 2)), Real.cos (Θ s(g 0, g 1))] := by
    ext k; fin_cases k <;> simp only [triEdge_apply] <;>
      first | rfl | exact congrArg (fun x ↦ Real.cos (Θ x)) Sym2.eq_swap
  have hgt := hΘ.isGeneralizedThurston
  have hadm_h : ∀ u ∈ hyperSurfaceUDom V,
      IsHyperTriAdmissible (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e))) (triVert g u) :=
    fun u hu ↦ isHyperTriAdmissible_of_thurston
      (fun k ↦ hgt.2.1 _ (face_triEdge_mem_edges T hf k))
      (hgt.2.2.hyperTriStructCond hf g (image_faceVerts f _))
      (fun a ↦ hu (g a))
  have hadm_e : ∀ u : V → ℝ,
      IsEuclidTriAdmissible (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e))) (triVert g u) :=
    fun u ↦ isEuclidTriAdmissible_of_thurston
      (fun k ↦ hgt.2.1 _ (face_triEdge_mem_edges T hf k))
      (hgt.2.2.euclidTriStructCond hf g (image_faceVerts f _))
      (triVert g u)
  have hswap1 : (fun a ↦ triEdge g (fun e ↦ Real.cos (Θ e)) (Equiv.swap (0 : Fin 3) 1 a)) =
      ![Real.cos (Θ s(g 0, g 2)), Real.cos (Θ s(g 1, g 2)), Real.cos (Θ s(g 0, g 1))] := by
    ext m; fin_cases m <;> simp only [triEdge_apply] <;>
      first | rfl | exact congrArg (fun x ↦ Real.cos (Θ x)) Sym2.eq_swap
  have hswap2 : (fun a ↦ triEdge g (fun e ↦ Real.cos (Θ e)) (Equiv.swap (0 : Fin 3) 2 a)) =
      ![Real.cos (Θ s(g 0, g 1)), Real.cos (Θ s(g 0, g 2)), Real.cos (Θ s(g 1, g 2))] := by
    ext m; fin_cases m <;> simp only [triEdge_apply] <;>
      first | rfl | exact congrArg (fun x ↦ Real.cos (Θ x)) Sym2.eq_swap
  have hb_h : ∀ (u : V → ℝ) (_ : u ∈ hyperSurfaceUDom V) (k : Fin 3),
      hyperAngle (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e))) (triVert g u) k <
        Real.pi - ![Θ s(g 1, g 2), Θ s(g 0, g 2), Θ s(g 0, g 1)] k := fun u hu k ↦ by
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) k with rfl | rfl | rfl
    · rw [htri_eq]
      exact single_tri_hyperAngle_lt_extAngle (hΘ.1 _ he0) (hΘ.1 _ he1) (hΘ.1 _ he2)
        hΘsum (triVert g u) (fun a ↦ hu (g a))
    · have hp := hyperAngle_perm (Equiv.swap 0 1) (fun _ ↦ 1)
        (triEdge g (fun e ↦ Real.cos (Θ e))) (triVert g u) 0
      simp only [Function.comp_def, show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide] at hp
      rw [← hp, hswap1]; exact single_tri_hyperAngle_lt_extAngle (hΘ.1 _ he1) (hΘ.1 _ he0)
        (hΘ.1 _ he2) (by linarith) (fun a ↦ triVert g u (Equiv.swap 0 1 a))
        (fun a ↦ hu (g (Equiv.swap 0 1 a)))
    · have hp := hyperAngle_perm (Equiv.swap 0 2) (fun _ ↦ 1)
        (triEdge g (fun e ↦ Real.cos (Θ e))) (triVert g u) 0
      simp only [Function.comp_def, show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide] at hp
      rw [← hp, hswap2]; exact single_tri_hyperAngle_lt_extAngle (hΘ.1 _ he2) (hΘ.1 _ he1)
        (hΘ.1 _ he0) (by linarith) (fun a ↦ triVert g u (Equiv.swap 0 2 a))
        (fun a ↦ hu (g (Equiv.swap 0 2 a)))
  have hb_e : ∀ (u : V → ℝ) (k : Fin 3),
      euclidAngle (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e))) (triVert g u) k <
        Real.pi - ![Θ s(g 1, g 2), Θ s(g 0, g 2), Θ s(g 0, g 1)] k := fun u k ↦ by
    rcases (by decide : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2) k with rfl | rfl | rfl
    · rw [htri_eq]
      exact single_tri_euclidAngle_lt_extAngle (hΘ.1 _ he0) (hΘ.1 _ he1) (hΘ.1 _ he2)
        hΘsum (triVert g u)
    · have hp := euclidAngle_comp_perm (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
        (triVert g u) (Equiv.swap 0 1) 0
      simp only [Function.comp_def, show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide] at hp
      rw [← hp, hswap1]; exact single_tri_euclidAngle_lt_extAngle (hΘ.1 _ he1) (hΘ.1 _ he0)
        (hΘ.1 _ he2) (by linarith) (fun a ↦ triVert g u (Equiv.swap 0 1 a))
    · have hp := euclidAngle_comp_perm (fun _ ↦ 1) (triEdge g (fun e ↦ Real.cos (Θ e)))
        (triVert g u) (Equiv.swap 0 2) 0
      simp only [Function.comp_def, show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide] at hp
      rw [← hp, hswap2]; exact single_tri_euclidAngle_lt_extAngle (hΘ.1 _ he2) (hΘ.1 _ he1)
        (hΘ.1 _ he0) (by linarith) (fun a ↦ triVert g u (Equiv.swap 0 2 a))
  have hpos_hyper : ∀ u ∈ hyperSurfaceUDom V, (f ∩ A).Nonempty →
      0 < ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ v ∈ f.attach, if v.val ∈ A then
            hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
                (T.face_card f hf) v.val v.property
          else 0 := by
    intro u hu ⟨x, hx⟩
    simp only [Finset.mem_inter, hfeq, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hsum_e, hsum_v_hyper, Fin.sum_univ_three]
    have ha := hyperArea_pos (hadm_h u hu)
    rw [hyperArea_def, Fin.sum_univ_three] at ha
    have hp0 := hyperAngle_pos (hadm_h u hu) 0
    have hp1 := hyperAngle_pos (hadm_h u hu) 1
    have hp2 := hyperAngle_pos (hadm_h u hu) 2
    have h0 := hb_h u hu 0; have h1 := hb_h u hu 1; have h2 := hb_h u hu 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    rcases hx with ⟨rfl | rfl | rfl, hxA⟩ <;>
      by_cases hA0 : g 0 ∈ A <;> by_cases hA1 : g 1 ∈ A <;> by_cases hA2 : g 2 ∈ A <;>
      simp only [hA0, hA1, hA2, or_true, or_false, ↓reduceIte] <;>
      first | contradiction | linarith
  have hpos_euclid : ∀ u : V → ℝ, (f ∩ A).Nonempty → ¬ f ⊆ A →
      0 < ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ v ∈ f.attach, if v.val ∈ A then
            euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e))
              u f (T.face_card f hf) v.val v.property
          else 0 := by
    intro u ⟨x, hx⟩ hnsub
    simp only [Finset.mem_inter, hfeq, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [hsum_e, hsum_v_euclid, Fin.sum_univ_three]
    have he := euclidAngleSum_eq_pi (hadm_e u)
    rw [Fin.sum_univ_three] at he
    have hp0 := euclidAngle_pos (hadm_e u) 0
    have hp1 := euclidAngle_pos (hadm_e u) 1
    have hp2 := euclidAngle_pos (hadm_e u) 2
    have h0 := hb_e u 0; have h1 := hb_e u 1; have h2 := hb_e u 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    by_cases hA0 : g 0 ∈ A <;> by_cases hA1 : g 1 ∈ A <;> by_cases hA2 : g 2 ∈ A
    · exfalso; apply hnsub; rw [hfeq]; intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    all_goals
      rcases hx with ⟨rfl | rfl | rfl, hxA⟩ <;>
      simp only [hA0, hA1, hA2, or_true, or_false, ↓reduceIte] <;>
      first | contradiction | linarith
  have hzero_euclid : ∀ u : V → ℝ, f ⊆ A →
      ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e -
        (∑ v ∈ f.attach, if v.val ∈ A then
          euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
              (T.face_card f hf) v.val v.property
        else 0) = 0 := by
    intro u hsub
    have hA0 : g 0 ∈ A := hsub (faceVerts_mem f _ 0)
    have hA1 : g 1 ∈ A := hsub (faceVerts_mem f _ 1)
    have hA2 : g 2 ∈ A := hsub (faceVerts_mem f _ 2)
    rw [hsum_e, hsum_v_euclid, Fin.sum_univ_three]
    have he := euclidAngleSum_eq_pi (hadm_e u)
    rw [Fin.sum_univ_three] at he
    simp only [hA0, hA1, hA2, or_true, ↓reduceIte]
    linarith
  have hempty : ¬ (f ∩ A).Nonempty → g 0 ∉ A ∧ g 1 ∉ A ∧ g 2 ∉ A := fun hne ↦ by
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdisj : ∀ v ∈ f, v ∉ A := fun v hv hvA ↦
      Finset.notMem_empty v (hne ▸ Finset.mem_inter.mpr ⟨hv, hvA⟩)
    exact ⟨hdisj _ (faceVerts_mem f _ 0), hdisj _ (faceVerts_mem f _ 1),
      hdisj _ (faceVerts_mem f _ 2)⟩
  refine ⟨fun u hu ↦ ?_, hpos_hyper, fun u ↦ ?_, hpos_euclid, hzero_euclid⟩
  · by_cases hne : (f ∩ A).Nonempty
    · exact (hpos_hyper u hu hne).le
    · obtain ⟨hA0, hA1, hA2⟩ := hempty hne
      rw [hsum_e, hsum_v_hyper, Fin.sum_univ_three]; simp [hA0, hA1, hA2]
  · by_cases hne : (f ∩ A).Nonempty
    · by_cases hsub : f ⊆ A
      · rw [hzero_euclid u hsub]
      · exact (hpos_euclid u hne hsub).le
    · obtain ⟨hA0, hA1, hA2⟩ := hempty hne
      rw [hsum_e, hsum_v_euclid, Fin.sum_univ_three]; simp [hA0, hA1, hA2]

/-- Polytope necessity in hyperbolic background geometry: under condition $\mathbf{(C1)}$, for
every $u \in \mathbb{R}_-^V$ and every nonempty subset $A \subseteq V$,
$\sum_{i \in A} K_i^H(u) > 2\pi |A| -
  2 \sum_{e \in E,\, \partial e \cap A \ne \emptyset} \Theta(e)$. -/
theorem hyperSurfaceCurvature_polytope_ineq {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) {u : V → ℝ} (hu : u ∈ hyperSurfaceUDom V)
    {A : Finset V} (hA : A.Nonempty) :
    2 * Real.pi * (A.card : ℝ) -
        2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e <
      ∑ i ∈ A, hyperSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i := by
  simp_rw [hyperSurfaceCurvature_def]
  have hdecomp := sum_subset_curvature_decomp T
    (fun f hf v hv ↦ hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
      (T.face_card f hf) v hv) Θ A
  obtain ⟨v₀, hv₀⟩ := hA
  obtain ⟨f₀, hf₀, hvf₀⟩ := T.vertex_in_face v₀
  have hsum_pos : 0 < ∑ f ∈ T.faces.attach,
      (∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.val) ∧ ∃ v ∈ e, v ∈ A), Θ e -
        ∑ v ∈ f.val.attach, if v.val ∈ A then
          hyperFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f.val
            (T.face_card f.val f.property) v.val v.property else 0) :=
    lt_of_lt_of_le
      ((face_polytope_terms T hΘ hf₀ A).2.1 u hu ⟨v₀, Finset.mem_inter.mpr ⟨hvf₀, hv₀⟩⟩)
      (Finset.single_le_sum (fun f _ ↦ (face_polytope_terms T hΘ f.property A).1 u hu)
        (Finset.mem_attach T.faces ⟨f₀, hf₀⟩))
  linarith

/-- Polytope necessity in Euclidean background geometry: under condition $\mathbf{(C1)}$, for
every $u \in \mathbb{R}^V$ and every nonempty subset $A \subseteq V$,
$\sum_{i \in A} K_i^E(u) \ge 2\pi |A| -
  2 \sum_{e \in E,\, \partial e \cap A \ne \emptyset} \Theta(e)$,
with equality if and only if $A = V$. -/
theorem euclidSurfaceCurvature_polytope_ineq {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ}
    (hΘ : IsIdealAngleCond T Θ) (u : V → ℝ) {A : Finset V} (hA : A.Nonempty) :
    2 * Real.pi * (A.card : ℝ) -
          2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e ≤
        ∑ i ∈ A, euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i ∧
      (2 * Real.pi * (A.card : ℝ) -
            2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e =
          ∑ i ∈ A, euclidSurfaceCurvature T (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u i ↔
        A = Finset.univ) := by
  simp_rw [euclidSurfaceCurvature_def]
  have hdecomp := sum_subset_curvature_decomp T
    (fun f hf v hv ↦ euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
      (T.face_card f hf) v hv) Θ A
  have hge : 2 * Real.pi * (A.card : ℝ) -
        2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e ≤
      ∑ i ∈ A, T.combinatorialCurvature
        (fun f hf v hv ↦ euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f
          (T.face_card f hf) v hv) i := by
    have hnn : 0 ≤ ∑ f ∈ T.faces.attach,
        (∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.val) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ v ∈ f.val.attach, if v.val ∈ A then
            euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f.val
              (T.face_card f.val f.property) v.val v.property else 0) :=
      Finset.sum_nonneg fun f _ ↦ (face_polytope_terms T hΘ f.property A).2.2.1 u
    linarith
  refine ⟨hge, ⟨fun heq ↦ ?_, fun hAuniv ↦ ?_⟩⟩
  · by_contra hne_univ
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ∉ A := by
      by_contra! hall; exact hne_univ (Finset.eq_univ_of_forall hall)
    obtain ⟨v₀, hv₀⟩ := hA
    obtain ⟨p⟩ := T.connected v₀ w₀
    have hexists_edge : ∃ x y : V, s(x, y) ∈ T.edges ∧ x ∈ A ∧ y ∉ A := by
      clear hdecomp heq hge hne_univ
      suffices ∀ {u w : V}, T.graph.Walk u w → u ∈ A → w ∉ A →
          ∃ x y : V, s(x, y) ∈ T.edges ∧ x ∈ A ∧ y ∉ A from this p hv₀ hw₀
      intro u w q; induction q with
      | nil => exact fun hu hw ↦ absurd hu hw
      | @cons a b _ hadj _ ih =>
        intro ha hc
        by_cases hb : b ∈ A
        · exact ih hb hc
        · exact ⟨a, b, (T.graph_adj_iff a b).mp hadj, ha, hb⟩
    obtain ⟨x, y, hxyE, hxA, hyA⟩ := hexists_edge
    obtain ⟨f₀, hf₀, hsub₀⟩ := T.exists_face_of_mem_edges hxyE
    have hterm_pos : 0 < ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f₀) ∧ ∃ v ∈ e, v ∈ A), Θ e -
        ∑ v ∈ f₀.attach, if v.val ∈ A then
          euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f₀
            (T.face_card f₀ hf₀) v.val v.property else 0 :=
      (face_polytope_terms T hΘ hf₀ A).2.2.2.1 u
        ⟨x, Finset.mem_inter.mpr ⟨hsub₀ x (Sym2.mem_mk_left x y), hxA⟩⟩
        fun hsub ↦ hyA (hsub (hsub₀ y (Sym2.mem_mk_right x y)))
    have hsum_pos : 0 < ∑ f ∈ T.faces.attach,
        (∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.val) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ v ∈ f.val.attach, if v.val ∈ A then
            euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f.val
              (T.face_card f.val f.property) v.val v.property else 0) :=
      lt_of_lt_of_le hterm_pos (Finset.single_le_sum
        (fun f _ ↦ (face_polytope_terms T hΘ f.property A).2.2.1 u)
        (Finset.mem_attach T.faces ⟨f₀, hf₀⟩))
    linarith
  · subst hAuniv
    have hzero : ∑ f ∈ T.faces.attach,
        (∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.val) ∧ ∃ v ∈ e, v ∈ Finset.univ), Θ e -
          ∑ v ∈ f.val.attach, if v.val ∈ (Finset.univ : Finset V) then
            euclidFaceCornerAngle (fun _ ↦ 1) (fun e ↦ Real.cos (Θ e)) u f.val
              (T.face_card f.val f.property) v.val v.property else 0) = 0 :=
      Finset.sum_eq_zero fun f _ ↦
        (face_polytope_terms T hΘ f.property Finset.univ).2.2.2.2 u (Finset.subset_univ f.val)
    linarith

end SurfaceCurvature

end DiscreteConformal
