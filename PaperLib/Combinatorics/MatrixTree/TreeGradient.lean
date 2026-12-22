module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Rooted Tree Gradient Equivalences, Measure Preservation, and Tree Integrals

Given `T : SimpleGraph V` with `hT : T.IsTree` and root `x : V`, this module develops the rooted
oriented edge bijection, anchor-shift and tree-gradient linear equivalences, unit-determinant
Lebesgue measure preservation, multivariate Gaussian integration along `T`, and superexponential
hyperbolic-cosine / double-exponential integrability results.

## Main declarations

- `SimpleGraph.treeEdgeEquivNeRoot`: bijection `{v : V // v ≠ x} ≃ {e : Sym2 V // e ∈ T.edgeSet}`.
- `SimpleGraph.extendZeroAt`, `SimpleGraph.treePathSum`: zero extension at `x` and path summation.
- `SimpleGraph.anchorShiftLinearEquiv`, `SimpleGraph.measurePreserving_anchorShiftLinearEquiv`:
  anchor-shift equivalence and Lebesgue measure preservation.
- `SimpleGraph.treeGradientLinearEquiv`, `SimpleGraph.measurePreserving_treeGradientLinearEquiv`:
  tree-gradient equivalence and Lebesgue measure preservation.
- `SimpleGraph.anchoredTreeGradientEquiv`, `SimpleGraph.det_anchoredTreeGradientEquiv`,
  `SimpleGraph.measurePreserving_anchoredTreeGradientEquiv`: anchored equivalence (`det = 1`).
- `SimpleGraph.integrable_exp_mul_exp_neg_cosh`,
  `SimpleGraph.integrable_exp_mul_exp_neg_exp_neg`,
  `SimpleGraph.integral_exp_mul_exp_neg_exp_neg_pos`: 1D `cosh` and double-exponential lemmas.
- `SimpleGraph.integrable_exp_neg_half_tree_quad`, `SimpleGraph.integral_exp_neg_half_tree_quad`,
  `SimpleGraph.lintegral_ofReal_exp_neg_half_tree_quad`,
  `SimpleGraph.integrable_exp_linear_mul_prod_exp_neg_cosh_tree`: multivariate tree integrals.
- Non-vacuity witnesses on `pathGraph 2` (`Fin 2`).

## Source correspondence

Standalone Layer 3 infrastructure module for `PaperLib.Combinatorics.MatrixTree`, building on
`PaperLib.Combinatorics.SimpleGraph.RootedTree`.
-/

public section

open MeasureTheory

namespace SimpleGraph

/-! ### Rooted Oriented Edge Incidence -/

section TreeEdgeEquiv

variable {V : Type*} {T : SimpleGraph V}

private theorem treeEdgeEquivNeRoot_bijective (hT : T.IsTree) (x : V) :
    Function.Bijective (fun v : {v : V // v ≠ x} ↦
      (⟨s(v.val, hT.treeParent x v.val), T.mem_edgeSet.mpr (hT.adj_treeParent v.property).symm⟩ :
        {e : Sym2 V // e ∈ T.edgeSet})) := by
  constructor
  · intro u v huv
    rcases Sym2.eq_iff.mp (congrArg Subtype.val huv) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · have hu := hT.vertexLength_treeParent_add_one u.property
      have hv := hT.vertexLength_treeParent_add_one v.property
      rw [h2] at hu; rw [← h1] at hv; omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      rcases (hT.adj_iff_isChild_or_isChild (o := x)).mp (T.mem_edgeSet.mp he) with h | h
      · refine ⟨⟨w, h.ne_root⟩, Subtype.ext ?_⟩
        dsimp only; rw [hT.isAncestor_treeParent_of_isChild h, Sym2.eq_swap]
      · refine ⟨⟨u, h.ne_root⟩, Subtype.ext ?_⟩
        dsimp only; rw [hT.isAncestor_treeParent_of_isChild h]

/-- Bijection between non-root vertices of `(T, x)` and edges of `T`, sending each `v ≠ x` to its
parent edge `s(v, hT.treeParent x v)`. Requires neither `[Fintype V]` nor `[DecidableEq V]`. -/
noncomputable def treeEdgeEquivNeRoot (hT : T.IsTree) (x : V) :
    {v : V // v ≠ x} ≃ {e : Sym2 V // e ∈ T.edgeSet} :=
  Equiv.ofBijective _ (treeEdgeEquivNeRoot_bijective hT x)

theorem treeEdgeEquivNeRoot_def (hT : T.IsTree) (x : V) (v : {v : V // v ≠ x}) :
    treeEdgeEquivNeRoot hT x v =
      ⟨s(v.val, hT.treeParent x v.val), T.mem_edgeSet.mpr
          (hT.adj_treeParent v.property).symm⟩ := by rfl

@[simp, grind =]
theorem treeEdgeEquivNeRoot_apply_coe (hT : T.IsTree) (x : V) (v : {v : V // v ≠ x}) :
    (treeEdgeEquivNeRoot hT x v).val = s(v.val, hT.treeParent x v.val) := by rfl

@[simp]
theorem treeEdgeEquivNeRoot_symm_apply_parent (hT : T.IsTree) (x : V) (v : {v : V // v ≠ x}) :
    (treeEdgeEquivNeRoot hT x).symm
      ⟨s(v.val, hT.treeParent x v.val), T.mem_edgeSet.mpr (hT.adj_treeParent v.property).symm⟩ =
          v :=
  (treeEdgeEquivNeRoot hT x).symm_apply_apply v

/-- If `v` is a child of `u` in `(T, x)`, `(treeEdgeEquivNeRoot hT x).symm` maps `s(u, v)` back
to `v`. -/
theorem treeEdgeEquivNeRoot_symm_apply_of_isChild (hT : T.IsTree) {x u v : V}
    (h : hT.IsChild x u v) :
    ((treeEdgeEquivNeRoot hT x).symm ⟨s(u, v), T.mem_edgeSet.mpr h.adj⟩).val = v := by
  have heq : (⟨s(u, v), T.mem_edgeSet.mpr h.adj⟩ : {e : Sym2 V // e ∈ T.edgeSet}) =
      treeEdgeEquivNeRoot hT x ⟨v, h.ne_root⟩ := Subtype.ext <| by
    rw [treeEdgeEquivNeRoot_apply_coe, hT.isAncestor_treeParent_of_isChild h]; exact Sym2.eq_swap
  rw [heq, Equiv.symm_apply_apply]

end TreeEdgeEquiv

/-! ### Zero Extension and Tree Path Summation -/

section ExtendAndPathSum

variable {V : Type*}

/-- Extension of `τ : {v : V // v ≠ x} → ℝ` to `V → ℝ` by assigning `0` at the root `x`. -/
noncomputable def extendZeroAt (x : V) (τ : {v : V // v ≠ x} → ℝ) : V → ℝ := by
  classical
  exact fun v ↦ if hv : v = x then 0 else τ ⟨v, hv⟩

theorem extendZeroAt_def (x : V) (τ : {v : V // v ≠ x} → ℝ) (v : V) [Decidable (v = x)] :
    extendZeroAt x τ v = if hv : v = x then 0 else τ ⟨v, hv⟩ := by
  classical
  by_cases hv : v = x <;> simp [extendZeroAt, hv]

@[simp, grind =]
theorem extendZeroAt_self (x : V) (τ : {v : V // v ≠ x} → ℝ) : extendZeroAt x τ x = 0 := by
  classical
  simp [extendZeroAt]

theorem extendZeroAt_of_ne (x : V) (τ : {v : V // v ≠ x} → ℝ) {v : V} (hv : v ≠ x) :
    extendZeroAt x τ v = τ ⟨v, hv⟩ := by
  classical
  simp [extendZeroAt, hv]

@[simp, grind =]
theorem extendZeroAt_coe (x : V) (τ : {v : V // v ≠ x} → ℝ) (v : {v : V // v ≠ x}) :
    extendZeroAt x τ v.val = τ v :=
  extendZeroAt_of_ne x τ v.property

@[simp]
theorem extendZeroAt_zero (x : V) : extendZeroAt x (0 : {v : V // v ≠ x} → ℝ) = 0 :=
  funext fun v ↦ by rcases eq_or_ne v x with rfl | hv <;> simp [extendZeroAt_of_ne, *]

theorem extendZeroAt_add (x : V) (τ₁ τ₂ : {v : V // v ≠ x} → ℝ) (v : V) :
    extendZeroAt x (τ₁ + τ₂) v = extendZeroAt x τ₁ v + extendZeroAt x τ₂ v := by
  rcases eq_or_ne v x with rfl | hv <;> simp [extendZeroAt_of_ne, *]

theorem extendZeroAt_smul (x : V) (c : ℝ) (τ : {v : V // v ≠ x} → ℝ) (v : V) :
    extendZeroAt x (c • τ) v = c * extendZeroAt x τ v := by
  rcases eq_or_ne v x with rfl | hv <;> simp [extendZeroAt_of_ne, *]

variable {T : SimpleGraph V}

/-- Cumulative sum of edge weights `g : {v : V // v ≠ x} → ℝ` along `hT.uniquePath x v`. -/
noncomputable def treePathSum (hT : T.IsTree) (x : V) (g : {v : V // v ≠ x} → ℝ) (v : V) : ℝ := by
  classical
  exact ((hT.uniquePath x v).support.map fun u ↦ if hu : u = x then 0 else g ⟨u, hu⟩).sum

@[simp, grind =]
theorem treePathSum_self (hT : T.IsTree) (x : V) (g : {v : V // v ≠ x} → ℝ) :
    treePathSum hT x g x = 0 := by
  classical
  simp [treePathSum]

/-- Along any non-root vertex `v`, `treePathSum` adds `g v` to its value at `hT.treeParent x v`. -/
theorem treePathSum_eq_parent_add (hT : T.IsTree) (x : V) (g : {v : V // v ≠ x} → ℝ)
    {v : V} (hv : v ≠ x) :
    treePathSum hT x g v = treePathSum hT x g (hT.treeParent x v) + g ⟨v, hv⟩ := by
  classical
  have hchild := hT.isChild_treeParent hv
  have hconcat :
      hT.uniquePath x v = (hT.uniquePath x (hT.treeParent x v)).concat hchild.adj :=
    hT.isAcyclic.path_concat (hT.uniquePath_isPath x (hT.treeParent x v))
      (hT.uniquePath_isPath x v) hchild.adj hchild.isAncestor
  simp only [treePathSum, hconcat, Walk.support_concat, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, hv, ↓reduceDIte]

/-- Taking the discrete gradient of `treePathSum hT x g` recovers `g`. -/
theorem treePathSum_sub_parent (hT : T.IsTree) (x : V) (g : {v : V // v ≠ x} → ℝ)
    {v : V} (hv : v ≠ x) :
    treePathSum hT x g v - treePathSum hT x g (hT.treeParent x v) = g ⟨v, hv⟩ := by
  rw [treePathSum_eq_parent_add hT x g hv, add_sub_cancel_left]

/-- Fundamental theorem of calculus on a rooted tree: summing parent-differences along the geodesic
from `x` to `v` telescopes to `f v - f x`. -/
theorem add_treePathSum_gradient (hT : T.IsTree) (x : V) (f : V → ℝ) (v : V) :
    f x + treePathSum hT x (fun u ↦ f u.val - f (hT.treeParent x u.val)) v = f v := by
  suffices h : ∀ n (w : V), T.vertexLength x w = n →
      f x + treePathSum hT x (fun u ↦ f u.val - f (hT.treeParent x u.val)) w = f w from h _ v rfl
  intro n; induction n with
  | zero => intro w hw; have hwx := hT.vertexLength_eq_zero_iff.mp hw; subst hwx; simp
  | succ n ih =>
    intro w hw
    have hne : w ≠ x := by rintro rfl; rw [vertexLength_self] at hw; omega
    have hp : T.vertexLength x (hT.treeParent x w) = n := by
      have := hT.vertexLength_treeParent_add_one hne; omega
    rw [treePathSum_eq_parent_add hT x _ hne, ← add_assoc, ih _ hp]; ring

end ExtendAndPathSum

/-! ### Anchor-Shift and Tree-Gradient Linear Equivalences -/

section LinearEquivs

variable {V : Type*} {T : SimpleGraph V}

/-- The anchor-shift linear equivalence `(V → ℝ) ≃ₗ[ℝ] ℝ × ({v : V // v ≠ x} → ℝ)` sending
`f ↦ (f x, fun v ↦ f v.1 - f x)`. -/
noncomputable def anchorShiftLinearEquiv (x : V) :
    (V → ℝ) ≃ₗ[ℝ] ℝ × ({v : V // v ≠ x} → ℝ) where
  toFun f := (f x, fun v ↦ f v.val - f x)
  map_add' f g := Prod.ext rfl (funext fun v ↦ by simp only [Prod.snd_add, Pi.add_apply]; ring)
  map_smul' c f := Prod.ext rfl (funext fun v ↦ by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
  invFun p := by classical exact fun v ↦ if hv : v = x then p.1 else p.1 + p.2 ⟨v, hv⟩
  left_inv f := by
    classical
    ext v; rcases eq_or_ne v x with rfl | hv <;> simp [*]
  right_inv p := by
    classical
    exact Prod.ext (by simp) (funext fun v ↦ by simp [v.property])

@[simp, grind =]
theorem anchorShiftLinearEquiv_apply_fst (x : V) (f : V → ℝ) :
    (anchorShiftLinearEquiv x f).1 = f x := by rfl

@[simp, grind =]
theorem anchorShiftLinearEquiv_apply_snd (x : V) (f : V → ℝ) (v : {v : V // v ≠ x}) :
    (anchorShiftLinearEquiv x f).2 v = f v.val - f x := by rfl

@[simp]
theorem anchorShiftLinearEquiv_symm_apply_self (x : V) (p : ℝ × ({v : V // v ≠ x} → ℝ)) :
    (anchorShiftLinearEquiv x).symm p x = p.1 := by
  classical
  simp [anchorShiftLinearEquiv]

theorem anchorShiftLinearEquiv_symm_apply_of_ne (x : V) (p : ℝ × ({v : V // v ≠ x} → ℝ))
    {v : V} (hv : v ≠ x) :
    (anchorShiftLinearEquiv x).symm p v = p.1 + p.2 ⟨v, hv⟩ := by
  classical
  simp [anchorShiftLinearEquiv, hv]

@[simp]
theorem anchorShiftLinearEquiv_symm_apply_coe (x : V) (p : ℝ × ({v : V // v ≠ x} → ℝ))
    (v : {v : V // v ≠ x}) :
    (anchorShiftLinearEquiv x).symm p v.val = p.1 + p.2 v :=
  anchorShiftLinearEquiv_symm_apply_of_ne x p v.property

/-- The tree-gradient linear equivalence `(V → ℝ) ≃ₗ[ℝ] ℝ × ({v : V // v ≠ x} → ℝ)` on `(T, x)`,
sending `f ↦ (f x, fun v ↦ f v.1 - f (hT.treeParent x v.1))`. -/
noncomputable def treeGradientLinearEquiv (hT : T.IsTree) (x : V) :
    (V → ℝ) ≃ₗ[ℝ] ℝ × ({v : V // v ≠ x} → ℝ) where
  toFun f := (f x, fun v ↦ f v.val - f (hT.treeParent x v.val))
  map_add' f g := Prod.ext rfl (funext fun v ↦ by simp only [Prod.snd_add, Pi.add_apply]; ring)
  map_smul' c f := Prod.ext rfl (funext fun v ↦ by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
  invFun p v := p.1 + treePathSum hT x p.2 v
  left_inv f := funext (add_treePathSum_gradient hT x f)
  right_inv p := Prod.ext (by simp) (funext fun v ↦ by
    dsimp only; rw [add_sub_add_left_eq_sub]; exact treePathSum_sub_parent hT x p.2 v.property)

@[simp, grind =]
theorem treeGradientLinearEquiv_apply_fst (hT : T.IsTree) (x : V) (f : V → ℝ) :
    (treeGradientLinearEquiv hT x f).1 = f x := by rfl

@[simp, grind =]
theorem treeGradientLinearEquiv_apply_snd (hT : T.IsTree) (x : V) (f : V → ℝ)
    (v : {v : V // v ≠ x}) :
    (treeGradientLinearEquiv hT x f).2 v = f v.val - f (hT.treeParent x v.val) := by rfl

@[simp]
theorem treeGradientLinearEquiv_symm_apply (hT : T.IsTree) (x : V)
    (p : ℝ × ({v : V // v ≠ x} → ℝ)) (v : V) :
    (treeGradientLinearEquiv hT x).symm p v = p.1 + treePathSum hT x p.2 v := by rfl

/-- The anchored tree-gradient linear equivalence on `{v : V // v ≠ x} → ℝ`, sending `τ` to
`fun v ↦ τ v - (if h : hT.treeParent x v.1 = x then 0 else τ ⟨hT.treeParent x v.1, h⟩)`. -/
noncomputable def anchoredTreeGradientEquiv (hT : T.IsTree) (x : V) :
    ({v : V // v ≠ x} → ℝ) ≃ₗ[ℝ] ({v : V // v ≠ x} → ℝ) where
  toFun τ v := extendZeroAt x τ v.val - extendZeroAt x τ (hT.treeParent x v.val)
  map_add' τ₁ τ₂ := funext fun v ↦ by simp only [Pi.add_apply, extendZeroAt_add]; ring
  map_smul' c τ := funext fun v ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendZeroAt_smul]; ring
  invFun g v := treePathSum hT x g v.val
  left_inv τ := funext fun v ↦ by
    have h := add_treePathSum_gradient hT x (extendZeroAt x τ) v.val
    rwa [extendZeroAt_self, zero_add, extendZeroAt_coe] at h
  right_inv g := funext fun v ↦ by
    dsimp only
    have hext : extendZeroAt x (fun u ↦ treePathSum hT x g u.val) = treePathSum hT x g :=
      funext fun w ↦ by rcases eq_or_ne w x with rfl | hw <;> simp [extendZeroAt_of_ne, *]
    rw [hext]; exact treePathSum_sub_parent hT x g v.property

@[simp, grind =]
theorem anchoredTreeGradientEquiv_apply (hT : T.IsTree) (x : V) (τ : {v : V // v ≠ x} → ℝ)
    (v : {v : V // v ≠ x}) :
    anchoredTreeGradientEquiv hT x τ v =
      extendZeroAt x τ v.val - extendZeroAt x τ (hT.treeParent x v.val) := by rfl

/-- Explicit `dite` expansion of `anchoredTreeGradientEquiv` matching the anchored root
condition. -/
theorem anchoredTreeGradientEquiv_apply_eq_dite (hT : T.IsTree) (x : V)
    (τ : {v : V // v ≠ x} → ℝ) (v : {v : V // v ≠ x}) [Decidable (hT.treeParent x v.val = x)] :
    anchoredTreeGradientEquiv hT x τ v =
      τ v - if h : hT.treeParent x v.val = x then 0 else τ ⟨hT.treeParent x v.val, h⟩ := by
  rw [anchoredTreeGradientEquiv_apply, extendZeroAt_coe, extendZeroAt_def]

@[simp]
theorem anchoredTreeGradientEquiv_symm_apply (hT : T.IsTree) (x : V) (g : {v : V // v ≠ x} → ℝ)
    (v : {v : V // v ≠ x}) :
    (anchoredTreeGradientEquiv hT x).symm g v = treePathSum hT x g v.val := by rfl

/-- Factorization of `treeGradientLinearEquiv` through `anchorShiftLinearEquiv` and
`anchoredTreeGradientEquiv`. -/
theorem treeGradientLinearEquiv_eq_comp_anchorShift (hT : T.IsTree) (x : V) (f : V → ℝ) :
    treeGradientLinearEquiv hT x f =
      ((anchorShiftLinearEquiv x f).1,
        anchoredTreeGradientEquiv hT x (anchorShiftLinearEquiv x f).2) := by
  have hext : ∀ w : V, extendZeroAt x (anchorShiftLinearEquiv x f).2 w = f w - f x := fun w ↦ by
    rcases eq_or_ne w x with rfl | hw <;> simp [extendZeroAt_of_ne, *]
  exact Prod.ext rfl (funext fun v ↦ by
    simp only [treeGradientLinearEquiv_apply_snd, anchoredTreeGradientEquiv_apply, hext]; ring)

end LinearEquivs

/-! ### Determinants and Lebesgue Measure Preservation -/

section MeasurePreserving

private theorem det_eq_one_of_rank_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (rank : ι → ℕ) (hdiag : ∀ i, M i i = 1)
    (hoff : ∀ i j, i ≠ j → M i j ≠ 0 → rank j < rank i) : M.det = 1 := by
  let b : ι → ℕᵒᵈ := fun i ↦ OrderDual.toDual (rank i)
  have htri : M.BlockTriangular b := fun i j hij ↦ by
    have hlt : rank i < rank j := hij
    by_contra hne
    exact absurd (hoff i j (by rintro rfl; exact lt_irrefl _ hlt) hne) (not_lt.mpr hlt.le)
  rw [htri.det]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have hblock : M.toSquareBlock b a = (1 : Matrix {i : ι // b i = a} {i : ι // b i = a} ℝ) := by
    ext u v; rcases eq_or_ne u v with rfl | huv
    · simp [hdiag]
    · simp only [Matrix.toSquareBlock_def, Matrix.one_apply, huv, ↓reduceIte]
      by_contra hne
      have hlt : rank v.val < rank u.val := hoff u.val v.val (fun h ↦ huv (Subtype.ext h)) hne
      have heq : rank u.val = rank v.val :=
          congrArg OrderDual.ofDual (u.property.trans v.property.symm)
      omega
  rw [hblock, Matrix.det_one]

private theorem measurePreserving_of_det_eq_one {ι : Type*} [Fintype ι]
    (e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (hdet : LinearMap.det (e : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = 1) :
    MeasurePreserving e volume volume := by
  refine ⟨(e : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).continuous_of_finiteDimensional.measurable, ?_⟩
  have hne : LinearMap.det (e : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) ≠ 0 := by rw [hdet]; norm_num
  simpa [hdet] using Real.map_linearMap_volume_pi_eq_smul_volume_pi hne

/-- The determinant of the anchored tree-gradient linear equivalence is `1`, proved via block
lower-triangularity with respect to root distance `T.vertexLength x`. -/
theorem det_anchoredTreeGradientEquiv {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (x : V) :
    LinearMap.det
      (anchoredTreeGradientEquiv hT x : ({v : V // v ≠ x} → ℝ) →ₗ[ℝ] ({v : V // v ≠ x} → ℝ)) =
      1 := by
  classical
  have := Fintype.ofFinite V
  rw [← LinearMap.det_toMatrix']
  refine det_eq_one_of_rank_lt _ (fun v ↦ T.vertexLength x v.val) ?_ ?_
  · intro i
    rw [LinearMap.toMatrix'_apply]
    change extendZeroAt x (Pi.single i (1 : ℝ)) i.val -
        extendZeroAt x (Pi.single i (1 : ℝ)) (hT.treeParent x i.val) = 1
    rw [extendZeroAt_coe, Pi.single_eq_same]
    by_cases hp : hT.treeParent x i.val = x
    · rw [hp, extendZeroAt_self, sub_zero]
    · rw [extendZeroAt_of_ne x _ hp, Pi.single_eq_of_ne]
      · simp
      · intro hpi; have hlen := hT.vertexLength_treeParent_add_one i.property
        rw [show hT.treeParent x i.val = i.val from congrArg Subtype.val hpi] at hlen; omega
  · intro i j hij hne
    rw [LinearMap.toMatrix'_apply] at hne
    change extendZeroAt x (Pi.single j (1 : ℝ)) i.val -
        extendZeroAt x (Pi.single j (1 : ℝ)) (hT.treeParent x i.val) ≠ 0 at hne
    rw [extendZeroAt_coe, Pi.single_eq_of_ne hij, zero_sub] at hne
    by_cases hp : hT.treeParent x i.val = x
    · rw [hp, extendZeroAt_self, neg_zero] at hne; exact absurd rfl hne
    · rw [extendZeroAt_of_ne x _ hp] at hne
      have hjeq : (⟨hT.treeParent x i.val, hp⟩ : {v : V // v ≠ x}) = j := by
        by_contra hne'; rw [Pi.single_eq_of_ne hne', neg_zero] at hne; exact hne rfl
      have hlen := hT.vertexLength_treeParent_add_one i.property
      rw [show hT.treeParent x i.val = j.val from congrArg Subtype.val hjeq] at hlen; omega

private def anchorShiftEndEquiv {V : Type*} [DecidableEq V] (x : V) : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) where
  toFun f v := if v = x then f x else f v - f x
  map_add' f g := funext fun v ↦ by by_cases hv : v = x <;> [simp [hv]; (simp [hv]; ring)]
  map_smul' c f := funext fun v ↦ by by_cases hv : v = x <;> [simp [hv]; (simp [hv]; ring)]
  invFun g v := if v = x then g x else g x + g v
  left_inv f := funext fun v ↦ by by_cases hv : v = x <;> simp [hv]
  right_inv g := funext fun v ↦ by by_cases hv : v = x <;> simp [hv]

private theorem det_anchorShiftEndEquiv {V : Type*} [Finite V] [DecidableEq V] (x : V) :
    LinearMap.det (anchorShiftEndEquiv x : (V → ℝ) →ₗ[ℝ] (V → ℝ)) = 1 := by
  have := Fintype.ofFinite V
  rw [← LinearMap.det_toMatrix']
  refine det_eq_one_of_rank_lt _ (fun v ↦ if v = x then 0 else 1) ?_ ?_
  · intro i; rw [LinearMap.toMatrix'_apply]; by_cases hi : i = x <;> simp [anchorShiftEndEquiv, hi]
  · intro i j hij hne
    rw [LinearMap.toMatrix'_apply] at hne
    change (if i = x then Pi.single (M := fun _ : V ↦ ℝ) j 1 x
      else Pi.single (M := fun _ : V ↦ ℝ) j 1 i - Pi.single (M := fun _ : V ↦ ℝ) j 1 x) ≠ 0 at hne
    by_cases hi : i = x
    · subst hi; simp only [↓reduceIte, Pi.single_eq_of_ne hij] at hne; exact absurd rfl hne
    · simp only [hi, ↓reduceIte, Pi.single_eq_of_ne hij, zero_sub] at hne
      have hjx : j = x := by
        by_contra hj; rw [Pi.single_eq_of_ne (Ne.symm hj), neg_zero] at hne; exact hne rfl
      subst hjx; simp [hi]

variable {V : Type*} [Fintype V] [DecidableEq V]

private def splitAtMeasurableEquiv (x : V) : (V → ℝ) ≃ᵐ ℝ × ({v : V // v ≠ x} → ℝ) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun v ↦ v = x)).trans
    ((MeasurableEquiv.funUnique {v : V // v = x} ℝ).prodCongr (MeasurableEquiv.refl _))

private theorem measurePreserving_splitAtMeasurableEquiv (x : V) :
    MeasurePreserving (splitAtMeasurableEquiv x) volume (volume.prod volume) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun v ↦ v = x))
      volume (volume.prod volume) := by
    have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : V ↦ ℝ) (fun v ↦ v = x)
    rw [Measure.volume_eq_prod] at hp; convert hp using 2
    exact congrArg (fun inst : Fintype {v : V // v = x} ↦
      @Measure.pi {v : V // v = x} (fun _ ↦ ℝ) inst
        (fun _ ↦ Real.measureSpace.toMeasurableSpace) (fun _ ↦ volume)) (Subsingleton.elim _ _)
  exact ((volume_preserving_funUnique {v : V // v = x} ℝ).prod (MeasurePreserving.id volume)).comp
    h1

/-- The anchor-shift linear equivalence `(V → ℝ) ≃ₗ[ℝ] ℝ × ({v : V // v ≠ x} → ℝ)` preserves
Lebesgue measure `volume` to `volume.prod volume`. -/
theorem measurePreserving_anchorShiftLinearEquiv (x : V) :
    MeasurePreserving (anchorShiftLinearEquiv x) volume (volume.prod volume) := by
  have hcomp : (anchorShiftLinearEquiv x : (V → ℝ) → ℝ × ({v : V // v ≠ x} → ℝ)) =
      (splitAtMeasurableEquiv x) ∘ (anchorShiftEndEquiv x) :=
    funext fun f ↦ Prod.ext
      (by change f x = (anchorShiftEndEquiv x f) x; simp [anchorShiftEndEquiv])
      (funext fun v ↦ by
        change f v.val - f x =
            (anchorShiftEndEquiv x f) v.val; simp [anchorShiftEndEquiv, v.property])
  rw [hcomp]
  exact (measurePreserving_splitAtMeasurableEquiv x).comp
    (measurePreserving_of_det_eq_one (anchorShiftEndEquiv x) (det_anchorShiftEndEquiv x))

variable {T : SimpleGraph V}

/-- The anchored tree-gradient equivalence preserves Lebesgue measure on `{v : V // v ≠ x} → ℝ`. -/
theorem measurePreserving_anchoredTreeGradientEquiv (hT : T.IsTree) (x : V) :
    MeasurePreserving (anchoredTreeGradientEquiv hT x) volume volume :=
  measurePreserving_of_det_eq_one (anchoredTreeGradientEquiv hT x)
    (det_anchoredTreeGradientEquiv hT x)

/-- The tree-gradient linear equivalence `(V → ℝ) ≃ₗ[ℝ] ℝ × ({v : V // v ≠ x} → ℝ)` preserves
Lebesgue measure `volume` to `volume.prod volume`. -/
theorem measurePreserving_treeGradientLinearEquiv (hT : T.IsTree) (x : V) :
    MeasurePreserving (treeGradientLinearEquiv hT x) volume (volume.prod volume) := by
  have hcomp : (treeGradientLinearEquiv hT x : (V → ℝ) → ℝ × ({v : V // v ≠ x} → ℝ)) =
      (Prod.map id (anchoredTreeGradientEquiv hT x)) ∘ (anchorShiftLinearEquiv x) :=
    funext fun f ↦ treeGradientLinearEquiv_eq_comp_anchorShift hT x f
  rw [hcomp]
  exact ((MeasurePreserving.id volume).prod
    (measurePreserving_anchoredTreeGradientEquiv hT x)).comp
    (measurePreserving_anchorShiftLinearEquiv x)

end MeasurePreserving

/-! ### 1D Superexponential `cosh` and Double-Exponential Integrability -/

section OneDimIntegrals

private theorem mul_sub_log_add_one_le_exp {M : ℝ} (hM : 0 < M) (t : ℝ) :
    M * (t - Real.log M + 1) ≤ Real.exp t := by
  have h1 := Real.add_one_le_exp (t - Real.log M)
  rw [Real.exp_sub, Real.exp_log hM] at h1
  simpa only [mul_div_cancel₀ _ hM.ne'] using mul_le_mul_of_nonneg_left h1 hM.le

private theorem univ_eq_Iic_union_Ioi : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by
  ext u; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]
  exact le_or_gt u 0

private theorem integrable_exp_neg_abs : Integrable (fun u : ℝ ↦ Real.exp (-|u|)) volume := by
  rw [← integrableOn_univ, univ_eq_Iic_union_Ioi]
  exact ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).congr_fun
    (fun u hu ↦ by simp [abs_of_nonpos hu]) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun u hu ↦ by simp [abs_of_pos hu]) measurableSet_Ioi)

/-- 1D superexponential `cosh` decay: for every `β > 0` and `c : ℝ`, the function
`u ↦ exp (c * u) * exp (-β * (cosh u - 1))` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_exp_mul_exp_neg_cosh {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (c * u) * Real.exp (-β * (Real.cosh u - 1))) volume := by
  let M : ℝ := 2 * (|c| + 1) / β
  have hM : 0 < M := by positivity
  let K : ℝ := (|c| + 1) * (Real.log M - 1) + β
  refine (integrable_exp_neg_abs.const_mul (Real.exp K)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcosh : Real.exp |u| / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-u)]
    · rw [abs_of_neg hu]; linarith [Real.exp_pos u]
  have hmul : (β / 2) * M = |c| + 1 := by dsimp only [M]; field_simp
  have hβcosh : (|c| + 1) * (|u| - Real.log M + 1) ≤ β * Real.cosh u := calc
    (|c| + 1) * (|u| - Real.log M + 1)
      = (β / 2) * (M * (|u| - Real.log M + 1)) := by rw [← hmul]; ring
    _ ≤ (β / 2) * Real.exp |u| :=
        mul_le_mul_of_nonneg_left (mul_sub_log_add_one_le_exp hM |u|) (by positivity)
    _ = β * (Real.exp |u| / 2) := by ring
    _ ≤ β * Real.cosh u := mul_le_mul_of_nonneg_left hcosh hβ.le
  have hcu : c * u ≤ |c| * |u| := (le_abs_self _).trans_eq (abs_mul c u)
  dsimp only [K]; linarith

/-- 1D double-exponential integrability: for `a > 0` and `r < 0`, the function
`u ↦ exp (r * u) * exp (-a * exp (-u))` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_exp_mul_exp_neg_exp_neg {a r : ℝ} (ha : 0 < a) (hr : r < 0) :
    Integrable (fun u : ℝ ↦ Real.exp (r * u) * Real.exp (-a * Real.exp (-u))) volume := by
  rw [← integrableOn_univ, univ_eq_Iic_union_Ioi]
  refine IntegrableOn.union ?_ ?_
  · let M : ℝ := (-r + 1) / a
    have hM : 0 < M := div_pos (by linarith) ha
    let K : ℝ := (-r + 1) * (Real.log M - 1)
    refine ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).const_mul (Real.exp K)).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hmul : a * M = -r + 1 := by dsimp only [M]; field_simp
    have haexp : (-r + 1) * (-u - Real.log M + 1) ≤ a * Real.exp (-u) := calc
      (-r + 1) * (-u - Real.log M + 1)
        = a * (M * (-u - Real.log M + 1)) := by rw [← hmul]; ring
      _ ≤ a * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left (mul_sub_log_add_one_le_exp hM (-u)) ha.le
    dsimp only [K]; linarith
  · refine (integrableOn_exp_mul_Ioi hr 0).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle1 : Real.exp (-a * Real.exp (-u)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Real.exp_pos (-u)]
    nlinarith [Real.exp_pos (r * u)]

/-- For `a > 0` and `r < 0`, the double-exponential integral
`∫ u : ℝ, exp (r * u) * exp (-a * exp (-u))` is strictly positive. -/
theorem integral_exp_mul_exp_neg_exp_neg_pos {a r : ℝ} (ha : 0 < a) (hr : r < 0) :
    0 < ∫ u : ℝ, Real.exp (r * u) * Real.exp (-a * Real.exp (-u)) :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) (by fun_prop)
    (integrable_exp_mul_exp_neg_exp_neg ha hr) (fun _ ↦ by positivity) (by positivity)

end OneDimIntegrals

/-! ### Multivariate Tree Gaussian and `cosh` Integrals -/

section MultivariateTreeIntegrals

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}

private noncomputable def linearEquivToMeasurableEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗ[ℝ] F) : E ≃ᵐ F :=
  e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem exp_neg_half_tree_quad_eq (hT : T.IsTree) (x : V) (a_x : ℝ)
    (w : {v : V // v ≠ x} → ℝ) (s : V → ℝ) :
    Real.exp (-(1 / 2) * (a_x * (s x) ^ 2 +
        ∑ v : {v : V // v ≠ x}, w v * (s v.val - s (hT.treeParent x v.val)) ^ 2)) =
      Real.exp (-(a_x / 2) * (treeGradientLinearEquiv hT x s).1 ^ 2) *
        ∏ v : {v : V // v ≠ x},
          Real.exp (-(w v / 2) * ((treeGradientLinearEquiv hT x s).2 v) ^ 2) := by
  rw [mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  refine congrArg₂ (· * ·)
    (congrArg Real.exp (by simp only [treeGradientLinearEquiv_apply_fst]; ring))
    (Finset.prod_congr rfl fun v _ ↦
      congrArg Real.exp (by simp only [treeGradientLinearEquiv_apply_snd]; ring))

/-- Integrability of the multivariate tree Gaussian density along `(T, x)` when `a_x > 0` and
all edge weights `w v > 0`. -/
theorem integrable_exp_neg_half_tree_quad (hT : T.IsTree) (x : V) {a_x : ℝ} (ha : 0 < a_x)
    {w : {v : V // v ≠ x} → ℝ} (hw : ∀ v, 0 < w v) :
    Integrable (fun s : V → ℝ ↦
      Real.exp (-(1 / 2) * (a_x * (s x) ^ 2 +
        ∑ v : {v : V // v ≠ x}, w v * (s v.val - s (hT.treeParent x v.val)) ^ 2))) volume := by
  let e := linearEquivToMeasurableEquiv (treeGradientLinearEquiv hT x)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_treeGradientLinearEquiv hT x
  have hg : Integrable (fun p : ℝ × ({v : V // v ≠ x} → ℝ) ↦
      Real.exp (-(a_x / 2) * p.1 ^ 2) *
        ∏ v : {v : V // v ≠ x}, Real.exp (-(w v / 2) * (p.2 v) ^ 2)) (volume.prod volume) :=
    (integrable_exp_neg_mul_sq (by positivity)).mul_prod
      (Integrable.fintype_prod fun v ↦ integrable_exp_neg_mul_sq (by have := hw v; positivity))
  exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hg).congr
    (Filter.Eventually.of_forall fun s ↦ (exp_neg_half_tree_quad_eq hT x a_x w s).symm)

/-- Multivariate Gaussian integration along a finite rooted tree `(T, x)` via the measure-preserving
`treeGradientLinearEquiv` change of variables. -/
theorem integral_exp_neg_half_tree_quad (hT : T.IsTree) (x : V) {a_x : ℝ} (ha : 0 < a_x)
    {w : {v : V // v ≠ x} → ℝ} (hw : ∀ v, 0 < w v) :
    ∫ s : V → ℝ, Real.exp (-(1 / 2) * (a_x * (s x) ^ 2 +
        ∑ v : {v : V // v ≠ x}, w v * (s v.val - s (hT.treeParent x v.val)) ^ 2)) =
      Real.sqrt (2 * Real.pi / a_x) *
        ∏ v : {v : V // v ≠ x}, Real.sqrt (2 * Real.pi / w v) := by
  let e := linearEquivToMeasurableEquiv (treeGradientLinearEquiv hT x)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_treeGradientLinearEquiv hT x
  let f1 : ℝ → ℝ := fun u ↦ Real.exp (-(a_x / 2) * u ^ 2)
  let f2 : ({v : V // v ≠ x} → ℝ) → ℝ := fun y ↦
    ∏ v : {v : V // v ≠ x}, Real.exp (-(w v / 2) * (y v) ^ 2)
  rw [show (fun s : V → ℝ ↦ Real.exp (-(1 / 2) * (a_x * (s x) ^ 2 +
        ∑ v : {v : V // v ≠ x}, w v * (s v.val - s (hT.treeParent x v.val)) ^ 2))) =
      fun s ↦ f1 (e s).1 * f2 (e s).2 from funext (exp_neg_half_tree_quad_eq hT x a_x w),
    hmp.integral_comp' (g := fun p ↦ f1 p.1 * f2 p.2), MeasureTheory.integral_prod_mul f1 f2]
  dsimp only [f1, f2]
  rw [integral_fintype_prod_volume_eq_prod (f := fun v u ↦ Real.exp (-(w v / 2) * u ^ 2)),
    integral_gaussian (a_x / 2), show Real.pi / (a_x / 2) = 2 * Real.pi / a_x by
      field_simp [ha.ne']]
  refine congrArg _ (Finset.prod_congr rfl fun v _ ↦ ?_)
  rw [integral_gaussian (w v / 2), show Real.pi / (w v / 2) = 2 * Real.pi / w v by
    field_simp [(hw v).ne']]

/-- Lebesgue-integral (`lintegral`) companion of `integral_exp_neg_half_tree_quad`. -/
theorem lintegral_ofReal_exp_neg_half_tree_quad (hT : T.IsTree) (x : V) {a_x : ℝ} (ha : 0 < a_x)
    {w : {v : V // v ≠ x} → ℝ} (hw : ∀ v, 0 < w v) :
    ∫⁻ s : V → ℝ, ENNReal.ofReal (Real.exp (-(1 / 2) * (a_x * (s x) ^ 2 +
        ∑ v : {v : V // v ≠ x}, w v * (s v.val - s (hT.treeParent x v.val)) ^ 2))) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / a_x) *
        ∏ v : {v : V // v ≠ x}, Real.sqrt (2 * Real.pi / w v)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_half_tree_quad hT x ha hw)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_half_tree_quad hT x ha hw]

/-- Multivariate superexponential `cosh` integrability along a finite rooted tree `(T, x)` for
anchored configurations `τ : {v : V // v ≠ x} → ℝ`. -/
theorem integrable_exp_linear_mul_prod_exp_neg_cosh_tree (hT : T.IsTree) (x : V)
    {β : {v : V // v ≠ x} → ℝ} (hβ : ∀ v, 0 < β v) (c : {v : V // v ≠ x} → ℝ) :
    Integrable (fun τ : {v : V // v ≠ x} → ℝ ↦
      Real.exp (∑ v, c v * τ v) *
        ∏ v, Real.exp (-β v *
          (Real.cosh (extendZeroAt x τ v.val - extendZeroAt x τ (hT.treeParent x v.val)) - 1)))
      volume := by
  let L := anchoredTreeGradientEquiv hT x
  let e := linearEquivToMeasurableEquiv L
  have hmp : MeasurePreserving e volume volume := measurePreserving_anchoredTreeGradientEquiv hT x
  let c' : {v : V // v ≠ x} → ℝ := fun w ↦ ∑ v, c v * (L.symm (Pi.single w 1)) v
  have hlin : ∀ u : {v : V // v ≠ x} → ℝ, ∑ v, c v * (L.symm u) v = ∑ w, c' w * u w := by
    intro u
    have hu : u = ∑ w : {v : V // v ≠ x}, u w • Pi.single w (1 : ℝ) := by
      ext v; simp [Finset.sum_apply, Pi.single_apply]
    have hLsymm : L.symm u = ∑ w : {v : V // v ≠ x}, u w • L.symm (Pi.single w 1) := by
      conv_lhs => rw [hu]
      rw [map_sum]; exact Finset.sum_congr rfl fun w _ ↦ map_smul _ _ _
    calc ∑ v, c v * (L.symm u) v
        = ∑ v, c v * (∑ w, u w * (L.symm (Pi.single w 1)) v) := Finset.sum_congr rfl fun v _ ↦ by
            rw [hLsymm, Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]
      _ = ∑ v, ∑ w, c v * (u w * (L.symm (Pi.single w 1)) v) :=
          Finset.sum_congr rfl fun v _ ↦ Finset.mul_sum _ _ _
      _ = ∑ w, ∑ v, c v * (u w * (L.symm (Pi.single w 1)) v) := Finset.sum_comm
      _ = ∑ w, c' w * u w := Finset.sum_congr rfl fun w _ ↦ by
          simp only [c', Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  let g : ({v : V // v ≠ x} → ℝ) → ℝ := fun u ↦
    ∏ v, (Real.exp (c' v * u v) * Real.exp (-β v * (Real.cosh (u v) - 1)))
  have hg : Integrable g volume :=
    Integrable.fintype_prod fun v ↦ integrable_exp_mul_exp_neg_cosh (hβ v) (c' v)
  refine ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hg).congr
    (Filter.Eventually.of_forall fun τ ↦ ?_)
  dsimp only [Function.comp_apply, g]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  change Real.exp (∑ v, c' v * (L τ) v) * _ = _
  rw [show ∑ v, c' v * (L τ) v = ∑ v, c v * τ v by
    rw [← hlin (L τ)]; simp only [LinearEquiv.symm_apply_apply]]
  rfl

end MultivariateTreeIntegrals

/-! ### Non-Vacuity Witnesses on `pathGraph 2` -/

section Witnesses

/-- In `pathGraph 2` rooted at `0`, the unique parent of `1` is `0`. -/
theorem treeParent_pathGraph_two_one : (isTree_pathGraph_add_one 1).treeParent 0 1 = 0 := by
  have hT := isTree_pathGraph_add_one 1
  exact hT.isAncestor_treeParent_of_isChild ⟨by simp [pathGraph_adj], hT.isAncestor_root 0 1⟩

/-- Witness for `treeEdgeEquivNeRoot` on the nontrivial tree `pathGraph 2` rooted at `0`. -/
theorem witness_treeEdgeEquivNeRoot_pathGraph_two :
    (treeEdgeEquivNeRoot (isTree_pathGraph_add_one 1) 0 ⟨1, by decide⟩).val =
      s((1 : Fin 2), 0) := by
  rw [treeEdgeEquivNeRoot_apply_coe, treeParent_pathGraph_two_one]

/-- Witness for `treeGradientLinearEquiv` on the nontrivial tree `pathGraph 2` rooted at `0`. -/
theorem witness_treeGradientLinearEquiv_pathGraph_two (f : Fin 2 → ℝ) :
    (treeGradientLinearEquiv (isTree_pathGraph_add_one 1) 0 f).1 = f 0 ∧
      (treeGradientLinearEquiv (isTree_pathGraph_add_one 1) 0 f).2 ⟨1, by decide⟩ = f 1 - f 0 :=
  ⟨rfl, by simp [treeGradientLinearEquiv_apply_snd, treeParent_pathGraph_two_one]⟩

/-- Witness for `anchoredTreeGradientEquiv` on `pathGraph 2` rooted at `0`: since `1`'s parent is
`0`, the anchored gradient is the identity on `{v : Fin 2 // v ≠ 0} → ℝ`. -/
theorem witness_anchoredTreeGradientEquiv_pathGraph_two (τ : {v : Fin 2 // v ≠ 0} → ℝ) :
    anchoredTreeGradientEquiv (isTree_pathGraph_add_one 1) 0 τ = τ := by
  ext ⟨i, hi⟩; fin_cases i
  · exact absurd rfl hi
  · change anchoredTreeGradientEquiv (isTree_pathGraph_add_one 1) 0 τ ⟨1, hi⟩ = τ ⟨1, hi⟩
    rw [anchoredTreeGradientEquiv_apply, treeParent_pathGraph_two_one, extendZeroAt_self, sub_zero,
      extendZeroAt_coe]

/-- Witness for `integral_exp_neg_half_tree_quad` on `pathGraph 2` (`a_x = 2`, `w _ = 2`): the
Gaussian tree integral evaluates to `π`. -/
theorem witness_integral_exp_neg_half_tree_quad_pathGraph_two :
    ∫ s : Fin 2 → ℝ, Real.exp (-(1 / 2) * (2 * (s 0) ^ 2 +
        ∑ v : {v : Fin 2 // v ≠ 0},
          2 * (s v.val - s ((isTree_pathGraph_add_one 1).treeParent 0 v.val)) ^ 2)) = Real.pi := by
  rw [integral_exp_neg_half_tree_quad (isTree_pathGraph_add_one 1) 0
    (a_x := 2) (by norm_num) (w := fun _ ↦ 2) (fun _ ↦ by norm_num)]
  have hcard : (Finset.univ : Finset {v : Fin 2 // v ≠ 0}) = {⟨1, by decide⟩} := by
    ext ⟨i, hi⟩; fin_cases i
    · exact absurd rfl hi
    · simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; rfl
  rw [hcard, Finset.prod_singleton, show 2 * Real.pi / 2 = Real.pi by ring,
    Real.mul_self_sqrt Real.pi_pos.le]

/-- Witness for `integrable_exp_linear_mul_prod_exp_neg_cosh_tree` on `pathGraph 2`. -/
theorem witness_integrable_cosh_tree_pathGraph_two :
    Integrable (fun τ : {v : Fin 2 // v ≠ 0} → ℝ ↦
      Real.exp (∑ v : {v : Fin 2 // v ≠ 0}, (1 : ℝ) * τ v) *
        ∏ v : {v : Fin 2 // v ≠ 0}, Real.exp (-(1 : ℝ) * (Real.cosh (extendZeroAt 0 τ v.val -
          extendZeroAt 0 τ ((isTree_pathGraph_add_one 1).treeParent 0 v.val)) - 1))) volume :=
  integrable_exp_linear_mul_prod_exp_neg_cosh_tree (isTree_pathGraph_add_one 1) 0
    (β := fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ ↦ 1)

/-- Witness for `integral_exp_mul_exp_neg_exp_neg_pos` at `a = 1`, `r = -1`. -/
theorem witness_integral_exp_mul_exp_neg_exp_neg_pos :
    0 < ∫ u : ℝ, Real.exp ((-1 : ℝ) * u) * Real.exp (-(1 : ℝ) * Real.exp (-u)) :=
  integral_exp_mul_exp_neg_exp_neg_pos (by norm_num) (by norm_num)

end Witnesses

end SimpleGraph
