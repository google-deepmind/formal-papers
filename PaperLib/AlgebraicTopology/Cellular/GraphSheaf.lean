/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Cellular Sheaves on Oriented Graphs, Sheaf Laplacian, and Hodge Theorem

Universe-polymorphic cellular sheaves of real vector spaces and real inner product spaces over
oriented graphs, parameterized by fixed vertex and edge stalk families so cochain Hilbert spaces
remain independent of the restriction maps (Curry 2014; Hansen–Ghrist 2019, 2021).

## Main declarations

- `CellularSheaf.OrientedGraph`, `IsLoopless`, `reverse`: oriented graphs and edge reversal.
- `CellularSheaf.Sheaf`, `instAddCommGroup`, `instModuleReal`, `constantSheaf`: cellular sheaves
  on fixed stalks, vector space structure on restriction maps, and constant sheaves.
- `CellularSheaf.ZeroCochain`, `OneCochain`, `Sheaf.coboundaryLinear`, `Sheaf.coboundary`,
  `Sheaf.coboundaryHom`: `L²` cochain Hilbert spaces and the sheaf coboundary operator.
- `CellularSheaf.Sheaf.discord`, `tgtIncMap`, `srcIncMap`, `laplacian`: Dirichlet discord,
  incident restriction maps, and the sheaf Laplacian with local vertex formulas.
- `CellularSheaf.Sheaf.globalSections`, `ker_laplacian_eq_globalSections`,
  `range_laplacian_eq_orthogonal_globalSections`, `isCompl_globalSections_range_laplacian`:
  global sections and the cellular sheaf Hodge theorem.
- `CellularSheaf.twoVertexGraph`, `twoVertexConstantSheaf`,
  `exists_globalSection_and_pos_discord_twoVertex`: explicit non-vacuity witnesses.

## References

* Vicente Bosca, Robert Ghrist, *Neural Networks as Local-to-Global Computations*,
  arXiv:2603.14831 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁ w₂

namespace CellularSheaf

/-! ### Oriented Graphs -/

/-- An oriented graph with vertex type `V`, edge type `E`, and incidence maps `src, tgt : E → V`.
-/
@[ext] structure OrientedGraph (V : Type u) (E : Type v) where
  /-- Source vertex of an oriented edge. -/
  src : E → V
  /-- Target vertex of an oriented edge. -/
  tgt : E → V

namespace OrientedGraph
variable {V : Type u} {E : Type v}

/-- An oriented graph is loopless when every edge has distinct source and target vertices. -/
def IsLoopless (G : OrientedGraph V E) : Prop := ∀ e : E, G.src e ≠ G.tgt e

theorem isLoopless_def :
    (IsLoopless : OrientedGraph V E → Prop) = fun G ↦ ∀ e : E, G.src e ≠ G.tgt e := by rfl

@[simp] theorem isLoopless_iff (G : OrientedGraph V E) :
    G.IsLoopless ↔ ∀ e : E, G.src e ≠ G.tgt e := Iff.rfl

/-- The orientation-reversed graph obtained by swapping `src` and `tgt`. -/
def reverse (G : OrientedGraph V E) : OrientedGraph V E := ⟨G.tgt, G.src⟩

theorem reverse_def (G : OrientedGraph V E) : G.reverse = ⟨G.tgt, G.src⟩ := by rfl

@[simp] theorem reverse_src (G : OrientedGraph V E) (e : E) : G.reverse.src e = G.tgt e := by rfl

@[simp] theorem reverse_tgt (G : OrientedGraph V E) (e : E) : G.reverse.tgt e = G.src e := by rfl

@[simp] theorem reverse_reverse (G : OrientedGraph V E) : G.reverse.reverse = G := by rfl

/-- Reversing all edge orientations preserves looplessness. -/
theorem isLoopless_reverse (G : OrientedGraph V E) : G.reverse.IsLoopless ↔ G.IsLoopless :=
  ⟨fun h e hst ↦ h e hst.symm, fun h e hts ↦ h e hts.symm⟩

end OrientedGraph

/-! ### Cellular Sheaves and Module Structure -/

/-- A cellular sheaf of real vector spaces over `G` with fixed vertex stalks `Fv` and edge
stalks `Fe`. -/
@[ext] structure Sheaf {V : Type u} {E : Type v} (G : OrientedGraph V E)
    (Fv : V → Type w₁) (Fe : E → Type w₂)
    [∀ v, AddCommGroup (Fv v)] [∀ v, Module ℝ (Fv v)]
    [∀ e, AddCommGroup (Fe e)] [∀ e, Module ℝ (Fe e)] where
  /-- Restriction linear map from `Fv (G.src e)` into `Fe e`. -/
  srcMap : ∀ e : E, Fv (G.src e) →ₗ[ℝ] Fe e
  /-- Restriction linear map from `Fv (G.tgt e)` into `Fe e`. -/
  tgtMap : ∀ e : E, Fv (G.tgt e) →ₗ[ℝ] Fe e

namespace Sheaf
section Algebraic
variable {V : Type u} {E : Type v} {G : OrientedGraph V E}
variable {Fv : V → Type w₁} {Fe : E → Type w₂}
variable [∀ v, AddCommGroup (Fv v)] [∀ v, Module ℝ (Fv v)]
variable [∀ e, AddCommGroup (Fe e)] [∀ e, Module ℝ (Fe e)]

/-- Zero cellular sheaf with zero restriction maps on every incidence. -/
instance instZero : Zero (Sheaf G Fv Fe) where zero := ⟨fun _ ↦ 0, fun _ ↦ 0⟩

/-- Pointwise addition of cellular sheaves on fixed stalks. -/
instance instAdd : Add (Sheaf G Fv Fe) where
  add F₁ F₂ := ⟨fun e ↦ F₁.srcMap e + F₂.srcMap e, fun e ↦ F₁.tgtMap e + F₂.tgtMap e⟩

/-- Pointwise negation of a cellular sheaf on fixed stalks. -/
instance instNeg : Neg (Sheaf G Fv Fe) where
  neg F := ⟨fun e ↦ -F.srcMap e, fun e ↦ -F.tgtMap e⟩

/-- Pointwise subtraction of cellular sheaves on fixed stalks. -/
instance instSub : Sub (Sheaf G Fv Fe) where
  sub F₁ F₂ := ⟨fun e ↦ F₁.srcMap e - F₂.srcMap e, fun e ↦ F₁.tgtMap e - F₂.tgtMap e⟩

/-- Pointwise real scalar multiplication of a cellular sheaf on fixed stalks. -/
instance instSMulReal : SMul ℝ (Sheaf G Fv Fe) where
  smul c F := ⟨fun e ↦ c • F.srcMap e, fun e ↦ c • F.tgtMap e⟩

@[simp] theorem zero_srcMap (e : E) : (0 : Sheaf G Fv Fe).srcMap e = 0 := by rfl

@[simp] theorem zero_tgtMap (e : E) : (0 : Sheaf G Fv Fe).tgtMap e = 0 := by rfl

@[simp] theorem add_srcMap (F₁ F₂ : Sheaf G Fv Fe) (e : E) :
    (F₁ + F₂).srcMap e = F₁.srcMap e + F₂.srcMap e := by rfl

@[simp] theorem add_tgtMap (F₁ F₂ : Sheaf G Fv Fe) (e : E) :
    (F₁ + F₂).tgtMap e = F₁.tgtMap e + F₂.tgtMap e := by rfl

@[simp] theorem neg_srcMap (F : Sheaf G Fv Fe) (e : E) : (-F).srcMap e = -F.srcMap e := by rfl

@[simp] theorem neg_tgtMap (F : Sheaf G Fv Fe) (e : E) : (-F).tgtMap e = -F.tgtMap e := by rfl

@[simp] theorem sub_srcMap (F₁ F₂ : Sheaf G Fv Fe) (e : E) :
    (F₁ - F₂).srcMap e = F₁.srcMap e - F₂.srcMap e := by rfl

@[simp] theorem sub_tgtMap (F₁ F₂ : Sheaf G Fv Fe) (e : E) :
    (F₁ - F₂).tgtMap e = F₁.tgtMap e - F₂.tgtMap e := by rfl

@[simp] theorem smul_srcMap (c : ℝ) (F : Sheaf G Fv Fe) (e : E) :
    (c • F).srcMap e = c • F.srcMap e := by rfl

@[simp] theorem smul_tgtMap (c : ℝ) (F : Sheaf G Fv Fe) (e : E) :
    (c • F).tgtMap e = c • F.tgtMap e := by rfl

/-- Additive commutative group structure on cellular sheaves with fixed stalks. -/
instance instAddCommGroup : AddCommGroup (Sheaf G Fv Fe) where
  add_assoc _ _ _ := by ext e <;> simp [add_assoc]
  zero_add _ := by ext e <;> simp
  add_zero _ := by ext e <;> simp
  neg_add_cancel _ := by ext e <;> simp
  add_comm _ _ := by ext e <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext e <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on cellular sheaves with fixed stalks. -/
instance instModuleReal : Module ℝ (Sheaf G Fv Fe) where
  one_smul _ := by ext e <;> simp
  mul_smul _ _ _ := by ext e <;> simp [mul_smul]
  smul_zero _ := by ext e <;> simp
  smul_add _ _ _ := by ext e <;> simp
  add_smul _ _ _ := by ext e <;> simp [add_smul]
  zero_smul _ := by ext e <;> simp

end Algebraic
end Sheaf

/-- The constant cellular sheaf on `G` with common stalk `W` and identity restriction maps. -/
def constantSheaf {V : Type u} {E : Type v} (G : OrientedGraph V E) (W : Type w)
    [AddCommGroup W] [Module ℝ W] : Sheaf G (fun _ ↦ W) (fun _ ↦ W) where
  srcMap _ := LinearMap.id
  tgtMap _ := LinearMap.id

theorem constantSheaf_def {V : Type u} {E : Type v} (G : OrientedGraph V E) (W : Type w)
    [AddCommGroup W] [Module ℝ W] :
    constantSheaf G W = ⟨fun _ ↦ LinearMap.id, fun _ ↦ LinearMap.id⟩ := by rfl

@[simp] theorem constantSheaf_srcMap {V : Type u} {E : Type v} (G : OrientedGraph V E)
    (W : Type w) [AddCommGroup W] [Module ℝ W] (e : E) :
    (constantSheaf G W).srcMap e = LinearMap.id := by rfl

@[simp] theorem constantSheaf_tgtMap {V : Type u} {E : Type v} (G : OrientedGraph V E)
    (W : Type w) [AddCommGroup W] [Module ℝ W] (e : E) :
    (constantSheaf G W).tgtMap e = LinearMap.id := by rfl

/-! ### Cochain Hilbert Spaces and Coboundary Operator -/

/-- The `0`-cochain `L²` Hilbert space `∏₂ (v : V), Fv v`. -/
abbrev ZeroCochain {V : Type u} (Fv : V → Type w₁) : Type (max u w₁) := PiLp 2 Fv

/-- The `1`-cochain `L²` Hilbert space `∏₂ (e : E), Fe e`. -/
abbrev OneCochain {E : Type v} (Fe : E → Type w₂) : Type (max v w₂) := PiLp 2 Fe

namespace ZeroCochain
/-- Inner product on `0`-cochains expressed as the sum of vertex-stalk inner products. -/
theorem inner_eq_sum {V : Type u} [Fintype V] {Fv : V → Type w₁}
    [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
    (x y : ZeroCochain Fv) : inner ℝ x y = ∑ v : V, inner ℝ (x v) (y v) :=
  PiLp.inner_apply x y

/-- Squared `L²` norm on `0`-cochains expressed as the sum of squared vertex-stalk norms. -/
theorem norm_sq_eq_sum {V : Type u} [Fintype V] {Fv : V → Type w₁}
    [∀ v, NormedAddCommGroup (Fv v)] (x : ZeroCochain Fv) :
    ‖x‖ ^ 2 = ∑ v : V, ‖x v‖ ^ 2 := PiLp.norm_sq_eq_of_L2 Fv x
end ZeroCochain

namespace OneCochain
/-- Inner product on `1`-cochains expressed as the sum of edge-stalk inner products. -/
theorem inner_eq_sum {E : Type v} [Fintype E] {Fe : E → Type w₂}
    [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
    (x y : OneCochain Fe) : inner ℝ x y = ∑ e : E, inner ℝ (x e) (y e) :=
  PiLp.inner_apply x y

/-- Squared `L²` norm on `1`-cochains expressed as the sum of squared edge-stalk norms. -/
theorem norm_sq_eq_sum {E : Type v} [Fintype E] {Fe : E → Type w₂}
    [∀ e, NormedAddCommGroup (Fe e)] (x : OneCochain Fe) :
    ‖x‖ ^ 2 = ∑ e : E, ‖x e‖ ^ 2 := PiLp.norm_sq_eq_of_L2 Fe x
end OneCochain

namespace Sheaf

section CoboundaryLinear
variable {V : Type u} {E : Type v} {G : OrientedGraph V E}
variable {Fv : V → Type w₁} {Fe : E → Type w₂}
variable [∀ v, AddCommGroup (Fv v)] [∀ v, Module ℝ (Fv v)]
variable [∀ e, AddCommGroup (Fe e)] [∀ e, Module ℝ (Fe e)]

/-- Algebraic coboundary `(δF x) e = F.tgtMap e x_{tgt e} - F.srcMap e x_{src e}`. -/
def coboundaryLinear (F : Sheaf G Fv Fe) : (∀ v, Fv v) →ₗ[ℝ] (∀ e, Fe e) where
  toFun x e := F.tgtMap e (x (G.tgt e)) - F.srcMap e (x (G.src e))
  map_add' x y := by ext e; simp only [Pi.add_apply, map_add]; abel
  map_smul' c x := by ext e; simp [smul_sub]

theorem coboundaryLinear_def (F : Sheaf G Fv Fe) :
    F.coboundaryLinear =
      { toFun := fun x e ↦ F.tgtMap e (x (G.tgt e)) - F.srcMap e (x (G.src e))
        map_add' := fun x y ↦ by ext e; simp only [Pi.add_apply, map_add]; abel
        map_smul' := fun c x ↦ by ext e; simp [smul_sub] } := by rfl

@[simp] theorem coboundaryLinear_apply (F : Sheaf G Fv Fe) (x : ∀ v, Fv v) (e : E) :
    F.coboundaryLinear x e = F.tgtMap e (x (G.tgt e)) - F.srcMap e (x (G.src e)) := by rfl
end CoboundaryLinear

section HilbertCoboundary
variable {V : Type u} {E : Type v} {G : OrientedGraph V E}
variable {Fv : V → Type w₁} {Fe : E → Type w₂}
variable [Fintype V] [Fintype E]
variable [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
variable [∀ v, FiniteDimensional ℝ (Fv v)]
variable [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]

/-- The continuous linear cellular sheaf coboundary operator on `L²` cochain spaces. -/
noncomputable def coboundary (F : Sheaf G Fv Fe) : ZeroCochain Fv →L[ℝ] OneCochain Fe :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (∀ e, Fe e)).symm.toLinearMap.comp
      (F.coboundaryLinear.comp (WithLp.linearEquiv 2 ℝ (∀ v, Fv v)).toLinearMap))

theorem coboundary_def (F : Sheaf G Fv Fe) :
    F.coboundary = LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 2 ℝ (∀ e, Fe e)).symm.toLinearMap.comp
        (F.coboundaryLinear.comp (WithLp.linearEquiv 2 ℝ (∀ v, Fv v)).toLinearMap)) := by rfl

@[simp] theorem coboundary_apply (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) (e : E) :
    (F.coboundary x) e = F.tgtMap e (x (G.tgt e)) - F.srcMap e (x (G.src e)) := by rfl

@[simp] theorem coboundary_zero : (0 : Sheaf G Fv Fe).coboundary = 0 := by ext x e; simp

@[simp] theorem coboundary_add (F₁ F₂ : Sheaf G Fv Fe) :
    (F₁ + F₂).coboundary = F₁.coboundary + F₂.coboundary := by
  ext x e; simp only [coboundary_apply, add_tgtMap, add_srcMap, LinearMap.add_apply, add_apply,
    PiLp.add_apply]; abel

@[simp] theorem coboundary_neg (F : Sheaf G Fv Fe) : (-F).coboundary = -F.coboundary := by
  ext x e; simp only [coboundary_apply, neg_tgtMap, neg_srcMap, LinearMap.neg_apply, neg_apply,
    PiLp.neg_apply]; abel

@[simp] theorem coboundary_sub (F₁ F₂ : Sheaf G Fv Fe) :
    (F₁ - F₂).coboundary = F₁.coboundary - F₂.coboundary := by
  ext x e; simp only [coboundary_apply, sub_tgtMap, sub_srcMap, LinearMap.sub_apply, sub_apply,
    PiLp.sub_apply]; abel

@[simp] theorem coboundary_smul (c : ℝ) (F : Sheaf G Fv Fe) :
    (c • F).coboundary = c • F.coboundary := by ext x e; simp [smul_sub]

/-- Bundled real linear dependence of `F.coboundary` on the sheaf `F`. -/
noncomputable def coboundaryHom :
    Sheaf G Fv Fe →ₗ[ℝ] (ZeroCochain Fv →L[ℝ] OneCochain Fe) where
  toFun := coboundary
  map_add' := coboundary_add
  map_smul' := coboundary_smul

@[simp] theorem coboundaryHom_apply (F : Sheaf G Fv Fe) : coboundaryHom F = F.coboundary := by rfl

/-! ### Sheaf Discord -/

/-- The sheaf Dirichlet energy (discord) `‖F.coboundary x‖²` of a `0`-cochain `x`. -/
noncomputable def discord (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) : ℝ := ‖F.coboundary x‖ ^ 2

theorem discord_def (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    F.discord x = ‖F.coboundary x‖ ^ 2 := by rfl

/-- Expansion of the sheaf discord as the sum of squared edge discrepancies. -/
theorem discord_eq_sum (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    F.discord x = ∑ e : E, ‖(F.coboundary x) e‖ ^ 2 :=
  OneCochain.norm_sq_eq_sum (F.coboundary x)

/-- Nonnegativity of the sheaf discord. -/
theorem discord_nonneg (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) : 0 ≤ F.discord x :=
  sq_nonneg ‖F.coboundary x‖

@[simp] theorem discord_zero (F : Sheaf G Fv Fe) : F.discord 0 = 0 := by simp [discord_def]

@[simp] theorem discord_neg (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    F.discord (-x) = F.discord x := by simp [discord_def]

/-- Quadratic homogeneity of the sheaf discord under scalar multiplication. -/
theorem discord_smul (F : Sheaf G Fv Fe) (c : ℝ) (x : ZeroCochain Fv) :
    F.discord (c • x) = c ^ 2 * F.discord x := by simp [discord_def, norm_smul, mul_pow]

/-- Vanishing of the sheaf discord characterizes the kernel of the coboundary operator. -/
@[simp] theorem discord_eq_zero_iff (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    F.discord x = 0 ↔ F.coboundary x = 0 := by simp [discord_def]

end HilbertCoboundary

/-! ### Incident Restriction Maps -/

private lemma sum_eq_single_apply {V : Type u} {M : Type*} [Fintype V] [AddCommMonoid M]
    (v₀ : V) (f : ∀ _ : V, M) (hf : ∀ v, v ≠ v₀ → f v = 0) : (∑ v : V, f v) = f v₀ :=
  Finset.sum_eq_single v₀ (fun v _ hv ↦ hf v hv) (fun h ↦ (h (Finset.mem_univ _)).elim)

section IncidentMaps
variable {V : Type u} {E : Type v} {G : OrientedGraph V E}
variable {Fv : V → Type w₁} {Fe : E → Type w₂}
variable [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
variable [∀ v, FiniteDimensional ℝ (Fv v)]
variable [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
variable [DecidableEq V]

/-- Target-incidence restriction `Fv v →L[ℝ] Fe e`, equal to `F.tgtMap e` if `G.tgt e = v`. -/
noncomputable def tgtIncMap (F : Sheaf G Fv Fe) (v : V) (e : E) : Fv v →L[ℝ] Fe e :=
  if h : G.tgt e = v then (h ▸ F.tgtMap e).toContinuousLinearMap else 0

/-- Source-incidence restriction `Fv v →L[ℝ] Fe e`, equal to `F.srcMap e` if `G.src e = v`. -/
noncomputable def srcIncMap (F : Sheaf G Fv Fe) (v : V) (e : E) : Fv v →L[ℝ] Fe e :=
  if h : G.src e = v then (h ▸ F.srcMap e).toContinuousLinearMap else 0

theorem tgtIncMap_def (F : Sheaf G Fv Fe) (v : V) (e : E) :
    F.tgtIncMap v e =
      if h : G.tgt e = v then (h ▸ F.tgtMap e).toContinuousLinearMap else 0 := by rfl

theorem srcIncMap_def (F : Sheaf G Fv Fe) (v : V) (e : E) :
    F.srcIncMap v e =
      if h : G.src e = v then (h ▸ F.srcMap e).toContinuousLinearMap else 0 := by rfl

@[simp] theorem tgtIncMap_tgt (F : Sheaf G Fv Fe) (e : E) :
    F.tgtIncMap (G.tgt e) e = (F.tgtMap e).toContinuousLinearMap := by simp [tgtIncMap_def]

@[simp] theorem srcIncMap_src (F : Sheaf G Fv Fe) (e : E) :
    F.srcIncMap (G.src e) e = (F.srcMap e).toContinuousLinearMap := by simp [srcIncMap_def]

@[simp] theorem tgtIncMap_of_ne (F : Sheaf G Fv Fe) {v : V} {e : E} (h : G.tgt e ≠ v) :
    F.tgtIncMap v e = 0 := by simp [tgtIncMap_def, h]

@[simp] theorem srcIncMap_of_ne (F : Sheaf G Fv Fe) {v : V} {e : E} (h : G.src e ≠ v) :
    F.srcIncMap v e = 0 := by simp [srcIncMap_def, h]

/-- In a loopless graph, the target-incidence map at the source vertex vanishes. -/
theorem tgtIncMap_src_of_isLoopless (F : Sheaf G Fv Fe) (hG : G.IsLoopless) (e : E) :
    F.tgtIncMap (G.src e) e = 0 := F.tgtIncMap_of_ne (hG e).symm

/-- In a loopless graph, the source-incidence map at the target vertex vanishes. -/
theorem srcIncMap_tgt_of_isLoopless (F : Sheaf G Fv Fe) (hG : G.IsLoopless) (e : E) :
    F.srcIncMap (G.tgt e) e = 0 := F.srcIncMap_of_ne (hG e)

/-- Summing `F.tgtIncMap v e (x v)` over all vertices recovers `F.tgtMap e (x (G.tgt e))`. -/
theorem sum_tgtIncMap_apply [Fintype V] (F : Sheaf G Fv Fe) (x : ∀ v, Fv v) (e : E) :
    (∑ v : V, F.tgtIncMap v e (x v)) = F.tgtMap e (x (G.tgt e)) := by
  rw [sum_eq_single_apply (G.tgt e) _ (fun v hv ↦ by simp [hv.symm])]; simp

/-- Summing `F.srcIncMap v e (x v)` over all vertices recovers `F.srcMap e (x (G.src e))`. -/
theorem sum_srcIncMap_apply [Fintype V] (F : Sheaf G Fv Fe) (x : ∀ v, Fv v) (e : E) :
    (∑ v : V, F.srcIncMap v e (x v)) = F.srcMap e (x (G.src e)) := by
  rw [sum_eq_single_apply (G.src e) _ (fun v hv ↦ by simp [hv.symm])]; simp

end IncidentMaps

/-! ### Sheaf Laplacian, Quadratic Form, Symmetry, and Local Vertex Action -/

private lemma sum_piSingle_apply {V : Type u} {Fv : V → Type w₁} {M : Type*}
    [Fintype V] [DecidableEq V] [∀ v, AddCommMonoid (Fv v)] [AddCommMonoid M]
    (v : V) (u : Fv v) (g : ∀ w : V, Fv w → M) (hg : ∀ w, g w 0 = 0) :
    (∑ w : V, g w ((WithLp.toLp 2 (Pi.single v u)) w)) = g v u := by
  rw [sum_eq_single_apply v _ (fun w hw ↦ by simp [Pi.single_eq_of_ne hw, hg w])]
  simp [Pi.single_eq_same]

section Laplacian
variable {V : Type u} {E : Type v} {G : OrientedGraph V E}
variable {Fv : V → Type w₁} {Fe : E → Type w₂}
variable [Fintype V] [Fintype E]
variable [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
variable [∀ v, FiniteDimensional ℝ (Fv v)]
variable [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]
variable [∀ e, CompleteSpace (Fe e)]

/-- The cellular sheaf Laplacian `L_F := δ_F^* ∘ δ_F` on `0`-cochains. -/
noncomputable def laplacian (F : Sheaf G Fv Fe) : ZeroCochain Fv →L[ℝ] ZeroCochain Fv :=
  F.coboundary.adjoint.comp F.coboundary

theorem laplacian_def (F : Sheaf G Fv Fe) :
    F.laplacian = F.coboundary.adjoint.comp F.coboundary := by rfl

/-- Bilinear Dirichlet form identity `⟪x, L_F y⟫ = ⟪δ_F x, δ_F y⟫`. -/
theorem inner_laplacian_right (F : Sheaf G Fv Fe) (x y : ZeroCochain Fv) :
    inner ℝ x (F.laplacian y) = inner ℝ (F.coboundary x) (F.coboundary y) := by
  rw [laplacian_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Symmetric bilinear Dirichlet form identity `⟪L_F x, y⟫ = ⟪δ_F x, δ_F y⟫`. -/
theorem inner_laplacian_left (F : Sheaf G Fv Fe) (x y : ZeroCochain Fv) :
    inner ℝ (F.laplacian x) y = inner ℝ (F.coboundary x) (F.coboundary y) := by
  rw [laplacian_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Quadratic form identity `⟪x, L_F x⟫ = discord_F(x)`. -/
theorem inner_laplacian_self (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    inner ℝ x (F.laplacian x) = F.discord x := by
  rw [inner_laplacian_right, real_inner_self_eq_norm_sq, discord_def]

/-- Self-adjointness of the sheaf Laplacian as a bounded operator. -/
@[simp] theorem laplacian_adjoint (F : Sheaf G Fv Fe) :
    ContinuousLinearMap.adjoint F.laplacian = F.laplacian := by
  rw [laplacian_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- Symmetry of the sheaf Laplacian on the `L²` space of `0`-cochains. -/
theorem isSymmetric_laplacian (F : Sheaf G Fv Fe) :
    (F.laplacian : ZeroCochain Fv →ₗ[ℝ] ZeroCochain Fv).IsSymmetric := by
  intro x y; simp only [ContinuousLinearMap.coe_coe]
  rw [inner_laplacian_left, inner_laplacian_right]

/-- Positive semidefiniteness of the sheaf Laplacian quadratic form. -/
theorem inner_laplacian_self_nonneg (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    0 ≤ inner ℝ x (F.laplacian x) := by rw [inner_laplacian_self]; exact F.discord_nonneg x

section LocalAction
variable [DecidableEq V]

/-- Vertexwise action of the adjoint coboundary `δ_F^* y` via incident restriction adjoints. -/
theorem coboundary_adjoint_apply (F : Sheaf G Fv Fe) (y : OneCochain Fe) (v : V) :
    (ContinuousLinearMap.adjoint F.coboundary y) v =
      ∑ e : E, ((F.tgtIncMap v e).adjoint (y e) - (F.srcIncMap v e).adjoint (y e)) := by
  refine ext_inner_left ℝ fun u ↦ ?_
  let sx : ZeroCochain Fv := WithLp.toLp 2 (Pi.single v u)
  have hsx : inner ℝ u ((ContinuousLinearMap.adjoint F.coboundary y) v) =
      inner ℝ sx (ContinuousLinearMap.adjoint F.coboundary y) := by
    rw [ZeroCochain.inner_eq_sum]
    exact (sum_piSingle_apply v u
      (fun w z ↦ inner ℝ z ((ContinuousLinearMap.adjoint F.coboundary y) w))
      (fun _ ↦ inner_zero_left _)).symm
  rw [hsx, ContinuousLinearMap.adjoint_inner_right, OneCochain.inner_eq_sum]
  have hterm : ∀ e : E, inner ℝ ((F.coboundary sx) e) (y e) =
      inner ℝ u ((F.tgtIncMap v e).adjoint (y e) - (F.srcIncMap v e).adjoint (y e)) := by
    intro e
    have hce : (F.coboundary sx) e = F.tgtIncMap v e u - F.srcIncMap v e u := by
      rw [coboundary_apply, ← F.sum_tgtIncMap_apply (fun w ↦ sx w) e,
        ← F.sum_srcIncMap_apply (fun w ↦ sx w) e,
        sum_piSingle_apply v u (fun w z ↦ F.tgtIncMap w e z) (fun _ ↦ map_zero _),
        sum_piSingle_apply v u (fun w z ↦ F.srcIncMap w e z) (fun _ ↦ map_zero _)]
    rw [hce, inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hterm, inner_sum]

/-- Edge-filtered vertexwise formula for the adjoint coboundary `δ_F^* y`. -/
theorem coboundary_adjoint_apply_filter (F : Sheaf G Fv Fe) (y : OneCochain Fe) (v : V) :
    (ContinuousLinearMap.adjoint F.coboundary y) v =
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v), (F.tgtIncMap v e).adjoint (y e)) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v), (F.srcIncMap v e).adjoint (y e)) := by
  rw [F.coboundary_adjoint_apply, Finset.sum_sub_distrib]
  congr 1 <;> rw [Finset.sum_filter] <;> refine Finset.sum_congr rfl fun e _ ↦ ?_
  · split_ifs with h <;> [rfl; simp [F.tgtIncMap_of_ne h]]
  · split_ifs with h <;> [rfl; simp [F.srcIncMap_of_ne h]]

/-- Local vertexwise action of the sheaf Laplacian `(L_F x)_v` summed over all edges. -/
theorem laplacian_apply (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) (v : V) :
    (F.laplacian x) v =
      ∑ e : E, ((F.tgtIncMap v e).adjoint ((F.coboundary x) e) -
        (F.srcIncMap v e).adjoint ((F.coboundary x) e)) := by
  rw [laplacian_def, ContinuousLinearMap.comp_apply]
  exact F.coboundary_adjoint_apply (F.coboundary x) v

/-- Edge-filtered local vertexwise action of the sheaf Laplacian `(L_F x)_v`. -/
theorem laplacian_apply_filter (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) (v : V) :
    (F.laplacian x) v =
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v),
        (F.tgtIncMap v e).adjoint (F.tgtIncMap v e (x v) - F.srcMap e (x (G.src e)))) +
      (∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = v),
        (F.srcIncMap v e).adjoint (F.srcIncMap v e (x v) - F.tgtMap e (x (G.tgt e)))) := by
  rw [laplacian_def, ContinuousLinearMap.comp_apply, F.coboundary_adjoint_apply_filter,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have h : G.tgt e = v := (Finset.mem_filter.mp he).2; subst h; simp
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have h : G.src e = v := (Finset.mem_filter.mp he).2; subst h; simp

/-- Hansen–Ghrist local vertex formula for the sheaf Laplacian on a loopless oriented graph. -/
theorem laplacian_apply_of_isLoopless (F : Sheaf G Fv Fe) (hG : G.IsLoopless)
    (x : ZeroCochain Fv) (v : V) :
    (F.laplacian x) v =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.tgt e = v ∨ G.src e = v),
        if G.tgt e = v then
          (F.tgtIncMap v e).adjoint (F.tgtIncMap v e (x v) - F.srcMap e (x (G.src e)))
        else
          (F.srcIncMap v e).adjoint (F.srcIncMap v e (x v) - F.tgtMap e (x (G.tgt e))) := by
  classical
  rw [F.laplacian_apply_filter]
  have hfilter : Finset.univ.filter (fun e ↦ G.tgt e = v ∨ G.src e = v) =
      Finset.univ.filter (fun e ↦ G.tgt e = v) ∪ Finset.univ.filter (fun e ↦ G.src e = v) := by
    ext e; simp [Finset.mem_filter]
  have hdisj : Disjoint (Finset.univ.filter (fun e ↦ G.tgt e = v))
      (Finset.univ.filter (fun e ↦ G.src e = v)) := by
    rw [Finset.disjoint_left]; intro e het hes
    exact hG e ((Finset.mem_filter.mp hes).2.trans (Finset.mem_filter.mp het).2.symm)
  rw [hfilter, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun e he ↦ ?_; simp [(Finset.mem_filter.mp he).2]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    have ht : G.tgt e ≠ v := fun h ↦ hG e ((Finset.mem_filter.mp he).2.trans h.symm)
    simp [ht]

end LocalAction
end Laplacian

/-! ### Global Sections and Cellular Sheaf Hodge Theorem -/

section HodgeTheorem
variable {V : Type u} {E : Type v} {G : OrientedGraph V E}
variable {Fv : V → Type w₁} {Fe : E → Type w₂}
variable [Fintype V] [Fintype E]
variable [∀ v, NormedAddCommGroup (Fv v)] [∀ v, InnerProductSpace ℝ (Fv v)]
variable [∀ v, FiniteDimensional ℝ (Fv v)]
variable [∀ e, NormedAddCommGroup (Fe e)] [∀ e, InnerProductSpace ℝ (Fe e)]

/-- The submodule of global sections `H⁰(G; F) = ker(δ_F)` of a cellular sheaf `F`. -/
noncomputable def globalSections (F : Sheaf G Fv Fe) : Submodule ℝ (ZeroCochain Fv) :=
  LinearMap.ker (F.coboundary : ZeroCochain Fv →ₗ[ℝ] OneCochain Fe)

theorem globalSections_def (F : Sheaf G Fv Fe) :
    F.globalSections = LinearMap.ker (F.coboundary : ZeroCochain Fv →ₗ[ℝ] OneCochain Fe) := by
  rfl

@[simp] theorem mem_globalSections_iff (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    x ∈ F.globalSections ↔ F.coboundary x = 0 := Iff.rfl

/-- A `0`-cochain is a global section iff its restrictions agree along every oriented edge. -/
theorem mem_globalSections_iff_forall (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    x ∈ F.globalSections ↔ ∀ e : E, F.tgtMap e (x (G.tgt e)) = F.srcMap e (x (G.src e)) := by
  rw [mem_globalSections_iff, PiLp.ext_iff]
  refine forall_congr' fun e ↦ ?_; simp [coboundary_apply, sub_eq_zero]

/-- A `0`-cochain is a global section iff its sheaf discord vanishes. -/
theorem mem_globalSections_iff_discord_eq_zero (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    x ∈ F.globalSections ↔ F.discord x = 0 := by rw [mem_globalSections_iff, discord_eq_zero_iff]

variable [∀ e, CompleteSpace (Fe e)]

/-- **Cellular Sheaf Hodge Theorem (Kernel Identification)**: `ker(L_F) = H⁰(G; F)`. -/
theorem ker_laplacian_eq_globalSections (F : Sheaf G Fv Fe) :
    LinearMap.ker (F.laplacian : ZeroCochain Fv →ₗ[ℝ] ZeroCochain Fv) = F.globalSections :=
  ContinuousLinearMap.ker_adjoint_comp_self F.coboundary

/-- A `0`-cochain is harmonic (`L_F x = 0`) iff it is a cocycle (`δ_F x = 0`). -/
@[simp] theorem laplacian_eq_zero_iff (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    F.laplacian x = 0 ↔ F.coboundary x = 0 := by
  change x ∈ LinearMap.ker (F.laplacian : ZeroCochain Fv →ₗ[ℝ] ZeroCochain Fv) ↔
    x ∈ F.globalSections
  rw [F.ker_laplacian_eq_globalSections]

/-- A `0`-cochain is a global section iff it lies in the kernel of the sheaf Laplacian. -/
theorem mem_globalSections_iff_laplacian_eq_zero (F : Sheaf G Fv Fe) (x : ZeroCochain Fv) :
    x ∈ F.globalSections ↔ F.laplacian x = 0 := (F.laplacian_eq_zero_iff x).symm

/-- The range of the sheaf Laplacian equals the orthogonal complement of `H⁰(G; F)`. -/
theorem range_laplacian_eq_orthogonal_globalSections (F : Sheaf G Fv Fe) :
    LinearMap.range (F.laplacian : ZeroCochain Fv →ₗ[ℝ] ZeroCochain Fv) = F.globalSectionsᗮ := by
  have hker : LinearMap.ker (F.laplacian : ZeroCochain Fv →ₗ[ℝ] ZeroCochain Fv) =
      F.globalSections := F.ker_laplacian_eq_globalSections
  rw [← hker, ContinuousLinearMap.orthogonal_ker, F.laplacian_adjoint,
    Submodule.topologicalClosure_eq_self]

/-- **Cellular Sheaf Hodge Decomposition**: `ZeroCochain Fv = H⁰(G; F) ⊕ range(L_F)`
orthogonally. -/
theorem isCompl_globalSections_range_laplacian (F : Sheaf G Fv Fe) :
    IsCompl F.globalSections
      (LinearMap.range (F.laplacian : ZeroCochain Fv →ₗ[ℝ] ZeroCochain Fv)) := by
  rw [F.range_laplacian_eq_orthogonal_globalSections]
  have : CompleteSpace ↥F.globalSections := FiniteDimensional.completeSpace ℝ _
  exact @Submodule.isCompl_orthogonal _ _ _ _ _ F.globalSections
    (Submodule.HasOrthogonalProjection.ofCompleteSpace _)

end HodgeTheorem
end Sheaf

/-! ### Non-Vacuity Witnesses -/

/-- The oriented path graph on `Fin 2` with a single edge `() : Unit` from `0` to `1`. -/
def twoVertexGraph : OrientedGraph (Fin 2) Unit where src _ := 0; tgt _ := 1

@[simp] theorem twoVertexGraph_src (e : Unit) : twoVertexGraph.src e = 0 := by rfl

@[simp] theorem twoVertexGraph_tgt (e : Unit) : twoVertexGraph.tgt e = 1 := by rfl

/-- `twoVertexGraph` is loopless. -/
theorem twoVertexGraph_isLoopless : twoVertexGraph.IsLoopless := by
  intro e; rw [twoVertexGraph_src, twoVertexGraph_tgt]; decide

/-- The constant cellular sheaf of real lines over `twoVertexGraph`. -/
def twoVertexConstantSheaf :
    Sheaf twoVertexGraph (fun _ : Fin 2 ↦ ℝ) (fun _ : Unit ↦ ℝ) :=
  constantSheaf twoVertexGraph ℝ

@[simp] theorem twoVertexConstantSheaf_srcMap (e : Unit) :
    twoVertexConstantSheaf.srcMap e = LinearMap.id := by rfl

@[simp] theorem twoVertexConstantSheaf_tgtMap (e : Unit) :
    twoVertexConstantSheaf.tgtMap e = LinearMap.id := by rfl

/-- Global sections of `twoVertexConstantSheaf` are precisely the constant vertex assignments. -/
theorem mem_globalSections_twoVertexConstantSheaf_iff (x : ZeroCochain (fun _ : Fin 2 ↦ ℝ)) :
    x ∈ twoVertexConstantSheaf.globalSections ↔ x 0 = x 1 := by
  rw [Sheaf.mem_globalSections_iff_forall]
  exact ⟨fun h ↦ by simpa using (h ()).symm, fun h e ↦ by cases e; simpa using h.symm⟩

/-- Non-vacuity of `twoVertexConstantSheaf`: there exist a nonzero global section and a cochain of
strictly positive discord. -/
theorem exists_globalSection_and_pos_discord_twoVertex :
    ∃ x y : ZeroCochain (fun _ : Fin 2 ↦ ℝ),
      x ∈ twoVertexConstantSheaf.globalSections ∧ x ≠ 0 ∧ 0 < twoVertexConstantSheaf.discord y := by
  let x : ZeroCochain (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let y : ZeroCochain (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [mem_globalSections_twoVertexConstantSheaf_iff]
  · intro hx; have h0 := congrArg (fun f ↦ f 0) hx; simp [x] at h0
  · rw [Sheaf.discord_eq_sum]
    have hy : (twoVertexConstantSheaf.coboundary y) () = 1 := by simp [y]
    simp [hy]

/-- Explicit local Laplacian values on `twoVertexConstantSheaf` for `(0, 1)`. -/
theorem laplacian_twoVertexConstantSheaf_witness :
    let y : ZeroCochain (fun _ : Fin 2 ↦ ℝ) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
    (twoVertexConstantSheaf.laplacian y) 0 = -1 ∧
      (twoVertexConstantSheaf.laplacian y) 1 = 1 := by
  intro y
  have hy : (twoVertexConstantSheaf.coboundary y) () = 1 := by simp [y]
  have hid : (LinearMap.id (R := ℝ) (M := ℝ)).toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ ℝ := by
    ext; refine ext_inner_left ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  constructor
  · rw [twoVertexConstantSheaf.laplacian_apply, Fintype.sum_unique, hy]
    have hs : twoVertexConstantSheaf.srcIncMap 0 () =
        (LinearMap.id (R := ℝ) (M := ℝ)).toContinuousLinearMap := by
      rw [← twoVertexGraph_src (), Sheaf.srcIncMap_src, twoVertexConstantSheaf_srcMap]
    simp [hs, hid]
  · rw [twoVertexConstantSheaf.laplacian_apply, Fintype.sum_unique, hy]
    have ht : twoVertexConstantSheaf.tgtIncMap 1 () =
        (LinearMap.id (R := ℝ) (M := ℝ)).toContinuousLinearMap := by
      rw [← twoVertexGraph_tgt (), Sheaf.tgtIncMap_tgt, twoVertexConstantSheaf_tgtMap]
    simp [ht, hid]

end CellularSheaf
