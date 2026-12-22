/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Submodule.Relation
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Hilbert-Space Linear Relations, Operator-Wise Sums, Closability, and Singularity

This module develops the algebraic, Hilbert-space adjoint, closure, closability, and singularity
theory of linear relations `T : Submodule 𝕜 (E × F)`.

It reuses relational composition `Submodule.relComp` from `TauCeti.LinearAlgebra.Submodule.Relation`
and the converse/projection/slice operations `Submodule.relInv`, `Submodule.relDom`,
`Submodule.relRange` (`ran T`), `Submodule.relKer`, and `Submodule.relIndet` (multivalued part
`mul T`) from `PaperLib.LinearAlgebra.Submodule.Relation`, together with Mathlib's
`Submodule.adjoint`, `TauCeti`'s `Submodule.adjoint_adjoint`, and
`Submodule.adjoint_topologicalClosure` from
`PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint`.

## Main declarations

* `Submodule.relZeroIndet`, `Submodule.relAdd`, `Submodule.lmCompRel`, `Submodule.relCompLm`,
  `Submodule.ofOperatorPair`: pure-multivalued relation `{0} × M`, operator-wise sum, left/right
  compositions with linear maps, and the relation `L(Φ, Ψ)` induced by an operator pair.
* `Submodule.IsStrictRelSum`: strictness (`T₁.relIndet ⊓ T₂.relIndet = ⊥`) and unique
  decomposition characterization.
* `Submodule.eq_sup_relZeroIndet_of_le_of_relDom_eq`,
  `Submodule.eq_of_le_of_relDom_eq_of_relIndet_eq`, `Submodule.rel_eq_relAdd_tfae`,
  `Submodule.rel_eq_relAdd_iff_relIndet`, `Submodule.rel_eq_relAdd_iff_relIndet_le`: Arens
  inclusion criteria for linear relations and operator-wise sums.
* `Submodule.isClosed_adjoint`, `Submodule.isClosed_relKer_adjoint`,
  `Submodule.isClosed_relIndet_adjoint`, `Submodule.isClosed_relIndet_topologicalClosure`,
  `Submodule.instHasOrthogonalProjectionRelIndetTopologicalClosure`,
  `Submodule.adjoint_adjoint_eq_topologicalClosure_linear_relation`, `Submodule.relInv_adjoint`,
  `Submodule.relKer_adjoint`, `Submodule.relIndet_adjoint`,
  `Submodule.relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint`,
  `Submodule.topologicalClosure_relDom_adjoint_eq_orthogonal_relIndet`,
  `Submodule.topologicalClosure_relRange_eq_orthogonal_relKer_adjoint`,
  `Submodule.adjoint_clmCompRel`, `Submodule.lmCompRel_topologicalClosure_le`,
  `Submodule.relIndet_lmCompRel_topologicalClosure_le`,
  `Submodule.mem_adjoint_ofOperatorPair`: Hilbert-space adjoint, closedness, orthogonal
  identities, bounded composition laws, and operator-pair adjoint formulas.
* `Submodule.IsRelClosable`, `Submodule.IsRelSingular`: closability (`T**` single-valued,
  equivalently `T*.relDom` dense, sequential double-convergence criterion for `L(Φ, Ψ)`) and
  singularity (`T** = T**.relDom × T**.relRange`, equivalently `T*.relDom ≤ T*.relKer`,
  `T.adjoint.IsRelSingular`, sequential criterion, and `ran Φ† ⊓ ran Ψ† = ⊥` for `L(Φ, Ψ)`).
* `Submodule.exists_isStrictRelSum_int`, `Submodule.exists_not_isStrictRelSum_int`,
  `Submodule.exists_isRelClosable_not_isRelSingular_real`,
  `Submodule.exists_isRelSingular_not_isRelClosable_real`: concrete `[Nontrivial]` witnesses.

## References

* J. Behrndt, S. Hassi, and H. de Snoo, *Boundary Value Problems, Weyl Functions, and
  Differential Operators*, Birkhäuser (2020), Chapter 1.
* S. Hassi, Z. Sebestyén, and H. S. V. de Snoo, *Lebesgue type decompositions for linear
  relations and Ando's uniqueness criterion*, Acta Sci. Math. (Szeged) 84 (2018), 465–507.
* Seppo Hassi, Henk de Snoo, *Complementation and Lebesgue type decompositions of linear
  operators and relations*, arXiv:2308.09408 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Submodule

/-! ### Algebraic operations, strict sums, and Arens inclusion lemmas -/

section SemiringAlgebra

variable {𝕜 D E F G : Type*} [Semiring 𝕜]
  [AddCommMonoid D] [Module 𝕜 D]
  [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]
  [AddCommMonoid G] [Module 𝕜 G]

/-- Relational composition `L.relComp K` is monotone in both arguments. -/
@[gcongr]
theorem relComp_mono {L₁ L₂ : Submodule 𝕜 (E × F)} {K₁ K₂ : Submodule 𝕜 (F × G)}
    (hL : L₁ ≤ L₂) (hK : K₁ ≤ K₂) : L₁.relComp K₁ ≤ L₂.relComp K₂ := by
  rintro ⟨x, z⟩ h
  obtain ⟨y, hy₁, hy₂⟩ := mem_relComp.mp h
  exact mem_relComp.mpr ⟨y, hL hy₁, hK hy₂⟩

/-- The domain of a composite relation `L.relComp K` is contained in `L.relDom`. -/
theorem relDom_relComp_le (L : Submodule 𝕜 (E × F)) (K : Submodule 𝕜 (F × G)) :
    (L.relComp K).relDom ≤ L.relDom := by
  intro x hx
  obtain ⟨z, hz⟩ := mem_relDom.mp hx
  obtain ⟨y, hxy, -⟩ := mem_relComp.mp hz
  exact mem_relDom.mpr ⟨y, hxy⟩

/-- The range of a composite relation `L.relComp K` is contained in `K.relRange`. -/
theorem relRange_relComp_le (L : Submodule 𝕜 (E × F)) (K : Submodule 𝕜 (F × G)) :
    (L.relComp K).relRange ≤ K.relRange := by
  intro z hz
  obtain ⟨x, hx⟩ := mem_relRange.mp hz
  obtain ⟨y, -, hyz⟩ := mem_relComp.mp hx
  exact mem_relRange.mpr ⟨y, hyz⟩

/-- The purely multivalued linear relation `{0} × M` in `E × F`. -/
def relZeroIndet (M : Submodule 𝕜 F) : Submodule 𝕜 (E × F) :=
  (⊥ : Submodule 𝕜 E).prod M

/-- Definitional expansion of `Submodule.relZeroIndet`. -/
theorem relZeroIndet_def (M : Submodule 𝕜 F) :
    (relZeroIndet (E := E) M) = (⊥ : Submodule 𝕜 E).prod M := rfl

@[simp, grind =]
theorem mem_relZeroIndet (M : Submodule 𝕜 F) (p : E × F) :
    p ∈ (relZeroIndet (E := E) M) ↔ p.1 = 0 ∧ p.2 ∈ M := by
  simp only [relZeroIndet, mem_prod, mem_bot]

@[simp]
theorem relDom_relZeroIndet (M : Submodule 𝕜 F) :
    (relZeroIndet (E := E) M).relDom = ⊥ := by
  ext x
  simp only [mem_relDom, mem_relZeroIndet, mem_bot]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨0, h, M.zero_mem⟩⟩

@[simp]
theorem relRange_relZeroIndet (M : Submodule 𝕜 F) :
    (relZeroIndet (E := E) M).relRange = M := by
  ext y
  simp

@[simp]
theorem relKer_relZeroIndet (M : Submodule 𝕜 F) :
    (relZeroIndet (E := E) M).relKer = ⊥ := by
  ext x
  simp

@[simp]
theorem relIndet_relZeroIndet (M : Submodule 𝕜 F) :
    (relZeroIndet (E := E) M).relIndet = M := by
  ext y
  simp

@[gcongr]
theorem relZeroIndet_mono {M₁ M₂ : Submodule 𝕜 F} (h : M₁ ≤ M₂) :
    (relZeroIndet (E := E) M₁) ≤ relZeroIndet M₂ :=
  prod_mono le_rfl h

@[simp]
theorem relZeroIndet_bot : (relZeroIndet (E := E) (⊥ : Submodule 𝕜 F)) = ⊥ :=
  prod_bot

/-- If `M ≤ T.relIndet`, then `{0} × M ≤ T`. -/
theorem relZeroIndet_le_of_relIndet_le {T : Submodule 𝕜 (E × F)} {M : Submodule 𝕜 F}
    (h : M ≤ T.relIndet) : relZeroIndet M ≤ T := by
  rintro ⟨x, y⟩ hp
  obtain ⟨rfl, hy⟩ := (mem_relZeroIndet M (x, y)).mp hp
  exact mem_relIndet.mp (h hy)

/-- The operator-wise sum `T₁.relAdd T₂ = {(x, y₁ + y₂) | (x, y₁) ∈ T₁ ∧ (x, y₂) ∈ T₂}` of two
linear relations `T₁, T₂ : Submodule 𝕜 (E × F)`. -/
def relAdd (T₁ T₂ : Submodule 𝕜 (E × F)) : Submodule 𝕜 (E × F) where
  carrier := {p : E × F | ∃ g₁ g₂ : F, (p.1, g₁) ∈ T₁ ∧ (p.1, g₂) ∈ T₂ ∧ g₁ + g₂ = p.2}
  zero_mem' := ⟨0, 0, T₁.zero_mem, T₂.zero_mem, add_zero 0⟩
  add_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨g₁, g₂, h₁, h₂, rfl⟩ ⟨g₁', g₂', h₁', h₂', rfl⟩
    exact ⟨g₁ + g₁', g₂ + g₂', T₁.add_mem h₁ h₁', T₂.add_mem h₂ h₂', add_add_add_comm _ _ _ _⟩
  smul_mem' := by
    rintro c ⟨x, y⟩ ⟨g₁, g₂, h₁, h₂, rfl⟩
    exact ⟨c • g₁, c • g₂, T₁.smul_mem c h₁, T₂.smul_mem c h₂, (smul_add c g₁ g₂).symm⟩

/-- Definitional carrier description of `Submodule.relAdd`. -/
theorem relAdd_def (T₁ T₂ : Submodule 𝕜 (E × F)) :
    (T₁.relAdd T₂ : Set (E × F)) =
      {p : E × F | ∃ g₁ g₂ : F, (p.1, g₁) ∈ T₁ ∧ (p.1, g₂) ∈ T₂ ∧ g₁ + g₂ = p.2} := rfl

@[simp, grind =]
theorem mem_relAdd {T₁ T₂ : Submodule 𝕜 (E × F)} {p : E × F} :
    p ∈ T₁.relAdd T₂ ↔ ∃ g₁ g₂ : F, (p.1, g₁) ∈ T₁ ∧ (p.1, g₂) ∈ T₂ ∧ g₁ + g₂ = p.2 := Iff.rfl

theorem mk_add_mem_relAdd {T₁ T₂ : Submodule 𝕜 (E × F)} {x : E} {y₁ y₂ : F}
    (h₁ : (x, y₁) ∈ T₁) (h₂ : (x, y₂) ∈ T₂) : (x, y₁ + y₂) ∈ T₁.relAdd T₂ :=
  ⟨y₁, y₂, h₁, h₂, rfl⟩

theorem relAdd_comm (T₁ T₂ : Submodule 𝕜 (E × F)) : T₁.relAdd T₂ = T₂.relAdd T₁ := by
  ext ⟨x, y⟩
  simp only [mem_relAdd]
  exact ⟨fun ⟨g₁, g₂, h₁, h₂, h⟩ ↦ ⟨g₂, g₁, h₂, h₁, add_comm g₁ g₂ ▸ h⟩,
    fun ⟨g₁, g₂, h₁, h₂, h⟩ ↦ ⟨g₂, g₁, h₂, h₁, add_comm g₁ g₂ ▸ h⟩⟩

theorem relAdd_assoc (T₁ T₂ T₃ : Submodule 𝕜 (E × F)) :
    (T₁.relAdd T₂).relAdd T₃ = T₁.relAdd (T₂.relAdd T₃) := by
  ext ⟨x, y⟩
  simp only [mem_relAdd]
  constructor
  · rintro ⟨g₁₂, g₃, h₁₂, h₃, rfl⟩
    obtain ⟨g₁, g₂, h₁, h₂, rfl⟩ := h₁₂
    exact ⟨g₁, g₂ + g₃, h₁, ⟨g₂, g₃, h₂, h₃, rfl⟩, (add_assoc _ _ _).symm⟩
  · rintro ⟨g₁, g₂₃, h₁, h₂₃, rfl⟩
    obtain ⟨g₂, g₃, h₂, h₃, rfl⟩ := h₂₃
    exact ⟨g₁ + g₂, g₃, ⟨g₁, g₂, h₁, h₂, rfl⟩, h₃, add_assoc _ _ _⟩

@[gcongr]
theorem relAdd_mono {T₁ T₁' T₂ T₂' : Submodule 𝕜 (E × F)} (h₁ : T₁ ≤ T₁') (h₂ : T₂ ≤ T₂') :
    T₁.relAdd T₂ ≤ T₁'.relAdd T₂' := by
  rintro ⟨x, y⟩ ⟨g₁, g₂, hg₁, hg₂, rfl⟩
  exact ⟨g₁, g₂, h₁ hg₁, h₂ hg₂, rfl⟩

@[simp]
theorem relDom_relAdd (T₁ T₂ : Submodule 𝕜 (E × F)) :
    (T₁.relAdd T₂).relDom = T₁.relDom ⊓ T₂.relDom := by
  ext x
  simp only [mem_relDom, mem_inf, mem_relAdd]
  exact ⟨fun ⟨_, g₁, g₂, h₁, h₂, _⟩ ↦ ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩,
    fun ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩ ↦ ⟨g₁ + g₂, g₁, g₂, h₁, h₂, rfl⟩⟩

theorem relRange_relAdd_le (T₁ T₂ : Submodule 𝕜 (E × F)) :
    (T₁.relAdd T₂).relRange ≤ T₁.relRange ⊔ T₂.relRange := by
  rintro y hy
  obtain ⟨x, g₁, g₂, h₁, h₂, rfl⟩ := mem_relRange.mp hy
  exact mem_sup.mpr ⟨g₁, mem_relRange.mpr ⟨x, h₁⟩, g₂, mem_relRange.mpr ⟨x, h₂⟩, rfl⟩

@[simp]
theorem relIndet_relAdd (T₁ T₂ : Submodule 𝕜 (E × F)) :
    (T₁.relAdd T₂).relIndet = T₁.relIndet ⊔ T₂.relIndet := by
  ext y
  simp only [mem_relIndet, mem_relAdd, mem_sup]
  exact ⟨fun ⟨g₁, g₂, h₁, h₂, h⟩ ↦ ⟨g₁, h₁, g₂, h₂, h⟩,
    fun ⟨g₁, h₁, g₂, h₂, h⟩ ↦ ⟨g₁, g₂, h₁, h₂, h⟩⟩

@[simp]
theorem relAdd_bot_left (T : Submodule 𝕜 (E × F)) :
    (⊥ : Submodule 𝕜 (E × F)).relAdd T = relZeroIndet T.relIndet := by
  ext ⟨x, y⟩
  simp only [mem_relAdd, mem_bot, Prod.mk_eq_zero, mem_relZeroIndet, mem_relIndet]
  constructor
  · rintro ⟨g₁, g₂, ⟨rfl, rfl⟩, h₂, rfl⟩
    exact ⟨rfl, by simpa using h₂⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨0, y, ⟨rfl, rfl⟩, hy, zero_add y⟩

@[simp]
theorem relAdd_bot_right (T : Submodule 𝕜 (E × F)) :
    T.relAdd (⊥ : Submodule 𝕜 (E × F)) = relZeroIndet T.relIndet := by
  rw [relAdd_comm, relAdd_bot_left]

@[simp]
theorem graph_add_eq_relAdd (f g : E →ₗ[𝕜] F) :
    f.graph.relAdd g.graph = (f + g).graph := by
  ext ⟨x, y⟩
  simp only [mem_relAdd, LinearMap.mem_graph_iff, LinearMap.add_apply]
  exact ⟨fun ⟨g₁, g₂, h₁, h₂, h⟩ ↦ by rw [← h, h₁, h₂],
    fun h ↦ ⟨f x, g x, rfl, rfl, h.symm⟩⟩

/-- Postcomposition `R T = {(x, R y) | (x, y) ∈ T}` of a linear relation `T : Submodule 𝕜 (E × F)`
with a linear map `R : F →ₗ[𝕜] G`. -/
def lmCompRel (T : Submodule 𝕜 (E × F)) (R : F →ₗ[𝕜] G) : Submodule 𝕜 (E × G) :=
  T.map ((LinearMap.id : E →ₗ[𝕜] E).prodMap R)

/-- Definitional expansion of `Submodule.lmCompRel`. -/
theorem lmCompRel_def (T : Submodule 𝕜 (E × F)) (R : F →ₗ[𝕜] G) :
    T.lmCompRel R = T.map ((LinearMap.id : E →ₗ[𝕜] E).prodMap R) := rfl

@[simp, grind =]
theorem mem_lmCompRel {T : Submodule 𝕜 (E × F)} {R : F →ₗ[𝕜] G} {p : E × G} :
    p ∈ T.lmCompRel R ↔ ∃ y : F, (p.1, y) ∈ T ∧ R y = p.2 := by
  rcases p with ⟨x, z⟩
  simp only [lmCompRel, mem_map, LinearMap.prodMap_apply, LinearMap.id_apply, Prod.exists,
    Prod.ext_iff]
  exact ⟨fun ⟨a, b, hab, hax, hbz⟩ ↦ ⟨b, hax ▸ hab, hbz⟩,
    fun ⟨y, hy, hyz⟩ ↦ ⟨x, y, hy, rfl, hyz⟩⟩

theorem apply_mem_lmCompRel {T : Submodule 𝕜 (E × F)} (R : F →ₗ[𝕜] G) {x : E} {y : F}
    (h : (x, y) ∈ T) : (x, R y) ∈ T.lmCompRel R :=
  mem_lmCompRel.mpr ⟨y, h, rfl⟩

/-- `T.lmCompRel R` agrees with relational composition `T.relComp R.graph`. -/
theorem lmCompRel_eq_relComp (T : Submodule 𝕜 (E × F)) (R : F →ₗ[𝕜] G) :
    T.lmCompRel R = T.relComp R.graph := by
  ext ⟨x, z⟩
  simp only [mem_lmCompRel, mem_relComp, LinearMap.mem_graph_iff, eq_comm]

@[gcongr]
theorem lmCompRel_mono {T₁ T₂ : Submodule 𝕜 (E × F)} (h : T₁ ≤ T₂) (R : F →ₗ[𝕜] G) :
    T₁.lmCompRel R ≤ T₂.lmCompRel R :=
  map_mono h

@[simp]
theorem relDom_lmCompRel (T : Submodule 𝕜 (E × F)) (R : F →ₗ[𝕜] G) :
    (T.lmCompRel R).relDom = T.relDom := by
  ext x
  simp only [mem_relDom, mem_lmCompRel]
  exact ⟨fun ⟨_, y, hy, _⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨R y, y, hy, rfl⟩⟩

@[simp]
theorem relRange_lmCompRel (T : Submodule 𝕜 (E × F)) (R : F →ₗ[𝕜] G) :
    (T.lmCompRel R).relRange = T.relRange.map R := by
  ext z
  simp only [mem_relRange, mem_lmCompRel, mem_map]
  exact ⟨fun ⟨x, y, hxy, hyz⟩ ↦ ⟨y, ⟨x, hxy⟩, hyz⟩, fun ⟨y, ⟨x, hxy⟩, hyz⟩ ↦ ⟨x, y, hxy, hyz⟩⟩

@[simp]
theorem relIndet_lmCompRel (T : Submodule 𝕜 (E × F)) (R : F →ₗ[𝕜] G) :
    (T.lmCompRel R).relIndet = T.relIndet.map R := by
  ext z
  simp only [mem_relIndet, mem_lmCompRel, mem_map]

theorem relKer_le_relKer_lmCompRel (T : Submodule 𝕜 (E × F)) (R : F →ₗ[𝕜] G) :
    T.relKer ≤ (T.lmCompRel R).relKer :=
  fun _ hx ↦ mem_relKer.mpr (mem_lmCompRel.mpr ⟨0, mem_relKer.mp hx, R.map_zero⟩)

theorem relKer_lmCompRel_of_ker_eq_bot (T : Submodule 𝕜 (E × F)) {R : F →ₗ[𝕜] G}
    (hR : LinearMap.ker R = ⊥) : (T.lmCompRel R).relKer = T.relKer := by
  refine le_antisymm (fun x hx ↦ ?_) (relKer_le_relKer_lmCompRel T R)
  obtain ⟨y, hxy, hy0⟩ := mem_lmCompRel.mp (mem_relKer.mp hx)
  have hy : y = 0 := (mem_bot 𝕜).mp (hR ▸ LinearMap.mem_ker.mpr hy0)
  exact mem_relKer.mpr (hy ▸ hxy)

@[simp]
theorem lmCompRel_id (T : Submodule 𝕜 (E × F)) :
    T.lmCompRel (LinearMap.id : F →ₗ[𝕜] F) = T := by
  ext ⟨x, y⟩
  simp

theorem lmCompRel_comp (T : Submodule 𝕜 (E × F)) (R₁ : F →ₗ[𝕜] G) (R₂ : G →ₗ[𝕜] D) :
    (T.lmCompRel R₁).lmCompRel R₂ = T.lmCompRel (R₂.comp R₁) := by
  ext ⟨x, w⟩
  simp only [mem_lmCompRel, LinearMap.comp_apply]
  exact ⟨fun ⟨z, ⟨y, hy, hyz⟩, hzw⟩ ↦ ⟨y, hy, hyz ▸ hzw⟩,
    fun ⟨y, hy, hwy⟩ ↦ ⟨R₁ y, ⟨y, hy, rfl⟩, hwy⟩⟩

/-- Precomposition `T L = {(d, y) | (L d, y) ∈ T}` of a linear relation `T : Submodule 𝕜 (E × F)`
with a linear map `L : D →ₗ[𝕜] E`. -/
def relCompLm (T : Submodule 𝕜 (E × F)) (L : D →ₗ[𝕜] E) : Submodule 𝕜 (D × F) :=
  T.comap (L.prodMap (LinearMap.id : F →ₗ[𝕜] F))

/-- Definitional expansion of `Submodule.relCompLm`. -/
theorem relCompLm_def (T : Submodule 𝕜 (E × F)) (L : D →ₗ[𝕜] E) :
    T.relCompLm L = T.comap (L.prodMap (LinearMap.id : F →ₗ[𝕜] F)) := rfl

@[simp, grind =]
theorem mem_relCompLm {T : Submodule 𝕜 (E × F)} {L : D →ₗ[𝕜] E} {p : D × F} :
    p ∈ T.relCompLm L ↔ (L p.1, p.2) ∈ T := Iff.rfl

/-- `T.relCompLm L` agrees with relational composition `L.graph.relComp T`. -/
theorem relCompLm_eq_relComp (T : Submodule 𝕜 (E × F)) (L : D →ₗ[𝕜] E) :
    T.relCompLm L = L.graph.relComp T := by
  ext ⟨d, y⟩
  simp only [mem_relCompLm, mem_relComp, LinearMap.mem_graph_iff]
  exact ⟨fun h ↦ ⟨L d, rfl, h⟩, fun ⟨_, hx, hxy⟩ ↦ hx ▸ hxy⟩

@[gcongr]
theorem relCompLm_mono {T₁ T₂ : Submodule 𝕜 (E × F)} (h : T₁ ≤ T₂) (L : D →ₗ[𝕜] E) :
    T₁.relCompLm L ≤ T₂.relCompLm L :=
  comap_mono h

@[simp]
theorem relDom_relCompLm (T : Submodule 𝕜 (E × F)) (L : D →ₗ[𝕜] E) :
    (T.relCompLm L).relDom = T.relDom.comap L := by
  ext d
  simp only [mem_relDom, mem_relCompLm, mem_comap]

theorem relRange_relCompLm_le (T : Submodule 𝕜 (E × F)) (L : D →ₗ[𝕜] E) :
    (T.relCompLm L).relRange ≤ T.relRange := by
  rintro y hy
  obtain ⟨d, hd⟩ := mem_relRange.mp hy
  exact mem_relRange.mpr ⟨L d, hd⟩

@[simp]
theorem relKer_relCompLm (T : Submodule 𝕜 (E × F)) (L : D →ₗ[𝕜] E) :
    (T.relCompLm L).relKer = T.relKer.comap L := by
  ext d
  simp only [mem_relKer, mem_relCompLm, mem_comap]

@[simp]
theorem relIndet_relCompLm (T : Submodule 𝕜 (E × F)) (L : D →ₗ[𝕜] E) :
    (T.relCompLm L).relIndet = T.relIndet := by
  ext y
  simp only [mem_relIndet, mem_relCompLm, L.map_zero]

@[simp]
theorem relCompLm_id (T : Submodule 𝕜 (E × F)) :
    T.relCompLm (LinearMap.id : E →ₗ[𝕜] E) = T := by
  ext ⟨x, y⟩
  simp

theorem relCompLm_comp (T : Submodule 𝕜 (E × F)) (L₁ : D →ₗ[𝕜] E) (L₂ : G →ₗ[𝕜] D) :
    (T.relCompLm L₁).relCompLm L₂ = T.relCompLm (L₁.comp L₂) := by
  ext ⟨g, y⟩
  simp only [mem_relCompLm, LinearMap.comp_apply]

/-- The operator-range linear relation `L(Φ, Ψ) = {(Φ η, Ψ η) | η ∈ D}` induced by linear maps
`Φ : D →ₗ[𝕜] E` and `Ψ : D →ₗ[𝕜] F`. -/
def ofOperatorPair (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) : Submodule 𝕜 (E × F) :=
  (⊤ : Submodule 𝕜 D).map (Φ.prod Ψ)

/-- Definitional expansion of `Submodule.ofOperatorPair`. -/
theorem ofOperatorPair_def (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    ofOperatorPair Φ Ψ = (⊤ : Submodule 𝕜 D).map (Φ.prod Ψ) := rfl

theorem ofOperatorPair_eq_range (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    ofOperatorPair Φ Ψ = LinearMap.range (Φ.prod Ψ) := by
  rw [ofOperatorPair, LinearMap.range_eq_map]

@[simp, grind =]
theorem mem_ofOperatorPair {Φ : D →ₗ[𝕜] E} {Ψ : D →ₗ[𝕜] F} {p : E × F} :
    p ∈ ofOperatorPair Φ Ψ ↔ ∃ η : D, Φ η = p.1 ∧ Ψ η = p.2 := by
  rw [ofOperatorPair]
  simp only [mem_map, mem_top, true_and, Prod.ext_iff]
  rfl

theorem pair_mem_ofOperatorPair (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) (η : D) :
    (Φ η, Ψ η) ∈ ofOperatorPair Φ Ψ :=
  mem_ofOperatorPair.mpr ⟨η, rfl, rfl⟩

@[simp]
theorem relDom_ofOperatorPair (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    (ofOperatorPair Φ Ψ).relDom = LinearMap.range Φ := by
  ext x
  simp only [mem_relDom, mem_ofOperatorPair, LinearMap.mem_range]
  exact ⟨fun ⟨_, η, h1, _⟩ ↦ ⟨η, h1⟩, fun ⟨η, h1⟩ ↦ ⟨Ψ η, η, h1, rfl⟩⟩

@[simp]
theorem relRange_ofOperatorPair (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    (ofOperatorPair Φ Ψ).relRange = LinearMap.range Ψ := by
  ext y
  simp only [mem_relRange, mem_ofOperatorPair, LinearMap.mem_range]
  exact ⟨fun ⟨_, η, _, h2⟩ ↦ ⟨η, h2⟩, fun ⟨η, h2⟩ ↦ ⟨Φ η, η, rfl, h2⟩⟩

theorem relKer_ofOperatorPair (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    (ofOperatorPair Φ Ψ).relKer = (LinearMap.ker Ψ).map Φ := by
  ext x
  simp only [mem_relKer, mem_ofOperatorPair, mem_map, LinearMap.mem_ker]
  exact ⟨fun ⟨η, h1, h2⟩ ↦ ⟨η, h2, h1⟩, fun ⟨η, h2, h1⟩ ↦ ⟨η, h1, h2⟩⟩

theorem relIndet_ofOperatorPair (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    (ofOperatorPair Φ Ψ).relIndet = (LinearMap.ker Φ).map Ψ := by
  ext y
  simp only [mem_relIndet, mem_ofOperatorPair, mem_map, LinearMap.mem_ker]

@[simp]
theorem relInv_ofOperatorPair (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    (ofOperatorPair Φ Ψ).relInv = ofOperatorPair Ψ Φ := by
  ext ⟨y, x⟩
  simp only [mem_relInv, mem_ofOperatorPair, and_comm]

@[simp]
theorem lmCompRel_ofOperatorPair (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) (R : F →ₗ[𝕜] G) :
    (ofOperatorPair Φ Ψ).lmCompRel R = ofOperatorPair Φ (R.comp Ψ) := by
  ext ⟨x, z⟩
  simp only [mem_lmCompRel, mem_ofOperatorPair, LinearMap.comp_apply]
  exact ⟨fun ⟨y, ⟨η, h1, h2⟩, h3⟩ ↦ ⟨η, h1, h2 ▸ h3⟩,
    fun ⟨η, h1, h3⟩ ↦ ⟨Ψ η, ⟨η, h1, rfl⟩, h3⟩⟩

theorem ofOperatorPair_id_left (f : E →ₗ[𝕜] F) :
    ofOperatorPair (LinearMap.id : E →ₗ[𝕜] E) f = f.graph := by
  ext ⟨x, y⟩
  simp only [mem_ofOperatorPair, LinearMap.id_apply, LinearMap.mem_graph_iff]
  exact ⟨fun ⟨η, h1, h2⟩ ↦ h1 ▸ h2.symm, fun h ↦ ⟨x, rfl, h.symm⟩⟩

/-- The operator-wise sum `T₁.relAdd T₂` is *strict* when `T₁.relIndet ⊓ T₂.relIndet = ⊥`. -/
def IsStrictRelSum (T₁ T₂ : Submodule 𝕜 (E × F)) : Prop :=
  T₁.relIndet ⊓ T₂.relIndet = ⊥

/-- Definitional expansion of `Submodule.IsStrictRelSum`. -/
theorem isStrictRelSum_def (T₁ T₂ : Submodule 𝕜 (E × F)) :
    IsStrictRelSum T₁ T₂ = (T₁.relIndet ⊓ T₂.relIndet = ⊥) := rfl

@[simp, grind =]
theorem isStrictRelSum_iff (T₁ T₂ : Submodule 𝕜 (E × F)) :
    IsStrictRelSum T₁ T₂ ↔ T₁.relIndet ⊓ T₂.relIndet = ⊥ := Iff.rfl

theorem IsStrictRelSum.symm {T₁ T₂ : Submodule 𝕜 (E × F)} (h : IsStrictRelSum T₁ T₂) :
    IsStrictRelSum T₂ T₁ := by
  rwa [isStrictRelSum_iff, inf_comm]

theorem isStrictRelSum_comm (T₁ T₂ : Submodule 𝕜 (E × F)) :
    IsStrictRelSum T₁ T₂ ↔ IsStrictRelSum T₂ T₁ :=
  ⟨IsStrictRelSum.symm, IsStrictRelSum.symm⟩

theorem isStrictRelSum_of_relIndet_eq_bot_left {T₁ T₂ : Submodule 𝕜 (E × F)}
    (h : T₁.relIndet = ⊥) : IsStrictRelSum T₁ T₂ := by
  rw [isStrictRelSum_iff, h, bot_inf_eq]

theorem isStrictRelSum_of_relIndet_eq_bot_right {T₁ T₂ : Submodule 𝕜 (E × F)}
    (h : T₂.relIndet = ⊥) : IsStrictRelSum T₁ T₂ :=
  (isStrictRelSum_of_relIndet_eq_bot_left h).symm

theorem IsStrictRelSum.of_le {T₁ T₁' T₂ T₂' : Submodule 𝕜 (E × F)}
    (h : IsStrictRelSum T₁' T₂') (h₁ : T₁ ≤ T₁') (h₂ : T₂ ≤ T₂') :
    IsStrictRelSum T₁ T₂ := by
  rw [isStrictRelSum_iff, eq_bot_iff]
  exact (inf_le_inf (relIndet_mono h₁) (relIndet_mono h₂)).trans ((isStrictRelSum_iff _ _).mp h).le

end SemiringAlgebra

section RingAlgebra

variable {𝕜 E F : Type*} [Ring 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F]

/-- In a strict sum `IsStrictRelSum T₁ T₂`, decompositions in `T₁.relAdd T₂` are unique. -/
theorem IsStrictRelSum.unique_decomp {T₁ T₂ : Submodule 𝕜 (E × F)}
    (h : IsStrictRelSum T₁ T₂) {x : E} {g₁ g₁' g₂ g₂' : F}
    (h₁ : (x, g₁) ∈ T₁) (h₂ : (x, g₂) ∈ T₂)
    (h₁' : (x, g₁') ∈ T₁) (h₂' : (x, g₂') ∈ T₂)
    (hadd : g₁ + g₂ = g₁' + g₂') :
    g₁ = g₁' ∧ g₂ = g₂' := by
  have hsub₁ : ((0 : E), g₁ - g₁') ∈ T₁ := by
    simpa only [Prod.mk_sub_mk, sub_self] using T₁.sub_mem h₁ h₁'
  have hsub₂ : ((0 : E), g₂' - g₂) ∈ T₂ := by
    simpa only [Prod.mk_sub_mk, sub_self] using T₂.sub_mem h₂' h₂
  have heq : g₁ - g₁' = g₂' - g₂ :=
    sub_eq_sub_iff_add_eq_add.mpr (hadd.trans (add_comm g₁' g₂'))
  have hmem : g₁ - g₁' ∈ T₁.relIndet ⊓ T₂.relIndet :=
    ⟨mem_relIndet.mpr hsub₁, mem_relIndet.mpr (heq ▸ hsub₂)⟩
  rw [(isStrictRelSum_iff _ _).mp h, mem_bot] at hmem
  have hg₁ : g₁ = g₁' := sub_eq_zero.mp hmem
  exact ⟨hg₁, add_left_cancel (hg₁ ▸ hadd)⟩

/-- `IsStrictRelSum T₁ T₂` holds iff every element of `T₁.relAdd T₂` decomposes uniquely. -/
theorem isStrictRelSum_iff_existsUnique_decomp (T₁ T₂ : Submodule 𝕜 (E × F)) :
    IsStrictRelSum T₁ T₂ ↔
      ∀ p ∈ T₁.relAdd T₂, ∃! q : F × F, (p.1, q.1) ∈ T₁ ∧ (p.1, q.2) ∈ T₂ ∧ q.1 + q.2 = p.2 := by
  constructor
  · rintro h ⟨x, y⟩ hp
    obtain ⟨g₁, g₂, h₁, h₂, rfl⟩ := mem_relAdd.mp hp
    refine ⟨(g₁, g₂), ⟨h₁, h₂, rfl⟩, fun ⟨g₁', g₂'⟩ ⟨h₁', h₂', hadd⟩ ↦ ?_⟩
    obtain ⟨e₁, e₂⟩ := h.unique_decomp h₁' h₂' h₁ h₂ hadd
    exact Prod.ext e₁ e₂
  · intro huniq
    rw [isStrictRelSum_iff, eq_bot_iff]
    intro y ⟨hy₁, hy₂⟩
    obtain ⟨q, -, hq⟩ := huniq ((0 : E), y)
      (mem_relAdd.mpr ⟨y, 0, mem_relIndet.mp hy₁, T₂.zero_mem, add_zero y⟩)
    have hq1 : (y, (0 : F)) = q := hq (y, 0) ⟨mem_relIndet.mp hy₁, T₂.zero_mem, add_zero y⟩
    have hq2 : ((0 : F), y) = q := hq (0, y) ⟨T₁.zero_mem, mem_relIndet.mp hy₂, zero_add y⟩
    simpa using congrArg Prod.fst (hq1.trans hq2.symm)

/-- **Arens inclusion lemma:** `S ≤ T → S.relDom = T.relDom → T = S ⊔ relZeroIndet T.relIndet`. -/
theorem eq_sup_relZeroIndet_of_le_of_relDom_eq {S T : Submodule 𝕜 (E × F)}
    (hST : S ≤ T) (hdom : S.relDom = T.relDom) :
    T = S ⊔ relZeroIndet T.relIndet := by
  refine le_antisymm ?_ (sup_le hST (relZeroIndet_le_of_relIndet_le le_rfl))
  rintro ⟨x, y⟩ hxy
  obtain ⟨y', hxy'⟩ := mem_relDom.mp (hdom ▸ mem_relDom.mpr ⟨y, hxy⟩)
  have hdiff : ((0 : E), y - y') ∈ T := by
    simpa only [Prod.mk_sub_mk, sub_self] using T.sub_mem hxy (hST hxy')
  have hmul : ((0 : E), y - y') ∈ relZeroIndet T.relIndet :=
    (mem_relZeroIndet T.relIndet (0, y - y')).mpr ⟨rfl, mem_relIndet.mpr hdiff⟩
  have heq : (x, y) = (x, y') + ((0 : E), y - y') := by ext <;> simp
  exact heq ▸ mem_sup.mpr ⟨(x, y'), hxy', (0, y - y'), hmul, rfl⟩

/-- **Arens equality criterion:** `S ≤ T → S.relDom = T.relDom → S.relIndet = T.relIndet → S = T`.
-/
theorem eq_of_le_of_relDom_eq_of_relIndet_eq {S T : Submodule 𝕜 (E × F)}
    (hST : S ≤ T) (hdom : S.relDom = T.relDom) (hind : S.relIndet = T.relIndet) :
    S = T := by
  have hsup := eq_sup_relZeroIndet_of_le_of_relDom_eq hST hdom
  rw [← hind] at hsup
  rw [hsup, sup_eq_left.mpr (relZeroIndet_le_of_relIndet_le le_rfl)]

/-- Three-way equivalence for equality inside an operator-wise sum under equal domains. -/
theorem rel_eq_relAdd_tfae {T T₁ T₂ : Submodule 𝕜 (E × F)}
    (hsub : T ≤ T₁.relAdd T₂) (hdom₁ : T.relDom = T₁.relDom) (hdom₂ : T.relDom = T₂.relDom) :
    [T = T₁.relAdd T₂,
      T.relIndet = T₁.relIndet ⊔ T₂.relIndet,
      T₁.relIndet ≤ T.relIndet ∧ T₂.relIndet ≤ T.relIndet].TFAE := by
  have hdom : T.relDom = (T₁.relAdd T₂).relDom := by
    rw [relDom_relAdd, ← hdom₁, ← hdom₂, inf_idem]
  tfae_have 1 → 2 := fun h ↦ by rw [h, relIndet_relAdd]
  tfae_have 2 → 3 := fun h ↦ ⟨le_sup_left.trans_eq h.symm, le_sup_right.trans_eq h.symm⟩
  tfae_have 3 → 1 := fun ⟨h₁, h₂⟩ ↦ by
    have hind : T.relIndet = (T₁.relAdd T₂).relIndet :=
      le_antisymm (relIndet_mono hsub) (by rw [relIndet_relAdd]; exact sup_le h₁ h₂)
    exact eq_of_le_of_relDom_eq_of_relIndet_eq hsub hdom hind
  tfae_finish

/-- Equality inside an operator-wise sum under equal domains holds iff indeterminacies match. -/
theorem rel_eq_relAdd_iff_relIndet {T T₁ T₂ : Submodule 𝕜 (E × F)}
    (hsub : T ≤ T₁.relAdd T₂) (hdom₁ : T.relDom = T₁.relDom) (hdom₂ : T.relDom = T₂.relDom) :
    T = T₁.relAdd T₂ ↔ T.relIndet = T₁.relIndet ⊔ T₂.relIndet :=
  (rel_eq_relAdd_tfae hsub hdom₁ hdom₂).out 1 2

/-- Equality inside an operator-wise sum under equal domains holds iff both indeterminacies lie in
`T.relIndet`. -/
theorem rel_eq_relAdd_iff_relIndet_le {T T₁ T₂ : Submodule 𝕜 (E × F)}
    (hsub : T ≤ T₁.relAdd T₂) (hdom₁ : T.relDom = T₁.relDom) (hdom₂ : T.relDom = T₂.relDom) :
    T = T₁.relAdd T₂ ↔ T₁.relIndet ≤ T.relIndet ∧ T₂.relIndet ≤ T.relIndet :=
  (rel_eq_relAdd_tfae hsub hdom₁ hdom₂).out 1 3

end RingAlgebra

/-! ### Topological closure, Hilbert-space adjoint, and orthogonal identities -/

section TopologicalSlices

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- The kernel slice `T.relKer` of a closed linear relation is closed. -/
theorem isClosed_relKer_of_isClosed {T : Submodule 𝕜 (E × F)} (hT : IsClosed (T : Set (E × F))) :
    IsClosed (T.relKer : Set E) := by
  have hpre : (T.relKer : Set E) = (fun x : E ↦ (x, (0 : F))) ⁻¹' (T : Set (E × F)) := by
    ext x; exact mem_relKer
  exact hpre ▸ hT.preimage (continuous_id.prodMk continuous_const)

/-- The indeterminacy slice `T.relIndet` of a closed linear relation is closed. -/
theorem isClosed_relIndet_of_isClosed {T : Submodule 𝕜 (E × F)} (hT : IsClosed (T : Set (E × F))) :
    IsClosed (T.relIndet : Set F) := by
  have hpre : (T.relIndet : Set F) = (fun y : F ↦ ((0 : E), y)) ⁻¹' (T : Set (E × F)) := by
    ext y; exact mem_relIndet
  exact hpre ▸ hT.preimage (continuous_const.prodMk continuous_id)

variable [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]
  [ContinuousAdd F] [ContinuousConstSMul 𝕜 F]

theorem isClosed_relKer_topologicalClosure (T : Submodule 𝕜 (E × F)) :
    IsClosed (T.topologicalClosure.relKer : Set E) :=
  isClosed_relKer_of_isClosed T.isClosed_topologicalClosure

theorem isClosed_relIndet_topologicalClosure (T : Submodule 𝕜 (E × F)) :
    IsClosed (T.topologicalClosure.relIndet : Set F) :=
  isClosed_relIndet_of_isClosed T.isClosed_topologicalClosure

private lemma map_topologicalClosure_le_of_continuous {M N : Type*}
    [AddCommMonoid M] [Module 𝕜 M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul 𝕜 M]
    [AddCommMonoid N] [Module 𝕜 N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul 𝕜 N]
    (f : M →ₗ[𝕜] N) (hf : Continuous f) (S : Submodule 𝕜 M) :
    S.topologicalClosure.map f ≤ (S.map f).topologicalClosure := by
  rintro _ ⟨x, hx, rfl⟩
  rw [topologicalClosure_coe] at hx
  exact image_closure_subset_closure_image hf ⟨x, hx, rfl⟩

@[simp]
theorem topologicalClosure_relInv (T : Submodule 𝕜 (E × F)) :
    T.relInv.topologicalClosure = T.topologicalClosure.relInv := by
  apply SetLike.coe_injective
  have himg : ∀ S : Submodule 𝕜 (E × F),
      (S.relInv : Set (F × E)) = Prod.swap '' (S : Set (E × F)) := fun S ↦ by
    ext ⟨y, x⟩
    simp only [SetLike.mem_coe, mem_relInv, Set.mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨x, y, h, rfl, rfl⟩, fun ⟨_, _, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab⟩
  rw [topologicalClosure_coe, himg T, himg T.topologicalClosure, topologicalClosure_coe]
  exact ((Homeomorph.prodComm E F).image_closure (T : Set (E × F))).symm

theorem relDom_topologicalClosure_le (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.relDom ≤ T.relDom.topologicalClosure := by
  rw [relDom_def, relDom_def]
  exact map_topologicalClosure_le_of_continuous (LinearMap.fst 𝕜 E F) continuous_fst T

theorem relRange_topologicalClosure_le (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.relRange ≤ T.relRange.topologicalClosure := by
  rw [relRange_def, relRange_def]
  exact map_topologicalClosure_le_of_continuous (LinearMap.snd 𝕜 E F) continuous_snd T

@[simp]
theorem topologicalClosure_relDom_topologicalClosure (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.relDom.topologicalClosure = T.relDom.topologicalClosure :=
  le_antisymm
    (topologicalClosure_minimal _ (relDom_topologicalClosure_le T)
      T.relDom.isClosed_topologicalClosure)
    (topologicalClosure_mono (relDom_mono T.le_topologicalClosure))

@[simp]
theorem topologicalClosure_relRange_topologicalClosure (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.relRange.topologicalClosure = T.relRange.topologicalClosure :=
  le_antisymm (topologicalClosure_minimal _ (relRange_topologicalClosure_le T)
    T.relRange.isClosed_topologicalClosure)
    (topologicalClosure_mono (relRange_mono T.le_topologicalClosure))

theorem topologicalClosure_prod (P : Submodule 𝕜 E) (Q : Submodule 𝕜 F) :
    (P.prod Q).topologicalClosure = P.topologicalClosure.prod Q.topologicalClosure := by
  apply SetLike.coe_injective
  simp only [topologicalClosure_coe, prod_coe]
  exact closure_prod_eq

end TopologicalSlices

section ProjectionClosure

/-- Automatic `HasOrthogonalProjection` instance for the closed indeterminacy slice
`T.topologicalClosure.relIndet`. -/
instance instHasOrthogonalProjectionRelIndetTopologicalClosure
    {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousConstSMul 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.relIndet.HasOrthogonalProjection :=
  have : CompleteSpace T.topologicalClosure.relIndet :=
    (isClosed_relIndet_topologicalClosure T).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

end ProjectionClosure

section HilbertAdjoint

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- The Hilbert-space adjoint relation `T.adjoint` is closed in `F × E`. -/
theorem isClosed_adjoint (T : Submodule 𝕜 (E × F)) :
    IsClosed (T.adjoint : Set (F × E)) := by
  have heq : (T.adjoint : Set (F × E)) =
      ⋂ p : T, {x : F × E | ⟪p.val.2, x.1⟫_𝕜 - ⟪p.val.1, x.2⟫_𝕜 = 0} := by
    ext ⟨k, h⟩
    simp only [SetLike.mem_coe, mem_adjoint_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall]
    exact ⟨fun hx ⟨a, b⟩ hab ↦ hx a b hab, fun hx a b hab ↦ hx (a, b) hab⟩
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_singleton.preimage ?_
  exact (continuous_const.inner continuous_fst).sub (continuous_const.inner continuous_snd)

theorem isClosed_relKer_adjoint (T : Submodule 𝕜 (E × F)) :
    IsClosed (T.adjoint.relKer : Set F) :=
  isClosed_relKer_of_isClosed (isClosed_adjoint T)

theorem isClosed_relIndet_adjoint (T : Submodule 𝕜 (E × F)) :
    IsClosed (T.adjoint.relIndet : Set E) :=
  isClosed_relIndet_of_isClosed (isClosed_adjoint T)

theorem adjoint_antitone {T₁ T₂ : Submodule 𝕜 (E × F)} (h : T₁ ≤ T₂) :
    T₂.adjoint ≤ T₁.adjoint := fun _ hx ↦ by
  rw [mem_adjoint_iff] at hx ⊢
  exact fun a b hab ↦ hx a b (h hab)

theorem adjoint_bot : (⊥ : Submodule 𝕜 (E × F)).adjoint = ⊤ := by
  ext ⟨k, h⟩
  simp only [mem_adjoint_iff, mem_bot, Prod.mk_eq_zero, mem_top, iff_true]
  rintro a b ⟨rfl, rfl⟩
  simp

theorem adjoint_top : (⊤ : Submodule 𝕜 (E × F)).adjoint = ⊥ := by
  ext ⟨k, h⟩
  simp only [mem_adjoint_iff, mem_top, forall_true_left, mem_bot, Prod.mk_eq_zero]
  exact ⟨fun H ↦ ⟨by simpa using H 0 k, by simpa using H h 0⟩,
    fun ⟨hk, hh⟩ a b ↦ by simp [hk, hh]⟩

@[simp]
theorem relInv_adjoint (T : Submodule 𝕜 (E × F)) :
    T.relInv.adjoint = T.adjoint.relInv := by
  ext ⟨h, k⟩
  simp only [mem_adjoint_iff, mem_relInv]
  exact ⟨fun hx a b hab ↦ neg_eq_zero.mp (by simpa [neg_sub] using hx b a hab),
    fun hx b a hab ↦ neg_eq_zero.mp (by simpa [neg_sub] using hx a b hab)⟩

/-- The kernel of `T.adjoint` equals `T.relRangeᗮ`. -/
theorem relKer_adjoint (T : Submodule 𝕜 (E × F)) :
    T.adjoint.relKer = T.relRangeᗮ := by
  ext k
  simp only [mem_relKer, mem_adjoint_iff, mem_orthogonal, mem_relRange]
  exact ⟨fun hk b ⟨a, hab⟩ ↦ by simpa using hk a b hab,
    fun hk a b hab ↦ by simpa using hk b ⟨a, hab⟩⟩

/-- The indeterminacy (multivalued part) of `T.adjoint` equals `T.relDomᗮ`. -/
theorem relIndet_adjoint (T : Submodule 𝕜 (E × F)) :
    T.adjoint.relIndet = T.relDomᗮ := by
  ext h
  simp only [mem_relIndet, mem_adjoint_iff, mem_orthogonal, mem_relDom]
  exact ⟨fun hh a ⟨b, hab⟩ ↦ by simpa using hh a b hab,
    fun hh a b hab ↦ by simpa using hh a ⟨b, hab⟩⟩

/-- Automatic `HasOrthogonalProjection` instance for `T.adjoint.relKer`. -/
instance instHasOrthogonalProjectionRelKerAdjoint [CompleteSpace F]
    (T : Submodule 𝕜 (E × F)) :
    T.adjoint.relKer.HasOrthogonalProjection :=
  have : CompleteSpace T.adjoint.relKer := (isClosed_relKer_adjoint T).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Automatic `HasOrthogonalProjection` instance for `T.adjoint.relIndet`. -/
instance instHasOrthogonalProjectionRelIndetAdjoint [CompleteSpace E]
    (T : Submodule 𝕜 (E × F)) :
    T.adjoint.relIndet.HasOrthogonalProjection :=
  have : CompleteSpace T.adjoint.relIndet := (isClosed_relIndet_adjoint T).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The double adjoint of `T : Submodule 𝕜 (E × F)` equals `T.topologicalClosure`. -/
theorem adjoint_adjoint_eq_topologicalClosure_linear_relation [CompleteSpace E] [CompleteSpace F]
    (T : Submodule 𝕜 (E × F)) :
    T.adjoint.adjoint = T.topologicalClosure :=
  T.adjoint_adjoint_eq_topologicalClosure

/-- `T.topologicalClosure.relIndet = (T.adjoint.relDom)ᗮ`. -/
theorem relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint
    [CompleteSpace E] [CompleteSpace F] (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.relIndet = T.adjoint.relDomᗮ := by
  rw [← adjoint_adjoint_eq_topologicalClosure_linear_relation, relIndet_adjoint]

/-- `T.topologicalClosure.relKer = (T.adjoint.relRange)ᗮ`. -/
theorem relKer_topologicalClosure_eq_orthogonal_relRange_adjoint
    [CompleteSpace E] [CompleteSpace F] (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.relKer = T.adjoint.relRangeᗮ := by
  rw [← adjoint_adjoint_eq_topologicalClosure_linear_relation, relKer_adjoint]

/-- `T.relDom.topologicalClosure = (T.adjoint.relIndet)ᗮ`. -/
theorem topologicalClosure_relDom_eq_orthogonal_relIndet_adjoint [CompleteSpace E]
    (T : Submodule 𝕜 (E × F)) :
    T.relDom.topologicalClosure = T.adjoint.relIndetᗮ := by
  rw [relIndet_adjoint, orthogonal_orthogonal_eq_closure]

/-- `T.relRange.topologicalClosure = (T.adjoint.relKer)ᗮ`. -/
theorem topologicalClosure_relRange_eq_orthogonal_relKer_adjoint [CompleteSpace F]
    (T : Submodule 𝕜 (E × F)) :
    T.relRange.topologicalClosure = T.adjoint.relKerᗮ := by
  rw [relKer_adjoint, orthogonal_orthogonal_eq_closure]

/-- `T.adjoint.relDom.topologicalClosure = (T.topologicalClosure.relIndet)ᗮ`. -/
theorem topologicalClosure_relDom_adjoint_eq_orthogonal_relIndet
    [CompleteSpace E] [CompleteSpace F] (T : Submodule 𝕜 (E × F)) :
    T.adjoint.relDom.topologicalClosure = T.topologicalClosure.relIndetᗮ := by
  rw [relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint, orthogonal_orthogonal_eq_closure]

/-- `T.adjoint.relRange.topologicalClosure = (T.topologicalClosure.relKer)ᗮ`. -/
theorem topologicalClosure_relRange_adjoint_eq_orthogonal_relKer
    [CompleteSpace E] [CompleteSpace F] (T : Submodule 𝕜 (E × F)) :
    T.adjoint.relRange.topologicalClosure = T.topologicalClosure.relKerᗮ := by
  rw [relKer_topologicalClosure_eq_orthogonal_relRange_adjoint, orthogonal_orthogonal_eq_closure]

/-- Continuous postcomposition `R T**` is contained in `(R T)**`. -/
theorem lmCompRel_topologicalClosure_le (R : F →L[𝕜] G) (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.lmCompRel R.toLinearMap ≤
      (T.lmCompRel R.toLinearMap).topologicalClosure := by
  rw [lmCompRel_def, lmCompRel_def]
  exact map_topologicalClosure_le_of_continuous _
    (continuous_fst.prodMk (R.continuous.comp continuous_snd)) T

/-- For any continuous linear map `R : F →L[𝕜] G`, `R (mul T**) ≤ mul (R T)**`. -/
theorem relIndet_lmCompRel_topologicalClosure_le (R : F →L[𝕜] G) (T : Submodule 𝕜 (E × F)) :
    T.topologicalClosure.relIndet.map R.toLinearMap ≤
      (T.lmCompRel R.toLinearMap).topologicalClosure.relIndet := by
  rw [← relIndet_lmCompRel]
  exact relIndet_mono (lmCompRel_topologicalClosure_le R T)

/-- Adjoint of continuous postcomposition: `(R T)† = T† R†`. -/
theorem adjoint_clmCompRel [CompleteSpace F] [CompleteSpace G]
    (R : F →L[𝕜] G) (T : Submodule 𝕜 (E × F)) :
    (T.lmCompRel R.toLinearMap).adjoint = T.adjoint.relCompLm R.adjoint.toLinearMap := by
  ext ⟨k, h⟩
  simp only [mem_adjoint_iff, mem_relCompLm, ContinuousLinearMap.coe_coe, mem_lmCompRel,
    forall_exists_index, and_imp]
  refine ⟨fun H a b hab ↦ ?_, fun H a c b hab hc ↦ ?_⟩
  · simpa only [← ContinuousLinearMap.adjoint_inner_right] using H a (R b) b hab rfl
  · subst hc
    simpa only [ContinuousLinearMap.adjoint_inner_right] using H a b hab

end HilbertAdjoint

section OperatorPairAdjoint

variable {𝕜 D E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup D] [InnerProductSpace 𝕜 D] [CompleteSpace D]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The Hilbert-space adjoint of `L(Φ, Ψ)` consists of all pairs `(k, h)` with `Ψ† k = Φ† h`. -/
theorem mem_adjoint_ofOperatorPair (Φ : D →L[𝕜] E) (Ψ : D →L[𝕜] F) (p : F × E) :
    p ∈ (ofOperatorPair Φ.toLinearMap Ψ.toLinearMap).adjoint ↔
      Ψ.adjoint p.1 = Φ.adjoint p.2 := by
  rw [mem_adjoint_iff]
  simp only [mem_ofOperatorPair, ContinuousLinearMap.coe_coe, forall_exists_index, and_imp]
  constructor
  · intro H
    refine ext_inner_left 𝕜 fun η ↦ ?_
    have h0 := H (Φ η) (Ψ η) η rfl rfl
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right] at h0
    exact sub_eq_zero.mp h0
  · intro H a b η rfl rfl
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right, H,
      sub_self]

theorem relDom_adjoint_ofOperatorPair (Φ : D →L[𝕜] E) (Ψ : D →L[𝕜] F) :
    (ofOperatorPair Φ.toLinearMap Ψ.toLinearMap).adjoint.relDom =
      (LinearMap.range Φ.adjoint.toLinearMap).comap Ψ.adjoint.toLinearMap := by
  ext k
  simp only [mem_relDom, mem_adjoint_ofOperatorPair, mem_comap, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨h, hk⟩ ↦ ⟨h, hk.symm⟩, fun ⟨h, hk⟩ ↦ ⟨h, hk.symm⟩⟩

theorem relRange_adjoint_ofOperatorPair (Φ : D →L[𝕜] E) (Ψ : D →L[𝕜] F) :
    (ofOperatorPair Φ.toLinearMap Ψ.toLinearMap).adjoint.relRange =
      (LinearMap.range Ψ.adjoint.toLinearMap).comap Φ.adjoint.toLinearMap := by
  ext h
  simp only [mem_relRange, mem_adjoint_ofOperatorPair, mem_comap, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe]

@[simp]
theorem relKer_adjoint_ofOperatorPair (Φ : D →L[𝕜] E) (Ψ : D →L[𝕜] F) :
    (ofOperatorPair Φ.toLinearMap Ψ.toLinearMap).adjoint.relKer =
      LinearMap.ker Ψ.adjoint.toLinearMap := by
  ext k
  simp only [mem_relKer, mem_adjoint_ofOperatorPair, map_zero, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

@[simp]
theorem relIndet_adjoint_ofOperatorPair (Φ : D →L[𝕜] E) (Ψ : D →L[𝕜] F) :
    (ofOperatorPair Φ.toLinearMap Ψ.toLinearMap).adjoint.relIndet =
      LinearMap.ker Φ.adjoint.toLinearMap := by
  ext h
  simp only [mem_relIndet, mem_adjoint_ofOperatorPair, map_zero, eq_comm, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

end OperatorPairAdjoint

/-! ### Closability and singularity of linear relations -/

section ClosableAndSingular

section TopModule

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul 𝕜 F]

/-- A linear relation `T : Submodule 𝕜 (E × F)` is *closable* if
`T.topologicalClosure.relIndet = ⊥`. -/
def IsRelClosable (T : Submodule 𝕜 (E × F)) : Prop :=
  T.topologicalClosure.relIndet = ⊥

theorem isRelClosable_def (T : Submodule 𝕜 (E × F)) :
    IsRelClosable T = (T.topologicalClosure.relIndet = ⊥) := rfl

@[simp, grind =]
theorem isRelClosable_iff (T : Submodule 𝕜 (E × F)) :
    IsRelClosable T ↔ T.topologicalClosure.relIndet = ⊥ := Iff.rfl

theorem IsRelClosable.relIndet_eq_bot {T : Submodule 𝕜 (E × F)} (hT : IsRelClosable T) :
    T.relIndet = ⊥ :=
  eq_bot_iff.mpr ((relIndet_mono T.le_topologicalClosure).trans hT.le)

theorem IsRelClosable.of_le {T₁ T₂ : Submodule 𝕜 (E × F)}
    (hT₂ : IsRelClosable T₂) (h : T₁ ≤ T₂) : IsRelClosable T₁ := by
  rw [isRelClosable_iff, eq_bot_iff]
  exact (relIndet_mono (topologicalClosure_mono h)).trans hT₂.le

theorem isRelClosable_of_le_of_isClosed {T S : Submodule 𝕜 (E × F)}
    (hTS : T ≤ S) (hScl : IsClosed (S : Set (E × F))) (hSind : S.relIndet = ⊥) :
    IsRelClosable T := by
  rw [isRelClosable_iff, eq_bot_iff]
  exact (relIndet_mono (topologicalClosure_minimal _ hTS hScl)).trans hSind.le

theorem isRelClosable_of_isClosed {T : Submodule 𝕜 (E × F)}
    (hT : IsClosed (T : Set (E × F))) (hind : T.relIndet = ⊥) : IsRelClosable T :=
  isRelClosable_of_le_of_isClosed le_rfl hT hind

theorem isRelClosable_topologicalClosure_iff (T : Submodule 𝕜 (E × F)) :
    IsRelClosable T.topologicalClosure ↔ IsRelClosable T := by
  rw [isRelClosable_iff, isRelClosable_iff,
    T.isClosed_topologicalClosure.submodule_topologicalClosure_eq]

/-- A linear relation `T : Submodule 𝕜 (E × F)` is *singular* if
`T.topologicalClosure.relRange ≤ T.topologicalClosure.relIndet`. -/
def IsRelSingular (T : Submodule 𝕜 (E × F)) : Prop :=
  T.topologicalClosure.relRange ≤ T.topologicalClosure.relIndet

theorem isRelSingular_def (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T = (T.topologicalClosure.relRange ≤ T.topologicalClosure.relIndet) := rfl

@[simp, grind =]
theorem isRelSingular_iff (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T ↔ T.topologicalClosure.relRange ≤ T.topologicalClosure.relIndet := Iff.rfl

theorem isRelSingular_iff_relRange_le_relIndet_topologicalClosure (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T ↔ T.relRange ≤ T.topologicalClosure.relIndet := by
  refine ⟨fun h ↦ (relRange_mono T.le_topologicalClosure).trans h, fun h ↦ ?_⟩
  exact (relRange_topologicalClosure_le T).trans
    (topologicalClosure_minimal _ h (isClosed_relIndet_topologicalClosure T))

theorem isRelSingular_topologicalClosure_iff (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T.topologicalClosure ↔ IsRelSingular T := by
  rw [isRelSingular_iff, isRelSingular_iff,
    T.isClosed_topologicalClosure.submodule_topologicalClosure_eq]

theorem isRelSingular_prod (D : Submodule 𝕜 E) (M : Submodule 𝕜 F) :
    IsRelSingular (D.prod M) := by
  rw [isRelSingular_iff, topologicalClosure_prod]
  rintro y hy
  obtain ⟨x, hx⟩ := mem_relRange.mp hy
  rw [mem_prod] at hx
  exact mem_relIndet.mpr (mem_prod.mpr ⟨zero_mem _, hx.2⟩)

theorem isRelSingular_relZeroIndet (M : Submodule 𝕜 F) :
    IsRelSingular (relZeroIndet (E := E) M) :=
  isRelSingular_prod ⊥ M

theorem IsRelSingular.of_le_of_relIndet_le {T₁ T₂ : Submodule 𝕜 (E × F)}
    (h : T₁ ≤ T₂) (hT₂ : IsRelSingular T₂)
    (hind : T₂.topologicalClosure.relIndet ≤ T₁.topologicalClosure.relIndet) :
    IsRelSingular T₁ :=
  (relRange_mono (topologicalClosure_mono h)).trans (hT₂.trans hind)

theorem IsRelSingular.of_le_of_relRange_le {T₁ T₂ : Submodule 𝕜 (E × F)}
    (h : T₂ ≤ T₁) (hT₂ : IsRelSingular T₂)
    (hran : T₁.relRange ≤ T₂.topologicalClosure.relRange) :
    IsRelSingular T₁ := by
  rw [isRelSingular_iff_relRange_le_relIndet_topologicalClosure]
  exact hran.trans (hT₂.trans (relIndet_mono (topologicalClosure_mono h)))

/-- Continuous postcomposition preserves singularity of linear relations. -/
theorem IsRelSingular.lmCompRel {G : Type*} [AddCommMonoid G] [Module 𝕜 G]
    [TopologicalSpace G] [ContinuousAdd G] [ContinuousConstSMul 𝕜 G]
    {T : Submodule 𝕜 (E × F)} (hT : IsRelSingular T) (R : F →L[𝕜] G) :
    IsRelSingular (T.lmCompRel R.toLinearMap) := by
  rw [isRelSingular_iff_relRange_le_relIndet_topologicalClosure, relRange_lmCompRel]
  have h1 : T.relRange.map R.toLinearMap ≤ T.topologicalClosure.relIndet.map R.toLinearMap :=
    map_mono ((relRange_mono T.le_topologicalClosure).trans hT)
  have h2 : T.topologicalClosure.relIndet.map R.toLinearMap ≤
      (T.lmCompRel R.toLinearMap).topologicalClosure.relIndet := by
    rw [← relIndet_lmCompRel, lmCompRel_def, lmCompRel_def]
    exact relIndet_mono (map_topologicalClosure_le_of_continuous _
      (continuous_fst.prodMk (R.continuous.comp continuous_snd)) T)
  exact h1.trans h2

end TopModule

section TopRingModule

variable {𝕜 E F : Type*} [Ring 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousConstSMul 𝕜 F]

/-- A closable linear relation induces a closed partial linear map whose graph is
`T.topologicalClosure`. -/
theorem IsRelClosable.toLinearPMap_topologicalClosure_graph {T : Submodule 𝕜 (E × F)}
    (hT : IsRelClosable T) :
    T.topologicalClosure.toLinearPMap.graph = T.topologicalClosure := by
  refine toLinearPMap_graph_eq _ fun x hx hx0 ↦ ?_
  have hmem : x.2 ∈ T.topologicalClosure.relIndet := mem_relIndet.mpr (hx0 ▸ hx)
  exact (mem_bot 𝕜).mp (hT ▸ hmem)

theorem IsRelClosable.exists_linearPMap_eq_topologicalClosure {T : Submodule 𝕜 (E × F)}
    (hT : IsRelClosable T) :
    ∃ f : E →ₗ.[𝕜] F, _root_.IsClosed (f.graph : Set (E × F)) ∧
      T.topologicalClosure = f.graph := by
  refine ⟨T.topologicalClosure.toLinearPMap, ?_, hT.toLinearPMap_topologicalClosure_graph.symm⟩
  rw [hT.toLinearPMap_topologicalClosure_graph]
  exact T.isClosed_topologicalClosure

theorem isRelClosable_iff_exists_linearPMap_graph (T : Submodule 𝕜 (E × F)) :
    IsRelClosable T ↔
      ∃ f : E →ₗ.[𝕜] F, _root_.IsClosed (f.graph : Set (E × F)) ∧
        T.topologicalClosure = f.graph := by
  refine ⟨IsRelClosable.exists_linearPMap_eq_topologicalClosure, fun ⟨f, _, hf⟩ ↦ ?_⟩
  rw [isRelClosable_iff, hf, eq_bot_iff]
  intro y hy
  exact (mem_bot 𝕜).mpr (f.graph_fst_eq_zero_snd (mem_relIndet.mp hy) rfl)

/-- If `T` is closable and `T.topologicalClosure.relDom = ⊤`, then `T.topologicalClosure` is the
graph of an everywhere-defined linear map `E →ₗ[𝕜] F`. -/
theorem IsRelClosable.exists_linearMap_eq_topologicalClosure {T : Submodule 𝕜 (E × F)}
    (hT : IsRelClosable T) (hdom : T.topologicalClosure.relDom = ⊤) :
    ∃ f : E →ₗ[𝕜] F, T.topologicalClosure = f.graph :=
  exists_eq_graph_iff.mpr ⟨hdom, hT⟩

theorem isRelSingular_iff_relDom_topologicalClosure_le_relKer (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T ↔ T.topologicalClosure.relDom ≤ T.topologicalClosure.relKer := by
  constructor
  · intro h x hx
    obtain ⟨y, hxy⟩ := mem_relDom.mp hx
    have hy0 : ((0 : E), y) ∈ T.topologicalClosure :=
      mem_relIndet.mp (h (mem_relRange.mpr ⟨x, hxy⟩))
    exact mem_relKer.mpr (by simpa only [Prod.mk_sub_mk, sub_zero, sub_self] using
      T.topologicalClosure.sub_mem hxy hy0)
  · intro h y hy
    obtain ⟨x, hxy⟩ := mem_relRange.mp hy
    have hx0 : (x, (0 : F)) ∈ T.topologicalClosure := mem_relKer.mp (h (mem_relDom.mpr ⟨y, hxy⟩))
    exact mem_relIndet.mpr (by simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using
      T.topologicalClosure.sub_mem hxy hx0)

theorem isRelSingular_iff_relDom_le_relKer_topologicalClosure (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T ↔ T.relDom ≤ T.topologicalClosure.relKer := by
  rw [isRelSingular_iff_relDom_topologicalClosure_le_relKer]
  refine ⟨fun h ↦ (relDom_mono T.le_topologicalClosure).trans h, fun h ↦ ?_⟩
  exact (relDom_topologicalClosure_le T).trans
    (topologicalClosure_minimal _ h (isClosed_relKer_topologicalClosure T))

theorem isRelSingular_iff_topologicalClosure_eq_prod (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T ↔
      T.topologicalClosure = T.topologicalClosure.relDom.prod T.topologicalClosure.relRange := by
  constructor
  · intro h
    refine le_antisymm (fun ⟨x, y⟩ hxy ↦
        mem_prod.mpr ⟨mem_relDom.mpr ⟨y, hxy⟩, mem_relRange.mpr ⟨x, hxy⟩⟩)
      (fun ⟨x, y⟩ hxy ↦ ?_)
    obtain ⟨hx, hy⟩ := mem_prod.mp hxy
    have hx0 := mem_relKer.mp ((isRelSingular_iff_relDom_topologicalClosure_le_relKer T).mp h hx)
    have hy0 := mem_relIndet.mp (h hy)
    have heq : (x, y) = (x, (0 : F)) + ((0 : E), y) := by ext <;> simp
    exact heq ▸ T.topologicalClosure.add_mem hx0 hy0
  · intro h y hy
    exact mem_relIndet.mpr (by rw [h, mem_prod]; exact ⟨T.topologicalClosure.relDom.zero_mem, hy⟩)

theorem isRelSingular_iff_topologicalClosure_eq_relDom_prod_relIndet
    (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T ↔
      T.topologicalClosure = T.topologicalClosure.relDom.prod T.topologicalClosure.relIndet := by
  constructor
  · intro h
    have hrange : T.topologicalClosure.relRange = T.topologicalClosure.relIndet :=
      le_antisymm h (relIndet_le_relRange _)
    exact hrange ▸ (isRelSingular_iff_topologicalClosure_eq_prod T).mp h
  · intro h y hy
    obtain ⟨_, hxy⟩ := mem_relRange.mp hy
    rw [h, mem_prod] at hxy
    exact mem_relIndet.mpr
      (by rw [h, mem_prod]; exact ⟨T.topologicalClosure.relDom.zero_mem, hxy.2⟩)

theorem isRelSingular_relInv_iff (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T.relInv ↔ IsRelSingular T := by
  rw [isRelSingular_iff, topologicalClosure_relInv, relRange_relInv, relIndet_relInv,
    ← isRelSingular_iff_relDom_topologicalClosure_le_relKer]

theorem isClosed_relDom_topologicalClosure_of_isRelSingular {T : Submodule 𝕜 (E × F)}
    (hT : IsRelSingular T) : IsClosed (T.topologicalClosure.relDom : Set E) := by
  rw [le_antisymm ((isRelSingular_iff_relDom_topologicalClosure_le_relKer T).mp hT)
    (relKer_le_relDom _)]
  exact isClosed_relKer_topologicalClosure T

theorem isClosed_relRange_topologicalClosure_of_isRelSingular {T : Submodule 𝕜 (E × F)}
    (hT : IsRelSingular T) : IsClosed (T.topologicalClosure.relRange : Set F) := by
  rw [le_antisymm hT (relIndet_le_relRange _)]
  exact isClosed_relIndet_topologicalClosure T

theorem topologicalClosure_eq_relZeroIndet_of_relDom_eq_bot [T1Space E]
    {T : Submodule 𝕜 (E × F)} (hdom : T.relDom = ⊥) :
    T.topologicalClosure = relZeroIndet T.topologicalClosure.relIndet := by
  have hcldom : T.topologicalClosure.relDom = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc
      T.topologicalClosure.relDom ≤ T.relDom.topologicalClosure := relDom_topologicalClosure_le T
      _ = (⊥ : Submodule 𝕜 E).topologicalClosure := by rw [hdom]
      _ = ⊥ := isClosed_singleton.submodule_topologicalClosure_eq
  have hsing : IsRelSingular T :=
    (isRelSingular_iff_relDom_topologicalClosure_le_relKer T).mpr (by rw [hcldom]; exact bot_le)
  conv_lhs =>
    rw [(isRelSingular_iff_topologicalClosure_eq_relDom_prod_relIndet T).mp hsing, hcldom]
  rfl

end TopRingModule

section SequentialCriteria

variable {𝕜 D E F : Type*} [RCLike 𝕜]
  [AddCommGroup D] [Module 𝕜 D]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma exists_seq_ofOperatorPair_tendsto {Φ : D →ₗ[𝕜] E} {Ψ : D →ₗ[𝕜] F}
    {f : E} {g : F} (hmem : (f, g) ∈ closure (ofOperatorPair Φ Ψ : Set (E × F))) :
    ∃ η : ℕ → D,
      Filter.Tendsto (fun n ↦ Φ (η n)) Filter.atTop (nhds f) ∧
      Filter.Tendsto (fun n ↦ Ψ (η n)) Filter.atTop (nhds g) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose η hη₁ hη₂ using fun n ↦ mem_ofOperatorPair.mp (hu n)
  have hfst : Filter.Tendsto (fun n ↦ (u n).1) Filter.atTop (nhds f) :=
    continuous_fst.continuousAt.tendsto.comp hlim
  have hsnd : Filter.Tendsto (fun n ↦ (u n).2) Filter.atTop (nhds g) :=
    continuous_snd.continuousAt.tendsto.comp hlim
  exact ⟨η, by simpa only [hη₁] using hfst, by simpa only [hη₂] using hsnd⟩

/-- Sequential characterization of `IsRelClosable T`. -/
theorem isRelClosable_iff_forall_tendsto (T : Submodule 𝕜 (E × F)) :
    IsRelClosable T ↔
      ∀ u : ℕ → E × F, (∀ n, u n ∈ T) → ∀ y : F,
        Filter.Tendsto u Filter.atTop (nhds ((0 : E), y)) → y = 0 := by
  constructor
  · intro hT u hu y hlim
    have hmem := mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hu)
    exact (mem_bot 𝕜).mp (hT ▸ mem_relIndet.mpr hmem)
  · intro hseq
    rw [isRelClosable_iff, eq_bot_iff]
    intro y hy
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (mem_relIndet.mp hy)
    exact (mem_bot 𝕜).mpr (hseq u hu y hlim)

/-- Sequential double-convergence criterion for closability of `ofOperatorPair Φ Ψ`:
`(Φ ηₙ → 0 ∧ CauchySeq (Ψ ∘ η)) → Ψ ηₙ → 0`. -/
theorem isRelClosable_ofOperatorPair_iff_cauchySeq [CompleteSpace F]
    (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    IsRelClosable (ofOperatorPair Φ Ψ) ↔
      ∀ η : ℕ → D,
        Filter.Tendsto (fun n ↦ Φ (η n)) Filter.atTop (nhds 0) →
        CauchySeq (fun n ↦ Ψ (η n)) →
        Filter.Tendsto (fun n ↦ Ψ (η n)) Filter.atTop (nhds 0) := by
  constructor
  · intro hT η hΦ hΨ
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hΨ
    have hy0 : y = 0 := (isRelClosable_iff_forall_tendsto _).mp hT
      (fun n ↦ (Φ (η n), Ψ (η n))) (fun n ↦ pair_mem_ofOperatorPair Φ Ψ (η n)) y
      (hΦ.prodMk_nhds hy)
    rwa [hy0] at hy
  · intro hseq
    rw [isRelClosable_iff, eq_bot_iff]
    intro y hy
    obtain ⟨η, hΦ, hΨ⟩ := exists_seq_ofOperatorPair_tendsto (mem_relIndet.mp hy)
    exact (mem_bot 𝕜).mpr (tendsto_nhds_unique hΨ (hseq η hΦ hΨ.cauchySeq))

/-- Sequential double-convergence criterion for closability of `ofOperatorPair Φ Ψ` in difference
form `(Φ ηₙ → 0 ∧ Ψ (ηₙ - ηₘ) → 0) → Ψ ηₙ → 0`. -/
theorem isRelClosable_ofOperatorPair_iff_tendsto [CompleteSpace F]
    (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    IsRelClosable (ofOperatorPair Φ Ψ) ↔
      ∀ η : ℕ → D,
        Filter.Tendsto (fun n ↦ Φ (η n)) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun p : ℕ × ℕ ↦ Ψ (η p.1 - η p.2)) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun n ↦ Ψ (η n)) Filter.atTop (nhds 0) := by
  rw [isRelClosable_ofOperatorPair_iff_cauchySeq]
  refine forall_congr' fun η ↦ imp_congr_right fun _ ↦ ?_
  have hcauchy : CauchySeq (fun n ↦ Ψ (η n)) ↔
      Filter.Tendsto (fun p : ℕ × ℕ ↦ Ψ (η p.1 - η p.2)) Filter.atTop (nhds 0) := by
    rw [Metric.cauchySeq_iff, Metric.tendsto_atTop]
    simp only [Prod.le_def, dist_zero_right, map_sub, ← dist_eq_norm]
    constructor
    · intro h ε hε
      obtain ⟨N, hN⟩ := h ε hε
      exact ⟨(N, N), fun _ ⟨hm, hn⟩ ↦ hN _ hm _ hn⟩
    · intro h ε hε
      obtain ⟨⟨N₁, N₂⟩, hN⟩ := h ε hε
      exact ⟨max N₁ N₂, fun m hm n hn ↦
        hN (m, n) ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩⟩
  rw [hcauchy]

/-- Sequential characterization of singularity for `ofOperatorPair Φ Ψ`. -/
theorem isRelSingular_ofOperatorPair_iff_tendsto (Φ : D →ₗ[𝕜] E) (Ψ : D →ₗ[𝕜] F) :
    IsRelSingular (ofOperatorPair Φ Ψ) ↔
      ∀ (η : ℕ → D) (f : E) (g : F),
        Filter.Tendsto (fun n ↦ Φ (η n)) Filter.atTop (nhds f) →
        Filter.Tendsto (fun n ↦ Ψ (η n)) Filter.atTop (nhds g) →
        ∃ η' : ℕ → D,
          Filter.Tendsto (fun n ↦ Φ (η' n)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun n ↦ Ψ (η' n)) Filter.atTop (nhds g) := by
  constructor
  · intro hT η f g hΦ hΨ
    have hfg : (f, g) ∈ (ofOperatorPair Φ Ψ).topologicalClosure :=
      mem_closure_of_tendsto (hΦ.prodMk_nhds hΨ)
        (Filter.Eventually.of_forall fun n ↦ pair_mem_ofOperatorPair Φ Ψ (η n))
    exact exists_seq_ofOperatorPair_tendsto (mem_relIndet.mp (hT (mem_relRange.mpr ⟨f, hfg⟩)))
  · intro hseq g hg
    obtain ⟨f, hfg⟩ := mem_relRange.mp hg
    obtain ⟨η, hΦ, hΨ⟩ := exists_seq_ofOperatorPair_tendsto hfg
    obtain ⟨η', hΦ', hΨ'⟩ := hseq η f g hΦ hΨ
    exact mem_relIndet.mpr (mem_closure_of_tendsto (hΦ'.prodMk_nhds hΨ')
      (Filter.Eventually.of_forall fun n ↦ pair_mem_ofOperatorPair Φ Ψ (η' n)))

end SequentialCriteria

section HilbertCharacterizations

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A linear relation `T` between Hilbert spaces is closable iff `T.adjoint.relDom` is dense. -/
theorem isRelClosable_iff_dense_relDom_adjoint (T : Submodule 𝕜 (E × F)) :
    IsRelClosable T ↔ Dense (T.adjoint.relDom : Set F) := by
  rw [isRelClosable_iff, relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint,
    ← topologicalClosure_eq_top_iff, ← dense_iff_topologicalClosure_eq_top]

/-- A linear relation `T` between Hilbert spaces is singular iff `T.adjoint.relDom ≤
T.adjoint.relKer`. -/
theorem isRelSingular_iff_relDom_adjoint_le_relKer_adjoint (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T ↔ T.adjoint.relDom ≤ T.adjoint.relKer := by
  constructor
  · intro hT
    have hle := (isRelSingular_iff_relRange_le_relIndet_topologicalClosure T).mp hT
    calc
      T.adjoint.relDom ≤ T.adjoint.relDom.topologicalClosure := le_topologicalClosure _
      _ = T.topologicalClosure.relIndetᗮ :=
        topologicalClosure_relDom_adjoint_eq_orthogonal_relIndet T
      _ ≤ T.relRangeᗮ := orthogonal_le hle
      _ = T.adjoint.relKer := (relKer_adjoint T).symm
  · intro hadj
    rw [isRelSingular_iff_relRange_le_relIndet_topologicalClosure]
    calc
      T.relRange ≤ T.relRange.topologicalClosure := le_topologicalClosure _
      _ = T.adjoint.relKerᗮ := topologicalClosure_relRange_eq_orthogonal_relKer_adjoint T
      _ ≤ T.adjoint.relDomᗮ := orthogonal_le hadj
      _ = T.topologicalClosure.relIndet :=
        (relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint T).symm

theorem isRelSingular_iff_relRange_adjoint_le_relIndet_adjoint (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T ↔ T.adjoint.relRange ≤ T.adjoint.relIndet := by
  rw [← isRelSingular_relInv_iff, isRelSingular_iff_relDom_adjoint_le_relKer_adjoint,
    relInv_adjoint, relDom_relInv, relKer_relInv]

theorem isRelSingular_adjoint_iff (T : Submodule 𝕜 (E × F)) :
    IsRelSingular T.adjoint ↔ IsRelSingular T := by
  rw [isRelSingular_iff_relDom_adjoint_le_relKer_adjoint,
    adjoint_adjoint_eq_topologicalClosure_linear_relation,
    isRelSingular_iff_relDom_topologicalClosure_le_relKer]

/-- `ofOperatorPair Φ.toLinearMap Ψ.toLinearMap` is closable iff `{k | Ψ† k ∈ ran Φ†}` is
dense. -/
theorem isRelClosable_ofOperatorPair_iff_dense_relDom_adjoint
    {D : Type*} [NormedAddCommGroup D] [InnerProductSpace 𝕜 D] [CompleteSpace D]
    (Φ : D →L[𝕜] E) (Ψ : D →L[𝕜] F) :
    IsRelClosable (ofOperatorPair Φ.toLinearMap Ψ.toLinearMap) ↔
      Dense ({k : F | Ψ.adjoint k ∈ LinearMap.range Φ.adjoint.toLinearMap} : Set F) := by
  rw [isRelClosable_iff_dense_relDom_adjoint, relDom_adjoint_ofOperatorPair]
  rfl

/-- `ofOperatorPair Φ.toLinearMap Ψ.toLinearMap` is singular iff
`LinearMap.range Φ.adjoint.toLinearMap ⊓ LinearMap.range Ψ.adjoint.toLinearMap = ⊥`. -/
theorem isRelSingular_ofOperatorPair_iff
    {D : Type*} [NormedAddCommGroup D] [InnerProductSpace 𝕜 D] [CompleteSpace D]
    (Φ : D →L[𝕜] E) (Ψ : D →L[𝕜] F) :
    IsRelSingular (ofOperatorPair Φ.toLinearMap Ψ.toLinearMap) ↔
      LinearMap.range Φ.adjoint.toLinearMap ⊓ LinearMap.range Ψ.adjoint.toLinearMap = ⊥ := by
  rw [isRelSingular_iff_relDom_adjoint_le_relKer_adjoint, relDom_adjoint_ofOperatorPair,
    relKer_adjoint_ofOperatorPair]
  constructor
  · intro h
    rw [eq_bot_iff]
    rintro d ⟨⟨h0, hh0⟩, ⟨k, hk⟩⟩
    have hkdom : k ∈ (LinearMap.range Φ.adjoint.toLinearMap).comap Ψ.adjoint.toLinearMap :=
      mem_comap.mpr ⟨h0, by simpa using hh0.trans hk.symm⟩
    have hkker : Ψ.adjoint k = 0 := LinearMap.mem_ker.mp (h hkdom)
    rw [← hk]
    exact (mem_bot 𝕜).mpr (by simpa using hkker)
  · intro h k hk
    have hmem : Ψ.adjoint k ∈
        LinearMap.range Φ.adjoint.toLinearMap ⊓ LinearMap.range Ψ.adjoint.toLinearMap :=
      ⟨mem_comap.mp hk, ⟨k, rfl⟩⟩
    rw [h, mem_bot] at hmem
    exact LinearMap.mem_ker.mpr hmem

end HilbertCharacterizations

end ClosableAndSingular

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Non-vacuity witness on `ℤ × ℤ`: the graphs of `id` and `2 • id` form a strict sum. -/
theorem exists_isStrictRelSum_int :
    ∃ T₁ T₂ : Submodule ℤ (ℤ × ℤ), T₁ ≠ ⊥ ∧ T₂ ≠ ⊥ ∧ IsStrictRelSum T₁ T₂ := by
  let f : ℤ →ₗ[ℤ] ℤ := LinearMap.id
  let g : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  refine ⟨f.graph, g.graph, fun h ↦ ?_, fun h ↦ ?_,
    isStrictRelSum_of_relIndet_eq_bot_left (relIndet_graph f)⟩
  · have h1 : (1, 1) ∈ f.graph := by simp [f]
    rw [h, mem_bot] at h1
    exact one_ne_zero (congrArg Prod.fst h1)
  · have h2 : (1, 2) ∈ g.graph := by simp [g]
    rw [h, mem_bot] at h2
    exact one_ne_zero (congrArg Prod.fst h2)

/-- Non-tautology witness on `ℤ × ℤ`: `{0} × ℤ` summed with itself is not strict. -/
theorem exists_not_isStrictRelSum_int :
    ∃ T₁ T₂ : Submodule ℤ (ℤ × ℤ), ¬ IsStrictRelSum T₁ T₂ := by
  let T : Submodule ℤ (ℤ × ℤ) := relZeroIndet ⊤
  refine ⟨T, T, fun h ↦ ?_⟩
  rw [isStrictRelSum_iff, relIndet_relZeroIndet, inf_idem] at h
  have h1 : (1 : ℤ) ∈ (⊤ : Submodule ℤ ℤ) := trivial
  rw [h, mem_bot] at h1
  exact one_ne_zero h1

/-- Non-vacuity witness on `ℝ × ℝ`: `ofOperatorPair id id` is closable and not singular. -/
theorem exists_isRelClosable_not_isRelSingular_real :
    ∃ T : Submodule ℝ (ℝ × ℝ), T ≠ ⊥ ∧ IsRelClosable T ∧ ¬ IsRelSingular T := by
  let idL := ContinuousLinearMap.id ℝ ℝ
  let T : Submodule ℝ (ℝ × ℝ) := ofOperatorPair idL.toLinearMap idL.toLinearMap
  have hT_eq : T = (LinearMap.id : ℝ →ₗ[ℝ] ℝ).graph := by
    ext ⟨x, y⟩
    simp only [T, idL, mem_ofOperatorPair, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.id_apply, LinearMap.mem_graph_iff, LinearMap.id_apply]
    exact ⟨fun ⟨_, hx, hy⟩ ↦ hx ▸ hy.symm, fun h ↦ ⟨x, rfl, h.symm⟩⟩
  refine ⟨T, fun hbot ↦ ?_, ?_, ?_⟩
  · have h1 : ((1 : ℝ), (1 : ℝ)) ∈ T := by rw [hT_eq]; simp
    rw [hbot, mem_bot] at h1
    exact one_ne_zero (congrArg Prod.fst h1)
  · have hcl : IsClosed (T : Set (ℝ × ℝ)) := by
      have hset : (T : Set (ℝ × ℝ)) = {p : ℝ × ℝ | p.2 = p.1} := by
        ext ⟨x, y⟩; simp [hT_eq, eq_comm]
      rw [hset]
      exact isClosed_eq continuous_snd continuous_fst
    exact isRelClosable_of_isClosed hcl (by rw [hT_eq, relIndet_graph])
  · rw [isRelSingular_ofOperatorPair_iff]
    intro hbot
    have h1 : (1 : ℝ) ∈ LinearMap.range idL.adjoint.toLinearMap ⊓
        LinearMap.range idL.adjoint.toLinearMap := by
      rw [inf_idem, ContinuousLinearMap.adjoint_id]
      exact ⟨1, rfl⟩
    rw [hbot, mem_bot] at h1
    exact one_ne_zero h1

/-- Non-tautology witness on `ℝ × ℝ`: `ofOperatorPair 0 id` (`{0} × ℝ`) is singular and not
closable. -/
theorem exists_isRelSingular_not_isRelClosable_real :
    ∃ T : Submodule ℝ (ℝ × ℝ), T ≠ ⊥ ∧ IsRelSingular T ∧ ¬ IsRelClosable T := by
  let zeroL : ℝ →L[ℝ] ℝ := 0
  let idL := ContinuousLinearMap.id ℝ ℝ
  let T : Submodule ℝ (ℝ × ℝ) := ofOperatorPair zeroL.toLinearMap idL.toLinearMap
  have hT_eq : T = relZeroIndet (E := ℝ) (⊤ : Submodule ℝ ℝ) := by
    ext ⟨x, y⟩
    simp only [T, zeroL, idL, mem_ofOperatorPair, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.zero_apply, mem_relZeroIndet, mem_top, and_true]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx.symm, fun hx ↦ ⟨y, hx.symm, rfl⟩⟩
  refine ⟨T, fun hbot ↦ ?_, by rw [hT_eq]; exact isRelSingular_relZeroIndet ⊤, fun hcl ↦ ?_⟩
  · have h1 : ((0 : ℝ), (1 : ℝ)) ∈ T := by rw [hT_eq]; simp
    rw [hbot, mem_bot] at h1
    exact one_ne_zero (congrArg Prod.snd h1)
  · have h1 : (1 : ℝ) ∈ T.relIndet := by rw [hT_eq]; simp
    rw [hcl.relIndet_eq_bot, mem_bot] at h1
    exact one_ne_zero h1

end Witnesses

end Submodule

namespace LinearPMap

section LinearPMapBridge

variable {R E F : Type*} [CommRing R] [TopologicalSpace R]
  [AddCommGroup E] [Module R E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul R E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul R F]

/-- A partial linear map `f : E →ₗ.[R] F` is closable iff `f.graph` is relation-closable. -/
theorem isClosable_iff_isRelClosable_graph (f : E →ₗ.[R] F) :
    f.IsClosable ↔ Submodule.IsRelClosable f.graph := by
  constructor
  · rintro ⟨f', hf'⟩
    rw [Submodule.isRelClosable_iff, hf', eq_bot_iff]
    intro y hy
    exact (Submodule.mem_bot R).mpr (f'.graph_fst_eq_zero_snd (Submodule.mem_relIndet.mp hy) rfl)
  · intro hf
    exact ⟨f.graph.topologicalClosure.toLinearPMap, hf.toLinearPMap_topologicalClosure_graph.symm⟩

end LinearPMapBridge

end LinearPMap

end
