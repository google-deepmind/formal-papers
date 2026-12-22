/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.WithOne.Basic
public import PaperLib.GroupTheory.Semigroup.GraphProduct
public import PaperLib.GroupTheory.Semigroup.Presentation
public import PaperLib.GroupTheory.Semigroup.Separability.Basic

/-!
# Graph Products of Semigroups, Free Semigroup Products, and WithOne Embedding

For a simple graph `Γ : SimpleGraph V` and a family of vertex semigroups `S : V → Type*`, this
module constructs the indexed free product `Semigroup.CoprodI S` and the semigroup graph product
`Γ.SemigroupGraphProduct S` via positive semigroup presentations, establishes their universal
properties, functoriality, edgeless-graph specialization, and induced-subgraph retractions, proves
that residual finiteness is preserved and reflected by adjoining an identity element (`WithOne`),
and proves the Dandan–Gould canonical embedding of `Γ.SemigroupGraphProduct S` into
`Γ.MonoidGraphProduct (fun v ↦ WithOne (S v))`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Semigroup.CoprodI.Rel`, `Semigroup.CoprodI`, `Semigroup.CoprodI.of`,
  `Semigroup.CoprodI.lift`, `Semigroup.CoprodI.liftEquiv`, `Semigroup.CoprodI.map`,
  `Semigroup.CoprodI.mapVertexEquiv`: indexed free product of semigroups, its universal property,
  and functorial maps.
* `SimpleGraph.SemigroupGraphProduct.presentationRels`, `SimpleGraph.SemigroupGraphProduct`,
  `SimpleGraph.SemigroupGraphProduct.of`, `SimpleGraph.SemigroupGraphProduct.lift`,
  `SimpleGraph.SemigroupGraphProduct.liftEquiv`, `SimpleGraph.SemigroupGraphProduct.monoHom`,
  `SimpleGraph.SemigroupGraphProduct.map`, `SimpleGraph.SemigroupGraphProduct.mapVertexEquiv`:
  graph product of vertex semigroups over a simple graph, universal property, and functoriality.
* `SimpleGraph.SemigroupGraphProduct.botEquivCoprodI`,
  `SimpleGraph.SemigroupGraphProduct.induceHom`,
  `SimpleGraph.SemigroupGraphProduct.retractHom`,
  `SimpleGraph.SemigroupGraphProduct.toWithOne`: edgeless-graph isomorphism, induced-subgraph
  inclusion and split retraction, and canonical homomorphism into the monoid graph product of
  `WithOne`-completions.

## Main results

* `Semigroup.CoprodI.hom_ext`, `Semigroup.CoprodI.induction_on`,
  `Semigroup.CoprodI.of_injective`: extensionality, induction, and injectivity of canonical factor
  maps for indexed free products of semigroups.
* `Semigroup.isResiduallyFinite_withOne_iff`: residual finiteness is preserved and reflected by
  adjoining an external identity element (`WithOne`).
* `SimpleGraph.SemigroupGraphProduct.commute_of_adj`,
  `SimpleGraph.SemigroupGraphProduct.of_mul_of_comm`,
  `SimpleGraph.SemigroupGraphProduct.hom_ext`, `SimpleGraph.SemigroupGraphProduct.induction_on`,
  `SimpleGraph.SemigroupGraphProduct.retractHom_induceHom`,
  `SimpleGraph.SemigroupGraphProduct.induceHom_injective`: edge commutation, universal property,
  and injectivity of induced-subgraph homomorphisms.
* `SimpleGraph.SemigroupGraphProduct.toWithOne_injective`,
  `SimpleGraph.SemigroupGraphProduct.of_injective`: the Dandan–Gould embedding theorem and
  injectivity of every canonical vertex homomorphism.

## References

* A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups*, Vol. I–II, Mathematical
  Surveys 7, Amer. Math. Soc., 1961/1967, `doi:10.1090/surv/007.1`.
* J. M. Howie, *Fundamentals of Semigroup Theory*, London Math. Soc. Monographs, New Series 12,
  Oxford Univ. Press, 1995, `doi:10.1093/oso/9780198511946.001.0001`, ISBN 0-19-851194-9.
* E. A. Golubov, *Finite separability in semigroups*, Siberian Math. J. 11 (1971), 920–931.
* Y. Dandan and V. Gould, *On graph products of monoids*, J. Algebra 620 (2023), 113–156,
  `doi:10.1016/j.jalgebra.2022.12.012`.
* Jung Won Cho, Victoria Gould, Nik Ruškuc, Dandan Yang, *Graph products of residually finite
  monoids are residually finite*, arXiv:2403.13614 (2024) (source licensed under CC BY 4.0).

## Tags

semigroup, free product, graph product, WithOne, residual finiteness, Dandan-Gould embedding
-/

public section

namespace Semigroup

section CoprodI

variable {V : Type*}

/-- Defining relations `(v, x) * (v, y) = (v, x * y)` on `FreeSemigroup (Σ v, S v)` for the
indexed free product of semigroups `S : V → Type*`. -/
@[expose] def CoprodI.Rel (S : V → Type*) [∀ v, Semigroup (S v)] :
    Set (FreeSemigroup (Σ v, S v) × FreeSemigroup (Σ v, S v)) :=
  {p | ∃ (v : V) (x y : S v),
    p = (FreeSemigroup.of ⟨v, x⟩ * FreeSemigroup.of ⟨v, y⟩, FreeSemigroup.of ⟨v, x * y⟩)}

/-- Membership characterization for `CoprodI.Rel S`. -/
@[simp, grind =] theorem CoprodI.mem_rel_iff {S : V → Type*} [∀ v, Semigroup (S v)]
    {u w : FreeSemigroup (Σ v, S v)} :
    (u, w) ∈ CoprodI.Rel S ↔ ∃ (v : V) (x y : S v),
      u = FreeSemigroup.of ⟨v, x⟩ * FreeSemigroup.of ⟨v, y⟩ ∧ w = FreeSemigroup.of ⟨v, x * y⟩ := by
  simp [CoprodI.Rel, Prod.ext_iff]

/-- The indexed free product `Semigroup.CoprodI S` of a family of vertex semigroups `S : V → Type*`.
-/
@[expose] def CoprodI (S : V → Type*) [∀ v, Semigroup (S v)] : Type _ :=
  PresentedSemigroup (CoprodI.Rel S)

/-- Semigroup structure on `Semigroup.CoprodI S`. -/
instance CoprodI.instSemigroup (S : V → Type*) [∀ v, Semigroup (S v)] :
    Semigroup (CoprodI S) :=
  PresentedSemigroup.instSemigroup (CoprodI.Rel S)

namespace CoprodI

section UniversalProperty

variable {S : V → Type*} [∀ v, Semigroup (S v)]

/-- Canonical semigroup homomorphism `S v →ₙ* Semigroup.CoprodI S` from the `v`-th factor. -/
@[expose] def of (S : V → Type*) [∀ v, Semigroup (S v)] (v : V) : S v →ₙ* CoprodI S where
  toFun x := PresentedSemigroup.of (CoprodI.Rel S) ⟨v, x⟩
  map_mul' x y :=
    (PresentedSemigroup.mk_eq_mk_of_mem
      ((CoprodI.mem_rel_iff (S := S)).mpr ⟨v, x, y, rfl, rfl⟩)).symm

/-- Generator-and-multiplication induction principle for `Semigroup.CoprodI S`. -/
@[elab_as_elim] theorem induction_on {motive : CoprodI S → Prop} (q : CoprodI S)
    (of : ∀ v (x : S v), motive (CoprodI.of S v x))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive q := by
  induction q using PresentedSemigroup.inductionOn with
  | h w =>
    induction w using FreeSemigroup.recOnMul with
    | ih1 p => exact of p.1 p.2
    | ih2 p w _ ihw =>
      rw [map_mul, PresentedSemigroup.mk_of]
      exact mul _ _ (of p.1 p.2) ihw

section Hom

variable {T : Type*} [Semigroup T]

/-- Two semigroup homomorphisms out of `Semigroup.CoprodI S` agree iff they agree on `of S v`. -/
@[ext] theorem hom_ext {f₁ f₂ : CoprodI S →ₙ* T}
    (h : ∀ v, f₁.comp (of S v) = f₂.comp (of S v)) : f₁ = f₂ :=
  PresentedSemigroup.ext fun ⟨v, x⟩ ↦ DFunLike.congr_fun (h v) x

/-- Pointwise extensionality for semigroup homomorphisms out of `Semigroup.CoprodI S`. -/
theorem hom_ext' {f₁ f₂ : CoprodI S →ₙ* T}
    (h : ∀ v x, f₁ (of S v x) = f₂ (of S v x)) : f₁ = f₂ :=
  hom_ext fun v ↦ MulHom.ext (h v)

/-- Universal property of `Semigroup.CoprodI S`: a family of semigroup homomorphisms
`φ : ∀ v, S v →ₙ* T` extends uniquely to `Semigroup.CoprodI S →ₙ* T`. -/
@[expose] def lift (φ : ∀ v, S v →ₙ* T) : CoprodI S →ₙ* T :=
  PresentedSemigroup.lift (fun p : Σ v, S v ↦ φ p.1 p.2) fun _ _ hrel ↦ by
    obtain ⟨v, x, y, rfl, rfl⟩ := (CoprodI.mem_rel_iff (S := S)).mp hrel
    simp only [map_mul, FreeSemigroup.lift_of]

/-- Evaluating `CoprodI.lift φ` on a vertex element `of S v x` recovers `φ v x`. -/
@[simp, grind =] theorem lift_of (φ : ∀ v, S v →ₙ* T) (v : V) (x : S v) :
    lift φ (of S v x) = φ v x := rfl

/-- Precomposing `CoprodI.lift φ` with `of S v` recovers `φ v`. -/
@[simp] theorem lift_comp_of (φ : ∀ v, S v →ₙ* T) (v : V) :
    (lift φ).comp (of S v) = φ v :=
  MulHom.ext (lift_of φ v)

/-- Bundled equivalence form of the universal property of `Semigroup.CoprodI S`. -/
@[expose] def liftEquiv : (∀ v, S v →ₙ* T) ≃ (CoprodI S →ₙ* T) where
  toFun := lift
  invFun Φ v := Φ.comp (of S v)
  left_inv φ := funext fun v ↦ lift_comp_of φ v
  right_inv _ := hom_ext fun v ↦ lift_comp_of _ v

/-- Applying `CoprodI.liftEquiv` coincides with `CoprodI.lift`. -/
@[simp] theorem liftEquiv_apply (φ : ∀ v, S v →ₙ* T) : liftEquiv φ = lift φ := rfl

/-- The inverse of `CoprodI.liftEquiv` restricts a homomorphism along `of S v`. -/
@[simp] theorem liftEquiv_symm_apply (Φ : CoprodI S →ₙ* T) (v : V) :
    (liftEquiv (S := S)).symm Φ v = Φ.comp (of S v) := rfl

/-- Existence and uniqueness of the homomorphism induced by vertex semigroup homomorphisms. -/
theorem existsUnique_lift (φ : ∀ v, S v →ₙ* T) :
    ∃! Φ : CoprodI S →ₙ* T, ∀ v, Φ.comp (of S v) = φ v :=
  ⟨lift φ, lift_comp_of φ, fun _ hΦ ↦ hom_ext fun v ↦ (hΦ v).trans (lift_comp_of φ v).symm⟩

end Hom

/-- Functoriality of `Semigroup.CoprodI` with respect to a family of vertex semigroup
homomorphisms `φ : ∀ v, S₁ v →ₙ* S₂ v`. -/
@[expose] def map {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)] [∀ v, Semigroup (S₂ v)]
    (φ : ∀ v, S₁ v →ₙ* S₂ v) : CoprodI S₁ →ₙ* CoprodI S₂ :=
  lift fun v ↦ (of S₂ v).comp (φ v)

/-- Action of `CoprodI.map φ` on a factor generator `of S₁ v x`. -/
@[simp, grind =] theorem map_of {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)]
    [∀ v, Semigroup (S₂ v)] (φ : ∀ v, S₁ v →ₙ* S₂ v) (v : V) (x : S₁ v) :
    map φ (of S₁ v x) = of S₂ v (φ v x) := rfl

/-- Functorial isomorphism of indexed free products induced by vertex semigroup isomorphisms. -/
@[expose] def mapVertexEquiv {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)] [∀ v, Semigroup (S₂ v)]
    (e : ∀ v, S₁ v ≃* S₂ v) : CoprodI S₁ ≃* CoprodI S₂ :=
  MulHom.toMulEquiv
    (map fun v ↦ (e v).toMulHom)
    (map fun v ↦ (e v).symm.toMulHom)
    (by ext v x; simp) (by ext v x; simp)

/-- Action of `CoprodI.mapVertexEquiv e` on a factor generator `of S₁ v x`. -/
@[simp, grind =] theorem mapVertexEquiv_of {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)]
    [∀ v, Semigroup (S₂ v)] (e : ∀ v, S₁ v ≃* S₂ v) (v : V) (x : S₁ v) :
    mapVertexEquiv e (of S₁ v x) = of S₂ v (e v x) := rfl

/-- The inverse of `CoprodI.mapVertexEquiv e` is induced by the inverse vertex isomorphisms. -/
@[simp] theorem mapVertexEquiv_symm {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)]
    [∀ v, Semigroup (S₂ v)] (e : ∀ v, S₁ v ≃* S₂ v) :
    (mapVertexEquiv e).symm = mapVertexEquiv fun v ↦ (e v).symm := rfl

end UniversalProperty

end CoprodI

end CoprodI

section WithOneResidualFiniteness

universe u

/-- Adjoining an identity element preserves and reflects residual finiteness of semigroups. -/
theorem isResiduallyFinite_withOne_iff {S : Type u} [Semigroup S] :
    IsResiduallyFinite (WithOne S) ↔ IsResiduallyFinite S := by
  refine ⟨fun h ↦ h.of_injective WithOne.coeMulHom WithOne.coe_injective, fun hS ↦ ?_⟩
  rw [isResiduallyFinite_iff_exists_hom]
  intro a b hab
  let toUnit : WithOne S →ₙ* WithOne PUnit.{1} :=
    (WithOne.lift
      { toFun := fun _ ↦ (PUnit.unit : WithOne PUnit.{1})
        map_mul' := fun _ _ ↦ rfl }).toMulHom
  cases a with
  | one =>
    cases b with
    | one => exact (hab rfl).elim
    | coe _ =>
      exact ⟨WithOne PUnit.{1}, inferInstance, Option.finite_iff.mpr inferInstance, toUnit,
        WithOne.one_ne_coe⟩
  | coe x =>
    cases b with
    | one =>
      exact ⟨WithOne PUnit.{1}, inferInstance, Option.finite_iff.mpr inferInstance, toUnit,
        WithOne.coe_ne_one⟩
    | coe y =>
      have hxy : x ≠ y := fun h ↦ hab (congrArg WithOne.coe h)
      obtain ⟨P, _, finP, φ, hφ⟩ := isResiduallyFinite_iff_exists_hom.mp hS x y hxy
      have : Finite P := finP
      exact ⟨WithOne P, inferInstance, Option.finite_iff.mpr inferInstance,
        (WithOne.mapMulHom φ).toMulHom, fun hEq ↦ hφ (WithOne.coe_injective hEq)⟩

end WithOneResidualFiniteness

end Semigroup

namespace SimpleGraph

section Defs

variable {V : Type*}

/-- Defining relations on `FreeSemigroup (Σ v, S v)` for the graph product of vertex semigroups
`S : V → Type*` over `Γ : SimpleGraph V`, consisting of intra-vertex multiplication
`(v, x) * (v, y) = (v, x * y)` and inter-vertex edge commutation
`(u, x) * (v, y) = (v, y) * (u, x)` for `Γ.Adj u v`. -/
@[expose] def SemigroupGraphProduct.presentationRels (Γ : SimpleGraph V) (S : V → Type*)
    [∀ v, Semigroup (S v)] :
    Set (FreeSemigroup (Σ v, S v) × FreeSemigroup (Σ v, S v)) :=
  {p | (∃ (v : V) (x y : S v),
      p = (FreeSemigroup.of ⟨v, x⟩ * FreeSemigroup.of ⟨v, y⟩, FreeSemigroup.of ⟨v, x * y⟩)) ∨
    (∃ (u v : V) (_ : Γ.Adj u v) (x : S u) (y : S v),
      p = (FreeSemigroup.of ⟨u, x⟩ * FreeSemigroup.of ⟨v, y⟩,
        FreeSemigroup.of ⟨v, y⟩ * FreeSemigroup.of ⟨u, x⟩))}

/-- Membership characterization for `SemigroupGraphProduct.presentationRels Γ S`. -/
@[simp, grind =] theorem SemigroupGraphProduct.mem_presentationRels_iff {Γ : SimpleGraph V}
    {S : V → Type*} [∀ v, Semigroup (S v)] {u w : FreeSemigroup (Σ v, S v)} :
    (u, w) ∈ SemigroupGraphProduct.presentationRels Γ S ↔
      (∃ (v : V) (x y : S v),
        u = FreeSemigroup.of ⟨v, x⟩ * FreeSemigroup.of ⟨v, y⟩ ∧ w = FreeSemigroup.of ⟨v, x * y⟩) ∨
      (∃ (v₁ v₂ : V) (_ : Γ.Adj v₁ v₂) (x : S v₁) (y : S v₂),
        u = FreeSemigroup.of ⟨v₁, x⟩ * FreeSemigroup.of ⟨v₂, y⟩ ∧
          w = FreeSemigroup.of ⟨v₂, y⟩ * FreeSemigroup.of ⟨v₁, x⟩) := by
  simp [SemigroupGraphProduct.presentationRels, Prod.ext_iff]

/-- The graph product `Γ.SemigroupGraphProduct S` of vertex semigroups `S : V → Type*` over a
simple graph `Γ : SimpleGraph V`. -/
@[expose] def SemigroupGraphProduct (Γ : SimpleGraph V) (S : V → Type*) [∀ v, Semigroup (S v)] :
    Type _ :=
  PresentedSemigroup (SemigroupGraphProduct.presentationRels Γ S)

/-- Semigroup structure on `SimpleGraph.SemigroupGraphProduct Γ S`. -/
instance SemigroupGraphProduct.instSemigroup (Γ : SimpleGraph V) (S : V → Type*)
    [∀ v, Semigroup (S v)] : Semigroup (SemigroupGraphProduct Γ S) :=
  PresentedSemigroup.instSemigroup (SemigroupGraphProduct.presentationRels Γ S)

end Defs

namespace SemigroupGraphProduct

section UniversalProperty

variable {V : Type*} {Γ : SimpleGraph V} {S : V → Type*} [∀ v, Semigroup (S v)]

/-- Canonical semigroup homomorphism `S v →ₙ* SemigroupGraphProduct Γ S` from the vertex semigroup
at `v`. -/
@[expose] def of (Γ : SimpleGraph V) (S : V → Type*) [∀ v, Semigroup (S v)] (v : V) :
    S v →ₙ* SemigroupGraphProduct Γ S where
  toFun x := PresentedSemigroup.of (presentationRels Γ S) ⟨v, x⟩
  map_mul' x y :=
    (PresentedSemigroup.mk_eq_mk_of_mem
      (mem_presentationRels_iff.mpr (Or.inl ⟨v, x, y, rfl, rfl⟩))).symm

/-- Elements coming from adjacent vertices commute in `SemigroupGraphProduct Γ S`. -/
theorem commute_of_adj {u v : V} (h : Γ.Adj u v) (x : S u) (y : S v) :
    Commute (of Γ S u x) (of Γ S v y) :=
  PresentedSemigroup.mk_eq_mk_of_mem
    (mem_presentationRels_iff.mpr (Or.inr ⟨u, v, h, x, y, rfl, rfl⟩))

/-- Multiplication of vertex images across an edge of `Γ` commutes. -/
theorem of_mul_of_comm {u v : V} (h : Γ.Adj u v) (x : S u) (y : S v) :
    of Γ S u x * of Γ S v y = of Γ S v y * of Γ S u x :=
  (commute_of_adj h x y).eq

/-- Generator-and-multiplication induction principle for `SemigroupGraphProduct Γ S`. -/
@[elab_as_elim] theorem induction_on {motive : SemigroupGraphProduct Γ S → Prop}
    (q : SemigroupGraphProduct Γ S)
    (of : ∀ v (x : S v), motive (SemigroupGraphProduct.of Γ S v x))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) : motive q := by
  induction q using PresentedSemigroup.inductionOn with
  | h w =>
    induction w using FreeSemigroup.recOnMul with
    | ih1 p => exact of p.1 p.2
    | ih2 p w _ ihw =>
      rw [map_mul, PresentedSemigroup.mk_of]
      exact mul _ _ (of p.1 p.2) ihw

section Hom

variable {T : Type*} [Semigroup T]

/-- Two semigroup homomorphisms out of `SemigroupGraphProduct Γ S` agree iff they agree on
`of Γ S v`. -/
@[ext] theorem hom_ext {f₁ f₂ : SemigroupGraphProduct Γ S →ₙ* T}
    (h : ∀ v, f₁.comp (of Γ S v) = f₂.comp (of Γ S v)) : f₁ = f₂ :=
  PresentedSemigroup.ext fun ⟨v, x⟩ ↦ DFunLike.congr_fun (h v) x

/-- Pointwise extensionality for semigroup homomorphisms out of `SemigroupGraphProduct Γ S`. -/
theorem hom_ext' {f₁ f₂ : SemigroupGraphProduct Γ S →ₙ* T}
    (h : ∀ v x, f₁ (of Γ S v x) = f₂ (of Γ S v x)) : f₁ = f₂ :=
  hom_ext fun v ↦ MulHom.ext (h v)

/-- Universal property of `SemigroupGraphProduct Γ S`: vertex semigroup homomorphisms
`φ v : S v →ₙ* T` commuting across edges of `Γ` descend to `SemigroupGraphProduct Γ S →ₙ* T`. -/
@[expose] def lift (φ : ∀ v, S v →ₙ* T)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : S u) (y : S v), Commute (φ u x) (φ v y)) :
    SemigroupGraphProduct Γ S →ₙ* T :=
  PresentedSemigroup.lift (fun p : Σ v, S v ↦ φ p.1 p.2) fun _ _ hrel ↦ by
    rcases mem_presentationRels_iff.mp hrel with
      ⟨v, x, y, rfl, rfl⟩ | ⟨u, v, hadj, x, y, rfl, rfl⟩
    · simp only [map_mul, FreeSemigroup.lift_of]
    · simp only [map_mul, FreeSemigroup.lift_of]
      exact (hφ hadj x y).eq

/-- Evaluating `SemigroupGraphProduct.lift φ hφ` on `of Γ S v x` recovers `φ v x`. -/
@[simp, grind =] theorem lift_of (φ : ∀ v, S v →ₙ* T)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : S u) (y : S v), Commute (φ u x) (φ v y))
    (v : V) (x : S v) : lift φ hφ (of Γ S v x) = φ v x := rfl

/-- Precomposing `SemigroupGraphProduct.lift φ hφ` with `of Γ S v` recovers `φ v`. -/
@[simp] theorem lift_comp_of (φ : ∀ v, S v →ₙ* T)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : S u) (y : S v), Commute (φ u x) (φ v y))
    (v : V) : (lift φ hφ).comp (of Γ S v) = φ v :=
  MulHom.ext (lift_of φ hφ v)

/-- Bundled equivalence form of the universal property of `SemigroupGraphProduct Γ S`. -/
@[expose] def liftEquiv :
    {φ : ∀ v, S v →ₙ* T //
      ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : S u) (y : S v), Commute (φ u x) (φ v y)} ≃
      (SemigroupGraphProduct Γ S →ₙ* T) where
  toFun φ := lift φ.val φ.property
  invFun Φ := ⟨fun v ↦ Φ.comp (of Γ S v),
    fun _ _ hadj x y ↦ by
      change Φ (of Γ S _ x) * Φ (of Γ S _ y) = Φ (of Γ S _ y) * Φ (of Γ S _ x)
      rw [← map_mul, ← map_mul, of_mul_of_comm hadj]⟩
  left_inv φ := Subtype.ext (funext fun v ↦ lift_comp_of φ.val φ.property v)
  right_inv _ := hom_ext fun v ↦ lift_comp_of _ _ v

/-- Applying `SemigroupGraphProduct.liftEquiv` coincides with `SemigroupGraphProduct.lift`. -/
@[simp] theorem liftEquiv_apply
    (φ : {φ : ∀ v, S v →ₙ* T //
      ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : S u) (y : S v), Commute (φ u x) (φ v y)}) :
    liftEquiv φ = lift φ.val φ.property := rfl

/-- The inverse of `SemigroupGraphProduct.liftEquiv` restricts a homomorphism along `of Γ S v`. -/
@[simp] theorem liftEquiv_symm_apply_coe (Φ : SemigroupGraphProduct Γ S →ₙ* T) (v : V) :
    ((liftEquiv (Γ := Γ) (S := S)).symm Φ).val v = Φ.comp (of Γ S v) := rfl

/-- Existence and uniqueness of the homomorphism induced by edge-commuting vertex maps. -/
theorem existsUnique_lift (φ : ∀ v, S v →ₙ* T)
    (hφ : ∀ ⦃u v : V⦄, Γ.Adj u v → ∀ (x : S u) (y : S v), Commute (φ u x) (φ v y)) :
    ∃! Φ : SemigroupGraphProduct Γ S →ₙ* T, ∀ v, Φ.comp (of Γ S v) = φ v :=
  ⟨lift φ hφ, lift_comp_of φ hφ, fun _ hΦ ↦ hom_ext fun v ↦ (hΦ v).trans (lift_comp_of φ hφ v).symm⟩

end Hom

/-- Monotonicity of semigroup graph products with respect to subgraph inclusion `Γ₁ ≤ Γ₂`. -/
@[expose] def monoHom {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) :
    SemigroupGraphProduct Γ₁ S →ₙ* SemigroupGraphProduct Γ₂ S :=
  lift (fun v ↦ of Γ₂ S v) fun _ _ hadj x y ↦ commute_of_adj (h hadj) x y

/-- Action of `monoHom h` on a vertex generator `of Γ₁ S v x`. -/
@[simp, grind =] theorem monoHom_of {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ ≤ Γ₂) (v : V) (x : S v) :
    monoHom h (of Γ₁ S v x) = of Γ₂ S v x := rfl

/-- Functoriality of `SemigroupGraphProduct` with respect to a family of vertex semigroup
homomorphisms `φ : ∀ v, S₁ v →ₙ* S₂ v`. -/
@[expose] def map {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)] [∀ v, Semigroup (S₂ v)]
    (φ : ∀ v, S₁ v →ₙ* S₂ v) : SemigroupGraphProduct Γ S₁ →ₙ* SemigroupGraphProduct Γ S₂ :=
  lift (fun v ↦ (of Γ S₂ v).comp (φ v)) fun _ _ hadj x y ↦
    commute_of_adj hadj (φ _ x) (φ _ y)

/-- Action of `SemigroupGraphProduct.map φ` on a vertex generator `of Γ S₁ v x`. -/
@[simp, grind =] theorem map_of {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)]
    [∀ v, Semigroup (S₂ v)] (φ : ∀ v, S₁ v →ₙ* S₂ v) (v : V) (x : S₁ v) :
    map (Γ := Γ) φ (of Γ S₁ v x) = of Γ S₂ v (φ v x) := rfl

/-- Functorial isomorphism of semigroup graph products induced by vertex semigroup isomorphisms. -/
@[expose] def mapVertexEquiv {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)] [∀ v, Semigroup (S₂ v)]
    (e : ∀ v, S₁ v ≃* S₂ v) : SemigroupGraphProduct Γ S₁ ≃* SemigroupGraphProduct Γ S₂ :=
  MulHom.toMulEquiv
    (map (Γ := Γ) fun v ↦ (e v).toMulHom)
    (map (Γ := Γ) fun v ↦ (e v).symm.toMulHom)
    (by ext v x; simp) (by ext v x; simp)

/-- Action of `SemigroupGraphProduct.mapVertexEquiv e` on a vertex generator `of Γ S₁ v x`. -/
@[simp, grind =] theorem mapVertexEquiv_of {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)]
    [∀ v, Semigroup (S₂ v)] (e : ∀ v, S₁ v ≃* S₂ v) (v : V) (x : S₁ v) :
    mapVertexEquiv (Γ := Γ) e (of Γ S₁ v x) = of Γ S₂ v (e v x) := rfl

/-- The inverse of `SemigroupGraphProduct.mapVertexEquiv e` is induced by the inverse vertex
isomorphisms. -/
@[simp] theorem mapVertexEquiv_symm {S₁ S₂ : V → Type*} [∀ v, Semigroup (S₁ v)]
    [∀ v, Semigroup (S₂ v)] (e : ∀ v, S₁ v ≃* S₂ v) :
    (mapVertexEquiv (Γ := Γ) e).symm = mapVertexEquiv (Γ := Γ) fun v ↦ (e v).symm := rfl

end UniversalProperty

section SpecializationsAndSubgraphs

variable {V : Type*} (Γ : SimpleGraph V) (S : V → Type*) [∀ v, Semigroup (S v)]

/-- Over the edgeless graph `⊥`, `SemigroupGraphProduct ⊥ S` is canonically isomorphic to the
indexed free product `Semigroup.CoprodI S`. -/
@[expose] def botEquivCoprodI :
    (⊥ : SimpleGraph V).SemigroupGraphProduct S ≃* Semigroup.CoprodI S :=
  MulHom.toMulEquiv
    (lift (Semigroup.CoprodI.of S) fun _ _ hadj _ _ ↦ ((SimpleGraph.bot_adj _ _).mp hadj).elim)
    (Semigroup.CoprodI.lift (of (⊥ : SimpleGraph V) S))
    (by ext v x; simp)
    (by ext v x; simp)

/-- Action of `botEquivCoprodI S` on a vertex generator `of ⊥ S v x`. -/
@[simp, grind =] theorem botEquivCoprodI_of (v : V) (x : S v) :
    botEquivCoprodI S (of (⊥ : SimpleGraph V) S v x) = Semigroup.CoprodI.of S v x := rfl

/-- Action of `(botEquivCoprodI S).symm` on a factor generator `Semigroup.CoprodI.of S v x`. -/
@[simp, grind =] theorem botEquivCoprodI_symm_of (v : V) (x : S v) :
    (botEquivCoprodI S).symm (Semigroup.CoprodI.of S v x) = of (⊥ : SimpleGraph V) S v x := rfl

/-- Canonical homomorphism induced by the full subgraph on `U : Set V`. -/
@[expose] def induceHom (U : Set V) :
    SemigroupGraphProduct (SimpleGraph.induce U Γ) (fun u : U ↦ S u) →ₙ*
      SemigroupGraphProduct Γ S :=
  lift (fun u : U ↦ of Γ S u.val) fun _ _ hadj x y ↦ commute_of_adj (Γ := Γ) (S := S) hadj x y

/-- Action of `induceHom Γ S U` on an induced-subgraph vertex generator. -/
@[simp, grind =] theorem induceHom_of (U : Set V) (u : U) (x : S u) :
    induceHom Γ S U (of (SimpleGraph.induce U Γ) (fun w : U ↦ S w) u x) = of Γ S u.val x := rfl

/-- Canonical split retraction onto `WithOne` of the induced-subgraph product over `U : Set V`,
sending `v ∈ U` to the induced vertex generator and `w ∉ U` to `1`. -/
@[expose] noncomputable def retractHom (U : Set V) :
    SemigroupGraphProduct Γ S →ₙ*
      WithOne (SemigroupGraphProduct (SimpleGraph.induce U Γ) (fun u : U ↦ S u)) := by
  classical
  exact lift
    (fun v ↦
      { toFun := fun x ↦
          if hv : v ∈ U then
            (of (SimpleGraph.induce U Γ) (fun u : U ↦ S u) ⟨v, hv⟩ x : WithOne _)
          else 1
        map_mul' := fun x y ↦ by
          by_cases hv : v ∈ U
          · simp [hv, map_mul, WithOne.coe_mul]
          · simp [hv] })
    fun u v hadj x y ↦ by
      by_cases hu : u ∈ U
      · by_cases hv : v ∈ U
        · simp only [MulHom.coe_mk, hu, hv, ↓reduceDIte]
          rw [commute_iff_eq, ← WithOne.coe_mul, ← WithOne.coe_mul,
            of_mul_of_comm (Γ := SimpleGraph.induce U Γ) (S := fun w : U ↦ S w)
              (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj x y]
        · simp [hu, hv]
      · simp [hu]

/-- Action of `retractHom Γ S U` on a vertex generator at `u ∈ U`. -/
@[simp, grind =] theorem retractHom_of_mem {U : Set V} {u : V} (hu : u ∈ U) (x : S u) :
    retractHom Γ S U (of Γ S u x) =
      (of (SimpleGraph.induce U Γ) (fun w : U ↦ S w) ⟨u, hu⟩ x : WithOne _) := by
  dsimp only [retractHom]; rw [lift_of (Γ := Γ)]; simp [hu]

/-- Action of `retractHom Γ S U` on a vertex generator at `w ∉ U`. -/
@[simp, grind =] theorem retractHom_of_notMem {U : Set V} {w : V} (hw : w ∉ U) (x : S w) :
    retractHom Γ S U (of Γ S w x) = 1 := by
  dsimp only [retractHom]; rw [lift_of (Γ := Γ)]; simp [hw]

/-- Composing `retractHom Γ S U` with `induceHom Γ S U` yields the canonical embedding into
`WithOne`. -/
@[simp] theorem retractHom_comp_induceHom (U : Set V) :
    (retractHom Γ S U).comp (induceHom Γ S U) = WithOne.coeMulHom := by
  ext u x; simp

/-- Pointwise left-inverse law for `retractHom Γ S U` and `induceHom Γ S U`. -/
@[simp, grind =] theorem retractHom_induceHom (U : Set V)
    (x : SemigroupGraphProduct (SimpleGraph.induce U Γ) (fun u : U ↦ S u)) :
    retractHom Γ S U (induceHom Γ S U x) = (x : WithOne _) :=
  DFunLike.congr_fun (retractHom_comp_induceHom Γ S U) x

/-- The canonical homomorphism `induceHom Γ S U` is injective. -/
theorem induceHom_injective (U : Set V) : Function.Injective (induceHom Γ S U) := by
  intro x y hxy
  have hret := congrArg (retractHom Γ S U) hxy
  rw [retractHom_induceHom, retractHom_induceHom] at hret
  exact WithOne.coe_injective hret

end SpecializationsAndSubgraphs

section DandanGouldEmbedding

variable {V : Type*} (Γ : SimpleGraph V) (S : V → Type*) [∀ v, Semigroup (S v)]

/-- Canonical Dandan–Gould homomorphism from `SemigroupGraphProduct Γ S` into
`MonoidGraphProduct Γ (fun v ↦ WithOne (S v))`. -/
@[expose] def toWithOne :
    SemigroupGraphProduct Γ S →ₙ* MonoidGraphProduct Γ (fun v ↦ WithOne (S v)) :=
  lift
    (fun v ↦ (MonoidGraphProduct.of Γ (fun w ↦ WithOne (S w)) v).toMulHom.comp WithOne.coeMulHom)
    fun _ _ hadj x y ↦
      MonoidGraphProduct.commute_of_adj (Γ := Γ) (M := fun w ↦ WithOne (S w)) hadj
        (x : WithOne (S _)) (y : WithOne (S _))

/-- Action of `toWithOne Γ S` on a vertex generator `of Γ S v x`. -/
@[simp, grind =] theorem toWithOne_of (v : V) (x : S v) :
    toWithOne Γ S (of Γ S v x) =
      MonoidGraphProduct.of Γ (fun w ↦ WithOne (S w)) v (x : WithOne (S v)) := rfl

private def mulLeftEnd {M : Type*} [Monoid M] (m : M) : Function.End M := fun y ↦ m * y

private def withOneStepHom (v : V) :
    WithOne (S v) →* Function.End (WithOne (SemigroupGraphProduct Γ S)) :=
  WithOne.lift
    { toFun := fun x ↦ mulLeftEnd (of Γ S v x : WithOne (SemigroupGraphProduct Γ S))
      map_mul' := fun x y ↦ by
        funext z
        change ((of Γ S v (x * y) : SemigroupGraphProduct Γ S) : WithOne _) * z =
          ((of Γ S v x : SemigroupGraphProduct Γ S) : WithOne _) *
            (((of Γ S v y : SemigroupGraphProduct Γ S) : WithOne _) * z)
        rw [map_mul, WithOne.coe_mul, mul_assoc] }

private lemma commute_withOneStepHom_of_adj {u v : V} (hadj : Γ.Adj u v)
    (a : WithOne (S u)) (b : WithOne (S v)) :
    Commute (withOneStepHom Γ S u a) (withOneStepHom Γ S v b) := by
  cases a with
  | one =>
    rw [map_one]
    exact Commute.one_left _
  | coe x =>
    cases b with
    | one =>
      rw [map_one]
      exact Commute.one_right _
    | coe y =>
      rw [commute_iff_eq]
      funext z
      change ((of Γ S u x : SemigroupGraphProduct Γ S) : WithOne _) *
          (((of Γ S v y : SemigroupGraphProduct Γ S) : WithOne _) * z) =
        ((of Γ S v y : SemigroupGraphProduct Γ S) : WithOne _) *
          (((of Γ S u x : SemigroupGraphProduct Γ S) : WithOne _) * z)
      rw [← mul_assoc, ← mul_assoc, ← WithOne.coe_mul, ← WithOne.coe_mul,
        of_mul_of_comm hadj x y]

private def withOneActionHom :
    MonoidGraphProduct Γ (fun v ↦ WithOne (S v)) →*
      Function.End (WithOne (SemigroupGraphProduct Γ S)) :=
  MonoidGraphProduct.lift (withOneStepHom Γ S) fun _ _ hadj a b ↦
    commute_withOneStepHom_of_adj Γ S hadj a b

private lemma withOneActionHom_toWithOne (g : SemigroupGraphProduct Γ S)
    (z : WithOne (SemigroupGraphProduct Γ S)) :
    withOneActionHom Γ S (toWithOne Γ S g) z =
      (g : WithOne (SemigroupGraphProduct Γ S)) * z := by
  induction g using induction_on generalizing z with
  | of v x =>
    rw [toWithOne_of]
    change withOneStepHom Γ S v (x : WithOne (S v)) z = _
    rfl
  | mul g₁ g₂ ih₁ ih₂ =>
    rw [map_mul, map_mul]
    change withOneActionHom Γ S (toWithOne Γ S g₁)
      (withOneActionHom Γ S (toWithOne Γ S g₂) z) = _
    rw [ih₂, ih₁, WithOne.coe_mul, mul_assoc]

/-- **Dandan–Gould Embedding Theorem**: the canonical homomorphism `toWithOne Γ S` from a
semigroup graph product into the monoid graph product of the `WithOne`-completions is injective. -/
theorem toWithOne_injective : Function.Injective (toWithOne Γ S) := by
  intro g₁ g₂ hEq
  have hact := congrArg (fun m ↦ withOneActionHom Γ S m 1) hEq
  rw [withOneActionHom_toWithOne, withOneActionHom_toWithOne, mul_one, mul_one] at hact
  exact WithOne.coe_injective hact

/-- Every canonical vertex homomorphism `of Γ S v : S v →ₙ* SemigroupGraphProduct Γ S` is
injective. -/
theorem of_injective (v : V) : Function.Injective (of Γ S v) := fun x y hxy ↦ by
  have h1 :
      MonoidGraphProduct.of Γ (fun w ↦ WithOne (S w)) v (x : WithOne (S v)) =
        MonoidGraphProduct.of Γ (fun w ↦ WithOne (S w)) v (y : WithOne (S v)) := by
    simpa [toWithOne_of] using congrArg (toWithOne Γ S) hxy
  exact WithOne.coe_injective
    (MonoidGraphProduct.of_injective Γ (fun w ↦ WithOne (S w)) v h1)

/-- Injectivity equivalence for `SemigroupGraphProduct.of Γ S v`. -/
@[simp, grind =] theorem of_inj {v : V} {x y : S v} : of Γ S v x = of Γ S v y ↔ x = y :=
  (of_injective Γ S v).eq_iff

/-- If some vertex semigroup `S v` is nontrivial, then `SemigroupGraphProduct Γ S` is nontrivial. -/
theorem nontrivial_of_nontrivial (v : V) [Nontrivial (S v)] :
    Nontrivial (SemigroupGraphProduct Γ S) :=
  (of_injective Γ S v).nontrivial

end DandanGouldEmbedding

end SemigroupGraphProduct

end SimpleGraph

namespace Semigroup.CoprodI

variable {V : Type*} (S : V → Type*) [∀ v, Semigroup (S v)]

/-- Every canonical vertex homomorphism `Semigroup.CoprodI.of S v : S v →ₙ* Semigroup.CoprodI S`
is injective. -/
theorem of_injective (v : V) : Function.Injective (of S v) := fun x y hxy ↦ by
  have h1 :
      SimpleGraph.SemigroupGraphProduct.of (⊥ : SimpleGraph V) S v x =
        SimpleGraph.SemigroupGraphProduct.of (⊥ : SimpleGraph V) S v y := by
    simpa [SimpleGraph.SemigroupGraphProduct.botEquivCoprodI_symm_of] using
      congrArg (SimpleGraph.SemigroupGraphProduct.botEquivCoprodI S).symm hxy
  exact SimpleGraph.SemigroupGraphProduct.of_injective (⊥ : SimpleGraph V) S v h1

/-- Injectivity equivalence for `Semigroup.CoprodI.of S v`. -/
@[simp, grind =] theorem of_inj {v : V} {x y : S v} : of S v x = of S v y ↔ x = y :=
  (of_injective S v).eq_iff

/-- If some vertex semigroup `S v` is nontrivial, then `Semigroup.CoprodI S` is nontrivial. -/
theorem nontrivial_of_nontrivial (v : V) [Nontrivial (S v)] : Nontrivial (CoprodI S) :=
  (of_injective S v).nontrivial

end Semigroup.CoprodI
