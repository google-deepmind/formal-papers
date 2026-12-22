/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
public import TauCeti.LinearAlgebra.LinearPMap.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Essentially Self-Adjoint and Semibounded Unbounded Operators

Theory of essential self-adjointness, closability and double-adjoint closure identities, maximality
of self-adjoint partial linear maps over general `RCLike` scalar fields, semiboundedness (lower
bounds and nonnegativity), and invariance under unitary conjugation and bounded self-adjoint
perturbations.

## Main declarations

* `LinearPMap.IsEssentiallySelfAdjoint`, `LinearPMap.HasUniqueSelfAdjointExtension`,
  `LinearPMap.HasLowerBound`, `LinearPMap.IsNonnegative`: core predicates with `_def`, `_iff`, and
  real-scalar API (`le_re_inner`, `le_inner_real`, `hasLowerBound_real_iff`, `isNonnegative_iff`,
  `isNonnegative_iff_real`).
* `Submodule.adjoint_topologicalClosure`, `LinearPMap.dense_closure_domain`,
  `LinearPMap.IsFormalAdjoint.mono`, `LinearPMap.IsFormalAdjoint.isClosable`,
  `LinearPMap.IsFormalAdjoint.closure`, `LinearPMap.IsClosable.adjoint_closure`,
  `LinearPMap.isClosable_iff_dense_adjoint_domain`: closability and closure–adjoint theory.
* `LinearPMap.IsClosable.isSelfAdjoint_closure_iff_isSelfAdjoint_adjoint`,
  `LinearPMap.isSelfAdjoint_closure_iff_isSelfAdjoint_adjoint`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint`,
  `LinearPMap.isEssentiallySelfAdjoint_iff_closure_eq_adjoint`,
  `IsSelfAdjoint.isEssentiallySelfAdjoint`: essential self-adjointness criteria.
* `LinearPMap.IsEssentiallySelfAdjoint.eq_closure_of_le_of_isSelfAdjoint`,
  `LinearPMap.IsEssentiallySelfAdjoint.hasUniqueSelfAdjointExtension`,
  `LinearPMap.IsEssentiallySelfAdjoint.of_le_of_le_closure`,
  `LinearPMap.IsEssentiallySelfAdjoint.of_le_of_isFormalAdjoint`: unique self-adjoint extension
  and symmetric intermediate extensions.
* `LinearPMap.isFormalAdjoint_conj_iff`, `LinearPMap.hasLowerBound_conj_iff`,
  `LinearPMap.isNonnegative_conj_iff`, `LinearPMap.isEssentiallySelfAdjoint_conj_iff`,
  `LinearPMap.hasUniqueSelfAdjointExtension_conj_iff`, `LinearPMap.isClosed_add_toPMap_top_iff`,
  `LinearPMap.isClosable_add_toPMap_top_iff`, `LinearPMap.closure_add_toPMap_top`,
  `LinearPMap.IsEssentiallySelfAdjoint.add_bounded`,
  `LinearPMap.isEssentiallySelfAdjoint_add_bounded_iff`: unitary conjugation (via `LinearPMap.conj`)
  and bounded-perturbation invariance.
* `LinearPMap.HasLowerBound.mono`, `LinearPMap.HasLowerBound.of_le`,
  `LinearPMap.HasLowerBound.closure`, `LinearPMap.HasLowerBound.add`,
  `LinearPMap.HasLowerBound.add_bounded`, `LinearPMap.isNonnegative_zero`,
  `LinearPMap.isEssentiallySelfAdjoint_zero`, `LinearPMap.hasUniqueSelfAdjointExtension_zero`,
  `LinearPMap.exists_isEssentiallySelfAdjoint_euclideanSpace`,
  `LinearPMap.exists_not_isEssentiallySelfAdjoint_euclideanSpace`,
  `LinearPMap.exists_hasLowerBound_euclideanSpace`,
  `LinearPMap.exists_not_hasLowerBound_euclideanSpace`: lower-bound calculus and nontrivial
  witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VIII.
* J. Weidmann, *Linear Operators in Hilbert Spaces*, Springer (1980), Chapter 5.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 3.
* Naomichi Hatano, *What is the resonant state in open quantum systems?*, arXiv:2106.15068
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace LinearPMap

/-! ### Graph closure and submodule adjoint -/

namespace Submodule

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Taking the topological closure of a submodule of `E × F` does not change its adjoint. -/
theorem adjoint_topologicalClosure (g : Submodule 𝕜 (E × F)) :
    g.topologicalClosure.adjoint = g.adjoint := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_adjoint_iff] at hx ⊢
    exact fun a b hab ↦ hx a b (g.le_topologicalClosure hab)
  · rw [mem_adjoint_iff] at hx ⊢
    let Φ : E × F → 𝕜 := fun p ↦ ⟪p.2, x.1⟫_𝕜 - ⟪p.1, x.2⟫_𝕜
    have hΦ : Continuous Φ :=
      (continuous_snd.inner continuous_const).sub (continuous_fst.inner continuous_const)
    have hcl : closure (g : Set (E × F)) ⊆ Φ ⁻¹' {0} :=
      closure_minimal (fun ⟨a, b⟩ hab ↦ hx a b hab) (isClosed_singleton.preimage hΦ)
    intro a b hab
    exact Set.mem_singleton_iff.mp (hcl (by rwa [← Submodule.topologicalClosure_coe]))

end Submodule

namespace LinearPMap

/-! ### Definitions -/

section Definitions

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A partial linear map `T` on a Hilbert space is *essentially self-adjoint* if it is densely
defined, closable, and its closure `T.closure` is self-adjoint. -/
def IsEssentiallySelfAdjoint [CompleteSpace H] (T : H →ₗ.[𝕜] H) : Prop :=
  Dense (T.domain : Set H) ∧ T.IsClosable ∧ IsSelfAdjoint T.closure

theorem isEssentiallySelfAdjoint_def [CompleteSpace H] (T : H →ₗ.[𝕜] H) :
    T.IsEssentiallySelfAdjoint ↔
      Dense (T.domain : Set H) ∧ T.IsClosable ∧ IsSelfAdjoint T.closure := Iff.rfl

theorem IsEssentiallySelfAdjoint.dense_domain [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) : Dense (T.domain : Set H) := hT.1

theorem IsEssentiallySelfAdjoint.isClosable [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) : T.IsClosable := hT.2.1

theorem IsEssentiallySelfAdjoint.isSelfAdjoint_closure [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) : IsSelfAdjoint T.closure := hT.2.2

/-- A partial linear map `T` on a Hilbert space has a *unique self-adjoint extension* if there is a
unique self-adjoint partial linear map `A` with `T ≤ A`. -/
def HasUniqueSelfAdjointExtension [CompleteSpace H] (T : H →ₗ.[𝕜] H) : Prop :=
  ∃! A : H →ₗ.[𝕜] H, T ≤ A ∧ IsSelfAdjoint A

theorem hasUniqueSelfAdjointExtension_def [CompleteSpace H] (T : H →ₗ.[𝕜] H) :
    T.HasUniqueSelfAdjointExtension ↔ ∃! A : H →ₗ.[𝕜] H, T ≤ A ∧ IsSelfAdjoint A := Iff.rfl

/-- A partial linear map `T` is *bounded below* by `γ : ℝ` if
`γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜` for every `x` in its domain. -/
def HasLowerBound (T : H →ₗ.[𝕜] H) (γ : ℝ) : Prop :=
  ∀ x : T.domain, γ * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜

theorem hasLowerBound_def (T : H →ₗ.[𝕜] H) (γ : ℝ) :
    T.HasLowerBound γ ↔ ∀ x : T.domain, γ * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜 := Iff.rfl

theorem HasLowerBound.le_re_inner {T : H →ₗ.[𝕜] H} {γ : ℝ} (hT : T.HasLowerBound γ)
    (x : T.domain) : γ * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜 := hT x

/-- A partial linear map `T` is *nonnegative* if `T.HasLowerBound 0`. -/
def IsNonnegative (T : H →ₗ.[𝕜] H) : Prop := T.HasLowerBound 0

theorem isNonnegative_def (T : H →ₗ.[𝕜] H) : T.IsNonnegative ↔ T.HasLowerBound 0 := Iff.rfl

theorem isNonnegative_iff (T : H →ₗ.[𝕜] H) :
    T.IsNonnegative ↔ ∀ x : T.domain, 0 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜 := by
  simp only [isNonnegative_def, hasLowerBound_def, zero_mul]

theorem IsNonnegative.re_inner_nonneg {T : H →ₗ.[𝕜] H} (hT : T.IsNonnegative) (x : T.domain) :
    0 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜 := (isNonnegative_iff T).mp hT x

/-- Every operator with a nonnegative lower bound is nonnegative. -/
theorem HasLowerBound.isNonnegative {T : H →ₗ.[𝕜] H} {γ : ℝ} (hT : T.HasLowerBound γ)
    (hγ : 0 ≤ γ) : T.IsNonnegative := fun x ↦ by
  simpa only [zero_mul] using (mul_nonneg hγ (sq_nonneg _)).trans (hT x)

end Definitions

section RealDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem HasLowerBound.le_inner_real {T : H →ₗ.[ℝ] H} {γ : ℝ} (hT : T.HasLowerBound γ)
    (x : T.domain) : γ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), T x⟫_ℝ := hT x

theorem hasLowerBound_real_iff (T : H →ₗ.[ℝ] H) (γ : ℝ) :
    T.HasLowerBound γ ↔ ∀ x : T.domain, γ * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), T x⟫_ℝ := Iff.rfl

theorem isNonnegative_iff_real (T : H →ₗ.[ℝ] H) :
    T.IsNonnegative ↔ ∀ x : T.domain, 0 ≤ ⟪(x : H), T x⟫_ℝ := isNonnegative_iff T

theorem IsNonnegative.inner_nonneg_real {T : H →ₗ.[ℝ] H} (hT : T.IsNonnegative) (x : T.domain) :
    0 ≤ ⟪(x : H), T x⟫_ℝ := (isNonnegative_iff_real T).mp hT x

end RealDefinitions

/-! ### Closability and closure–adjoint theory -/

section TopologicalClosure

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [AddCommGroup F]
  [Module R E] [Module R F] [TopologicalSpace E] [TopologicalSpace F]
  [ContinuousAdd E] [ContinuousAdd F] [TopologicalSpace R] [ContinuousSMul R E]
  [ContinuousSMul R F]

private theorem graph_closure_subset_closure_graph (f : E →ₗ.[R] F) :
    (f.closure.graph : Set (E × F)) ⊆ _root_.closure (f.graph : Set (E × F)) := by
  by_cases hf : f.IsClosable
  · rw [← hf.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
  · rw [closure_def' hf]; exact subset_closure

/-- If `f` has dense domain, then so does its closure. -/
theorem dense_closure_domain {f : E →ₗ.[R] F} (hf : Dense (f.domain : Set E)) :
    Dense (f.closure.domain : Set E) := hf.mono f.le_closure.1

private theorem isClosable_and_closure_of_iso {E' F' : Type*} [AddCommGroup E'] [AddCommGroup F']
    [Module R E'] [Module R F'] [TopologicalSpace E'] [TopologicalSpace F']
    [ContinuousAdd E'] [ContinuousAdd F'] [ContinuousSMul R E'] [ContinuousSMul R F']
    (φ : (E →ₗ.[R] F) → (E' →ₗ.[R] F')) (ψ : (E' →ₗ.[R] F') → (E →ₗ.[R] F))
    (hψφ : ∀ T, ψ (φ T) = T) (hφψ : ∀ S, φ (ψ S) = S)
    (hφle : ∀ {T S}, T ≤ S → φ T ≤ φ S) (hψle : ∀ {T S}, T ≤ S → ψ T ≤ ψ S)
    (hφcl : ∀ T, T.IsClosed → (φ T).IsClosed) (hψcl : ∀ S, S.IsClosed → (ψ S).IsClosed)
    (T : E →ₗ.[R] F) : ((φ T).IsClosable ↔ T.IsClosable) ∧ (φ T).closure = φ T.closure := by
  have hiff : (φ T).IsClosable ↔ T.IsClosable := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨G, hGcl, hTG⟩ := isClosable_iff_exists_closed_extension.mp h
      exact isClosable_iff_exists_closed_extension.mpr
        ⟨ψ G, hψcl G hGcl, by simpa only [hψφ] using hψle hTG⟩
    · obtain ⟨G, hGcl, hTG⟩ := isClosable_iff_exists_closed_extension.mp h
      exact isClosable_iff_exists_closed_extension.mpr ⟨φ G, hφcl G hGcl, hφle hTG⟩
  refine ⟨hiff, ?_⟩
  by_cases hT : T.IsClosable
  · refine le_antisymm ?_ ?_
    · have hcl : (φ T.closure).IsClosed := hφcl T.closure hT.closure_isClosed
      simpa only [hcl.closure_eq] using hcl.isClosable.closure_mono (hφle T.le_closure)
    · have hDcl : (ψ (φ T).closure).IsClosed := hψcl _ (hiff.mpr hT).closure_isClosed
      have hTD : T ≤ ψ (φ T).closure := by simpa only [hψφ] using hψle (φ T).le_closure
      have hTcD : T.closure ≤ ψ (φ T).closure := by
        simpa only [hDcl.closure_eq] using hDcl.isClosable.closure_mono hTD
      simpa only [hφψ] using hφle hTcD
  · rw [closure_def' (by rwa [hiff]), closure_def' hT]

end TopologicalClosure

section ClosureAdjoint

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Formal adjointness is inherited by restrictions to smaller operators. -/
theorem IsFormalAdjoint.mono {T₁ S₁ : E →ₗ.[𝕜] F} {T₂ S₂ : F →ₗ.[𝕜] E}
    (h : S₁.IsFormalAdjoint S₂) (h₁ : T₁ ≤ S₁) (h₂ : T₂ ≤ S₂) : T₁.IsFormalAdjoint T₂ := by
  intro x y
  rw [h₁.2 (y := ⟨x, h₁.1 x.property⟩) rfl, h₂.2 (y := ⟨y, h₂.1 y.property⟩) rfl]
  exact h ⟨x, h₁.1 x.property⟩ ⟨y, h₂.1 y.property⟩

/-- If `T` has a densely defined formal adjoint `S`, then `T` is closable. In particular, every
densely defined symmetric operator is closable. -/
theorem IsFormalAdjoint.isClosable [CompleteSpace F] {T : E →ₗ.[𝕜] F} {S : F →ₗ.[𝕜] E}
    (h : T.IsFormalAdjoint S) (hS : Dense (S.domain : Set F)) : T.IsClosable :=
  isClosable_iff_exists_closed_extension.mpr ⟨S†, adjoint_isClosed hS, h.symm.le_adjoint hS⟩

/-- Formal adjointness passes to closures, without needing density or closability hypotheses. In
particular, the closure of a symmetric operator is symmetric. -/
theorem IsFormalAdjoint.closure {T : E →ₗ.[𝕜] F} {S : F →ₗ.[𝕜] E}
    (h : T.IsFormalAdjoint S) : T.closure.IsFormalAdjoint S.closure := by
  let Φ : (E × F) × (F × E) → 𝕜 := fun p ↦ ⟪p.1.2, p.2.1⟫_𝕜 - ⟪p.1.1, p.2.2⟫_𝕜
  have hΦ : Continuous Φ :=
    ((continuous_snd.comp continuous_fst).inner (continuous_fst.comp continuous_snd)).sub
      ((continuous_fst.comp continuous_fst).inner (continuous_snd.comp continuous_snd))
  have hsub : (T.graph : Set (E × F)) ×ˢ (S.graph : Set (F × E)) ⊆ Φ ⁻¹' {0} := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨hab, hcd⟩
    obtain ⟨x, rfl, rfl⟩ := T.mem_graph_iff.mp hab
    obtain ⟨y, rfl, rfl⟩ := S.mem_graph_iff.mp hcd
    exact sub_eq_zero.mpr (h x y)
  have hcl : _root_.closure (T.graph : Set (E × F)) ×ˢ _root_.closure (S.graph : Set (F × E)) ⊆
      Φ ⁻¹' {0} := by
    rw [← closure_prod_eq]
    exact closure_minimal hsub (isClosed_singleton.preimage hΦ)
  intro x y
  have hx : ((x : E), T.closure x) ∈ _root_.closure (T.graph : Set (E × F)) :=
    graph_closure_subset_closure_graph T (T.closure.mem_graph x)
  have hy : ((y : F), S.closure y) ∈ _root_.closure (S.graph : Set (F × E)) :=
    graph_closure_subset_closure_graph S (S.closure.mem_graph y)
  have hmem : Φ (((x : E), T.closure x), ((y : F), S.closure y)) ∈ ({0} : Set 𝕜) := hcl ⟨hx, hy⟩
  exact sub_eq_zero.mp (Set.mem_singleton_iff.mp hmem)

/-- A densely defined closable operator and its closure have the same adjoint. -/
theorem IsClosable.adjoint_closure [CompleteSpace E] {T : E →ₗ.[𝕜] F}
    (hc : T.IsClosable) (hT : Dense (T.domain : Set E)) : T.closure† = T† := by
  apply eq_of_eq_graph
  rw [adjoint_graph_eq_graph_adjoint (dense_closure_domain hT),
    ← hc.graph_closure_eq_closure_graph, Submodule.adjoint_topologicalClosure,
    adjoint_graph_eq_graph_adjoint hT]

/-- A densely defined operator between Hilbert spaces is closable iff its adjoint is densely
defined. -/
theorem isClosable_iff_dense_adjoint_domain [CompleteSpace E] [CompleteSpace F] {T : E →ₗ.[𝕜] F}
    (hT : Dense (T.domain : Set E)) : T.IsClosable ↔ Dense (T†.domain : Set F) :=
  ⟨dense_adjoint_domain, isClosable_of_dense_adjoint_domain hT⟩

end ClosureAdjoint

section EssentialCriteria

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- An essentially self-adjoint operator is formally self-adjoint (symmetric). -/
theorem IsEssentiallySelfAdjoint.isFormalAdjoint {T : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) : T.IsFormalAdjoint T :=
  hT.isSelfAdjoint_closure.isFormalAdjoint.mono T.le_closure T.le_closure

/-- For a densely defined closable operator, `T.closure` is self-adjoint iff `T†` is. -/
theorem IsClosable.isSelfAdjoint_closure_iff_isSelfAdjoint_adjoint {T : H →ₗ.[𝕜] H}
    (hc : T.IsClosable) (hT : Dense (T.domain : Set H)) :
    IsSelfAdjoint T.closure ↔ IsSelfAdjoint T† := by
  refine ⟨fun hcl ↦ ?_, fun hadj ↦ ?_⟩
  · have heq : T† = T.closure := (hc.adjoint_closure hT).symm.trans (isSelfAdjoint_def.mp hcl)
    rwa [heq]
  · have heq : T.closure = T† :=
      (adjoint_adjoint_eq_closure hc hT).symm.trans (isSelfAdjoint_def.mp hadj)
    rwa [heq]

/-- For a densely defined symmetric operator, `T.closure` is self-adjoint iff `T†` is. -/
theorem isSelfAdjoint_closure_iff_isSelfAdjoint_adjoint {T : H →ₗ.[𝕜] H}
    (hT : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) :
    IsSelfAdjoint T.closure ↔ IsSelfAdjoint T† :=
  (hsym.isClosable hT).isSelfAdjoint_closure_iff_isSelfAdjoint_adjoint hT

/-- A densely defined symmetric operator is essentially self-adjoint iff `T†` is self-adjoint. -/
theorem isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint {T : H →ₗ.[𝕜] H}
    (hT : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) :
    T.IsEssentiallySelfAdjoint ↔ IsSelfAdjoint T† := by
  have hc : T.IsClosable := hsym.isClosable hT
  rw [isEssentiallySelfAdjoint_def, and_iff_right hT, and_iff_right hc]
  exact hc.isSelfAdjoint_closure_iff_isSelfAdjoint_adjoint hT

/-- A densely defined symmetric operator is essentially self-adjoint iff `T.closure = T†`. -/
theorem isEssentiallySelfAdjoint_iff_closure_eq_adjoint {T : H →ₗ.[𝕜] H}
    (hT : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) :
    T.IsEssentiallySelfAdjoint ↔ T.closure = T† := by
  have hc : T.IsClosable := hsym.isClosable hT
  rw [isEssentiallySelfAdjoint_def, and_iff_right hT, and_iff_right hc, isSelfAdjoint_def,
    hc.adjoint_closure hT, eq_comm]

/-- The closure of an essentially self-adjoint operator equals its adjoint. -/
theorem IsEssentiallySelfAdjoint.closure_eq_adjoint {T : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) : T.closure = T† :=
  (isEssentiallySelfAdjoint_iff_closure_eq_adjoint hT.dense_domain hT.isFormalAdjoint).mp hT

/-- The adjoint of an essentially self-adjoint operator is self-adjoint. -/
theorem IsEssentiallySelfAdjoint.isSelfAdjoint_adjoint {T : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) : IsSelfAdjoint T† :=
  (isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hT.dense_domain hT.isFormalAdjoint).mp hT

/-- Every self-adjoint partial linear map is essentially self-adjoint. -/
theorem _root_.IsSelfAdjoint.isEssentiallySelfAdjoint {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A) :
    A.IsEssentiallySelfAdjoint :=
  ⟨hA.dense_domain, hA.isClosed.isClosable, by rwa [hA.isClosed.closure_eq]⟩

end EssentialCriteria

/-! ### Maximality of self-adjoint operators and uniqueness of extensions -/

section Maximality

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Any self-adjoint extension of an essentially self-adjoint operator equals its closure. -/
theorem IsEssentiallySelfAdjoint.eq_closure_of_le_of_isSelfAdjoint {T A : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) (hA : IsSelfAdjoint A) (hTA : T ≤ A) : A = T.closure := by
  have hle : T.closure ≤ A := by
    simpa only [hA.isClosed.closure_eq] using hA.isClosed.isClosable.closure_mono hTA
  exact (eq_of_le_of_isSelfAdjoint hT.isSelfAdjoint_closure hA hle).symm

/-- Any self-adjoint extension of an essentially self-adjoint operator equals its adjoint. -/
theorem IsEssentiallySelfAdjoint.eq_adjoint_of_le_of_isSelfAdjoint {T A : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) (hA : IsSelfAdjoint A) (hTA : T ≤ A) : A = T† :=
  (hT.eq_closure_of_le_of_isSelfAdjoint hA hTA).trans hT.closure_eq_adjoint

/-- Every essentially self-adjoint operator has a unique self-adjoint extension (`T.closure`). -/
theorem IsEssentiallySelfAdjoint.hasUniqueSelfAdjointExtension {T : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) : T.HasUniqueSelfAdjointExtension :=
  ⟨T.closure, ⟨T.le_closure, hT.isSelfAdjoint_closure⟩,
    fun _ ⟨hTA, hA⟩ ↦ hT.eq_closure_of_le_of_isSelfAdjoint hA hTA⟩

/-- Any intermediate extension `T ≤ S ≤ T.closure` has the same closure as `T`. -/
theorem IsEssentiallySelfAdjoint.closure_eq_of_le_of_le_closure {T S : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) (hTS : T ≤ S) (hSTc : S ≤ T.closure) :
    S.closure = T.closure := by
  have hTcCl : T.closure.IsClosed := hT.isClosable.closure_isClosed
  refine le_antisymm ?_ ((hTcCl.isClosable.leIsClosable hSTc).closure_mono hTS)
  simpa only [hTcCl.closure_eq] using hTcCl.isClosable.closure_mono hSTc

/-- Any intermediate extension `T ≤ S ≤ T.closure` is essentially self-adjoint. -/
theorem IsEssentiallySelfAdjoint.of_le_of_le_closure {T S : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) (hTS : T ≤ S) (hSTc : S ≤ T.closure) :
    S.IsEssentiallySelfAdjoint :=
  ⟨hT.dense_domain.mono hTS.1, hT.isClosable.closure_isClosed.isClosable.leIsClosable hSTc,
    (hT.closure_eq_of_le_of_le_closure hTS hSTc) ▸ hT.isSelfAdjoint_closure⟩

private theorem IsEssentiallySelfAdjoint.le_closure_of_le_of_isFormalAdjoint {T S : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) (hTS : T ≤ S) (hS : S.IsFormalAdjoint S) :
    S ≤ T.closure := calc
  S ≤ S† := hS.le_adjoint (hT.dense_domain.mono hTS.1)
  _ ≤ T† := adjoint_anti hTS hT.dense_domain
  _ = T.closure := hT.closure_eq_adjoint.symm

/-- Any symmetric extension of an essentially self-adjoint operator has the same closure. -/
theorem IsEssentiallySelfAdjoint.closure_eq_of_le_of_isFormalAdjoint {T S : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) (hTS : T ≤ S) (hS : S.IsFormalAdjoint S) :
    S.closure = T.closure :=
  hT.closure_eq_of_le_of_le_closure hTS (hT.le_closure_of_le_of_isFormalAdjoint hTS hS)

/-- Any symmetric extension of an essentially self-adjoint operator is essentially self-adjoint. -/
theorem IsEssentiallySelfAdjoint.of_le_of_isFormalAdjoint {T S : H →ₗ.[𝕜] H}
    (hT : T.IsEssentiallySelfAdjoint) (hTS : T ≤ S) (hS : S.IsFormalAdjoint S) :
    S.IsEssentiallySelfAdjoint :=
  hT.of_le_of_le_closure hTS (hT.le_closure_of_le_of_isFormalAdjoint hTS hS)

end Maximality

/-! ### Unitary conjugation invariance -/

section UnitaryConj

variable {𝕜 H H' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

@[simp]
theorem isFormalAdjoint_conj_iff (U : H ≃ₗᵢ[𝕜] H') {T S : H →ₗ.[𝕜] H} :
    (T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).IsFormalAdjoint
        (S.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')) ↔ T.IsFormalAdjoint S :=
  ⟨fun h ↦ by simpa using h.conj U.symm, (·.conj U)⟩

private theorem hasLowerBound_conj_of (U : H ≃ₗᵢ[𝕜] H') {T : H →ₗ.[𝕜] H} {γ : ℝ}
    (hT : T.HasLowerBound γ) :
    (T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).HasLowerBound γ := fun x ↦ by
  let y : T.domain := ⟨U.symm (x : H'), mem_conj_domain_iff.mp x.property⟩
  have hnorm : ‖(x : H')‖ = ‖(y : H)‖ := by
    simpa only [y] using (U.symm.norm_map (x : H')).symm
  have hinner :
      ⟪(x : H'), T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') x⟫_𝕜 = ⟪(y : H), T y⟫_𝕜 := by
    calc ⟪(x : H'), T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') x⟫_𝕜
        = ⟪U (y : H), U (T y)⟫_𝕜 := by
            rw [conj_apply]; simp [y]
      _ = ⟪(y : H), T y⟫_𝕜 := U.inner_map_map _ _
  rw [hnorm, hinner]; exact hT y

@[simp]
theorem hasLowerBound_conj_iff (U : H ≃ₗᵢ[𝕜] H') (T : H →ₗ.[𝕜] H) (γ : ℝ) :
    (T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).HasLowerBound γ ↔ T.HasLowerBound γ :=
  ⟨fun h ↦ by simpa using hasLowerBound_conj_of U.symm h, hasLowerBound_conj_of U⟩

@[simp]
theorem isNonnegative_conj_iff (U : H ≃ₗᵢ[𝕜] H') (T : H →ₗ.[𝕜] H) :
    (T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).IsNonnegative ↔ T.IsNonnegative :=
  hasLowerBound_conj_iff U T 0

section Complete

variable [CompleteSpace H] [CompleteSpace H']

@[simp]
theorem isEssentiallySelfAdjoint_conj_iff (U : H ≃ₗᵢ[𝕜] H') (T : H →ₗ.[𝕜] H) :
    (T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).IsEssentiallySelfAdjoint ↔
      T.IsEssentiallySelfAdjoint := by
  simp only [isEssentiallySelfAdjoint_def, dense_conj_domain_iff, isClosable_conj_iff,
    closure_conj, isSelfAdjoint_conj_iff]

private theorem hasUniqueSelfAdjointExtension_conj_of (U : H ≃ₗᵢ[𝕜] H') {T : H →ₗ.[𝕜] H}
    (hT : T.HasUniqueSelfAdjointExtension) :
    (T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).HasUniqueSelfAdjointExtension := by
  set e : H ≃ₗ[𝕜] H' := ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')
  obtain ⟨B, ⟨hTB, hBsa⟩, huniq⟩ := hT
  refine ⟨B.conj e, ⟨conj_le_conj_iff.mpr hTB, hBsa.conj U⟩, ?_⟩
  rintro C ⟨hUC, hCsa⟩
  have hTC : T ≤ C.conj e.symm := by
    simpa only [conj_conj_symm] using conj_le_conj_iff (e := e.symm).mpr hUC
  have hCsa' : IsSelfAdjoint (C.conj e.symm) := by simpa [e] using hCsa.conj U.symm
  have hEq : C.conj e.symm = B := huniq _ ⟨hTC, hCsa'⟩
  simpa only [conj_symm_conj] using congrArg (fun A ↦ A.conj e) hEq

@[simp]
theorem hasUniqueSelfAdjointExtension_conj_iff (U : H ≃ₗᵢ[𝕜] H') (T : H →ₗ.[𝕜] H) :
    (T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).HasUniqueSelfAdjointExtension ↔
      T.HasUniqueSelfAdjointExtension :=
  ⟨fun h ↦ by simpa using hasUniqueSelfAdjointExtension_conj_of U.symm h,
    hasUniqueSelfAdjointExtension_conj_of U⟩

end Complete

end UnitaryConj

/-! ### Bounded perturbation invariance -/

section BoundedPerturbation

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem add_toPMap_top_domain (T : E →ₗ.[𝕜] F) (B : E →ₗ[𝕜] F) :
    (T + B.toPMap ⊤).domain = T.domain := by
  rw [add_domain, LinearMap.toPMap_domain, inf_top_eq]

private theorem add_toPMap_top_apply (T : E →ₗ.[𝕜] F) (B : E →ₗ[𝕜] F)
    (x : (T + B.toPMap ⊤).domain) :
    (T + B.toPMap ⊤) x = T ⟨(x : E), (Submodule.mem_inf.mp x.property).1⟩ + B (x : E) := rfl

private theorem add_toPMap_top_add_neg (T : E →ₗ.[𝕜] F) (B : E →L[𝕜] F) :
    (T + B.toPMap ⊤) + (-B).toPMap ⊤ = T := by
  refine LinearPMap.ext
    ((add_toPMap_top_domain (T + B.toPMap ⊤) (-B : E →L[𝕜] F)).trans
      (add_toPMap_top_domain T B)) fun x hx hx' ↦ ?_
  rw [add_toPMap_top_apply, add_toPMap_top_apply]
  change T ⟨x, _⟩ + B x + (-B x) = T ⟨x, hx'⟩
  rw [add_neg_cancel_right]

private theorem add_toPMap_top_le_add_toPMap_top {T S : E →ₗ.[𝕜] F} (h : T ≤ S) (B : E →L[𝕜] F) :
    T + B.toPMap ⊤ ≤ S + B.toPMap ⊤ := by
  refine ⟨fun x hx ↦ ⟨h.1 (Submodule.mem_inf.mp hx).1, trivial⟩, fun x y hxy ↦ ?_⟩
  rw [add_toPMap_top_apply, add_toPMap_top_apply]
  have hTS : T ⟨(x : E), (Submodule.mem_inf.mp x.property).1⟩ =
      S ⟨(y : E), (Submodule.mem_inf.mp y.property).1⟩ := h.2 hxy
  rw [hTS, hxy]

private def graphShearHomeomorph (B : E →L[𝕜] F) : E × F ≃ₜ E × F where
  toFun p := (p.1, p.2 + B p.1)
  invFun p := (p.1, p.2 - B p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (B.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (B.continuous.comp continuous_fst))

private theorem graph_add_toPMap_top_eq_image (T : E →ₗ.[𝕜] F) (B : E →L[𝕜] F) :
    ((T + B.toPMap ⊤).graph : Set (E × F)) =
      graphShearHomeomorph B '' (T.graph : Set (E × F)) := by
  ext ⟨x, y⟩
  simp only [SetLike.mem_coe, mem_graph_iff, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha1 : (a : E) ∈ T.domain := (Submodule.mem_inf.mp a.property).1
    exact ⟨(a : E), T ⟨(a : E), ha1⟩, ⟨⟨(a : E), ha1⟩, rfl, rfl⟩,
      Prod.ext ha (add_toPMap_top_apply T B a).symm⟩
  · rintro ⟨u, v, ⟨a, rfl, rfl⟩, hxy⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
    exact ⟨⟨(a : E), Submodule.mem_inf.mpr ⟨a.property, trivial⟩⟩, rfl,
      add_toPMap_top_apply T B ⟨(a : E), Submodule.mem_inf.mpr ⟨a.property, trivial⟩⟩⟩

@[simp]
theorem isClosed_add_toPMap_top_iff (T : E →ₗ.[𝕜] F) (B : E →L[𝕜] F) :
    (T + B.toPMap ⊤).IsClosed ↔ T.IsClosed := by
  rw [IsClosed, IsClosed, graph_add_toPMap_top_eq_image]
  exact (graphShearHomeomorph B).isClosed_image

private theorem add_toPMap_top_isClosable_and_closure (T : E →ₗ.[𝕜] F) (B : E →L[𝕜] F) :
    ((T + B.toPMap ⊤).IsClosable ↔ T.IsClosable) ∧
      (T + B.toPMap ⊤).closure = T.closure + B.toPMap ⊤ :=
  isClosable_and_closure_of_iso (fun A ↦ A + B.toPMap ⊤) (fun A ↦ A + (-B).toPMap ⊤)
    (fun A ↦ add_toPMap_top_add_neg A B)
    (fun A ↦ by simpa only [neg_neg] using add_toPMap_top_add_neg A (-B))
    (fun h ↦ add_toPMap_top_le_add_toPMap_top h B)
    (fun h ↦ add_toPMap_top_le_add_toPMap_top h (-B))
    (fun A h ↦ (isClosed_add_toPMap_top_iff A B).mpr h)
    (fun A h ↦ (isClosed_add_toPMap_top_iff A (-B)).mpr h) T

@[simp]
theorem isClosable_add_toPMap_top_iff (T : E →ₗ.[𝕜] F) (B : E →L[𝕜] F) :
    (T + B.toPMap ⊤).IsClosable ↔ T.IsClosable :=
  (add_toPMap_top_isClosable_and_closure T B).1

/-- Operator closure commutes with adding a bounded operator on `⊤`. -/
theorem closure_add_toPMap_top (T : E →ₗ.[𝕜] F) (B : E →L[𝕜] F) :
    (T + B.toPMap ⊤).closure = T.closure + B.toPMap ⊤ :=
  (add_toPMap_top_isClosable_and_closure T B).2

/-- **Bounded self-adjoint perturbation of essentially self-adjoint operators.** Adding a bounded
self-adjoint operator `B` on `⊤` to an essentially self-adjoint operator `T` yields an essentially
self-adjoint operator. -/
theorem IsEssentiallySelfAdjoint.add_bounded [CompleteSpace E] {T : E →ₗ.[𝕜] E}
    (hT : T.IsEssentiallySelfAdjoint) {B : E →L[𝕜] E} (hB : IsSelfAdjoint B) :
    (T + B.toPMap ⊤).IsEssentiallySelfAdjoint := by
  refine ⟨?_, (isClosable_add_toPMap_top_iff T B).mpr hT.isClosable, ?_⟩
  · simpa only [add_toPMap_top_domain] using hT.dense_domain
  · rw [closure_add_toPMap_top, ← vadd_eq_add_toPMap_top]
    exact isSelfAdjoint_perturb_bounded hT.isSelfAdjoint_closure hB

/-- Adding a bounded self-adjoint operator on `⊤` preserves and reflects essential
self-adjointness. -/
theorem isEssentiallySelfAdjoint_add_bounded_iff [CompleteSpace E] (T : E →ₗ.[𝕜] E)
    {B : E →L[𝕜] E} (hB : IsSelfAdjoint B) :
    (T + B.toPMap ⊤).IsEssentiallySelfAdjoint ↔ T.IsEssentiallySelfAdjoint := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_bounded hB⟩
  simpa only [add_toPMap_top_add_neg] using h.add_bounded hB.neg

end BoundedPerturbation

/-! ### Calculus of lower bounds -/

section LowerBoundCalculus

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A lower bound holds at any smaller real constant. -/
theorem HasLowerBound.mono {T : H →ₗ.[𝕜] H} {γ γ' : ℝ} (hT : T.HasLowerBound γ) (hγ : γ' ≤ γ) :
    T.HasLowerBound γ' := fun x ↦ (mul_le_mul_of_nonneg_right hγ (sq_nonneg _)).trans (hT x)

/-- Lower bounds are inherited by restrictions to smaller operators. -/
theorem HasLowerBound.of_le {T S : H →ₗ.[𝕜] H} {γ : ℝ} (hS : S.HasLowerBound γ) (hTS : T ≤ S) :
    T.HasLowerBound γ := fun x ↦ by
  rw [hTS.2 (y := ⟨x, hTS.1 x.property⟩) rfl]; exact hS ⟨x, hTS.1 x.property⟩

/-- Nonnegativity is inherited by restrictions to smaller operators. -/
theorem IsNonnegative.of_le {T S : H →ₗ.[𝕜] H} (hS : S.IsNonnegative) (hTS : T ≤ S) :
    T.IsNonnegative := HasLowerBound.of_le hS hTS

/-- Lower bounds are preserved by taking the closure of an operator. -/
theorem HasLowerBound.closure {T : H →ₗ.[𝕜] H} {γ : ℝ} (hT : T.HasLowerBound γ) :
    T.closure.HasLowerBound γ := by
  let Φ : H × H → ℝ := fun p ↦ RCLike.re ⟪p.1, p.2⟫_𝕜 - γ * ‖p.1‖ ^ 2
  have hΦ : Continuous Φ :=
    (RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)).sub
      (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 2))
  have hsub : (T.graph : Set (H × H)) ⊆ Φ ⁻¹' Set.Ici 0 := by
    rintro ⟨a, b⟩ hab
    obtain ⟨x, rfl, rfl⟩ := T.mem_graph_iff.mp hab
    exact sub_nonneg.mpr (hT x)
  have hcl : _root_.closure (T.graph : Set (H × H)) ⊆ Φ ⁻¹' Set.Ici 0 :=
    closure_minimal hsub (isClosed_Ici.preimage hΦ)
  intro x
  exact sub_nonneg.mp (hcl (graph_closure_subset_closure_graph T (T.closure.mem_graph x)))

@[simp]
theorem hasLowerBound_closure_iff (T : H →ₗ.[𝕜] H) (γ : ℝ) :
    T.closure.HasLowerBound γ ↔ T.HasLowerBound γ :=
  ⟨fun h ↦ h.of_le T.le_closure, HasLowerBound.closure⟩

/-- Nonnegativity is preserved by taking the closure of an operator. -/
theorem IsNonnegative.closure {T : H →ₗ.[𝕜] H} (hT : T.IsNonnegative) : T.closure.IsNonnegative :=
  HasLowerBound.closure hT

@[simp]
theorem isNonnegative_closure_iff (T : H →ₗ.[𝕜] H) :
    T.closure.IsNonnegative ↔ T.IsNonnegative := hasLowerBound_closure_iff T 0

/-- Lower bounds add under sums of partial linear maps. -/
theorem HasLowerBound.add {T S : H →ₗ.[𝕜] H} {γ₁ γ₂ : ℝ} (hT : T.HasLowerBound γ₁)
    (hS : S.HasLowerBound γ₂) : (T + S).HasLowerBound (γ₁ + γ₂) := fun x ↦ by
  have hx1 : (x : H) ∈ T.domain := (Submodule.mem_inf.mp x.property).1
  have hx2 : (x : H) ∈ S.domain := (Submodule.mem_inf.mp x.property).2
  have hval : (T + S) x = T ⟨(x : H), hx1⟩ + S ⟨(x : H), hx2⟩ := rfl
  rw [hval, inner_add_right, _root_.map_add, add_mul]
  exact add_le_add (hT ⟨(x : H), hx1⟩) (hS ⟨(x : H), hx2⟩)

/-- Sums of nonnegative partial linear maps are nonnegative. -/
theorem IsNonnegative.add {T S : H →ₗ.[𝕜] H} (hT : T.IsNonnegative) (hS : S.IsNonnegative) :
    (T + S).IsNonnegative := by
  simpa only [IsNonnegative, add_zero] using HasLowerBound.add hT hS

/-- Adding a bounded operator `B` shifts a lower bound `γ` by at most `‖B‖`. -/
theorem HasLowerBound.add_bounded {T : H →ₗ.[𝕜] H} {γ : ℝ} (hT : T.HasLowerBound γ)
    (B : H →L[𝕜] H) : (T + B.toPMap ⊤).HasLowerBound (γ - ‖B‖) := fun x ↦ by
  have hB : -‖B‖ * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), B (x : H)⟫_𝕜 := by
    have h1 : |RCLike.re ⟪(x : H), B (x : H)⟫_𝕜| ≤ ‖⟪(x : H), B (x : H)⟫_𝕜‖ :=
      RCLike.abs_re_le_norm _
    have h2 : ‖⟪(x : H), B (x : H)⟫_𝕜‖ ≤ ‖(x : H)‖ * ‖B (x : H)‖ := norm_inner_le_norm _ _
    have h3 : ‖(x : H)‖ * ‖B (x : H)‖ ≤ ‖B‖ * ‖(x : H)‖ ^ 2 := by
      calc ‖(x : H)‖ * ‖B (x : H)‖ ≤ ‖(x : H)‖ * (‖B‖ * ‖(x : H)‖) :=
            mul_le_mul_of_nonneg_left (B.le_opNorm (x : H)) (norm_nonneg _)
        _ = ‖B‖ * ‖(x : H)‖ ^ 2 := by ring
    linarith [(abs_le.mp (h1.trans (h2.trans h3))).1]
  rw [add_toPMap_top_apply, ContinuousLinearMap.coe_coe, inner_add_right, _root_.map_add]
  linarith [hT ⟨(x : H), (Submodule.mem_inf.mp x.property).1⟩]

end LowerBoundCalculus

/-! ### Zero operator and concrete nontrivial witnesses -/

section Witnesses

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The zero partial linear map (defined on `⊤`) is nonnegative. -/
theorem isNonnegative_zero : (0 : H →ₗ.[𝕜] H).IsNonnegative := fun _ ↦ by
  simp only [zero_mul, zero_apply, inner_zero_right, _root_.map_zero, le_refl]

/-- The zero partial linear map (defined on `⊤`) is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_zero [CompleteSpace H] :
    (0 : H →ₗ.[𝕜] H).IsEssentiallySelfAdjoint := isSelfAdjoint_zero.isEssentiallySelfAdjoint

/-- The zero partial linear map (defined on `⊤`) has a unique self-adjoint extension. -/
theorem hasUniqueSelfAdjointExtension_zero [CompleteSpace H] :
    (0 : H →ₗ.[𝕜] H).HasUniqueSelfAdjointExtension :=
  isEssentiallySelfAdjoint_zero.hasUniqueSelfAdjointExtension

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the zero operator on `⊤` is essentially
self-adjoint, has a unique self-adjoint extension, and is nonnegative. -/
theorem exists_isEssentiallySelfAdjoint_euclideanSpace :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2),
      T.IsEssentiallySelfAdjoint ∧ T.HasUniqueSelfAdjointExtension ∧ T.IsNonnegative :=
  ⟨0, isEssentiallySelfAdjoint_zero, hasUniqueSelfAdjointExtension_zero, isNonnegative_zero⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the zero operator restricted to `⊥` is neither
essentially self-adjoint nor endowed with a unique self-adjoint extension (`0` and `id` extend it).
-/
theorem exists_not_isEssentiallySelfAdjoint_euclideanSpace :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2),
      ¬ T.IsEssentiallySelfAdjoint ∧ ¬ T.HasUniqueSelfAdjointExtension := by
  let E := EuclideanSpace ℝ (Fin 2)
  let T : E →ₗ.[ℝ] E := (0 : E →ₗ[ℝ] E).toPMap ⊥
  let A₀ : E →ₗ.[ℝ] E := ((0 : E →L[ℝ] E) : E →ₗ[ℝ] E).toPMap ⊤
  let A₁ : E →ₗ.[ℝ] E := ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).toPMap ⊤
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by have h0 := congrArg (fun v : E ↦ v 0) h; simp [e₀] at h0
  refine ⟨T, fun hT ↦ ?_, fun ⟨A, _, huniq⟩ ↦ ?_⟩
  · have hdense : Dense ({(0 : E)} : Set E) := by
      simpa only [T, LinearMap.toPMap_domain, Submodule.bot_coe] using hT.dense_domain
    have hmem : e₀ ∈ _root_.closure ({(0 : E)} : Set E) := hdense e₀
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hmem
    exact he₀ hmem
  · have hTA₀ : T ≤ A₀ := ⟨bot_le, fun _ _ _ ↦ rfl⟩
    have hTA₁ : T ≤ A₁ := ⟨bot_le, fun x y hxy ↦
      (hxy.symm.trans ((Submodule.mem_bot ℝ).mp x.property)).symm⟩
    have hA₀sa : IsSelfAdjoint A₀ := isSelfAdjoint_toPMap_top (by simp [IsSelfAdjoint])
    have hA₁sa : IsSelfAdjoint A₁ := isSelfAdjoint_toPMap_top
      (by simpa [ContinuousLinearMap.one_def] using (IsSelfAdjoint.one (R := E →L[ℝ] E)))
    have hEq : A₀ = A₁ := (huniq A₀ ⟨hTA₀, hA₀sa⟩).trans (huniq A₁ ⟨hTA₁, hA₁sa⟩).symm
    exact he₀ ((LinearPMap.ext_iff.mp hEq).2 (x := e₀) (hf := trivial) (hg := trivial)).symm

/-- Positive witness for `HasLowerBound` on `EuclideanSpace ℝ (Fin 2)` at any real bound `γ`. -/
theorem exists_hasLowerBound_euclideanSpace (γ : ℝ) :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2), T.HasLowerBound γ := by
  let E := EuclideanSpace ℝ (Fin 2)
  refine ⟨(γ • LinearMap.id : E →ₗ[ℝ] E).toPMap ⊤, fun x ↦ ?_⟩
  change γ * ‖(x : E)‖ ^ 2 ≤ ⟪(x : E), γ • (x : E)⟫_ℝ
  rw [inner_smul_right, real_inner_self_eq_norm_sq]

/-- Negative witness for `HasLowerBound` and `IsNonnegative` on `EuclideanSpace ℝ (Fin 2)` at any
real bound `γ`. -/
theorem exists_not_hasLowerBound_euclideanSpace (γ : ℝ) :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2), ¬ T.HasLowerBound γ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hnorm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 (0 : Fin 2)
  refine ⟨(((γ - 1) • LinearMap.id : E →ₗ[ℝ] E).toPMap ⊤), fun h ↦ ?_⟩
  have h0 : γ * ‖e₀‖ ^ 2 ≤ ⟪e₀, (γ - 1) • e₀⟫_ℝ := h ⟨e₀, trivial⟩
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm] at h0
  linarith

end Witnesses

end LinearPMap

end
