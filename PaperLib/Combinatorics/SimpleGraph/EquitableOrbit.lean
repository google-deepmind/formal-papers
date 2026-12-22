/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ColorRefinementIteration
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Color-Preserving Automorphisms, Equitable Orbit Partitions, and Refinable Graphs

Algebraic interaction between color-preserving graph isomorphisms, stabilizer orbit partitions,
vertex individualization, and color refinement (1-dimensional Weisfeiler–Leman stabilization) on
locally finite and finite simple graphs, proved under standard Lean axioms:

1. **Color-preserving isomorphisms and automorphisms**: `PaperLib.SimpleGraph.VertexColoredIso`
   and `PaperLib.SimpleGraph.VertexColoredAut`, with group structure, vertex action, pointwise
   stabilizers `PaperLib.SimpleGraph.pointwiseStabilizer`, and subgroup orbit partitions
   `PaperLib.SimpleGraph.orbitSetoid`.
2. **Equitability of orbit partitions**: for every subgroup `Γ` of color-preserving automorphisms,
   `orbitSetoid G χ₀ Γ` refines `Setoid.ker χ₀`, forms an equitable partition of `G`, and refines
   every round of color refinement as well as the stable coloring `stableColoring G χ₀`.
3. **Individualization and sequential stabilization**: pointwise stabilizers correspond to
   automorphisms preserving `PaperLib.SimpleGraph.individualizeSet`, and stabilizing before versus
   only after individualizing vertices yields the exact same stable partition (`Setoid V`).
4. **Discrete completeness and refinable graphs**: when `Setoid.ker (stableColoring G χ₀) = ⊥`,
   color-histogram equality at round `Fintype.card V` is necessary and sufficient for
   color-preserving isomorphism, and `PaperLib.SimpleGraph.IsRefinable` holds automatically.

## Main definitions

* `PaperLib.SimpleGraph.VertexColoredIso`: color-preserving isomorphism between vertex-colored
  simple graphs `(G, χ₀)` and `(H, ψ₀)`.
* `PaperLib.SimpleGraph.VertexColoredAut`: group of color-preserving automorphisms of `(G, χ₀)`.
* `PaperLib.SimpleGraph.pointwiseStabilizer`: subgroup of color-preserving automorphisms fixing a
  subset `S : Set V` pointwise.
* `PaperLib.SimpleGraph.orbitSetoid`: equivalence relation of `Γ`-orbits on `V`.
* `PaperLib.SimpleGraph.individualizeVertex`, `PaperLib.SimpleGraph.individualizeSet`: recolorings
  that assign fresh singleton colors to one vertex or a subset of vertices.
* `PaperLib.SimpleGraph.sequentialStableSetoid`: stable partition obtained by sequentially
  individualizing and stabilizing along a list of vertices.
* `PaperLib.SimpleGraph.IsRefinable`: graphs whose full color-preserving automorphism orbit
  partition coincides with the stable color-refinement partition.

## Main results

* `PaperLib.SimpleGraph.isEquitablePartition_orbitSetoid`,
  `PaperLib.SimpleGraph.orbitSetoid_le_ker_stableColoring`: subgroup orbit partitions are equitable
  and refine the stable color-refinement partition.
* `PaperLib.SimpleGraph.orbitSetoid_pointwiseStabilizer_eq`: the orbit partition of the pointwise
  stabilizer of `S` equals the full automorphism orbit partition of `(G, individualizeSet χ₀ S)`.
* `PaperLib.SimpleGraph.ker_stableColoring_individualizeVertex_stableColoring`,
  `PaperLib.SimpleGraph.sequentialStableSetoid_eq_ker_individualizeSet`: sequential
  individualization-and-stabilization produces the same stable partition as simultaneous
  individualization.
* `PaperLib.SimpleGraph.nonempty_vertexColoredIso_iff_colorHistogram_eq_of_ker_eq_bot`: on graphs
  whose stable coloring is discrete, round-`|V|` color-histogram equality characterizes
  color-preserving isomorphism.
* `PaperLib.SimpleGraph.IsRefinable.of_ker_stableColoring_eq_bot`: discrete graphs are refinable.

## References

* [C. D. Godsil, *Algebraic Combinatorics*][Godsil1993], Chapman & Hall, 1993, Chapter 5,
  ISBN 978-0-412-04131-0.
* [M. Grohe, *Descriptive Complexity, Canonisation, and Definable Graph Structure
  Theory*][Grohe2017], Cambridge University Press, 2017, Chapter 3, doi:10.1017/9781139028868.
* G. Tinhofer, *A note on compact graphs*, Discrete Applied Mathematics 30 (1991), 253–264,
  doi:10.1016/0166-218X(91)90049-3.
-/

public section

namespace PaperLib

namespace SimpleGraph

/-- The stable color-refinement coloring of `(G, χ₀)` after `|V|` rounds. -/
@[expose]
def stableColoring {V α : Type*} [Fintype V] (G : _root_.SimpleGraph V) [G.LocallyFinite]
    (χ₀ : V → α) : V → _root_.SimpleGraph.RefinementColor α (Fintype.card V) :=
  G.refinementColoring χ₀ (Fintype.card V)

/-! ### 1. Color-Preserving Isomorphisms and Automorphism Groups -/

section IsoAndAut

variable {V W U α : Type*}

/-- A color-preserving graph isomorphism between `(G, χ₀)` and `(H, ψ₀)`. -/
@[ext]
structure VertexColoredIso (G : _root_.SimpleGraph V) (χ₀ : V → α)
    (H : _root_.SimpleGraph W) (ψ₀ : W → α) where
  /-- Underlying isomorphism of simple graphs. -/
  toIso : G ≃g H
  /-- Preservation of initial vertex colors. -/
  map_color : ∀ v : V, ψ₀ (toIso v) = χ₀ v

namespace VertexColoredIso

section Basic

variable {G : _root_.SimpleGraph V} {χ₀ : V → α}
  {H : _root_.SimpleGraph W} {ψ₀ : W → α}
  {K : _root_.SimpleGraph U} {θ₀ : U → α}

/-- `VertexColoredIso` coerces to functions `V → W`. -/
instance instFunLike : FunLike (VertexColoredIso G χ₀ H ψ₀) V W where
  coe φ := φ.toIso
  coe_injective _ _ h := VertexColoredIso.ext (DFunLike.coe_injective h)

/-- `VertexColoredIso` is a bundled equivalence between vertex types. -/
instance instEquivLike : EquivLike (VertexColoredIso G χ₀ H ψ₀) V W where
  coe φ := φ.toIso
  inv φ := φ.toIso.symm
  left_inv φ := φ.toIso.left_inv
  right_inv φ := φ.toIso.right_inv
  coe_injective' _ _ h _ := DFunLike.coe_injective h

@[ext]
theorem ext_apply {φ ψ : VertexColoredIso G χ₀ H ψ₀} (h : ∀ v : V, φ v = ψ v) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- Underlying bijection `V ≃ W` of a color-preserving graph isomorphism. -/
@[expose]
def toEquiv (φ : VertexColoredIso G χ₀ H ψ₀) : V ≃ W := φ.toIso.toEquiv

@[simp]
theorem coe_toIso (φ : VertexColoredIso G χ₀ H ψ₀) : ⇑φ.toIso = φ := by rfl

@[simp]
theorem coe_toEquiv (φ : VertexColoredIso G χ₀ H ψ₀) : ⇑φ.toEquiv = φ := by rfl

@[simp]
theorem adj_apply_iff (φ : VertexColoredIso G χ₀ H ψ₀) {u v : V} :
    H.Adj (φ u) (φ v) ↔ G.Adj u v :=
  φ.toIso.map_adj_iff

theorem color_apply (φ : VertexColoredIso G χ₀ H ψ₀) (v : V) :
    ψ₀ (φ v) = χ₀ v :=
  φ.map_color v

/-- Identity color-preserving isomorphism. -/
@[expose]
def refl (G : _root_.SimpleGraph V) (χ₀ : V → α) : VertexColoredIso G χ₀ G χ₀ where
  toIso := _root_.SimpleGraph.Iso.refl
  map_color _ := rfl

@[simp]
theorem refl_apply (v : V) : VertexColoredIso.refl G χ₀ v = v := by rfl

/-- Inverse of a color-preserving graph isomorphism. -/
@[expose]
def symm (φ : VertexColoredIso G χ₀ H ψ₀) : VertexColoredIso H ψ₀ G χ₀ where
  toIso := φ.toIso.symm
  map_color w := by
    have h := φ.map_color (φ.toIso.symm w)
    rw [RelIso.apply_symm_apply] at h
    exact h.symm

@[simp]
theorem apply_symm_apply (φ : VertexColoredIso G χ₀ H ψ₀) (w : W) : φ (φ.symm w) = w :=
  φ.toIso.apply_symm_apply w

@[simp]
theorem symm_apply_apply (φ : VertexColoredIso G χ₀ H ψ₀) (v : V) : φ.symm (φ v) = v :=
  φ.toIso.symm_apply_apply v

/-- Composition of color-preserving isomorphisms in diagram order (`φ` followed by `ψ`). -/
def trans (φ : VertexColoredIso G χ₀ H ψ₀) (ψ : VertexColoredIso H ψ₀ K θ₀) :
    VertexColoredIso G χ₀ K θ₀ where
  toIso := φ.toIso.trans ψ.toIso
  map_color v := (ψ.map_color (φ v)).trans (φ.map_color v)

@[simp]
theorem trans_apply (φ : VertexColoredIso G χ₀ H ψ₀) (ψ : VertexColoredIso H ψ₀ K θ₀) (v : V) :
    φ.trans ψ v = ψ (φ v) := by rfl

/-- A color-preserving isomorphism preserves colors in every round of color refinement. -/
theorem refinementColoring_apply [G.LocallyFinite] [H.LocallyFinite]
    (φ : VertexColoredIso G χ₀ H ψ₀) (n : ℕ) (v : V) :
    H.refinementColoring ψ₀ n (φ v) = G.refinementColoring χ₀ n v :=
  φ.toIso.refinementColoring_apply φ.map_color n v

/-- Isomorphic vertex-colored finite graphs have identical color histograms in every round. -/
theorem colorHistogram_eq [Fintype V] [Fintype W] [G.LocallyFinite] [H.LocallyFinite]
    (φ : VertexColoredIso G χ₀ H ψ₀) (n : ℕ) :
    H.colorHistogram ψ₀ n = G.colorHistogram χ₀ n := by
  rw [_root_.SimpleGraph.colorHistogram_eq, _root_.SimpleGraph.colorHistogram_eq]
  have huniv : (Finset.univ : Finset W) = Finset.univ.map φ.toIso.toEquiv.toEmbedding := by
    ext w; simp
  rw [huniv, Finset.map_val, Multiset.map_map]
  congr 1
  funext v
  exact φ.refinementColoring_apply n v

end Basic

end VertexColoredIso

/-- The group of color-preserving automorphisms of `(G, χ₀)`. -/
abbrev VertexColoredAut (G : _root_.SimpleGraph V) (χ₀ : V → α) :=
  VertexColoredIso G χ₀ G χ₀

/-- Group structure on `VertexColoredAut G χ₀` with `(φ * ψ) v = φ (ψ v)`. -/
instance instGroupVertexColoredAut (G : _root_.SimpleGraph V) (χ₀ : V → α) :
    Group (VertexColoredAut G χ₀) where
  one := .refl G χ₀
  mul φ ψ := ψ.trans φ
  inv φ := φ.symm
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl
  inv_mul_cancel φ := by
    ext v
    exact φ.symm_apply_apply v

/-- Natural action of `VertexColoredAut G χ₀` on vertices `V`. -/
instance instMulActionVertexColoredAut (G : _root_.SimpleGraph V) (χ₀ : V → α) :
    MulAction (VertexColoredAut G χ₀) V where
  smul φ v := φ v
  one_smul _ := by rfl
  mul_smul _ _ _ := by rfl

namespace VertexColoredAut

variable {G : _root_.SimpleGraph V} {χ₀ : V → α}

@[simp]
theorem one_apply (v : V) : (1 : VertexColoredAut G χ₀) v = v := by rfl

@[simp]
theorem mul_apply (φ ψ : VertexColoredAut G χ₀) (v : V) : (φ * ψ) v = φ (ψ v) := by rfl

@[simp]
theorem inv_apply (φ : VertexColoredAut G χ₀) (v : V) :
    (φ⁻¹ : VertexColoredAut G χ₀) v = φ.symm v := by rfl

@[simp]
theorem smul_apply (φ : VertexColoredAut G χ₀) (v : V) : φ • v = φ v := by rfl

/-- Every color-preserving automorphism preserves the stable coloring of `(G, χ₀)`. -/
theorem stableColoring_apply [Fintype V] [G.LocallyFinite]
    (φ : VertexColoredAut G χ₀) (v : V) :
    stableColoring G χ₀ (φ v) = stableColoring G χ₀ v :=
  φ.refinementColoring_apply (Fintype.card V) v

end VertexColoredAut

/-! ### 2. Stabilizers and Equitability of Subgroup Orbit Partitions -/

/-- Subgroup of color-preserving automorphisms of `(G, χ₀)` fixing every vertex in `S` pointwise. -/
@[expose]
def pointwiseStabilizer (G : _root_.SimpleGraph V) (χ₀ : V → α) (S : Set V) :
    Subgroup (VertexColoredAut G χ₀) where
  carrier := {φ | ∀ u ∈ S, φ u = u}
  one_mem' _ _ := by rfl
  mul_mem' {φ ψ} hφ hψ u hu := by
    rw [VertexColoredAut.mul_apply, hψ u hu, hφ u hu]
  inv_mem' {φ} hφ u hu := by
    rw [VertexColoredAut.inv_apply]
    have h := congrArg φ.symm (hφ u hu)
    simpa only [VertexColoredIso.symm_apply_apply] using h.symm

theorem mem_pointwiseStabilizer_iff {G : _root_.SimpleGraph V} {χ₀ : V → α}
    {S : Set V} {φ : VertexColoredAut G χ₀} :
    φ ∈ pointwiseStabilizer G χ₀ S ↔ ∀ u ∈ S, φ u = u :=
  Iff.rfl

@[simp]
theorem pointwiseStabilizer_empty (G : _root_.SimpleGraph V) (χ₀ : V → α) :
    pointwiseStabilizer G χ₀ ∅ = ⊤ := by
  ext φ
  simp [mem_pointwiseStabilizer_iff]

theorem pointwiseStabilizer_antitone (G : _root_.SimpleGraph V) (χ₀ : V → α) :
    Antitone (pointwiseStabilizer G χ₀) :=
  fun _ _ hST _ hφ u hu => hφ u (hST hu)

/-- Equivalence relation on `V` whose classes are the orbits of a subgroup `Γ` of
color-preserving automorphisms. -/
@[expose]
def orbitSetoid (G : _root_.SimpleGraph V) (χ₀ : V → α)
    (Γ : Subgroup (VertexColoredAut G χ₀)) : Setoid V where
  r u v := ∃ φ ∈ Γ, φ u = v
  iseqv :=
    { refl := fun u => ⟨1, Γ.one_mem, by simp⟩
      symm := fun ⟨φ, hφ, h⟩ => ⟨φ⁻¹, Γ.inv_mem hφ, by
        simpa only [VertexColoredAut.inv_apply, VertexColoredIso.symm_apply_apply] using
          congrArg φ.symm h.symm⟩
      trans := fun ⟨φ, hφ, h₁⟩ ⟨ψ, hψ, h₂⟩ =>
        ⟨ψ * φ, Γ.mul_mem hψ hφ, by simp [← h₂, ← h₁]⟩ }

theorem orbitSetoid_rel_iff {G : _root_.SimpleGraph V} {χ₀ : V → α}
    {Γ : Subgroup (VertexColoredAut G χ₀)} {u v : V} :
    (orbitSetoid G χ₀ Γ) u v ↔ ∃ φ ∈ Γ, φ u = v :=
  Iff.rfl

theorem orbitSetoid_mono (G : _root_.SimpleGraph V) (χ₀ : V → α) :
    Monotone (orbitSetoid G χ₀) :=
  fun _ _ h₁₂ _ _ ⟨φ, hφ, h⟩ => ⟨φ, h₁₂ hφ, h⟩

/-- Every subgroup orbit partition refines the initial color partition `Setoid.ker χ₀`. -/
theorem orbitSetoid_le_ker {G : _root_.SimpleGraph V} {χ₀ : V → α}
    (Γ : Subgroup (VertexColoredAut G χ₀)) :
    orbitSetoid G χ₀ Γ ≤ Setoid.ker χ₀ := by
  intro u v ⟨φ, _, hφ⟩
  rw [Setoid.ker_def, ← hφ, φ.color_apply]

/-- A vertex partition `s : Setoid V` is **equitable** in `G` if its canonical quotient projection
`Quotient.mk s` is an equitable coloring of `G`. -/
@[expose]
def IsEquitableSetoidPartition (G : _root_.SimpleGraph V) [G.LocallyFinite] (s : Setoid V) : Prop :=
  G.IsEquitable (Quotient.mk s)

private theorem isEquitablePartition_ker_iff {β : Type*} {G : _root_.SimpleGraph V}
    [G.LocallyFinite] {χ : V → β} :
    IsEquitableSetoidPartition G (Setoid.ker χ) ↔ G.IsEquitable χ := by
  rw [IsEquitableSetoidPartition, _root_.SimpleGraph.isEquitable_iff_ker_le,
    _root_.SimpleGraph.isEquitable_iff_ker_le]
  have hker : Setoid.ker (Quotient.mk (Setoid.ker χ)) = Setoid.ker χ := by
    ext x y; exact Quotient.eq
  have href : Setoid.ker (G.refineColoring (Quotient.mk (Setoid.ker χ))) =
      Setoid.ker (G.refineColoring χ) :=
    le_antisymm (G.ker_refineColoring_mono hker.le) (G.ker_refineColoring_mono hker.ge)
  rw [hker, href]

private theorem ker_refinementColoring_le_init {G : _root_.SimpleGraph V} [G.LocallyFinite]
    {χ₀ : V → α} : ∀ n : ℕ, Setoid.ker (G.refinementColoring χ₀ n) ≤ Setoid.ker χ₀
  | 0 => by rw [_root_.SimpleGraph.refinementColoring_zero]; exact le_rfl
  | n + 1 => (G.ker_refinementColoring_succ_le n).trans (ker_refinementColoring_le_init n)

private theorem isEquitable_stableColoring [Fintype V] {G : _root_.SimpleGraph V}
    [G.LocallyFinite] {χ₀ : V → α} :
    G.IsEquitable (stableColoring G χ₀) := by
  rw [stableColoring, G.isEquitable_refinementColoring_iff]
  have h1 := G.ker_refinementColoring_eq (χ₀ := χ₀) (m := Fintype.card V + 1) (by omega)
  have h2 := G.ker_refinementColoring_eq (χ₀ := χ₀) (m := Fintype.card V) (by omega)
  exact h1.trans h2.symm

private theorem le_ker_stableColoring_of_isEquitable [Fintype V] {G : _root_.SimpleGraph V}
    [G.LocallyFinite] {χ₀ : V → α} {s : Setoid V} (hs : s ≤ Setoid.ker χ₀)
    (heq : IsEquitableSetoidPartition G s) :
    s ≤ Setoid.ker (stableColoring G χ₀) := by
  have hker : Setoid.ker (Quotient.mk s) = s := by ext x y; exact Quotient.eq
  have hstep : ∀ n : ℕ, s ≤ Setoid.ker (G.refinementColoring χ₀ n) := by
    intro n
    induction n with
    | zero => rwa [_root_.SimpleGraph.refinementColoring_zero]
    | succ n ih =>
      rw [_root_.SimpleGraph.refinementColoring_succ]
      have h1 : s ≤ Setoid.ker (G.refineColoring (Quotient.mk s)) := by
        have := G.isEquitable_iff_ker_le.mp heq
        rwa [hker] at this
      exact h1.trans (G.ker_refineColoring_mono (hker.symm ▸ ih))
  exact hstep (Fintype.card V)

/-- For every subgroup `Γ` of color-preserving automorphisms of a locally finite graph `(G, χ₀)`,
the orbit partition `orbitSetoid G χ₀ Γ` is an equitable partition of `G`. -/
theorem isEquitablePartition_orbitSetoid {G : _root_.SimpleGraph V} [G.LocallyFinite]
    {χ₀ : V → α} (Γ : Subgroup (VertexColoredAut G χ₀)) :
    IsEquitableSetoidPartition G (orbitSetoid G χ₀ Γ) := by
  rw [IsEquitableSetoidPartition, _root_.SimpleGraph.isEquitable_iff_ker_le]
  intro v w hvw
  rw [Setoid.ker_def] at hvw
  obtain ⟨φ, hφ, rfl⟩ := Quotient.exact hvw
  rw [Setoid.ker_def, _root_.SimpleGraph.refineColoring_apply,
    _root_.SimpleGraph.refineColoring_apply]
  have hnei : G.neighborFinset (φ v) = (G.neighborFinset v).map φ.toIso.toEquiv.toEmbedding :=
    φ.toIso.neighborFinset_apply v
  refine Prod.ext hvw ?_
  dsimp only
  rw [hnei, Finset.map_val, Multiset.map_map]
  congr 1
  funext x
  exact Quotient.sound (s := orbitSetoid G χ₀ Γ) ⟨φ, hφ, rfl⟩

/-- Every subgroup orbit partition refines every round of color refinement. -/
theorem orbitSetoid_le_ker_refinementColoring {G : _root_.SimpleGraph V} [G.LocallyFinite]
    {χ₀ : V → α} (Γ : Subgroup (VertexColoredAut G χ₀)) (n : ℕ) :
    orbitSetoid G χ₀ Γ ≤ Setoid.ker (G.refinementColoring χ₀ n) := by
  intro u v ⟨φ, _, hφ⟩
  rw [Setoid.ker_def, ← hφ, φ.refinementColoring_apply]

/-- Every subgroup orbit partition refines the stable color-refinement partition. -/
theorem orbitSetoid_le_ker_stableColoring [Fintype V] {G : _root_.SimpleGraph V}
    [G.LocallyFinite] {χ₀ : V → α} (Γ : Subgroup (VertexColoredAut G χ₀)) :
    orbitSetoid G χ₀ Γ ≤ Setoid.ker (stableColoring G χ₀) :=
  orbitSetoid_le_ker_refinementColoring Γ (Fintype.card V)

end IsoAndAut

/-! ### 3. Vertex Individualization and Sequential Stabilization -/

section Individualization

variable {V α β γ : Type*}

/-- Monotonicity of `stableColoring` in the initial partition `Setoid.ker`. -/
theorem ker_stableColoring_mono [Fintype V] (G : _root_.SimpleGraph V) [G.LocallyFinite]
    {χ : V → β} {ψ : V → γ} (h : Setoid.ker χ ≤ Setoid.ker ψ) :
    Setoid.ker (stableColoring G χ) ≤ Setoid.ker (stableColoring G ψ) := by
  have hmono : ∀ n, Setoid.ker (G.refinementColoring χ n) ≤
      Setoid.ker (G.refinementColoring ψ n) := by
    intro n
    induction n with
    | zero =>
      rwa [_root_.SimpleGraph.refinementColoring_zero, _root_.SimpleGraph.refinementColoring_zero]
    | succ n ih =>
      rw [_root_.SimpleGraph.refinementColoring_succ, _root_.SimpleGraph.refinementColoring_succ]
      exact G.ker_refineColoring_mono ih
  exact hmono (Fintype.card V)

/-- Congruence of `Setoid.ker (stableColoring G ·)` with respect to `Setoid.ker` of initial
colorings. -/
theorem ker_stableColoring_congr [Fintype V] (G : _root_.SimpleGraph V) [G.LocallyFinite]
    {χ : V → β} {ψ : V → γ} (h : Setoid.ker χ = Setoid.ker ψ) :
    Setoid.ker (stableColoring G χ) = Setoid.ker (stableColoring G ψ) :=
  le_antisymm (ker_stableColoring_mono G h.le) (ker_stableColoring_mono G h.ge)

/-- Recoloring that assigns a fresh color `Sum.inr ()` to `u` and preserves `χ₀` elsewhere. -/
@[expose]
def individualizeVertex [DecidableEq V] (χ₀ : V → α) (u : V) (v : V) : α ⊕ Unit :=
  if v = u then .inr () else .inl (χ₀ v)

/-- Recoloring that assigns a distinct fresh color `Sum.inr ⟨v, hv⟩` to each vertex `v ∈ S`
and preserves `χ₀` outside `S`. -/
@[expose]
def individualizeSet (χ₀ : V → α) (S : Set V) [DecidablePred (· ∈ S)] (v : V) : α ⊕ S :=
  if h : v ∈ S then .inr ⟨v, h⟩ else .inl (χ₀ v)

/-- `individualizeVertex χ₀ u` sends `u` to the fresh color `Sum.inr ()`. -/
@[simp]
theorem individualizeVertex_self [DecidableEq V] (χ₀ : V → α) (u : V) :
    individualizeVertex χ₀ u u = .inr () := by
  simp [individualizeVertex]

/-- `individualizeVertex χ₀ u` sends every `v ≠ u` to `Sum.inl (χ₀ v)`. -/
@[simp]
theorem individualizeVertex_of_ne [DecidableEq V] (χ₀ : V → α) {u v : V} (h : v ≠ u) :
    individualizeVertex χ₀ u v = .inl (χ₀ v) := by
  simp [individualizeVertex, h]

/-- `individualizeVertex χ₀ u v` takes a `Sum.inr` color if and only if `v = u`. -/
theorem individualizeVertex_eq_inr_iff [DecidableEq V] {χ₀ : V → α} {u v : V} {x : Unit} :
    individualizeVertex χ₀ u v = .inr x ↔ v = u := by
  by_cases h : v = u <;> simp [individualizeVertex, h]

/-- `individualizeSet χ₀ S` assigns `Sum.inr ⟨v, hv⟩` to every `v ∈ S`. -/
@[simp]
theorem individualizeSet_of_mem (χ₀ : V → α) (S : Set V) [DecidablePred (· ∈ S)]
    {v : V} (hv : v ∈ S) :
    individualizeSet χ₀ S v = .inr ⟨v, hv⟩ := by
  simp [individualizeSet, hv]

/-- `individualizeSet χ₀ S v` equals `Sum.inr s` if and only if `v = s.val`. -/
theorem individualizeSet_eq_inr_iff {χ₀ : V → α} {S : Set V} [DecidablePred (· ∈ S)]
    {v : V} {s : S} :
    individualizeSet χ₀ S v = .inr s ↔ v = s.val := by
  by_cases hv : v ∈ S
  · simp [individualizeSet, hv, Subtype.ext_iff]
  · simp only [individualizeSet, hv, ↓reduceDIte, reduceCtorEq, false_iff]
    exact fun h => hv (h ▸ s.property)

theorem ker_individualizeVertex_iff [DecidableEq V] {χ₀ : V → α} {u x y : V} :
    Setoid.ker (individualizeVertex χ₀ u) x y ↔
      (x = u ↔ y = u) ∧ χ₀ x = χ₀ y := by
  rw [Setoid.ker_def, individualizeVertex, individualizeVertex]
  by_cases hx : x = u <;> by_cases hy : y = u <;> simp [hx, hy]

theorem ker_individualizeSet_iff {χ₀ : V → α} {S : Set V} [DecidablePred (· ∈ S)] {x y : V} :
    Setoid.ker (individualizeSet χ₀ S) x y ↔
      (x ∈ S → x = y) ∧ (y ∈ S → x = y) ∧ χ₀ x = χ₀ y := by
  rw [Setoid.ker_def, individualizeSet, individualizeSet]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · conv_lhs => simp only [hx, hy, ↓reduceDIte]
    simp only [Sum.inr.injEq, Subtype.mk.injEq]
    exact ⟨fun h => ⟨fun _ => h, fun _ => h, h ▸ rfl⟩, fun h => h.1 hx⟩
  · conv_lhs => simp only [hx, hy, ↓reduceDIte]
    exact ⟨(fun h => nomatch h), fun h => False.elim (hy (h.1 hx ▸ hx))⟩
  · conv_lhs => simp only [hx, hy, ↓reduceDIte]
    exact ⟨(fun h => nomatch h), fun h => False.elim (hx (h.2.1 hy ▸ hy))⟩
  · conv_lhs => simp only [hx, hy, ↓reduceDIte]
    simp only [Sum.inl.injEq]
    exact ⟨fun h => ⟨fun hm => False.elim (hx hm), fun hm => False.elim (hy hm), h⟩,
      fun h => h.2.2⟩

/-- Every vertex `u ∈ S` forms a singleton block in `Setoid.ker (individualizeSet χ₀ S)`. -/
theorem eq_of_ker_individualizeSet_of_mem {χ₀ : V → α} {S : Set V} [DecidablePred (· ∈ S)]
    {u v : V} (hu : u ∈ S) (h : Setoid.ker (individualizeSet χ₀ S) u v) : u = v :=
  (ker_individualizeSet_iff.mp h).1 hu

/-- An automorphism of `G` preserves `individualizeSet χ₀ S` if and only if it preserves `χ₀`
and fixes `S` pointwise. -/
theorem preserves_individualizeSet_iff {G : _root_.SimpleGraph V} {χ₀ : V → α}
    {S : Set V} [DecidablePred (· ∈ S)] (e : G ≃g G) :
    (∀ v, individualizeSet χ₀ S (e v) = individualizeSet χ₀ S v) ↔
      (∀ v, χ₀ (e v) = χ₀ v) ∧ ∀ u ∈ S, e u = u := by
  constructor
  · intro h
    have hfix : ∀ u ∈ S, e u = u := fun u hu => by
      have hu' := h u
      simp only [individualizeSet, hu, ↓reduceDIte] at hu'
      split_ifs at hu' with heu
      · exact Subtype.mk.inj (Sum.inr.inj hu')
    refine ⟨fun v => ?_, hfix⟩
    by_cases hv : v ∈ S
    · rw [hfix v hv]
    · have hv' := h v
      have hev : e v ∉ S := fun hev => hv (e.injective (hfix (e v) hev) ▸ hev)
      simpa only [individualizeSet, hv, hev, ↓reduceDIte, Sum.inl.injEq] using hv'
  · rintro ⟨hcol, hfix⟩ v
    by_cases hv : v ∈ S
    · rw [hfix v hv]
    · have hev : e v ∉ S := fun hev => hv (e.injective (hfix (e v) hev) ▸ hev)
      simp [individualizeSet, hv, hev, hcol v]

/-- The orbit partition of the pointwise stabilizer of `S` in `VertexColoredAut G χ₀` equals the
full automorphism orbit partition of `(G, individualizeSet χ₀ S)`. -/
theorem orbitSetoid_pointwiseStabilizer_eq {G : _root_.SimpleGraph V} {χ₀ : V → α}
    (S : Set V) [DecidablePred (· ∈ S)] :
    orbitSetoid G χ₀ (pointwiseStabilizer G χ₀ S) =
      orbitSetoid G (individualizeSet χ₀ S) ⊤ := by
  ext u v
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨⟨φ.toIso, (preserves_individualizeSet_iff φ.toIso).mpr ⟨φ.map_color, hφ⟩⟩,
      Subgroup.mem_top _, rfl⟩
  · rintro ⟨ψ, _, rfl⟩
    obtain ⟨hcol, hfix⟩ := (preserves_individualizeSet_iff ψ.toIso).mp ψ.map_color
    exact ⟨⟨ψ.toIso, hcol⟩, hfix, rfl⟩

/-- Stabilizing `(G, χ₀)` before individualizing `u` and stabilizing again produces the exact
same stable partition as individualizing `u` directly on `χ₀` and stabilizing once. -/
theorem ker_stableColoring_individualizeVertex_stableColoring
    [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V) [G.LocallyFinite]
    (χ₀ : V → α) (u : V) :
    Setoid.ker (stableColoring G (individualizeVertex (stableColoring G χ₀) u)) =
      Setoid.ker (stableColoring G (individualizeVertex χ₀ u)) := by
  have hle_init : Setoid.ker (individualizeVertex (stableColoring G χ₀) u) ≤
      Setoid.ker (individualizeVertex χ₀ u) := by
    intro x y hxy
    obtain ⟨huxy, hst⟩ := ker_individualizeVertex_iff.mp hxy
    exact ker_individualizeVertex_iff.mpr ⟨huxy,
      ker_refinementColoring_le_init (Fintype.card V) hst⟩
  refine le_antisymm (ker_stableColoring_mono G hle_init)
    (le_ker_stableColoring_of_isEquitable ?_
      (isEquitablePartition_ker_iff.mpr isEquitable_stableColoring))
  have hsim_le_init : Setoid.ker (stableColoring G (individualizeVertex χ₀ u)) ≤
      Setoid.ker (individualizeVertex χ₀ u) := ker_refinementColoring_le_init (Fintype.card V)
  have hsim_le_stable : Setoid.ker (stableColoring G (individualizeVertex χ₀ u)) ≤
      Setoid.ker (stableColoring G χ₀) :=
    le_ker_stableColoring_of_isEquitable
      (fun x y hxy => (ker_individualizeVertex_iff.mp (hsim_le_init hxy)).2)
      (isEquitablePartition_ker_iff.mpr isEquitable_stableColoring)
  intro x y hxy
  exact ker_individualizeVertex_iff.mpr
    ⟨(ker_individualizeVertex_iff.mp (hsim_le_init hxy)).1, hsim_le_stable hxy⟩

/-- Stable partition obtained by sequentially individualizing and stabilizing along a list `L`
of vertices starting from `(G, χ₀)`. -/
def sequentialStableSetoid [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [G.LocallyFinite] {α : Type*} (χ₀ : V → α) : List V → Setoid V
  | [] => Setoid.ker (stableColoring G χ₀)
  | u :: L => sequentialStableSetoid G (stableColoring G (individualizeVertex χ₀ u)) L

/-- Sequential individualization and stabilization along `L : List V` yields the exact same
stable partition as simultaneously individualizing `L.toFinset`. -/
theorem sequentialStableSetoid_eq_ker_individualizeSet [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [G.LocallyFinite] (χ₀ : V → α) (L : List V) :
    sequentialStableSetoid G χ₀ L =
      Setoid.ker (stableColoring G (individualizeSet χ₀ (L.toFinset : Set V))) := by
  induction L generalizing α χ₀ with
  | nil =>
    rw [sequentialStableSetoid]
    refine ker_stableColoring_congr G ?_
    ext x y
    rw [ker_individualizeSet_iff]
    simp [Setoid.ker_def]
  | cons u L ih =>
    rw [sequentialStableSetoid, ih]
    let S_tail : Set V := (L.toFinset : Set V)
    have hstep : Setoid.ker (stableColoring G
        (individualizeSet (stableColoring G (individualizeVertex χ₀ u)) S_tail)) =
        Setoid.ker (stableColoring G (individualizeSet (individualizeVertex χ₀ u) S_tail)) := by
      have hle1 : Setoid.ker (individualizeSet
          (stableColoring G (individualizeVertex χ₀ u)) S_tail) ≤
          Setoid.ker (individualizeSet (individualizeVertex χ₀ u) S_tail) := by
        intro x y hxy
        obtain ⟨h1, h2, h3⟩ := ker_individualizeSet_iff.mp hxy
        exact ker_individualizeSet_iff.mpr
          ⟨h1, h2, ker_refinementColoring_le_init (Fintype.card V) h3⟩
      refine le_antisymm (ker_stableColoring_mono G hle1)
        (le_ker_stableColoring_of_isEquitable ?_
          (isEquitablePartition_ker_iff.mpr isEquitable_stableColoring))
      have hinit : Setoid.ker (stableColoring G
          (individualizeSet (individualizeVertex χ₀ u) S_tail)) ≤
          Setoid.ker (individualizeSet (individualizeVertex χ₀ u) S_tail) :=
        ker_refinementColoring_le_init (Fintype.card V)
      have hstab : Setoid.ker (stableColoring G
          (individualizeSet (individualizeVertex χ₀ u) S_tail)) ≤
          Setoid.ker (stableColoring G (individualizeVertex χ₀ u)) :=
        le_ker_stableColoring_of_isEquitable
          (fun x y hxy => (ker_individualizeSet_iff.mp (hinit hxy)).2.2)
          (isEquitablePartition_ker_iff.mpr isEquitable_stableColoring)
      intro x y hxy
      obtain ⟨h1, h2, _⟩ := ker_individualizeSet_iff.mp (hinit hxy)
      exact ker_individualizeSet_iff.mpr ⟨h1, h2, hstab hxy⟩
    rw [hstep]
    refine ker_stableColoring_congr G ?_
    ext x y
    simp only [ker_individualizeSet_iff, S_tail, Finset.mem_coe, List.mem_toFinset, List.mem_cons]
    rcases eq_or_ne x u with rfl | hxu
    · rcases eq_or_ne y x with rfl | hyx
      · simp
      · simp [hyx, Ne.symm hyx]
    · rcases eq_or_ne y u with rfl | hyu
      · simp [hxu]
      · simp [hxu, hyu]

end Individualization

/-! ### 4. Discrete Color-Refinement Completeness and Refinable Graphs -/

section DiscreteAndRefinable

variable {V W α : Type*}

/-- If `G`'s stable coloring is discrete (`Setoid.ker (stableColoring G χ₀) = ⊥`) and `(G, χ₀)`
and `(H, ψ₀)` have equal color histograms at round `Fintype.card V`, then `(G, χ₀)` and `(H, ψ₀)`
are color-preservingly isomorphic. -/
theorem nonempty_vertexColoredIso_of_colorHistogram_eq_of_ker_eq_bot
    [Fintype V] [Fintype W] {G : _root_.SimpleGraph V} [G.LocallyFinite]
    {H : _root_.SimpleGraph W} [H.LocallyFinite] {χ₀ : V → α} {ψ₀ : W → α}
    (hbot : Setoid.ker (stableColoring G χ₀) = ⊥)
    (hhist : G.colorHistogram χ₀ (Fintype.card V) = H.colorHistogram ψ₀ (Fintype.card V)) :
    Nonempty (VertexColoredIso G χ₀ H ψ₀) := by
  classical
  have hcard : Fintype.card V = Fintype.card W := by
    have hc := congrArg Multiset.card hhist
    simpa only [_root_.SimpleGraph.colorHistogram_eq, Multiset.card_map, Finset.card_val,
      Finset.card_univ] using hc
  rcases isEmpty_or_nonempty V with hV | hV
  · have hW : IsEmpty W := Fintype.card_eq_zero_iff.mp (hcard.symm.trans Fintype.card_eq_zero)
    exact ⟨⟨⟨Equiv.equivOfIsEmpty V W, fun {u} => isEmptyElim u⟩, fun u => isEmptyElim u⟩⟩
  set n := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos
  have hblocks_pos : 0 < blocks (Setoid.ker χ₀) := by
    have : Nonempty (Quotient (Setoid.ker χ₀)) := ⟨Quotient.mk _ (Classical.arbitrary V)⟩
    exact Nat.card_pos
  have hbot_n : Setoid.ker (G.refinementColoring χ₀ n) = ⊥ := hbot
  have hker_pred : Setoid.ker (G.refinementColoring χ₀ (n - 1)) = ⊥ := by
    have heq1 := G.ker_refinementColoring_eq (χ₀ := χ₀) (m := n - 1) (by omega)
    have heq2 := G.ker_refinementColoring_eq (χ₀ := χ₀) (m := n) (by omega)
    exact heq1.trans (heq2.symm.trans hbot_n)
  have hinj_n : Function.Injective (G.refinementColoring χ₀ n) := fun u v huv => by
    have h : Setoid.ker (G.refinementColoring χ₀ n) u v := huv
    rwa [hbot_n] at h
  have hinj_pred : Function.Injective (G.refinementColoring χ₀ (n - 1)) := fun u v huv => by
    have h : Setoid.ker (G.refinementColoring χ₀ (n - 1)) u v := huv
    rwa [hker_pred] at h
  have hex : ∀ v : V, ∃ w : W, H.refinementColoring ψ₀ n w = G.refinementColoring χ₀ n v := by
    intro v
    have hmem : G.refinementColoring χ₀ n v ∈ H.colorHistogram ψ₀ n := by
      rw [← hhist, _root_.SimpleGraph.colorHistogram_eq]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ v)
    rw [_root_.SimpleGraph.colorHistogram_eq, Multiset.mem_map] at hmem
    obtain ⟨w, _, hw⟩ := hmem
    exact ⟨w, hw⟩
  let f : V → W := fun v => Classical.choose (hex v)
  have hf_col : ∀ v : V, H.refinementColoring ψ₀ n (f v) = G.refinementColoring χ₀ n v :=
    fun v => Classical.choose_spec (hex v)
  have hf_inj : Function.Injective f := fun u v huv =>
    hinj_n ((hf_col u).symm.trans ((congrArg (H.refinementColoring ψ₀ n) huv).trans (hf_col v)))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  let e : V ≃ W := Equiv.ofBijective f hf_bij
  have he_pred : ∀ v : V,
      H.refinementColoring ψ₀ (n - 1) (e v) = G.refinementColoring χ₀ (n - 1) v :=
    fun v => _root_.SimpleGraph.refinementColoring_eq_of_le (Nat.sub_le n 1) (hf_col v)
  have hinjH_pred : Function.Injective (H.refinementColoring ψ₀ (n - 1)) := by
    intro w₁ w₂ hw
    obtain ⟨v₁, rfl⟩ := e.surjective w₁
    obtain ⟨v₂, rfl⟩ := e.surjective w₂
    rw [he_pred v₁, he_pred v₂] at hw
    exact congrArg e (hinj_pred hw)
  refine ⟨⟨⟨e, fun {u v} => ?_⟩, fun v => ?_⟩⟩
  · have hsucc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
    have hstep : H.refinementColoring ψ₀ ((n - 1) + 1) (e u) =
        G.refinementColoring χ₀ ((n - 1) + 1) u := hsucc ▸ hf_col u
    rw [_root_.SimpleGraph.refinementColoring_succ,
      _root_.SimpleGraph.refinementColoring_succ] at hstep
    obtain ⟨_, hmult⟩ := _root_.SimpleGraph.refineColoring_eq_refineColoring_iff.mp hstep
    have hmem_iff : G.refinementColoring χ₀ (n - 1) v ∈
        (H.neighborFinset (e u)).val.map (H.refinementColoring ψ₀ (n - 1)) ↔
        G.refinementColoring χ₀ (n - 1) v ∈
        (G.neighborFinset u).val.map (G.refinementColoring χ₀ (n - 1)) := by
      rw [hmult]
    rw [← he_pred v, Multiset.mem_map_of_injective hinjH_pred, Finset.mem_val,
      _root_.SimpleGraph.mem_neighborFinset, he_pred v,
      Multiset.mem_map_of_injective hinj_pred, Finset.mem_val,
      _root_.SimpleGraph.mem_neighborFinset] at hmem_iff
    exact hmem_iff
  · have h0 := _root_.SimpleGraph.refinementColoring_eq_of_le (Nat.zero_le n) (hf_col v)
    rwa [_root_.SimpleGraph.refinementColoring_zero,
      _root_.SimpleGraph.refinementColoring_zero] at h0

/-- Completeness of color refinement on discrete graphs: when `G`'s stable coloring is discrete,
`(G, χ₀)` and `(H, ψ₀)` are color-preservingly isomorphic if and only if their round-`|V|`
color histograms coincide. -/
theorem nonempty_vertexColoredIso_iff_colorHistogram_eq_of_ker_eq_bot
    [Fintype V] [Fintype W] {G : _root_.SimpleGraph V} [G.LocallyFinite]
    {H : _root_.SimpleGraph W} [H.LocallyFinite] {χ₀ : V → α} {ψ₀ : W → α}
    (hbot : Setoid.ker (stableColoring G χ₀) = ⊥) :
    Nonempty (VertexColoredIso G χ₀ H ψ₀) ↔
      G.colorHistogram χ₀ (Fintype.card V) = H.colorHistogram ψ₀ (Fintype.card V) :=
  ⟨fun ⟨φ⟩ => (φ.colorHistogram_eq (Fintype.card V)).symm,
    nonempty_vertexColoredIso_of_colorHistogram_eq_of_ker_eq_bot hbot⟩

/-- A finite vertex-colored simple graph `(G, χ₀)` is **refinable** (also called *compact* with
respect to color refinement) if its full color-preserving automorphism orbit partition coincides
with its stable color-refinement partition. -/
@[expose]
def IsRefinable [Fintype V] (G : _root_.SimpleGraph V) [G.LocallyFinite] (χ₀ : V → α) : Prop :=
  orbitSetoid G χ₀ ⊤ = Setoid.ker (stableColoring G χ₀)

/-- Refinability holds as soon as every pair of vertices with equal stable colors lies in a
single `VertexColoredAut G χ₀`-orbit. -/
theorem isRefinable_iff_forall_exists_aut [Fintype V] {G : _root_.SimpleGraph V}
    [G.LocallyFinite] {χ₀ : V → α} :
    IsRefinable G χ₀ ↔
      ∀ u v : V, stableColoring G χ₀ u = stableColoring G χ₀ v →
        ∃ φ : VertexColoredAut G χ₀, φ u = v := by
  constructor
  · intro h u v huv
    have horb : (orbitSetoid G χ₀ ⊤) u v := h.symm ▸ huv
    obtain ⟨φ, _, hφ⟩ := horb
    exact ⟨φ, hφ⟩
  · intro h
    refine le_antisymm (orbitSetoid_le_ker_stableColoring ⊤) fun u v huv => ?_
    obtain ⟨φ, hφ⟩ := h u v huv
    exact ⟨φ, Subgroup.mem_top φ, hφ⟩

/-- Every finite vertex-colored graph whose stable coloring is discrete is refinable. -/
theorem IsRefinable.of_ker_stableColoring_eq_bot [Fintype V] {G : _root_.SimpleGraph V}
    [G.LocallyFinite] {χ₀ : V → α} (hbot : Setoid.ker (stableColoring G χ₀) = ⊥) :
    IsRefinable G χ₀ := by
  unfold IsRefinable
  rw [hbot]
  exact le_bot_iff.mp (hbot ▸ orbitSetoid_le_ker_stableColoring ⊤)

/-! ### Private Non-Vacuity Check -/

private example : IsRefinable (_root_.SimpleGraph.cycleGraph 4) (fun _ => ()) := by
  refine isRefinable_iff_forall_exists_aut.mpr fun u v _ => ?_
  let shift : Fin 4 ≃ Fin 4 := Equiv.addRight (v - u)
  refine ⟨⟨⟨shift, fun {x y} => ?_⟩, fun _ => rfl⟩, ?_⟩
  · fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> decide
  · change shift u = v
    simp [shift]

end DiscreteAndRefinable

end SimpleGraph

end PaperLib
