/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import Mathlib.Algebra.BigOperators.Fin

/-!
# Graph 1-Sums, Cut-Vertex Resistance Additivity, Tree Distance, and Mesh–Star Transform

Graph-theoretic and electrical-network theory of 1-sums (vertex sums / 1-separations) and
mesh–star transformations:

1. **Simple-graph 1-sum**: `SimpleGraph.OneSumVertex`, `oneSumInl`, `oneSumInr`, `oneSum`,
   `oneSumIsoGlue`, connectivity, trees, distances, degrees, cardinalities, and
   `IsTree.exists_oneSum_decomp`.
2. **Resistor-network 1-sum & cut-vertex additivity**: `ElectricalNetwork.ResistorNetwork.oneSum`,
   `supportGraph_oneSum`, `connected_oneSum_iff`, and cut-vertex resistance additivity via
   `IsUnitPotential` extension, specializing to `SimpleGraph.oneSum`.
3. **Tree effective resistance equals graph distance**:
   `SimpleGraph.IsTree.effectiveResistance_eq_dist` (`T.effectiveResistance 1 u v = T.dist u v`).
4. **Mesh–star transform**: `meshNetwork`, `starConductanceNetwork`, `attachMesh`, `attachStar`,
   and `effectiveResistance_attachStar_eq_attachMesh`.
5. **Concrete nontrivial witnesses**: `pathGraph 3` / `oneSum` cut-vertex additivity, `cycleGraph 3`
   non-cut separation, and `K₃` vs `S₄(3)` mesh–star identity.

## Main declarations

- `SimpleGraph.OneSumVertex`, `SimpleGraph.oneSumInl`, `SimpleGraph.oneSumInr`,
  `SimpleGraph.oneSum`, `SimpleGraph.oneSumIsoGlue`, `SimpleGraph.connected_oneSum_iff`,
  `SimpleGraph.isTree_oneSum_iff`, `SimpleGraph.degree_oneSum_inl_of_ne`,
  `SimpleGraph.degree_oneSum_inl_self`, `SimpleGraph.degree_oneSum_inr_of_ne`,
  `SimpleGraph.card_edgeFinset_oneSum`, `SimpleGraph.card_oneSum`,
  `SimpleGraph.IsTree.exists_two_le_degree_of_three_le_card`,
  `SimpleGraph.IsTree.exists_oneSum_decomp`.
- `ElectricalNetwork.ResistorNetwork.oneSum`, `supportGraph_oneSum`, `connected_oneSum_iff`,
  `effectiveResistance_oneSum_inl`, `effectiveResistance_oneSum_inr`,
  `effectiveResistance_oneSum_inl_inr`, `SimpleGraph.effectiveResistance_oneSum_inl`,
  `SimpleGraph.effectiveResistance_oneSum_inr`, `SimpleGraph.effectiveResistance_oneSum_inl_inr`.
- `SimpleGraph.IsTree.effectiveResistance_eq_dist`,
  `SimpleGraph.IsTree.effectiveResistance_eq_mul_dist`.
- `ElectricalNetwork.meshNetwork`, `ElectricalNetwork.starConductanceNetwork`,
  `ElectricalNetwork.attachMesh`, `ElectricalNetwork.mapAttachStar`,
  `ElectricalNetwork.attachStar`, `ElectricalNetwork.effectiveResistance_attachStar_eq_attachMesh`.
- `SimpleGraph.pathGraph_three_oneSum_witness`, `SimpleGraph.cycleGraph_three_non_cut_witness`,
  `ElectricalNetwork.mesh_star_fin_three_witness`.

## References

* Nolan Faught, Mark Kempton, Adam Knudson, *A 1-Separation Formula for the Graph Kemeny
  Constant and Braess Edges*, arXiv:2108.01061 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Simple-Graph 1-Sum, Gluing Equivalence, and Tree Decomposition -/

section OneSumCore

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Vertex type of the 1-sum of `V₁` and `V₂` identifying `v₁ : V₁` with `v₂ : V₂`. -/
abbrev OneSumVertex (V₁ V₂ : Type*) (v₂ : V₂) : Type _ := V₁ ⊕ {b : V₂ // b ≠ v₂}

/-- Canonical left vertex inclusion `V₁ → OneSumVertex V₁ V₂ v₂`. -/
def oneSumInl {v₂ : V₂} (a : V₁) : OneSumVertex V₁ V₂ v₂ := Sum.inl a

theorem oneSumInl_def {v₂ : V₂} (a : V₁) : (oneSumInl a : OneSumVertex V₁ V₂ v₂) = .inl a := rfl
theorem oneSumInl_injective (v₂ : V₂) :
    Function.Injective (oneSumInl (V₁ := V₁) (V₂ := V₂) (v₂ := v₂)) := Sum.inl_injective
@[simp, grind =] theorem oneSumInl_inj {v₂ : V₂} {a₁ a₂ : V₁} :
    (oneSumInl a₁ : OneSumVertex V₁ V₂ v₂) = oneSumInl a₂ ↔ a₁ = a₂ :=
  (oneSumInl_injective v₂).eq_iff

/-- Canonical right vertex inclusion `V₂ → OneSumVertex V₁ V₂ v₂`, mapping `v₂ ↦ Sum.inl v₁`
and `b ≠ v₂` to `Sum.inr ⟨b, hb⟩`. -/
noncomputable def oneSumInr (v₁ : V₁) (v₂ : V₂) (b : V₂) : OneSumVertex V₁ V₂ v₂ :=
  @dite _ (b = v₂) (Classical.propDecidable _) (fun _ ↦ .inl v₁) (fun hb ↦ .inr ⟨b, hb⟩)

theorem oneSumInr_def (v₁ : V₁) (v₂ : V₂) (b : V₂) : oneSumInr v₁ v₂ b =
    @dite _ (b = v₂) (Classical.propDecidable _) (fun _ ↦ .inl v₁) (fun hb ↦ .inr ⟨b, hb⟩) := rfl
@[simp, grind =] theorem oneSumInr_self (v₁ : V₁) (v₂ : V₂) :
    oneSumInr v₁ v₂ v₂ = .inl v₁ := by classical simp [oneSumInr_def]
@[simp, grind =] theorem oneSumInr_of_ne (v₁ : V₁) {v₂ b : V₂} (hb : b ≠ v₂) :
    oneSumInr v₁ v₂ b = .inr ⟨b, hb⟩ := by classical simp [oneSumInr_def, hb]

theorem oneSumInr_injective (v₁ : V₁) (v₂ : V₂) : Function.Injective (oneSumInr v₁ v₂) := by
  intro b₁ b₂ h; by_cases h₁ : b₁ = v₂ <;> by_cases h₂ : b₂ = v₂
  · exact h₁.trans h₂.symm
  · simp [h₁, h₂] at h
  · simp [h₁, h₂] at h
  · simpa [h₁, h₂] using h

@[simp, grind =] theorem oneSumInr_inj {v₁ : V₁} {v₂ b₁ b₂ : V₂} :
    oneSumInr v₁ v₂ b₁ = oneSumInr v₁ v₂ b₂ ↔ b₁ = b₂ := (oneSumInr_injective v₁ v₂).eq_iff
@[simp, grind =] theorem oneSumInr_eq_inl_iff {v₁ a : V₁} {v₂ b : V₂} :
    oneSumInr v₁ v₂ b = .inl a ↔ b = v₂ ∧ a = v₁ := by
  by_cases hb : b = v₂ <;> [subst hb; skip] <;> [simp [eq_comm]; simp [hb]]
@[simp, grind =] theorem inl_eq_oneSumInr_iff {v₁ a : V₁} {v₂ b : V₂} :
    .inl a = oneSumInr v₁ v₂ b ↔ b = v₂ ∧ a = v₁ := by rw [eq_comm, oneSumInr_eq_inl_iff]
@[simp, grind =] theorem oneSumInr_eq_inr_iff {v₁ : V₁} {v₂ b : V₂} {b' : {x : V₂ // x ≠ v₂}} :
    oneSumInr v₁ v₂ b = .inr b' ↔ b = b'.val := by
  by_cases hb : b =
      v₂ <;> [subst hb; skip] <;> [simp [Ne.symm b'.property]; simp [hb, Subtype.ext_iff]]
@[simp, grind =] theorem inr_eq_oneSumInr_iff {v₁ : V₁} {v₂ b : V₂} {b' : {x : V₂ // x ≠ v₂}} :
    .inr b' = oneSumInr v₁ v₂ b ↔ b = b'.val := by rw [eq_comm, oneSumInr_eq_inr_iff]

theorem oneSumVertex_eq_inl_or_inr (v₁ : V₁) (v₂ : V₂) (x : OneSumVertex V₁ V₂ v₂) :
    (∃ a : V₁, x = .inl a) ∨ (∃ b : V₂, x = oneSumInr v₁ v₂ b) := by
  rcases x with a | ⟨b, hb⟩ <;>
    [exact Or.inl ⟨a, rfl⟩; exact Or.inr ⟨b, (oneSumInr_of_ne v₁ hb).symm⟩]

/-- The 1-sum (vertex sum) of `G₁` and `G₂` identifying `v₁ : V₁` and `v₂ : V₂`. -/
def oneSum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    SimpleGraph (OneSumVertex V₁ V₂ v₂) where
  Adj
    | .inl a₁, .inl a₂ => G₁.Adj a₁ a₂ | .inl a₁, .inr b₂ => a₁ = v₁ ∧ G₂.Adj v₂ b₂.val
    | .inr b₁, .inl a₂ => a₂ = v₁ ∧ G₂.Adj b₁.val v₂ | .inr b₁, .inr b₂ => G₂.Adj b₁.val b₂.val
  symm := ⟨by rintro (a₁ | b₁) (a₂ | b₂) h <;> first | exact h.symm | exact ⟨h.1, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (a | b) h <;> [exact G₁.loopless.irrefl a h; exact G₂.loopless.irrefl b.val h]⟩

/-- Decidability of adjacency in `G₁.oneSum G₂ v₁ v₂`. -/
instance instDecidableRelOneSumAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (v₁ : V₁) (v₂ : V₂) :
    DecidableRel (G₁.oneSum G₂ v₁ v₂).Adj
  | .inl a₁, .inl a₂ => ‹DecidableRel G₁.Adj› a₁ a₂
  | .inl a₁, .inr b₂ => inferInstanceAs (Decidable (a₁ = v₁ ∧ G₂.Adj v₂ b₂.val))
  | .inr b₁, .inl a₂ => inferInstanceAs (Decidable (a₂ = v₁ ∧ G₂.Adj b₁.val v₂))
  | .inr b₁, .inr b₂ => ‹DecidableRel G₂.Adj› b₁.val b₂.val

@[simp, grind =] theorem oneSum_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a₁ a₂ : V₁) :
    (G₁.oneSum G₂ v₁ v₂).Adj (.inl a₁) (.inl a₂) ↔ G₁.Adj a₁ a₂ := Iff.rfl
@[simp, grind =] theorem oneSum_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a₁ : V₁) (b₂ : {b : V₂ // b ≠ v₂}) :
    (G₁.oneSum G₂ v₁ v₂).Adj (.inl a₁) (.inr b₂) ↔ a₁ = v₁ ∧ G₂.Adj v₂ b₂.val := Iff.rfl
@[simp, grind =] theorem oneSum_adj_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b₁ : {b : V₂ // b ≠ v₂}) (a₂ : V₁) :
    (G₁.oneSum G₂ v₁ v₂).Adj (.inr b₁) (.inl a₂) ↔ a₂ = v₁ ∧ G₂.Adj b₁.val v₂ := Iff.rfl
@[simp, grind =] theorem oneSum_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b₁ b₂ : {b : V₂ // b ≠ v₂}) :
    (G₁.oneSum G₂ v₁ v₂).Adj (.inr b₁) (.inr b₂) ↔ G₂.Adj b₁.val b₂.val := Iff.rfl
@[simp, grind =] theorem oneSumInl_adj_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a₁ a₂ : V₁) :
    (G₁.oneSum G₂ v₁ v₂).Adj (oneSumInl a₁) (oneSumInl a₂) ↔ G₁.Adj a₁ a₂ := Iff.rfl
@[simp, grind =] theorem oneSumInr_adj_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b₁ b₂ : V₂) :
    (G₁.oneSum G₂ v₁ v₂).Adj (oneSumInr v₁ v₂ b₁) (oneSumInr v₁ v₂ b₂) ↔ G₂.Adj b₁ b₂ := by
  by_cases h₁ : b₁ = v₂ <;> by_cases h₂ : b₂ = v₂ <;>
    first | (subst h₁; subst h₂; simp) | (subst h₁; simp [h₂]) |
      (subst h₂; simp [h₁]) | simp [h₁, h₂]

/-- Adjacency characterization of `G₁.oneSum G₂ v₁ v₂` via `oneSumInl` and `oneSumInr`. -/
theorem oneSum_adj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (x y : OneSumVertex V₁ V₂ v₂) : (G₁.oneSum G₂ v₁ v₂).Adj x y ↔
      (∃ a₁ a₂ : V₁, oneSumInl a₁ = x ∧ oneSumInl a₂ = y ∧ G₁.Adj a₁ a₂) ∨
      (∃ b₁ b₂ : V₂, oneSumInr v₁ v₂ b₁ = x ∧ oneSumInr v₁ v₂ b₂ = y ∧ G₂.Adj b₁ b₂) := by
  refine ⟨?_, ?_⟩
  · rcases x with a₁ | ⟨b₁, hb₁⟩ <;> rcases y with a₂ | ⟨b₂, hb₂⟩
    · exact fun h ↦ Or.inl ⟨a₁, a₂, rfl, rfl, h⟩
    · rintro ⟨ha₁, h⟩; rw [ha₁]
      exact Or.inr ⟨v₂, b₂, oneSumInr_self v₁ v₂, oneSumInr_of_ne v₁ hb₂, h⟩
    · rintro ⟨ha₂, h⟩; rw [ha₂]
      exact Or.inr ⟨b₁, v₂, oneSumInr_of_ne v₁ hb₁, oneSumInr_self v₁ v₂, h⟩
    · exact fun h ↦ Or.inr ⟨b₁, b₂, oneSumInr_of_ne v₁ hb₁, oneSumInr_of_ne v₁ hb₂, h⟩
  · rintro (⟨a₁, a₂, rfl, rfl, h⟩ | ⟨b₁, b₂, rfl, rfl, h⟩)
    · exact h
    · exact (oneSumInr_adj_iff G₁ G₂ v₁ v₂ b₁ b₂).mpr h

/-- Non-cut vertices from opposite summands are never adjacent in `G₁.oneSum G₂ v₁ v₂`. -/
theorem not_oneSum_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    {a : V₁} {b : V₂} (ha : a ≠ v₁) (hb : b ≠ v₂) :
    ¬ (G₁.oneSum G₂ v₁ v₂).Adj (oneSumInl a) (oneSumInr v₁ v₂ b) := by simp [oneSumInl_def, hb, ha]

/-- Canonical induced graph embedding of `G₁` into `G₁.oneSum G₂ v₁ v₂`. -/
def oneSumInlEmb (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    G₁ ↪g G₁.oneSum G₂ v₁ v₂ :=
  ⟨⟨oneSumInl, oneSumInl_injective v₂⟩, oneSumInl_adj_iff G₁ G₂ v₁ v₂ _ _⟩

/-- Canonical induced graph embedding of `G₂` into `G₁.oneSum G₂ v₁ v₂`. -/
noncomputable def oneSumInrEmb (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    G₂ ↪g G₁.oneSum G₂ v₁ v₂ :=
  ⟨⟨oneSumInr v₁ v₂, oneSumInr_injective v₁ v₂⟩, oneSumInr_adj_iff G₁ G₂ v₁ v₂ _ _⟩

@[simp, grind =] theorem oneSumInlEmb_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (a : V₁) : oneSumInlEmb G₁ G₂ v₁ v₂ a = oneSumInl a := rfl
@[simp, grind =] theorem oneSumInrEmb_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) (b : V₂) : oneSumInrEmb G₁ G₂ v₁ v₂ b = oneSumInr v₁ v₂ b := rfl

end OneSumCore

/-! ### 2. Connection to `SimpleGraph.Gluing` -/

section OneSumGluing
variable {V₁ V₂ : Type*}

/-- Canonical induced-subgraph isomorphism between `{v₁}` in `G₁` and `{v₂}` in `G₂`. -/
def oneSumSingletonIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    G₁.induce ({v₁} : Set V₁) ≃g G₂.induce ({v₂} : Set V₂) where
  toFun _ := ⟨v₂, rfl⟩; invFun _ := ⟨v₁, rfl⟩
  left_inv x := Subtype.ext (Set.mem_singleton_iff.mp x.property).symm
  right_inv y := Subtype.ext (Set.mem_singleton_iff.mp y.property).symm
  map_rel_iff' {x y} := by
    have hxy : x = y := Subtype.ext
      ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm)
    subst hxy; simp

/-- Isomorphism identifying `G₁.oneSum G₂ v₁ v₂` with `SimpleGraph.glue φ`. -/
noncomputable def oneSumIsoGlue {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {v₁ : V₁} {v₂ : V₂}
    (φ : G₁.induce ({v₁} : Set V₁) ≃g G₂.induce ({v₂} : Set V₂)) :
    G₁.oneSum G₂ v₁ v₂ ≃g SimpleGraph.glue φ where
  toFun | .inl a => gluingInl φ a | .inr b => gluingInr φ b.val
  invFun u := match gluingVertexEquivSum φ u with
    | .inl a => .inl a | .inr b => .inr ⟨b.val, fun hb ↦ b.property (Set.mem_singleton_iff.mpr hb)⟩
  left_inv
    | .inl a => by simp [gluingVertexEquivSum_inl]
    | .inr ⟨b, hb⟩ => by
      simp [gluingVertexEquivSum_inr_of_notMem φ (fun h ↦ hb (Set.mem_singleton_iff.mp h))]
  right_inv u := by
    rcases gluingVertex_eq_inl_or_inr φ u with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp [gluingVertexEquivSum_inl]
    · by_cases hb : b ∈ ({v₂} : Set V₂)
      · have hmem := gluingVertexEquivSum_inr_of_mem φ hb; dsimp only; rw [hmem]
        have hbv : b = v₂ := Set.mem_singleton_iff.mp hb; subst hbv
        exact (gluingInr_apply_eq_gluingInl φ ⟨b, hb⟩).symm
      · have hnmem := gluingVertexEquivSum_inr_of_notMem φ hb; dsimp only; rw [hnmem]
  map_rel_iff' {x y} := by
    have hφ : (φ.symm ⟨v₂, rfl⟩).val = v₁ := Set.mem_singleton_iff.mp (φ.symm ⟨v₂, rfl⟩).property
    have hginl : gluingInr φ v₂ = gluingInl φ v₁ := by
      have h := gluingInr_apply_eq_gluingInl φ ⟨v₂, rfl⟩; rwa [hφ] at h
    have hcross : ∀ {a : V₁} {b : V₂} (hb : b ≠ v₂),
        (glue φ).Adj (gluingInl φ a) (gluingInr φ b) ↔ (a = v₁ ∧ G₂.Adj v₂ b) := by
      intro a b hb; refine ⟨fun h ↦ ?_, fun ⟨ha, hadj⟩ ↦ ?_⟩
      · by_cases ha : a = v₁
        · subst ha; rw [← hginl, glue_adj_inr_inr] at h; exact ⟨rfl, h⟩
        · exact absurd h (not_glue_adj_inl_inr φ ha hb)
      · subst ha; rw [← hginl, glue_adj_inr_inr]; exact hadj
    rcases x with a₁ | ⟨b₁, hb₁⟩ <;> rcases y with a₂ | ⟨b₂, hb₂⟩
    · simp [glue_adj_inl_inl]
    · exact hcross hb₂
    · rw [(glue φ).adj_comm, (G₁.oneSum G₂ v₁ v₂).adj_comm]; exact hcross hb₁
    · simp [glue_adj_inr_inr]

@[simp, grind =] theorem oneSumIsoGlue_apply_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} (φ : G₁.induce ({v₁} : Set V₁) ≃g G₂.induce ({v₂} : Set V₂)) (a : V₁) :
    oneSumIsoGlue φ (.inl a) = gluingInl φ a := rfl
@[simp, grind =] theorem oneSumIsoGlue_apply_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} (φ : G₁.induce ({v₁} : Set V₁) ≃g G₂.induce ({v₂} : Set V₂))
    (b : {x : V₂ // x ≠ v₂}) : oneSumIsoGlue φ (.inr b) = gluingInr φ b.val := rfl
@[simp, grind =] theorem oneSumIsoGlue_symm_apply_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} (φ : G₁.induce ({v₁} : Set V₁) ≃g G₂.induce ({v₂} : Set V₂)) (a : V₁) :
    (oneSumIsoGlue φ).symm (gluingInl φ a) = .inl a := (oneSumIsoGlue φ).symm_apply_apply (.inl a)
@[simp, grind =] theorem oneSumIsoGlue_symm_apply_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v₁ : V₁} {v₂ : V₂} (φ : G₁.induce ({v₁} : Set V₁) ≃g G₂.induce ({v₂} : Set V₂)) (b : V₂) :
    (oneSumIsoGlue φ).symm (gluingInr φ b) = oneSumInr v₁ v₂ b := by
  by_cases hb : b = v₂
  · subst hb
    have hφ : (φ.symm ⟨b, rfl⟩).val = v₁ := Set.mem_singleton_iff.mp (φ.symm ⟨b, rfl⟩).property
    have hginl : gluingInr φ b = gluingInl φ v₁ := by
      have h := gluingInr_apply_eq_gluingInl φ ⟨b, rfl⟩; rwa [hφ] at h
    rw [hginl, oneSumIsoGlue_symm_apply_inl, oneSumInr_self]
  · rw [oneSumInr_of_ne v₁ hb]; exact (oneSumIsoGlue φ).symm_apply_apply (.inr ⟨b, hb⟩)

end OneSumGluing

/-! ### 3. Connectivity, Trees, Distances, Degrees, and Cardinalities of 1-Sums -/

section OneSumProperties

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

private def oneSumProjLeft {v₂ : V₂} (v₁ : V₁) : OneSumVertex V₁ V₂ v₂ → V₁
  | .inl a => a | .inr _ => v₁
private def oneSumProjRight (v₂ : V₂) : OneSumVertex V₁ V₂ v₂ → V₂
  | .inl _ => v₂ | .inr b => b.val

@[simp] private lemma oneSumProjLeft_oneSumInr (v₁ : V₁) (v₂ : V₂) (b : V₂) :
    oneSumProjLeft v₁ (oneSumInr v₁ v₂ b) = v₁ := by
  by_cases hb : b = v₂ <;> [subst hb; skip] <;> [simp [oneSumProjLeft]; simp [oneSumProjLeft, hb]]
@[simp] private lemma oneSumProjRight_oneSumInr (v₁ : V₁) (v₂ : V₂) (b : V₂) :
    oneSumProjRight v₂ (oneSumInr v₁ v₂ b) = b := by
  by_cases hb : b = v₂ <;> [subst hb; skip] <;> [simp [oneSumProjRight]; simp [oneSumProjRight, hb]]

private def walkNilOfEq {G : SimpleGraph V₁} {x y : V₁} (h : x = y) : G.Walk x y := h ▸ .nil

@[simp] private lemma walkNilOfEq_length {G : SimpleGraph V₁} {x y : V₁} (h : x = y) :
    (walkNilOfEq (G := G) h).length = 0 := by subst h; rfl

@[simp] private lemma walkNilOfEq_edges {G : SimpleGraph V₁} {x y : V₁} (h : x = y) :
    (walkNilOfEq (G := G) h).edges = [] := by subst h; rfl

private def walkStepLeft {v₁ : V₁} {v₂ : V₂} {u z : OneSumVertex V₁ V₂ v₂}
    (h : (G₁.oneSum G₂ v₁ v₂).Adj u z) : G₁.Walk (oneSumProjLeft v₁ u) (oneSumProjLeft v₁ z) :=
  match u, z, h with
  | .inl a₁, .inl a₂, h => .cons ((oneSum_adj_inl_inl G₁ G₂ v₁ v₂ a₁ a₂).mp h) .nil
  | .inl _, .inr _, h => walkNilOfEq ((oneSum_adj_inl_inr G₁ G₂ v₁ v₂ _ _).mp h).1
  | .inr _, .inl _, h => walkNilOfEq ((oneSum_adj_inr_inl G₁ G₂ v₁ v₂ _ _).mp h).1.symm
  | .inr _, .inr _, _ => .nil

private def walkStepRight {v₁ : V₁} {v₂ : V₂} {u z : OneSumVertex V₁ V₂ v₂}
    (h : (G₁.oneSum G₂ v₁ v₂).Adj u z) : G₂.Walk (oneSumProjRight v₂ u) (oneSumProjRight v₂ z) :=
  match u, z, h with
  | .inl _, .inl _, _ => .nil
  | .inl _, .inr _, h => .cons ((oneSum_adj_inl_inr G₁ G₂ v₁ v₂ _ _).mp h).2 .nil
  | .inr _, .inl _, h => .cons ((oneSum_adj_inr_inl G₁ G₂ v₁ v₂ _ _).mp h).2 .nil
  | .inr b₁, .inr b₂, h => .cons ((oneSum_adj_inr_inr G₁ G₂ v₁ v₂ b₁ b₂).mp h) .nil

private def walkProjLeft {v₁ : V₁} {v₂ : V₂} {x y : OneSumVertex V₁ V₂ v₂} :
    (G₁.oneSum G₂ v₁ v₂).Walk x y → G₁.Walk (oneSumProjLeft v₁ x) (oneSumProjLeft v₁ y)
  | .nil => .nil
  | .cons h p => (walkStepLeft h).append (walkProjLeft p)

private def walkProjRight {v₁ : V₁} {v₂ : V₂} {x y : OneSumVertex V₁ V₂ v₂} :
    (G₁.oneSum G₂ v₁ v₂).Walk x y → G₂.Walk (oneSumProjRight v₂ x) (oneSumProjRight v₂ y)
  | .nil => .nil
  | .cons h p => (walkStepRight h).append (walkProjRight p)

private lemma length_walkProjLeft_add_length_walkProjRight {v₁ : V₁} {v₂ : V₂}
    {x y : OneSumVertex V₁ V₂ v₂} (p : (G₁.oneSum G₂ v₁ v₂).Walk x y) :
    (walkProjLeft p).length + (walkProjRight p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons u z _ h q ih =>
    have hstep : (walkStepLeft h).length + (walkStepRight h).length = 1 := by
      rcases u with a₁ | b₁ <;> rcases z with a₂ | b₂ <;>
        dsimp only [walkStepLeft, walkStepRight, oneSumProjLeft, oneSumProjRight]
      · rfl
      · rw [walkNilOfEq_length]; rfl
      · rw [walkNilOfEq_length]; rfl
      · rfl
    simp only [walkProjLeft, walkProjRight, Walk.length_append, Walk.length_cons]; omega

private lemma mem_edges_of_mem_edges_walkProjLeft {v₁ : V₁} {v₂ : V₂}
    {x y : OneSumVertex V₁ V₂ v₂} (p : (G₁.oneSum G₂ v₁ v₂).Walk x y) {e : Sym2 V₁}
    (he : e ∈ (walkProjLeft p).edges) : Sym2.map (oneSumInl (v₂ := v₂)) e ∈ p.edges := by
  induction p with
  | nil => simp [walkProjLeft] at he
  | @cons u z _ h q ih =>
    simp only [walkProjLeft, Walk.edges_append, List.mem_append] at he
    rw [Walk.edges_cons, List.mem_cons]
    rcases he with he | he
    · left
      rcases u with a₁ | b₁ <;> rcases z with a₂ | b₂ <;>
        dsimp only [walkStepLeft, oneSumProjLeft] at he
      · rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he; subst he; rfl
      · rw [walkNilOfEq_edges] at he; cases he
      · rw [walkNilOfEq_edges] at he; cases he
      · cases he
    · exact Or.inr (ih he)

private lemma mem_edges_of_mem_edges_walkProjRight {v₁ : V₁} {v₂ : V₂}
    {x y : OneSumVertex V₁ V₂ v₂} (p : (G₁.oneSum G₂ v₁ v₂).Walk x y) {e : Sym2 V₂}
    (he : e ∈ (walkProjRight p).edges) : Sym2.map (oneSumInr v₁ v₂) e ∈ p.edges := by
  induction p with
  | nil => simp [walkProjRight] at he
  | @cons u z _ h q ih =>
    simp only [walkProjRight, Walk.edges_append, List.mem_append] at he
    rw [Walk.edges_cons, List.mem_cons]
    rcases he with he | he
    · left
      rcases u with a₁ | b₁ <;> rcases z with a₂ | b₂ <;>
        dsimp only [walkStepRight, oneSumProjRight] at he
      · cases he
      · obtain ⟨ha, _⟩ := (oneSum_adj_inl_inr G₁ G₂ v₁ v₂ a₁ b₂).mp h; subst a₁
        rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he; subst he; simp
      · obtain ⟨ha, _⟩ := (oneSum_adj_inr_inl G₁ G₂ v₁ v₂ b₁ a₂).mp h; subst a₂
        rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he; subst he; simp
      · rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he; subst he; simp
    · exact Or.inr (ih he)

/-- A 1-sum `G₁.oneSum G₂ v₁ v₂` is connected iff both `G₁` and `G₂` are connected. -/
theorem connected_oneSum_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    (G₁.oneSum G₂ v₁ v₂).Connected ↔ G₁.Connected ∧ G₂.Connected := by
  refine ⟨fun h ↦ ⟨{ preconnected := fun a₁ a₂ ↦ ?_, nonempty := ⟨v₁⟩ },
      { preconnected := fun b₁ b₂ ↦ ?_, nonempty := ⟨v₂⟩ }⟩,
    fun ⟨h₁, h₂⟩ ↦ { preconnected := fun x y ↦ ?_, nonempty := ⟨.inl v₁⟩ }⟩
  · obtain ⟨p⟩ := h.preconnected (oneSumInl a₁) (oneSumInl a₂); exact ⟨walkProjLeft p⟩
  · obtain ⟨p⟩ := h.preconnected (oneSumInr v₁ v₂ b₁) (oneSumInr v₁ v₂ b₂)
    have hq := walkProjRight p; simp only [oneSumProjRight_oneSumInr] at hq; exact ⟨hq⟩
  · have hreach : ∀ z : OneSumVertex V₁ V₂ v₂, (G₁.oneSum G₂ v₁ v₂).Reachable (.inl v₁) z := by
      intro z; rcases oneSumVertex_eq_inl_or_inr v₁ v₂ z with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact (h₁.preconnected v₁ a).map (oneSumInlEmb G₁ G₂ v₁ v₂).toHom
      · rw [← oneSumInr_self v₁ v₂]
        exact (h₂.preconnected v₂ b).map (oneSumInrEmb G₁ G₂ v₁ v₂).toHom
    exact (hreach x).symm.trans (hreach y)

/-- A 1-sum `G₁.oneSum G₂ v₁ v₂` is a tree iff both `G₁` and `G₂` are trees. -/
theorem isTree_oneSum_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) :
    (G₁.oneSum G₂ v₁ v₂).IsTree ↔ G₁.IsTree ∧ G₂.IsTree := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hconn := (connected_oneSum_iff G₁ G₂ v₁ v₂).mp h.connected
    exact ⟨⟨hconn.1, h.isAcyclic.comap (oneSumInlEmb G₁ G₂ v₁ v₂).toHom
        (oneSumInlEmb G₁ G₂ v₁ v₂).injective⟩,
      ⟨hconn.2, h.isAcyclic.comap (oneSumInrEmb G₁ G₂ v₁ v₂).toHom
        (oneSumInrEmb G₁ G₂ v₁ v₂).injective⟩⟩
  · refine ⟨(connected_oneSum_iff G₁ G₂ v₁ v₂).mpr ⟨h₁.connected, h₂.connected⟩,
      isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
    rcases (oneSum_adj G₁ G₂ v₁ v₂ x y).mp hxy with
      ⟨a₁, a₂, rfl, rfl, ha⟩ | ⟨b₁, b₂, rfl, rfl, hb⟩
    · rw [isBridge_iff]; rintro ⟨p⟩; let q := p.mapLe (deleteEdges_le _)
      have hnot : s(a₁, a₂) ∉ (walkProjLeft q).edges := fun hmem ↦ by
        have hq := mem_edges_of_mem_edges_walkProjLeft q hmem; rw [Walk.edges_mapLe_eq_edges] at hq
        have hsub := p.edges_subset_edgeSet hq
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hsub; exact hsub.2 rfl
      exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h₁.isAcyclic ha))
        (reachable_deleteEdges_iff_exists_walk.mpr ⟨walkProjLeft q, hnot⟩)
    · rw [isBridge_iff]; rintro ⟨p⟩; let q := p.mapLe (deleteEdges_le _)
      have hnot : s(b₁, b₂) ∉ (walkProjRight q).edges := fun hmem ↦ by
        have hq := mem_edges_of_mem_edges_walkProjRight q hmem; rw [Walk.edges_mapLe_eq_edges] at hq
        have hsub := p.edges_subset_edgeSet hq
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hsub; exact hsub.2 rfl
      have hr : (G₂.deleteEdges {s(b₁, b₂)}).Reachable
          (oneSumProjRight v₂ (oneSumInr v₁ v₂ b₁)) (oneSumProjRight v₂ (oneSumInr v₁ v₂ b₂)) :=
        reachable_deleteEdges_iff_exists_walk.mpr
          ⟨walkProjRight q, by simpa [oneSumProjRight_oneSumInr] using hnot⟩
      rw [oneSumProjRight_oneSumInr, oneSumProjRight_oneSumInr] at hr
      exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h₂.isAcyclic hb)) hr

/-- Distance between two left-summand vertices in `G₁.oneSum G₂ v₁ v₂`. -/
theorem dist_oneSum_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    {i i' : V₁} (hreach : G₁.Reachable i i') :
    (G₁.oneSum G₂ v₁ v₂).dist (.inl i) (.inl i') = G₁.dist i i' := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    exact (dist_le (p.map (oneSumInlEmb G₁ G₂ v₁ v₂).toHom)).trans_eq (by rw [Walk.length_map, hp])
  · obtain ⟨p, hp⟩ := (hreach.map (oneSumInlEmb G₁ G₂ v₁ v₂).toHom).exists_walk_length_eq_dist
    have hle : G₁.dist i i' ≤ (walkProjLeft p).length := dist_le (walkProjLeft p)
    have hlen := length_walkProjLeft_add_length_walkProjRight p
    change p.length = (G₁.oneSum G₂ v₁ v₂).dist (.inl i) (.inl i') at hp; omega

/-- Distance between two right-summand vertices in `G₁.oneSum G₂ v₁ v₂`. -/
theorem dist_oneSum_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    {j j' : V₂} (hreach : G₂.Reachable j j') :
    (G₁.oneSum G₂ v₁ v₂).dist (oneSumInr v₁ v₂ j) (oneSumInr v₁ v₂ j') = G₂.dist j j' := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    exact (dist_le (p.map (oneSumInrEmb G₁ G₂ v₁ v₂).toHom)).trans_eq (by rw [Walk.length_map, hp])
  · have hr' : (G₁.oneSum G₂ v₁ v₂).Reachable (oneSumInr v₁ v₂ j) (oneSumInr v₁ v₂ j') :=
      hreach.map (oneSumInrEmb G₁ G₂ v₁ v₂).toHom
    obtain ⟨p, hp⟩ := hr'.exists_walk_length_eq_dist
    have hle : G₂.dist j j' ≤ (walkProjRight p).length :=
      calc G₂.dist j j' = G₂.dist (oneSumProjRight v₂ (oneSumInr v₁ v₂ j))
            (oneSumProjRight v₂ (oneSumInr v₁ v₂ j')) := by simp
        _ ≤ (walkProjRight p).length := dist_le (walkProjRight p)
    have hlen := length_walkProjLeft_add_length_walkProjRight p; omega

/-- Cut-vertex distance additivity in `G₁.oneSum G₂ v₁ v₂`. -/
theorem dist_oneSum_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    {i : V₁} {j : V₂} (h₁ : G₁.Reachable i v₁) (h₂ : G₂.Reachable v₂ j) :
    (G₁.oneSum G₂ v₁ v₂).dist (.inl i) (oneSumInr v₁ v₂ j) = G₁.dist i v₁ + G₂.dist v₂ j := by
  have hr₁ : (G₁.oneSum G₂ v₁ v₂).Reachable (.inl i) (.inl v₁) :=
    h₁.map (oneSumInlEmb G₁ G₂ v₁ v₂).toHom
  have hr₂ : (G₁.oneSum G₂ v₁ v₂).Reachable (.inl v₁) (oneSumInr v₁ v₂ j) := by
    rw [← oneSumInr_self v₁ v₂]; exact h₂.map (oneSumInrEmb G₁ G₂ v₁ v₂).toHom
  refine le_antisymm ?_ ?_
  · have htri := hr₁.dist_triangle_left (oneSumInr v₁ v₂ j)
    rwa [dist_oneSum_inl G₁ G₂ v₁ v₂ h₁, ← oneSumInr_self v₁ v₂,
      dist_oneSum_inr G₁ G₂ v₁ v₂ h₂] at htri
  · obtain ⟨p, hp⟩ := (hr₁.trans hr₂).exists_walk_length_eq_dist
    have hle₁ : G₁.dist i v₁ ≤ (walkProjLeft p).length :=
      calc G₁.dist i v₁ = G₁.dist (oneSumProjLeft v₁ (.inl i))
            (oneSumProjLeft v₁ (oneSumInr v₁ v₂ j)) := by rw [oneSumProjLeft_oneSumInr]; rfl
        _ ≤ (walkProjLeft p).length := dist_le (walkProjLeft p)
    have hle₂ : G₂.dist v₂ j ≤ (walkProjRight p).length :=
      calc G₂.dist v₂ j = G₂.dist (oneSumProjRight v₂ (.inl i))
            (oneSumProjRight v₂ (oneSumInr v₁ v₂ j)) := by rw [oneSumProjRight_oneSumInr]; rfl
        _ ≤ (walkProjRight p).length := dist_le (walkProjRight p)
    have hlen := length_walkProjLeft_add_length_walkProjRight p; omega

section FiniteOneSum

variable [Fintype V₁] [Fintype V₂]

/-- Vertex cardinality identity for a 1-sum: `|V(G₁ ⊕ G₂)| + 1 = |V₁| + |V₂|`. -/
theorem card_oneSum (v₂ : V₂) [Fintype (OneSumVertex V₁ V₂ v₂)] :
    Fintype.card (OneSumVertex V₁ V₂ v₂) + 1 = Fintype.card V₁ + Fintype.card V₂ := by
  classical
  have hsum : Fintype.card (OneSumVertex V₁ V₂ v₂) =
      Fintype.card V₁ + Fintype.card {b : V₂ // b ≠ v₂} := by convert Fintype.card_sum
  have hc : Fintype.card {b : V₂ // b = v₂} + Fintype.card {b : V₂ // b ≠ v₂} =
      Fintype.card V₂ := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· = v₂))
  have h1 : Fintype.card {b : V₂ // b = v₂} = 1 := Fintype.card_unique
  omega

/-- Degree of a non-cut left vertex `a ≠ v₁` in `G₁.oneSum G₂ v₁ v₂`. -/
theorem degree_oneSum_inl_of_ne (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V₁) (v₂ : V₂) {a : V₁} (ha : a ≠ v₁) :
    (G₁.oneSum G₂ v₁ v₂).degree (.inl a) = G₁.degree a := by
  rw [← G₁.card_neighborSet_eq_degree, ← (G₁.oneSum G₂ v₁ v₂).card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with | .inl a' => ⟨a', hx⟩ | .inr _ => absurd hx.1 ha
      invFun := fun ⟨a', ha'⟩ ↦ ⟨.inl a', ha'⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with a' | _ <;> [rfl; exact absurd hx.1 ha]
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Degree of the cut vertex `Sum.inl v₁` in `G₁.oneSum G₂ v₁ v₂`. -/
theorem degree_oneSum_inl_self (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V₁) (v₂ : V₂) : (G₁.oneSum G₂ v₁ v₂).degree (.inl v₁) = G₁.degree v₁ + G₂.degree v₂ := by
  rw [← (G₁.oneSum G₂ v₁ v₂).card_neighborSet_eq_degree, ← G₁.card_neighborSet_eq_degree,
    ← G₂.card_neighborSet_eq_degree, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl a' => Sum.inl ⟨a', hx⟩ | .inr b => Sum.inr ⟨b.val, hx.2⟩
      invFun := fun
        | .inl ⟨a', ha'⟩ => ⟨.inl a', ha'⟩
        | .inr ⟨b, hb⟩ => ⟨.inr ⟨b, G₂.ne_of_adj hb |>.symm⟩, ⟨rfl, hb⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with a' | ⟨b, hb⟩ <;> rfl
      right_inv := fun | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl }

/-- Degree of a non-cut right vertex `Sum.inr b` in `G₁.oneSum G₂ v₁ v₂`. -/
theorem degree_oneSum_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V₁) (v₂ : V₂) (b : {b : V₂ // b ≠ v₂}) :
    (G₁.oneSum G₂ v₁ v₂).degree (.inr b) = G₂.degree b.val := by
  rw [← G₂.card_neighborSet_eq_degree, ← (G₁.oneSum G₂ v₁ v₂).card_neighborSet_eq_degree]
  let f : (G₁.oneSum G₂ v₁ v₂).neighborSet (.inr b) → G₂.neighborSet b.val :=
    fun ⟨x, hx⟩ ↦ match x with | .inl _ => ⟨v₂, hx.2⟩ | .inr b' => ⟨b'.val, hx⟩
  refine Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    rcases x₁ with a₁ | ⟨b₁, hb₁⟩ <;> rcases x₂ with a₂ | ⟨b₂, hb₂⟩
    · obtain ⟨rfl, _⟩ := hx₁; obtain ⟨rfl, _⟩ := hx₂; rfl
    · exact absurd (congrArg Subtype.val heq).symm hb₂
    · exact absurd (congrArg Subtype.val heq) hb₁
    · have hb_eq : b₁ = b₂ := congrArg Subtype.val heq; subst hb_eq; rfl
  · rintro ⟨y, hy⟩
    by_cases hy2 : y = v₂ <;> [subst hy2; skip]
    · exact ⟨⟨.inl v₁, ⟨rfl, hy⟩⟩, rfl⟩
    · exact ⟨⟨.inr ⟨y, hy2⟩, hy⟩, rfl⟩

/-- Degree of `oneSumInr v₁ v₂ b` for `b ≠ v₂` in `G₁.oneSum G₂ v₁ v₂`. -/
theorem degree_oneSum_inr_of_ne (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V₁) (v₂ : V₂) {b : V₂} (hb : b ≠ v₂) :
    (G₁.oneSum G₂ v₁ v₂).degree (oneSumInr v₁ v₂ b) = G₂.degree b := by
  rw [oneSumInr_of_ne v₁ hb, degree_oneSum_inr]

/-- Edge cardinality identity for a 1-sum: `|E(G₁ ⊕ G₂)| = |E(G₁)| + |E(G₂)|`. -/
theorem card_edgeFinset_oneSum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V₁) (v₂ : V₂) :
    (G₁.oneSum G₂ v₁ v₂).edgeFinset.card = G₁.edgeFinset.card + G₂.edgeFinset.card := by
  have h0 := (G₁.oneSum G₂ v₁ v₂).sum_degrees_eq_twice_card_edges
  have h1 := G₁.sum_degrees_eq_twice_card_edges; have h2 := G₂.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ x : OneSumVertex V₁ V₂ v₂, (G₁.oneSum G₂ v₁ v₂).degree x =
      (∑ a : V₁, G₁.degree a) + ∑ b : V₂, G₂.degree b := by
    rw [Fintype.sum_sum_type]
    have hL : ∑ a : V₁, (G₁.oneSum G₂ v₁ v₂).degree (.inl a) =
        (∑ a : V₁, G₁.degree a) + G₂.degree v₂ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁),
        ← Finset.add_sum_erase Finset.univ (fun a ↦ G₁.degree a) (Finset.mem_univ v₁),
        degree_oneSum_inl_self, Finset.sum_congr rfl fun a ha ↦
          degree_oneSum_inl_of_ne G₁ G₂ v₁ v₂ (Finset.ne_of_mem_erase ha)]; ring
    have hR : ∑ b : {b : V₂ // b ≠ v₂}, (G₁.oneSum G₂ v₁ v₂).degree (.inr b) =
        ∑ b ∈ Finset.univ.erase v₂, G₂.degree b := by
      simp_rw [degree_oneSum_inr]
      exact (Finset.sum_subtype (Finset.univ.erase v₂) (fun _ ↦ by simp) (fun b ↦ G₂.degree b)).symm
    rw [hL, hR, ← Finset.add_sum_erase Finset.univ (fun b ↦ G₂.degree b) (Finset.mem_univ v₂)]; ring
  omega

end FiniteOneSum
end OneSumProperties

/-! ### 4. Tree 1-Sum Decomposition -/

section TreeDecomp
variable {V : Type*} {G : SimpleGraph V}

/-- Every finite tree on at least `3` vertices has an internal vertex of degree at least `2`. -/
theorem IsTree.exists_two_le_degree_of_three_le_card [Fintype V] [DecidableRel G.Adj]
    (hT : G.IsTree) (hcard : 3 ≤ Fintype.card V) : ∃ w : V, 2 ≤ G.degree w := by
  by_contra hno; push Not at hno
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h1 : ∀ w : V, G.degree w = 1 := fun w ↦ by
    have hpos : 1 ≤ G.degree w := Nat.succ_le_of_lt (lt_of_lt_of_le
      hT.connected.preconnected.minDegree_pos_of_nontrivial (G.minDegree_le_degree w))
    have hlt := hno w; omega
  have hsum := G.sum_degrees_eq_twice_card_edges; have hedge := hT.card_edgeFinset
  simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum; omega

/-- Around any vertex `w` of degree at least `2`, a finite tree `G` splits as a 1-sum of two
strictly smaller induced subtrees each having at least `2` vertices. -/
theorem IsTree.exists_oneSum_decomp_at [Fintype V] [DecidableRel G.Adj] (hT : G.IsTree)
    {w : V} (hw : 2 ≤ G.degree w) :
    ∃ (S₁ S₂ : Finset V) (hw₁ : w ∈ S₁) (hw₂ : w ∈ S₂),
      (G.induce (S₁ : Set V)).IsTree ∧ (G.induce (S₂ : Set V)).IsTree ∧
      2 ≤ S₁.card ∧ S₁.card < Fintype.card V ∧ 2 ≤ S₂.card ∧ S₂.card < Fintype.card V ∧
      Nonempty (G ≃g (G.induce (S₁ : Set V)).oneSum (G.induce (S₂ : Set V))
        ⟨w, hw₁⟩ ⟨w, hw₂⟩) := by
  classical
  have hcard_nb : 2 ≤ (G.neighborFinset w).card := by simpa using hw
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset w).card)
  have hwy : G.Adj w y := (mem_neighborFinset G w y).mp hy
  have hwz : G.Adj w z := (mem_neighborFinset G w z).mp hz
  have hbr : G.IsBridge s(w, y) := hT.isBridge_of_adj hwy
  let A₁ : Set V := G.bridgeReachSet w y; let A₂ : Set V := insert w (G.bridgeReachSet y w)
  let S₁ : Finset V := A₁.toFinset; let S₂ : Finset V := A₂.toFinset
  have hS₁ : (S₁ : Set V) = A₁ := Set.coe_toFinset A₁
  have hS₂ : (S₂ : Set V) = A₂ := Set.coe_toFinset A₂
  have hw₁ : w ∈ S₁ := by rw [← Finset.mem_coe, hS₁]; exact G.self_mem_bridgeReachSet w y
  have hw₂ : w ∈ S₂ := by rw [← Finset.mem_coe, hS₂]; exact Set.mem_insert w _
  have hT₁ : (G.induce (S₁ : Set V)).IsTree := by
    rw [hS₁]; exact hT.isTree_induce_bridgeReachSet w y
  have hT₂ : (G.induce (S₂ : Set V)).IsTree := by
    rw [hS₂, show A₂ = insert w (⋃ u ∈ ({y} : Set V), G.bridgeReachSet u w) by simp [A₂]]
    exact hT.isTree_induce_union_bridgeReachSet w {y} (Set.singleton_subset_iff.mpr hwy)
  have hz_mem_A₁ : z ∈ A₁ := by
    dsimp only [A₁]; rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hwy]
    exact Set.mem_insert_of_mem w (Set.mem_biUnion ⟨hwz, hyz.symm⟩ (G.self_mem_bridgeReachSet z w))
  have hz_not_A₂ : z ∉ A₂ := by
    rintro (rfl | hz')
    · exact hwz.ne rfl
    · exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet w
        (i := ⟨z, hwz⟩) (j := ⟨y, hwy⟩) (fun h ↦ hyz.symm (congrArg Subtype.val h)))
        (G.self_mem_bridgeReachSet z w) hz'
  have hy_mem_A₂ : y ∈ A₂ := Set.mem_insert_of_mem w (G.self_mem_bridgeReachSet y w)
  have hpair_ge : ∀ {S : Finset V} {a : V}, a ≠ w → w ∈ S → a ∈ S → 2 ≤ S.card :=
    fun ha hwS haS ↦ (Finset.card_pair ha).symm.trans_le (Finset.card_le_card fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact haS
      · rw [Finset.mem_singleton.mp hv]; exact hwS)
  have hcard₁_ge : 2 ≤ S₁.card :=
    hpair_ge hwz.ne.symm hw₁ (Finset.mem_coe.mp (hS₁.symm ▸ hz_mem_A₁))
  have hcard₂_ge : 2 ≤ S₂.card :=
    hpair_ge hwy.ne.symm hw₂ (Finset.mem_coe.mp (hS₂.symm ▸ hy_mem_A₂))
  have hcard₁_lt : S₁.card < Fintype.card V := Finset.card_lt_card ⟨Finset.subset_univ S₁,
    fun h ↦ by
      have hyA : y ∈ A₁ := hS₁ ▸ Finset.mem_coe.mpr (h (Finset.mem_univ y))
      exact hbr.notMem_bridgeReachSet hyA⟩
  have hcard₂_lt : S₂.card < Fintype.card V := Finset.card_lt_card ⟨Finset.subset_univ S₂,
    fun h ↦ by
      have hzA : z ∈ A₂ := hS₂ ▸ Finset.mem_coe.mpr (h (Finset.mem_univ z))
      exact hz_not_A₂ hzA⟩
  have hdisj_w : ∀ v : V, v ∈ A₁ → v ∈ A₂ → v = w := by
    rintro v hv₁ (hvw | hv₂)
    · exact hvw
    · exact absurd hv₂ (Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hv₁)
  let e : OneSumVertex (S₁ : Set V) (S₂ : Set V) ⟨w, hw₂⟩ ≃ V :=
    { toFun := fun | .inl a => a.val | .inr b => b.val.val
      invFun := fun v ↦
        if hv₁ : v ∈ S₁ then .inl ⟨v, hv₁⟩
        else .inr ⟨⟨v, Finset.mem_coe.mp (hS₂.symm ▸ Set.mem_insert_of_mem w
          ((hT.connected.preconnected.mem_bridgeReachSet_or_swap w y v).resolve_left
            fun h ↦ hv₁ (Finset.mem_coe.mp (hS₁.symm ▸ h))))⟩,
          fun h ↦ hv₁ (by have hvw : v = w := congrArg Subtype.val h; rw [hvw]; exact hw₁)⟩
      left_inv := fun
        | .inl ⟨a, ha⟩ => by simp [Finset.mem_coe.mp ha]
        | .inr ⟨⟨b, hb⟩, hbw⟩ => by
          simp [show b ∉ S₁ from fun h ↦ hbw (Subtype.ext (hdisj_w b (hS₁ ▸ h) (hS₂ ▸ hb)))]
      right_inv := fun v ↦ by by_cases hv₁ : v ∈ S₁ <;> simp [hv₁] }
  let iso : (G.induce (S₁ : Set V)).oneSum (G.induce (S₂ : Set V)) ⟨w, hw₁⟩ ⟨w, hw₂⟩ ≃g G :=
    { toEquiv := e
      map_rel_iff' := fun {x y'} ↦ by
        have hbr_of : ∀ {b : V} (hb : b ∈ (S₂ : Set V))
            (hbw : (⟨b, hb⟩ : (S₂ : Set V)) ≠ ⟨w, hw₂⟩), b ∈ G.bridgeReachSet y w :=
          fun {b} hb hbw ↦ by
            rcases (hS₂ ▸ Finset.mem_coe.mpr hb : b ∈ A₂) with rfl | hb'
            · exact absurd rfl hbw
            · exact hb'
        have hcross : ∀ {a : V} (ha : a ∈ (S₁ : Set V)) {b : V} (hb : b ∈ (S₂ : Set V))
            (hbw : (⟨b, hb⟩ : (S₂ : Set V)) ≠ ⟨w, hw₂⟩),
            G.Adj a b ↔ ((⟨a, ha⟩ : (S₁ : Set V)) = ⟨w, hw₁⟩ ∧ G.Adj w b) := by
          intro a ha b hb hbw; refine ⟨fun hadj ↦ ?_, fun ⟨ha', hadj⟩ ↦ ?_⟩
          · have haA : a ∈ A₁ := hS₁ ▸ Finset.mem_coe.mpr ha
            have heq := hbr.eq_of_mem_bridgeReachSet_of_adj_or_eq haA (hbr_of hb hbw) (Or.inl hadj)
            exact ⟨Subtype.ext heq.1, heq.1 ▸ hadj⟩
          · have haw : a = w := congrArg Subtype.val ha'; exact haw ▸ hadj
        rcases x with ⟨a₁, ha₁⟩ | ⟨⟨b₁, hb₁⟩, hbw₁⟩ <;>
          rcases y' with ⟨a₂, ha₂⟩ | ⟨⟨b₂, hb₂⟩, hbw₂⟩
        · rfl
        · exact hcross ha₁ hb₂ hbw₂
        · rw [G.adj_comm]; exact (hcross ha₂ hb₁ hbw₁).trans (by simp [G.adj_comm])
        · rfl }
  exact ⟨S₁, S₂, hw₁, hw₂, hT₁, hT₂, hcard₁_ge, hcard₁_lt, hcard₂_ge, hcard₂_lt, ⟨iso.symm⟩⟩

/-- Every finite tree on at least `3` vertices is isomorphic to a 1-sum of two strictly smaller
induced subtrees, each having at least `2` vertices. -/
theorem IsTree.exists_oneSum_decomp [Fintype V] (hT : G.IsTree) (hcard : 3 ≤ Fintype.card V) :
    ∃ (w : V) (S₁ S₂ : Finset V) (hw₁ : w ∈ S₁) (hw₂ : w ∈ S₂),
      (G.induce (S₁ : Set V)).IsTree ∧ (G.induce (S₂ : Set V)).IsTree ∧
      2 ≤ S₁.card ∧ S₁.card < Fintype.card V ∧ 2 ≤ S₂.card ∧ S₂.card < Fintype.card V ∧
      Nonempty (G ≃g (G.induce (S₁ : Set V)).oneSum (G.induce (S₂ : Set V)) ⟨w, hw₁⟩ ⟨w, hw₂⟩) := by
  classical
  obtain ⟨w, hw⟩ := hT.exists_two_le_degree_of_three_le_card hcard
  exact ⟨w, hT.exists_oneSum_decomp_at hw⟩

end TreeDecomp

end SimpleGraph

/-! ### 5. Resistor-Network 1-Sum and Cut-Vertex Resistance Additivity -/

namespace ElectricalNetwork

namespace ResistorNetwork

open SimpleGraph

section OneSumNetwork

variable {V₁ V₂ : Type*}

/-- The 1-sum resistor network of `N₁` and `N₂` identifying `v₁ : V₁` with `v₂ : V₂`. -/
noncomputable def oneSum (N₁ : ResistorNetwork V₁) (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) :
    ResistorNetwork (OneSumVertex V₁ V₂ v₂) where
  conductance
    | .inl a₁, .inl a₂ => N₁.conductance a₁ a₂
    | .inl a₁, .inr b₂ => @ite ℝ (a₁ = v₁) (Classical.propDecidable _) (N₂.conductance v₂ b₂.val) 0
    | .inr b₁, .inl a₂ => @ite ℝ (a₂ = v₁) (Classical.propDecidable _) (N₂.conductance b₁.val v₂) 0
    | .inr b₁, .inr b₂ => N₂.conductance b₁.val b₂.val
  conductance_nonneg := by
    classical rintro (a₁ | b₁) (a₂ | b₂)
    · exact N₁.conductance_nonneg a₁ a₂
    · dsimp only; split_ifs <;> [exact N₂.conductance_nonneg v₂ b₂.val; exact le_rfl]
    · dsimp only; split_ifs <;> [exact N₂.conductance_nonneg b₁.val v₂; exact le_rfl]
    · exact N₂.conductance_nonneg b₁.val b₂.val
  conductance_symm := by
    classical rintro (a₁ | b₁) (a₂ | b₂)
    · exact N₁.conductance_symm a₁ a₂
    · dsimp only; split_ifs <;> simp [N₂.conductance_symm]
    · dsimp only; split_ifs <;> simp [N₂.conductance_symm]
    · exact N₂.conductance_symm b₁.val b₂.val
  conductance_self := by
    rintro (a | b) <;> [exact N₁.conductance_self a; exact N₂.conductance_self b.val]

@[simp, grind =] theorem oneSum_conductance_inl_inl (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) (a₁ a₂ : V₁) :
    (N₁.oneSum N₂ v₁ v₂).conductance (.inl a₁) (.inl a₂) = N₁.conductance a₁ a₂ := rfl
@[simp, grind =] theorem oneSum_conductance_inl_inr_self (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) (b₂ : {b : V₂ // b ≠ v₂}) :
    (N₁.oneSum N₂ v₁ v₂).conductance (.inl v₁) (.inr b₂) = N₂.conductance v₂ b₂.val := by
  classical change (if v₁ = v₁ then N₂.conductance v₂ b₂.val else 0) = _; simp
@[simp, grind =] theorem oneSum_conductance_inl_inr_of_ne (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) {a₁ : V₁} (ha₁ : a₁ ≠ v₁)
    (b₂ : {b : V₂ // b ≠ v₂}) : (N₁.oneSum N₂ v₁ v₂).conductance (.inl a₁) (.inr b₂) = 0 := by
  classical change (if a₁ = v₁ then N₂.conductance v₂ b₂.val else 0) = 0; simp [ha₁]
@[simp, grind =] theorem oneSum_conductance_inr_inl_self (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) (b₁ : {b : V₂ // b ≠ v₂}) :
    (N₁.oneSum N₂ v₁ v₂).conductance (.inr b₁) (.inl v₁) = N₂.conductance b₁.val v₂ := by
  classical change (if v₁ = v₁ then N₂.conductance b₁.val v₂ else 0) = _; simp
@[simp, grind =] theorem oneSum_conductance_inr_inl_of_ne (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) (b₁ : {b : V₂ // b ≠ v₂}) {a₂ : V₁}
    (ha₂ : a₂ ≠ v₁) : (N₁.oneSum N₂ v₁ v₂).conductance (.inr b₁) (.inl a₂) = 0 := by
  classical change (if a₂ = v₁ then N₂.conductance b₁.val v₂ else 0) = 0; simp [ha₂]
@[simp, grind =] theorem oneSum_conductance_inr_inr (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) (b₁ b₂ : {b : V₂ // b ≠ v₂}) :
    (N₁.oneSum N₂ v₁ v₂).conductance (.inr b₁) (.inr b₂) = N₂.conductance b₁.val b₂.val := rfl
@[simp, grind =] theorem oneSum_conductance_oneSumInr (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) (j₁ j₂ : V₂) :
    (N₁.oneSum N₂ v₁ v₂).conductance (oneSumInr v₁ v₂ j₁) (oneSumInr v₁ v₂ j₂) =
      N₂.conductance j₁ j₂ := by
  by_cases h₁ : j₁ = v₂ <;> by_cases h₂ : j₂ = v₂ <;>
    first | (subst h₁; subst h₂; simp [N₁.conductance_self, N₂.conductance_self]) |
      (subst h₁; simp [h₂]) | (subst h₂; simp [h₁]) | simp [h₁, h₂]

/-- The support graph of `N₁.oneSum N₂ v₁ v₂` is the simple-graph 1-sum of the support graphs. -/
theorem supportGraph_oneSum (N₁ : ResistorNetwork V₁) (N₂ : ResistorNetwork V₂) (v₁ : V₁)
    (v₂ : V₂) :
    (N₁.oneSum N₂ v₁ v₂).supportGraph = N₁.supportGraph.oneSum N₂.supportGraph v₁ v₂ := by
  ext x y; rw [supportGraph_adj]
  rcases x with a₁ | ⟨b₁, hb₁⟩ <;> rcases y with a₂ | ⟨b₂, hb₂⟩
  · simp [supportGraph_adj]
  · by_cases ha₁ : a₁ = v₁ <;> [subst ha₁; skip] <;> [simp [supportGraph_adj]; simp [ha₁]]
  · by_cases ha₂ : a₂ = v₁ <;> [subst ha₂; skip] <;> [simp [supportGraph_adj]; simp [ha₂]]
  · simp [supportGraph_adj]

/-- A 1-sum resistor network is connected iff both summand networks are connected. -/
theorem connected_oneSum_iff (N₁ : ResistorNetwork V₁) (N₂ : ResistorNetwork V₂) (v₁ : V₁)
    (v₂ : V₂) : (N₁.oneSum N₂ v₁ v₂).Connected ↔ N₁.Connected ∧ N₂.Connected := by
  rw [connected_iff, connected_iff, connected_iff, supportGraph_oneSum,
    SimpleGraph.connected_oneSum_iff]

/-- Glued potential on `OneSumVertex V₁ V₂ v₂` extending `φ₁ : V₁ → ℝ` and `φ₂ : V₂ → ℝ`. -/
def oneSumPotential (v₁ : V₁) (v₂ : V₂) (φ₁ : V₁ → ℝ) (φ₂ : V₂ → ℝ) : OneSumVertex V₁ V₂ v₂ → ℝ
  | .inl a => φ₁ a | .inr b => φ₂ b.val - φ₂ v₂ + φ₁ v₁

@[simp, grind =] theorem oneSumPotential_inl (v₁ : V₁) (v₂ : V₂) (φ₁ : V₁ → ℝ) (φ₂ : V₂ → ℝ)
    (a : V₁) : oneSumPotential v₁ v₂ φ₁ φ₂ (.inl a) = φ₁ a := rfl
@[simp, grind =] theorem oneSumPotential_inr (v₁ : V₁) (v₂ : V₂) (φ₁ : V₁ → ℝ) (φ₂ : V₂ → ℝ)
    (b : {b : V₂ // b ≠ v₂}) : oneSumPotential v₁ v₂ φ₁ φ₂ (.inr b) =
        φ₂ b.val - φ₂ v₂ + φ₁ v₁ := rfl
@[simp, grind =] theorem oneSumPotential_oneSumInr (v₁ : V₁) (v₂ : V₂) (φ₁ : V₁ → ℝ)
    (φ₂ : V₂ → ℝ) (j : V₂) :
    oneSumPotential v₁ v₂ φ₁ φ₂ (oneSumInr v₁ v₂ j) = φ₂ j - φ₂ v₂ + φ₁ v₁ := by
  by_cases hj : j = v₂ <;> [subst hj; skip] <;> [simp; simp [hj]]

private lemma sum_compl_subtype_conductance [Fintype V₂] [DecidableEq V₂]
    (N₂ : ResistorNetwork V₂) (v₂ x : V₂) (f : V₂ → ℝ) (hx : f x = 0) :
    ∑ b : {b : V₂ // b ≠ x}, N₂.conductance v₂ b.val * f b.val =
      ∑ b : V₂, N₂.conductance v₂ b * f b := by
  have hsub : ∑ b : {b : V₂ // b ≠ x}, N₂.conductance v₂ b.val * f b.val =
      ∑ b ∈ Finset.univ.erase x, N₂.conductance v₂ b * f b :=
    (Finset.sum_subtype (Finset.univ.erase x) (fun _ ↦ by simp)
      (fun b ↦ N₂.conductance v₂ b * f b)).symm
  rw [hsub, ← Finset.add_sum_erase Finset.univ (fun b ↦ N₂.conductance v₂ b * f b)
    (Finset.mem_univ x), hx, mul_zero, zero_add]

private lemma sum_oneSumVertex [Fintype V₁] [Fintype V₂] [DecidableEq V₂] {v₂ : V₂}
    (instOS : Fintype (OneSumVertex V₁ V₂ v₂)) (f : OneSumVertex V₁ V₂ v₂ → ℝ) :
    @Finset.sum _ _ _ (@Finset.univ _ instOS) f =
      (∑ a : V₁, f (.inl a)) + ∑ b : {b : V₂ // b ≠ v₂}, f (.inr b) := by
  let instSum : Fintype (OneSumVertex V₁ V₂ v₂) :=
    @instFintypeSum V₁ {b : V₂ // b ≠ v₂} _ (Subtype.fintype _)
  rw [Subsingleton.elim instOS instSum]
  exact Fintype.sum_sum_type f

private lemma netCurrent_oneSumPotential_inl_of_ne [Fintype V₁] {v₂ : V₂}
    [instOS : Fintype (OneSumVertex V₁ V₂ v₂)] (N₁ : ResistorNetwork V₁) (N₂ : ResistorNetwork V₂)
    (v₁ : V₁) (φ₁ : V₁ → ℝ) (φ₂ : V₂ → ℝ) {a : V₁} (ha : a ≠ v₁) :
    (N₁.oneSum N₂ v₁ v₂).netCurrent (oneSumPotential v₁ v₂ φ₁ φ₂) (.inl a) =
      N₁.netCurrent φ₁ a := by
  classical
  have hfin : Finite V₂ := Finite.of_injective (oneSumInr v₁ v₂) (oneSumInr_injective v₁ v₂)
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  rw [netCurrent_apply, sum_oneSumVertex instOS]
  have h2 : ∑ b : {b : V₂ // b ≠ v₂}, (N₁.oneSum N₂ v₁ v₂).conductance (.inl a) (.inr b) *
      (oneSumPotential v₁ v₂ φ₁ φ₂ (.inl a) - oneSumPotential v₁ v₂ φ₁ φ₂ (.inr b)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by rw [oneSum_conductance_inl_inr_of_ne _ _ _ _ ha b, zero_mul]
  rw [h2, add_zero, netCurrent_apply]; exact Finset.sum_congr rfl fun a' _ ↦ by simp

private lemma netCurrent_oneSumPotential_inl_self [Fintype V₁] [Fintype V₂] {v₂ : V₂}
    [instOS : Fintype (OneSumVertex V₁ V₂ v₂)] (N₁ : ResistorNetwork V₁) (N₂ : ResistorNetwork V₂)
    (v₁ : V₁) (φ₁ : V₁ → ℝ) (φ₂ : V₂ → ℝ) :
    (N₁.oneSum N₂ v₁ v₂).netCurrent (oneSumPotential v₁ v₂ φ₁ φ₂) (.inl v₁) =
      N₁.netCurrent φ₁ v₁ + N₂.netCurrent φ₂ v₂ := by
  classical
  rw [netCurrent_apply, sum_oneSumVertex instOS, netCurrent_apply, netCurrent_apply]
  congr 1
  have hterm : ∀ b : {b : V₂ // b ≠ v₂}, (N₁.oneSum N₂ v₁ v₂).conductance (.inl v₁) (.inr b) *
      (oneSumPotential v₁ v₂ φ₁ φ₂ (.inl v₁) - oneSumPotential v₁ v₂ φ₁ φ₂ (.inr b)) =
      N₂.conductance v₂ b.val * (φ₂ v₂ - φ₂ b.val) := fun b ↦ by
    rw [oneSum_conductance_inl_inr_self, oneSumPotential_inl, oneSumPotential_inr]; ring
  simp_rw [hterm]
  exact sum_compl_subtype_conductance N₂ v₂ v₂ (fun b ↦ φ₂ v₂ - φ₂ b) (sub_self _)

private lemma netCurrent_oneSumPotential_inr [Fintype V₂] {v₂ : V₂}
    [instOS : Fintype (OneSumVertex V₁ V₂ v₂)] (N₁ : ResistorNetwork V₁) (N₂ : ResistorNetwork V₂)
    (v₁ : V₁) (φ₁ : V₁ → ℝ) (φ₂ : V₂ → ℝ) (b : {b : V₂ // b ≠ v₂}) :
    (N₁.oneSum N₂ v₁ v₂).netCurrent (oneSumPotential v₁ v₂ φ₁ φ₂) (.inr b) =
      N₂.netCurrent φ₂ b.val := by
  classical
  have hfin : Finite V₁ :=
    Finite.of_injective (oneSumInl (V₁ := V₁) (V₂ := V₂) (v₂ := v₂)) (oneSumInl_injective v₂)
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  rw [netCurrent_apply, sum_oneSumVertex instOS, netCurrent_apply]
  have h1 : ∑ a' : V₁, (N₁.oneSum N₂ v₁ v₂).conductance (.inr b) (.inl a') *
      (oneSumPotential v₁ v₂ φ₁ φ₂ (.inr b) - oneSumPotential v₁ v₂ φ₁ φ₂ (.inl a')) =
      N₂.conductance b.val v₂ * (φ₂ b.val - φ₂ v₂) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₁)]
    have hzero : ∑ a' ∈ Finset.univ.erase v₁,
        (N₁.oneSum N₂ v₁ v₂).conductance (.inr b) (.inl a') *
          (oneSumPotential v₁ v₂ φ₁ φ₂ (.inr b) - oneSumPotential v₁ v₂ φ₁ φ₂ (.inl a')) = 0 :=
      Finset.sum_eq_zero fun a' ha' ↦ by
        rw [oneSum_conductance_inr_inl_of_ne _ _ _ _ b (Finset.ne_of_mem_erase ha'), zero_mul]
    rw [hzero, add_zero, oneSum_conductance_inr_inl_self, oneSumPotential_inr,
      oneSumPotential_inl]; ring
  have h2 : ∑ b' : {b' : V₂ // b' ≠ v₂}, (N₁.oneSum N₂ v₁ v₂).conductance (.inr b) (.inr b') *
      (oneSumPotential v₁ v₂ φ₁ φ₂ (.inr b) - oneSumPotential v₁ v₂ φ₁ φ₂ (.inr b')) =
      ∑ b' ∈ Finset.univ.erase v₂, N₂.conductance b.val b' * (φ₂ b.val - φ₂ b') := by
    have hterm : ∀ b' : {b' : V₂ // b' ≠ v₂},
        (N₁.oneSum N₂ v₁ v₂).conductance (.inr b) (.inr b') *
          (oneSumPotential v₁ v₂ φ₁ φ₂ (.inr b) - oneSumPotential v₁ v₂ φ₁ φ₂ (.inr b')) =
        N₂.conductance b.val b'.val * (φ₂ b.val - φ₂ b'.val) := fun b' ↦ by
      rw [oneSum_conductance_inr_inr, oneSumPotential_inr, oneSumPotential_inr]; ring
    simp_rw [hterm]
    exact (Finset.sum_subtype (Finset.univ.erase v₂) (fun _ ↦ by simp)
      (fun b' ↦ N₂.conductance b.val b' * (φ₂ b.val - φ₂ b'))).symm
  rw [h1, h2, Finset.add_sum_erase Finset.univ (fun b' ↦ N₂.conductance b.val b' * (φ₂ b.val -
      φ₂ b'))
    (Finset.mem_univ v₂)]

/-- **Cut-vertex theorem (same-side left)**: effective resistance inside `N₁` is preserved in
`N₁.oneSum N₂ v₁ v₂`. -/
theorem effectiveResistance_oneSum_inl [Fintype V₁] (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) [Fintype (OneSumVertex V₁ V₂ v₂)]
    {i i' : V₁} (hreach : N₁.supportGraph.Reachable i i') :
    (N₁.oneSum N₂ v₁ v₂).effectiveResistance (.inl i) (.inl i') = N₁.effectiveResistance i i' := by
  classical
  have hfin : Finite V₂ := Finite.of_injective (oneSumInr v₁ v₂) (oneSumInr_injective v₁ v₂)
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  obtain ⟨φ₁, hφ₁⟩ := (N₁.exists_isUnitPotential_iff_reachable i i').mpr hreach
  let φ := oneSumPotential v₁ v₂ φ₁ (fun _ ↦ (0 : ℝ))
  have hφ : (N₁.oneSum N₂ v₁ v₂).IsUnitPotential (.inl i) (.inl i') φ := by
    rintro (a | b)
    · by_cases ha : a = v₁
      · subst ha; rw [netCurrent_oneSumPotential_inl_self, hφ₁ a, netCurrent_const, add_zero]
        simp [unitDemand_def]
      · rw [netCurrent_oneSumPotential_inl_of_ne _ _ _ _ _ ha, hφ₁ a]; simp [unitDemand_def]
    · rw [netCurrent_oneSumPotential_inr, netCurrent_const]; simp [unitDemand_def]
  rw [effectiveResistance_eq_of_isUnitPotential hφ, effectiveResistance_eq_of_isUnitPotential hφ₁]
  rfl

/-- **Cut-vertex theorem (same-side right)**: effective resistance inside `N₂` is preserved in
`N₁.oneSum N₂ v₁ v₂`. -/
theorem effectiveResistance_oneSum_inr [Fintype V₂] (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) [Fintype (OneSumVertex V₁ V₂ v₂)]
    {j j' : V₂} (hreach : N₂.supportGraph.Reachable j j') :
    (N₁.oneSum N₂ v₁ v₂).effectiveResistance (oneSumInr v₁ v₂ j) (oneSumInr v₁ v₂ j') =
      N₂.effectiveResistance j j' := by
  classical
  have hfin : Finite V₁ :=
    Finite.of_injective (oneSumInl (V₁ := V₁) (V₂ := V₂) (v₂ := v₂)) (oneSumInl_injective v₂)
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  obtain ⟨φ₂, hφ₂⟩ := (N₂.exists_isUnitPotential_iff_reachable j j').mpr hreach
  let φ := oneSumPotential v₁ v₂ (fun _ ↦ (0 : ℝ)) φ₂
  have hφ : (N₁.oneSum N₂ v₁ v₂).IsUnitPotential (oneSumInr v₁ v₂ j) (oneSumInr v₁ v₂ j') φ := by
    rintro (a | ⟨b, hb⟩)
    · by_cases ha : a = v₁
      · subst ha; rw [netCurrent_oneSumPotential_inl_self, netCurrent_const, zero_add, hφ₂ v₂]
        simp [unitDemand_def, eq_comm]
      · rw [netCurrent_oneSumPotential_inl_of_ne _ _ _ _ _ ha, netCurrent_const]
        simp [unitDemand_def, ha]
    · rw [netCurrent_oneSumPotential_inr, hφ₂ b]; simp [unitDemand_def, eq_comm]
  rw [effectiveResistance_eq_of_isUnitPotential hφ, effectiveResistance_eq_of_isUnitPotential hφ₂]
  simp only [φ, oneSumPotential_oneSumInr]; ring

/-- **Cut-vertex theorem**: effective resistance across a 1-separation splits additively through
the cut vertex `v₁ ~ v₂`. -/
theorem effectiveResistance_oneSum_inl_inr [Fintype V₁] [Fintype V₂] (N₁ : ResistorNetwork V₁)
    (N₂ : ResistorNetwork V₂) (v₁ : V₁) (v₂ : V₂) [Fintype (OneSumVertex V₁ V₂ v₂)]
    {i : V₁} {j : V₂} (h₁ : N₁.supportGraph.Reachable i v₁)
    (h₂ : N₂.supportGraph.Reachable v₂ j) :
    (N₁.oneSum N₂ v₁ v₂).effectiveResistance (.inl i) (oneSumInr v₁ v₂ j) =
      N₁.effectiveResistance i v₁ + N₂.effectiveResistance v₂ j := by
  classical
  obtain ⟨φ₁, hφ₁⟩ := (N₁.exists_isUnitPotential_iff_reachable i v₁).mpr h₁
  obtain ⟨φ₂, hφ₂⟩ := (N₂.exists_isUnitPotential_iff_reachable v₂ j).mpr h₂
  let φ := oneSumPotential v₁ v₂ φ₁ φ₂
  have hφ : (N₁.oneSum N₂ v₁ v₂).IsUnitPotential (.inl i) (oneSumInr v₁ v₂ j) φ := by
    rintro (a | ⟨b, hb⟩)
    · by_cases ha : a = v₁
      · subst ha; rw [netCurrent_oneSumPotential_inl_self, hφ₁ a, hφ₂ v₂]
        simp only [unitDemand_def, Sum.inl.injEq, inl_eq_oneSumInr_iff, and_true]
        by_cases hj : v₂ = j
        · subst hj; by_cases hi : a = i <;> simp [hi]
        · have hj' : j ≠ v₂ := Ne.symm hj; by_cases hi : a = i <;> simp [hi, hj, hj']
      · rw [netCurrent_oneSumPotential_inl_of_ne _ _ _ _ _ ha, hφ₁ a]; simp [unitDemand_def, ha]
    · rw [netCurrent_oneSumPotential_inr, hφ₂ b]; simp [unitDemand_def, hb, eq_comm]
  rw [effectiveResistance_eq_of_isUnitPotential hφ, effectiveResistance_eq_of_isUnitPotential hφ₁,
    effectiveResistance_eq_of_isUnitPotential hφ₂]
  simp only [φ, oneSumPotential_inl, oneSumPotential_oneSumInr]; ring

end OneSumNetwork
end ResistorNetwork
end ElectricalNetwork

namespace SimpleGraph

open ElectricalNetwork
variable {V₁ V₂ : Type*}

/-- The uniform resistor network of a simple-graph 1-sum is the 1-sum of the uniform resistor
networks. -/
theorem resistorNetwork_oneSum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂)
    (R : ℝ) :
    (G₁.oneSum G₂ v₁ v₂).resistorNetwork R =
      (G₁.resistorNetwork R).oneSum (G₂.resistorNetwork R) v₁ v₂ := by
  classical
  ext x y
  rcases x with a₁ | ⟨b₁, hb₁⟩ <;> rcases y with a₂ | ⟨b₂, hb₂⟩
  · simp [resistorNetwork_conductance]
  · by_cases ha₁ : a₁ = v₁ <;> [subst ha₁; skip] <;>
      [simp [resistorNetwork_conductance]; simp [ha₁]]
  · by_cases ha₂ : a₂ = v₁ <;> [subst ha₂; skip] <;>
      [simp [resistorNetwork_conductance]; simp [ha₂]]
  · simp [resistorNetwork_conductance]

/-- Cut-vertex theorem for simple graphs (same-side left). -/
theorem effectiveResistance_oneSum_inl [Fintype V₁] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) [Fintype (OneSumVertex V₁ V₂ v₂)] {R : ℝ} (hR : 0 < R) {i i' : V₁}
    (hreach : G₁.Reachable i i') :
    (G₁.oneSum G₂ v₁ v₂).effectiveResistance R (.inl i) (.inl i') =
      G₁.effectiveResistance R i i' := by
  rw [effectiveResistance_def, resistorNetwork_oneSum,
    ResistorNetwork.effectiveResistance_oneSum_inl _ _ _ _
      (by rwa [resistorNetwork_supportGraph_of_pos G₁ hR]), ← effectiveResistance_def]

/-- Cut-vertex theorem for simple graphs (same-side right). -/
theorem effectiveResistance_oneSum_inr [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v₁ : V₁) (v₂ : V₂) [Fintype (OneSumVertex V₁ V₂ v₂)] {R : ℝ} (hR : 0 < R) {j j' : V₂}
    (hreach : G₂.Reachable j j') :
    (G₁.oneSum G₂ v₁ v₂).effectiveResistance R (oneSumInr v₁ v₂ j) (oneSumInr v₁ v₂ j') =
      G₂.effectiveResistance R j j' := by
  rw [effectiveResistance_def, resistorNetwork_oneSum,
    ResistorNetwork.effectiveResistance_oneSum_inr _ _ _ _
      (by rwa [resistorNetwork_supportGraph_of_pos G₂ hR]), ← effectiveResistance_def]

/-- **Cut-vertex resistance additivity for simple graphs**: effective resistance across a
1-separation `G₁.oneSum G₂ v₁ v₂` equals `R_eff(G₁; i, v₁) + R_eff(G₂; v₂, j)`. -/
theorem effectiveResistance_oneSum_inl_inr [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (v₁ : V₁) (v₂ : V₂) [Fintype (OneSumVertex V₁ V₂ v₂)]
    {R : ℝ} (hR : 0 < R) {i : V₁} {j : V₂} (h₁ : G₁.Reachable i v₁) (h₂ : G₂.Reachable v₂ j) :
    (G₁.oneSum G₂ v₁ v₂).effectiveResistance R (.inl i) (oneSumInr v₁ v₂ j) =
      G₁.effectiveResistance R i v₁ + G₂.effectiveResistance R v₂ j := by
  rw [effectiveResistance_def, resistorNetwork_oneSum,
    ResistorNetwork.effectiveResistance_oneSum_inl_inr _ _ _ _
      (by rwa [resistorNetwork_supportGraph_of_pos G₁ hR])
      (by rwa [resistorNetwork_supportGraph_of_pos G₂ hR]),
    ← effectiveResistance_def, ← effectiveResistance_def]

/-! ### 6. Tree Effective Resistance Equals Graph Distance -/

private lemma isTree_effectiveResistance_two_vert {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 2) (u v : V) :
    T.effectiveResistance 1 u v = (T.dist u v : ℝ) := by
  classical
  by_cases huv : u = v
  · subst huv; simp [effectiveResistance_def]
  · have huniv : ({u, v} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair huv, hcard])
    have hadj : T.Adj u v := by
      obtain ⟨p, hp, hlen⟩ := (hT.connected u v).exists_path_of_dist
      have hp_pos : 1 ≤ p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
      have hp_le : p.length + 1 ≤ 2 := by
        rw [← Walk.length_support, ← hcard]; exact hp.support_nodup.length_le_card
      rw [← dist_eq_one_iff_adj, ← hlen]; omega
    let φ : V → ℝ := fun x ↦ if x = u then 1 else 0
    have hφ : (T.resistorNetwork 1).IsUnitPotential u v φ := by
      rw [ResistorNetwork.isUnitPotential_iff_of_ne _ huv]
      have hall : ∀ x : V, x = u ∨ x = v := fun x ↦ by
        simpa using (huniv ▸ Finset.mem_univ x : x ∈ ({u, v} : Finset V))
      have hsum_pair : ∀ f : V → ℝ, ∑ y : V, f y = f u + f v := fun f ↦ by
        rw [← huniv, Finset.sum_pair huv]
      refine ⟨?_, ?_, fun x hxu hxv ↦ (hall x).elim (absurd · hxu) (absurd · hxv)⟩
      · simp only [ResistorNetwork.netCurrent_apply, hsum_pair, φ]
        simp [resistorNetwork_conductance_of_adj one_pos hadj, Ne.symm huv]
      · simp only [ResistorNetwork.netCurrent_apply, hsum_pair, φ]
        simp [resistorNetwork_conductance_of_adj one_pos hadj.symm, Ne.symm huv]
    rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ,
      dist_eq_one_iff_adj.mpr hadj]; simp [φ, Ne.symm huv]

/-- **Tree effective resistance equals graph distance**: for any finite tree `T : SimpleGraph V`
and vertices `u, v : V`, `T.effectiveResistance 1 u v = (T.dist u v : ℝ)`. -/
theorem IsTree.effectiveResistance_eq_dist {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) : T.effectiveResistance 1 u v = (T.dist u v : ℝ) := by
  suffices h : ∀ n : ℕ, ∀ {W : Type _} [Fintype W] {G : SimpleGraph W},
      Fintype.card W = n → G.IsTree → ∀ x y : W, G.effectiveResistance 1 x y = (G.dist x y : ℝ) from
    h (Fintype.card V) rfl hT u v
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W instW G hcard hG x y; rcases le_or_gt n 2 with hle2 | hgt2
    · match n with
      | 0 => exact absurd hcard (Fintype.card_pos_iff.mpr hG.connected.nonempty).ne'
      | 1 =>
        have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hcard.le
        rw [Subsingleton.elim x y, effectiveResistance_def,
          ResistorNetwork.effectiveResistance_self, dist_self, Nat.cast_zero]
      | 2 => exact isTree_effectiveResistance_two_vert hG hcard x y
      | n + 3 => exact absurd hle2 (by omega)
    · classical
      obtain ⟨w, S₁, S₂, hw₁, hw₂, hT₁, hT₂, -, hcard₁, -, hcard₂, ⟨e⟩⟩ :=
        hG.exists_oneSum_decomp (by omega)
      let T₁ := G.induce (S₁ : Set W); let T₂ := G.induce (S₂ : Set W)
      let w₁ : (S₁ : Set W) := ⟨w, hw₁⟩; let w₂ : (S₂ : Set W) := ⟨w, hw₂⟩
      have ih₁ := ih (Fintype.card (S₁ : Set W))
        (by simpa [Fintype.card_coe, hcard] using hcard₁) rfl hT₁
      have ih₂ := ih (Fintype.card (S₂ : Set W))
        (by simpa [Fintype.card_coe, hcard] using hcard₂) rfl hT₂
      rw [← effectiveResistance_map_iso e 1 x y, ← e.dist_eq x y]
      rcases oneSumVertex_eq_inl_or_inr w₁ w₂ (e x) with ⟨i, hi⟩ | ⟨j, hj⟩ <;>
        rcases oneSumVertex_eq_inl_or_inr w₁ w₂ (e y) with ⟨i', hi'⟩ | ⟨j', hj'⟩
      · rw [hi, hi', effectiveResistance_oneSum_inl T₁ T₂ w₁ w₂ one_pos (hT₁.connected i i'),
          dist_oneSum_inl T₁ T₂ w₁ w₂ (hT₁.connected i i'), ih₁ i i']
      · rw [hi, hj', effectiveResistance_oneSum_inl_inr T₁ T₂ w₁ w₂ one_pos
            (hT₁.connected i w₁) (hT₂.connected w₂ j'), dist_oneSum_inl_inr T₁ T₂ w₁ w₂
            (hT₁.connected i w₁) (hT₂.connected w₂ j'), Nat.cast_add, ih₁ i w₁, ih₂ w₂ j']
      · rw [hj, hi', effectiveResistance_def, ResistorNetwork.effectiveResistance_symm,
          ← effectiveResistance_def, effectiveResistance_oneSum_inl_inr T₁ T₂ w₁ w₂ one_pos
            (hT₁.connected i' w₁) (hT₂.connected w₂ j), dist_comm, dist_oneSum_inl_inr T₁ T₂
            w₁ w₂ (hT₁.connected i' w₁) (hT₂.connected w₂ j), Nat.cast_add, ih₁ i' w₁, ih₂ w₂ j]
      · rw [hj, hj', effectiveResistance_oneSum_inr T₁ T₂ w₁ w₂ one_pos (hT₂.connected j j'),
          dist_oneSum_inr T₁ T₂ w₁ w₂ (hT₂.connected j j'), ih₂ j j']

/-- **Tree effective resistance equals `R * dist`** for any positive uniform edge resistance `R`. -/
theorem IsTree.effectiveResistance_eq_mul_dist {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {R : ℝ} (hR : 0 < R) (u v : V) :
    T.effectiveResistance R u v = R * (T.dist u v : ℝ) := by
  rw [effectiveResistance_scale_of_pos T hR, hT.effectiveResistance_eq_dist]

end SimpleGraph

/-! ### 7. Mesh–Star Transform -/

namespace ElectricalNetwork
section MeshStar

/-- Unit-conductance complete mesh network `K_n` on `Fin n`. -/
def meshNetwork (n : ℕ) : ResistorNetwork (Fin n) where
  conductance x y := if x = y then 0 else 1
  conductance_nonneg _ _ := by split_ifs <;> norm_num
  conductance_symm x y := by split_ifs with h1 h2 <;> simp_all [eq_comm]
  conductance_self x := by simp

theorem meshNetwork_def (n : ℕ) (x y : Fin n) :
    (meshNetwork n).conductance x y = if x = y then 0 else 1 := rfl
@[simp, grind =] theorem meshNetwork_conductance_of_ne (n : ℕ) {x y : Fin n} (h : x ≠ y) :
    (meshNetwork n).conductance x y = 1 := by simp [meshNetwork_def, h]

/-- `meshNetwork n` equals `(⊤ : SimpleGraph (Fin n)).resistorNetwork 1`. -/
theorem meshNetwork_eq_resistorNetwork (n : ℕ) :
    meshNetwork n = (⊤ : SimpleGraph (Fin n)).resistorNetwork 1 := by
  ext x y; by_cases h : x = y <;> [subst h; skip]
  · simp [meshNetwork_def]
  · have hadj : (⊤ : SimpleGraph (Fin n)).Adj x y := h
    simp [meshNetwork_conductance_of_ne n h,
      SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj]

/-- Star network on `Option (Fin n)` with center `none`, leaves `some i`, and spoke conductance `n`.
-/
def starConductanceNetwork (n : ℕ) : ResistorNetwork (Option (Fin n)) where
  conductance | none, some _ => (n : ℝ) | some _, none => (n : ℝ) | _, _ => 0
  conductance_nonneg := by rintro (_ | i) (_ | j) <;> first | exact le_rfl | exact Nat.cast_nonneg n
  conductance_symm := by rintro (_ | i) (_ | j) <;> rfl
  conductance_self := by rintro (_ | i) <;> rfl

@[simp, grind =] theorem starConductanceNetwork_conductance_none_none (n : ℕ) :
    (starConductanceNetwork n).conductance none none = 0 := rfl
@[simp, grind =] theorem starConductanceNetwork_conductance_none_some (n : ℕ) (i : Fin n) :
    (starConductanceNetwork n).conductance none (some i) = (n : ℝ) := rfl
@[simp, grind =] theorem starConductanceNetwork_conductance_some_none (n : ℕ) (i : Fin n) :
    (starConductanceNetwork n).conductance (some i) none = (n : ℝ) := rfl
@[simp, grind =] theorem starConductanceNetwork_conductance_some_some (n : ℕ) (i j : Fin n) :
    (starConductanceNetwork n).conductance (some i) (some j) = 0 := rfl

/-- Attaching `meshNetwork n` onto the `Fin n` block of `M : ResistorNetwork (Fin n ⊕ W)`. -/
def attachMesh {n : ℕ} {W : Type*} (M : ResistorNetwork (Fin n ⊕ W)) :
    ResistorNetwork (Fin n ⊕ W) where
  conductance
    | .inl i, .inl j => M.conductance (.inl i) (.inl j) + (meshNetwork n).conductance i j
    | u, v => M.conductance u v
  conductance_nonneg := by
    rintro (i | w) (j | w') <;> first
      | exact add_nonneg (M.conductance_nonneg _ _) ((meshNetwork n).conductance_nonneg _ _)
      | exact M.conductance_nonneg _ _
  conductance_symm := by
    rintro (i | w) (j | w') <;> first
      | (dsimp only; rw [M.conductance_symm, (meshNetwork n).conductance_symm])
      | exact M.conductance_symm _ _
  conductance_self := by
    rintro (i | w) <;> first
      | (dsimp only; rw [M.conductance_self, (meshNetwork n).conductance_self, add_zero])
      | exact M.conductance_self _

@[simp, grind =] theorem attachMesh_conductance_inl_inl {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (i j : Fin n) : (attachMesh M).conductance (.inl i) (.inl j) =
      M.conductance (.inl i) (.inl j) + (meshNetwork n).conductance i j := rfl
@[simp, grind =] theorem attachMesh_conductance_inl_inr {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (i : Fin n) (w : W) :
    (attachMesh M).conductance (.inl i) (.inr w) = M.conductance (.inl i) (.inr w) := rfl
@[simp, grind =] theorem attachMesh_conductance_inr_inl {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (w : W) (j : Fin n) :
    (attachMesh M).conductance (.inr w) (.inl j) = M.conductance (.inr w) (.inl j) := rfl
@[simp, grind =] theorem attachMesh_conductance_inr_inr {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (w₁ w₂ : W) :
    (attachMesh M).conductance (.inr w₁) (.inr w₂) = M.conductance (.inr w₁) (.inr w₂) := rfl

/-- Canonical embedding `Fin n ⊕ W → Option (Fin n) ⊕ W` via `some` on `Fin n`. -/
def mapAttachStar {n : ℕ} {W : Type*} : Fin n ⊕ W → Option (Fin n) ⊕ W
  | .inl i => .inl (some i) | .inr w => .inr w

theorem mapAttachStar_def {n : ℕ} {W : Type*} (u : Fin n ⊕ W) :
    mapAttachStar u = match u with | .inl i => .inl (some i) | .inr w => .inr w := rfl
@[simp, grind =] theorem mapAttachStar_inl {n : ℕ} {W : Type*} (i : Fin n) :
    (mapAttachStar (.inl i) : Option (Fin n) ⊕ W) = .inl (some i) := rfl
@[simp, grind =] theorem mapAttachStar_inr {n : ℕ} {W : Type*} (w : W) :
    (mapAttachStar (.inr w) : Option (Fin n) ⊕ W) = .inr w := rfl
theorem mapAttachStar_injective {n : ℕ} {W : Type*} :
    Function.Injective (mapAttachStar (n := n) (W := W)) := by
  rintro (i | w) (j | w') h <;> simp_all [mapAttachStar_def]
@[simp, grind =] theorem mapAttachStar_inj {n : ℕ} {W : Type*} {u v : Fin n ⊕ W} :
    mapAttachStar u = mapAttachStar v ↔ u = v := mapAttachStar_injective.eq_iff
@[simp] theorem mapAttachStar_ne_inl_none {n : ℕ} {W : Type*} (u : Fin n ⊕ W) :
    mapAttachStar u ≠ .inl none := by cases u <;> simp
@[simp] theorem inl_none_ne_mapAttachStar {n : ℕ} {W : Type*} (u : Fin n ⊕ W) :
    .inl none ≠ mapAttachStar u := (mapAttachStar_ne_inl_none u).symm

/-- Attaching `starConductanceNetwork n` on `Option (Fin n)` and transferring `M` onto
`(some '' Fin n) ⊕ W`. -/
def attachStar {n : ℕ} {W : Type*} (M : ResistorNetwork (Fin n ⊕ W)) :
    ResistorNetwork (Option (Fin n) ⊕ W) where
  conductance
    | .inl none, .inl (some _) => (n : ℝ) | .inl (some _), .inl none => (n : ℝ)
    | .inl (some i), .inl (some j) => M.conductance (.inl i) (.inl j)
    | .inl (some i), .inr w => M.conductance (.inl i) (.inr w)
    | .inr w, .inl (some j) => M.conductance (.inr w) (.inl j)
    | .inr w₁, .inr w₂ => M.conductance (.inr w₁) (.inr w₂) | _, _ => 0
  conductance_nonneg := by rintro ((_ | i) | w) ((_ | j) | w') <;>
    first | exact le_rfl | exact Nat.cast_nonneg n | exact M.conductance_nonneg _ _
  conductance_symm := by
    rintro ((_ | i) | w) ((_ | j) | w') <;> first | rfl | exact M.conductance_symm _ _
  conductance_self := by rintro ((_ | i) | w) <;> first | rfl | exact M.conductance_self _

@[simp, grind =] theorem attachStar_conductance_inl_none_inl_none {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) :
    (attachStar M).conductance (.inl none) (.inl none) = 0 := rfl
@[simp, grind =] theorem attachStar_conductance_inl_none_inl_some {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (i : Fin n) :
    (attachStar M).conductance (.inl none) (.inl (some i)) = (n : ℝ) := rfl
@[simp, grind =] theorem attachStar_conductance_inl_some_inl_none {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (i : Fin n) :
    (attachStar M).conductance (.inl (some i)) (.inl none) = (n : ℝ) := rfl
@[simp, grind =] theorem attachStar_conductance_inl_none_inr {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (w : W) :
    (attachStar M).conductance (.inl none) (.inr w) = 0 := rfl
@[simp, grind =] theorem attachStar_conductance_inr_inl_none {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (w : W) :
    (attachStar M).conductance (.inr w) (.inl none) = 0 := rfl
@[simp, grind =] theorem attachStar_conductance_inl_some_inl_some {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (i j : Fin n) :
    (attachStar M).conductance (.inl (some i)) (.inl (some j)) =
      M.conductance (.inl i) (.inl j) := rfl
@[simp, grind =] theorem attachStar_conductance_inl_some_inr {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (i : Fin n) (w : W) :
    (attachStar M).conductance (.inl (some i)) (.inr w) = M.conductance (.inl i) (.inr w) := rfl
@[simp, grind =] theorem attachStar_conductance_inr_inl_some {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (w : W) (j : Fin n) :
    (attachStar M).conductance (.inr w) (.inl (some j)) = M.conductance (.inr w) (.inl j) := rfl
@[simp, grind =] theorem attachStar_conductance_inr_inr {n : ℕ} {W : Type*}
    (M : ResistorNetwork (Fin n ⊕ W)) (w₁ w₂ : W) :
    (attachStar M).conductance (.inr w₁) (.inr w₂) = M.conductance (.inr w₁) (.inr w₂) := rfl

/-- Extending `φ : Fin n ⊕ W → ℝ` to `Sum.inl none` via its average over `Fin n`. -/
noncomputable def attachStarPotential {n : ℕ} {W : Type*} (φ : Fin n ⊕ W → ℝ) :
    Option (Fin n) ⊕ W → ℝ
  | .inl none => (n : ℝ)⁻¹ * ∑ x : Fin n, φ (.inl x)
  | .inl (some i) => φ (.inl i) | .inr w => φ (.inr w)

@[simp, grind =] theorem attachStarPotential_inl_none {n : ℕ} {W : Type*} (φ : Fin n ⊕ W → ℝ) :
    attachStarPotential φ (.inl none) = (n : ℝ)⁻¹ * ∑ x : Fin n, φ (.inl x) := rfl
@[simp, grind =] theorem attachStarPotential_inl_some {n : ℕ} {W : Type*} (φ : Fin n ⊕ W → ℝ)
    (i : Fin n) : attachStarPotential φ (.inl (some i)) = φ (.inl i) := rfl
@[simp, grind =] theorem attachStarPotential_inr {n : ℕ} {W : Type*} (φ : Fin n ⊕ W → ℝ) (w : W) :
    attachStarPotential φ (.inr w) = φ (.inr w) := rfl
@[simp, grind =] theorem attachStarPotential_mapAttachStar {n : ℕ} {W : Type*} (φ : Fin n ⊕ W → ℝ)
    (u : Fin n ⊕ W) : attachStarPotential φ (mapAttachStar u) = φ u := by cases u <;> rfl

private lemma netCurrent_attachStarPotential_inl_none {n : ℕ} {W : Type*} [Fintype W]
    (M : ResistorNetwork (Fin n ⊕ W)) (hn : 1 ≤ n) (φ : Fin n ⊕ W → ℝ) :
    (attachStar M).netCurrent (attachStarPotential φ) (.inl none) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [attachStar_conductance_inl_none_inl_none, zero_mul,
    attachStar_conductance_inl_none_inl_some, attachStar_conductance_inl_none_inr,
    Finset.sum_const_zero, attachStarPotential_inl_none, attachStarPotential_inl_some, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn_ne]; ring

private lemma netCurrent_attachStarPotential_inl_some {n : ℕ} {W : Type*} [Fintype W]
    (M : ResistorNetwork (Fin n ⊕ W)) (hn : 1 ≤ n) (φ : Fin n ⊕ W → ℝ) (i : Fin n) :
    (attachStar M).netCurrent (attachStarPotential φ) (.inl (some i)) =
      (attachMesh M).netCurrent φ (.inl i) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type, Fintype.sum_option,
    ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type]
  simp only [attachStar_conductance_inl_some_inl_none, attachStar_conductance_inl_some_inl_some,
    attachStar_conductance_inl_some_inr, attachStarPotential_inl_some, attachStarPotential_inl_none,
    attachStarPotential_inr, attachMesh_conductance_inl_inl, attachMesh_conductance_inl_inr]
  have hstar_term : (n : ℝ) * (φ (.inl i) - (n : ℝ)⁻¹ * ∑ x : Fin n, φ (.inl x)) =
      ∑ j : Fin n, (meshNetwork n).conductance i j * (φ (.inl i) - φ (.inl j)) := by
    have hid : ∑ j : Fin n, (meshNetwork n).conductance i j * (φ (.inl i) - φ (.inl j)) =
        ∑ j : Fin n, (φ (.inl i) - φ (.inl j)) := Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i = j <;> [subst hij; skip]
      · simp
      · simp [meshNetwork_conductance_of_ne n hij]
    rw [hid, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  simp_rw [add_mul, Finset.sum_add_distrib, ← hstar_term]; ring

private lemma netCurrent_attachStarPotential_inr {n : ℕ} {W : Type*} [Fintype W]
    (M : ResistorNetwork (Fin n ⊕ W)) (φ : Fin n ⊕ W → ℝ) (w : W) :
    (attachStar M).netCurrent (attachStarPotential φ) (.inr w) =
      (attachMesh M).netCurrent φ (.inr w) := by
  rw [ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type, Fintype.sum_option,
    ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type]
  simp only [attachStar_conductance_inr_inl_none, zero_mul, zero_add,
    attachStar_conductance_inr_inl_some, attachStar_conductance_inr_inr,
    attachStarPotential_inr, attachStarPotential_inl_some,
    attachMesh_conductance_inr_inl, attachMesh_conductance_inr_inr]

private lemma unitDemand_mapAttachStar {n : ℕ} {W : Type*} (s t u : Fin n ⊕ W) :
    unitDemand (mapAttachStar s) (mapAttachStar t) (mapAttachStar u) = unitDemand s t u := by
  rw [unitDemand_def, unitDemand_def]; split_ifs <;> simp_all

/-- **Mesh–Star effective-resistance invariance**: for `1 ≤ n` and any ambient network `M` on
`Fin n ⊕ W`, replacing the `n`-clique `meshNetwork n` by `starConductanceNetwork n` preserves
all effective resistances on reachable pairs. -/
theorem effectiveResistance_attachStar_eq_attachMesh {n : ℕ} {W : Type*} [Fintype W]
    (M : ResistorNetwork (Fin n ⊕ W)) (hn : 1 ≤ n) {s t : Fin n ⊕ W}
    (hreach : (attachMesh M).supportGraph.Reachable s t) :
    (attachStar M).effectiveResistance (mapAttachStar s) (mapAttachStar t) =
      (attachMesh M).effectiveResistance s t := by
  classical obtain ⟨φ, hφ⟩ := ((attachMesh M).exists_isUnitPotential_iff_reachable s t).mpr hreach
  let ψ := attachStarPotential φ
  have hψ : (attachStar M).IsUnitPotential (mapAttachStar s) (mapAttachStar t) ψ := by
    rintro ((_ | i) | w)
    · rw [netCurrent_attachStarPotential_inl_none M hn]; simp [unitDemand_def]
    · rw [netCurrent_attachStarPotential_inl_some M hn, hφ (.inl i)]
      exact (unitDemand_mapAttachStar s t (.inl i)).symm
    · rw [netCurrent_attachStarPotential_inr M, hφ (.inr w)]
      exact (unitDemand_mapAttachStar s t (.inr w)).symm
  rw [ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hψ,
    ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]; simp [ψ]

/-- Direct mesh–star equality between `starConductanceNetwork n` and `meshNetwork n` on `Fin n`
for `1 ≤ n`. -/
theorem effectiveResistance_starConductanceNetwork_some {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (starConductanceNetwork n).effectiveResistance (some i) (some j) =
      (meshNetwork n).effectiveResistance i j := by
  by_cases hij : i = j
  · subst hij; simp
  · let M₀ : ResistorNetwork (Fin n ⊕ Empty) :=
      { conductance := fun _ _ ↦ 0, conductance_nonneg := fun _ _ ↦ le_rfl,
        conductance_symm := fun _ _ ↦ rfl, conductance_self := fun _ ↦ rfl }
    have hreach : (attachMesh M₀).supportGraph.Reachable (.inl i) (.inl j) := by
      refine SimpleGraph.Adj.reachable ?_
      rw [ResistorNetwork.supportGraph_adj, attachMesh_conductance_inl_inl,
        meshNetwork_conductance_of_ne n hij]; change 0 < (0 : ℝ) + 1; norm_num
    have hms := effectiveResistance_attachStar_eq_attachMesh M₀ hn hreach
    let eMesh : (Fin n ⊕ Empty) ≃ Fin n := Equiv.sumEmpty (Fin n) Empty
    let eStar : (Option (Fin n) ⊕ Empty) ≃ Option (Fin n) := Equiv.sumEmpty (Option (Fin n)) Empty
    have hmesh_map : (attachMesh M₀).map eMesh = meshNetwork n := by
      ext a b; rw [ResistorNetwork.map_conductance]; simp [eMesh, M₀]
    have hstar_map : (attachStar M₀).map eStar = starConductanceNetwork n := by
      ext (_ | a) (_ | b) <;> simp [eStar, M₀]
    have h1 := ResistorNetwork.effectiveResistance_map eMesh (attachMesh M₀) (.inl i) (.inl j)
    have h2 := ResistorNetwork.effectiveResistance_map eStar (attachStar M₀)
      (mapAttachStar (.inl i)) (mapAttachStar (.inl j))
    rw [hmesh_map] at h1; rw [hstar_map] at h2
    change (starConductanceNetwork n).effectiveResistance (some i) (some j) =
      (attachStar M₀).effectiveResistance (mapAttachStar (.inl i)) (mapAttachStar (.inl j)) at h2
    rw [h2, hms, ← h1]; rfl

end MeshStar
end ElectricalNetwork

/-! ### 8. Concrete Nontrivial Witnesses -/
section Witnesses
namespace SimpleGraph
open ElectricalNetwork

private lemma pathGraph_three_dist_zero_two : (pathGraph 3).dist 0 2 = 2 := by
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have h12 : (pathGraph 3).Adj 1 2 := by decide
  have hle : (pathGraph 3).dist 0 2 ≤ 2 := dist_le (Walk.cons h01 (Walk.cons h12 Walk.nil))
  have hgt : 1 < (pathGraph 3).dist 0 2 :=
    (h01.reachable.trans h12.reachable).one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
  omega

private def pathGraphThreeIsoOneSum : pathGraph 3 ≃g (pathGraph 2).oneSum (pathGraph 2) 1 0 where
  toFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inr ⟨1, by decide⟩
  invFun | .inl 0 => 0 | .inl 1 => 1 | .inr ⟨0, h⟩ => absurd rfl h | .inr ⟨1, _⟩ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | .inl i => by fin_cases i <;> rfl
    | .inr ⟨⟨0, _⟩, h⟩ => absurd rfl h | .inr ⟨⟨1, _⟩, _⟩ => rfl
    | .inr ⟨⟨_ + 2, hj⟩, _⟩ => absurd hj (by omega)
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;>
    simp [pathGraph_adj, oneSum_adj_inl_inl, oneSum_adj_inl_inr, oneSum_adj_inr_inl]

/-- Concrete cut-vertex additivity and tree-distance witness on `pathGraph 3` and
`(pathGraph 2).oneSum (pathGraph 2) 1 0`. -/
theorem pathGraph_three_oneSum_witness :
    let P₂ := pathGraph 2
    Nonempty (pathGraph 3 ≃g P₂.oneSum P₂ 1 0) ∧ (pathGraph 3).effectiveResistance 1 0 2 = 2 ∧
      (P₂.oneSum P₂ 1 0).effectiveResistance 1 (.inl 0) (oneSumInr 1 0 1) = 2 ∧
      (P₂.oneSum P₂ 1 0).effectiveResistance 1 (.inl 0) (oneSumInr 1 0 1) =
        P₂.effectiveResistance 1 0 1 + P₂.effectiveResistance 1 0 1 := by
  intro P₂
  have hT3 : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hT2 : P₂.IsTree := isTree_pathGraph.mpr (by decide)
  have hR3 : (pathGraph 3).effectiveResistance 1 0 2 = 2 := by
    rw [hT3.effectiveResistance_eq_dist, pathGraph_three_dist_zero_two]; norm_num
  have hR2 : P₂.effectiveResistance 1 0 1 = 1 := by
    rw [hT2.effectiveResistance_eq_dist, dist_eq_one_iff_adj.mpr (by decide : P₂.Adj 0 1)]; norm_num
  have hsum := effectiveResistance_oneSum_inl_inr P₂ P₂ 1 0 one_pos
    (hT2.connected 0 1) (hT2.connected 0 1)
  exact ⟨⟨pathGraphThreeIsoOneSum⟩, hR3, by rw [hsum, hR2]; norm_num, hsum⟩

private lemma effectiveResistance_top_fin_three_of_ne {u v : Fin 3} (huv : u ≠ v) :
    (⊤ : SimpleGraph (Fin 3)).effectiveResistance 1 u v = 2 / 3 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected :=
    { preconnected := fun a b ↦ by
        by_cases hab : a = b <;> [subst hab; skip] <;>
          [exact Reachable.rfl; exact Adj.reachable hab]
      nonempty := ⟨0⟩ }
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  rw [exists_nontrivial_isEdgeTransitive_and_not.1.effectiveResistance_eq_of_isRegularOfDegree
    hconn hreg one_pos huv]; norm_num

/-- Concrete non-cut-vertex separation witness on `cycleGraph 3`: `cycleGraph 3` is not a tree,
`1` is not a cut vertex, `R_eff(0, 2) = 2 / 3 ≠ 1 = dist(0, 2)`, and effective resistance is
strictly subadditive across vertex `1`. -/
theorem cycleGraph_three_non_cut_witness :
    ¬ (cycleGraph 3).IsTree ∧ ((cycleGraph 3).induce ({(1 : Fin 3)}ᶜ : Set (Fin 3))).Connected ∧
      (cycleGraph 3).effectiveResistance 1 0 2 = 2 / 3 ∧
      (cycleGraph 3).effectiveResistance 1 0 2 <
        (cycleGraph 3).effectiveResistance 1 0 1 + (cycleGraph 3).effectiveResistance 1 1 2 ∧
      (cycleGraph 3).effectiveResistance 1 0 2 ≠ ((cycleGraph 3).dist 0 2 : ℝ) := by
  have hnot_tree : ¬ (cycleGraph 3).IsTree := fun hT ↦ by
    have hcard := hT.card_edgeFinset; have hedge : (cycleGraph 3).edgeFinset.card = 3 := by decide
    rw [hedge, Fintype.card_fin] at hcard; omega
  have hconn_compl : ((cycleGraph 3).induce ({(1 : Fin 3)}ᶜ : Set (Fin 3))).Connected :=
    { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        have h02 : (cycleGraph 3).Adj 0 2 := by decide
        match x, y with
        | ⟨1, _⟩, _ => exact absurd rfl hx | _, ⟨1, _⟩ => exact absurd rfl hy
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact Reachable.rfl
        | ⟨0, _⟩, ⟨2, _⟩ => exact Adj.reachable h02 | ⟨2, _⟩, ⟨0, _⟩ => exact Adj.reachable h02.symm
        | ⟨n + 3, hn⟩, _ | _, ⟨n + 3, hn⟩ => exact absurd hn (by omega)
      nonempty := ⟨⟨0, by decide⟩⟩ }
  have hR : ∀ {u v : Fin 3}, u ≠ v → (cycleGraph 3).effectiveResistance 1 u v = 2 / 3 := fun h ↦ by
    rw [cycleGraph_three_eq_top]; exact effectiveResistance_top_fin_three_of_ne h
  have h02 := hR (by decide : (0 : Fin 3) ≠ 2); have h01 := hR (by decide : (0 : Fin 3) ≠ 1)
  have h12 := hR (by decide : (1 : Fin 3) ≠ 2)
  have hdist02 : (cycleGraph 3).dist 0 2 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  exact ⟨hnot_tree, hconn_compl, h02, by rw [h02, h01, h12]; norm_num,
    by rw [h02, hdist02]; norm_num⟩

end SimpleGraph

namespace ElectricalNetwork

/-- Concrete `K₃` vs `S₄(3)` mesh–star witness together with an ambient network extension on
`Fin 3 ⊕ Unit`. -/
theorem mesh_star_fin_three_witness :
    (starConductanceNetwork 3).effectiveResistance (some 0) (some 1) =
      (meshNetwork 3).effectiveResistance 0 1 ∧ (meshNetwork 3).effectiveResistance 0 1 = 2 / 3 ∧
    (starConductanceNetwork 3).effectiveResistance (some 0) (some 1) = 2 / 3 ∧
    (starConductanceNetwork 3).effectiveResistance none (some 0) = 1 / 3 ∧
    ∃ M : ResistorNetwork (Fin 3 ⊕ Unit),
      (attachStar M).effectiveResistance (mapAttachStar (.inl 1)) (mapAttachStar (.inr ())) =
        (attachMesh M).effectiveResistance (.inl 1) (.inr ()) := by
  have hms := effectiveResistance_starConductanceNetwork_some (n := 3) (by omega) 0 1
  have hm01 : (meshNetwork 3).effectiveResistance 0 1 = 2 / 3 := by
    rw [meshNetwork_eq_resistorNetwork, ← SimpleGraph.effectiveResistance_def]
    exact SimpleGraph.effectiveResistance_top_fin_three_of_ne (by decide)
  have hs0 : (starConductanceNetwork 3).effectiveResistance none (some 0) = 1 / 3 := by
    let φ : Option (Fin 3) → ℝ := fun
      | none => 1 / 3 | some 0 => 0 | some 1 => 1 / 3 | some 2 => 1 / 3
    have hleaf : ∀ i : Fin 3, i ≠ 0 → (starConductanceNetwork 3).netCurrent φ (some i) = 0 := by
      intro i hi
      have hφi : φ (some i) = 1 / 3 := by fin_cases i <;> first | exact absurd rfl hi | rfl
      simp only [ResistorNetwork.netCurrent_apply, Fintype.sum_option,
        starConductanceNetwork_conductance_some_none,
        starConductanceNetwork_conductance_some_some, zero_mul, Finset.sum_const_zero,
        add_zero, hφi, φ]; norm_num
    have hφ : (starConductanceNetwork 3).IsUnitPotential none (some 0) φ := by
      rw [ResistorNetwork.isUnitPotential_iff_of_ne _ (by decide)]
      refine ⟨?_, ?_, fun x hx0 hx1 ↦ ?_⟩
      · simp only [ResistorNetwork.netCurrent_apply, Fintype.sum_option, Fin.sum_univ_three,
          starConductanceNetwork_conductance_none_none, zero_mul, zero_add,
          starConductanceNetwork_conductance_none_some, φ]; norm_num
      · simp only [ResistorNetwork.netCurrent_apply, Fintype.sum_option,
          starConductanceNetwork_conductance_some_none,
          starConductanceNetwork_conductance_some_some, zero_mul, Finset.sum_const_zero,
          add_zero, φ]; norm_num
      · rcases x with _ | i <;>
          [exact absurd rfl hx0; exact hleaf i (fun hi ↦ hx1 (congrArg some hi))]
    rw [ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]; norm_num [φ]
  let M : ResistorNetwork (Fin 3 ⊕ Unit) :=
    { conductance := fun u v ↦ @ite ℝ ((u = .inl 0 ∧ v = .inr ()) ∨ (u = .inr () ∧ v = .inl 0))
        (Classical.propDecidable _) 1 0
      conductance_nonneg := fun _ _ ↦ by classical split_ifs <;> norm_num
      conductance_symm := fun u v ↦ by classical congr 1; exact propext (by tauto)
      conductance_self := fun u ↦ by
        classical
        simp [show ¬ ((u = .inl 0 ∧ u = .inr ()) ∨ (u = .inr () ∧ u = .inl 0)) by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all] }
  have hreach : (attachMesh M).supportGraph.Reachable (.inl 1) (.inr ()) := by
    have h10 : (attachMesh M).supportGraph.Adj (.inl 1) (.inl 0) := by
      rw [ResistorNetwork.supportGraph_adj, attachMesh_conductance_inl_inl,
        meshNetwork_conductance_of_ne 3 (by decide)]; simp [M]
    have h0w : (attachMesh M).supportGraph.Adj (.inl 0) (.inr ()) := by
      rw [ResistorNetwork.supportGraph_adj, attachMesh_conductance_inl_inr]; classical simp [M]
    exact (SimpleGraph.Adj.reachable h10).trans (SimpleGraph.Adj.reachable h0w)
  exact ⟨hms, hm01, hms.trans hm01, hs0, M,
    effectiveResistance_attachStar_eq_attachMesh M (by omega) hreach⟩

end ElectricalNetwork
end Witnesses
end
