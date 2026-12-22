module

public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic
public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Rooted
public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Vertex Gluing, Pair-Rooted Counts, Pendant Deletion, and Branch Relocation

Enumerative and structural theory of single-vertex gluing `PaperLib.SimpleGraph.glueAt`,
pair-rooted connected vertex set counts `PaperLib.SimpleGraph.pairConnectedSetCount`, exact gluing
and pendant-deletion identities, the single-branch relocation inequality
(`PaperLib.SimpleGraph.connectedSetCount_lt_branchTransferLeft_or_right`), and a `5`-vertex
witness.

## Main declarations

- **Single-vertex gluing (`glueAt`)**: `PaperLib.SimpleGraph.pointGluingIso`,
  `PaperLib.SimpleGraph.glueAt`, `PaperLib.SimpleGraph.glueAtRoot`,
  `PaperLib.SimpleGraph.glueAtCongr`, `PaperLib.SimpleGraph.glueAtSymmIso`,
  `PaperLib.SimpleGraph.connected_glueAt_iff`, `PaperLib.SimpleGraph.card_vertex_glueAt`,
  `PaperLib.SimpleGraph.degree_glueAt_root`, `PaperLib.SimpleGraph.degree_glueAt_inl_ne`,
  `PaperLib.SimpleGraph.degree_glueAt_inr_ne`, `PaperLib.SimpleGraph.card_edgeFinset_glueAt`,
  `PaperLib.SimpleGraph.isUnicyclic_glueAt_of_isUnicyclic_of_isTree`,
  `PaperLib.SimpleGraph.isBicyclic_glueAt_of_isBicyclic_of_isTree`,
  `PaperLib.SimpleGraph.isBicyclic_glueAt_of_isUnicyclic_of_isUnicyclic`.
- **Pair-rooted counts and `glueAt` enumeration**: `PaperLib.SimpleGraph.pairConnectedSetCount`,
  `PaperLib.SimpleGraph.pairConnectedSetCount_comm`,
  `PaperLib.SimpleGraph.one_le_pairConnectedSetCount_of_connected`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_eq_induce_compl_add_pair`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_glueAt_root`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_glueAt_inl_ne`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_glueAt_inr_ne`,
  `PaperLib.SimpleGraph.connectedSetCount_glueAt`,
  `PaperLib.SimpleGraph.connectedSetCount_glueAt_int`.
- **Pendant deletion**: `PaperLib.SimpleGraph.isoGlueAtTopFinTwoOfIsPendant`,
  `PaperLib.SimpleGraph.connectedSetCount_eq_induce_compl_add_one_add_rooted_of_isPendant`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_eq_one_add_of_isPendant`,
  `PaperLib.SimpleGraph.pairConnectedSetCount_eq_induce_compl_of_isPendant`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_ne_of_isPendant`.
- **Single-branch relocation**: `PaperLib.SimpleGraph.branchTransferLeft`,
  `PaperLib.SimpleGraph.branchTransferRight`,
  `PaperLib.SimpleGraph.connectedSetCount_branchTransferLeft_sub`,
  `PaperLib.SimpleGraph.connectedSetCount_branchTransferRight_sub`,
  `PaperLib.SimpleGraph.connectedSetCount_lt_branchTransferLeft_or_right`.
- **Concrete witness**: `PaperLib.SimpleGraph.connectedSetCount_pathThree_two_leaves`,
  `PaperLib.SimpleGraph.connectedSetCount_branchTransferLeft_pathThree`,
  `PaperLib.SimpleGraph.connectedSetCount_pathThree_two_leaves_lt_branchTransferLeft`.

## References

- R. Diestel, *Graph Theory*, GTM 173, Springer, 2025, DOI `10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, GTM 184, Springer, 1998, DOI `10.1007/978-1-4612-0619-4`.
- R. E. Jamison, *On the average number of nodes in a subtree of a tree*, J. Combin. Theory Ser. B
  (1983), DOI `10.1016/0095-8956(83)90049-7`.
- L. A. Székely and H. Wang, *On subtrees of trees*, Adv. in Appl. Math. (2004),
  DOI `10.1016/j.aam.2004.07.002`.
- W. Yan and Y.-N. Yeh, *Enumeration of subtrees of trees*, Theoret. Comput. Sci. (2006),
  DOI `10.1016/j.tcs.2006.09.002`.
* Audace A. V. Dossou-Olory, *Bicyclic graphs with the smallest and largest numbers of connected
  sets*, arXiv:2603.26812 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Single-Vertex Gluing (`glueAt`) -/

section SingleVertexGluing

section BasicGluing
variable {V₁ V₂ : Type*}

/-- Canonical graph isomorphism between singleton induced subgraphs `A.induce {u₁}` and
`B.induce {u₂}`. -/
@[expose] def pointGluingIso (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    A.induce ({u₁} : Set V₁) ≃g B.induce ({u₂} : Set V₂) where
  toFun _ := ⟨u₂, Set.mem_singleton u₂⟩
  invFun _ := ⟨u₁, Set.mem_singleton u₁⟩
  left_inv x := Subtype.ext x.property.symm
  right_inv y := Subtype.ext y.property.symm
  map_rel_iff' {x y} := by
      have hxy : x = y := Subtype.ext (x.property.trans y.property.symm); subst hxy; simp

/-- Definitional characterization of `PaperLib.SimpleGraph.pointGluingIso`. -/
theorem pointGluingIso_def (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    ⇑(pointGluingIso A B u₁ u₂) = fun _ ↦ ⟨u₂, Set.mem_singleton u₂⟩ := rfl

@[simp, grind =]
theorem pointGluingIso_apply (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (x : ({u₁} : Set V₁)) : pointGluingIso A B u₁ u₂ x = ⟨u₂, Set.mem_singleton u₂⟩ := rfl

@[simp, grind =]
theorem pointGluingIso_symm_apply (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (y : ({u₂} : Set V₂)) : (pointGluingIso A B u₁ u₂).symm y = ⟨u₁, Set.mem_singleton u₁⟩ := rfl

/-- The simple graph obtained by gluing `A` and `B` at a single identified vertex pair
`u₁ ↔ u₂`. -/
@[expose] def glueAt (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    SimpleGraph (GluingVertex (pointGluingIso A B u₁ u₂)) :=
  glue (pointGluingIso A B u₁ u₂)

/-- Definitional characterization of `PaperLib.SimpleGraph.glueAt`. -/
theorem glueAt_def (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    glueAt A B u₁ u₂ = glue (pointGluingIso A B u₁ u₂) := rfl

/-- Finite vertex type instance for single-vertex gluing. -/
noncomputable instance instFintypeGluingVertexPointGluingIso [Fintype V₁] [Fintype V₂]
    (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    Fintype (GluingVertex (pointGluingIso A B u₁ u₂)) := by
  classical
  exact Fintype.ofEquiv _ (gluingVertexEquivSum (pointGluingIso A B u₁ u₂)).symm

private lemma gluingInl_eq_gluingInr_pt_iff (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) (a : V₁) (b : V₂) :
    gluingInl (pointGluingIso A B u₁ u₂) a = gluingInr (pointGluingIso A B u₁ u₂) b ↔
      a = u₁ ∧ b = u₂ := by
  rw [gluingInl_eq_gluingInr_iff]
  exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ by subst ha; subst hb; exact ⟨rfl, rfl, rfl⟩⟩

/-- Compatibility criterion for lifting `Sum.elim f g` across the single-vertex gluing relation. -/
theorem glueAt_lift_sound {X : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {u₁ : V₁} {u₂ : V₂} {f : V₁ → X} {g : V₂ → X} (h : f u₁ = g u₂) :
    ∀ a b, (gluingSetoid (pointGluingIso A B u₁ u₂)).r a b → Sum.elim f g a = Sum.elim f g b
  | .inl _, .inl _, hab => by simp only [gluingSetoid_inl_inl] at hab; rw [hab]
  | .inl a₁, .inr b₂, hab => by
    obtain ⟨ha, hb, _⟩ := (gluingSetoid_inl_inr ..).mp hab
    change f a₁ = g b₂; rw [show a₁ = u₁ from ha, show b₂ = u₂ from hb, h]
  | .inr b₁, .inl a₂, hab => by
    obtain ⟨ha, hb, _⟩ := (gluingSetoid_inr_inl ..).mp hab
    change g b₁ = f a₂; rw [show a₂ = u₁ from ha, show b₁ = u₂ from hb, h]
  | .inr _, .inr _, hab => by simp only [gluingSetoid_inr_inr] at hab; rw [hab]

private lemma glueAt_lift_inl {X : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {u₁ : V₁} {u₂ : V₂} (f : V₁ → X) (g : V₂ → X) (h : f u₁ = g u₂) (a : V₁) :
    Quotient.lift (Sum.elim f g) (glueAt_lift_sound h)
      (gluingInl (pointGluingIso A B u₁ u₂) a) = f a := rfl

private lemma glueAt_lift_inr {X : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {u₁ : V₁} {u₂ : V₂} (f : V₁ → X) (g : V₂ → X) (h : f u₁ = g u₂) (b : V₂) :
    Quotient.lift (Sum.elim f g) (glueAt_lift_sound h)
      (gluingInr (pointGluingIso A B u₁ u₂) b) = g b := rfl

/-- The identified root vertex in `glueAt A B u₁ u₂` representing both `u₁` and `u₂`. -/
@[expose] def glueAtRoot (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    GluingVertex (pointGluingIso A B u₁ u₂) :=
  gluingInl (pointGluingIso A B u₁ u₂) u₁

/-- Definitional characterization of `PaperLib.SimpleGraph.glueAtRoot`. -/
theorem glueAtRoot_def (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    glueAtRoot A B u₁ u₂ = gluingInl (pointGluingIso A B u₁ u₂) u₁ := rfl

/-- Expression of `glueAtRoot` as the left-hand canonical injection of `u₁`. -/
theorem glueAtRoot_eq_inl (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    glueAtRoot A B u₁ u₂ = gluingInl (pointGluingIso A B u₁ u₂) u₁ := rfl

/-- Expression of `glueAtRoot` as the right-hand canonical injection of `u₂`. -/
theorem glueAtRoot_eq_inr (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    glueAtRoot A B u₁ u₂ = gluingInr (pointGluingIso A B u₁ u₂) u₂ :=
  gluingInl_apply_eq_gluingInr (pointGluingIso A B u₁ u₂) ⟨u₁, Set.mem_singleton u₁⟩

@[simp, grind =]
theorem gluingInl_eq_glueAtRoot_iff (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (a : V₁) : gluingInl (pointGluingIso A B u₁ u₂) a = glueAtRoot A B u₁ u₂ ↔ a = u₁ := by
  rw [glueAtRoot_eq_inl, gluingInl_inj]

@[simp, grind =]
theorem gluingInr_eq_glueAtRoot_iff (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (b : V₂) : gluingInr (pointGluingIso A B u₁ u₂) b = glueAtRoot A B u₁ u₂ ↔ b = u₂ := by
  rw [glueAtRoot_eq_inr, gluingInr_inj]

@[simp, grind =]
theorem glueAt_adj_inl_inl (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (a₁ a₂ : V₁) :
    (glueAt A B u₁ u₂).Adj (gluingInl (pointGluingIso A B u₁ u₂) a₁)
      (gluingInl (pointGluingIso A B u₁ u₂) a₂) ↔ A.Adj a₁ a₂ := by
  rw [glueAt_def, glue_adj_inl_inl]

@[simp, grind =]
theorem glueAt_adj_inr_inr (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (b₁ b₂ : V₂) :
    (glueAt A B u₁ u₂).Adj (gluingInr (pointGluingIso A B u₁ u₂) b₁)
      (gluingInr (pointGluingIso A B u₁ u₂) b₂) ↔ B.Adj b₁ b₂ := by
  rw [glueAt_def, glue_adj_inr_inr]

@[simp, grind =]
theorem glueAt_adj_inl_inr (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (a : V₁) (b : V₂) :
    (glueAt A B u₁ u₂).Adj (gluingInl (pointGluingIso A B u₁ u₂) a)
      (gluingInr (pointGluingIso A B u₁ u₂) b) ↔
      (a = u₁ ∧ B.Adj u₂ b) ∨ (b = u₂ ∧ A.Adj a u₁) := by
  constructor
  · intro hadj
    rw [glueAt_def, glue_adj_def] at hadj
    rcases hadj with ⟨a₁, a₂, h₁, h₂, ha⟩ | ⟨b₁, b₂, h₁, h₂, hb⟩
    · obtain ⟨ha₂, hb⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ a₂ b).mp h₂
      exact Or.inr ⟨hb, ha₂ ▸ (gluingInl_inj _).mp h₁ ▸ ha⟩
    · obtain ⟨ha, hb₁⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ a b₁).mp h₁.symm
      exact Or.inl ⟨ha, hb₁ ▸ (gluingInr_inj _).mp h₂ ▸ hb⟩
  · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
    · rw [← glueAtRoot_eq_inl, glueAtRoot_eq_inr, glueAt_adj_inr_inr]; exact hb
    · rw [← glueAtRoot_eq_inr, glueAtRoot_eq_inl, glueAt_adj_inl_inl]; exact ha

@[simp, grind =]
theorem glueAt_adj_inr_inl (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (b : V₂) (a : V₁) :
    (glueAt A B u₁ u₂).Adj (gluingInr (pointGluingIso A B u₁ u₂) b)
      (gluingInl (pointGluingIso A B u₁ u₂) a) ↔
      (a = u₁ ∧ B.Adj u₂ b) ∨ (b = u₂ ∧ A.Adj a u₁) := by
  rw [adj_comm, glueAt_adj_inl_inr]

/-- Decidable adjacency instance for single-vertex gluing. -/
instance instDecidableRelGlueAt [DecidableEq V₁] [DecidableEq V₂] (A : SimpleGraph V₁)
    (B : SimpleGraph V₂) [DecidableRel A.Adj] [DecidableRel B.Adj] (u₁ : V₁) (u₂ : V₂) :
    DecidableRel (glueAt A B u₁ u₂).Adj := by
  let adjB : V₁ ⊕ V₂ → V₁ ⊕ V₂ → Bool
    | .inl a₁, .inl a₂ => decide (A.Adj a₁ a₂)
    | .inr b₁, .inr b₂ => decide (B.Adj b₁ b₂)
    | .inl a, .inr b => decide ((a = u₁ ∧ B.Adj u₂ b) ∨ (b = u₂ ∧ A.Adj a u₁))
    | .inr b, .inl a => decide ((a = u₁ ∧ B.Adj u₂ b) ∨ (b = u₂ ∧ A.Adj a u₁))
  have hsymm : ∀ x y, adjB x y = adjB y x := by
    rintro (a₁ | b₁) (a₂ | b₂) <;> simp [adjB, A.adj_comm, B.adj_comm]
  have hswap : ∀ z, adjB (.inl u₁) z = adjB (.inr u₂) z := by
    rintro (a | b) <;> simp [adjB, adj_comm]
  have hleft : ∀ {x₁ x₂} z, (gluingSetoid (pointGluingIso A B u₁ u₂)).r x₁ x₂ →
      adjB x₁ z = adjB x₂ z := by
    rintro (a₁ | b₁) (a₂ | b₂) z h
    · simp only [gluingSetoid_inl_inl] at h; rw [h]
    · obtain ⟨ha, hb, _⟩ := (gluingSetoid_inl_inr ..).mp h
      rw [show a₁ = u₁ from ha, show b₂ = u₂ from hb, hswap]
    · obtain ⟨ha, hb, _⟩ := (gluingSetoid_inr_inl ..).mp h
      rw [show a₂ = u₁ from ha, show b₁ = u₂ from hb, ← hswap]
    · simp only [gluingSetoid_inr_inr] at h; rw [h]
  intro x y
  refine decidable_of_iff (Quotient.lift₂ adjB (fun _ _ _ _ hx hy ↦
    (hleft _ hx).trans ((hsymm _ _).trans ((hleft _ hy).trans (hsymm _ _)))) x y = true) ?_
  rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) y with ⟨c, rfl⟩ | ⟨d, rfl⟩
  · change decide (A.Adj a c) = true ↔ _; simp
  · change decide ((a = u₁ ∧ B.Adj u₂ d) ∨ (d = u₂ ∧ A.Adj a u₁)) = true ↔ _; simp
  · change decide ((c = u₁ ∧ B.Adj u₂ b) ∨ (b = u₂ ∧ A.Adj c u₁)) = true ↔ _; simp
  · change decide (B.Adj b d) = true ↔ _; simp

/-- Graph isomorphism on single-vertex gluings induced by component isomorphisms respecting the
glued roots. -/
@[expose] def glueAtCongr {W₁ W₂ : Type*} {A₁ : SimpleGraph V₁} {A₂ : SimpleGraph V₂}
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂} {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (e₁ : A₁ ≃g A₂) (e₂ : B₁ ≃g B₂) (hu : e₁ u₁ = u₂) (hv : e₂ v₁ = v₂) :
    glueAt A₁ B₁ u₁ v₁ ≃g glueAt A₂ B₂ u₂ v₂ where
  toFun := Quotient.lift (Sum.elim (fun a ↦ gluingInl _ (e₁ a)) (fun b ↦ gluingInr _ (e₂ b)))
    (glueAt_lift_sound (by rw [hu, hv, ← glueAtRoot_eq_inl, glueAtRoot_eq_inr]))
  invFun := Quotient.lift (Sum.elim (fun a ↦ gluingInl _ (e₁.symm a))
      (fun b ↦ gluingInr _ (e₂.symm b)))
    (glueAt_lift_sound (by
      rw [← hu, ← hv, e₁.symm_apply_apply, e₂.symm_apply_apply, ← glueAtRoot_eq_inl,
        glueAtRoot_eq_inr]))
  left_inv x := by
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A₁ B₁ u₁ v₁) x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (gluingInl _) (e₁.symm_apply_apply a)
    · exact congrArg (gluingInr _) (e₂.symm_apply_apply b)
  right_inv y := by
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A₂ B₂ u₂ v₂) y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (gluingInl _) (e₁.apply_symm_apply a)
    · exact congrArg (gluingInr _) (e₂.apply_symm_apply b)
  map_rel_iff' {x y} := by
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A₁ B₁ u₁ v₁) x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases gluingVertex_eq_inl_or_inr (pointGluingIso A₁ B₁ u₁ v₁) y with ⟨c, rfl⟩ | ⟨d, rfl⟩ <;>
      simp [glueAt_lift_inl, glueAt_lift_inr, ← hu, ← hv, e₁.injective.eq_iff,
        e₂.injective.eq_iff, e₁.map_rel_iff, e₂.map_rel_iff]

/-- Definitional action of `PaperLib.SimpleGraph.glueAtCongr` on left vertices. -/
theorem glueAtCongr_def {W₁ W₂ : Type*} {A₁ : SimpleGraph V₁} {A₂ : SimpleGraph V₂}
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂} {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (e₁ : A₁ ≃g A₂) (e₂ : B₁ ≃g B₂) (hu : e₁ u₁ = u₂) (hv : e₂ v₁ = v₂) (a : V₁) :
    glueAtCongr e₁ e₂ hu hv (gluingInl (pointGluingIso A₁ B₁ u₁ v₁) a) =
      gluingInl (pointGluingIso A₂ B₂ u₂ v₂) (e₁ a) := rfl

@[simp, grind =]
theorem glueAtCongr_inl {W₁ W₂ : Type*} {A₁ : SimpleGraph V₁} {A₂ : SimpleGraph V₂}
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂} {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (e₁ : A₁ ≃g A₂) (e₂ : B₁ ≃g B₂) (hu : e₁ u₁ = u₂) (hv : e₂ v₁ = v₂) (a : V₁) :
    glueAtCongr e₁ e₂ hu hv (gluingInl (pointGluingIso A₁ B₁ u₁ v₁) a) =
      gluingInl (pointGluingIso A₂ B₂ u₂ v₂) (e₁ a) := rfl

@[simp, grind =]
theorem glueAtCongr_inr {W₁ W₂ : Type*} {A₁ : SimpleGraph V₁} {A₂ : SimpleGraph V₂}
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂} {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (e₁ : A₁ ≃g A₂) (e₂ : B₁ ≃g B₂) (hu : e₁ u₁ = u₂) (hv : e₂ v₁ = v₂) (b : W₁) :
    glueAtCongr e₁ e₂ hu hv (gluingInr (pointGluingIso A₁ B₁ u₁ v₁) b) =
      gluingInr (pointGluingIso A₂ B₂ u₂ v₂) (e₂ b) := rfl

@[simp, grind =]
theorem glueAtCongr_root {W₁ W₂ : Type*} {A₁ : SimpleGraph V₁} {A₂ : SimpleGraph V₂}
    {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂} {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (e₁ : A₁ ≃g A₂) (e₂ : B₁ ≃g B₂) (hu : e₁ u₁ = u₂) (hv : e₂ v₁ = v₂) :
    glueAtCongr e₁ e₂ hu hv (glueAtRoot A₁ B₁ u₁ v₁) = glueAtRoot A₂ B₂ u₂ v₂ := by
  rw [glueAtRoot_eq_inl, glueAtCongr_inl, hu, glueAtRoot_eq_inl]

/-- Symmetry isomorphism swapping the two factors of `glueAt A B u₁ u₂`. -/
@[expose] def glueAtSymmIso (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    glueAt A B u₁ u₂ ≃g glueAt B A u₂ u₁ where
  toFun := Quotient.lift (Sum.elim (gluingInr _) (gluingInl _))
    (glueAt_lift_sound (glueAtRoot_eq_inr B A u₂ u₁).symm)
  invFun := Quotient.lift (Sum.elim (gluingInr _) (gluingInl _))
    (glueAt_lift_sound (glueAtRoot_eq_inr A B u₁ u₂).symm)
  left_inv x := by
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      simp [glueAt_lift_inl, glueAt_lift_inr]
  right_inv y := by
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso B A u₂ u₁) y with ⟨b, rfl⟩ | ⟨a, rfl⟩ <;>
      simp [glueAt_lift_inl, glueAt_lift_inr]
  map_rel_iff' {x y} := by
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) y with ⟨c, rfl⟩ | ⟨d, rfl⟩ <;>
      simp [glueAt_lift_inl, glueAt_lift_inr, A.adj_comm, B.adj_comm, or_comm]

/-- Definitional action of `PaperLib.SimpleGraph.glueAtSymmIso` on left vertices. -/
theorem glueAtSymmIso_def (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (a : V₁) :
    glueAtSymmIso A B u₁ u₂ (gluingInl (pointGluingIso A B u₁ u₂) a) =
      gluingInr (pointGluingIso B A u₂ u₁) a := rfl

@[simp, grind =]
theorem glueAtSymmIso_inl (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (a : V₁) :
    glueAtSymmIso A B u₁ u₂ (gluingInl (pointGluingIso A B u₁ u₂) a) =
      gluingInr (pointGluingIso B A u₂ u₁) a := rfl

@[simp, grind =]
theorem glueAtSymmIso_inr (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (b : V₂) :
    glueAtSymmIso A B u₁ u₂ (gluingInr (pointGluingIso A B u₁ u₂) b) =
      gluingInl (pointGluingIso B A u₂ u₁) b := rfl

@[simp, grind =]
theorem glueAtSymmIso_root (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    glueAtSymmIso A B u₁ u₂ (glueAtRoot A B u₁ u₂) = glueAtRoot B A u₂ u₁ := by
  rw [glueAtRoot_eq_inl, glueAtSymmIso_inl, glueAtRoot_eq_inr]

private def glueAtProjL (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    GluingVertex (pointGluingIso A B u₁ u₂) → V₁ :=
  Quotient.lift (Sum.elim id fun _ ↦ u₁) (glueAt_lift_sound rfl)

private lemma glueAtProjL_inr (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂)
    (b : V₂) : glueAtProjL A B u₁ u₂ (gluingInr (pointGluingIso A B u₁ u₂) b) = u₁ := rfl

private lemma reachable_induce_glueAtProjL {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {u₁ : V₁} {u₂ : V₂} {U : Set (GluingVertex (pointGluingIso A B u₁ u₂))}
    {U₁ : Set V₁} (hU₁ : ∀ x ∈ U, glueAtProjL A B u₁ u₂ x ∈ U₁)
    {x y : U} (p : ((glueAt A B u₁ u₂).induce U).Walk x y) :
    (A.induce U₁).Reachable ⟨glueAtProjL A B u₁ u₂ x.val, hU₁ x.val x.property⟩
      ⟨glueAtProjL A B u₁ u₂ y.val, hU₁ y.val y.property⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b _ hab _ ih =>
    have hstep : A.Adj (glueAtProjL A B u₁ u₂ a.val) (glueAtProjL A B u₁ u₂ b.val) ∨
        glueAtProjL A B u₁ u₂ a.val = glueAtProjL A B u₁ u₂ b.val := by
      have hadj : (glueAt A B u₁ u₂).Adj a.val b.val := hab
      rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) a.val with ⟨a', ha'⟩ | ⟨b', hb'⟩
      · rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) b.val with
          ⟨c', hc'⟩ | ⟨d', hd'⟩
        · rw [← ha', ← hc'] at hadj ⊢
          exact Or.inl ((glueAt_adj_inl_inl A B u₁ u₂ a' c').mp hadj)
        · rw [← ha', ← hd'] at hadj ⊢
          rcases (glueAt_adj_inl_inr A B u₁ u₂ a' d').mp hadj with ⟨hau, _⟩ | ⟨_, ha⟩
          · exact Or.inr hau
          · exact Or.inl ha
      · rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) b.val with
          ⟨c', hc'⟩ | ⟨d', hd'⟩
        · rw [← hb', ← hc'] at hadj ⊢
          rcases (glueAt_adj_inr_inl A B u₁ u₂ b' c').mp hadj with ⟨hcu, _⟩ | ⟨_, hc⟩
          · exact Or.inr hcu.symm
          · exact Or.inl hc.symm
        · rw [← hb', ← hd']
          exact Or.inr rfl
    rcases hstep with hadj | heq
    · exact (Adj.reachable (show
        (A.induce U₁).Adj ⟨glueAtProjL A B u₁ u₂ a.val, hU₁ a.val a.property⟩
        ⟨glueAtProjL A B u₁ u₂ b.val, hU₁ b.val b.property⟩ from hadj)).trans ih
    · have : (⟨glueAtProjL A B u₁ u₂ a.val, hU₁ a.val a.property⟩ : U₁) =
          ⟨glueAtProjL A B u₁ u₂ b.val, hU₁ b.val b.property⟩ := Subtype.ext heq
      rw [this]; exact ih

private lemma connected_of_connected_glueAt_left {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {u₁ : V₁} {u₂ : V₂} (hG : (glueAt A B u₁ u₂).Connected) : A.Connected := by
  rw [connected_iff_exists_forall_reachable]; refine ⟨u₁, fun a ↦ ?_⟩
  obtain ⟨p⟩ := hG.preconnected (gluingInl _ u₁) (gluingInl _ a)
  exact (reachable_induce_glueAtProjL (U := Set.univ) (U₁ := Set.univ)
    (fun _ _ ↦ Set.mem_univ _)
    (p.map ⟨fun z ↦ ⟨z, Set.mem_univ z⟩, fun h ↦ h⟩)).map ⟨Subtype.val, fun h ↦ h⟩

/-- Single-vertex gluing `glueAt A B u₁ u₂` is connected iff both `A` and `B` are connected. -/
theorem connected_glueAt_iff (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    (glueAt A B u₁ u₂).Connected ↔ A.Connected ∧ B.Connected := by
  refine ⟨fun hG ↦ ⟨connected_of_connected_glueAt_left hG,
      connected_of_connected_glueAt_left ((glueAtSymmIso A B u₁ u₂).connected_iff.mp hG)⟩, ?_⟩
  rintro ⟨hA, hB⟩
  rw [connected_iff_exists_forall_reachable]; refine ⟨glueAtRoot A B u₁ u₂, fun x ↦ ?_⟩
  rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [glueAtRoot_eq_inl]; exact (hA.preconnected u₁ a).map ⟨gluingInl _, fun h ↦ by simpa⟩
  · rw [glueAtRoot_eq_inr]; exact (hB.preconnected u₂ b).map ⟨gluingInr _, fun h ↦ by simpa⟩

private lemma glueAt_walk_mem_root_of_inl_inr (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) :
    ∀ {x y : GluingVertex (pointGluingIso A B u₁ u₂)} (p : (glueAt A B u₁ u₂).Walk x y),
      (∃ a : V₁, a ≠ u₁ ∧ gluingInl (pointGluingIso A B u₁ u₂) a = x) →
      (∃ b : V₂, gluingInr (pointGluingIso A B u₁ u₂) b = y) →
      glueAtRoot A B u₁ u₂ ∈ p.support := by
  intro x y p; induction p with
  | nil =>
    rintro ⟨a, ha, rfl⟩ ⟨b, hb⟩
    obtain ⟨hau, _⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ a b).mp hb.symm; exact (ha hau).elim
  | @cons x mid y hxy q ih =>
    rintro ⟨a, ha, rfl⟩ hy
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) mid with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · by_cases ha' : a' = u₁
      · subst ha'; exact List.mem_cons_of_mem _ q.start_mem_support
      · exact List.mem_cons_of_mem _ (ih ⟨a', ha', rfl⟩ hy)
    · rcases (glueAt_adj_inl_inr A B u₁ u₂ a b').mp hxy with ⟨hau, _⟩ | ⟨hb', _⟩
      · exact (ha hau).elim
      · subst hb'
        exact List.mem_cons_of_mem _ ((glueAtRoot_eq_inr A B u₁ b').symm ▸ q.start_mem_support)

private lemma glueAt_walk_mem_root_of_inl_inr_induce {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {u₁ : V₁} {u₂ : V₂} {U : Finset (GluingVertex (pointGluingIso A B u₁ u₂))}
    (hconn : ((glueAt A B u₁ u₂).induce (U : Set _)).Connected) {a : V₁} (ha : a ≠ u₁) {b : V₂}
    (haU : gluingInl (pointGluingIso A B u₁ u₂) a ∈ U)
    (hbU : gluingInr (pointGluingIso A B u₁ u₂) b ∈ U) : glueAtRoot A B u₁ u₂ ∈ U := by
  obtain ⟨p⟩ := hconn.preconnected ⟨_, haU⟩ ⟨_, hbU⟩
  have hmem := glueAt_walk_mem_root_of_inl_inr A B u₁ u₂
    (p.map (Embedding.induce (U : Set _)).toHom) ⟨a, ha, rfl⟩ ⟨b, rfl⟩
  rw [Walk.support_map] at hmem; obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem; exact hz ▸ z.property

end BasicGluing

section FiniteGluingInvariants
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Vertex cardinality identity for single-vertex gluing:
`|V(glueAt A B u₁ u₂)| + 1 = |V₁| + |V₂|`. -/
theorem card_vertex_glueAt (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    Fintype.card (GluingVertex (pointGluingIso A B u₁ u₂)) + 1 =
      Fintype.card V₁ + Fintype.card V₂ := by
  simpa using card_gluingVertex_add (pointGluingIso A B u₁ u₂)

/-- The degree of the glued root equals the sum of the degrees of `u₁` and `u₂`. -/
theorem degree_glueAt_root (A : SimpleGraph V₁) (B : SimpleGraph V₂) [DecidableRel A.Adj]
    [DecidableRel B.Adj] (u₁ : V₁) (u₂ : V₂) [DecidableRel (glueAt A B u₁ u₂).Adj] :
    (glueAt A B u₁ u₂).degree (glueAtRoot A B u₁ u₂) = A.degree u₁ + B.degree u₂ := by
  let emb₁ : V₁ ↪ GluingVertex (pointGluingIso A B u₁ u₂) := ⟨gluingInl _, gluingInl_injective _⟩
  let emb₂ : V₂ ↪ GluingVertex (pointGluingIso A B u₁ u₂) := ⟨gluingInr _, gluingInr_injective _⟩
  have hdisj : Disjoint ((A.neighborFinset u₁).map emb₁) ((B.neighborFinset u₂).map emb₂) := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁; obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hx₂
    obtain ⟨_, hbu⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ a b).mp hba.symm
    exact B.loopless.irrefl u₂ ((mem_neighborFinset B u₂ u₂).mp (hbu ▸ hb))
  have hset : (glueAt A B u₁ u₂).neighborFinset (glueAtRoot A B u₁ u₂) =
      ((A.neighborFinset u₁).map emb₁).disjUnion ((B.neighborFinset u₂).map emb₂) hdisj := by
    ext x; rw [mem_neighborFinset, Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map]
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [glueAtRoot_eq_inl, glueAt_adj_inl_inl]
      refine ⟨fun ha ↦ Or.inl ⟨a, (mem_neighborFinset A u₁ a).mpr ha, rfl⟩, ?_⟩
      rintro (⟨c, hc, hca⟩ | ⟨b, hb, hba⟩)
      · exact (gluingInl_inj _).mp hca ▸ (mem_neighborFinset A u₁ c).mp hc
      · obtain ⟨_, hbu⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ a b).mp hba.symm
        exact (B.loopless.irrefl u₂ ((mem_neighborFinset B u₂ u₂).mp (hbu ▸ hb))).elim
    · rw [glueAtRoot_eq_inr, glueAt_adj_inr_inr]
      refine ⟨fun hb ↦ Or.inr ⟨b, (mem_neighborFinset B u₂ b).mpr hb, rfl⟩, ?_⟩
      rintro (⟨a, ha, hab⟩ | ⟨d, hd, hdb⟩)
      · obtain ⟨hau, _⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ a b).mp hab
        exact (A.loopless.irrefl u₁ ((mem_neighborFinset A u₁ u₁).mp (hau ▸ ha))).elim
      · exact (gluingInr_inj _).mp hdb ▸ (mem_neighborFinset B u₂ d).mp hd
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, hset, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

/-- Any non-root left vertex retains its `A`-degree in `glueAt A B u₁ u₂`. -/
theorem degree_glueAt_inl_ne (A : SimpleGraph V₁) (B : SimpleGraph V₂) [DecidableRel A.Adj]
    {u₁ x : V₁} (hx : x ≠ u₁) (u₂ : V₂) [DecidableRel (glueAt A B u₁ u₂).Adj] :
    (glueAt A B u₁ u₂).degree (gluingInl (pointGluingIso A B u₁ u₂) x) = A.degree x := by
  let emb₁ : V₁ ↪ GluingVertex (pointGluingIso A B u₁ u₂) := ⟨gluingInl _, gluingInl_injective _⟩
  have hset : (glueAt A B u₁ u₂).neighborFinset (gluingInl (pointGluingIso A B u₁ u₂) x) =
      (A.neighborFinset x).map emb₁ := by
    ext y; rw [mem_neighborFinset, Finset.mem_map]
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) y with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [glueAt_adj_inl_inl]
      exact ⟨fun ha ↦ ⟨a, (mem_neighborFinset A x a).mpr ha, rfl⟩,
        fun ⟨c, hc, hca⟩ ↦ (gluingInl_inj _).mp hca ▸ (mem_neighborFinset A x c).mp hc⟩
    · rw [glueAt_adj_inl_inr]
      refine ⟨fun h ↦ h.elim (fun ⟨hxu, _⟩ ↦ (hx hxu).elim) fun ⟨hbu, hax⟩ ↦
          ⟨u₁, (mem_neighborFinset A x u₁).mpr hax, by
            rw [hbu]; exact (glueAtRoot_eq_inl A B u₁ u₂).symm.trans
              (glueAtRoot_eq_inr A B u₁ u₂)⟩,
        fun ⟨a, ha, hab⟩ ↦ let ⟨hau, hbu⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ a b).mp hab
          Or.inr ⟨hbu, hau ▸ (mem_neighborFinset A x a).mp ha⟩⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hset, Finset.card_map]

/-- Any non-root right vertex retains its `B`-degree in `glueAt A B u₁ u₂`. -/
theorem degree_glueAt_inr_ne (A : SimpleGraph V₁) (B : SimpleGraph V₂) [DecidableRel B.Adj]
    (u₁ : V₁) {u₂ y : V₂} (hy : y ≠ u₂) [DecidableRel (glueAt A B u₁ u₂).Adj] :
    (glueAt A B u₁ u₂).degree (gluingInr (pointGluingIso A B u₁ u₂) y) = B.degree y := by
  classical
  have hdeg := ((glueAtSymmIso A B u₁ u₂).degree_eq (gluingInr (pointGluingIso A B u₁ u₂) y)).symm
  rw [glueAtSymmIso_inr] at hdeg; exact hdeg.trans (degree_glueAt_inl_ne B A hy u₁)

/-- Edge cardinality identity for single-vertex gluing:
`|E(glueAt A B u₁ u₂)| = |E(A)| + |E(B)|`. -/
theorem card_edgeFinset_glueAt (A : SimpleGraph V₁) (B : SimpleGraph V₂) [DecidableRel A.Adj]
    [DecidableRel B.Adj] (u₁ : V₁) (u₂ : V₂) [DecidableRel (glueAt A B u₁ u₂).Adj] :
    (glueAt A B u₁ u₂).edgeFinset.card = A.edgeFinset.card + B.edgeFinset.card := by
  classical
  have hG := (glueAt A B u₁ u₂).sum_degrees_eq_twice_card_edges
  have hA := A.sum_degrees_eq_twice_card_edges
  have hB := B.sum_degrees_eq_twice_card_edges
  have hsum : ∑ x : GluingVertex (pointGluingIso A B u₁ u₂), (glueAt A B u₁ u₂).degree x =
      (∑ a : V₁, (glueAt A B u₁ u₂).degree (gluingInl _ a)) +
        ∑ b : {b : V₂ // b ∉ ({u₂} : Set V₂)}, (glueAt A B u₁ u₂).degree (gluingInr _ b.val) := by
    rw [← (gluingVertexEquivSum (pointGluingIso A B u₁ u₂)).symm.sum_comp, Fintype.sum_sum_type]
    rfl
  have hsumL : ∑ a : V₁, (glueAt A B u₁ u₂).degree (gluingInl (pointGluingIso A B u₁ u₂) a) =
      (∑ a : V₁, A.degree a) + B.degree u₂ := by
    rw [← Finset.add_sum_erase Finset.univ
        (fun a ↦ (glueAt A B u₁ u₂).degree (gluingInl _ a)) (Finset.mem_univ u₁),
      ← Finset.add_sum_erase Finset.univ (fun a ↦ A.degree a) (Finset.mem_univ u₁),
      Finset.sum_congr rfl fun a ha ↦ degree_glueAt_inl_ne A B (Finset.ne_of_mem_erase ha) u₂,
      ← glueAtRoot_eq_inl A B u₁ u₂, degree_glueAt_root A B u₁ u₂]; ring
  have hsumR : ∑ b : {b : V₂ // b ∉ ({u₂} : Set V₂)},
        (glueAt A B u₁ u₂).degree (gluingInr (pointGluingIso A B u₁ u₂) b.val) =
      ∑ b ∈ Finset.univ.erase u₂, B.degree b := by
    rw [Finset.sum_congr rfl fun b _ ↦ degree_glueAt_inr_ne A B u₁ b.property]
    exact Finset.sum_bij (fun b _ ↦ b.val)
      (fun b _ ↦ Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, Finset.ne_of_mem_erase hb⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hsumB := Finset.add_sum_erase Finset.univ (fun b ↦ B.degree b) (Finset.mem_univ u₂)
  omega

/-- Gluing a unicyclic graph `A` and a tree `B` at a single vertex yields a unicyclic graph. -/
theorem isUnicyclic_glueAt_of_isUnicyclic_of_isTree (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    [DecidableRel A.Adj] (u₁ : V₁) (u₂ : V₂) [DecidableRel (glueAt A B u₁ u₂).Adj]
    (hA : A.IsUnicyclic) (hB : B.IsTree) : (glueAt A B u₁ u₂).IsUnicyclic := by
  classical
  rw [isUnicyclic_iff] at hA ⊢; have hE := card_edgeFinset_glueAt A B u₁ u₂
  have hV := card_vertex_glueAt A B u₁ u₂; have hTB := hB.card_edgeFinset
  exact ⟨(connected_glueAt_iff A B u₁ u₂).mpr ⟨hA.1, hB.connected⟩, by omega⟩

/-- Gluing a bicyclic graph `A` and a tree `B` at a single vertex yields a bicyclic graph. -/
theorem isBicyclic_glueAt_of_isBicyclic_of_isTree (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    [DecidableRel A.Adj] (u₁ : V₁) (u₂ : V₂) [DecidableRel (glueAt A B u₁ u₂).Adj]
    (hA : A.IsBicyclic) (hB : B.IsTree) : (glueAt A B u₁ u₂).IsBicyclic := by
  classical
  rw [isBicyclic_iff] at hA ⊢; have hE := card_edgeFinset_glueAt A B u₁ u₂
  have hV := card_vertex_glueAt A B u₁ u₂; have hTB := hB.card_edgeFinset
  exact ⟨(connected_glueAt_iff A B u₁ u₂).mpr ⟨hA.1, hB.connected⟩, by omega⟩

/-- Gluing two unicyclic graphs `A` and `B` at a single vertex yields a bicyclic graph. -/
theorem isBicyclic_glueAt_of_isUnicyclic_of_isUnicyclic (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    [DecidableRel A.Adj] [DecidableRel B.Adj] (u₁ : V₁) (u₂ : V₂)
    [DecidableRel (glueAt A B u₁ u₂).Adj] (hA : A.IsUnicyclic) (hB : B.IsUnicyclic) :
    (glueAt A B u₁ u₂).IsBicyclic := by
  rw [isUnicyclic_iff] at hA hB; rw [isBicyclic_iff]
  have hE := card_edgeFinset_glueAt A B u₁ u₂; have hV := card_vertex_glueAt A B u₁ u₂
  exact ⟨(connected_glueAt_iff A B u₁ u₂).mpr ⟨hA.1, hB.1⟩, by omega⟩

end FiniteGluingInvariants
end SingleVertexGluing

/-! ### 2. Pair-Rooted Connected Set Counts and Single-Vertex Gluing Enumeration -/

section PairRootedAndGluingEnumeration

section PairCounts
variable {V : Type*} [Fintype V]

/-- The number `N(G, u, v)` of connected vertex sets of `G` containing both `u` and `v`. -/
@[expose] noncomputable def pairConnectedSetCount (G : SimpleGraph V) (u v : V) : ℕ :=
  (@Finset.filter _ (fun U : Finset V ↦ u ∈ U ∧ v ∈ U) (Classical.decPred _)
    (connectedSets G)).card

/-- Definitional characterization of `PaperLib.SimpleGraph.pairConnectedSetCount`. -/
theorem pairConnectedSetCount_def (G : SimpleGraph V) (u v : V) :
    pairConnectedSetCount G u v =
      (@Finset.filter _ (fun U : Finset V ↦ u ∈ U ∧ v ∈ U) (Classical.decPred _)
        (connectedSets G)).card := rfl

@[simp, grind =]
theorem pairConnectedSetCount_self (G : SimpleGraph V) (u : V) :
    pairConnectedSetCount G u u = rootedConnectedSetCount G u := by
  classical
  rw [pairConnectedSetCount_def, rootedConnectedSetCount_def, rootedConnectedSets_def]
  congr 1; ext U; simp [and_self]

/-- Symmetry of `pairConnectedSetCount`: `N(G, u, v) = N(G, v, u)`. -/
theorem pairConnectedSetCount_comm (G : SimpleGraph V) (u v : V) :
    pairConnectedSetCount G u v = pairConnectedSetCount G v u := by
  classical
  rw [pairConnectedSetCount_def, pairConnectedSetCount_def]; congr 1; ext U; simp [and_comm]

/-- In a connected finite graph, `1 ≤ N(G, u, v)` (witnessed by `Finset.univ`). -/
theorem one_le_pairConnectedSetCount_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) : 1 ≤ pairConnectedSetCount G u v := by
  rw [pairConnectedSetCount_def, Finset.one_le_card]
  exact ⟨Finset.univ, by simp [univ_mem_connectedSets_iff.mpr hG]⟩

/-- Decomposition of rooted connected sets at `u` according to avoidance or inclusion of `v ≠ u`:
`N(G, u) = N(G - v, u) + N(G, u, v)`. -/
theorem rootedConnectedSetCount_eq_induce_compl_add_pair (G : SimpleGraph V) [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    rootedConnectedSetCount G u =
      rootedConnectedSetCount (G.induce ({v}ᶜ : Set V)) ⟨u, huv⟩ +
        pairConnectedSetCount G u v := by
  classical
  have hsplit : rootedConnectedSetCount G u =
      ((rootedConnectedSets G u).filter (v ∉ ·)).card +
        ((rootedConnectedSets G u).filter (v ∈ ·)).card := by
    rw [rootedConnectedSetCount_def, add_comm]
    simpa using (Finset.card_filter_add_card_filter_not (s := rootedConnectedSets G u)
      (p := (v ∈ ·))).symm
  let eSub : {U : Finset V // U ∈ rootedConnectedSets G u ∧ (U : Set V) ⊆ ({v}ᶜ : Set V)} ≃
      {U : Finset V // U ∈ (rootedConnectedSets G u).filter (v ∉ ·)} :=
    Equiv.subtypeEquivRight fun U ↦ by
      rw [Finset.mem_filter, Set.subset_compl_singleton_iff, Finset.mem_coe]
  let eTot := (rootedConnectedSetsInduceEquiv G ({v}ᶜ : Set V) ⟨u, huv⟩).trans eSub
  have hleft : ((rootedConnectedSets G u).filter (v ∉ ·)).card =
      rootedConnectedSetCount (G.induce ({v}ᶜ : Set V)) ⟨u, huv⟩ := by
    rw [rootedConnectedSetCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
    exact (Fintype.card_congr eTot).symm
  have hright : ((rootedConnectedSets G u).filter (v ∈ ·)).card =
      pairConnectedSetCount G u v := by
    rw [pairConnectedSetCount_def]; congr 1; ext U; simp [and_assoc]
  rw [hsplit, hleft, hright]

end PairCounts

section GluingEnumeration
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

private noncomputable def mapInduceGlueIso {X Y : Type*} (e : X ↪ Y) {G : SimpleGraph X}
    {H : SimpleGraph Y} (hadj : ∀ x y, H.Adj (e x) (e y) ↔ G.Adj x y) (U : Finset X) :
    G.induce (U : Set X) ≃g H.induce ((U.map e : Finset Y) : Set Y) where
  toEquiv := Equiv.ofBijective
    (fun x ↦ ⟨e x.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem e x.property)⟩)
    ⟨fun _ _ h ↦ Subtype.ext (e.injective (Subtype.ext_iff.mp h)),
      fun ⟨_, hy⟩ ↦ let ⟨a, ha, h⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
  map_rel_iff' {x y} := hadj x.val y.val

private lemma connected_induce_union_of_mem {V : Type*} {G : SimpleGraph V} {s t : Set V}
    {w : V} (hs : (G.induce s).Connected) (ht : (G.induce t).Connected)
    (hws : w ∈ s) (hwt : w ∈ t) : (G.induce (s ∪ t)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨w, Or.inl hws⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  rcases hx with hxs | hxt
  · let f₁ : G.induce s →g G.induce (s ∪ t) := ⟨fun z ↦ ⟨z.val, Or.inl z.property⟩, fun h ↦ h⟩
    exact (hs.preconnected ⟨w, hws⟩ ⟨x, hxs⟩).map f₁
  · let f₂ : G.induce t →g G.induce (s ∪ t) := ⟨fun z ↦ ⟨z.val, Or.inr z.property⟩, fun h ↦ h⟩
    exact (ht.preconnected ⟨w, hwt⟩ ⟨x, hxt⟩).map f₂

private lemma glueAt_rooted_left_of_root (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁)
    (u₂ : V₂) {U : Finset (GluingVertex (pointGluingIso A B u₁ u₂))}
    (hU : U ∈ rootedConnectedSets (glueAt A B u₁ u₂) (glueAtRoot A B u₁ u₂)) :
    (@Finset.filter _ (fun a : V₁ ↦ gluingInl (pointGluingIso A B u₁ u₂) a ∈ U)
      (Classical.decPred _) Finset.univ) ∈ rootedConnectedSets A u₁ := by
  classical
  obtain ⟨hUconn, hwU⟩ := mem_rootedConnectedSets.mp hU
  have hu₁ : u₁ ∈ @Finset.filter _ (fun a : V₁ ↦ gluingInl (pointGluingIso A B u₁ u₂) a ∈ U)
      (Classical.decPred _) Finset.univ := by simp [← glueAtRoot_eq_inl, hwU]
  refine mem_rootedConnectedSets.mpr ⟨?_, hu₁⟩
  rw [connected_iff_exists_forall_reachable]; refine ⟨⟨u₁, Finset.mem_coe.mpr hu₁⟩, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨p⟩ := hUconn.preconnected ⟨glueAtRoot A B u₁ u₂, hwU⟩
    ⟨gluingInl _ a, by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ha⟩
  have hmem : ∀ x ∈ (U : Set (GluingVertex (pointGluingIso A B u₁ u₂))),
      glueAtProjL A B u₁ u₂ x ∈
        ((@Finset.filter _ (fun a : V₁ ↦ gluingInl (pointGluingIso A B u₁ u₂) a ∈ U)
          (Classical.decPred _) Finset.univ : Finset V₁) : Set V₁) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) x with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · exact hx
    · rw [glueAtProjL_inr, ← glueAtRoot_eq_inl]; exact hwU
  exact reachable_induce_glueAtProjL hmem p

private noncomputable def rootedGlueEquiv (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) [DecidableEq (GluingVertex (pointGluingIso A B u₁ u₂))] :
    rootedConnectedSets (glueAt A B u₁ u₂) (glueAtRoot A B u₁ u₂) ≃
      rootedConnectedSets A u₁ × rootedConnectedSets B u₂ where
  toFun U :=
    have hU' : U.val.map (glueAtSymmIso A B u₁ u₂).toEquiv.toEmbedding ∈
        rootedConnectedSets (glueAt B A u₂ u₁) (glueAtRoot B A u₂ u₁) := by
      rw [← glueAtSymmIso_root A B u₁ u₂,
        ← Iso.rootedConnectedSetsEquiv_apply (glueAtSymmIso A B u₁ u₂) _ U]
      exact (Iso.rootedConnectedSetsEquiv (glueAtSymmIso A B u₁ u₂) _ U).property
    ⟨⟨@Finset.filter _ (fun a : V₁ ↦ gluingInl (pointGluingIso A B u₁ u₂) a ∈ U.val)
        (Classical.decPred _) Finset.univ, glueAt_rooted_left_of_root A B u₁ u₂ U.property⟩,
      ⟨@Finset.filter _ (fun b : V₂ ↦ gluingInr (pointGluingIso A B u₁ u₂) b ∈ U.val)
        (Classical.decPred _) Finset.univ, by
        convert glueAt_rooted_left_of_root B A u₂ u₁ hU' using 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hb ↦ ⟨gluingInr _ b, hb, glueAtSymmIso_inr A B u₁ u₂ b⟩,
          fun ⟨z, hz, hzb⟩ ↦ by
            have hz' := congrArg (glueAtSymmIso A B u₁ u₂).toEquiv.symm hzb
            rw [Equiv.symm_apply_apply] at hz'
            subst hz'; exact hz⟩⟩⟩
  invFun p :=
    let emb₁ : V₁ ↪ GluingVertex (pointGluingIso A B u₁ u₂) := ⟨gluingInl _, gluingInl_injective _⟩
    let emb₂ : V₂ ↪ GluingVertex (pointGluingIso A B u₁ u₂) := ⟨gluingInr _, gluingInr_injective _⟩
    ⟨p.1.val.map emb₁ ∪ p.2.val.map emb₂, by
      obtain ⟨hc₁, hu₁⟩ := mem_rootedConnectedSets.mp p.1.property
      obtain ⟨hc₂, hu₂⟩ := mem_rootedConnectedSets.mp p.2.property
      have hw₁ : glueAtRoot A B u₁ u₂ ∈ ((p.1.val.map emb₁ : Finset _) : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u₁, hu₁, (glueAtRoot_eq_inl A B u₁ u₂).symm⟩)
      have hw₂ : glueAtRoot A B u₁ u₂ ∈ ((p.2.val.map emb₂ : Finset _) : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u₂, hu₂, (glueAtRoot_eq_inr A B u₁ u₂).symm⟩)
      refine mem_rootedConnectedSets.mpr ⟨?_, Finset.mem_union_left _ hw₁⟩
      rw [Finset.coe_union]
      exact connected_induce_union_of_mem
        ((mapInduceGlueIso _ (glueAt_adj_inl_inl A B u₁ u₂) p.1.val).connected_iff.mp hc₁)
        ((mapInduceGlueIso _ (glueAt_adj_inr_inr A B u₁ u₂) p.2.val).connected_iff.mp hc₂) hw₁ hw₂⟩
  left_inv U := by
    ext z
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h, he⟩ ↦ he ▸ h) (fun ⟨_, h, he⟩ ↦ he ▸ h),
        fun h ↦ Or.inl ⟨a, h, rfl⟩⟩
    · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun h ↦ h.elim (fun ⟨_, h, he⟩ ↦ he ▸ h) (fun ⟨_, h, he⟩ ↦ he ▸ h),
        fun h ↦ Or.inr ⟨b, h, rfl⟩⟩
  right_inv p := by
    ext a
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, gluingInl_inj, exists_eq_right]
      exact ⟨fun h ↦ h.elim id fun ⟨b, _, hba⟩ ↦ by
        obtain ⟨hau, _⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ a b).mp hba.symm
        exact hau ▸ (mem_rootedConnectedSets.mp p.1.property).2, Or.inl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, gluingInr_inj, exists_eq_right]
      exact ⟨fun h ↦ h.elim (fun ⟨c, _, hca⟩ ↦ by
        obtain ⟨_, hau⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ c a).mp hca
        exact hau ▸ (mem_rootedConnectedSets.mp p.2.property).2) id, Or.inr⟩

/-- Rooted connected set count at the glued root:
`N(glueAt A B u₁ u₂, root) = N(A, u₁) * N(B, u₂)`. -/
theorem rootedConnectedSetCount_glueAt_root (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) :
    rootedConnectedSetCount (glueAt A B u₁ u₂) (glueAtRoot A B u₁ u₂) =
      rootedConnectedSetCount A u₁ * rootedConnectedSetCount B u₂ := by
  classical
  rw [rootedConnectedSetCount_def, rootedConnectedSetCount_def, rootedConnectedSetCount_def,
    ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_prod]
  exact Fintype.card_congr (rootedGlueEquiv A B u₁ u₂)

private lemma mem_connectedSets_glueAt_filter_not_root (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) {U : Finset (GluingVertex (pointGluingIso A B u₁ u₂))} :
    (U ∈ connectedSets (glueAt A B u₁ u₂) ∧ glueAtRoot A B u₁ u₂ ∉ U) ↔
      (∃ U₁ ∈ connectedSets A, u₁ ∉ U₁ ∧ U₁.map ⟨gluingInl _, gluingInl_injective _⟩ = U) ∨
        (∃ U₂ ∈ connectedSets B, u₂ ∉ U₂ ∧
          U₂.map ⟨gluingInr _, gluingInr_injective _⟩ = U) := by
  classical
  let emb₁ : V₁ ↪ GluingVertex (pointGluingIso A B u₁ u₂) := ⟨gluingInl _, gluingInl_injective _⟩
  let emb₂ : V₂ ↪ GluingVertex (pointGluingIso A B u₁ u₂) := ⟨gluingInr _, gluingInr_injective _⟩
  simp only [mem_connectedSets]; constructor
  · rintro ⟨hconn, hwU⟩
    obtain ⟨z₀, hz₀⟩ := nonempty_of_mem_connectedSets (mem_connectedSets.mpr hconn)
    have hno : ∀ {a : V₁} {b : V₂}, gluingInl _ a ∈ U → gluingInr _ b ∈ U → False := by
      intro a b haU hbU
      by_cases hau : a = u₁
      · exact hwU (by simpa only [glueAtRoot_eq_inl, hau] using haU)
      · exact hwU (glueAt_walk_mem_root_of_inl_inr_induce hconn hau haU hbU)
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) z₀ with ⟨a₀, rfl⟩ | ⟨b₀, rfl⟩
    · let U₁ := Finset.univ.filter fun a : V₁ ↦ gluingInl (pointGluingIso A B u₁ u₂) a ∈ U
      have hsub : U₁.map emb₁ = U := by
        ext z
        rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) z with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · simp [U₁, emb₁]
        · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, emb₁, U₁]
          exact ⟨fun ⟨_, haU, hab⟩ ↦ hab ▸ haU, fun hbU ↦ (hno hz₀ hbU).elim⟩
      exact Or.inl ⟨U₁, (mapInduceGlueIso emb₁ (glueAt_adj_inl_inl A B u₁ u₂) U₁).connected_iff.mpr
        (hsub ▸ hconn), fun hu₁ ↦ hwU (by simpa only [glueAtRoot_eq_inl] using
          (Finset.mem_filter.mp hu₁).2), hsub⟩
    · let U₂ := Finset.univ.filter fun b : V₂ ↦ gluingInr (pointGluingIso A B u₁ u₂) b ∈ U
      have hsub : U₂.map emb₂ = U := by
        ext z
        rcases gluingVertex_eq_inl_or_inr (pointGluingIso A B u₁ u₂) z with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, emb₂, U₂]
          exact ⟨fun ⟨_, hbU, hba⟩ ↦ hba ▸ hbU, fun haU ↦ (hno haU hz₀).elim⟩
        · simp [U₂, emb₂]
      exact Or.inr ⟨U₂, (mapInduceGlueIso emb₂ (glueAt_adj_inr_inr A B u₁ u₂) U₂).connected_iff.mpr
        (hsub ▸ hconn), fun hu₂ ↦ hwU (by simpa only [glueAtRoot_eq_inr] using
          (Finset.mem_filter.mp hu₂).2), hsub⟩
  · rintro (⟨U₁, h1, hu₁, rfl⟩ | ⟨U₂, h2, hu₂, rfl⟩)
    · refine ⟨(mapInduceGlueIso emb₁ (glueAt_adj_inl_inl A B u₁ u₂) U₁).connected_iff.mp h1,
        fun hw ↦ ?_⟩
      obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hw
      exact hu₁ ((gluingInl_inj _).mp (hae.trans (glueAtRoot_eq_inl A B u₁ u₂)) ▸ ha)
    · refine ⟨(mapInduceGlueIso emb₂ (glueAt_adj_inr_inr A B u₁ u₂) U₂).connected_iff.mp h2,
        fun hw ↦ ?_⟩
      obtain ⟨b, hb, hbe⟩ := Finset.mem_map.mp hw
      exact hu₂ ((gluingInr_inj _).mp (hbe.trans (glueAtRoot_eq_inr A B u₁ u₂)) ▸ hb)

/-- Rooted connected set count at a non-root left vertex `x ≠ u₁`:
`N(glueAt A B u₁ u₂, inl x) = N(A, x) + N(A, x, u₁) * (N(B, u₂) - 1)`. -/
theorem rootedConnectedSetCount_glueAt_inl_ne (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    {u₁ x : V₁} (hx : x ≠ u₁) (u₂ : V₂) :
    rootedConnectedSetCount (glueAt A B u₁ u₂) (gluingInl (pointGluingIso A B u₁ u₂) x) =
      rootedConnectedSetCount A x +
        pairConnectedSetCount A x u₁ * (rootedConnectedSetCount B u₂ - 1) := by
  classical
  let φ := pointGluingIso A B u₁ u₂
  let G := glueAt A B u₁ u₂
  let w := glueAtRoot A B u₁ u₂
  let emb₁ : V₁ ↪ GluingVertex φ := ⟨gluingInl φ, gluingInl_injective φ⟩
  have hGsplit : rootedConnectedSetCount G (gluingInl φ x) =
      ((rootedConnectedSets G (gluingInl φ x)).filter (w ∉ ·)).card +
        ((rootedConnectedSets G (gluingInl φ x)).filter (w ∈ ·)).card := by
    rw [rootedConnectedSetCount_def, add_comm]
    simpa using (Finset.card_filter_add_card_filter_not
      (s := rootedConnectedSets G (gluingInl φ x)) (p := (w ∈ ·))).symm
  have hAsplit : rootedConnectedSetCount A x =
      ((rootedConnectedSets A x).filter (u₁ ∉ ·)).card + pairConnectedSetCount A x u₁ := by
    rw [rootedConnectedSetCount_def, pairConnectedSetCount_def, add_comm]
    rw [← Finset.card_filter_add_card_filter_not (s := rootedConnectedSets A x) (p := (u₁ ∈ ·))]
    congr 2; ext U; simp [and_assoc]
  have havoid : ((rootedConnectedSets G (gluingInl φ x)).filter (w ∉ ·)).card =
      ((rootedConnectedSets A x).filter (u₁ ∉ ·)).card := by
    refine (Finset.card_bij (fun (U₁ : Finset V₁) _ ↦ U₁.map emb₁) (fun U₁ hU₁ ↦ ?_)
      (fun _ _ _ _ h ↦ Finset.map_injective emb₁ h) (fun U hU ↦ ?_)).symm
    · obtain ⟨hU₁, hu₁⟩ := Finset.mem_filter.mp hU₁
      obtain ⟨hconn, hxU⟩ := mem_rootedConnectedSets_iff_mem_connectedSets.mp hU₁
      have hGm :=
        (mem_connectedSets_glueAt_filter_not_root A B u₁ u₂).mpr (Or.inl ⟨U₁, hconn, hu₁, rfl⟩)
      exact Finset.mem_filter.mpr ⟨mem_rootedConnectedSets_iff_mem_connectedSets.mpr
        ⟨hGm.1, Finset.mem_map_of_mem emb₁ hxU⟩, hGm.2⟩
    · obtain ⟨hU, hwU⟩ := Finset.mem_filter.mp hU
      obtain ⟨hconn, hxU⟩ := mem_rootedConnectedSets_iff_mem_connectedSets.mp hU
      rcases (mem_connectedSets_glueAt_filter_not_root A B u₁ u₂).mp ⟨hconn, hwU⟩ with
        ⟨U₁, h1, hu₁, rfl⟩ | ⟨U₂, _, _, rfl⟩
      · obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp hxU
        exact ⟨U₁, Finset.mem_filter.mpr ⟨mem_rootedConnectedSets_iff_mem_connectedSets.mpr
          ⟨h1, (gluingInl_inj φ).mp hae ▸ ha⟩, hu₁⟩, rfl⟩
      · obtain ⟨b, _, hbe⟩ := Finset.mem_map.mp hxU
        obtain ⟨hxu, _⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ x b).mp hbe.symm
        exact (hx hxu).elim
  let eRoot := rootedGlueEquiv A B u₁ u₂
  let eHit : {U : Finset (GluingVertex φ) //
      U ∈ (rootedConnectedSets G (gluingInl φ x)).filter (w ∈ ·)} ≃
      {U₁ : Finset V₁ // U₁ ∈ (connectedSets A).filter (fun U ↦ x ∈ U ∧ u₁ ∈ U)} ×
        rootedConnectedSets B u₂ :=
    { toFun := fun ⟨U, hU⟩ ↦
        let hUx := (Finset.mem_filter.mp hU).1
        let hwU := (Finset.mem_filter.mp hU).2
        let p := eRoot ⟨U, mem_rootedConnectedSets.mpr ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩
        ⟨⟨p.1.val, Finset.mem_filter.mpr ⟨(mem_rootedConnectedSets_iff_mem_connectedSets.mp
            p.1.property).1,
          (@Finset.mem_filter _ _ (Classical.decPred _)).mpr
            ⟨Finset.mem_univ x, (mem_rootedConnectedSets.mp hUx).2⟩,
          (mem_rootedConnectedSets.mp p.1.property).2⟩⟩, p.2⟩
      invFun := fun ⟨⟨U₁, hU₁⟩, U₂⟩ ↦
        let h1 := mem_rootedConnectedSets_iff_mem_connectedSets.mpr
          ⟨(Finset.mem_filter.mp hU₁).1, (Finset.mem_filter.mp hU₁).2.2⟩
        let U := eRoot.symm ⟨⟨U₁, h1⟩, U₂⟩
        ⟨U.val, Finset.mem_filter.mpr ⟨mem_rootedConnectedSets.mpr
          ⟨(mem_rootedConnectedSets.mp U.property).1,
            Finset.mem_union_left _ (Finset.mem_map_of_mem emb₁ (Finset.mem_filter.mp hU₁).2.1)⟩,
          (mem_rootedConnectedSets.mp U.property).2⟩⟩
      left_inv := fun ⟨U, hU⟩ ↦ by
        change (⟨(eRoot.symm _).val, _⟩ :
          {U : Finset (GluingVertex φ) //
            U ∈ (rootedConnectedSets G (gluingInl φ x)).filter (w ∈ ·)}) =
          ⟨U, hU⟩
        have hUx := (Finset.mem_filter.mp hU).1
        have hwU := (Finset.mem_filter.mp hU).2
        have hp : (⟨⟨(eRoot ⟨U, mem_rootedConnectedSets.mpr
            ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩).1.val,
            mem_rootedConnectedSets_iff_mem_connectedSets.mpr
              ⟨(mem_rootedConnectedSets_iff_mem_connectedSets.mp
                (eRoot ⟨U, mem_rootedConnectedSets.mpr
                  ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩).1.property).1,
                (mem_rootedConnectedSets.mp (eRoot ⟨U, mem_rootedConnectedSets.mpr
                  ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩).1.property).2⟩⟩,
            (eRoot ⟨U, mem_rootedConnectedSets.mpr
              ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩).2⟩ :
            rootedConnectedSets A u₁ × rootedConnectedSets B u₂) =
            eRoot ⟨U, mem_rootedConnectedSets.mpr ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩ :=
          Prod.ext (Subtype.ext rfl) rfl
        have hval : (eRoot.symm ⟨⟨(eRoot ⟨U, mem_rootedConnectedSets.mpr
            ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩).1.val,
            mem_rootedConnectedSets_iff_mem_connectedSets.mpr
              ⟨(mem_rootedConnectedSets_iff_mem_connectedSets.mp
                (eRoot ⟨U, mem_rootedConnectedSets.mpr
                  ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩).1.property).1,
                (mem_rootedConnectedSets.mp (eRoot ⟨U, mem_rootedConnectedSets.mpr
                  ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩).1.property).2⟩⟩,
            (eRoot ⟨U, mem_rootedConnectedSets.mpr
              ⟨(mem_rootedConnectedSets.mp hUx).1, hwU⟩⟩).2⟩).val = U :=
          congrArg Subtype.val ((congrArg eRoot.symm hp).trans (eRoot.symm_apply_apply _))
        exact Subtype.ext hval
      right_inv := fun ⟨⟨U₁, hU₁⟩, U₂⟩ ↦ by
        change (⟨⟨(eRoot _).1.val, _⟩, (eRoot _).2⟩ :
          {U₁ : Finset V₁ // U₁ ∈ (connectedSets A).filter (fun U ↦ x ∈ U ∧ u₁ ∈ U)} ×
            rootedConnectedSets B u₂) = (⟨U₁, hU₁⟩, U₂)
        have h1 := mem_rootedConnectedSets_iff_mem_connectedSets.mpr
          ⟨(Finset.mem_filter.mp hU₁).1, (Finset.mem_filter.mp hU₁).2.2⟩
        have hu₀ : (⟨(eRoot.symm ⟨⟨U₁, h1⟩, U₂⟩).val, mem_rootedConnectedSets.mpr
            ⟨(mem_rootedConnectedSets.mp (eRoot.symm ⟨⟨U₁, h1⟩, U₂⟩).property).1,
              (mem_rootedConnectedSets.mp (eRoot.symm ⟨⟨U₁, h1⟩, U₂⟩).property).2⟩⟩ :
            rootedConnectedSets (glueAt A B u₁ u₂) (glueAtRoot A B u₁ u₂)) =
            eRoot.symm ⟨⟨U₁, h1⟩, U₂⟩ := Subtype.ext rfl
        have h := (congrArg eRoot hu₀).trans (eRoot.apply_symm_apply ⟨⟨U₁, h1⟩, U₂⟩)
        have h1eq : (eRoot ⟨(eRoot.symm ⟨⟨U₁, h1⟩, U₂⟩).val, _⟩).1.val = U₁ :=
          congrArg (fun p ↦ p.1.val) h
        have h2eq : (eRoot ⟨(eRoot.symm ⟨⟨U₁, h1⟩, U₂⟩).val, _⟩).2 = U₂ :=
          congrArg Prod.snd h
        exact Prod.ext (Subtype.ext h1eq) h2eq }
  have hfilter : (connectedSets A).filter (fun U ↦ x ∈ U ∧ u₁ ∈ U) =
      @Finset.filter _ (fun U : Finset V₁ ↦ x ∈ U ∧ u₁ ∈ U) (Classical.decPred _)
        (connectedSets A) :=
    (Finset.filter_congr_decidable (connectedSets A) (fun U : Finset V₁ ↦ x ∈ U ∧ u₁ ∈ U)
      (Classical.decPred _)).symm
  have hhit : ((rootedConnectedSets G (gluingInl φ x)).filter (w ∈ ·)).card =
      pairConnectedSetCount A x u₁ * rootedConnectedSetCount B u₂ := by
    rw [pairConnectedSetCount_def, ← hfilter, rootedConnectedSetCount_def, ← Fintype.card_coe,
      ← Fintype.card_coe, ← Fintype.card_coe, ← Fintype.card_prod]
    exact Fintype.card_congr eHit
  have hB1 : 1 ≤ rootedConnectedSetCount B u₂ := one_le_rootedConnectedSetCount B u₂
  rw [hGsplit, havoid, hhit, hAsplit]
  have hmul : pairConnectedSetCount A x u₁ * rootedConnectedSetCount B u₂ =
      pairConnectedSetCount A x u₁ +
        pairConnectedSetCount A x u₁ * (rootedConnectedSetCount B u₂ - 1) := by zify [hB1]; ring
  omega

/-- Rooted connected set count at a non-root right vertex `y ≠ u₂`:
`N(glueAt A B u₁ u₂, inr y) = N(B, y) + N(B, y, u₂) * (N(A, u₁) - 1)`. -/
theorem rootedConnectedSetCount_glueAt_inr_ne (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    (u₁ : V₁) {u₂ y : V₂} (hy : y ≠ u₂) :
    rootedConnectedSetCount (glueAt A B u₁ u₂) (gluingInr (pointGluingIso A B u₁ u₂) y) =
      rootedConnectedSetCount B y +
        pairConnectedSetCount B y u₂ * (rootedConnectedSetCount A u₁ - 1) := by
  have h := Iso.rootedConnectedSetCount_eq (glueAtSymmIso A B u₁ u₂)
    (gluingInr (pointGluingIso A B u₁ u₂) y)
  rw [glueAtSymmIso_inr] at h; exact h.trans (rootedConnectedSetCount_glueAt_inl_ne B A hy u₁)

private lemma connectedSetCount_eq_rooted_add_filter_not {W : Type*} [Fintype W]
    (H : SimpleGraph W) (z : W) :
    connectedSetCount H = rootedConnectedSetCount H z +
      (@Finset.filter _ (fun U : Finset W ↦ z ∉ U) (Classical.decPred _)
        (connectedSets H)).card := by
  classical
  rw [connectedSetCount_def, rootedConnectedSetCount_def, rootedConnectedSets_def]
  convert (Finset.card_filter_add_card_filter_not (s := connectedSets H) (p := (z ∈ ·))).symm

/-- Unrooted connected set count identity for single-vertex gluing:
`N(glueAt A B u₁ u₂) + 1 = N(A) + N(B) + (N(A, u₁) - 1) * (N(B, u₂) - 1)`. -/
theorem connectedSetCount_glueAt (A : SimpleGraph V₁) (B : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) :
    connectedSetCount (glueAt A B u₁ u₂) + 1 =
      connectedSetCount A + connectedSetCount B +
        (rootedConnectedSetCount A u₁ - 1) * (rootedConnectedSetCount B u₂ - 1) := by
  classical
  let φ := pointGluingIso A B u₁ u₂
  let emb₁ : V₁ ↪ GluingVertex φ := ⟨gluingInl φ, gluingInl_injective φ⟩
  let emb₂ : V₂ ↪ GluingVertex φ := ⟨gluingInr φ, gluingInr_injective φ⟩
  let map₁ : Finset V₁ ↪ Finset (GluingVertex φ) := ⟨Finset.map emb₁, Finset.map_injective emb₁⟩
  let map₂ : Finset V₂ ↪ Finset (GluingVertex φ) := ⟨Finset.map emb₂, Finset.map_injective emb₂⟩
  have hdisj : Disjoint (((connectedSets A).filter (u₁ ∉ ·)).map map₁)
      (((connectedSets B).filter (u₂ ∉ ·)).map map₂) := by
    rw [Finset.disjoint_left]; intro U hU₁ hU₂
    obtain ⟨U₁, hU₁', rfl⟩ := Finset.mem_map.mp hU₁
    obtain ⟨U₂, hU₂', h12⟩ := Finset.mem_map.mp hU₂
    obtain ⟨a, ha⟩ := nonempty_of_mem_connectedSets (Finset.mem_filter.mp hU₁').1
    have hmem : gluingInl φ a ∈ map₂ U₂ := by rw [h12]; exact Finset.mem_map_of_mem emb₁ ha
    obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hmem
    obtain ⟨_, hbu⟩ := (gluingInl_eq_gluingInr_pt_iff A B u₁ u₂ a b).mp hba.symm
    exact (Finset.mem_filter.mp hU₂').2 (hbu ▸ hb)
  have hunion : (connectedSets (glueAt A B u₁ u₂)).filter (glueAtRoot A B u₁ u₂ ∉ ·) =
      (((connectedSets A).filter (u₁ ∉ ·)).map map₁).disjUnion
        (((connectedSets B).filter (u₂ ∉ ·)).map map₂) hdisj := by
    ext U
    simpa only [Finset.mem_filter, Finset.mem_disjUnion, Finset.mem_map, map₁, map₂,
      Function.Embedding.coeFn_mk, and_assoc] using
      mem_connectedSets_glueAt_filter_not_root A B u₁ u₂
  have havoid : (@Finset.filter _ (fun U ↦ glueAtRoot A B u₁ u₂ ∉ U) (Classical.decPred _)
      (connectedSets (glueAt A B u₁ u₂))).card =
      (@Finset.filter _ (fun U ↦ u₁ ∉ U) (Classical.decPred _) (connectedSets A)).card +
        (@Finset.filter _ (fun U ↦ u₂ ∉ U) (Classical.decPred _) (connectedSets B)).card := by
    rw [Finset.filter_congr_decidable (connectedSets (glueAt A B u₁ u₂))
        (fun U ↦ glueAtRoot A B u₁ u₂ ∉ U) (Classical.decPred _),
      Finset.filter_congr_decidable (connectedSets A) (fun U ↦ u₁ ∉ U) (Classical.decPred _),
      Finset.filter_congr_decidable (connectedSets B) (fun U ↦ u₂ ∉ U) (Classical.decPred _),
      hunion, Finset.card_disjUnion, Finset.card_map, Finset.card_map]
  have hA1 : 1 ≤ rootedConnectedSetCount A u₁ := one_le_rootedConnectedSetCount A u₁
  have hB1 : 1 ≤ rootedConnectedSetCount B u₂ := one_le_rootedConnectedSetCount B u₂
  rw [connectedSetCount_eq_rooted_add_filter_not (glueAt A B u₁ u₂)
      (glueAtRoot A B u₁ u₂),
    rootedConnectedSetCount_glueAt_root A B u₁ u₂, havoid,
    connectedSetCount_eq_rooted_add_filter_not A u₁,
    connectedSetCount_eq_rooted_add_filter_not B u₂]
  zify [hA1, hB1]; ring

/-- Integer (`ℤ`) version of `connectedSetCount_glueAt`. -/
theorem connectedSetCount_glueAt_int (A : SimpleGraph V₁) (B : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) :
    (connectedSetCount (glueAt A B u₁ u₂) : ℤ) =
      (connectedSetCount A : ℤ) + (connectedSetCount B : ℤ) - 1 +
        ((rootedConnectedSetCount A u₁ : ℤ) - 1) * ((rootedConnectedSetCount B u₂ : ℤ) - 1) := by
  have h := connectedSetCount_glueAt A B u₁ u₂
  have hA1 := one_le_rootedConnectedSetCount A u₁
  have hB1 := one_le_rootedConnectedSetCount B u₂
  zify [hA1, hB1] at h; linarith

end GluingEnumeration
end PairRootedAndGluingEnumeration

/-! ### 3. Pendant Deletion -/

section PendantDeletion
variable {V : Type*} [Fintype V]

/-- Deleting a pendant vertex `v` adjacent to `v'` identifies `H` with `glueAt (H - v) K₂ v' 0`. -/
@[expose] noncomputable def isoGlueAtTopFinTwoOfIsPendant {H : SimpleGraph V} [DecidableRel H.Adj]
    {v v' : V} (hv : H.IsPendant v) (hv' : H.Adj v v') :
    H ≃g glueAt (H.induce ({v}ᶜ : Set V)) (⊤ : SimpleGraph (Fin 2)) ⟨v', hv'.symm.ne⟩ 0 where
  toFun x := @dite _ (x = v) (Classical.propDecidable _)
    (fun _ ↦ gluingInr _ 1) (fun hx ↦ gluingInl _ ⟨x, hx⟩)
  invFun := Quotient.lift (Sum.elim Subtype.val (fun j : Fin 2 ↦ if j = 0 then v' else v))
    (glueAt_lift_sound rfl)
  left_inv x := by by_cases hx : x = v <;> simp [hx, glueAt_lift_inl, glueAt_lift_inr]
  right_inv y := by
    rcases gluingVertex_eq_inl_or_inr (pointGluingIso (H.induce ({v}ᶜ : Set V))
        (⊤ : SimpleGraph (Fin 2)) ⟨v', hv'.symm.ne⟩ 0) y with ⟨⟨x, hx⟩, rfl⟩ | ⟨j, rfl⟩
    · have hne : x ≠ v := hx; simp [glueAt_lift_inl, hne]
    · fin_cases j
      · simp [glueAt_lift_inr, hv'.symm.ne, ← glueAtRoot_eq_inl, glueAtRoot_eq_inr]
      · simp [glueAt_lift_inr]
  map_rel_iff' {x y} := by
    by_cases hx : x = v <;> by_cases hy : y = v
    · simp [hx, hy]
    · simp only [hx, hy, ↓reduceDIte, glueAt_adj_inr_inl, top_adj, ne_eq, one_ne_zero,
        false_and, or_false, Equiv.coe_fn_mk, zero_ne_one, not_false_eq_true, and_true]
      subst hx
      rw [← mem_neighborFinset, hv.neighborFinset_eq_singleton hv', Finset.mem_singleton,
        Subtype.ext_iff, eq_comm]
    · simp only [hx, hy, ↓reduceDIte, glueAt_adj_inl_inr, top_adj, ne_eq, one_ne_zero,
        false_and, or_false, Equiv.coe_fn_mk, zero_ne_one, not_false_eq_true, and_true]
      subst hy
      rw [H.adj_comm, ← mem_neighborFinset, hv.neighborFinset_eq_singleton hv',
        Finset.mem_singleton, Subtype.ext_iff, eq_comm]
    · simp [hx, hy]

/-- Definitional action of `PaperLib.SimpleGraph.isoGlueAtTopFinTwoOfIsPendant`. -/
theorem isoGlueAtTopFinTwoOfIsPendant_def [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {v v' : V} (hv : H.IsPendant v) (hv' : H.Adj v v') (x : V) :
    isoGlueAtTopFinTwoOfIsPendant hv hv' x =
      if hx : x = v then gluingInr _ 1 else gluingInl _ ⟨x, hx⟩ := by
  by_cases hx : x = v <;>
    simp only [isoGlueAtTopFinTwoOfIsPendant, RelIso.coe_fn_mk, Equiv.coe_fn_mk, hx,
      ↓reduceDIte]

@[simp, grind =]
theorem isoGlueAtTopFinTwoOfIsPendant_self {H : SimpleGraph V} [DecidableRel H.Adj]
    {v v' : V} (hv : H.IsPendant v) (hv' : H.Adj v v') :
    isoGlueAtTopFinTwoOfIsPendant hv hv' v = gluingInr _ 1 := by
  simp only [isoGlueAtTopFinTwoOfIsPendant, RelIso.coe_fn_mk, Equiv.coe_fn_mk, ↓reduceDIte]

@[simp, grind =]
theorem isoGlueAtTopFinTwoOfIsPendant_of_ne {H : SimpleGraph V} [DecidableRel H.Adj]
    {v v' : V} (hv : H.IsPendant v) (hv' : H.Adj v v') {x : V} (hx : x ≠ v) :
    isoGlueAtTopFinTwoOfIsPendant hv hv' x = gluingInl _ ⟨x, hx⟩ := by
  simp only [isoGlueAtTopFinTwoOfIsPendant, RelIso.coe_fn_mk, Equiv.coe_fn_mk, hx,
    ↓reduceDIte]

private lemma pairConnectedSetCount_top_fin_two :
    pairConnectedSetCount (⊤ : SimpleGraph (Fin 2)) 1 0 = 1 := by
  classical
  have h : @Finset.filter (Finset (Fin 2)) (fun U ↦ (1 : Fin 2) ∈ U ∧ (0 : Fin 2) ∈ U)
      (Classical.decPred _) (connectedSets (⊤ : SimpleGraph (Fin 2))) = {Finset.univ} := by
    ext U; simp only [Finset.mem_filter, mem_connectedSets_top_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, h1, h0⟩ ↦ Finset.eq_univ_iff_forall.mpr fun j ↦ by fin_cases j <;> assumption,
      fun hU ↦ hU ▸ ⟨⟨0, Finset.mem_univ _⟩, Finset.mem_univ _, Finset.mem_univ _⟩⟩
  rw [pairConnectedSetCount_def, h, Finset.card_singleton]

/-- Connected set count identity under pendant deletion:
`N(H) = N(H - v) + 1 + N(H - v, v')`. -/
theorem connectedSetCount_eq_induce_compl_add_one_add_rooted_of_isPendant {H : SimpleGraph V}
    [DecidableEq V] [DecidableRel H.Adj] {v v' : V} (hv : H.IsPendant v) (hv' : H.Adj v v') :
    connectedSetCount H =
      connectedSetCount (H.induce ({v}ᶜ : Set V)) + 1 +
        rootedConnectedSetCount (H.induce ({v}ᶜ : Set V)) ⟨v', hv'.symm.ne⟩ := by
  have he := Iso.connectedSetCount_eq (isoGlueAtTopFinTwoOfIsPendant hv hv')
  have hg := connectedSetCount_glueAt (H.induce ({v}ᶜ : Set V)) (⊤ : SimpleGraph (Fin 2))
    ⟨v', hv'.symm.ne⟩ 0
  have hK2 : connectedSetCount (⊤ : SimpleGraph (Fin 2)) = 3 := by simp
  have hK2r : rootedConnectedSetCount (⊤ : SimpleGraph (Fin 2)) 0 = 2 := by simp
  have h1 := one_le_rootedConnectedSetCount (H.induce ({v}ᶜ : Set V)) ⟨v', hv'.symm.ne⟩
  rw [← he, hK2, hK2r] at hg; omega

/-- Rooted connected set count at a pendant vertex:
`N(H, v) = 1 + N(H - v, v')`. -/
theorem rootedConnectedSetCount_eq_one_add_of_isPendant {H : SimpleGraph V} [DecidableEq V]
    [DecidableRel H.Adj] {v v' : V} (hv : H.IsPendant v) (hv' : H.Adj v v') :
    rootedConnectedSetCount H v =
      1 + rootedConnectedSetCount (H.induce ({v}ᶜ : Set V)) ⟨v', hv'.symm.ne⟩ := by
  have he := Iso.rootedConnectedSetCount_eq (isoGlueAtTopFinTwoOfIsPendant hv hv') v
  rw [isoGlueAtTopFinTwoOfIsPendant_self] at he
  have hg := rootedConnectedSetCount_glueAt_inr_ne (H.induce ({v}ᶜ : Set V))
    (⊤ : SimpleGraph (Fin 2)) ⟨v', hv'.symm.ne⟩ (by decide : (1 : Fin 2) ≠ 0)
  have hK2r : rootedConnectedSetCount (⊤ : SimpleGraph (Fin 2)) 1 = 2 := by simp
  have h1 := one_le_rootedConnectedSetCount (H.induce ({v}ᶜ : Set V)) ⟨v', hv'.symm.ne⟩
  rw [← he, hK2r, pairConnectedSetCount_top_fin_two] at hg; omega

private lemma rootedConnectedSetCount_eq_induce_compl_add_pair_of_isPendant {H : SimpleGraph V}
    [DecidableEq V] [DecidableRel H.Adj] {v v' u : V} (hv : H.IsPendant v) (hv' : H.Adj v v')
    (huv : u ≠ v) :
    rootedConnectedSetCount H u =
      rootedConnectedSetCount (H.induce ({v}ᶜ : Set V)) ⟨u, huv⟩ +
        pairConnectedSetCount (H.induce ({v}ᶜ : Set V)) ⟨u, huv⟩ ⟨v', hv'.symm.ne⟩ := by
  have he := Iso.rootedConnectedSetCount_eq (isoGlueAtTopFinTwoOfIsPendant hv hv') u
  rw [isoGlueAtTopFinTwoOfIsPendant_of_ne hv hv' huv] at he
  have hK2r : rootedConnectedSetCount (⊤ : SimpleGraph (Fin 2)) 0 = 2 := by simp
  by_cases huv' : u = v'
  · subst huv'
    have hroot' := rootedConnectedSetCount_glueAt_root (H.induce ({v}ᶜ : Set V))
      (⊤ : SimpleGraph (Fin 2)) ⟨u, huv⟩ 0
    rw [← glueAtRoot_eq_inl] at he; rw [he, hroot', hK2r, pairConnectedSetCount_self]; ring
  · have hne : (⟨u, huv⟩ : ({v}ᶜ : Set V)) ≠ ⟨v', hv'.symm.ne⟩ :=
      fun h ↦ huv' (congrArg Subtype.val h)
    have hinl := rootedConnectedSetCount_glueAt_inl_ne (H.induce ({v}ᶜ : Set V))
      (⊤ : SimpleGraph (Fin 2)) hne 0
    rw [he, hinl, hK2r]; ring

/-- Pair-rooted connected set count with a pendant vertex `v` adjacent to `v'`:
`N(H, u, v) = N(H - v, u, v')` for `u ≠ v`. -/
theorem pairConnectedSetCount_eq_induce_compl_of_isPendant {H : SimpleGraph V} [DecidableEq V]
    [DecidableRel H.Adj] {v v' u : V} (hv : H.IsPendant v) (hv' : H.Adj v v') (huv : u ≠ v) :
    pairConnectedSetCount H u v =
      pairConnectedSetCount (H.induce ({v}ᶜ : Set V)) ⟨u, huv⟩ ⟨v', hv'.symm.ne⟩ := by
  have h1 := rootedConnectedSetCount_eq_induce_compl_add_pair_of_isPendant hv hv' huv
  have h2 := rootedConnectedSetCount_eq_induce_compl_add_pair H huv; omega

/-- Rooted connected set count at a non-pendant vertex `u ≠ v`:
`N(H, u) = N(H - v, u) + N(H, u, v)`. -/
theorem rootedConnectedSetCount_ne_of_isPendant {H : SimpleGraph V} [DecidableEq V]
    [DecidableRel H.Adj] {v v' u : V} (hv : H.IsPendant v) (hv' : H.Adj v v') (huv : u ≠ v) :
    rootedConnectedSetCount H u =
      rootedConnectedSetCount (H.induce ({v}ᶜ : Set V)) ⟨u, huv⟩ +
        pairConnectedSetCount H u v := by
  rw [pairConnectedSetCount_eq_induce_compl_of_isPendant hv hv' huv]
  exact rootedConnectedSetCount_eq_induce_compl_add_pair_of_isPendant hv hv' huv

end PendantDeletion

/-! ### 4. Single-Branch Relocation -/

section SingleBranchRelocation
variable {VM VL VR : Type*}

/-- Relocate both branches `L` and `R` onto vertex `u` of `M`. -/
@[expose] def branchTransferLeft (M : SimpleGraph VM) (L : SimpleGraph VL) (R : SimpleGraph VR)
    (u : VM) (l : VL) (r : VR) :=
  glueAt (glueAt M L u l) R (gluingInl (pointGluingIso M L u l) u) r

/-- Definitional characterization of `PaperLib.SimpleGraph.branchTransferLeft`. -/
theorem branchTransferLeft_def (M : SimpleGraph VM) (L : SimpleGraph VL) (R : SimpleGraph VR)
    (u : VM) (l : VL) (r : VR) :
    branchTransferLeft M L R u l r =
      glueAt (glueAt M L u l) R (gluingInl (pointGluingIso M L u l) u) r := rfl

/-- Connectivity characterization of `PaperLib.SimpleGraph.branchTransferLeft`. -/
@[grind =]
theorem connected_branchTransferLeft_iff (M : SimpleGraph VM) (L : SimpleGraph VL)
    (R : SimpleGraph VR) (u : VM) (l : VL) (r : VR) :
    (branchTransferLeft M L R u l r).Connected ↔ M.Connected ∧ L.Connected ∧ R.Connected := by
  rw [branchTransferLeft_def, connected_glueAt_iff, connected_glueAt_iff, and_assoc]

/-- Relocate both branches `L` and `R` onto vertex `v` of `M`. -/
@[expose] def branchTransferRight (M : SimpleGraph VM) (L : SimpleGraph VL) (R : SimpleGraph VR)
    (v : VM) (l : VL) (r : VR) :=
  glueAt (glueAt M L v l) R (gluingInl (pointGluingIso M L v l) v) r

/-- Definitional characterization of `PaperLib.SimpleGraph.branchTransferRight`. -/
theorem branchTransferRight_def (M : SimpleGraph VM) (L : SimpleGraph VL) (R : SimpleGraph VR)
    (v : VM) (l : VL) (r : VR) :
    branchTransferRight M L R v l r =
      glueAt (glueAt M L v l) R (gluingInl (pointGluingIso M L v l) v) r := rfl

/-- Connectivity characterization of `PaperLib.SimpleGraph.branchTransferRight`. -/
@[grind =]
theorem connected_branchTransferRight_iff (M : SimpleGraph VM) (L : SimpleGraph VL)
    (R : SimpleGraph VR) (v : VM) (l : VL) (r : VR) :
    (branchTransferRight M L R v l r).Connected ↔ M.Connected ∧ L.Connected ∧ R.Connected := by
  rw [branchTransferRight_def, connected_glueAt_iff, connected_glueAt_iff, and_assoc]

variable [Fintype VM] [Fintype VL] [Fintype VR]

/-- Exact integer difference for relocating `R` from `v` to `u`:
`N(G') - N(G) = (N(R, r) - 1) * (N(L, l) * N(M - v, u) - N(M - u, v))`. -/
theorem connectedSetCount_branchTransferLeft_sub (M : SimpleGraph VM) [DecidableEq VM]
    (L : SimpleGraph VL) (R : SimpleGraph VR) {u v : VM} (huv : u ≠ v) (l : VL) (r : VR) :
    (connectedSetCount (branchTransferLeft M L R u l r) : ℤ) -
        (connectedSetCount (glueAt (glueAt M L u l) R (gluingInl (pointGluingIso M L u l) v) r) :
          ℤ) =
      ((rootedConnectedSetCount R r : ℤ) - 1) *
        ((rootedConnectedSetCount L l : ℤ) *
          (rootedConnectedSetCount (M.induce ({v}ᶜ : Set VM)) ⟨u, huv⟩ : ℤ) -
          (rootedConnectedSetCount (M.induce ({u}ᶜ : Set VM)) ⟨v, huv.symm⟩ : ℤ)) := by
  have hG' := connectedSetCount_glueAt_int (glueAt M L u l) R
    (gluingInl (pointGluingIso M L u l) u) r
  have hG := connectedSetCount_glueAt_int (glueAt M L u l) R
    (gluingInl (pointGluingIso M L u l) v) r
  have hr1 : rootedConnectedSetCount (glueAt M L u l) (gluingInl (pointGluingIso M L u l) u) =
      rootedConnectedSetCount M u * rootedConnectedSetCount L l := by
    rw [← glueAtRoot_eq_inl]; exact rootedConnectedSetCount_glueAt_root M L u l
  have hr2 := rootedConnectedSetCount_glueAt_inl_ne M L huv.symm l
  have hMu := rootedConnectedSetCount_eq_induce_compl_add_pair M huv
  have hMv := rootedConnectedSetCount_eq_induce_compl_add_pair M huv.symm
  have hcomm := pairConnectedSetCount_comm M u v
  have hL1 := one_le_rootedConnectedSetCount L l
  rw [branchTransferLeft_def]; zify [hL1] at hr1 hr2 hMu hMv
  rw [hG', hG, hr1, hr2, hMu, hMv, hcomm]; ring

/-- Exact integer difference for relocating `L` from `u` to `v`:
`N(G'') - N(G) = (N(L, l) - 1) * (N(R, r) * N(M - u, v) - N(M - v, u))`. -/
theorem connectedSetCount_branchTransferRight_sub (M : SimpleGraph VM) [DecidableEq VM]
    (L : SimpleGraph VL) (R : SimpleGraph VR) {u v : VM} (huv : u ≠ v) (l : VL) (r : VR) :
    (connectedSetCount (branchTransferRight M L R v l r) : ℤ) -
        (connectedSetCount (glueAt (glueAt M L u l) R (gluingInl (pointGluingIso M L u l) v) r) :
          ℤ) =
      ((rootedConnectedSetCount L l : ℤ) - 1) *
        ((rootedConnectedSetCount R r : ℤ) *
          (rootedConnectedSetCount (M.induce ({u}ᶜ : Set VM)) ⟨v, huv.symm⟩ : ℤ) -
          (rootedConnectedSetCount (M.induce ({v}ᶜ : Set VM)) ⟨u, huv⟩ : ℤ)) := by
  have hG'' := connectedSetCount_glueAt_int (glueAt M L v l) R
    (gluingInl (pointGluingIso M L v l) v) r
  have hG := connectedSetCount_glueAt_int (glueAt M L u l) R
    (gluingInl (pointGluingIso M L u l) v) r
  have hMLu := connectedSetCount_glueAt_int M L u l
  have hMLv := connectedSetCount_glueAt_int M L v l
  have hr1 : rootedConnectedSetCount (glueAt M L v l) (gluingInl (pointGluingIso M L v l) v) =
      rootedConnectedSetCount M v * rootedConnectedSetCount L l := by
    rw [← glueAtRoot_eq_inl]; exact rootedConnectedSetCount_glueAt_root M L v l
  have hr2 := rootedConnectedSetCount_glueAt_inl_ne M L huv.symm l
  have hMu := rootedConnectedSetCount_eq_induce_compl_add_pair M huv
  have hMv := rootedConnectedSetCount_eq_induce_compl_add_pair M huv.symm
  have hcomm := pairConnectedSetCount_comm M u v
  have hL1 := one_le_rootedConnectedSetCount L l
  rw [branchTransferRight_def]; zify [hL1] at hr1 hr2 hMu hMv
  rw [hG'', hG, hMLu, hMLv, hr1, hr2, hMu, hMv, hcomm]; ring

/-- **Single-Branch Relocation Inequality**: given finite graphs with `L`, `R` connected of order
at least `2` and distinct vertices `u ≠ v` of `M`, relocating either `R` to `u` or `L` to `v`
strictly increases the number of connected vertex sets. -/
theorem connectedSetCount_lt_branchTransferLeft_or_right {M : SimpleGraph VM}
    {L : SimpleGraph VL} {R : SimpleGraph VR} (hL : L.Connected) (hR : R.Connected)
    (hVL : 2 ≤ Fintype.card VL) (hVR : 2 ≤ Fintype.card VR) {u v : VM} (huv : u ≠ v)
    (l : VL) (r : VR) :
    connectedSetCount (glueAt (glueAt M L u l) R (gluingInl (pointGluingIso M L u l) v) r) <
        connectedSetCount (branchTransferLeft M L R u l r) ∨
      connectedSetCount (glueAt (glueAt M L u l) R (gluingInl (pointGluingIso M L u l) v) r) <
        connectedSetCount (branchTransferRight M L R v l r) := by
  classical
  have hp : (2 : ℤ) ≤ rootedConnectedSetCount L l :=
    Int.ofNat_le.mpr (hVL.trans (card_le_rootedConnectedSetCount hL l))
  have hq : (2 : ℤ) ≤ rootedConnectedSetCount R r :=
    Int.ofNat_le.mpr (hVR.trans (card_le_rootedConnectedSetCount hR r))
  have hb : (1 : ℤ) ≤ rootedConnectedSetCount (M.induce ({u}ᶜ : Set VM)) ⟨v, huv.symm⟩ :=
    Int.ofNat_le.mpr (one_le_rootedConnectedSetCount _ _)
  have hsubL := connectedSetCount_branchTransferLeft_sub M L R huv l r
  have hsubR := connectedSetCount_branchTransferRight_sub M L R huv l r
  by_cases hsign : (0 : ℤ) < (rootedConnectedSetCount L l : ℤ) *
      (rootedConnectedSetCount (M.induce ({v}ᶜ : Set VM)) ⟨u, huv⟩ : ℤ) -
      (rootedConnectedSetCount (M.induce ({u}ᶜ : Set VM)) ⟨v, huv.symm⟩ : ℤ)
  · left
    have hpos := mul_pos (show (0 : ℤ) < (rootedConnectedSetCount R r : ℤ) - 1 by linarith) hsign
    linarith
  · right
    have hsignR : (0 : ℤ) < (rootedConnectedSetCount R r : ℤ) *
        (rootedConnectedSetCount (M.induce ({u}ᶜ : Set VM)) ⟨v, huv.symm⟩ : ℤ) -
        (rootedConnectedSetCount (M.induce ({v}ᶜ : Set VM)) ⟨u, huv⟩ : ℤ) := by nlinarith
    have hpos := mul_pos
      (show (0 : ℤ) < (rootedConnectedSetCount L l : ℤ) - 1 by linarith) hsignR
    linarith

end SingleBranchRelocation

/-! ### 5. Concrete Separation Witness -/

section Witnesses

private def pathThreeComplZeroIsoPathTwo :
    ((pathGraph 3).induce ({(0 : Fin 3)}ᶜ : Set (Fin 3))) ≃g pathGraph 2 where
  toFun x := if x.val = 1 then 0 else 1
  invFun | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩
  left_inv := by
    rintro ⟨x, hx⟩; have hx' : x ≠ 0 := hx
    fin_cases x <;> [exact (hx' rfl).elim; rfl; rfl]
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩; have hx' : x ≠ 0 := hx; have hy' : y ≠ 0 := hy
    fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]

private def pathThreeComplOneIsoBotTwo :
    ((pathGraph 3).induce ({(1 : Fin 3)}ᶜ : Set (Fin 3))) ≃g (⊥ : SimpleGraph (Fin 2)) where
  toFun x := if x.val = 0 then 0 else 1
  invFun | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩
  left_inv := by
    rintro ⟨x, hx⟩; have hx' : x ≠ 1 := hx
    fin_cases x <;> [rfl; exact (hx' rfl).elim; rfl]
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩; have hx' : x ≠ 1 := hx; have hy' : y ≠ 1 := hy
    fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]

/-- Attaching two leaves (`P_2` and `P_2`) at vertices `1` and `0` of `P_3` yields `17` connected
vertex sets. -/
theorem connectedSetCount_pathThree_two_leaves :
    connectedSetCount (glueAt (glueAt (pathGraph 3) (pathGraph 2) 1 0) (pathGraph 2)
      (gluingInl (pointGluingIso (pathGraph 3) (pathGraph 2) 1 0) 0) 0) =
      17 := by
  have hM : connectedSetCount (pathGraph 3) = 6 := by
    simp only [connectedSetCount_pathGraph, Nat.reduceAdd]; decide
  have hL : connectedSetCount (pathGraph 2) = 3 := by simp
  have hL0 : rootedConnectedSetCount (pathGraph 2) 0 = 2 := by simp
  have hM1 : rootedConnectedSetCount (pathGraph 3) 1 = 4 := by simp
  have hM0 : rootedConnectedSetCount (pathGraph 3) 0 = 3 := by simp
  have hMc0 : rootedConnectedSetCount ((pathGraph 3).induce ({(0 : Fin 3)}ᶜ : Set (Fin 3)))
      ⟨1, by decide⟩ = 2 := by
    have he := Iso.rootedConnectedSetCount_eq pathThreeComplZeroIsoPathTwo ⟨1, by decide⟩
    rw [show pathThreeComplZeroIsoPathTwo ⟨1, by decide⟩ = 0 from rfl] at he; simpa using he
  have hpair : pairConnectedSetCount (pathGraph 3) 0 1 = 2 := by
    have h := rootedConnectedSetCount_eq_induce_compl_add_pair (pathGraph 3) (u := 1) (v := 0)
      (by decide)
    rw [hM1, hMc0, pairConnectedSetCount_comm] at h; omega
  have hML : connectedSetCount (glueAt (pathGraph 3) (pathGraph 2) 1 0) = 11 := by
    have h := connectedSetCount_glueAt (pathGraph 3) (pathGraph 2) 1 0
    rw [hM, hL, hM1, hL0] at h; omega
  have hMLr : rootedConnectedSetCount (glueAt (pathGraph 3) (pathGraph 2) 1 0)
      (gluingInl (pointGluingIso (pathGraph 3) (pathGraph 2) 1 0) 0) = 5 := by
    have h := rootedConnectedSetCount_glueAt_inl_ne (pathGraph 3) (pathGraph 2) (u₁ := 1) (x := 0)
      (by decide) 0
    rw [hM0, hpair, hL0] at h; omega
  have hG := connectedSetCount_glueAt (glueAt (pathGraph 3) (pathGraph 2) 1 0) (pathGraph 2)
    (gluingInl (pointGluingIso (pathGraph 3) (pathGraph 2) 1 0) 0) 0
  rw [hML, hL, hMLr, hL0] at hG; omega

/-- Relocating both leaves onto the center vertex `1` of `P_3` yields the star `K_{1, 4}` with
`20` connected vertex sets. -/
theorem connectedSetCount_branchTransferLeft_pathThree :
    connectedSetCount (branchTransferLeft (pathGraph 3) (pathGraph 2) (pathGraph 2) 1 0 0) =
      20 := by
  have hsub := connectedSetCount_branchTransferLeft_sub (pathGraph 3) (pathGraph 2) (pathGraph 2)
    (u := 1) (v := 0) (by decide) 0 0
  have hMc0 : rootedConnectedSetCount ((pathGraph 3).induce ({(0 : Fin 3)}ᶜ : Set (Fin 3)))
      ⟨1, by decide⟩ = 2 := by
    have he := Iso.rootedConnectedSetCount_eq pathThreeComplZeroIsoPathTwo ⟨1, by decide⟩
    rw [show pathThreeComplZeroIsoPathTwo ⟨1, by decide⟩ = 0 from rfl] at he; simpa using he
  have hMc1 : rootedConnectedSetCount ((pathGraph 3).induce ({(1 : Fin 3)}ᶜ : Set (Fin 3)))
      ⟨0, by decide⟩ = 1 := by
    have he := Iso.rootedConnectedSetCount_eq pathThreeComplOneIsoBotTwo ⟨0, by decide⟩
    rw [show pathThreeComplOneIsoBotTwo ⟨0, by decide⟩ = 0 from rfl] at he; simpa using he
  have hL0 : rootedConnectedSetCount (pathGraph 2) 0 = 2 := by simp
  have hG := connectedSetCount_pathThree_two_leaves
  rw [hMc0, hMc1, hL0] at hsub; omega

/-- Concrete separation witness for single-branch relocation: `17 < 20`. -/
theorem connectedSetCount_pathThree_two_leaves_lt_branchTransferLeft :
    connectedSetCount (glueAt (glueAt (pathGraph 3) (pathGraph 2) 1 0) (pathGraph 2)
        (gluingInl (pointGluingIso (pathGraph 3) (pathGraph 2) 1 0) 0) 0) <
      connectedSetCount (branchTransferLeft (pathGraph 3) (pathGraph 2) (pathGraph 2) 1 0 0) := by
  rw [connectedSetCount_pathThree_two_leaves, connectedSetCount_branchTransferLeft_pathThree]
  decide

end Witnesses

end PaperLib.SimpleGraph
