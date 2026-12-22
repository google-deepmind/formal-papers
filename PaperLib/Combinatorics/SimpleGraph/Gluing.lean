module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Induced-Subgraph Gluing of Simple Graphs and Double-Coset Classification

This module develops the general construction of gluing two simple graphs `A : SimpleGraph V₁`
and `B : SimpleGraph V₂` along an isomorphism `φ : A.induce S₁ ≃g B.induce S₂` between induced
subgraphs, together with Goldschmidt's double-coset classification of setwise-preserving gluing
classes and its specialization to gluing along a graph with automorphism group of order `2`.

## Main declarations

* `SimpleGraph.gluingSetoid`, `SimpleGraph.GluingVertex`, `SimpleGraph.gluingInl`,
  `SimpleGraph.gluingInr`: quotient vertex type identifying `S₁` and `S₂` via `φ`.
* `SimpleGraph.glue`, `SimpleGraph.gluingInlEmb`, `SimpleGraph.gluingInrEmb`: the glued simple
  graph and its canonical induced graph embeddings of `A` and `B`.
* `SimpleGraph.gluingVertexEquivSum`, `SimpleGraph.card_gluingVertex_add`: vertex decomposition
  and finite cardinality formula `|V(A ∪_φ B)| + |S₁| = |V₁| + |V₂|`.
* `SimpleGraph.setStabilizer`, `SimpleGraph.setStabilizerRestrict`, `SimpleGraph.isoConj`,
  `SimpleGraph.stabilizerImage`: setwise stabilizer subgroup of an induced subgraph and its
  transferred image in `Aut(H) = (H ≃g H)`.
* `SimpleGraph.gluingIso`, `SimpleGraph.glueAlong`, `SimpleGraph.GluingEquiv`,
  `SimpleGraph.gluingEquivSetoid`, `SimpleGraph.glueCongr`: gluing parametrized by `H ≃g H` and
  setwise-preserving equivalence of glued graphs.
* `SimpleGraph.gluingEquiv_iff_doubleCoset_mk_eq`, `SimpleGraph.gluingClassesEquivDoubleCoset`,
  `SimpleGraph.gluingClassesEquivDoubleCosetSwap`: Goldschmidt's double-coset classification
  bijection between setwise-preserving gluing classes and double cosets in `H ≃g H`.
* `SimpleGraph.card_doubleCoset_eq_one_of_card_aut_eq_two`,
  `SimpleGraph.card_doubleCoset_eq_two_of_card_aut_eq_two`,
  `SimpleGraph.card_gluingClasses_eq_one_of_card_aut_eq_two`,
  `SimpleGraph.card_gluingClasses_eq_two_of_card_aut_eq_two`: dichotomy for `|Aut(H)| = 2`.
* `SimpleGraph.triangleHandleIso`, `SimpleGraph.pathThreeGraph`, `SimpleGraph.pathThreeHandleIso`:
  nontrivial witnesses realizing `1` and `2` gluing classes along `K₂`.

## References

* Shahbaz Ali, Raúl M. Falcón, Muhammad Khalid Mahmood, *Local fractional metric dimension of
  rotationally symmetric planar graphs arisen from planar chorded cycles*, arXiv:2105.07808
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Induced-Subgraph Gluing of Two Simple Graphs -/

section GluingConstruction

variable {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
variable (φ : A.induce S₁ ≃g B.induce S₂)

/-- The equivalence relation on `V₁ ⊕ V₂` identifying `Sum.inl a` with `Sum.inr b` whenever
`a ∈ S₁`, `b ∈ S₂`, and `φ ⟨a, ha⟩ = ⟨b, hb⟩`. -/
def gluingSetoid : Setoid (V₁ ⊕ V₂) where
  r
    | .inl a₁, .inl a₂ => a₁ = a₂
    | .inr b₁, .inr b₂ => b₁ = b₂
    | .inl a, .inr b => ∃ (ha : a ∈ S₁) (hb : b ∈ S₂), φ ⟨a, ha⟩ = ⟨b, hb⟩
    | .inr b, .inl a => ∃ (ha : a ∈ S₁) (hb : b ∈ S₂), φ ⟨a, ha⟩ = ⟨b, hb⟩
  iseqv :=
    { refl := by rintro (a | b) <;> rfl
      symm := by
        rintro (a₁ | b₁) (a₂ | b₂) h
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm
      trans := by
        rintro (a₁ | b₁) (a₂ | b₂) (a₃ | b₃) h₁₂ h₂₃
        · exact h₁₂.trans h₂₃
        · dsimp only at h₁₂ h₂₃ ⊢; rcases h₁₂ with rfl; exact h₂₃
        · dsimp only at h₁₂ h₂₃ ⊢
          rcases h₁₂ with ⟨_, _, h₁⟩; rcases h₂₃ with ⟨_, _, h₂⟩
          exact congrArg Subtype.val (φ.injective (h₁.trans h₂.symm))
        · dsimp only at h₁₂ h₂₃ ⊢; rcases h₂₃ with rfl; exact h₁₂
        · dsimp only at h₁₂ h₂₃ ⊢; rcases h₂₃ with rfl; exact h₁₂
        · dsimp only at h₁₂ h₂₃ ⊢
          rcases h₁₂ with ⟨_, _, h₁⟩; rcases h₂₃ with ⟨_, _, h₂⟩
          exact congrArg Subtype.val (h₁.symm.trans h₂)
        · dsimp only at h₁₂ h₂₃ ⊢; rcases h₁₂ with rfl; exact h₂₃
        · exact h₁₂.trans h₂₃ }

@[simp] lemma gluingSetoid_inl_inl (a₁ a₂ : V₁) :
    (gluingSetoid φ).r (.inl a₁) (.inl a₂) ↔ a₁ = a₂ := Iff.rfl

@[simp] lemma gluingSetoid_inr_inr (b₁ b₂ : V₂) :
    (gluingSetoid φ).r (.inr b₁) (.inr b₂) ↔ b₁ = b₂ := Iff.rfl

@[simp] lemma gluingSetoid_inl_inr (a : V₁) (b : V₂) :
    (gluingSetoid φ).r (.inl a) (.inr b) ↔
      ∃ (ha : a ∈ S₁) (hb : b ∈ S₂), φ ⟨a, ha⟩ = ⟨b, hb⟩ := Iff.rfl

@[simp] lemma gluingSetoid_inr_inl (b : V₂) (a : V₁) :
    (gluingSetoid φ).r (.inr b) (.inl a) ↔
      ∃ (ha : a ∈ S₁) (hb : b ∈ S₂), φ ⟨a, ha⟩ = ⟨b, hb⟩ := Iff.rfl

/-- The vertex type of the graph obtained by gluing `A` and `B` along
`φ : A.induce S₁ ≃g B.induce S₂`. -/
abbrev GluingVertex : Type _ := Quotient (gluingSetoid φ)

/-- The canonical injection of vertices of `A` into `GluingVertex φ`. -/
def gluingInl (a : V₁) : GluingVertex φ := Quotient.mk (gluingSetoid φ) (.inl a)

/-- The canonical injection of vertices of `B` into `GluingVertex φ`. -/
def gluingInr (b : V₂) : GluingVertex φ := Quotient.mk (gluingSetoid φ) (.inr b)

lemma gluingInl_def (a : V₁) : gluingInl φ a = Quotient.mk (gluingSetoid φ) (.inl a) := rfl

lemma gluingInr_def (b : V₂) : gluingInr φ b = Quotient.mk (gluingSetoid φ) (.inr b) := rfl

theorem gluingInl_injective : Function.Injective (gluingInl φ) := fun _ _ h ↦
  Quotient.exact (s := gluingSetoid φ) h

theorem gluingInr_injective : Function.Injective (gluingInr φ) := fun _ _ h ↦
  Quotient.exact (s := gluingSetoid φ) h

@[simp, grind =] lemma gluingInl_inj {a₁ a₂ : V₁} :
    gluingInl φ a₁ = gluingInl φ a₂ ↔ a₁ = a₂ := (gluingInl_injective φ).eq_iff

@[simp, grind =] lemma gluingInr_inj {b₁ b₂ : V₂} :
    gluingInr φ b₁ = gluingInr φ b₂ ↔ b₁ = b₂ := (gluingInr_injective φ).eq_iff

@[simp, grind =] lemma gluingInl_eq_gluingInr_iff {a : V₁} {b : V₂} :
    gluingInl φ a = gluingInr φ b ↔ ∃ (ha : a ∈ S₁) (hb : b ∈ S₂), φ ⟨a, ha⟩ = ⟨b, hb⟩ :=
  Quotient.eq (r := gluingSetoid φ)

@[simp, grind =] lemma gluingInr_eq_gluingInl_iff {b : V₂} {a : V₁} :
    gluingInr φ b = gluingInl φ a ↔ ∃ (ha : a ∈ S₁) (hb : b ∈ S₂), φ ⟨a, ha⟩ = ⟨b, hb⟩ :=
  Quotient.eq (r := gluingSetoid φ)

lemma gluingInl_apply_eq_gluingInr (a : S₁) : gluingInl φ a.val = gluingInr φ (φ a).val :=
  (gluingInl_eq_gluingInr_iff φ).mpr ⟨a.property, (φ a).property, rfl⟩

lemma gluingInr_apply_eq_gluingInl (b : S₂) : gluingInr φ b.val = gluingInl φ (φ.symm b).val :=
  (gluingInr_eq_gluingInl_iff φ).mpr ⟨(φ.symm b).property, b.property, φ.apply_symm_apply b⟩

lemma gluingVertex_eq_inl_or_inr (u : GluingVertex φ) :
    (∃ a : V₁, gluingInl φ a = u) ∨ (∃ b : V₂, gluingInr φ b = u) :=
  Quotient.inductionOn u fun x ↦ by
    rcases x with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩

theorem range_gluingInl_union_range_gluingInr :
    Set.range (gluingInl φ) ∪ Set.range (gluingInr φ) = Set.univ := by
  ext u; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  exact gluingVertex_eq_inl_or_inr φ u

theorem image_gluingInl_eq_image_gluingInr : gluingInl φ '' S₁ = gluingInr φ '' S₂ := by
  ext u; refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(φ ⟨a, ha⟩).val, (φ ⟨a, ha⟩).property, (gluingInl_apply_eq_gluingInr φ ⟨a, ha⟩).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(φ.symm ⟨b, hb⟩).val, (φ.symm ⟨b, hb⟩).property, (gluingInr_apply_eq_gluingInl φ ⟨b,
      hb⟩).symm⟩

theorem range_gluingInl_inter_range_gluingInr :
    Set.range (gluingInl φ) ∩ Set.range (gluingInr φ) = gluingInl φ '' S₁ := by
  ext u; refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨ha, _, _⟩ := (gluingInr_eq_gluingInl_iff φ).mp hb; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, ⟨(φ ⟨a, ha⟩).val, (gluingInl_apply_eq_gluingInr φ ⟨a, ha⟩).symm⟩⟩

theorem range_gluingInl_inter_range_gluingInr_right :
    Set.range (gluingInl φ) ∩ Set.range (gluingInr φ) = gluingInr φ '' S₂ := by
  rw [range_gluingInl_inter_range_gluingInr, image_gluingInl_eq_image_gluingInr]

/-- The simple graph obtained by gluing `A` and `B` along the induced-subgraph isomorphism
`φ : A.induce S₁ ≃g B.induce S₂`. Two vertices are adjacent iff they have representatives in `V₁`
adjacent in `A` or representatives in `V₂` adjacent in `B`. -/
def glue : SimpleGraph (GluingVertex φ) where
  Adj u v :=
    (∃ a₁ a₂ : V₁, gluingInl φ a₁ = u ∧ gluingInl φ a₂ = v ∧ A.Adj a₁ a₂) ∨
    (∃ b₁ b₂ : V₂, gluingInr φ b₁ = u ∧ gluingInr φ b₂ = v ∧ B.Adj b₁ b₂)
  symm := ⟨by
    rintro u v (⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩)
    · exact Or.inl ⟨a₂, a₁, h₂, h₁, hadj.symm⟩
    · exact Or.inr ⟨b₂, b₁, h₂, h₁, hadj.symm⟩⟩
  loopless := ⟨by
    rintro u (⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩)
    · exact hadj.ne ((gluingInl_injective φ) (h₁.trans h₂.symm))
    · exact hadj.ne ((gluingInr_injective φ) (h₁.trans h₂.symm))⟩

lemma glue_adj_def (u v : GluingVertex φ) :
    (glue φ).Adj u v ↔
      (∃ a₁ a₂ : V₁, gluingInl φ a₁ = u ∧ gluingInl φ a₂ = v ∧ A.Adj a₁ a₂) ∨
      (∃ b₁ b₂ : V₂, gluingInr φ b₁ = u ∧ gluingInr φ b₂ = v ∧ B.Adj b₁ b₂) := Iff.rfl

@[simp, grind =]
theorem glue_adj_inl_inl (a₁ a₂ : V₁) :
    (glue φ).Adj (gluingInl φ a₁) (gluingInl φ a₂) ↔ A.Adj a₁ a₂ := by
  refine ⟨?_, fun hadj ↦ Or.inl ⟨a₁, a₂, rfl, rfl, hadj⟩⟩
  rintro (⟨a₁', a₂', h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩)
  · rw [gluingInl_inj] at h₁ h₂; rwa [← h₁, ← h₂]
  · obtain ⟨ha₁, hb₁, hφ₁⟩ := (gluingInr_eq_gluingInl_iff φ).mp h₁
    obtain ⟨ha₂, hb₂, hφ₂⟩ := (gluingInr_eq_gluingInl_iff φ).mp h₂
    have hB : (B.induce S₂).Adj (φ ⟨a₁, ha₁⟩) (φ ⟨a₂, ha₂⟩) := by rw [hφ₁, hφ₂]; exact hadj
    exact φ.map_adj_iff.mp hB

@[simp, grind =]
theorem glue_adj_inr_inr (b₁ b₂ : V₂) :
    (glue φ).Adj (gluingInr φ b₁) (gluingInr φ b₂) ↔ B.Adj b₁ b₂ := by
  refine ⟨?_, fun hadj ↦ Or.inr ⟨b₁, b₂, rfl, rfl, hadj⟩⟩
  rintro (⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁', b₂', h₁, h₂, hadj⟩)
  · obtain ⟨ha₁, hb₁, hφ₁⟩ := (gluingInl_eq_gluingInr_iff φ).mp h₁
    obtain ⟨ha₂, hb₂, hφ₂⟩ := (gluingInl_eq_gluingInr_iff φ).mp h₂
    have hB : (B.induce S₂).Adj (φ ⟨a₁, ha₁⟩) (φ ⟨a₂, ha₂⟩) := φ.map_adj_iff.mpr hadj
    rw [hφ₁, hφ₂] at hB; exact hB
  · rw [gluingInr_inj] at h₁ h₂; rwa [← h₁, ← h₂]

theorem not_glue_adj_inl_inr {a : V₁} {b : V₂} (ha : a ∉ S₁) (hb : b ∉ S₂) :
    ¬ (glue φ).Adj (gluingInl φ a) (gluingInr φ b) := by
  rintro (⟨_, _, _, h₂, _⟩ | ⟨_, _, h₁, _, _⟩)
  · obtain ⟨_, hb', _⟩ := (gluingInl_eq_gluingInr_iff φ).mp h₂; exact hb hb'
  · obtain ⟨ha', _, _⟩ := (gluingInr_eq_gluingInl_iff φ).mp h₁; exact ha ha'

/-- The canonical induced graph embedding of `A` into `glue φ`. -/
def gluingInlEmb : A ↪g glue φ where
  toFun := gluingInl φ
  inj' := gluingInl_injective φ
  map_rel_iff' := glue_adj_inl_inl φ _ _

/-- The canonical induced graph embedding of `B` into `glue φ`. -/
def gluingInrEmb : B ↪g glue φ where
  toFun := gluingInr φ
  inj' := gluingInr_injective φ
  map_rel_iff' := glue_adj_inr_inr φ _ _

@[simp, grind =] lemma gluingInlEmb_apply (a : V₁) : gluingInlEmb φ a = gluingInl φ a := rfl

@[simp, grind =] lemma gluingInrEmb_apply (b : V₂) : gluingInrEmb φ b = gluingInr φ b := rfl

/-- Decomposition of the glued vertex type into `V₁` and the complement of `S₂` in `V₂`. -/
noncomputable def gluingVertexEquivSum : GluingVertex φ ≃ V₁ ⊕ {b : V₂ // b ∉ S₂} := by
  classical
  refine
    { toFun := Quotient.lift
        (fun x ↦ match x with
          | .inl a => .inl a
          | .inr b => if hb : b ∈ S₂ then .inl (φ.symm ⟨b, hb⟩).val else .inr ⟨b, hb⟩)
        (by
          rintro (a₁ | b₁) (a₂ | b₂) h
          · simp only [gluingSetoid_inl_inl] at h; rw [h]
          · obtain ⟨ha, hb, hφ⟩ := h
            simp only [hb, ↓reduceDIte, Sum.inl.injEq]
            exact (congrArg Subtype.val (by rw [← hφ, φ.symm_apply_apply] :
              φ.symm ⟨b₂, hb⟩ = ⟨a₁, ha⟩)).symm
          · obtain ⟨ha, hb, hφ⟩ := h
            simp only [hb, ↓reduceDIte, Sum.inl.injEq]
            exact congrArg Subtype.val (by rw [← hφ, φ.symm_apply_apply] :
              φ.symm ⟨b₁, hb⟩ = ⟨a₂, ha⟩)
          · simp only [gluingSetoid_inr_inr] at h; rw [h])
      invFun := fun
        | .inl a => gluingInl φ a
        | .inr ⟨b, _⟩ => gluingInr φ b
      left_inv := fun u ↦ Quotient.inductionOn u fun x ↦ by
        rcases x with a | b
        · rfl
        · by_cases hb : b ∈ S₂
          · simp only [Quotient.lift_mk, hb, ↓reduceDIte]
            exact (gluingInr_apply_eq_gluingInl φ ⟨b, hb⟩).symm
          · simp only [Quotient.lift_mk, hb, ↓reduceDIte]; rfl
      right_inv := by
        rintro (a | ⟨b, hb⟩)
        · rfl
        · simp only [gluingInr, Quotient.lift_mk, hb, ↓reduceDIte] }

@[simp, grind =] lemma gluingVertexEquivSum_inl (a : V₁) :
    gluingVertexEquivSum φ (gluingInl φ a) = .inl a := rfl

@[simp, grind =] lemma gluingVertexEquivSum_inr_of_mem {b : V₂} (hb : b ∈ S₂) :
    gluingVertexEquivSum φ (gluingInr φ b) = .inl (φ.symm ⟨b, hb⟩).val :=
  (Equiv.eq_symm_apply _).mp (gluingInr_apply_eq_gluingInl φ ⟨b, hb⟩)

@[simp, grind =] lemma gluingVertexEquivSum_inr_of_notMem {b : V₂} (hb : b ∉ S₂) :
    gluingVertexEquivSum φ (gluingInr φ b) = .inr ⟨b, hb⟩ :=
  (Equiv.eq_symm_apply _).mp rfl

@[simp, grind =] lemma gluingVertexEquivSum_symm_inl (a : V₁) :
    (gluingVertexEquivSum φ).symm (.inl a) = gluingInl φ a := rfl

@[simp, grind =] lemma gluingVertexEquivSum_symm_inr (b : {b : V₂ // b ∉ S₂}) :
    (gluingVertexEquivSum φ).symm (.inr b) = gluingInr φ b.val := rfl

/-- Finite vertex-count identity for induced-subgraph gluing:
`|V(A ∪_φ B)| + |S₁| = |V₁| + |V₂|`. -/
theorem card_gluingVertex_add [Fintype V₁] [Fintype V₂] [Fintype S₁] [Fintype (GluingVertex φ)] :
    Fintype.card (GluingVertex φ) + Fintype.card S₁ = Fintype.card V₁ + Fintype.card V₂ := by
  classical
  have hcardV : Fintype.card (GluingVertex φ) =
      Fintype.card V₁ + Fintype.card {b : V₂ // b ∉ S₂} := by
    rw [Fintype.card_congr (gluingVertexEquivSum φ), Fintype.card_sum]
  have hcardS : Fintype.card S₁ = Fintype.card S₂ := Fintype.card_congr φ.toEquiv
  have hcompl : Fintype.card S₂ + Fintype.card {b : V₂ // b ∉ S₂} = Fintype.card V₂ := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (· ∈ S₂))]
  omega

/-- `Nat.card` vertex-count identity for induced-subgraph gluing:
`|V(A ∪_φ B)| + |S₁| = |V₁| + |V₂|`. -/
theorem natCard_gluingVertex_add [Finite V₁] [Finite V₂] :
    Nat.card (GluingVertex φ) + Nat.card S₁ = Nat.card V₁ + Nat.card V₂ := by
  classical
  have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
  have : Fintype (GluingVertex φ) := Fintype.ofEquiv _ (gluingVertexEquivSum φ).symm
  simp only [Nat.card_eq_fintype_card]; exact card_gluingVertex_add φ

end GluingConstruction

/-! ### 2. Setwise Stabilizers and Conjugation in Automorphism Groups -/

section SetStabilizer

variable {W V V' : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The subgroup of automorphisms of `G` stabilizing a vertex subset `S` setwise (`α '' S = S`). -/
def setStabilizer (G : SimpleGraph V) (S : Set V) : Subgroup (G ≃g G) where
  carrier := {α : G ≃g G | α '' S = S}
  one_mem' := Set.image_id S
  mul_mem' {α β} hα hβ := by change (α ∘ β) '' S = S; rw [Set.image_comp, hβ, hα]
  inv_mem' {α} hα := by
    change α.symm '' S = S; conv_lhs => rw [← hα]
    rw [← Set.image_comp, show (⇑α.symm ∘ ⇑α) = id from funext α.symm_apply_apply, Set.image_id]

lemma setStabilizer_def (G : SimpleGraph V) (S : Set V) :
    (G.setStabilizer S : Set (G ≃g G)) = {α : G ≃g G | α '' S = S} := rfl

@[simp, grind =] lemma mem_setStabilizer_iff (G : SimpleGraph V) (S : Set V) {α : G ≃g G} :
    α ∈ G.setStabilizer S ↔ α '' S = S := Iff.rfl

lemma bijOn_of_mem_setStabilizer {S : Set V} {α : G ≃g G} (hα : α ∈ G.setStabilizer S) :
    Set.BijOn α S S :=
  ⟨fun _ hx ↦ hα ▸ Set.mem_image_of_mem α hx, α.injective.injOn, by rw [Set.SurjOn, hα]⟩

/-- Restriction homomorphism from the setwise stabilizer of `S` in `Aut(G)` to
`Aut(G.induce S)`. -/
def setStabilizerRestrict (G : SimpleGraph V) (S : Set V) :
    G.setStabilizer S →* (G.induce S ≃g G.induce S) where
  toFun α := α.val.induce (bijOn_of_mem_setStabilizer α.property)
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp, grind =] lemma setStabilizerRestrict_apply_val (G : SimpleGraph V) (S : Set V)
    (α : G.setStabilizer S) (x : S) : (G.setStabilizerRestrict S α x : V) = α.val x.val := rfl

/-- Conjugation by a graph isomorphism `γ : H ≃g G'` induces a group isomorphism
`(G' ≃g G') ≃* (H ≃g H)` sending `f` to `γ⁻¹ ∘ f ∘ γ`. -/
def isoConj (γ : H ≃g G') : (G' ≃g G') ≃* (H ≃g H) where
  toFun f := γ.trans (f.trans γ.symm)
  invFun g := γ.symm.trans (g.trans γ)
  left_inv f := by ext x; simp
  right_inv g := by ext w; simp
  map_mul' f₁ f₂ := by ext w; simp [RelIso.mul_apply]

lemma isoConj_def (γ : H ≃g G') (f : G' ≃g G') :
    isoConj γ f = γ.trans (f.trans γ.symm) := rfl

@[simp, grind =] lemma isoConj_apply (γ : H ≃g G') (f : G' ≃g G') (w : W) :
    isoConj γ f w = γ.symm (f (γ w)) := rfl

@[simp, grind =] lemma isoConj_symm_apply (γ : H ≃g G') (g : H ≃g H) (x : V') :
    (isoConj γ).symm g x = γ (g (γ.symm x)) := rfl

/-- The image of the setwise stabilizer `G.setStabilizer S` inside `Aut(H) = (H ≃g H)` obtained by
restricting to `G.induce S` and conjugating by `γ : H ≃g G.induce S`. -/
def stabilizerImage {S : Set V} (γ : H ≃g G.induce S) : Subgroup (H ≃g H) :=
  ((isoConj γ).toMonoidHom.comp (G.setStabilizerRestrict S)).range

lemma stabilizerImage_def {S : Set V} (γ : H ≃g G.induce S) :
    stabilizerImage γ = ((isoConj γ).toMonoidHom.comp (G.setStabilizerRestrict S)).range := rfl

theorem mem_stabilizerImage_iff {S : Set V} (γ : H ≃g G.induce S) {h : H ≃g H} :
    h ∈ stabilizerImage γ ↔
      ∃ α : G ≃g G, α '' S = S ∧ ∀ w : W, (γ (h w) : V) = α (γ w) := by
  refine ⟨fun ⟨⟨α, hα⟩, hEq⟩ ↦ ⟨α, hα, fun w ↦ by subst hEq; simp [isoConj_apply]⟩, ?_⟩
  rintro ⟨α, hα, hcomm⟩
  refine ⟨⟨α, hα⟩, RelIso.ext fun w ↦ γ.injective (Subtype.ext ?_)⟩
  simpa [isoConj_apply] using (hcomm w).symm

end SetStabilizer

/-! ### 3. Gluing Equivalence and Goldschmidt's Double-Coset Classification -/

section DoubleCosetClassification

variable {W V₁ V₂ : Type*} {H : SimpleGraph W} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
  {S₁ : Set V₁} {S₂ : Set V₂}

/-- The gluing isomorphism `A.induce S₁ ≃g B.induce S₂` determined by model identifications
`γ₁ : H ≃g A.induce S₁`, `γ₂ : H ≃g B.induce S₂`, and a twist `g : H ≃g H`, namely
`γ₂ ∘ g ∘ γ₁⁻¹`. -/
def gluingIso (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂) (g : H ≃g H) :
    A.induce S₁ ≃g B.induce S₂ :=
  γ₁.symm.trans (g.trans γ₂)

lemma gluingIso_def (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂) (g : H ≃g H) :
    gluingIso γ₁ γ₂ g = γ₁.symm.trans (g.trans γ₂) := rfl

@[simp, grind =] lemma gluingIso_apply (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂)
    (g : H ≃g H) (x : S₁) : gluingIso γ₁ γ₂ g x = γ₂ (g (γ₁.symm x)) := rfl

@[simp, grind =] lemma gluingIso_symm_apply (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂)
    (g : H ≃g H) (y : S₂) : (gluingIso γ₁ γ₂ g).symm y = γ₁ (g.symm (γ₂.symm y)) := rfl

/-- The simple graph obtained by gluing `A` and `B` along `gluingIso γ₁ γ₂ g`. -/
abbrev glueAlong (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂) (g : H ≃g H) :
    SimpleGraph (GluingVertex (gluingIso γ₁ γ₂ g)) :=
  glue (gluingIso γ₁ γ₂ g)

/-- Two twists `g₁, g₂ : H ≃g H` yield setwise-equivalent gluings if there is a graph isomorphism
`ψ : glueAlong γ₁ γ₂ g₁ ≃g glueAlong γ₁ γ₂ g₂` mapping the `A`-copy onto the `A`-copy and the
`B`-copy onto the `B`-copy. -/
def GluingEquiv (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂) (g₁ g₂ : H ≃g H) : Prop :=
  ∃ ψ : glueAlong γ₁ γ₂ g₁ ≃g glueAlong γ₁ γ₂ g₂,
    ψ '' Set.range (gluingInl (gluingIso γ₁ γ₂ g₁)) =
      Set.range (gluingInl (gluingIso γ₁ γ₂ g₂)) ∧
    ψ '' Set.range (gluingInr (gluingIso γ₁ γ₂ g₁)) =
      Set.range (gluingInr (gluingIso γ₁ γ₂ g₂))

lemma gluingEquiv_def (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂) (g₁ g₂ : H ≃g H) :
    GluingEquiv γ₁ γ₂ g₁ g₂ ↔
      ∃ ψ : glueAlong γ₁ γ₂ g₁ ≃g glueAlong γ₁ γ₂ g₂,
        ψ '' Set.range (gluingInl (gluingIso γ₁ γ₂ g₁)) =
          Set.range (gluingInl (gluingIso γ₁ γ₂ g₂)) ∧
        ψ '' Set.range (gluingInr (gluingIso γ₁ γ₂ g₁)) =
          Set.range (gluingInr (gluingIso γ₁ γ₂ g₂)) := Iff.rfl

lemma gluingEquiv_refl (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂) (g : H ≃g H) :
    GluingEquiv γ₁ γ₂ g g := ⟨Iso.refl, Set.image_id _, Set.image_id _⟩

lemma gluingEquiv_symm {γ₁ : H ≃g A.induce S₁} {γ₂ : H ≃g B.induce S₂} {g₁ g₂ : H ≃g H}
    (h : GluingEquiv γ₁ γ₂ g₁ g₂) : GluingEquiv γ₁ γ₂ g₂ g₁ := by
  rcases h with ⟨ψ, hL, hR⟩
  have hc : (⇑ψ.symm ∘ ⇑ψ) = id := funext ψ.symm_apply_apply
  exact ⟨ψ.symm, by rw [← hL, ← Set.image_comp, hc, Set.image_id],
    by rw [← hR, ← Set.image_comp, hc, Set.image_id]⟩

lemma gluingEquiv_trans {γ₁ : H ≃g A.induce S₁} {γ₂ : H ≃g B.induce S₂} {g₁ g₂ g₃ : H ≃g H}
    (h₁₂ : GluingEquiv γ₁ γ₂ g₁ g₂) (h₂₃ : GluingEquiv γ₁ γ₂ g₂ g₃) :
    GluingEquiv γ₁ γ₂ g₁ g₃ := by
  rcases h₁₂ with ⟨ψ₁, hL₁, hR₁⟩; rcases h₂₃ with ⟨ψ₂, hL₂, hR₂⟩
  exact ⟨ψ₁.trans ψ₂, by change (ψ₂ ∘ ψ₁) '' _ = _; rw [Set.image_comp, hL₁, hL₂],
    by change (ψ₂ ∘ ψ₁) '' _ = _; rw [Set.image_comp, hR₁, hR₂]⟩

/-- The setoid on `H ≃g H` defined by setwise-preserving gluing equivalence. -/
def gluingEquivSetoid (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂) : Setoid (H ≃g H) where
  r := GluingEquiv γ₁ γ₂
  iseqv := ⟨gluingEquiv_refl γ₁ γ₂, gluingEquiv_symm, gluingEquiv_trans⟩

@[simp] lemma gluingEquivSetoid_r (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂)
    (g₁ g₂ : H ≃g H) : (gluingEquivSetoid γ₁ γ₂).r g₁ g₂ ↔ GluingEquiv γ₁ γ₂ g₁ g₂ := Iff.rfl

section GlueCongr

variable {φ₁ φ₂ : A.induce S₁ ≃g B.induce S₂} (α : A.setStabilizer S₁) (β : B.setStabilizer S₂)
  (hcompat : ∀ x : S₁,
    φ₂ (A.setStabilizerRestrict S₁ α x) = B.setStabilizerRestrict S₂ β (φ₁ x))

/-- Compatible setwise-stabilizing automorphisms `α` of `A` and `β` of `B` induce a graph
isomorphism `glue φ₁ ≃g glue φ₂` preserving the `A`-copy and `B`-copy setwise. -/
def glueCongr : glue φ₁ ≃g glue φ₂ := by
  let liftMap : ∀ {ψ₁ ψ₂ : A.induce S₁ ≃g B.induce S₂}
      (α' : A.setStabilizer S₁) (β' : B.setStabilizer S₂),
      (∀ x : S₁, ψ₂ (A.setStabilizerRestrict S₁ α' x) = B.setStabilizerRestrict S₂ β' (ψ₁ x)) →
      GluingVertex ψ₁ → GluingVertex ψ₂ := fun {ψ₁ ψ₂} α' β' hc ↦
    Quotient.lift
      (fun x ↦ match x with
        | .inl a => gluingInl ψ₂ (α'.val a)
        | .inr b => gluingInr ψ₂ (β'.val b))
      (by
        rintro (a₁ | b₁) (a₂ | b₂) h
        · simp only [gluingSetoid_inl_inl] at h; rw [h]
        · obtain ⟨ha, hb, hψ⟩ := h; have hc' := hc ⟨a₁, ha⟩; rw [hψ] at hc'
          exact (gluingInl_eq_gluingInr_iff ψ₂).mpr
            ⟨(A.setStabilizerRestrict S₁ α' ⟨a₁, ha⟩).property,
              (B.setStabilizerRestrict S₂ β' ⟨b₂, hb⟩).property, hc'⟩
        · obtain ⟨ha, hb, hψ⟩ := h; have hc' := hc ⟨a₂, ha⟩; rw [hψ] at hc'
          exact (gluingInr_eq_gluingInl_iff ψ₂).mpr
            ⟨(A.setStabilizerRestrict S₁ α' ⟨a₂, ha⟩).property,
              (B.setStabilizerRestrict S₂ β' ⟨b₁, hb⟩).property, hc'⟩
        · simp only [gluingSetoid_inr_inr] at h; rw [h])
  have hcompatInv : ∀ x : S₁,
      φ₁ (A.setStabilizerRestrict S₁ α⁻¹ x) = B.setStabilizerRestrict S₂ β⁻¹ (φ₂ x) := fun x ↦ by
    have h1 := hcompat (A.setStabilizerRestrict S₁ α⁻¹ x)
    have hmulA : A.setStabilizerRestrict S₁ α (A.setStabilizerRestrict S₁ α⁻¹ x) = x := by
      rw [← RelIso.mul_apply, ← map_mul, mul_inv_cancel, map_one, RelIso.one_apply]
    have hmulB : B.setStabilizerRestrict S₂ β (B.setStabilizerRestrict S₂ β⁻¹ (φ₂ x)) = φ₂ x := by
      rw [← RelIso.mul_apply, ← map_mul, mul_inv_cancel, map_one, RelIso.one_apply]
    rw [hmulA] at h1
    exact (B.setStabilizerRestrict S₂ β).injective (h1.symm.trans hmulB.symm)
  have hleft : ∀ u, liftMap α⁻¹ β⁻¹ hcompatInv (liftMap α β hcompat u) = u := fun u ↦
    Quotient.inductionOn u fun x ↦ by
      rcases x with a | b
      · change gluingInl φ₁ (α.val.symm (α.val a)) = gluingInl φ₁ a; simp
      · change gluingInr φ₁ (β.val.symm (β.val b)) = gluingInr φ₁ b; simp
  have hright : ∀ u, liftMap α β hcompat (liftMap α⁻¹ β⁻¹ hcompatInv u) = u := fun u ↦
    Quotient.inductionOn u fun x ↦ by
      rcases x with a | b
      · change gluingInl φ₂ (α.val (α.val.symm a)) = gluingInl φ₂ a; simp
      · change gluingInr φ₂ (β.val (β.val.symm b)) = gluingInr φ₂ b; simp
  refine
    { toFun := liftMap α β hcompat
      invFun := liftMap α⁻¹ β⁻¹ hcompatInv
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {u v} ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ }
  · have hback : (glue φ₁).Adj (liftMap α⁻¹ β⁻¹ hcompatInv (liftMap α β hcompat u))
        (liftMap α⁻¹ β⁻¹ hcompatInv (liftMap α β hcompat v)) := by
      rcases h with ⟨a₁, a₂, h₁, h₂, hadj⟩ | ⟨b₁, b₂, h₁, h₂, hadj⟩
      · change gluingInl φ₂ a₁ = liftMap α β hcompat u at h₁
        change gluingInl φ₂ a₂ = liftMap α β hcompat v at h₂
        rw [← h₁, ← h₂]; exact (glue_adj_inl_inl φ₁ _ _).mpr (α.val.symm.map_adj_iff.mpr hadj)
      · change gluingInr φ₂ b₁ = liftMap α β hcompat u at h₁
        change gluingInr φ₂ b₂ = liftMap α β hcompat v at h₂
        rw [← h₁, ← h₂]; exact (glue_adj_inr_inr φ₁ _ _).mpr (β.val.symm.map_adj_iff.mpr hadj)
    rwa [hleft u, hleft v] at hback
  · rcases h with ⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩
    · exact (glue_adj_inl_inl φ₂ _ _).mpr (α.val.map_adj_iff.mpr hadj)
    · exact (glue_adj_inr_inr φ₂ _ _).mpr (β.val.map_adj_iff.mpr hadj)

@[simp, grind =] lemma glueCongr_inl (a : V₁) :
    glueCongr α β hcompat (gluingInl φ₁ a) = gluingInl φ₂ (α.val a) := rfl

@[simp, grind =] lemma glueCongr_inr (b : V₂) :
    glueCongr α β hcompat (gluingInr φ₁ b) = gluingInr φ₂ (β.val b) := rfl

lemma glueCongr_image_range_inl :
    glueCongr α β hcompat '' Set.range (gluingInl φ₁) = Set.range (gluingInl φ₂) := by
  ext u; refine ⟨?_, fun ⟨a, ha⟩ ↦ ⟨gluingInl φ₁ (α.val.symm a), ⟨α.val.symm a, rfl⟩, by simp [ha]⟩⟩
  rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨α.val a, rfl⟩

lemma glueCongr_image_range_inr :
    glueCongr α β hcompat '' Set.range (gluingInr φ₁) = Set.range (gluingInr φ₂) := by
  ext u; refine ⟨?_, fun ⟨b, hb⟩ ↦ ⟨gluingInr φ₁ (β.val.symm b), ⟨β.val.symm b, rfl⟩, by simp [hb]⟩⟩
  rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨β.val b, rfl⟩

end GlueCongr

private noncomputable def extractAutOfImageRange {U₁ U₂ V : Type*}
    {G : SimpleGraph V} {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂}
    (e₁ : G ↪g K₁) (e₂ : G ↪g K₂) (ψ : K₁ ≃g K₂)
    (himg : ψ '' Set.range e₁ = Set.range e₂) : G ≃g G := by
  have hbij : Set.BijOn ψ (Set.range e₁) (Set.range e₂) :=
    ⟨fun _ hx ↦ himg ▸ Set.mem_image_of_mem ψ hx, ψ.injective.injOn, by rw [Set.SurjOn, himg]⟩
  exact e₁.isoInduceRange.trans ((ψ.induce hbij).trans e₂.isoInduceRange.symm)

private lemma extractAutOfImageRange_spec {U₁ U₂ V : Type*}
    {G : SimpleGraph V} {K₁ : SimpleGraph U₁} {K₂ : SimpleGraph U₂}
    (e₁ : G ↪g K₁) (e₂ : G ↪g K₂) (ψ : K₁ ≃g K₂)
    (himg : ψ '' Set.range e₁ = Set.range e₂) (v : V) :
    e₂ (extractAutOfImageRange e₁ e₂ ψ himg v) = ψ (e₁ v) := by
  have hmem : ψ (e₁ v) ∈ Set.range e₂ := himg ▸ Set.mem_image_of_mem ψ ⟨v, rfl⟩
  exact congrArg Subtype.val (e₂.isoInduceRange.apply_symm_apply ⟨ψ (e₁ v), hmem⟩)

variable (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂)

/-- Characterization of setwise-preserving gluing equivalence in terms of setwise-stabilizing
automorphisms of `A` and `B`. -/
theorem gluingEquiv_iff_exists_setStabilizer (g₁ g₂ : H ≃g H) :
    GluingEquiv γ₁ γ₂ g₁ g₂ ↔
      ∃ (α : A.setStabilizer S₁) (β : B.setStabilizer S₂),
        g₂ * isoConj γ₁ (A.setStabilizerRestrict S₁ α) =
          isoConj γ₂ (B.setStabilizerRestrict S₂ β) * g₁ := by
  constructor
  · rintro ⟨ψ, hL, hR⟩
    let φ₁ := gluingIso γ₁ γ₂ g₁; let φ₂ := gluingIso γ₁ γ₂ g₂
    let α : A ≃g A := extractAutOfImageRange (gluingInlEmb φ₁) (gluingInlEmb φ₂) ψ hL
    let β : B ≃g B := extractAutOfImageRange (gluingInrEmb φ₁) (gluingInrEmb φ₂) ψ hR
    have hαspec : ∀ a, gluingInl φ₂ (α a) = ψ (gluingInl φ₁ a) :=
      extractAutOfImageRange_spec (gluingInlEmb φ₁) (gluingInlEmb φ₂) ψ hL
    have hβspec : ∀ b, gluingInr φ₂ (β b) = ψ (gluingInr φ₁ b) :=
      extractAutOfImageRange_spec (gluingInrEmb φ₁) (gluingInrEmb φ₂) ψ hR
    have hinter : ψ '' (Set.range (gluingInl φ₁) ∩ Set.range (gluingInr φ₁)) =
        Set.range (gluingInl φ₂) ∩ Set.range (gluingInr φ₂) := by
      rw [Set.image_inter ψ.injective, hL, hR]
    have hαmem : α ∈ A.setStabilizer S₁ := by
      rw [mem_setStabilizer_iff]
      refine Set.image_injective.mpr (gluingInl_injective φ₂) ?_
      rw [← Set.image_comp, show (gluingInl φ₂ ∘ α) = (ψ ∘ gluingInl φ₁) from funext hαspec,
        Set.image_comp, ← range_gluingInl_inter_range_gluingInr φ₁, hinter,
        range_gluingInl_inter_range_gluingInr φ₂]
    have hβmem : β ∈ B.setStabilizer S₂ := by
      rw [mem_setStabilizer_iff]
      refine Set.image_injective.mpr (gluingInr_injective φ₂) ?_
      rw [← Set.image_comp, show (gluingInr φ₂ ∘ β) = (ψ ∘ gluingInr φ₁) from funext hβspec,
        Set.image_comp, ← range_gluingInl_inter_range_gluingInr_right φ₁, hinter,
        range_gluingInl_inter_range_gluingInr_right φ₂]
    refine ⟨⟨α, hαmem⟩, ⟨β, hβmem⟩, RelIso.ext fun w ↦ ?_⟩
    have hgl₁ : gluingInl φ₁ (γ₁ w).val = gluingInr φ₁ (γ₂ (g₁ w)).val := by
      have h := gluingInl_apply_eq_gluingInr φ₁ (γ₁ w)
      simp only [φ₁, gluingIso_apply, RelIso.symm_apply_apply] at h; exact h
    obtain ⟨ha', hb', hφ₂⟩ := (gluingInl_eq_gluingInr_iff φ₂).mp
      ((hαspec _).trans ((congrArg ψ hgl₁).trans (hβspec _).symm))
    apply γ₂.injective
    have hsub₁ : (⟨α (γ₁ w).val, ha'⟩ : S₁) = A.setStabilizerRestrict S₁ ⟨α, hαmem⟩ (γ₁ w) :=
      Subtype.ext rfl
    have hsub₂ : (⟨β (γ₂ (g₁ w)).val, hb'⟩ : S₂) =
        B.setStabilizerRestrict S₂ ⟨β, hβmem⟩ (γ₂ (g₁ w)) := Subtype.ext rfl
    rw [hsub₁, hsub₂] at hφ₂
    simpa [φ₂, RelIso.mul_apply, isoConj_apply] using hφ₂
  · rintro ⟨α, β, heq⟩
    have hcompat : ∀ x : S₁,
        gluingIso γ₁ γ₂ g₂ (A.setStabilizerRestrict S₁ α x) =
          B.setStabilizerRestrict S₂ β (gluingIso γ₁ γ₂ g₁ x) := fun x ↦ by
      have hw := congrArg (fun f : H ≃g H ↦ γ₂ (f (γ₁.symm x))) heq
      simpa [RelIso.mul_apply, isoConj_apply, gluingIso_apply] using hw
    exact ⟨glueCongr α β hcompat,
      glueCongr_image_range_inl α β hcompat, glueCongr_image_range_inr α β hcompat⟩

/-- **Goldschmidt's Double-Coset Criterion**: two twists `g₁, g₂ : H ≃g H` define
setwise-equivalent gluings iff they lie in the same `(stabilizerImage γ₂, stabilizerImage γ₁)`
double coset in `H ≃g H`. -/
theorem gluingEquiv_iff_doubleCoset_mk_eq (g₁ g₂ : H ≃g H) :
    GluingEquiv γ₁ γ₂ g₁ g₂ ↔
      DoubleCoset.mk (stabilizerImage γ₂) (stabilizerImage γ₁) g₁ =
        DoubleCoset.mk (stabilizerImage γ₂) (stabilizerImage γ₁) g₂ := by
  rw [gluingEquiv_iff_exists_setStabilizer, DoubleCoset.eq]
  constructor
  · rintro ⟨α, β, heq⟩
    exact ⟨isoConj γ₂ (B.setStabilizerRestrict S₂ β), ⟨β, rfl⟩,
      (isoConj γ₁ (A.setStabilizerRestrict S₁ α))⁻¹, (stabilizerImage γ₁).inv_mem ⟨α, rfl⟩,
      eq_mul_inv_of_mul_eq heq⟩
  · rintro ⟨h₂, ⟨β, rfl⟩, h₁, hh₁, hg₂⟩
    obtain ⟨α, hα⟩ := (stabilizerImage γ₁).inv_mem hh₁
    refine ⟨α, β, ?_⟩
    have hα' : isoConj γ₁ (A.setStabilizerRestrict S₁ α) = h₁⁻¹ := hα
    rw [hα', hg₂, mul_assoc, mul_inv_cancel, mul_one]; rfl

/-- **Goldschmidt's Double-Coset Classification**: explicit bijection between setwise-preserving
gluing classes and double cosets `(stabilizerImage γ₂) \ (H ≃g H) / (stabilizerImage γ₁)`. -/
def gluingClassesEquivDoubleCoset :
    Quotient (gluingEquivSetoid γ₁ γ₂) ≃
      DoubleCoset.Quotient
        (stabilizerImage γ₂ : Set (H ≃g H)) (stabilizerImage γ₁ : Set (H ≃g H)) where
  toFun := Quotient.lift (DoubleCoset.mk (stabilizerImage γ₂) (stabilizerImage γ₁))
    fun _ _ h ↦ (gluingEquiv_iff_doubleCoset_mk_eq γ₁ γ₂ _ _).mp h
  invFun := Quotient.lift (Quotient.mk (gluingEquivSetoid γ₁ γ₂))
    fun g₁ g₂ h ↦ Quotient.sound ((gluingEquiv_iff_doubleCoset_mk_eq γ₁ γ₂ g₁ g₂).mpr
      (Quotient.sound h))
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

@[simp, grind =] lemma gluingClassesEquivDoubleCoset_mk (g : H ≃g H) :
    gluingClassesEquivDoubleCoset γ₁ γ₂ (Quotient.mk (gluingEquivSetoid γ₁ γ₂) g) =
      DoubleCoset.mk (stabilizerImage γ₂) (stabilizerImage γ₁) g := rfl

@[simp, grind =] lemma gluingClassesEquivDoubleCoset_symm_mk (g : H ≃g H) :
    (gluingClassesEquivDoubleCoset γ₁ γ₂).symm
        (DoubleCoset.mk (stabilizerImage γ₂) (stabilizerImage γ₁) g) =
      Quotient.mk (gluingEquivSetoid γ₁ γ₂) g := rfl

/-- Swapped double-coset classification bijection
`Quotient (gluingEquivSetoid γ₁ γ₂) ≃ (stabilizerImage γ₁) \ (H ≃g H) / (stabilizerImage γ₂)`,
obtained by composing `gluingClassesEquivDoubleCoset` with inversion `g ↦ g⁻¹`. -/
def gluingClassesEquivDoubleCosetSwap :
    Quotient (gluingEquivSetoid γ₁ γ₂) ≃
      DoubleCoset.Quotient
        (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H)) where
  toFun := Quotient.lift (fun g ↦ DoubleCoset.mk (stabilizerImage γ₁) (stabilizerImage γ₂) g⁻¹)
    fun g₁ g₂ h ↦ by
      have hmk := (gluingEquiv_iff_doubleCoset_mk_eq γ₁ γ₂ g₁ g₂).mp h
      rw [DoubleCoset.eq] at hmk ⊢; rcases hmk with ⟨h₂, hh₂, h₁, hh₁, rfl⟩
      exact ⟨h₁⁻¹, (stabilizerImage γ₁).inv_mem hh₁, h₂⁻¹, (stabilizerImage γ₂).inv_mem hh₂,
        by simp [mul_assoc]⟩
  invFun := Quotient.lift (fun g ↦ Quotient.mk (gluingEquivSetoid γ₁ γ₂) g⁻¹)
    fun g₁ g₂ h ↦ by
      apply Quotient.sound; change GluingEquiv γ₁ γ₂ g₁⁻¹ g₂⁻¹
      rw [gluingEquiv_iff_doubleCoset_mk_eq]
      have hmk : DoubleCoset.mk (stabilizerImage γ₁) (stabilizerImage γ₂) g₁ =
          DoubleCoset.mk (stabilizerImage γ₁) (stabilizerImage γ₂) g₂ := Quotient.sound h
      rw [DoubleCoset.eq] at hmk ⊢; rcases hmk with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
      exact ⟨h₂⁻¹, (stabilizerImage γ₂).inv_mem hh₂, h₁⁻¹, (stabilizerImage γ₁).inv_mem hh₁,
        by simp [mul_assoc]⟩
  left_inv q := Quotient.inductionOn q fun g ↦ by
    change Quotient.mk (gluingEquivSetoid γ₁ γ₂) g⁻¹⁻¹ = _; simp
  right_inv q := Quotient.inductionOn q fun g ↦ by
    change DoubleCoset.mk (stabilizerImage γ₁) (stabilizerImage γ₂) g⁻¹⁻¹ = _; simp

@[simp, grind =] lemma gluingClassesEquivDoubleCosetSwap_mk (g : H ≃g H) :
    gluingClassesEquivDoubleCosetSwap γ₁ γ₂ (Quotient.mk (gluingEquivSetoid γ₁ γ₂) g) =
      DoubleCoset.mk (stabilizerImage γ₁) (stabilizerImage γ₂) g⁻¹ := rfl

@[simp, grind =] lemma gluingClassesEquivDoubleCosetSwap_symm_mk (g : H ≃g H) :
    (gluingClassesEquivDoubleCosetSwap γ₁ γ₂).symm
        (DoubleCoset.mk (stabilizerImage γ₁) (stabilizerImage γ₂) g) =
      Quotient.mk (gluingEquivSetoid γ₁ γ₂) g⁻¹ := rfl

/-- Cardinality version of Goldschmidt's double-coset theorem (right-left order). -/
theorem card_gluingClasses_eq_card_doubleCoset
    [Fintype (Quotient (gluingEquivSetoid γ₁ γ₂))]
    [Fintype (DoubleCoset.Quotient
      (stabilizerImage γ₂ : Set (H ≃g H)) (stabilizerImage γ₁ : Set (H ≃g H)))] :
    Fintype.card (Quotient (gluingEquivSetoid γ₁ γ₂)) =
      Fintype.card (DoubleCoset.Quotient
        (stabilizerImage γ₂ : Set (H ≃g H)) (stabilizerImage γ₁ : Set (H ≃g H))) :=
  Fintype.card_congr (gluingClassesEquivDoubleCoset γ₁ γ₂)

/-- Cardinality version of Goldschmidt's double-coset theorem (left-right order). -/
theorem card_gluingClasses_eq_card_doubleCoset_swap
    [Fintype (Quotient (gluingEquivSetoid γ₁ γ₂))]
    [Fintype (DoubleCoset.Quotient
      (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H)))] :
    Fintype.card (Quotient (gluingEquivSetoid γ₁ γ₂)) =
      Fintype.card (DoubleCoset.Quotient
        (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H))) :=
  Fintype.card_congr (gluingClassesEquivDoubleCosetSwap γ₁ γ₂)

end DoubleCosetClassification

/-! ### 4. Specialization to `|Aut(H)| = 2` -/

section OrderTwo

variable {W V₁ V₂ : Type*} {H : SimpleGraph W} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
  {S₁ : Set V₁} {S₂ : Set V₂}

private lemma subgroup_eq_top_of_card_eq_two {G : Type*} [Group G] [Fintype G]
    (hG : Fintype.card G = 2) {K : Subgroup G} (hK : K ≠ ⊥) : K = ⊤ := by
  classical
  have hdvd : Fintype.card K ∣ 2 := by
    simpa [Nat.card_eq_fintype_card, hG] using Subgroup.card_subgroup_dvd_card K
  have hne1 : Fintype.card K ≠ 1 := fun h1 ↦ hK <| by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ K.one_mem⟩
    have : Subsingleton K := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 1)
  have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcardK : Fintype.card K = 2 := by
    have hle : Fintype.card K ≤ 2 := Nat.le_of_dvd (by decide) hdvd; omega
  ext x; simp only [Subgroup.mem_top, iff_true]
  have hbi : Function.Bijective (Subtype.val : K → G) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, by rw [hcardK, hG]⟩
  obtain ⟨⟨y, hy⟩, rfl⟩ := hbi.2 x; exact hy

private lemma subsingleton_doubleCoset_of_eq_top_or_eq_top {G : Type*} [Group G]
    {K₁ K₂ : Subgroup G} (h : K₁ = ⊤ ∨ K₂ = ⊤) :
    Subsingleton (DoubleCoset.Quotient (K₁ : Set G) K₂) := by
  refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ ↦ ?_⟩
  change DoubleCoset.mk K₁ K₂ g₁ = DoubleCoset.mk K₁ K₂ g₂; rw [DoubleCoset.eq]
  rcases h with rfl | rfl
  · exact ⟨g₂ * g₁⁻¹, Subgroup.mem_top _, 1, K₂.one_mem, by simp⟩
  · exact ⟨1, K₁.one_mem, g₁⁻¹ * g₂, Subgroup.mem_top _, by simp⟩

private noncomputable def doubleCosetEquivOfBotBot {G : Type*} [Group G]
    {K₁ K₂ : Subgroup G} (h₁ : K₁ = ⊥) (h₂ : K₂ = ⊥) :
    G ≃ DoubleCoset.Quotient (K₁ : Set G) K₂ := by
  refine Equiv.ofBijective (DoubleCoset.mk K₁ K₂) ⟨fun g₁ g₂ h ↦ ?_, Quotient.mk''_surjective⟩
  rw [DoubleCoset.eq] at h; rcases h with ⟨k₁, hk₁, k₂, hk₂, hg⟩
  subst h₁; subst h₂; rw [Subgroup.mem_bot] at hk₁ hk₂; simp [hk₁, hk₂] at hg; exact hg.symm

variable (γ₁ : H ≃g A.induce S₁) (γ₂ : H ≃g B.induce S₂) [Fintype (H ≃g H)]

/-- When `|Aut(H)| = 2` and at least one stabilizer image is nontrivial, there is a unique
double coset in `(stabilizerImage γ₁) \ Aut(H) / (stabilizerImage γ₂)`. -/
theorem card_doubleCoset_eq_one_of_card_aut_eq_two
    [Fintype (DoubleCoset.Quotient
      (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H)))]
    (hH : Fintype.card (H ≃g H) = 2)
    (hne : stabilizerImage γ₁ ≠ ⊥ ∨ stabilizerImage γ₂ ≠ ⊥) :
    Fintype.card (DoubleCoset.Quotient
      (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H))) = 1 := by
  have := subsingleton_doubleCoset_of_eq_top_or_eq_top
    (hne.imp (subgroup_eq_top_of_card_eq_two hH) (subgroup_eq_top_of_card_eq_two hH))
  have : Unique (DoubleCoset.Quotient
      (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H))) :=
    _root_.uniqueOfSubsingleton (DoubleCoset.mk (stabilizerImage γ₁) (stabilizerImage γ₂) 1)
  exact Fintype.card_unique

/-- When `|Aut(H)| = 2` and both stabilizer images are trivial, there are exactly `2`
double cosets in `(stabilizerImage γ₁) \ Aut(H) / (stabilizerImage γ₂)`. -/
theorem card_doubleCoset_eq_two_of_card_aut_eq_two
    [Fintype (DoubleCoset.Quotient
      (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H)))]
    (hH : Fintype.card (H ≃g H) = 2)
    (hbot : stabilizerImage γ₁ = ⊥ ∧ stabilizerImage γ₂ = ⊥) :
    Fintype.card (DoubleCoset.Quotient
      (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H))) = 2 := by
  rw [← Fintype.card_congr (doubleCosetEquivOfBotBot hbot.1 hbot.2), hH]

/-- When `|Aut(H)| = 2` and at least one stabilizer image is nontrivial, there is a unique
setwise-preserving gluing class. -/
theorem card_gluingClasses_eq_one_of_card_aut_eq_two
    [Fintype (Quotient (gluingEquivSetoid γ₁ γ₂))]
    (hH : Fintype.card (H ≃g H) = 2)
    (hne : stabilizerImage γ₁ ≠ ⊥ ∨ stabilizerImage γ₂ ≠ ⊥) :
    Fintype.card (Quotient (gluingEquivSetoid γ₁ γ₂)) = 1 := by
  let _ : Fintype (DoubleCoset.Quotient
      (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H))) :=
    Fintype.ofEquiv _ (gluingClassesEquivDoubleCosetSwap γ₁ γ₂)
  rw [card_gluingClasses_eq_card_doubleCoset_swap γ₁ γ₂]
  exact card_doubleCoset_eq_one_of_card_aut_eq_two γ₁ γ₂ hH hne

/-- When `|Aut(H)| = 2` and both stabilizer images are trivial, there are exactly `2`
setwise-preserving gluing classes. -/
theorem card_gluingClasses_eq_two_of_card_aut_eq_two
    [Fintype (Quotient (gluingEquivSetoid γ₁ γ₂))]
    (hH : Fintype.card (H ≃g H) = 2)
    (hbot : stabilizerImage γ₁ = ⊥ ∧ stabilizerImage γ₂ = ⊥) :
    Fintype.card (Quotient (gluingEquivSetoid γ₁ γ₂)) = 2 := by
  let _ : Fintype (DoubleCoset.Quotient
      (stabilizerImage γ₁ : Set (H ≃g H)) (stabilizerImage γ₂ : Set (H ≃g H))) :=
    Fintype.ofEquiv _ (gluingClassesEquivDoubleCosetSwap γ₁ γ₂)
  rw [card_gluingClasses_eq_card_doubleCoset_swap γ₁ γ₂]
  exact card_doubleCoset_eq_two_of_card_aut_eq_two γ₁ γ₂ hH hbot

/-- `Nat.card` version of `card_gluingClasses_eq_one_of_card_aut_eq_two`. -/
theorem natCard_gluingClasses_eq_one_of_card_aut_eq_two (hH : Fintype.card (H ≃g H) = 2)
    (hne : stabilizerImage γ₁ ≠ ⊥ ∨ stabilizerImage γ₂ ≠ ⊥) :
    Nat.card (Quotient (gluingEquivSetoid γ₁ γ₂)) = 1 := by
  classical
  rw [Nat.card_eq_fintype_card]; exact card_gluingClasses_eq_one_of_card_aut_eq_two γ₁ γ₂ hH hne

/-- `Nat.card` version of `card_gluingClasses_eq_two_of_card_aut_eq_two`. -/
theorem natCard_gluingClasses_eq_two_of_card_aut_eq_two (hH : Fintype.card (H ≃g H) = 2)
    (hbot : stabilizerImage γ₁ = ⊥ ∧ stabilizerImage γ₂ = ⊥) :
    Nat.card (Quotient (gluingEquivSetoid γ₁ γ₂)) = 2 := by
  classical
  rw [Nat.card_eq_fintype_card]; exact card_gluingClasses_eq_two_of_card_aut_eq_two γ₁ γ₂ hH hbot

end OrderTwo

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The nontrivial swap automorphism of the complete graph `K₂` on `Fin 2`. -/
def k2SwapIso : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) :=
  Iso.completeGraph (Equiv.swap (0 : Fin 2) 1)

@[simp, grind =] lemma k2SwapIso_apply (i : Fin 2) : k2SwapIso i = Equiv.swap (0 : Fin 2) 1 i := rfl

lemma k2SwapIso_ne_one :
    k2SwapIso ≠ (1 : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) := fun h ↦ by
  have h0 := congrArg (fun f : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2)) ↦ f 0) h
  simp at h0

private def autCompleteFinTwoEquivPerm :
    ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) ≃ Equiv.Perm (Fin 2) where
  toFun f := f.toEquiv
  invFun := Iso.completeGraph
  left_inv f := by ext x; rfl
  right_inv σ := by ext x; rfl

/-- The automorphism group of `K₂` on `Fin 2` has cardinality `2`. -/
theorem natCard_aut_completeGraph_fin_two :
    Nat.card ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) = 2 := by
  rw [Nat.card_congr autCompleteFinTwoEquivPerm, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]
  decide

/-- Induced-subgraph identification of `K₂` with the edge `{0, 1}` in `K₃` on `Fin 3`. -/
def triangleHandleIso :
    (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 3)).induce ({0, 1} : Set (Fin 3)) where
  toFun | 0 => ⟨0, by simp⟩ | 1 => ⟨1, by simp⟩
  invFun x := if x.val = 0 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> rfl
  map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> simp

/-- Witness 1 (symmetric side): the edge `{0, 1}` in `K₃` can be flipped by an automorphism of
`K₃`, so `stabilizerImage triangleHandleIso ≠ ⊥`. -/
theorem stabilizerImage_triangleHandleIso_ne_bot : stabilizerImage triangleHandleIso ≠ ⊥ := by
  intro hbot
  have hmem : k2SwapIso ∈ stabilizerImage triangleHandleIso := by
    rw [mem_stabilizerImage_iff]
    refine ⟨Iso.completeGraph (Equiv.swap (0 : Fin 3) 1), ?_, fun w ↦ by fin_cases w <;> rfl⟩
    ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact Or.inr (by simp [Iso.completeGraph])
      · exact Or.inl (by simp [Iso.completeGraph])
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inr rfl, by simp [Iso.completeGraph]⟩
      · exact ⟨0, Or.inl rfl, by simp [Iso.completeGraph]⟩
  rw [hbot, Subgroup.mem_bot] at hmem; exact k2SwapIso_ne_one hmem

/-- Positive witness for `GluingEquiv`: the identity and swap gluings of two copies of `K₃` along
an edge are setwise-equivalent. -/
theorem triangle_gluingEquiv_one_k2Swap :
    GluingEquiv triangleHandleIso triangleHandleIso 1 k2SwapIso := by
  let _ : Fintype ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) :=
    Fintype.ofEquiv _ autCompleteFinTwoEquivPerm.symm
  have hcard : Fintype.card ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_aut_completeGraph_fin_two
  have htop : stabilizerImage triangleHandleIso = ⊤ :=
    subgroup_eq_top_of_card_eq_two hcard stabilizerImage_triangleHandleIso_ne_bot
  rw [gluingEquiv_iff_doubleCoset_mk_eq, DoubleCoset.eq]
  exact ⟨k2SwapIso, htop ▸ Subgroup.mem_top _, 1, Subgroup.one_mem _, by simp⟩

/-- Witness 1: gluing two copies of `K₃` along `K₂` yields a unique gluing class (`1` class). -/
theorem natCard_gluingClasses_triangle_eq_one :
    Nat.card (Quotient (gluingEquivSetoid triangleHandleIso triangleHandleIso)) = 1 := by
  let _ : Fintype ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) :=
    Fintype.ofEquiv _ autCompleteFinTwoEquivPerm.symm
  have hcard : Fintype.card ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_aut_completeGraph_fin_two
  exact natCard_gluingClasses_eq_one_of_card_aut_eq_two triangleHandleIso triangleHandleIso
    hcard (Or.inl stabilizerImage_triangleHandleIso_ne_bot)

/-- Gluing two copies of `K₃` along an edge produces a `4`-vertex graph. -/
theorem natCard_gluingVertex_triangle_eq_four :
    Nat.card (GluingVertex (gluingIso triangleHandleIso triangleHandleIso 1)) = 4 := by
  have h := natCard_gluingVertex_add (gluingIso triangleHandleIso triangleHandleIso 1)
  have hS : Nat.card ({0, 1} : Set (Fin 3)) = 2 := by
    rw [Nat.card_congr triangleHandleIso.toEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h3 : Nat.card (Fin 3) = 3 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- The `3`-vertex path graph `0 - 1 - 2` on `Fin 3`, whose edge `{0, 1}` has endpoints of distinct
degrees `1` and `2`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩

@[simp, grind =] lemma pathThreeGraph_adj (u v : Fin 3) :
    pathThreeGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := Iff.rfl

/-- Induced-subgraph identification of `K₂` with the asymmetric edge `{0, 1}` of
`pathThreeGraph`. -/
def pathThreeHandleIso :
    (⊤ : SimpleGraph (Fin 2)) ≃g pathThreeGraph.induce ({0, 1} : Set (Fin 3)) where
  toFun | 0 => ⟨0, by simp⟩ | 1 => ⟨1, by simp⟩
  invFun x := if x.val = 0 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨x, hx⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> rfl
  map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> simp

/-- Witness 2 (asymmetric side): no automorphism of `pathThreeGraph` swaps `0` and `1` (which have
degrees `1` and `2`), so `stabilizerImage pathThreeHandleIso = ⊥`. -/
theorem stabilizerImage_pathThreeHandleIso_eq_bot : stabilizerImage pathThreeHandleIso = ⊥ := by
  ext h; rw [mem_stabilizerImage_iff, Subgroup.mem_bot]
  refine ⟨?_, fun h1 ↦ h1 ▸ ⟨Iso.refl, Set.image_id _, fun _ ↦ rfl⟩⟩
  rintro ⟨α, hα, hcomm⟩
  have hne_zero : ∀ v : Fin 3, pathThreeGraph.Adj 0 v → v = 1 := fun v hv ↦ by
    simp only [pathThreeGraph_adj] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · rfl
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
    · exact absurd h' (by decide)
  have hα1_ne_zero : α 1 ≠ 0 := fun hzero ↦ by
    have hadj0 : pathThreeGraph.Adj (α 1) (α 0) := α.map_adj_iff.mpr (by simp)
    have hadj2 : pathThreeGraph.Adj (α 1) (α 2) := α.map_adj_iff.mpr (by simp)
    rw [hzero] at hadj0 hadj2
    exact absurd (α.injective ((hne_zero _ hadj0).trans (hne_zero _ hadj2).symm)) (by decide)
  have hα1 : α 1 = 1 := by
    have hm : α 1 ∈ ({0, 1} : Set (Fin 3)) := hα ▸ Set.mem_image_of_mem α (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; exact hm.resolve_left hα1_ne_zero
  have hα0 : α 0 = 0 := by
    have hm : α 0 ∈ ({0, 1} : Set (Fin 3)) := hα ▸ Set.mem_image_of_mem α (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    exact hm.resolve_right fun h1 ↦ absurd (α.injective (h1.trans hα1.symm)) (by decide)
  refine RelIso.ext fun w ↦ ?_
  fin_cases w
  · have hc0 := hcomm 0; change (pathThreeHandleIso (h 0)).val = α 0 at hc0; rw [hα0] at hc0
    exact pathThreeHandleIso.injective (Subtype.ext hc0)
  · have hc1 := hcomm 1; change (pathThreeHandleIso (h 1)).val = α 1 at hc1; rw [hα1] at hc1
    exact pathThreeHandleIso.injective (Subtype.ext hc1)

/-- Negative witness for `GluingEquiv`: the identity gluing (`K_{1,3}`) and swap gluing (`P_4`) of
two copies of `pathThreeGraph` along `{0, 1}` are not setwise-equivalent. -/
theorem not_pathThree_gluingEquiv_one_k2Swap :
    ¬ GluingEquiv pathThreeHandleIso pathThreeHandleIso 1 k2SwapIso := by
  rw [gluingEquiv_iff_doubleCoset_mk_eq, DoubleCoset.eq, stabilizerImage_pathThreeHandleIso_eq_bot]
  rintro ⟨h₂, hh₂, h₁, hh₁, heq⟩
  rw [Subgroup.mem_bot] at hh₁ hh₂; simp only [hh₁, hh₂, mul_one] at heq
  exact k2SwapIso_ne_one heq

/-- Witness 2: gluing two copies of `pathThreeGraph` along `{0, 1}` yields `2` distinct gluing
classes. -/
theorem natCard_gluingClasses_pathThree_eq_two :
    Nat.card (Quotient (gluingEquivSetoid pathThreeHandleIso pathThreeHandleIso)) = 2 := by
  let _ : Fintype ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) :=
    Fintype.ofEquiv _ autCompleteFinTwoEquivPerm.symm
  have hcard : Fintype.card ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) = 2 := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_aut_completeGraph_fin_two
  exact natCard_gluingClasses_eq_two_of_card_aut_eq_two pathThreeHandleIso pathThreeHandleIso
    hcard ⟨stabilizerImage_pathThreeHandleIso_eq_bot, stabilizerImage_pathThreeHandleIso_eq_bot⟩

end Witnesses

end SimpleGraph
