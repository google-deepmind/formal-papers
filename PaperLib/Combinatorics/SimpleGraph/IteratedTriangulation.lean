module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Iterated Triangulations of $K_3$ and Balanced Opposite-Edge $3$-Colorings

This module constructs the sequence of **iterated triangulations**
`SimpleGraph.iteratedTriangulation` starting from `K_3` at level `0` (`Fin 3`) and recursively
inserting a new degree-`3` vertex inside each existing triangular face.

At each level `n`, `SimpleGraph.iteratedTriangulationOppositeColor n` defines a `Fin 3`-valued
edge coloring by assigning `-(a + b)` to `{a, b}` at level `0` and assigning to each new star
edge `{.inr f, .inl (faceVerts n f c)}` the missing color
`iteratedTriangulationFaceMissingColor n f c` of the opposite boundary edge
`{faceVerts n f (c + 1), faceVerts n f (c + 2)}`.

## Main declarations

- `SimpleGraph.IteratedTriangulationFace`, `SimpleGraph.IteratedTriangulationVertex`:
  recursive face and vertex types at level `n`, with `Fintype`, `DecidableEq`, and `Nonempty`
  instances and cardinality identities.
- `SimpleGraph.iteratedTriangulationFaceVerts`,
  `SimpleGraph.iteratedTriangulationFaceVerts_injective`:
  the three boundary vertices of each face at level `n`.
- `SimpleGraph.iteratedTriangulation`, `SimpleGraph.Embedding.iteratedTriangulationSucc`,
  `SimpleGraph.iteratedTriangulationZeroIso`, `SimpleGraph.iteratedTriangulationOneIso`,
  `SimpleGraph.iteratedTriangulation_faceVerts_adj`: the iterated triangulation graph, canonical
  level inclusion, base isomorphisms with `K_3` and `K_4`, and triangle boundary adjacency.
- `SimpleGraph.iteratedTriangulationOppositeColor`,
  `SimpleGraph.iteratedTriangulationFaceMissingColor`,
  `SimpleGraph.iteratedTriangulationFaceMissingColor_bijective`: the opposite-edge `3`-coloring and
  rainbow face-boundary invariant.
- `SimpleGraph.iteratedTriangulationColorCount`,
  `SimpleGraph.iteratedTriangulationFaceTypeCount`: incident color multiplicities and face
  missing-color multiplicities, with exact recurrences at `.inl v` and `.inr f`.
- `SimpleGraph.iteratedTriangulation_colorCount_parity_invariant`,
  `SimpleGraph.one_le_iteratedTriangulationColorCount`,
  `SimpleGraph.iteratedTriangulationColorCount_le_add_one`,
  `SimpleGraph.sum_iteratedTriangulationColorCount`,
  `SimpleGraph.iteratedTriangulationColorCount_le_degree_add_two_div_three`,
  `SimpleGraph.degree_div_three_le_iteratedTriangulationColorCount`: the two-phase parity invariant
  showing that for every `n ≥ 1` and every vertex `v`, all three colors appear at `v` and their
  multiplicities differ by at most `1`.

## References

* MacKenzie Carr, Eun-Kyung Cho, Nicholas Crawford, Vesna Iršič, Leilani Pai, et al., *On the
  interval coloring impropriety of graphs*, arXiv:2312.14881 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Vertices, faces, and face boundary maps -/

section VerticesAndFaces

/-- The type of triangular faces of the `n`-th iterated triangulation of `K_3`: a single face
`Unit` at level `0`, and `3` sub-faces `IteratedTriangulationFace n × Fin 3` at level `n + 1`. -/
abbrev IteratedTriangulationFace (n : ℕ) : Type :=
  Nat.rec Unit (fun _ IH ↦ IH × Fin 3) n

instance instFintypeIteratedTriangulationFace : ∀ n : ℕ, Fintype (IteratedTriangulationFace n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
      let _ := instFintypeIteratedTriangulationFace n
      inferInstanceAs (Fintype (IteratedTriangulationFace n × Fin 3))

instance instDecidableEqIteratedTriangulationFace :
    ∀ n : ℕ, DecidableEq (IteratedTriangulationFace n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
      let _ := instDecidableEqIteratedTriangulationFace n
      inferInstanceAs (DecidableEq (IteratedTriangulationFace n × Fin 3))

instance instNonemptyIteratedTriangulationFace :
    ∀ n : ℕ, Nonempty (IteratedTriangulationFace n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n + 1 =>
      let _ := instNonemptyIteratedTriangulationFace n
      inferInstanceAs (Nonempty (IteratedTriangulationFace n × Fin 3))

/-- The number of triangular faces at level `n` is `3 ^ n`. -/
@[simp]
theorem card_iteratedTriangulationFace (n : ℕ) :
    Fintype.card (IteratedTriangulationFace n) = 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
      change Fintype.card (IteratedTriangulationFace n × Fin 3) = 3 ^ (n + 1)
      rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ]

/-- The vertex type of the `n`-th iterated triangulation of `K_3`: `Fin 3` at level `0`, and
`IteratedTriangulationVertex n ⊕ IteratedTriangulationFace n` at level `n + 1`. -/
abbrev IteratedTriangulationVertex (n : ℕ) : Type :=
  Nat.rec (Fin 3) (fun k IH ↦ IH ⊕ IteratedTriangulationFace k) n

instance instFintypeIteratedTriangulationVertex :
    ∀ n : ℕ, Fintype (IteratedTriangulationVertex n)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | n + 1 =>
      let _ := instFintypeIteratedTriangulationVertex n
      inferInstanceAs (Fintype (IteratedTriangulationVertex n ⊕ IteratedTriangulationFace n))

instance instDecidableEqIteratedTriangulationVertex :
    ∀ n : ℕ, DecidableEq (IteratedTriangulationVertex n)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | n + 1 =>
      let _ := instDecidableEqIteratedTriangulationVertex n
      inferInstanceAs (DecidableEq (IteratedTriangulationVertex n ⊕ IteratedTriangulationFace n))

instance instNonemptyIteratedTriangulationVertex :
    ∀ n : ℕ, Nonempty (IteratedTriangulationVertex n)
  | 0 => inferInstanceAs (Nonempty (Fin 3))
  | n + 1 =>
      let _ := instNonemptyIteratedTriangulationVertex n
      inferInstanceAs (Nonempty (IteratedTriangulationVertex n ⊕ IteratedTriangulationFace n))

/-- Level `0` has `3` vertices. -/
theorem card_iteratedTriangulationVertex_zero :
    Fintype.card (IteratedTriangulationVertex 0) = 3 := by
  decide

/-- Passing from level `n` to level `n + 1` adds `3 ^ n` vertices. -/
theorem card_iteratedTriangulationVertex_succ (n : ℕ) :
    Fintype.card (IteratedTriangulationVertex (n + 1)) =
      Fintype.card (IteratedTriangulationVertex n) + 3 ^ n := by
  change Fintype.card (IteratedTriangulationVertex n ⊕ IteratedTriangulationFace n) =
    Fintype.card (IteratedTriangulationVertex n) + 3 ^ n
  rw [Fintype.card_sum, card_iteratedTriangulationFace]

/-- Exact vertex count identity `2 * |V_n| = 3 ^ n + 5`. -/
theorem two_mul_card_iteratedTriangulationVertex (n : ℕ) :
    2 * Fintype.card (IteratedTriangulationVertex n) = 3 ^ n + 5 := by
  induction n with
  | zero =>
      rw [card_iteratedTriangulationVertex_zero]
      decide
  | succ n ih =>
      rw [card_iteratedTriangulationVertex_succ, mul_add, ih, pow_succ]
      omega

/-- The three vertices of face `f` at level `n`, indexed by `Fin 3`. Sub-face `(f, j)` at
level `n + 1` replaces the `j`-th vertex of `f` by the newly inserted vertex `Sum.inr f`. -/
def iteratedTriangulationFaceVerts :
    ∀ n : ℕ, IteratedTriangulationFace n → Fin 3 → IteratedTriangulationVertex n
  | 0, _, c => c
  | n + 1, (f, j), c =>
      if c = j then Sum.inr f else Sum.inl (iteratedTriangulationFaceVerts n f c)

/-- Definitional evaluation of `iteratedTriangulationFaceVerts` at level `0`. -/
theorem iteratedTriangulationFaceVerts_zero_def :
    iteratedTriangulationFaceVerts 0 =
      fun (_ : Unit) (c : Fin 3) ↦ (c : IteratedTriangulationVertex 0) := by
  rfl

/-- Evaluation of `iteratedTriangulationFaceVerts` at level `0`. -/
@[simp]
theorem iteratedTriangulationFaceVerts_zero (f : IteratedTriangulationFace 0) (c : Fin 3) :
    iteratedTriangulationFaceVerts 0 f c = c := by
  rfl

/-- Definitional evaluation of `iteratedTriangulationFaceVerts` at level `n + 1`. -/
theorem iteratedTriangulationFaceVerts_succ_def (n : ℕ) :
    iteratedTriangulationFaceVerts (n + 1) =
      fun (f, j) c ↦
        if c = j then Sum.inr f else Sum.inl (iteratedTriangulationFaceVerts n f c) := by
  rfl

/-- Evaluation of `iteratedTriangulationFaceVerts` at level `n + 1`. -/
@[simp]
theorem iteratedTriangulationFaceVerts_succ (n : ℕ) (f : IteratedTriangulationFace n)
    (j c : Fin 3) :
    iteratedTriangulationFaceVerts (n + 1) (f, j) c =
      if c = j then Sum.inr f else Sum.inl (iteratedTriangulationFaceVerts n f c) := by
  rfl

/-- At index `j`, sub-face `(f, j)` picks up the newly inserted interior vertex `Sum.inr f`. -/
theorem iteratedTriangulationFaceVerts_succ_self (n : ℕ) (f : IteratedTriangulationFace n)
    (j : Fin 3) :
    iteratedTriangulationFaceVerts (n + 1) (f, j) j = Sum.inr f := by
  simp

/-- At index `c ≠ j`, sub-face `(f, j)` inherits the vertex `Sum.inl (faceVerts n f c)`. -/
theorem iteratedTriangulationFaceVerts_succ_of_ne {n : ℕ} {f : IteratedTriangulationFace n}
    {j c : Fin 3} (hcj : c ≠ j) :
    iteratedTriangulationFaceVerts (n + 1) (f, j) c =
      Sum.inl (iteratedTriangulationFaceVerts n f c) := by
  simp [hcj]

/-- Every face of `iteratedTriangulation n` has three pairwise distinct vertices. -/
theorem iteratedTriangulationFaceVerts_injective (n : ℕ) (f : IteratedTriangulationFace n) :
    Function.Injective (iteratedTriangulationFaceVerts n f) := by
  induction n with
  | zero =>
      intro c₁ c₂ h
      simpa using h
  | succ n ih =>
      rcases f with ⟨f, j⟩
      intro c₁ c₂ h
      by_cases h₁ : c₁ = j <;> by_cases h₂ : c₂ = j
      · exact h₁.trans h₂.symm
      · simp [h₁, h₂] at h
      · simp [h₁, h₂] at h
      · simp only [iteratedTriangulationFaceVerts_succ, h₁, ↓reduceIte, h₂, Sum.inl.injEq] at h
        exact ih f h

private def faceIndex (n : ℕ) (f : IteratedTriangulationFace n)
    (v : IteratedTriangulationVertex n) : Fin 3 :=
  if iteratedTriangulationFaceVerts n f 0 = v then 0
  else if iteratedTriangulationFaceVerts n f 1 = v then 1
  else 2

private theorem faceIndex_faceVerts (n : ℕ) (f : IteratedTriangulationFace n) (c : Fin 3) :
    faceIndex n f (iteratedTriangulationFaceVerts n f c) = c := by
  have hinj := iteratedTriangulationFaceVerts_injective n f
  fin_cases c
  · simp [faceIndex]
  · have h01 : iteratedTriangulationFaceVerts n f 0 ≠ iteratedTriangulationFaceVerts n f 1 :=
      hinj.ne (by decide)
    simp [faceIndex, h01]
  · have h02 : iteratedTriangulationFaceVerts n f 0 ≠ iteratedTriangulationFaceVerts n f 2 :=
      hinj.ne (by decide)
    have h12 : iteratedTriangulationFaceVerts n f 1 ≠ iteratedTriangulationFaceVerts n f 2 :=
      hinj.ne (by decide)
    simp [faceIndex, h02, h12]

private theorem faceVerts_faceIndex {n : ℕ} {f : IteratedTriangulationFace n}
    {v : IteratedTriangulationVertex n}
    (hv : ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v) :
    iteratedTriangulationFaceVerts n f (faceIndex n f v) = v := by
  rcases hv with ⟨c, rfl⟩
  rw [faceIndex_faceVerts]

end VerticesAndFaces

/-! ### 2. The iterated triangulation graph -/

section Graph

/-- The `n`-th iterated triangulation `Tr(n)` starting from `K_3`, obtained at each step by
inserting a vertex `Sum.inr f` inside every face `f` and joining it to the three vertices of `f`. -/
def iteratedTriangulation : ∀ n : ℕ, SimpleGraph (IteratedTriangulationVertex n)
  | 0 => ⊤
  | n + 1 =>
      { Adj := fun u v ↦ match u, v with
          | .inl u', .inl v' => (iteratedTriangulation n).Adj u' v'
          | .inl u', .inr f => ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = u'
          | .inr f, .inl v' => ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v'
          | .inr _, .inr _ => False
        symm := ⟨by
          rintro (u | f) (v | g) h
          · exact h.symm
          · exact h
          · exact h
          · exact h⟩
        loopless := ⟨by
          rintro (u | f) h
          · exact (iteratedTriangulation n).loopless.irrefl u h
          · exact h⟩ }

/-- Definitional equation for `iteratedTriangulation 0`. -/
theorem iteratedTriangulation_zero_def :
    iteratedTriangulation 0 = (⊤ : SimpleGraph (IteratedTriangulationVertex 0)) := by
  rfl

/-- Definitional expansion of adjacency in `iteratedTriangulation (n + 1)`. -/
theorem iteratedTriangulation_succ_adj_def (n : ℕ) :
    (iteratedTriangulation (n + 1)).Adj = fun u v ↦ match u, v with
      | .inl u', .inl v' => (iteratedTriangulation n).Adj u' v'
      | .inl u', .inr f => ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = u'
      | .inr f, .inl v' => ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v'
      | .inr _, .inr _ => False := by
  rfl

/-- Adjacency at level `0` coincides with distinctness in `Fin 3`. -/
@[simp, grind =]
theorem iteratedTriangulation_zero_adj (u v : IteratedTriangulationVertex 0) :
    (iteratedTriangulation 0).Adj u v ↔ u ≠ v := by
  exact Iff.rfl

/-- Adjacency between two old vertices at level `n + 1` agrees with level `n`. -/
@[simp, grind =]
theorem iteratedTriangulation_succ_adj_inl_inl {n : ℕ}
    (u v : IteratedTriangulationVertex n) :
    (iteratedTriangulation (n + 1)).Adj (.inl u) (.inl v) ↔
      (iteratedTriangulation n).Adj u v := by
  exact Iff.rfl

/-- An old vertex `.inl u` is adjacent to a new face vertex `.inr f` iff `u` belongs to `f`. -/
@[simp, grind =]
theorem iteratedTriangulation_succ_adj_inl_inr {n : ℕ}
    (u : IteratedTriangulationVertex n) (f : IteratedTriangulationFace n) :
    (iteratedTriangulation (n + 1)).Adj (.inl u) (.inr f) ↔
      ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = u := by
  exact Iff.rfl

/-- A new face vertex `.inr f` is adjacent to an old vertex `.inl v` iff `v` belongs to `f`. -/
@[simp, grind =]
theorem iteratedTriangulation_succ_adj_inr_inl {n : ℕ}
    (f : IteratedTriangulationFace n) (v : IteratedTriangulationVertex n) :
    (iteratedTriangulation (n + 1)).Adj (.inr f) (.inl v) ↔
      ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v := by
  exact Iff.rfl

/-- No two new face vertices are adjacent at level `n + 1`. -/
@[simp]
theorem iteratedTriangulation_succ_adj_inr_inr {n : ℕ} (f g : IteratedTriangulationFace n) :
    ¬ (iteratedTriangulation (n + 1)).Adj (.inr f) (.inr g) := by
  exact id

instance instDecidableRelIteratedTriangulationAdj :
    ∀ n : ℕ, DecidableRel (iteratedTriangulation n).Adj
  | 0 => fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
  | n + 1 => fun u v ↦ by
      let _ := instDecidableRelIteratedTriangulationAdj n
      rcases u with u' | f <;> rcases v with v' | g
      · exact inferInstanceAs (Decidable ((iteratedTriangulation n).Adj u' v'))
      · exact inferInstanceAs
          (Decidable (∃ c : Fin 3, iteratedTriangulationFaceVerts n g c = u'))
      · exact inferInstanceAs
          (Decidable (∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v'))
      · exact isFalse (iteratedTriangulation_succ_adj_inr_inr f g)

/-- Every face boundary is a triangle (`K_3`) in `iteratedTriangulation n`. -/
theorem iteratedTriangulation_faceVerts_adj (n : ℕ) (f : IteratedTriangulationFace n)
    {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    (iteratedTriangulation n).Adj
      (iteratedTriangulationFaceVerts n f c₁) (iteratedTriangulationFaceVerts n f c₂) := by
  induction n with
  | zero => exact hne
  | succ n ih =>
      rcases f with ⟨f, j⟩
      by_cases h₁ : c₁ = j <;> by_cases h₂ : c₂ = j
      · exact absurd (h₁.trans h₂.symm) hne
      · subst h₁
        simp only [iteratedTriangulationFaceVerts_succ_self,
          iteratedTriangulationFaceVerts_succ_of_ne h₂,
          iteratedTriangulation_succ_adj_inr_inl]
        exact ⟨c₂, rfl⟩
      · subst h₂
        simp only [iteratedTriangulationFaceVerts_succ_of_ne h₁,
          iteratedTriangulationFaceVerts_succ_self,
          iteratedTriangulation_succ_adj_inl_inr]
        exact ⟨c₁, rfl⟩
      · simp only [iteratedTriangulationFaceVerts_succ_of_ne h₁,
          iteratedTriangulationFaceVerts_succ_of_ne h₂,
          iteratedTriangulation_succ_adj_inl_inl]
        exact ih f

/-- The canonical induced embedding of `iteratedTriangulation n` into
`iteratedTriangulation (n + 1)` sending `v` to `Sum.inl v`. -/
def Embedding.iteratedTriangulationSucc (n : ℕ) :
    iteratedTriangulation n ↪g iteratedTriangulation (n + 1) where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Evaluation of `Embedding.iteratedTriangulationSucc`. -/
theorem Embedding.iteratedTriangulationSucc_apply (n : ℕ) (v : IteratedTriangulationVertex n) :
    Embedding.iteratedTriangulationSucc n v = Sum.inl v := by
  rfl

/-- The underlying vertex embedding of `Embedding.iteratedTriangulationSucc` is `Sum.inl`. -/
theorem Embedding.iteratedTriangulationSucc_toEmbedding (n : ℕ) :
    (Embedding.iteratedTriangulationSucc n).toEmbedding = ⟨Sum.inl, Sum.inl_injective⟩ := by
  rfl

/-- Level `0` of the iterated triangulation is isomorphic to `K_3`. -/
def iteratedTriangulationZeroIso :
    iteratedTriangulation 0 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.refl (Fin 3)
  map_rel_iff' := Iff.rfl

/-- Evaluation of `iteratedTriangulationZeroIso`. -/
theorem iteratedTriangulationZeroIso_apply (v : IteratedTriangulationVertex 0) :
    iteratedTriangulationZeroIso v = v := by
  rfl

/-- Evaluation of `iteratedTriangulationZeroIso.symm`. -/
theorem iteratedTriangulationZeroIso_symm_apply (v : Fin 3) :
    iteratedTriangulationZeroIso.symm v = v := by
  rfl

/-- Level `1` of the iterated triangulation is isomorphic to `K_4`. -/
def iteratedTriangulationOneIso :
    iteratedTriangulation 1 ≃g (⊤ : SimpleGraph (Fin 4)) where
  toFun
    | .inl i => i.castSucc
    | .inr () => 3
  invFun k := if h : k.val < 3 then .inl ⟨k.val, h⟩ else .inr ()
  left_inv := by
    rintro (i | ⟨⟩)
    · simp
    · simp
  right_inv := by
    intro k
    fin_cases k <;> rfl
  map_rel_iff' := by
    rintro (a | ⟨⟩) (b | ⟨⟩)
    · have hadj : (iteratedTriangulation 1).Adj (.inl a) (.inl b) ↔ a ≠ b := by rfl
      rw [hadj]
      simp [Fin.ext_iff]
    · have hadj : (iteratedTriangulation 1).Adj (.inl a) (.inr ()) ↔
          ∃ c : Fin 3, iteratedTriangulationFaceVerts 0 () c = a := by rfl
      rw [hadj]
      have ha : a.castSucc ≠ 3 := Fin.ne_of_lt a.isLt
      exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ ha⟩
    · have hadj : (iteratedTriangulation 1).Adj (.inr ()) (.inl b) ↔
          ∃ c : Fin 3, iteratedTriangulationFaceVerts 0 () c = b := by rfl
      rw [hadj]
      have hb : (3 : Fin 4) ≠ b.castSucc := (Fin.ne_of_lt b.isLt).symm
      exact ⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ hb⟩
    · simp

/-- Evaluation of `iteratedTriangulationOneIso` on `.inl i`. -/
theorem iteratedTriangulationOneIso_apply_inl (i : Fin 3) :
    iteratedTriangulationOneIso (.inl i) = i.castSucc := by
  rfl

/-- Evaluation of `iteratedTriangulationOneIso` on `.inr ()`. -/
theorem iteratedTriangulationOneIso_apply_inr :
    iteratedTriangulationOneIso (.inr ()) = 3 := by
  rfl

end Graph

/-! ### 3. Opposite-edge 3-coloring and rainbow face invariant -/

section OppositeColoring

private theorem fin_three_add_one_ne_add_two (c : Fin 3) : c + 1 ≠ c + 2 := by
  fin_cases c <;> decide

private theorem fin_three_neg_add_neg_add (c j : Fin 3) : -(-(c + j) + j) = c := by
  fin_cases c <;> fin_cases j <;> decide

private theorem fin_three_neg_add_left_neg_add (c d : Fin 3) : -(c + -(c + d)) = d := by
  fin_cases c <;> fin_cases d <;> decide

private theorem fin_three_neg_add_self (j : Fin 3) : -(j + j) = j := by
  fin_cases j <;> decide

private theorem fin_three_neg_add_eq_self_iff (c j : Fin 3) : -(c + j) = c ↔ c = j := by
  fin_cases c <;> fin_cases j <;> decide

private theorem fin_three_edge_cases (c₁ c₂ : Fin 3) (hne : c₁ ≠ c₂) :
    (c₁ = -(c₁ + c₂) + 1 ∧ c₂ = -(c₁ + c₂) + 2) ∨
      (c₁ = -(c₁ + c₂) + 2 ∧ c₂ = -(c₁ + c₂) + 1) := by
  fin_cases c₁ <;> fin_cases c₂ <;> revert hne <;> decide

private def oppositeColorFunZero (a b : Fin 3) : Fin 3 :=
  -(a + b)

private def oppositeColorFun :
    ∀ n : ℕ, ∀ x y : IteratedTriangulationVertex n,
      (iteratedTriangulation n).Adj x y → Fin 3
  | 0, a, b, _ => oppositeColorFunZero a b
  | n + 1, .inl u, .inl v, h =>
      oppositeColorFun n u v ((iteratedTriangulation_succ_adj_inl_inl u v).mp h)
  | n + 1, .inl u, .inr f, _ =>
      let c := faceIndex n f u
      oppositeColorFun n
        (iteratedTriangulationFaceVerts n f (c + 1))
        (iteratedTriangulationFaceVerts n f (c + 2))
        (iteratedTriangulation_faceVerts_adj n f (fin_three_add_one_ne_add_two c))
  | n + 1, .inr f, .inl v, _ =>
      let c := faceIndex n f v
      oppositeColorFun n
        (iteratedTriangulationFaceVerts n f (c + 1))
        (iteratedTriangulationFaceVerts n f (c + 2))
        (iteratedTriangulation_faceVerts_adj n f (fin_three_add_one_ne_add_two c))
  | _ + 1, .inr f, .inr g, h =>
      False.elim (iteratedTriangulation_succ_adj_inr_inr f g h)

private theorem oppositeColorFun_congr {n : ℕ} {x₁ x₂ y₁ y₂ : IteratedTriangulationVertex n}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (h₁ : (iteratedTriangulation n).Adj x₁ y₁)
    (h₂ : (iteratedTriangulation n).Adj x₂ y₂) :
    oppositeColorFun n x₁ y₁ h₁ = oppositeColorFun n x₂ y₂ h₂ := by
  subst hx hy
  rfl

private theorem oppositeColorFun_symm (n : ℕ) (x y : IteratedTriangulationVertex n)
    (h : (iteratedTriangulation n).Adj x y) :
    oppositeColorFun n y x h.symm = oppositeColorFun n x y h := by
  induction n with
  | zero =>
      dsimp only [oppositeColorFun, oppositeColorFunZero]
      rw [add_comm]
  | succ n ih =>
      rcases x with u | f <;> rcases y with v | g
      · exact ih u v ((iteratedTriangulation_succ_adj_inl_inl u v).mp h)
      · rfl
      · rfl
      · exact False.elim (iteratedTriangulation_succ_adj_inr_inr f g h)

/-- The canonical opposite-edge `3`-coloring of `iteratedTriangulation n`. At level `0`, `{a, b}`
is colored `-(a + b)`; at level `n + 1`, old edges retain their color and each new edge
`{.inr f, .inl (faceVerts n f c)}` receives the color of the opposite edge
`{faceVerts n f (c + 1), faceVerts n f (c + 2)}`. -/
def iteratedTriangulationOppositeColor (n : ℕ) :
    (iteratedTriangulation n).EdgeLabeling (Fin 3) :=
  EdgeLabeling.mk (oppositeColorFun n) (oppositeColorFun_symm n)

/-- Definitional equation for `iteratedTriangulationOppositeColor` at level `0`. -/
theorem iteratedTriangulationOppositeColor_zero_def :
    iteratedTriangulationOppositeColor 0 =
      EdgeLabeling.mk (fun (a b : Fin 3) _ ↦ -(a + b))
        (fun a b _ ↦ by rw [add_comm]) := by
  refine EdgeLabeling.ext_get fun a b h ↦ ?_
  rfl

/-- Evaluation of `iteratedTriangulationOppositeColor 0` on an edge `{a, b}`. -/
theorem iteratedTriangulationOppositeColor_zero_get (a b : Fin 3)
    (h : (iteratedTriangulation 0).Adj a b) :
    (iteratedTriangulationOppositeColor 0).get a b h = -(a + b) := by
  rfl

/-- Inheritance of `iteratedTriangulationOppositeColor` on old edges `.inl u ~ .inl v`. -/
theorem iteratedTriangulationOppositeColor_succ_get_inl_inl {n : ℕ}
    (u v : IteratedTriangulationVertex n)
    (h : (iteratedTriangulation (n + 1)).Adj (.inl u) (.inl v)) :
    (iteratedTriangulationOppositeColor (n + 1)).get (.inl u) (.inl v) h =
      (iteratedTriangulationOppositeColor n).get u v
        ((iteratedTriangulation_succ_adj_inl_inl u v).mp h) := by
  rfl

/-- Pulling back `iteratedTriangulationOppositeColor (n + 1)` along `iteratedTriangulationSucc n`
recovers `iteratedTriangulationOppositeColor n`. -/
theorem iteratedTriangulationOppositeColor_pullback_succ (n : ℕ) :
    (iteratedTriangulationOppositeColor (n + 1)).pullback
        (Embedding.iteratedTriangulationSucc n).toHom =
      iteratedTriangulationOppositeColor n := by
  refine EdgeLabeling.ext_get fun u v h ↦ ?_
  rw [EdgeLabeling.get_pullback]
  exact iteratedTriangulationOppositeColor_succ_get_inl_inl u v _

/-- The missing color at vertex `c` of face `f` in `iteratedTriangulation n`, defined as the
color of the opposite boundary edge `{faceVerts n f (c + 1), faceVerts n f (c + 2)}`. -/
def iteratedTriangulationFaceMissingColor (n : ℕ) (f : IteratedTriangulationFace n)
    (c : Fin 3) : Fin 3 :=
  (iteratedTriangulationOppositeColor n).get
    (iteratedTriangulationFaceVerts n f (c + 1))
    (iteratedTriangulationFaceVerts n f (c + 2))
    (iteratedTriangulation_faceVerts_adj n f (fin_three_add_one_ne_add_two c))

/-- Definitional expansion of `iteratedTriangulationFaceMissingColor`. -/
theorem iteratedTriangulationFaceMissingColor_def (n : ℕ) (f : IteratedTriangulationFace n)
    (c : Fin 3) :
    iteratedTriangulationFaceMissingColor n f c =
      (iteratedTriangulationOppositeColor n).get
        (iteratedTriangulationFaceVerts n f (c + 1))
        (iteratedTriangulationFaceVerts n f (c + 2))
        (iteratedTriangulation_faceVerts_adj n f (by fin_cases c <;> decide)) := by
  rfl

/-- At level `0`, the missing color at vertex `c` is `c`. -/
@[simp]
theorem iteratedTriangulationFaceMissingColor_zero (f : IteratedTriangulationFace 0)
    (c : Fin 3) :
    iteratedTriangulationFaceMissingColor 0 f c = c := by
  rcases f with ⟨⟩
  rw [iteratedTriangulationFaceMissingColor_def]
  simp only [iteratedTriangulationFaceVerts_zero, iteratedTriangulationOppositeColor_zero_get]
  fin_cases c <;> decide

/-- Color of the new star edge `{.inr f, .inl (faceVerts n f c)}` at level `n + 1`. -/
theorem iteratedTriangulationOppositeColor_succ_get_inr_faceVerts {n : ℕ}
    (f : IteratedTriangulationFace n) (c : Fin 3)
    (h : (iteratedTriangulation (n + 1)).Adj (.inr f)
      (.inl (iteratedTriangulationFaceVerts n f c))) :
    (iteratedTriangulationOppositeColor (n + 1)).get
        (.inr f) (.inl (iteratedTriangulationFaceVerts n f c)) h =
      iteratedTriangulationFaceMissingColor n f c := by
  change oppositeColorFun (n + 1) (.inr f) (.inl (iteratedTriangulationFaceVerts n f c)) h =
    iteratedTriangulationFaceMissingColor n f c
  dsimp only [oppositeColorFun]
  exact oppositeColorFun_congr
    (congrArg (fun d ↦ iteratedTriangulationFaceVerts n f (d + 1)) (faceIndex_faceVerts n f c))
    (congrArg (fun d ↦ iteratedTriangulationFaceVerts n f (d + 2)) (faceIndex_faceVerts n f c))
    _ _

/-- Color of the new star edge `{.inl (faceVerts n f c), .inr f}` at level `n + 1`. -/
theorem iteratedTriangulationOppositeColor_succ_get_faceVerts_inr {n : ℕ}
    (f : IteratedTriangulationFace n) (c : Fin 3)
    (h : (iteratedTriangulation (n + 1)).Adj
      (.inl (iteratedTriangulationFaceVerts n f c)) (.inr f)) :
    (iteratedTriangulationOppositeColor (n + 1)).get
        (.inl (iteratedTriangulationFaceVerts n f c)) (.inr f) h =
      iteratedTriangulationFaceMissingColor n f c := by
  rw [EdgeLabeling.get_comm]
  exact iteratedTriangulationOppositeColor_succ_get_inr_faceVerts f c h.symm

private theorem get_congr {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K)
    {x₁ x₂ y₁ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂) (h₁ : G.Adj x₁ y₁) (h₂ : G.Adj x₂ y₂) :
    C.get x₁ y₁ h₁ = C.get x₂ y₂ h₂ := by
  subst hx hy
  rfl

/-- Recurrence for `iteratedTriangulationFaceMissingColor` on sub-face `(f, j)` at level
`n + 1`: `c ↦ iteratedTriangulationFaceMissingColor (n + 1) (f, j) c` composes
`iteratedTriangulationFaceMissingColor n f` with the involution `c ↦ -(c + j)`. -/
@[simp]
theorem iteratedTriangulationFaceMissingColor_succ (n : ℕ) (f : IteratedTriangulationFace n)
    (j c : Fin 3) :
    iteratedTriangulationFaceMissingColor (n + 1) (f, j) c =
      iteratedTriangulationFaceMissingColor n f (-(c + j)) := by
  rw [iteratedTriangulationFaceMissingColor_def]
  fin_cases c <;> fin_cases j
  · refine (get_congr (iteratedTriangulationOppositeColor (n + 1)) ?_ ?_ _
      ((iteratedTriangulation_succ_adj_inl_inl _ _).mpr
        (iteratedTriangulation_faceVerts_adj n f (by decide : (1 : Fin 3) ≠ 2)))).trans ?_
    · rfl
    · rfl
    · rw [iteratedTriangulationOppositeColor_succ_get_inl_inl]; rfl
  · refine (get_congr (iteratedTriangulationOppositeColor (n + 1)) ?_ ?_ _
      ((iteratedTriangulation_succ_adj_inr_inl f _).mpr ⟨2, rfl⟩)).trans ?_
    · simp
    · simp
    · rw [iteratedTriangulationOppositeColor_succ_get_inr_faceVerts]; rfl
  · refine (get_congr (iteratedTriangulationOppositeColor (n + 1)) ?_ ?_ _
      ((iteratedTriangulation_succ_adj_inl_inr _ f).mpr ⟨1, rfl⟩)).trans ?_
    · simp
    · simp
    · rw [iteratedTriangulationOppositeColor_succ_get_faceVerts_inr]; rfl
  · refine (get_congr (iteratedTriangulationOppositeColor (n + 1)) ?_ ?_ _
      ((iteratedTriangulation_succ_adj_inl_inr _ f).mpr ⟨2, rfl⟩)).trans ?_
    · simp
    · simp
    · rw [iteratedTriangulationOppositeColor_succ_get_faceVerts_inr]; rfl
  · refine (get_congr (iteratedTriangulationOppositeColor (n + 1)) ?_ ?_ _
      ((iteratedTriangulation_succ_adj_inl_inl _ _).mpr
        (iteratedTriangulation_faceVerts_adj n f (by decide : (2 : Fin 3) ≠ 0)))).trans ?_
    · simp
    · simp
    · rw [iteratedTriangulationOppositeColor_succ_get_inl_inl]; rfl
  · refine (get_congr (iteratedTriangulationOppositeColor (n + 1)) ?_ ?_ _
      ((iteratedTriangulation_succ_adj_inr_inl f _).mpr ⟨0, rfl⟩)).trans ?_
    · simp
    · simp
    · rw [iteratedTriangulationOppositeColor_succ_get_inr_faceVerts]; rfl
  · refine (get_congr (iteratedTriangulationOppositeColor (n + 1)) ?_ ?_ _
      ((iteratedTriangulation_succ_adj_inr_inl f _).mpr ⟨1, rfl⟩)).trans ?_
    · simp
    · simp
    · rw [iteratedTriangulationOppositeColor_succ_get_inr_faceVerts]; rfl
  · refine (get_congr (iteratedTriangulationOppositeColor (n + 1)) ?_ ?_ _
      ((iteratedTriangulation_succ_adj_inl_inr _ f).mpr ⟨0, rfl⟩)).trans ?_
    · simp
    · simp
    · rw [iteratedTriangulationOppositeColor_succ_get_faceVerts_inr]; rfl
  · refine (get_congr (iteratedTriangulationOppositeColor (n + 1)) ?_ ?_ _
      ((iteratedTriangulation_succ_adj_inl_inl _ _).mpr
        (iteratedTriangulation_faceVerts_adj n f (by decide : (0 : Fin 3) ≠ 1)))).trans ?_
    · simp
    · simp
    · rw [iteratedTriangulationOppositeColor_succ_get_inl_inl]; rfl

/-- For every level `n` and face `f`, `c ↦ iteratedTriangulationFaceMissingColor n f c` is a
bijection `Fin 3 → Fin 3`, i.e., all three boundary edges of `f` receive all three distinct
colors of `Fin 3`. -/
theorem iteratedTriangulationFaceMissingColor_bijective (n : ℕ)
    (f : IteratedTriangulationFace n) :
    Function.Bijective (iteratedTriangulationFaceMissingColor n f) := by
  induction n with
  | zero =>
      refine ⟨fun c₁ c₂ h ↦ ?_, fun i ↦ ⟨i, by simp⟩⟩
      simpa using h
  | succ n ih =>
      rcases f with ⟨f, j⟩
      have hswap : Function.Bijective (fun c : Fin 3 ↦ -(c + j)) :=
        ⟨fun c₁ c₂ h ↦ by
          have := congrArg (fun x ↦ -(x + j)) h
          simpa [fin_three_neg_add_neg_add] using this,
         fun d ↦ ⟨-(d + j), fin_three_neg_add_neg_add d j⟩⟩
      have heq : iteratedTriangulationFaceMissingColor (n + 1) (f, j) =
          (iteratedTriangulationFaceMissingColor n f) ∘ (fun c : Fin 3 ↦ -(c + j)) := by
        funext c
        exact iteratedTriangulationFaceMissingColor_succ n f j c
      rw [heq]
      exact (ih f).comp hswap

/-- Injectivity of `iteratedTriangulationFaceMissingColor n f`. -/
theorem iteratedTriangulationFaceMissingColor_injective (n : ℕ)
    (f : IteratedTriangulationFace n) :
    Function.Injective (iteratedTriangulationFaceMissingColor n f) :=
  (iteratedTriangulationFaceMissingColor_bijective n f).injective

/-- Surjectivity of `iteratedTriangulationFaceMissingColor n f`. -/
theorem iteratedTriangulationFaceMissingColor_surjective (n : ℕ)
    (f : IteratedTriangulationFace n) :
    Function.Surjective (iteratedTriangulationFaceMissingColor n f) :=
  (iteratedTriangulationFaceMissingColor_bijective n f).surjective

/-- Any boundary edge `{faceVerts n f c₁, faceVerts n f c₂}` (`c₁ ≠ c₂`) receives color
`iteratedTriangulationFaceMissingColor n f (-(c₁ + c₂))`. -/
theorem iteratedTriangulationOppositeColor_get_faceVerts {n : ℕ}
    (f : IteratedTriangulationFace n) {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    (iteratedTriangulationOppositeColor n).get
        (iteratedTriangulationFaceVerts n f c₁)
        (iteratedTriangulationFaceVerts n f c₂)
        (iteratedTriangulation_faceVerts_adj n f hne) =
      iteratedTriangulationFaceMissingColor n f (-(c₁ + c₂)) := by
  fin_cases c₁ <;> fin_cases c₂
  · exact absurd rfl hne
  · rfl
  · rw [EdgeLabeling.get_comm]; rfl
  · rw [EdgeLabeling.get_comm]; rfl
  · exact absurd rfl hne
  · rfl
  · rfl
  · rw [EdgeLabeling.get_comm]; rfl
  · exact absurd rfl hne

/-- Every face boundary is rainbow: distinct edges on the boundary of `f` get distinct colors. -/
theorem iteratedTriangulationOppositeColor_face_distinct {n : ℕ}
    (f : IteratedTriangulationFace n) {c₁ c₂ c₃ c₄ : Fin 3}
    (h₁₂ : c₁ ≠ c₂) (h₃₄ : c₃ ≠ c₄) (hneg : -(c₁ + c₂) ≠ -(c₃ + c₄)) :
    (iteratedTriangulationOppositeColor n).get
        (iteratedTriangulationFaceVerts n f c₁)
        (iteratedTriangulationFaceVerts n f c₂)
        (iteratedTriangulation_faceVerts_adj n f h₁₂) ≠
      (iteratedTriangulationOppositeColor n).get
        (iteratedTriangulationFaceVerts n f c₃)
        (iteratedTriangulationFaceVerts n f c₄)
        (iteratedTriangulation_faceVerts_adj n f h₃₄) := by
  rw [iteratedTriangulationOppositeColor_get_faceVerts f h₁₂,
    iteratedTriangulationOppositeColor_get_faceVerts f h₃₄]
  exact (iteratedTriangulationFaceMissingColor_injective n f).ne hneg

end OppositeColoring

/-! ### 4. Color multiplicities, face-type counts, and exact recurrences -/

section CountsAndRecurrences

private theorem labelGraph_adj_iff_get {V K : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling K} {k : K} {x y : V} :
    (C.labelGraph k).Adj x y ↔ ∃ h : G.Adj x y, C.get x y h = k := by
  simp_rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.get_eq]

private theorem fin_three_eq_neg_add_of_neg_add_eq {a b c : Fin 3} (h : -(a + b) = c) :
    b = -(a + c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> revert h <;> decide

/-- The number of edges of color `i : Fin 3` incident to vertex `v` in
`iteratedTriangulation n`. -/
def iteratedTriangulationColorCount (n : ℕ) (v : IteratedTriangulationVertex n) (i : Fin 3) :
    ℕ :=
  ((iteratedTriangulationOppositeColor n).labelGraph i).degree v

/-- Definitional expansion of `iteratedTriangulationColorCount`. -/
theorem iteratedTriangulationColorCount_def (n : ℕ) (v : IteratedTriangulationVertex n)
    (i : Fin 3) :
    iteratedTriangulationColorCount n v i =
      ((iteratedTriangulationOppositeColor n).labelGraph i).degree v := by
  rfl

/-- Characterization of `iteratedTriangulationColorCount` as the cardinality of incident
neighbors connected by an edge of color `i`. -/
theorem iteratedTriangulationColorCount_eq_card (n : ℕ) (v : IteratedTriangulationVertex n)
    (i : Fin 3) :
    iteratedTriangulationColorCount n v i =
      Fintype.card {w : IteratedTriangulationVertex n //
        ((iteratedTriangulationOppositeColor n).labelGraph i).Adj v w} := by
  rw [iteratedTriangulationColorCount_def, ← SimpleGraph.card_neighborSet_eq_degree]
  rfl

/-- The number of faces `f` containing `v` whose two edges incident to `v` avoid color `i`
(equivalently, whose opposite edge has color `i`). -/
def iteratedTriangulationFaceTypeCount (n : ℕ) (v : IteratedTriangulationVertex n) (i : Fin 3) :
    ℕ :=
  (Finset.univ.filter fun f : IteratedTriangulationFace n ↦
    ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v ∧
      iteratedTriangulationFaceMissingColor n f c = i).card

/-- Definitional expansion of `iteratedTriangulationFaceTypeCount`. -/
theorem iteratedTriangulationFaceTypeCount_def (n : ℕ) (v : IteratedTriangulationVertex n)
    (i : Fin 3) :
    iteratedTriangulationFaceTypeCount n v i =
      (Finset.univ.filter fun f : IteratedTriangulationFace n ↦
        ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v ∧
          iteratedTriangulationFaceMissingColor n f c = i).card := by
  rfl

/-- Characterization of `iteratedTriangulationFaceTypeCount` via subtype cardinality. -/
theorem iteratedTriangulationFaceTypeCount_eq_card (n : ℕ) (v : IteratedTriangulationVertex n)
    (i : Fin 3) :
    iteratedTriangulationFaceTypeCount n v i =
      Fintype.card {f : IteratedTriangulationFace n //
        ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v ∧
          iteratedTriangulationFaceMissingColor n f c = i} := by
  rw [iteratedTriangulationFaceTypeCount_def, Fintype.card_subtype]

/-- At level `0`, vertex `v` is incident to one edge of each color `i ≠ v` and none of color `v`. -/
@[simp]
theorem iteratedTriangulationColorCount_zero (v i : Fin 3) :
    iteratedTriangulationColorCount 0 v i = if i = v then 0 else 1 := by
  rw [iteratedTriangulationColorCount_eq_card 0]
  by_cases hiv : i = v
  · subst hiv
    simp only [↓reduceIte, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
    rw [labelGraph_adj_iff_get] at hw
    rcases hw with ⟨hadj, hcol⟩
    rw [iteratedTriangulationOppositeColor_zero_get] at hcol
    have hwi : (w : Fin 3) = i :=
      (fin_three_eq_neg_add_of_neg_add_eq hcol).trans (fin_three_neg_add_self i)
    exact hadj hwi.symm
  · simp only [hiv, ↓reduceIte, Fintype.card_eq_one_iff]
    have hne : v ≠ -(v + i) := by
      fin_cases v <;> fin_cases i <;> revert hiv <;> decide
    have hadj : (iteratedTriangulation 0).Adj v (-(v + i)) :=
      (iteratedTriangulation_zero_adj v (-(v + i))).mpr hne
    refine ⟨⟨-(v + i), ?_⟩, ?_⟩
    · rw [labelGraph_adj_iff_get]
      refine ⟨hadj, ?_⟩
      rw [iteratedTriangulationOppositeColor_zero_get]
      fin_cases v <;> fin_cases i <;> decide
    · rintro ⟨w, hw⟩
      rw [labelGraph_adj_iff_get] at hw
      rcases hw with ⟨_, hcol⟩
      rw [iteratedTriangulationOppositeColor_zero_get] at hcol
      exact Subtype.ext (fin_three_eq_neg_add_of_neg_add_eq hcol)

/-- At level `0`, the unique face has missing color `v` at vertex `v`. -/
@[simp]
theorem iteratedTriangulationFaceTypeCount_zero (v i : Fin 3) :
    iteratedTriangulationFaceTypeCount 0 v i = if i = v then 1 else 0 := by
  rw [iteratedTriangulationFaceTypeCount_eq_card 0]
  by_cases hiv : i = v
  · subst hiv
    simp only [↓reduceIte, Fintype.card_eq_one_iff]
    refine ⟨⟨(), i, rfl, iteratedTriangulationFaceMissingColor_zero () i⟩, ?_⟩
    rintro ⟨⟨⟩, _⟩
    rfl
  · simp only [hiv, ↓reduceIte, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨⟩, c, hcv, hci⟩ ↦ ?_⟩
    simp only [iteratedTriangulationFaceVerts_zero, iteratedTriangulationFaceMissingColor_zero]
      at hcv hci
    exact hiv (hci.symm.trans hcv)

/-- The sum of incident color multiplicities at `v` equals the degree of `v`. -/
theorem sum_iteratedTriangulationColorCount (n : ℕ) (v : IteratedTriangulationVertex n) :
    (∑ i : Fin 3, iteratedTriangulationColorCount n v i) = (iteratedTriangulation n).degree v := by
  simp_rw [iteratedTriangulationColorCount_eq_card]
  have hdeg : (iteratedTriangulation n).degree v =
      Fintype.card {w : IteratedTriangulationVertex n // (iteratedTriangulation n).Adj v w} := by
    rw [← SimpleGraph.card_neighborSet_eq_degree]
    rfl
  rw [hdeg]
  let f : {w : IteratedTriangulationVertex n // (iteratedTriangulation n).Adj v w} → Fin 3 :=
    fun w ↦ (iteratedTriangulationOppositeColor n).get v w.val w.property
  have hfib : (Σ i : Fin 3, {w : {w // (iteratedTriangulation n).Adj v w} // f w = i}) ≃
      {w : IteratedTriangulationVertex n // (iteratedTriangulation n).Adj v w} :=
    Equiv.sigmaFiberEquiv f
  rw [← Fintype.card_congr hfib, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : {w : {w // (iteratedTriangulation n).Adj v w} // f w = i} ≃
      {w : IteratedTriangulationVertex n //
        ((iteratedTriangulationOppositeColor n).labelGraph i).Adj v w} :=
    { toFun := fun ⟨⟨w, hadj⟩, hcol⟩ ↦ ⟨w, labelGraph_adj_iff_get.mpr ⟨hadj, hcol⟩⟩
      invFun := fun ⟨w, h⟩ ↦
        let h' := labelGraph_adj_iff_get.mp h
        ⟨⟨w, h'.1⟩, h'.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (Fintype.card_congr e).symm

/-- Exact recurrence for `iteratedTriangulationColorCount` at an inherited vertex `.inl v`. -/
theorem iteratedTriangulationColorCount_succ_inl (n : ℕ) (v : IteratedTriangulationVertex n)
    (i : Fin 3) :
    iteratedTriangulationColorCount (n + 1) (.inl v) i =
      iteratedTriangulationColorCount n v i + iteratedTriangulationFaceTypeCount n v i := by
  rw [iteratedTriangulationColorCount_eq_card (n + 1), iteratedTriangulationColorCount_eq_card n,
    iteratedTriangulationFaceTypeCount_eq_card n, ← Fintype.card_sum]
  let e : {w : IteratedTriangulationVertex (n + 1) //
        ((iteratedTriangulationOppositeColor (n + 1)).labelGraph i).Adj (.inl v) w} ≃
      {u : IteratedTriangulationVertex n //
        ((iteratedTriangulationOppositeColor n).labelGraph i).Adj v u} ⊕
      {f : IteratedTriangulationFace n //
        ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v ∧
          iteratedTriangulationFaceMissingColor n f c = i} :=
    { toFun := fun ⟨w, hw⟩ ↦ match w, hw with
        | .inl u, hu => Sum.inl ⟨u, by
            rw [labelGraph_adj_iff_get] at hu ⊢
            rcases hu with ⟨hadj, hcol⟩
            rw [iteratedTriangulationOppositeColor_succ_get_inl_inl] at hcol
            exact ⟨(iteratedTriangulation_succ_adj_inl_inl v u).mp hadj, hcol⟩⟩
        | .inr f, hf => Sum.inr ⟨f, by
            rw [labelGraph_adj_iff_get] at hf
            rcases hf with ⟨hadj, hcol⟩
            rcases (iteratedTriangulation_succ_adj_inl_inr v f).mp hadj with ⟨c, hcv⟩
            refine ⟨c, hcv, ?_⟩
            subst hcv
            rwa [iteratedTriangulationOppositeColor_succ_get_faceVerts_inr] at hcol⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨u, hu⟩ => ⟨.inl u, by
            rw [labelGraph_adj_iff_get] at hu ⊢
            rcases hu with ⟨hadj, hcol⟩
            refine ⟨(iteratedTriangulation_succ_adj_inl_inl v u).mpr hadj, ?_⟩
            rw [iteratedTriangulationOppositeColor_succ_get_inl_inl]
            exact hcol⟩
        | Sum.inr ⟨f, hf⟩ => ⟨.inr f, by
            rcases hf with ⟨c, hcv, hcol⟩
            rw [labelGraph_adj_iff_get]
            subst hcv
            refine ⟨(iteratedTriangulation_succ_adj_inl_inr _ f).mpr ⟨c, rfl⟩, ?_⟩
            rwa [iteratedTriangulationOppositeColor_succ_get_faceVerts_inr]⟩
      left_inv := by
        rintro ⟨(u | f), hw⟩ <;> rfl
      right_inv := by
        rintro (⟨u, hu⟩ | ⟨f, hf⟩) <;> rfl }
  exact Fintype.card_congr e

/-- Exact recurrence for `iteratedTriangulationFaceTypeCount` at an inherited vertex `.inl v`. -/
theorem iteratedTriangulationFaceTypeCount_succ_inl (n : ℕ) (v : IteratedTriangulationVertex n)
    (i : Fin 3) :
    iteratedTriangulationFaceTypeCount (n + 1) (.inl v) i =
      ∑ j ∈ Finset.univ.filter (· ≠ i), iteratedTriangulationFaceTypeCount n v j := by
  rw [iteratedTriangulationFaceTypeCount_eq_card (n + 1)]
  have hsum : (∑ j ∈ Finset.univ.filter (· ≠ i), iteratedTriangulationFaceTypeCount n v j) =
      Fintype.card (Σ j : {j : Fin 3 // j ≠ i},
        {f : IteratedTriangulationFace n //
          ∃ c : Fin 3, iteratedTriangulationFaceVerts n f c = v ∧
            iteratedTriangulationFaceMissingColor n f c = j.val}) := by
    rw [Fintype.card_sigma]
    simp_rw [← iteratedTriangulationFaceTypeCount_eq_card]
    exact Finset.sum_subtype (Finset.univ.filter (· ≠ i)) (fun _ ↦ by simp)
      (fun j ↦ iteratedTriangulationFaceTypeCount n v j)
  rw [hsum]
  refine Fintype.card_of_bijective
    (f := fun x ↦
      let f := x.val.1
      let j := x.val.2
      let h := x.property
      let c := faceIndex n f v
      have hx1 : x.val = (f, j) := (Prod.eta x.val).symm
      have hne : j ≠ c := by
        rcases h with ⟨c', hc'v, _⟩
        rw [hx1] at hc'v
        intro hEq
        by_cases hcj : c' = j
        · simp [hcj] at hc'v
        · simp only [iteratedTriangulationFaceVerts_succ_of_ne hcj, Sum.inl.injEq] at hc'v
          have hcc' : c = c' := by
            simp [c, ← hc'v, faceIndex_faceVerts]
          exact hcj (hcc'.symm.trans hEq.symm)
      have hc_eq : iteratedTriangulationFaceVerts n f c = v := by
        rcases h with ⟨c', hc'v, _⟩
        rw [hx1] at hc'v
        by_cases hcj : c' = j
        · simp [hcj] at hc'v
        · simp only [iteratedTriangulationFaceVerts_succ_of_ne hcj, Sum.inl.injEq] at hc'v
          exact faceVerts_faceIndex ⟨c', hc'v⟩
      have hki : iteratedTriangulationFaceMissingColor n f c ≠ i := by
        rcases h with ⟨c', hc'v, hc'col⟩
        rw [hx1] at hc'v hc'col
        by_cases hcj : c' = j
        · simp [hcj] at hc'v
        · simp only [iteratedTriangulationFaceVerts_succ_of_ne hcj, Sum.inl.injEq] at hc'v
          have hc_eq' : c' = c := by
            simp [c, ← hc'v, faceIndex_faceVerts]
          subst hc_eq'
          rw [iteratedTriangulationFaceMissingColor_succ] at hc'col
          rw [← hc'col]
          intro hEq
          have hinj := iteratedTriangulationFaceMissingColor_injective n f hEq
          have := (fin_three_neg_add_eq_self_iff c j).mp hinj.symm
          exact hne this.symm
      ⟨⟨iteratedTriangulationFaceMissingColor n f c, hki⟩, ⟨f, c, hc_eq, rfl⟩⟩) ?_
  constructor
  · rintro ⟨⟨f₁, j₁⟩, h₁⟩ ⟨⟨f₂, j₂⟩, h₂⟩ hEq
    have hf : f₁ = f₂ := congrArg (fun x ↦ x.2.val) hEq
    subst hf
    rcases h₁ with ⟨c₁, h₁v, h₁col⟩
    rcases h₂ with ⟨c₂, h₂v, h₂col⟩
    have hc₁ne : c₁ ≠ j₁ := by
      intro hc
      simp [hc] at h₁v
    have hc₂ne : c₂ ≠ j₂ := by
      intro hc
      simp [hc] at h₂v
    simp only [iteratedTriangulationFaceVerts_succ_of_ne hc₁ne, Sum.inl.injEq] at h₁v
    simp only [iteratedTriangulationFaceVerts_succ_of_ne hc₂ne, Sum.inl.injEq] at h₂v
    have hc₁₂ : c₁ = c₂ := iteratedTriangulationFaceVerts_injective n f₁ (h₁v.trans h₂v.symm)
    subst hc₁₂
    rw [iteratedTriangulationFaceMissingColor_succ] at h₁col h₂col
    have hinj := iteratedTriangulationFaceMissingColor_injective n f₁ (h₁col.trans h₂col.symm)
    have hj : j₁ = j₂ := by
      fin_cases c₁ <;> fin_cases j₁ <;> fin_cases j₂ <;> revert hinj <;> decide
    subst hj
    rfl
  · rintro ⟨⟨k, hki⟩, ⟨f, c, hfv, hfc⟩⟩
    obtain ⟨d, hd⟩ := iteratedTriangulationFaceMissingColor_surjective n f i
    have hdc : d ≠ c := by
      intro hEq
      subst hEq
      exact hki (hfc.symm.trans hd)
    let j : Fin 3 := -(c + d)
    have hcj : c ≠ j := by
      intro hEq
      have hd' : c = d := by
        have hcon := congrArg (fun x ↦ -(c + x)) hEq
        simp only [j, fin_three_neg_add_left_neg_add, fin_three_neg_add_self] at hcon
        exact hcon
      exact hdc hd'.symm
    have hcdj : -(c + j) = d := fin_three_neg_add_left_neg_add c d
    refine ⟨⟨(f, j), ⟨c, ?_, ?_⟩⟩, ?_⟩
    · simp [hcj, hfv]
    · simp [hcdj, hd]
    · have hkey : iteratedTriangulationFaceMissingColor n f (faceIndex n f v) = k := by
        rw [← hfv, faceIndex_faceVerts, hfc]
      refine Sigma.ext (Subtype.ext hkey) ?_
      rw [Subtype.heq_iff_coe_eq]
      intro g
      simp [hkey]

/-- At level `n + 1`, every newly inserted vertex `.inr f` has exactly `1` incident edge of each
color `i : Fin 3`. -/
@[simp]
theorem iteratedTriangulationColorCount_succ_inr (n : ℕ) (f : IteratedTriangulationFace n)
    (i : Fin 3) :
    iteratedTriangulationColorCount (n + 1) (.inr f) i = 1 := by
  rw [iteratedTriangulationColorCount_eq_card (n + 1), Fintype.card_eq_one_iff]
  obtain ⟨c₀, hc₀⟩ := iteratedTriangulationFaceMissingColor_surjective n f i
  refine ⟨⟨.inl (iteratedTriangulationFaceVerts n f c₀), ?_⟩, ?_⟩
  · rw [labelGraph_adj_iff_get]
    refine ⟨(iteratedTriangulation_succ_adj_inr_inl f _).mpr ⟨c₀, rfl⟩, ?_⟩
    rw [iteratedTriangulationOppositeColor_succ_get_inr_faceVerts]
    exact hc₀
  · rintro ⟨w, hw⟩
    rw [labelGraph_adj_iff_get] at hw
    rcases hw with ⟨hadj, hcol⟩
    rcases w with v | g
    · rcases (iteratedTriangulation_succ_adj_inr_inl f v).mp hadj with ⟨c, rfl⟩
      rw [iteratedTriangulationOppositeColor_succ_get_inr_faceVerts] at hcol
      have hcc₀ : c = c₀ :=
        iteratedTriangulationFaceMissingColor_injective n f (hcol.trans hc₀.symm)
      subst hcc₀
      rfl
    · exact False.elim (iteratedTriangulation_succ_adj_inr_inr f g hadj)

/-- At level `n + 1`, every newly inserted vertex `.inr f` belongs to exactly `1` face with
missing color `i` for each `i : Fin 3`. -/
@[simp]
theorem iteratedTriangulationFaceTypeCount_succ_inr (n : ℕ) (f : IteratedTriangulationFace n)
    (i : Fin 3) :
    iteratedTriangulationFaceTypeCount (n + 1) (.inr f) i = 1 := by
  rw [iteratedTriangulationFaceTypeCount_eq_card (n + 1), Fintype.card_eq_one_iff]
  obtain ⟨j₀, hj₀⟩ := iteratedTriangulationFaceMissingColor_surjective n f i
  refine ⟨⟨(f, j₀), ⟨j₀, iteratedTriangulationFaceVerts_succ_self n f j₀, ?_⟩⟩, ?_⟩
  · rw [iteratedTriangulationFaceMissingColor_succ, fin_three_neg_add_self]
    exact hj₀
  · rintro ⟨⟨g, j⟩, ⟨c, hcv, hcol⟩⟩
    by_cases hcj : c = j
    · subst hcj
      simp only [iteratedTriangulationFaceVerts_succ_self, Sum.inr.injEq] at hcv
      subst hcv
      rw [iteratedTriangulationFaceMissingColor_succ, fin_three_neg_add_self] at hcol
      have hjj₀ : c = j₀ :=
        iteratedTriangulationFaceMissingColor_injective n g (hcol.trans hj₀.symm)
      subst hjj₀
      rfl
    · simp [hcj] at hcv

end CountsAndRecurrences

/-! ### 5. Two-phase parity invariant and balanced color multiplicities -/

section Balance

private theorem faceTypeCount_step_le_add_one {t : Fin 3 → ℕ}
    (ht : ∀ i j : Fin 3, t i ≤ t j + 1) (i j : Fin 3) :
    (∑ k ∈ Finset.univ.filter (· ≠ i), t k) ≤
      (∑ k ∈ Finset.univ.filter (· ≠ j), t k) + 1 := by
  have hi : t i + ∑ k ∈ Finset.univ.filter (· ≠ i), t k = ∑ k : Fin 3, t k := by
    fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_three] <;> omega
  have hj : t j + ∑ k ∈ Finset.univ.filter (· ≠ j), t k = ∑ k : Fin 3, t k := by
    fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_three] <;> omega
  have hij := ht j i
  omega

private theorem iteratedTriangulation_invariant (n : ℕ) (v : IteratedTriangulationVertex n) :
    (∀ i j : Fin 3,
      iteratedTriangulationFaceTypeCount n v i ≤
        iteratedTriangulationFaceTypeCount n v j + 1) ∧
    (∀ i : Fin 3,
      1 ≤ iteratedTriangulationColorCount n v i + iteratedTriangulationFaceTypeCount n v i) ∧
    ((∀ i j : Fin 3,
        iteratedTriangulationColorCount n v i = iteratedTriangulationColorCount n v j) ∨
      (∀ i j : Fin 3,
        iteratedTriangulationColorCount n v i + iteratedTriangulationFaceTypeCount n v i =
          iteratedTriangulationColorCount n v j + iteratedTriangulationFaceTypeCount n v j ∧
        iteratedTriangulationColorCount n v i ≤
          iteratedTriangulationColorCount n v j + 1)) := by
  induction n with
  | zero =>
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, Or.inr fun i j ↦ ?_⟩
      · simp only [iteratedTriangulationFaceTypeCount_zero]
        split_ifs <;> omega
      · simp only [iteratedTriangulationColorCount_zero, iteratedTriangulationFaceTypeCount_zero]
        split_ifs <;> omega
      · simp only [iteratedTriangulationColorCount_zero, iteratedTriangulationFaceTypeCount_zero]
        split_ifs <;> omega
  | succ n ih =>
      rcases v with v | f
      · obtain ⟨ht, hpos, hpar⟩ := ih v
        refine ⟨?_, ?_, ?_⟩
        · intro i j
          rw [iteratedTriangulationFaceTypeCount_succ_inl,
            iteratedTriangulationFaceTypeCount_succ_inl]
          exact faceTypeCount_step_le_add_one ht i j
        · intro i
          rw [iteratedTriangulationColorCount_succ_inl]
          have := hpos i
          omega
        · rcases hpar with hA | hB
          · refine Or.inr fun i j ↦ ⟨?_, ?_⟩
            · rw [iteratedTriangulationColorCount_succ_inl,
                iteratedTriangulationColorCount_succ_inl,
                iteratedTriangulationFaceTypeCount_succ_inl,
                iteratedTriangulationFaceTypeCount_succ_inl]
              have hsum_i : iteratedTriangulationFaceTypeCount n v i +
                  ∑ k ∈ Finset.univ.filter (· ≠ i), iteratedTriangulationFaceTypeCount n v k =
                  ∑ k : Fin 3, iteratedTriangulationFaceTypeCount n v k := by
                fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_three] <;> omega
              have hsum_j : iteratedTriangulationFaceTypeCount n v j +
                  ∑ k ∈ Finset.univ.filter (· ≠ j), iteratedTriangulationFaceTypeCount n v k =
                  ∑ k : Fin 3, iteratedTriangulationFaceTypeCount n v k := by
                fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_three] <;> omega
              have hij := hA i j
              omega
            · rw [iteratedTriangulationColorCount_succ_inl,
                iteratedTriangulationColorCount_succ_inl, hA i j]
              have := ht i j
              omega
          · refine Or.inl fun i j ↦ ?_
            rw [iteratedTriangulationColorCount_succ_inl,
              iteratedTriangulationColorCount_succ_inl]
            exact (hB i j).1
      · refine ⟨fun i j ↦ by simp, fun i ↦ by simp, Or.inl fun i j ↦ by simp⟩

/-- At every level `n` and vertex `v`, face missing-color counts differ by at most `1`. -/
theorem iteratedTriangulationFaceTypeCount_le_add_one (n : ℕ)
    (v : IteratedTriangulationVertex n) (i j : Fin 3) :
    iteratedTriangulationFaceTypeCount n v i ≤
      iteratedTriangulationFaceTypeCount n v j + 1 :=
  (iteratedTriangulation_invariant n v).1 i j

/-- Two-phase parity invariant at every vertex `v` of `iteratedTriangulation n`: either all three
color multiplicities at `v` are equal, or the sums `colorCount n v i + faceTypeCount n v i` are
equal and color multiplicities differ by at most `1`. -/
theorem iteratedTriangulation_colorCount_parity_invariant (n : ℕ)
    (v : IteratedTriangulationVertex n) :
    (∀ i j : Fin 3,
      iteratedTriangulationFaceTypeCount n v i ≤
        iteratedTriangulationFaceTypeCount n v j + 1) ∧
    ((∀ i j : Fin 3,
        iteratedTriangulationColorCount n v i = iteratedTriangulationColorCount n v j) ∨
      (∀ i j : Fin 3,
        iteratedTriangulationColorCount n v i + iteratedTriangulationFaceTypeCount n v i =
          iteratedTriangulationColorCount n v j + iteratedTriangulationFaceTypeCount n v j ∧
        iteratedTriangulationColorCount n v i ≤
          iteratedTriangulationColorCount n v j + 1)) :=
  ⟨(iteratedTriangulation_invariant n v).1, (iteratedTriangulation_invariant n v).2.2⟩

/-- At every level `n` and vertex `v`, incident color multiplicities differ by at most `1`. -/
theorem iteratedTriangulationColorCount_le_add_one (n : ℕ)
    (v : IteratedTriangulationVertex n) (i j : Fin 3) :
    iteratedTriangulationColorCount n v i ≤ iteratedTriangulationColorCount n v j + 1 := by
  rcases (iteratedTriangulation_invariant n v).2.2 with hA | hB
  · have := hA i j
    omega
  · exact (hB i j).2

/-- For every `n ≥ 1` and every vertex `v`, every color `i : Fin 3` appears on at least one edge
incident to `v`. -/
theorem one_le_iteratedTriangulationColorCount {n : ℕ} (hn : 1 ≤ n)
    (v : IteratedTriangulationVertex n) (i : Fin 3) :
    1 ≤ iteratedTriangulationColorCount n v i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases v with v | f
  · rw [iteratedTriangulationColorCount_succ_inl]
    exact (iteratedTriangulation_invariant m v).2.1 i
  · simp

/-- At every level `n` and vertex `v`, every color multiplicity is at most
`(deg(v) + 2) / 3`. -/
theorem iteratedTriangulationColorCount_le_degree_add_two_div_three (n : ℕ)
    (v : IteratedTriangulationVertex n) (i : Fin 3) :
    iteratedTriangulationColorCount n v i ≤ ((iteratedTriangulation n).degree v + 2) / 3 := by
  have hsum : ∑ j : Fin 3, iteratedTriangulationColorCount n v j =
      (iteratedTriangulation n).degree v :=
    sum_iteratedTriangulationColorCount n v
  have h01 := iteratedTriangulationColorCount_le_add_one n v i (i + 1)
  have h02 := iteratedTriangulationColorCount_le_add_one n v i (i + 2)
  have hsplit : ∑ j : Fin 3, iteratedTriangulationColorCount n v j =
      iteratedTriangulationColorCount n v i +
        iteratedTriangulationColorCount n v (i + 1) +
        iteratedTriangulationColorCount n v (i + 2) := by
    fin_cases i <;> simp [Fin.sum_univ_three] <;> omega
  omega

/-- At every level `n` and vertex `v`, every color multiplicity is at least `deg(v) / 3`. -/
theorem degree_div_three_le_iteratedTriangulationColorCount (n : ℕ)
    (v : IteratedTriangulationVertex n) (i : Fin 3) :
    (iteratedTriangulation n).degree v / 3 ≤ iteratedTriangulationColorCount n v i := by
  have hsum : ∑ j : Fin 3, iteratedTriangulationColorCount n v j =
      (iteratedTriangulation n).degree v :=
    sum_iteratedTriangulationColorCount n v
  have h10 := iteratedTriangulationColorCount_le_add_one n v (i + 1) i
  have h20 := iteratedTriangulationColorCount_le_add_one n v (i + 2) i
  have hsplit : ∑ j : Fin 3, iteratedTriangulationColorCount n v j =
      iteratedTriangulationColorCount n v i +
        iteratedTriangulationColorCount n v (i + 1) +
        iteratedTriangulationColorCount n v (i + 2) := by
    fin_cases i <;> simp [Fin.sum_univ_three] <;> omega
  omega

/-- For every `n ≥ 1`, every vertex of `iteratedTriangulation n` has degree at least `3`. -/
theorem three_le_degree_iteratedTriangulation {n : ℕ} (hn : 1 ≤ n)
    (v : IteratedTriangulationVertex n) :
    3 ≤ (iteratedTriangulation n).degree v := by
  rw [← sum_iteratedTriangulationColorCount n v, Fin.sum_univ_three]
  have h0 := one_le_iteratedTriangulationColorCount hn v 0
  have h1 := one_le_iteratedTriangulationColorCount hn v 1
  have h2 := one_le_iteratedTriangulationColorCount hn v 2
  omega

/-- Every newly inserted vertex `.inr f` at level `n + 1` has degree `3`. -/
theorem iteratedTriangulation_degree_inr (n : ℕ) (f : IteratedTriangulationFace n) :
    (iteratedTriangulation (n + 1)).degree (.inr f) = 3 := by
  rw [← sum_iteratedTriangulationColorCount, Fin.sum_univ_three]
  simp

/-- At level `n + 1`, the degree of `.inl v` equals its level-`n` degree plus the total number of
faces containing `v`. -/
theorem iteratedTriangulation_degree_inl (n : ℕ) (v : IteratedTriangulationVertex n) :
    (iteratedTriangulation (n + 1)).degree (.inl v) =
      (iteratedTriangulation n).degree v +
        ∑ i : Fin 3, iteratedTriangulationFaceTypeCount n v i := by
  rw [← sum_iteratedTriangulationColorCount, ← sum_iteratedTriangulationColorCount]
  simp_rw [iteratedTriangulationColorCount_succ_inl, Finset.sum_add_distrib]

end Balance

/-! ### 6. Concrete witnesses and boundary tightness -/

section Witnesses

/-- At level `0`, vertex `0` has no incident edge of color `0`, showing `1 ≤ n` is sharp in
`one_le_iteratedTriangulationColorCount`. -/
theorem iteratedTriangulationColorCount_zero_zero :
    iteratedTriangulationColorCount 0 (0 : Fin 3) 0 = 0 := by
  simp

/-- At level `1` (`K_4`), every vertex has degree `3` and color multiplicity `1` in every color. -/
theorem iteratedTriangulationColorCount_one (v : IteratedTriangulationVertex 1) (i : Fin 3) :
    iteratedTriangulationColorCount 1 v i = 1 := by
  rcases v with v | ⟨⟩
  · let v' : Fin 3 := v
    change iteratedTriangulationColorCount 1 (.inl v') i = 1
    rw [iteratedTriangulationColorCount_succ_inl, iteratedTriangulationColorCount_zero,
      iteratedTriangulationFaceTypeCount_zero]
    split_ifs <;> omega
  · exact iteratedTriangulationColorCount_succ_inr 0 () i

/-- At level `2`, vertex `.inl (.inl 0)` has degree `5` with imbalanced multiplicities `1, 2, 2`,
witnessing sharpness of `iteratedTriangulationColorCount_le_add_one` and
`iteratedTriangulationColorCount_le_degree_add_two_div_three`. -/
theorem iteratedTriangulationColorCount_two_witness :
    iteratedTriangulationColorCount 2 (.inl (.inl (0 : Fin 3))) 0 = 1 ∧
      iteratedTriangulationColorCount 2 (.inl (.inl (0 : Fin 3))) 1 = 2 ∧
      (iteratedTriangulation 2).degree (.inl (.inl (0 : Fin 3))) = 5 := by
  have h0 : iteratedTriangulationColorCount 2 (.inl (.inl (0 : Fin 3))) 0 = 1 := by
    rw [iteratedTriangulationColorCount_succ_inl, iteratedTriangulationColorCount_one]
    have hf : iteratedTriangulationFaceTypeCount 1 (.inl (0 : Fin 3)) 0 = 0 := by
      rw [iteratedTriangulationFaceTypeCount_succ_inl]
      simp only [iteratedTriangulationFaceTypeCount_zero]
      decide
    omega
  have h1 : iteratedTriangulationColorCount 2 (.inl (.inl (0 : Fin 3))) 1 = 2 := by
    rw [iteratedTriangulationColorCount_succ_inl, iteratedTriangulationColorCount_one]
    have hf : iteratedTriangulationFaceTypeCount 1 (.inl (0 : Fin 3)) 1 = 1 := by
      rw [iteratedTriangulationFaceTypeCount_succ_inl]
      simp only [iteratedTriangulationFaceTypeCount_zero]
      decide
    omega
  have h2 : iteratedTriangulationColorCount 2 (.inl (.inl (0 : Fin 3))) 2 = 2 := by
    rw [iteratedTriangulationColorCount_succ_inl, iteratedTriangulationColorCount_one]
    have hf : iteratedTriangulationFaceTypeCount 1 (.inl (0 : Fin 3)) 2 = 1 := by
      rw [iteratedTriangulationFaceTypeCount_succ_inl]
      simp only [iteratedTriangulationFaceTypeCount_zero]
      decide
    omega
  have hdeg : (iteratedTriangulation 2).degree (.inl (.inl (0 : Fin 3))) = 5 := by
    rw [← sum_iteratedTriangulationColorCount, Fin.sum_univ_three, h0, h1, h2]
  exact ⟨h0, h1, hdeg⟩

end Witnesses

end SimpleGraph
