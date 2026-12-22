/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Star
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Signed Simple Graphs, Vertex Switching, Sign-Symmetry, and Adjacency Spectra

This module develops the foundational theory of signed simple graphs `SimpleGraph.SignedGraph V`,
attaching a multiplicative sign in `ℤˣ` (`1` or `-1`) to every edge of an underlying simple graph
`G : SimpleGraph V`. Working inside `namespace SimpleGraph`, the carrier `SimpleGraph.SignedGraph V`
complements the multigraph carrier `SignedGraph α β` on `Graph α β` without name collisions.

## Main declarations

* **Signed simple graphs & switching**: `SimpleGraph.SignedGraph`,
  `SimpleGraph.SignedGraph.edgeSign`, `SimpleGraph.SignedGraph.ext_edgeSign`,
  `SimpleGraph.SignedGraph.posEdgeSet`,
  `SimpleGraph.SignedGraph.negEdgeSet`, `SimpleGraph.toAllPos`, `SimpleGraph.toAllNeg`,
  `SimpleGraph.SignedGraph.switchBy`, `SimpleGraph.SignedGraph.resign`,
  `SimpleGraph.SignedGraph.IsSwitchingEquiv`,
  `SimpleGraph.SignedGraph.isSwitchingEquiv_iff_exists_potential`.
* **Operations, signed isomorphisms & sign-symmetry**: `SimpleGraph.SignedGraph.induce`,
  `SimpleGraph.SignedGraph.deleteVertex`, `SimpleGraph.SignedGraph.sum`,
  `SimpleGraph.SignedGraph.SignedIso`, `SimpleGraph.SignedGraph.IsSignedIso`,
  `SimpleGraph.SignedGraph.IsSwitchingIso`, `SimpleGraph.SignedGraph.IsSignSymmetric`,
  `SimpleGraph.SignedGraph.IsSwitchingIso.isSignSymmetric_iff`.
* **Adjacency matrices, characteristic polynomials, spectra & witnesses**:
  `SimpleGraph.SignedGraph.adjMatrix`, `SimpleGraph.SignedGraph.isHermitian_adjMatrix_real`,
  `SimpleGraph.SignedGraph.adjMatrix_switchBy`, `SimpleGraph.SignedGraph.charpolyRing`,
  `SimpleGraph.SignedGraph.charpoly`, `SimpleGraph.SignedGraph.spectrumMultiset`,
  `SimpleGraph.SignedGraph.eigenvalueMultiplicity`, `SimpleGraph.SignedGraph.AreCospectral`,
  `SimpleGraph.SignedGraph.HasSymmetricSpectrum`,
  `SimpleGraph.SignedGraph.hasSymmetricSpectrum_iff_map_neg`,
  `SimpleGraph.SignedGraph.isSignSymmetric_toAllPos_top_fin_two`,
  `SimpleGraph.SignedGraph.not_isSignSymmetric_toAllPos_top_fin_three`.

## References

* Farzaneh Ramezani, *Some non-sign-symmetric signed graphs with symmetric spectrum*,
  arXiv:1909.06821 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Carrier, Edge Signs, Sign Negation, and Uniformly Signed Graphs -/

/-- A signed simple graph on vertex type `V`, consisting of an underlying simple graph `ground`
and an assignment `sign` of a multiplicative sign in `ℤˣ` (`1` or `-1`) to each edge of `ground`. -/
@[ext]
structure SignedGraph (V : Type*) where
  /-- The underlying unsigned simple graph. -/
  ground : SimpleGraph V
  /-- The edge-sign map assigning `1` or `-1` in `ℤˣ` to each unordered edge of `ground`. -/
  sign : ground.edgeSet → ℤˣ

section AllSigned

variable {V : Type*}

/-- Equip a simple graph `G` with positive sign `1` on every edge. -/
@[expose] def toAllPos (G : SimpleGraph V) : SignedGraph V := ⟨G, fun _ ↦ 1⟩

theorem toAllPos_def (G : SimpleGraph V) : G.toAllPos = ⟨G, fun _ ↦ 1⟩ := rfl

/-- Equip a simple graph `G` with negative sign `-1` on every edge. -/
@[expose] def toAllNeg (G : SimpleGraph V) : SignedGraph V := ⟨G, fun _ ↦ -1⟩

theorem toAllNeg_def (G : SimpleGraph V) : G.toAllNeg = ⟨G, fun _ ↦ -1⟩ := rfl

end AllSigned

namespace SignedGraph

section Basic

variable {V : Type*}

/-- The sign in `ℤˣ` of an adjacency `h : S.ground.Adj u v`, evaluated on `s(u, v)`. -/
@[expose] def edgeSign (S : SignedGraph V) {u v : V} (h : S.ground.Adj u v) : ℤˣ :=
  S.sign ⟨s(u, v), S.ground.mem_edgeSet.mpr h⟩

theorem edgeSign_def (S : SignedGraph V) {u v : V} (h : S.ground.Adj u v) :
    S.edgeSign h = S.sign ⟨s(u, v), S.ground.mem_edgeSet.mpr h⟩ := rfl

/-- The sign of an undirected edge is symmetric in its two endpoints. -/
@[grind =]
theorem edgeSign_symm (S : SignedGraph V) {u v : V} (h : S.ground.Adj u v) :
    S.edgeSign h.symm = S.edgeSign h := by
  simp only [edgeSign_def]; congr 1; ext1; exact Sym2.eq_swap

/-- Congruence of `edgeSign` along equalities of endpoints. -/
theorem edgeSign_congr (S : SignedGraph V) {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h₁ : S.ground.Adj u₁ v₁) (h₂ : S.ground.Adj u₂ v₂) :
    S.edgeSign h₁ = S.edgeSign h₂ := by
  subst hu hv; rfl

/-- Two signed simple graphs on `V` are equal when they have the same ground graph and agree on the
sign of every adjacent vertex pair. -/
theorem ext_edgeSign {S₁ S₂ : SignedGraph V} (hG : S₁.ground = S₂.ground)
    (hS : ∀ ⦃u v : V⦄ (h₁ : S₁.ground.Adj u v) (h₂ : S₂.ground.Adj u v),
      S₁.edgeSign h₁ = S₂.edgeSign h₂) :
    S₁ = S₂ := by
  cases S₁; cases S₂; subst hG
  congr; funext ⟨e, he⟩
  exact Sym2.ind (fun _ _ huv ↦ hS huv huv) e he

/-- Characterization of equality of signed simple graphs via ground-graph equality and pointwise
equality of `edgeSign`. -/
theorem ext_edgeSign_iff {S₁ S₂ : SignedGraph V} :
    S₁ = S₂ ↔
      S₁.ground = S₂.ground ∧
        ∀ ⦃u v : V⦄ (h₁ : S₁.ground.Adj u v) (h₂ : S₂.ground.Adj u v),
          S₁.edgeSign h₁ = S₂.edgeSign h₂ :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ _ _ _ ↦ rfl⟩, fun ⟨hG, hS⟩ ↦ ext_edgeSign hG hS⟩

/-- The set of positive edges `{e ∈ E(S) | σ(e) = 1}` of `S`. -/
@[expose] def posEdgeSet (S : SignedGraph V) : Set (Sym2 V) :=
  {e | ∃ h : e ∈ S.ground.edgeSet, S.sign ⟨e, h⟩ = 1}

theorem posEdgeSet_def (S : SignedGraph V) :
    S.posEdgeSet = {e | ∃ h : e ∈ S.ground.edgeSet, S.sign ⟨e, h⟩ = 1} := rfl

/-- The set of negative edges `{e ∈ E(S) | σ(e) = -1}` (the signature) of `S`. -/
@[expose] def negEdgeSet (S : SignedGraph V) : Set (Sym2 V) :=
  {e | ∃ h : e ∈ S.ground.edgeSet, S.sign ⟨e, h⟩ = -1}

theorem negEdgeSet_def (S : SignedGraph V) :
    S.negEdgeSet = {e | ∃ h : e ∈ S.ground.edgeSet, S.sign ⟨e, h⟩ = -1} := rfl

@[grind =] theorem mem_posEdgeSet_iff {S : SignedGraph V} {e : Sym2 V} :
    e ∈ S.posEdgeSet ↔ ∃ h : e ∈ S.ground.edgeSet, S.sign ⟨e, h⟩ = 1 := Iff.rfl

@[grind =] theorem mem_negEdgeSet_iff {S : SignedGraph V} {e : Sym2 V} :
    e ∈ S.negEdgeSet ↔ ∃ h : e ∈ S.ground.edgeSet, S.sign ⟨e, h⟩ = -1 := Iff.rfl

/-- Positive and negative edge sets of a signed simple graph are disjoint. -/
theorem posEdgeSet_disjoint_negEdgeSet (S : SignedGraph V) :
    Disjoint S.posEdgeSet S.negEdgeSet :=
  Set.disjoint_left.mpr fun _ ⟨_, hs₁⟩ ⟨_, hs₂⟩ ↦
    absurd (congrArg Units.val (hs₁.symm.trans hs₂)) (by decide)

/-- Positive and negative edge sets partition the edge set of the ground graph. -/
theorem posEdgeSet_union_negEdgeSet (S : SignedGraph V) :
    S.posEdgeSet ∪ S.negEdgeSet = S.ground.edgeSet := by
  ext e; simp only [Set.mem_union, mem_posEdgeSet_iff, mem_negEdgeSet_iff]
  refine ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ ?_⟩
  exact (Int.units_eq_one_or (S.sign ⟨e, h⟩)).imp (⟨h, ·⟩) (⟨h, ·⟩)

/-- Global sign negation `-S`, preserving `S.ground` and negating the sign of every edge. -/
instance instNeg : Neg (SignedGraph V) where
  neg S := { ground := S.ground, sign := fun e ↦ -S.sign e }

theorem neg_def (S : SignedGraph V) : -S = ⟨S.ground, fun e ↦ -S.sign e⟩ := rfl

@[simp, grind =] theorem ground_neg (S : SignedGraph V) : (-S).ground = S.ground := rfl

@[simp, grind =] theorem sign_neg (S : SignedGraph V) (e : S.ground.edgeSet) :
    (-S).sign e = -S.sign e := rfl

@[simp, grind =] theorem edgeSign_neg (S : SignedGraph V) {u v : V} (h : S.ground.Adj u v) :
    (-S).edgeSign h = -S.edgeSign h := rfl

/-- Sign negation on `SignedGraph V` is involutive (`-(-S) = S`). -/
instance instInvolutiveNeg : InvolutiveNeg (SignedGraph V) where
  neg_neg _ := ext_edgeSign rfl fun _ _ _ _ ↦ neg_neg _

/-- Positive edges of `-S` are the negative edges of `S`. -/
@[simp] theorem posEdgeSet_neg (S : SignedGraph V) : (-S).posEdgeSet = S.negEdgeSet := by
  ext e; simp [mem_posEdgeSet_iff, mem_negEdgeSet_iff, neg_eq_iff_eq_neg]

/-- Negative edges of `-S` are the positive edges of `S`. -/
@[simp] theorem negEdgeSet_neg (S : SignedGraph V) : (-S).negEdgeSet = S.posEdgeSet := by
  ext e; simp [mem_posEdgeSet_iff, mem_negEdgeSet_iff, neg_eq_iff_eq_neg]

@[simp] theorem ground_toAllPos (G : SimpleGraph V) : G.toAllPos.ground = G := rfl

@[simp] theorem ground_toAllNeg (G : SimpleGraph V) : G.toAllNeg.ground = G := rfl

@[simp] theorem edgeSign_toAllPos (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    G.toAllPos.edgeSign h = 1 := rfl

@[simp] theorem edgeSign_toAllNeg (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    G.toAllNeg.edgeSign h = -1 := rfl

@[simp] theorem neg_toAllPos (G : SimpleGraph V) : -G.toAllPos = G.toAllNeg :=
  ext_edgeSign rfl fun _ _ _ _ ↦ rfl

@[simp] theorem neg_toAllNeg (G : SimpleGraph V) : -G.toAllNeg = G.toAllPos :=
  ext_edgeSign rfl fun _ _ _ _ ↦ neg_neg 1

end Basic

/-! ### 2. Potential Switching, Vertex Resigning, and Switching Equivalence -/

section Switching

variable {V : Type*}

/-- Switch a signed simple graph `S` by a vertex potential `η : V → ℤˣ`, multiplying the sign of
each edge `s(u, v)` by `η u * η v`. -/
@[expose] def switchBy (S : SignedGraph V) (η : V → ℤˣ) : SignedGraph V where
  ground := S.ground
  sign e := Sym2.lift ⟨fun u v ↦ η u * η v, fun u v ↦ mul_comm (η u) (η v)⟩ e.val * S.sign e

theorem switchBy_def (S : SignedGraph V) (η : V → ℤˣ) :
    S.switchBy η =
      ⟨S.ground,
        fun e ↦ Sym2.lift ⟨fun u v ↦ η u * η v, fun u v ↦ mul_comm (η u) (η v)⟩ e.val * S.sign e⟩ :=
  rfl

@[simp] theorem ground_switchBy (S : SignedGraph V) (η : V → ℤˣ) :
    (S.switchBy η).ground = S.ground := rfl

/-- Under switching by `η`, the sign of `u ~ v` becomes `η u * S.edgeSign h * η v`. -/
@[simp, grind =]
theorem edgeSign_switchBy (S : SignedGraph V) (η : V → ℤˣ) {u v : V} (h : S.ground.Adj u v) :
    (S.switchBy η).edgeSign h = η u * S.edgeSign h * η v :=
  mul_right_comm (η u) (η v) (S.edgeSign h)

@[simp] theorem switchBy_one (S : SignedGraph V) : S.switchBy 1 = S :=
  ext_edgeSign rfl fun _ _ h₁ _ ↦ by
    rw [S.edgeSign_switchBy 1 h₁, Pi.one_apply, Pi.one_apply, one_mul, mul_one]

/-- Switching sequentially by `η₁` and then `η₂` coincides with switching by `η₁ * η₂`. -/
theorem switchBy_switchBy (S : SignedGraph V) (η₁ η₂ : V → ℤˣ) :
    (S.switchBy η₁).switchBy η₂ = S.switchBy (η₁ * η₂) :=
  ext_edgeSign rfl fun _ _ h₁ _ ↦ by
    rw [(S.switchBy η₁).edgeSign_switchBy η₂ h₁, S.edgeSign_switchBy η₁ h₁,
      S.edgeSign_switchBy (η₁ * η₂) h₁, Pi.mul_apply, Pi.mul_apply]
    ac_rfl

/-- Potential switching by any `η : V → ℤˣ` is an involution. -/
@[simp] theorem switchBy_self_eq (S : SignedGraph V) (η : V → ℤˣ) :
    (S.switchBy η).switchBy η = S := by
  rw [switchBy_switchBy, show η * η = 1 from funext fun x ↦ Int.units_mul_self (η x), switchBy_one]

/-- Resign (switch) `S` at a single vertex `v : V`, negating the signs of all edges incident to `v`
and leaving all other edge signs unchanged. -/
@[expose] noncomputable def resign (S : SignedGraph V) (v : V) : SignedGraph V :=
  S.switchBy fun x ↦ by classical exact if x = v then -1 else 1

theorem resign_def (S : SignedGraph V) (v : V) :
    S.resign v = S.switchBy fun x ↦ by classical exact if x = v then -1 else 1 := rfl

@[simp] theorem ground_resign (S : SignedGraph V) (v : V) : (S.resign v).ground = S.ground := rfl

private theorem edgeSign_resign (S : SignedGraph V) (v : V) {x y : V} (h : S.ground.Adj x y) :
    (S.resign v).edgeSign h =
      (by classical exact if x = v then -1 else 1) * S.edgeSign h *
        (by classical exact if y = v then -1 else 1) :=
  S.edgeSign_switchBy _ h

/-- Resigning at the left endpoint `v` of an edge `v ~ w` negates its sign. -/
@[simp] theorem edgeSign_resign_left (S : SignedGraph V) {v w : V} (h : S.ground.Adj v w) :
    (S.resign v).edgeSign h = -S.edgeSign h := by
  classical rw [S.edgeSign_resign v h]; simp [h.ne.symm]

/-- Resigning at the right endpoint `v` of an edge `u ~ v` negates its sign. -/
@[simp] theorem edgeSign_resign_right (S : SignedGraph V) {u v : V} (h : S.ground.Adj u v) :
    (S.resign v).edgeSign h = -S.edgeSign h := by
  classical rw [S.edgeSign_resign v h]; simp [h.ne]

/-- Resigning at a vertex `v` distinct from both endpoints `u` and `w` preserves the sign of
`u ~ w`. -/
theorem edgeSign_resign_of_ne (S : SignedGraph V) {u w v : V} (h : S.ground.Adj u w)
    (hu : u ≠ v) (hw : w ≠ v) :
    (S.resign v).edgeSign h = S.edgeSign h := by
  classical rw [S.edgeSign_resign v h]; simp [hu, hw]

/-- Resigning twice at the same vertex `v` recovers `S`. -/
@[simp] theorem resign_resign (S : SignedGraph V) (v : V) : (S.resign v).resign v = S := by
  rw [resign_def, resign_def, switchBy_self_eq]

/-- Resignings at any two vertices commute. -/
theorem resign_comm (S : SignedGraph V) (u v : V) :
    (S.resign u).resign v = (S.resign v).resign u := by
  rw [resign_def, resign_def, switchBy_switchBy, mul_comm, ← switchBy_switchBy, ← resign_def,
    ← resign_def]

private theorem neg_resign (S : SignedGraph V) (v : V) : -(S.resign v) = (-S).resign v :=
  ext_edgeSign rfl fun _ _ h₁ _ ↦ by
    classical
    rw [(S.resign v).edgeSign_neg h₁, S.edgeSign_resign v h₁,
      (-S).edgeSign_resign v h₁, S.edgeSign_neg h₁, mul_neg, neg_mul]

/-- Two signed simple graphs `S₁` and `S₂` on `V` are switching-equivalent if `S₂` can be obtained
from `S₁` by a finite sequence of single-vertex resignings. -/
@[expose] def IsSwitchingEquiv (S₁ S₂ : SignedGraph V) : Prop :=
  Relation.ReflTransGen (fun A B ↦ ∃ v : V, B = A.resign v) S₁ S₂

theorem isSwitchingEquiv_def (S₁ S₂ : SignedGraph V) :
    S₁.IsSwitchingEquiv S₂ ↔ Relation.ReflTransGen (fun A B ↦ ∃ v : V, B = A.resign v) S₁ S₂ :=
  Iff.rfl

/-- Switching equivalence is reflexive. -/
@[refl] theorem IsSwitchingEquiv.refl (S : SignedGraph V) : S.IsSwitchingEquiv S :=
  Relation.ReflTransGen.refl

/-- Appending a single vertex resigning on the right preserves switching equivalence. -/
theorem IsSwitchingEquiv.resign_right {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂)
    (v : V) : S₁.IsSwitchingEquiv (S₂.resign v) :=
  h.tail ⟨v, rfl⟩

/-- Every signed simple graph is switching-equivalent to its resigning at any vertex `v`. -/
theorem isSwitchingEquiv_resign (S : SignedGraph V) (v : V) :
    S.IsSwitchingEquiv (S.resign v) :=
  (IsSwitchingEquiv.refl S).resign_right v

/-- Switching equivalence is transitive. -/
theorem IsSwitchingEquiv.trans {S₁ S₂ S₃ : SignedGraph V} (h₁₂ : S₁.IsSwitchingEquiv S₂)
    (h₂₃ : S₂.IsSwitchingEquiv S₃) : S₁.IsSwitchingEquiv S₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Switching equivalence is symmetric. -/
@[symm] theorem IsSwitchingEquiv.symm {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂) :
    S₂.IsSwitchingEquiv S₁ := by
  induction h with
  | refl => exact .refl _
  | @tail A _ _ hstep ih =>
    obtain ⟨v, rfl⟩ := hstep
    have hstep' := isSwitchingEquiv_resign (A.resign v) v
    rw [resign_resign] at hstep'
    exact hstep'.trans ih

/-- Switching-equivalent signed simple graphs have identical ground graphs. -/
theorem IsSwitchingEquiv.ground_eq {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂) :
    S₁.ground = S₂.ground := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => obtain ⟨_, rfl⟩ := hstep; exact ih

/-- Global sign negation preserves switching equivalence. -/
theorem IsSwitchingEquiv.neg {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂) :
    (-S₁).IsSwitchingEquiv (-S₂) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => obtain ⟨v, rfl⟩ := hstep; rw [neg_resign]; exact ih.resign_right v

/-- Every finite sequence of vertex resignings is realized by a potential `η : V → ℤˣ`. -/
theorem IsSwitchingEquiv.exists_switchBy {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂) :
    ∃ η : V → ℤˣ, S₂ = S₁.switchBy η := by
  induction h with
  | refl => exact ⟨1, S₁.switchBy_one.symm⟩
  | tail _ hstep ih =>
    obtain ⟨v, rfl⟩ := hstep; obtain ⟨η, rfl⟩ := ih
    exact ⟨η * fun x ↦ by classical exact if x = v then -1 else 1, by
      rw [resign_def, switchBy_switchBy]⟩

/-- If `S₁` and `S₂` are switching-equivalent, then they share the same ground graph and there
exists a potential `η : V → ℤˣ` relating their edge signs on every edge. -/
theorem IsSwitchingEquiv.exists_potential {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂) :
    S₁.ground = S₂.ground ∧
      ∃ η : V → ℤˣ, ∀ ⦃u v : V⦄ (h₁ : S₁.ground.Adj u v) (h₂ : S₂.ground.Adj u v),
        S₂.edgeSign h₂ = η u * S₁.edgeSign h₁ * η v := by
  obtain ⟨η, rfl⟩ := h.exists_switchBy
  exact ⟨rfl, η, fun _ _ h₁ _ ↦ S₁.edgeSign_switchBy η h₁⟩

private theorem isSwitchingEquiv_switchBy_aux (s : Finset V) :
    ∀ (S : SignedGraph V) (η : V → ℤˣ),
      (∀ x, η x = -1 → x ∈ s) → S.IsSwitchingEquiv (S.switchBy η) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro S η hη
    have h_one : η = 1 := funext fun x ↦
      (Int.units_eq_one_or (η x)).resolve_right fun hx ↦ Finset.notMem_empty x (hη x hx)
    rw [h_one, switchBy_one]
  | insert a s _ ih =>
    intro S η hη
    obtain ha_pos | ha_neg := Int.units_eq_one_or (η a)
    · refine ih S η fun x hx ↦ (Finset.mem_insert.mp (hη x hx)).resolve_left ?_
      rintro rfl
      exact absurd (congrArg Units.val (ha_pos.symm.trans hx)) (by decide)
    · let δ : V → ℤˣ := fun x ↦ if x = a then -1 else 1
      have hrec : S.IsSwitchingEquiv (S.switchBy (η * δ)) := by
        refine ih S (η * δ) fun x hx ↦ ?_
        by_cases hxa : x = a
        · subst hxa; simp only [Pi.mul_apply, δ, ↓reduceIte, ha_neg] at hx
          exact absurd (congrArg Units.val hx) (by decide)
        · simp only [Pi.mul_apply, δ, hxa, ↓reduceIte, mul_one] at hx
          exact (Finset.mem_insert.mp (hη x hx)).resolve_left hxa
      have hstep := hrec.resign_right a
      rw [resign_def, switchBy_switchBy, mul_assoc] at hstep
      change S.IsSwitchingEquiv (S.switchBy (η * (δ * δ))) at hstep
      rwa [show δ * δ = 1 from funext fun x ↦ Int.units_mul_self (δ x), mul_one] at hstep

/-- On a finite vertex type `V`, switching `S` by any potential `η : V → ℤˣ` yields a signed graph
switching-equivalent to `S` via resignings on `{v | η v = -1}`. -/
theorem isSwitchingEquiv_of_switchBy [Finite V] (S : SignedGraph V) (η : V → ℤˣ) :
    S.IsSwitchingEquiv (S.switchBy η) := by
  classical
  cases nonempty_fintype V
  exact isSwitchingEquiv_switchBy_aux (Finset.univ.filter fun x ↦ η x = -1) S η
    fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩

/-- On a finite vertex type `V`, two signed simple graphs are switching-equivalent if and only if
they share the same ground graph and are related by a vertex potential `η : V → ℤˣ`. -/
theorem isSwitchingEquiv_iff_exists_potential [Finite V] {S₁ S₂ : SignedGraph V} :
    S₁.IsSwitchingEquiv S₂ ↔
      S₁.ground = S₂.ground ∧
        ∃ η : V → ℤˣ, ∀ ⦃u v : V⦄ (h₁ : S₁.ground.Adj u v) (h₂ : S₂.ground.Adj u v),
          S₂.edgeSign h₂ = η u * S₁.edgeSign h₁ * η v := by
  refine ⟨IsSwitchingEquiv.exists_potential, fun ⟨hG, η, hη⟩ ↦ ?_⟩
  have h_eq : S₂ = S₁.switchBy η :=
    ext_edgeSign hG.symm fun _ _ h₂ h₁ ↦ (hη h₁ h₂).trans (S₁.edgeSign_switchBy η h₁).symm
  rw [h_eq]
  exact S₁.isSwitchingEquiv_of_switchBy η

end Switching

/-! ### 3. Subgraphs, Vertex Deletion, Disjoint Sums, Signed Isomorphisms, and Sign-Symmetry -/

section OperationsAndIso

variable {V W X : Type*}

/-- Induced signed subgraph of `S` on a vertex subset `s : Set V`. -/
@[expose] def induce (S : SignedGraph V) (s : Set V) : SignedGraph s where
  ground := S.ground.induce s
  sign e := S.sign ((Embedding.induce s).mapEdgeSet e)

theorem induce_def (S : SignedGraph V) (s : Set V) :
    S.induce s = ⟨S.ground.induce s, fun e ↦ S.sign ((Embedding.induce s).mapEdgeSet e)⟩ := rfl

@[simp] theorem ground_induce (S : SignedGraph V) (s : Set V) :
    (S.induce s).ground = S.ground.induce s := rfl

@[simp, grind =] theorem edgeSign_induce (S : SignedGraph V) (s : Set V) {u v : s}
    (h : S.ground.Adj u v) : (S.induce s).edgeSign h = S.edgeSign h := rfl

@[simp] theorem induce_neg (S : SignedGraph V) (s : Set V) : (-S).induce s = -(S.induce s) := rfl

@[simp] theorem induce_toAllPos (G : SimpleGraph V) (s : Set V) :
    G.toAllPos.induce s = (G.induce s).toAllPos := rfl

@[simp] theorem induce_toAllNeg (G : SimpleGraph V) (s : Set V) :
    G.toAllNeg.induce s = (G.induce s).toAllNeg := rfl

/-- Switching equivalence restricts to induced signed subgraphs on any subset `s : Set V`. -/
theorem IsSwitchingEquiv.induce {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂) (s : Set V) :
    (S₁.induce s).IsSwitchingEquiv (S₂.induce s) := by
  induction h with
  | refl => exact .refl _
  | @tail A _ _ hstep ih =>
    obtain ⟨v, rfl⟩ := hstep
    by_cases hv : v ∈ s
    · have h_eq : (A.resign v).induce s = (A.induce s).resign ⟨v, hv⟩ :=
        ext_edgeSign rfl fun x y hxy _ ↦ by
          classical
          have hxy' : A.ground.Adj x y := hxy
          rw [(A.resign v).edgeSign_induce s hxy', A.edgeSign_resign v hxy',
            (A.induce s).edgeSign_resign ⟨v, hv⟩ hxy', A.edgeSign_induce s hxy']
          simp only [Subtype.ext_iff]
      rw [h_eq]; exact ih.resign_right ⟨v, hv⟩
    · have h_eq : (A.resign v).induce s = A.induce s :=
        ext_edgeSign rfl fun x y hxy _ ↦ by
          have hxy' : A.ground.Adj x y := hxy
          rw [(A.resign v).edgeSign_induce s hxy', A.edgeSign_induce s hxy']
          exact A.edgeSign_resign_of_ne hxy' (fun hxv ↦ hv (hxv ▸ x.property))
            (fun hyv ↦ hv (hyv ▸ y.property))
      rw [h_eq]; exact ih

/-- Signed subgraph `S - v` obtained by deleting a single vertex `v : V`. -/
@[expose] def deleteVertex (S : SignedGraph V) (v : V) : SignedGraph {w : V // w ≠ v} :=
  S.induce {w : V | w ≠ v}

theorem deleteVertex_def (S : SignedGraph V) (v : V) :
    S.deleteVertex v = S.induce {w : V | w ≠ v} := rfl

@[simp] theorem ground_deleteVertex (S : SignedGraph V) (v : V) :
    (S.deleteVertex v).ground = S.ground.induce {w : V | w ≠ v} := rfl

@[simp, grind =] theorem edgeSign_deleteVertex (S : SignedGraph V) (v : V)
    {u w : {x : V // x ≠ v}} (h : S.ground.Adj u w) :
    (S.deleteVertex v).edgeSign h = S.edgeSign h := rfl

@[simp] theorem deleteVertex_neg (S : SignedGraph V) (v : V) :
    (-S).deleteVertex v = -(S.deleteVertex v) := rfl

@[simp] theorem deleteVertex_toAllPos (G : SimpleGraph V) (v : V) :
    G.toAllPos.deleteVertex v = (G.induce {w : V | w ≠ v}).toAllPos := rfl

@[simp] theorem deleteVertex_toAllNeg (G : SimpleGraph V) (v : V) :
    G.toAllNeg.deleteVertex v = (G.induce {w : V | w ≠ v}).toAllNeg := rfl

/-- Switching equivalence is preserved under single-vertex deletion. -/
theorem IsSwitchingEquiv.deleteVertex {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂)
    (v : V) : (S₁.deleteVertex v).IsSwitchingEquiv (S₂.deleteVertex v) :=
  h.induce {w : V | w ≠ v}

/-- Disjoint union (sum) of two signed simple graphs `S₁` on `V` and `S₂` on `W`. -/
@[expose] def sum (S₁ : SignedGraph V) (S₂ : SignedGraph W) : SignedGraph (V ⊕ W) where
  ground := S₁.ground ⊕g S₂.ground
  sign e := Sum.elim S₁.sign S₂.sign (edgeSetSumEquiv e)

theorem sum_def (S₁ : SignedGraph V) (S₂ : SignedGraph W) :
    S₁.sum S₂ = ⟨S₁.ground ⊕g S₂.ground, fun e ↦ Sum.elim S₁.sign S₂.sign (edgeSetSumEquiv e)⟩ :=
  rfl

@[simp] theorem ground_sum (S₁ : SignedGraph V) (S₂ : SignedGraph W) :
    (S₁.sum S₂).ground = S₁.ground ⊕g S₂.ground := rfl

@[simp, grind =] theorem edgeSign_sum_inl (S₁ : SignedGraph V) (S₂ : SignedGraph W) {u v : V}
    (h : S₁.ground.Adj u v) :
    (S₁.sum S₂).edgeSign (u := .inl u) (v := .inl v) h = S₁.edgeSign h := rfl

@[simp, grind =] theorem edgeSign_sum_inr (S₁ : SignedGraph V) (S₂ : SignedGraph W) {u v : W}
    (h : S₂.ground.Adj u v) :
    (S₁.sum S₂).edgeSign (u := .inr u) (v := .inr v) h = S₂.edgeSign h := rfl

@[simp] theorem sum_neg (S₁ : SignedGraph V) (S₂ : SignedGraph W) :
    (-S₁).sum (-S₂) = -(S₁.sum S₂) :=
  ext_edgeSign rfl fun u v _ _ ↦ by cases u <;> cases v <;> first | contradiction | rfl

@[simp] theorem sum_toAllPos (G : SimpleGraph V) (H : SimpleGraph W) :
    G.toAllPos.sum H.toAllPos = (G ⊕g H).toAllPos :=
  ext_edgeSign rfl fun u v _ _ ↦ by cases u <;> cases v <;> first | contradiction | rfl

@[simp] theorem sum_toAllNeg (G : SimpleGraph V) (H : SimpleGraph W) :
    G.toAllNeg.sum H.toAllNeg = (G ⊕g H).toAllNeg :=
  ext_edgeSign rfl fun u v _ _ ↦ by cases u <;> cases v <;> first | contradiction | rfl

/-- A sign-preserving graph isomorphism between signed simple graphs `S₁` and `S₂`. -/
structure SignedIso (S₁ : SignedGraph V) (S₂ : SignedGraph W) where
  /-- The underlying isomorphism of ground simple graphs. -/
  toIso : S₁.ground ≃g S₂.ground
  /-- Preservation of edge signs across every adjacent pair of vertices. -/
  map_edgeSign' : ∀ {u v : V} (h : S₁.ground.Adj u v),
    S₂.edgeSign (toIso.map_adj_iff.mpr h) = S₁.edgeSign h

namespace SignedIso

/-- Coercion of a `SignedIso` to its underlying vertex map `V → W`. -/
instance instFunLike {S₁ : SignedGraph V} {S₂ : SignedGraph W} :
    FunLike (SignedIso S₁ S₂) V W where
  coe φ := φ.toIso
  coe_injective φ ψ h := by cases φ; cases ψ; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toIso {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂) :
    (φ.toIso : V → W) = φ := rfl

@[ext] theorem ext {S₁ : SignedGraph V} {S₂ : SignedGraph W} {φ ψ : SignedIso S₁ S₂}
    (h : ∀ v, φ v = ψ v) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- A signed isomorphism preserves and reflects ground-graph adjacency. -/
theorem map_adj_iff {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂) {u v : V} :
    S₂.ground.Adj (φ u) (φ v) ↔ S₁.ground.Adj u v :=
  φ.toIso.map_adj_iff

/-- A signed isomorphism preserves the sign of every edge. -/
theorem map_edgeSign {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂) {u v : V}
    (h : S₁.ground.Adj u v) :
    S₂.edgeSign (φ.map_adj_iff.mpr h) = S₁.edgeSign h :=
  φ.map_edgeSign' h

@[simp, grind =] theorem edgeSign_map {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (φ : SignedIso S₁ S₂) {u v : V} (h : S₂.ground.Adj (φ u) (φ v)) :
    S₂.edgeSign h = S₁.edgeSign (φ.map_adj_iff.mp h) :=
  φ.map_edgeSign' (φ.map_adj_iff.mp h)

/-- Identity signed isomorphism on `S`. -/
@[expose] def refl (S : SignedGraph V) : SignedIso S S := ⟨Iso.refl, fun _ ↦ rfl⟩

@[simp] theorem refl_apply (S : SignedGraph V) (v : V) : SignedIso.refl S v = v := rfl

/-- Inverse of a signed isomorphism `φ : SignedIso S₁ S₂`. -/
@[expose] def symm {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂) :
    SignedIso S₂ S₁ where
  toIso := φ.toIso.symm
  map_edgeSign' {u v} h :=
    (φ.map_edgeSign' (φ.toIso.symm.map_adj_iff.mpr h)).symm.trans
      (S₂.edgeSign_congr (φ.toIso.apply_symm_apply u) (φ.toIso.apply_symm_apply v) _ h)

@[simp] theorem symm_apply_apply {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂)
    (v : V) : φ.symm (φ v) = v := φ.toIso.symm_apply_apply v

@[simp] theorem apply_symm_apply {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂)
    (w : W) : φ (φ.symm w) = w := φ.toIso.apply_symm_apply w

/-- Composition of signed isomorphisms `φ : SignedIso S₁ S₂` and `ψ : SignedIso S₂ S₃`. -/
@[expose] def trans {S₁ : SignedGraph V} {S₂ : SignedGraph W} {S₃ : SignedGraph X}
    (φ : SignedIso S₁ S₂) (ψ : SignedIso S₂ S₃) : SignedIso S₁ S₃ where
  toIso := φ.toIso.trans ψ.toIso
  map_edgeSign' h := (ψ.map_edgeSign' (φ.toIso.map_adj_iff.mpr h)).trans (φ.map_edgeSign' h)

@[simp] theorem trans_apply {S₁ : SignedGraph V} {S₂ : SignedGraph W} {S₃ : SignedGraph X}
    (φ : SignedIso S₁ S₂) (ψ : SignedIso S₂ S₃) (v : V) :
    φ.trans ψ v = ψ (φ v) := rfl

/-- Push a signed isomorphism `φ : SignedIso S₁ S₂` to negated signed graphs `-S₁` and `-S₂`. -/
@[expose] def neg {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂) :
    SignedIso (-S₁) (-S₂) where
  toIso := φ.toIso
  map_edgeSign' h := by simp only [edgeSign_neg, φ.map_edgeSign' h]

@[simp] theorem neg_apply {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂)
    (v : V) : φ.neg v = φ v := rfl

/-- Lift a simple graph isomorphism `f : G ≃g H` to all-positive signed graphs. -/
@[expose] def toAllPos {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    SignedIso G.toAllPos H.toAllPos := ⟨f, fun _ ↦ rfl⟩

@[simp] theorem toAllPos_apply {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (v : V) :
    SignedIso.toAllPos f v = f v := rfl

/-- Transport a signed isomorphism across single-vertex resignings at `v` and `φ v`. -/
@[expose] noncomputable def resign {S₁ : SignedGraph V} {S₂ : SignedGraph W} (φ : SignedIso S₁ S₂)
    (v : V) : SignedIso (S₁.resign v) (S₂.resign (φ v)) where
  toIso := φ.toIso
  map_edgeSign' {x y} h := by
    classical
    rw [S₂.edgeSign_resign (φ v) (φ.toIso.map_adj_iff.mpr h), S₁.edgeSign_resign v h,
      φ.map_edgeSign' h]
    have hinj : Function.Injective φ := φ.toIso.injective
    simp only [coe_toIso, hinj.eq_iff]

end SignedIso

/-- Existence of a sign-preserving graph isomorphism between `S₁` and `S₂`. -/
@[expose] def IsSignedIso (S₁ : SignedGraph V) (S₂ : SignedGraph W) : Prop :=
  Nonempty (SignedIso S₁ S₂)

theorem isSignedIso_def (S₁ : SignedGraph V) (S₂ : SignedGraph W) :
    S₁.IsSignedIso S₂ ↔ Nonempty (SignedIso S₁ S₂) := Iff.rfl

/-- Signed isomorphism is reflexive. -/
@[refl] theorem IsSignedIso.refl (S : SignedGraph V) : S.IsSignedIso S := ⟨.refl S⟩

/-- Signed isomorphism is symmetric. -/
@[symm] theorem IsSignedIso.symm {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (h : S₁.IsSignedIso S₂) : S₂.IsSignedIso S₁ :=
  let ⟨φ⟩ := h; ⟨φ.symm⟩

/-- Signed isomorphism is transitive. -/
theorem IsSignedIso.trans {S₁ : SignedGraph V} {S₂ : SignedGraph W} {S₃ : SignedGraph X}
    (h₁₂ : S₁.IsSignedIso S₂) (h₂₃ : S₂.IsSignedIso S₃) : S₁.IsSignedIso S₃ :=
  let ⟨φ⟩ := h₁₂; let ⟨ψ⟩ := h₂₃; ⟨φ.trans ψ⟩

/-- Signed isomorphism is preserved under global sign negation. -/
theorem IsSignedIso.neg {S₁ : SignedGraph V} {S₂ : SignedGraph W} (h : S₁.IsSignedIso S₂) :
    (-S₁).IsSignedIso (-S₂) :=
  let ⟨φ⟩ := h; ⟨φ.neg⟩

private theorem IsSwitchingEquiv.pushforward_isSignedIso {S₁ S₁' : SignedGraph V}
    {S₂ : SignedGraph W} (hsw : S₁.IsSwitchingEquiv S₁') (hiso : S₁.IsSignedIso S₂) :
    ∃ S₂' : SignedGraph W, S₁'.IsSignedIso S₂' ∧ S₂.IsSwitchingEquiv S₂' := by
  induction hsw with
  | refl => exact ⟨S₂, hiso, .refl S₂⟩
  | tail _ hstep ih =>
    obtain ⟨v, rfl⟩ := hstep; obtain ⟨S₂', ⟨ψ⟩, hsw₂⟩ := ih
    exact ⟨S₂'.resign (ψ v), ⟨ψ.resign v⟩, hsw₂.resign_right (ψ v)⟩

/-- Switching isomorphism between `S₁` and `S₂`: `S₁` is sign-isomorphic to a signed graph `T` on
`W` that is switching-equivalent to `S₂`. -/
@[expose] def IsSwitchingIso (S₁ : SignedGraph V) (S₂ : SignedGraph W) : Prop :=
  ∃ T : SignedGraph W, S₁.IsSignedIso T ∧ T.IsSwitchingEquiv S₂

theorem isSwitchingIso_def (S₁ : SignedGraph V) (S₂ : SignedGraph W) :
    S₁.IsSwitchingIso S₂ ↔ ∃ T : SignedGraph W, S₁.IsSignedIso T ∧ T.IsSwitchingEquiv S₂ := Iff.rfl

/-- Switching isomorphism is reflexive. -/
@[refl] theorem IsSwitchingIso.refl (S : SignedGraph V) : S.IsSwitchingIso S :=
  ⟨S, .refl S, .refl S⟩

/-- Every signed isomorphism induces a switching isomorphism. -/
theorem IsSignedIso.isSwitchingIso {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (h : S₁.IsSignedIso S₂) : S₁.IsSwitchingIso S₂ := ⟨S₂, h, .refl S₂⟩

/-- Every switching equivalence on `V` induces a switching isomorphism. -/
theorem IsSwitchingEquiv.isSwitchingIso {S₁ S₂ : SignedGraph V} (h : S₁.IsSwitchingEquiv S₂) :
    S₁.IsSwitchingIso S₂ := ⟨S₁, .refl S₁, h⟩

/-- Switching isomorphism is symmetric. -/
@[symm] theorem IsSwitchingIso.symm {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (h : S₁.IsSwitchingIso S₂) : S₂.IsSwitchingIso S₁ := by
  obtain ⟨T, hiso, hsw⟩ := h
  obtain ⟨T', hiso', hsw'⟩ := hsw.pushforward_isSignedIso hiso.symm
  exact ⟨T', hiso', hsw'.symm⟩

/-- Switching isomorphism is transitive. -/
theorem IsSwitchingIso.trans {S₁ : SignedGraph V} {S₂ : SignedGraph W} {S₃ : SignedGraph X}
    (h₁₂ : S₁.IsSwitchingIso S₂) (h₂₃ : S₂.IsSwitchingIso S₃) : S₁.IsSwitchingIso S₃ := by
  obtain ⟨T₂, hiso₁₂, hsw₁₂⟩ := h₁₂; obtain ⟨T₃, hiso₂₃, hsw₂₃⟩ := h₂₃
  obtain ⟨T₃', hiso₂₃', hsw₃⟩ := hsw₁₂.symm.pushforward_isSignedIso hiso₂₃
  exact ⟨T₃', hiso₁₂.trans hiso₂₃', hsw₃.symm.trans hsw₂₃⟩

/-- Global sign negation preserves switching isomorphism. -/
theorem IsSwitchingIso.neg {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (h : S₁.IsSwitchingIso S₂) : (-S₁).IsSwitchingIso (-S₂) := by
  obtain ⟨T, hiso, hsw⟩ := h; exact ⟨-T, hiso.neg, hsw.neg⟩

/-- Switching-isomorphic signed simple graphs have isomorphic ground simple graphs. -/
theorem IsSwitchingIso.ground_nonempty_iso {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (h : S₁.IsSwitchingIso S₂) : Nonempty (S₁.ground ≃g S₂.ground) := by
  obtain ⟨_, ⟨φ⟩, hsw⟩ := h; exact ⟨hsw.ground_eq ▸ φ.toIso⟩

/-- A signed simple graph `S` is sign-symmetric if `S` is switching-isomorphic to its global
negation `-S`. -/
@[expose] def IsSignSymmetric (S : SignedGraph V) : Prop := S.IsSwitchingIso (-S)

theorem isSignSymmetric_def (S : SignedGraph V) :
    S.IsSignSymmetric ↔ S.IsSwitchingIso (-S) := Iff.rfl

/-- Sign-symmetry is invariant under switching isomorphism. -/
theorem IsSwitchingIso.isSignSymmetric_iff {S₁ : SignedGraph V} {S₂ : SignedGraph W}
    (h : S₁.IsSwitchingIso S₂) : S₁.IsSignSymmetric ↔ S₂.IsSignSymmetric :=
  ⟨fun h₁ ↦ h.symm.trans (h₁.trans h.neg), fun h₂ ↦ h.trans (h₂.trans h.symm.neg)⟩

end OperationsAndIso

/-! ### 4. Adjacency Matrix, Characteristic Polynomial, and Spectrum Definitions -/

section AdjMatrix

variable {V : Type*}

/-- The signed adjacency matrix of `S` with entries in a ring `R`, equal to `(S.edgeSign h : R)` on
adjacent vertex pairs `u ~ v` and `0` otherwise. -/
@[expose] noncomputable def adjMatrix (S : SignedGraph V) (R : Type*) [Ring R] : Matrix V V R :=
  Matrix.of fun u v ↦ by classical exact if h : S.ground.Adj u v then (S.edgeSign h : R) else 0

theorem adjMatrix_def (S : SignedGraph V) (R : Type*) [Ring R] :
    S.adjMatrix R =
      Matrix.of fun u v ↦ by
        classical exact if h : S.ground.Adj u v then (S.edgeSign h : R) else 0 := rfl

@[simp, grind =] theorem adjMatrix_apply_of_adj (S : SignedGraph V) (R : Type*) [Ring R]
    {u v : V} (h : S.ground.Adj u v) : S.adjMatrix R u v = (S.edgeSign h : R) := by
  classical simp [adjMatrix_def, h]

@[simp, grind =] theorem adjMatrix_apply_of_not_adj (S : SignedGraph V) (R : Type*) [Ring R]
    {u v : V} (h : ¬S.ground.Adj u v) : S.adjMatrix R u v = 0 := by
  classical simp [adjMatrix_def, h]

/-- Diagonal entries of a signed adjacency matrix vanish because the ground simple graph is
loopless. -/
@[grind =] theorem adjMatrix_apply_self (S : SignedGraph V) (R : Type*) [Ring R] (v : V) :
    S.adjMatrix R v v = 0 :=
  S.adjMatrix_apply_of_not_adj R (S.ground.loopless.irrefl v)

@[simp] theorem transpose_adjMatrix (S : SignedGraph V) (R : Type*) [Ring R] :
    (S.adjMatrix R)ᵀ = S.adjMatrix R := by
  ext u v; by_cases h : S.ground.Adj v u
  · rw [Matrix.transpose_apply, S.adjMatrix_apply_of_adj R h, S.adjMatrix_apply_of_adj R h.symm,
      edgeSign_symm]
  · simp [h, show ¬S.ground.Adj u v from fun huv ↦ h huv.symm]

/-- The signed adjacency matrix of `S` over any ring `R` is symmetric. -/
@[simp] theorem isSymm_adjMatrix (S : SignedGraph V) (R : Type*) [Ring R] :
    (S.adjMatrix R).IsSymm := S.transpose_adjMatrix R

/-- Over `ℝ`, the signed adjacency matrix of `S` is Hermitian. -/
theorem isHermitian_adjMatrix_real (S : SignedGraph V) : (S.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (S.isSymm_adjMatrix ℝ)

@[simp] theorem adjMatrix_neg (S : SignedGraph V) (R : Type*) [Ring R] :
    (-S).adjMatrix R = -S.adjMatrix R := by
  ext u v; by_cases h : S.ground.Adj u v
  · rw [Matrix.neg_apply, (-S).adjMatrix_apply_of_adj R h, S.adjMatrix_apply_of_adj R h,
      edgeSign_neg, Units.val_neg, Int.cast_neg]
  · simp [h]

@[simp] theorem adjMatrix_toAllPos (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Ring R] :
    G.toAllPos.adjMatrix R = G.adjMatrix R := by
  ext u v; by_cases h : G.Adj u v
  · rw [G.toAllPos.adjMatrix_apply_of_adj R h]; simp [h]
  · simp [h]

@[simp] theorem adjMatrix_toAllNeg (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Ring R] :
    G.toAllNeg.adjMatrix R = -G.adjMatrix R := by
  rw [← neg_toAllPos, adjMatrix_neg, adjMatrix_toAllPos]

/-- Applying any ring homomorphism entrywise to `S.adjMatrix R` yields `S.adjMatrix R'`. -/
theorem map_adjMatrix {R R' F : Type*} [Ring R] [Ring R'] [FunLike F R R'] [RingHomClass F R R']
    (S : SignedGraph V) (f : F) :
    (S.adjMatrix R).map f = S.adjMatrix R' := by
  ext u v; by_cases h : S.ground.Adj u v <;> simp [h]

/-- Potential switching by `η : V → ℤˣ` conjugates `S.adjMatrix R` by the diagonal `±1` matrix
`Matrix.diagonal (fun x ↦ (η x : R))`. -/
theorem adjMatrix_switchBy [Fintype V] [DecidableEq V] (S : SignedGraph V) (η : V → ℤˣ)
    (R : Type*) [Ring R] :
    (S.switchBy η).adjMatrix R =
      Matrix.diagonal (fun x ↦ (η x : R)) * S.adjMatrix R *
        Matrix.diagonal (fun x ↦ (η x : R)) := by
  ext u v; by_cases h : S.ground.Adj u v
  · rw [(S.switchBy η).adjMatrix_apply_of_adj R h, S.edgeSign_switchBy η h]
    simp [h]
  · simp [h]

end AdjMatrix

section Spectrum

variable {V W : Type*}

/-- Characteristic polynomial `det(X I - A(S))` of a finite signed simple graph `S` over a
commutative ring `R`. -/
@[expose] noncomputable def charpolyRing (S : SignedGraph V) (R : Type*) [CommRing R] [Fintype V] :
    Polynomial R := by
  classical exact (S.adjMatrix R).charpoly

theorem charpolyRing_def (S : SignedGraph V) (R : Type*) [CommRing R] [Fintype V] :
    S.charpolyRing R = by classical exact (S.adjMatrix R).charpoly := rfl

/-- Identification of `S.charpolyRing R` with `(S.adjMatrix R).charpoly` for any `DecidableEq V`
instance. -/
theorem charpolyRing_eq_charpoly (S : SignedGraph V) (R : Type*) [CommRing R] [Fintype V]
    [DecidableEq V] :
    S.charpolyRing R = (S.adjMatrix R).charpoly := by
  rw [charpolyRing_def]; congr

/-- Real adjacency characteristic polynomial `S.charpolyRing ℝ` of a finite signed simple graph
`S`. -/
@[expose] noncomputable def charpoly (S : SignedGraph V) [Fintype V] : Polynomial ℝ :=
  S.charpolyRing ℝ

theorem charpoly_def (S : SignedGraph V) [Fintype V] : S.charpoly = S.charpolyRing ℝ := rfl

/-- Identification of `S.charpoly` with `(S.adjMatrix ℝ).charpoly` for any `DecidableEq V`
instance. -/
theorem charpoly_eq_charpoly (S : SignedGraph V) [Fintype V] [DecidableEq V] :
    S.charpoly = (S.adjMatrix ℝ).charpoly := S.charpolyRing_eq_charpoly ℝ

/-- Compatibility of `charpolyRing` with ring homomorphisms `f : R →+* R'`. -/
theorem charpolyRing_map {R R' : Type*} [CommRing R] [CommRing R'] [Fintype V]
    (S : SignedGraph V) (f : R →+* R') :
    (S.charpolyRing R).map f = S.charpolyRing R' := by
  classical rw [charpolyRing_def, charpolyRing_def, ← Matrix.charpoly_map, S.map_adjMatrix f]

/-- `S.charpolyRing R` is monic over every commutative ring `R`. -/
theorem monic_charpolyRing (S : SignedGraph V) (R : Type*) [CommRing R] [Fintype V] :
    (S.charpolyRing R).Monic := by
  classical rw [charpolyRing_def]; exact (S.adjMatrix R).charpoly_monic

/-- `S.charpoly` is monic. -/
theorem monic_charpoly (S : SignedGraph V) [Fintype V] : S.charpoly.Monic :=
  S.monic_charpolyRing ℝ

/-- Over any nontrivial commutative ring `R`, `S.charpolyRing R` has degree `Fintype.card V`. -/
@[simp] theorem natDegree_charpolyRing (S : SignedGraph V) (R : Type*) [CommRing R] [Nontrivial R]
    [Fintype V] :
    (S.charpolyRing R).natDegree = Fintype.card V := by
  classical rw [charpolyRing_def]; exact (S.adjMatrix R).charpoly_natDegree_eq_dim

/-- `S.charpoly` has degree `Fintype.card V`. -/
@[simp] theorem natDegree_charpoly (S : SignedGraph V) [Fintype V] :
    S.charpoly.natDegree = Fintype.card V := S.natDegree_charpolyRing ℝ

/-- On an all-positive signed graph `G.toAllPos`, `charpolyRing` agrees with the characteristic
polynomial of `G.adjMatrix R`. -/
@[simp] theorem charpolyRing_toAllPos (G : SimpleGraph V) (R : Type*) [CommRing R] [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    G.toAllPos.charpolyRing R = (G.adjMatrix R).charpoly := by
  rw [charpolyRing_eq_charpoly, adjMatrix_toAllPos]

/-- On an all-positive signed graph `G.toAllPos`, `charpoly` agrees with the real characteristic
polynomial of `G.adjMatrix ℝ`. -/
@[simp] theorem charpoly_toAllPos (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.toAllPos.charpoly = (G.adjMatrix ℝ).charpoly := charpolyRing_toAllPos G ℝ

/-- Multiset of real eigenvalues of `S`, defined as the real roots of `S.charpoly` counted with
algebraic multiplicity. -/
@[expose] noncomputable def spectrumMultiset (S : SignedGraph V) [Fintype V] : Multiset ℝ :=
  S.charpoly.roots

theorem spectrumMultiset_def (S : SignedGraph V) [Fintype V] :
    S.spectrumMultiset = S.charpoly.roots := rfl

/-- Algebraic multiplicity of `μ : ℝ` in the real adjacency spectrum of `S`. -/
@[expose] noncomputable def eigenvalueMultiplicity (S : SignedGraph V) [Fintype V] (μ : ℝ) : ℕ :=
  S.spectrumMultiset.count μ

theorem eigenvalueMultiplicity_def (S : SignedGraph V) [Fintype V] (μ : ℝ) :
    S.eigenvalueMultiplicity μ = S.spectrumMultiset.count μ := rfl

/-- Two finite signed simple graphs are cospectral if their real eigenvalue multisets coincide. -/
@[expose] def AreCospectral (S₁ : SignedGraph V) (S₂ : SignedGraph W) [Fintype V] [Fintype W] :
    Prop :=
  S₁.spectrumMultiset = S₂.spectrumMultiset

theorem areCospectral_def (S₁ : SignedGraph V) (S₂ : SignedGraph W) [Fintype V] [Fintype W] :
    S₁.AreCospectral S₂ ↔ S₁.spectrumMultiset = S₂.spectrumMultiset := Iff.rfl

/-- A finite signed simple graph has symmetric spectrum if every `μ : ℝ` has the same multiplicity
as `-μ` in `S.spectrumMultiset`. -/
@[expose] def HasSymmetricSpectrum (S : SignedGraph V) [Fintype V] : Prop :=
  ∀ μ : ℝ, S.spectrumMultiset.count μ = S.spectrumMultiset.count (-μ)

theorem hasSymmetricSpectrum_def (S : SignedGraph V) [Fintype V] :
    S.HasSymmetricSpectrum ↔ ∀ μ : ℝ, S.spectrumMultiset.count μ = S.spectrumMultiset.count (-μ) :=
  Iff.rfl

/-- `S` has symmetric spectrum if and only if `S.spectrumMultiset` is invariant under `Neg.neg`. -/
theorem hasSymmetricSpectrum_iff_map_neg (S : SignedGraph V) [Fintype V] :
    S.HasSymmetricSpectrum ↔ S.spectrumMultiset.map Neg.neg = S.spectrumMultiset := by
  rw [hasSymmetricSpectrum_def, Multiset.ext]
  refine forall_congr' fun μ ↦ ?_
  have hcount :
      (S.spectrumMultiset.map Neg.neg).count μ = S.spectrumMultiset.count (-μ) := by
    simpa only [neg_neg] using
      Multiset.count_map_eq_count' Neg.neg S.spectrumMultiset neg_injective (-μ)
  rw [hcount, eq_comm]

end Spectrum

/-! ### 5. Concrete Switching and Sign-Symmetry Witnesses on `Fin 2` and `Fin 3` -/

/-- Resigning the all-positive `K₂` on `Fin 2` at vertex `0` produces the all-negative `K₂`. -/
theorem resign_zero_toAllPos_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).toAllPos).resign 0 = (⊤ : SimpleGraph (Fin 2)).toAllNeg := by
  refine ext_edgeSign rfl fun u v h₁ h₂ ↦ ?_
  fin_cases u <;> fin_cases v <;> dsimp at h₁ h₂ ⊢
  · exact absurd rfl h₁.ne
  · rw [edgeSign_resign_left _ h₁, edgeSign_toAllPos _ h₁, edgeSign_toAllNeg _ h₂]
  · rw [edgeSign_resign_right _ h₁, edgeSign_toAllPos _ h₁, edgeSign_toAllNeg _ h₂]
  · exact absurd rfl h₁.ne

/-- On `Fin 2`, the all-positive complete graph `K₂` is switching-equivalent to the all-negative
complete graph `-K₂`. -/
theorem isSwitchingEquiv_toAllPos_toAllNeg_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).toAllPos).IsSwitchingEquiv ((⊤ : SimpleGraph (Fin 2)).toAllNeg) := by
  rw [← resign_zero_toAllPos_top_fin_two]; exact isSwitchingEquiv_resign _ 0

/-- On `Fin 2`, the all-positive complete graph `K₂` is sign-symmetric. -/
theorem isSignSymmetric_toAllPos_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).toAllPos).IsSignSymmetric := by
  rw [isSignSymmetric_def, neg_toAllPos]
  exact isSwitchingEquiv_toAllPos_toAllNeg_top_fin_two.isSwitchingIso

/-- On `Fin 3`, the all-positive triangle `+K₃` is not switching-equivalent to the all-negative
triangle `-K₃` (since an odd cycle changes the product of its edge signs by `1` under any vertex
potential). -/
theorem not_isSwitchingEquiv_toAllPos_toAllNeg_top_fin_three :
    ¬((⊤ : SimpleGraph (Fin 3)).toAllPos).IsSwitchingEquiv
      ((⊤ : SimpleGraph (Fin 3)).toAllNeg) := by
  intro h
  obtain ⟨_, η, hη⟩ := h.exists_potential
  have ha01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have ha12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have ha20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
  have h01 : η 0 * η 1 = -1 := by
    simpa [edgeSign_toAllNeg _ ha01, edgeSign_toAllPos _ ha01] using (hη ha01 ha01).symm
  have h12 : η 1 * η 2 = -1 := by
    simpa [edgeSign_toAllNeg _ ha12, edgeSign_toAllPos _ ha12] using (hη ha12 ha12).symm
  have h20 : η 2 * η 0 = -1 := by
    simpa [edgeSign_toAllNeg _ ha20, edgeSign_toAllPos _ ha20] using (hη ha20 ha20).symm
  have hprod : (η 0 * η 1) * (η 1 * η 2) * (η 2 * η 0) = (-1 : ℤˣ) * (-1) * (-1) := by
    rw [h01, h12, h20]
  have hsq : (η 0 * η 1) * (η 1 * η 2) * (η 2 * η 0) = 1 := by
    calc (η 0 * η 1) * (η 1 * η 2) * (η 2 * η 0)
      _ = (η 0 * η 0) * (η 1 * η 1) * (η 2 * η 2) := by ac_rfl
      _ = 1 := by simp [Int.units_mul_self]
  rw [hsq] at hprod
  exact absurd (congrArg Units.val hprod) (by decide)

/-- On `Fin 3`, the all-positive triangle `+K₃` is not sign-symmetric. -/
theorem not_isSignSymmetric_toAllPos_top_fin_three :
    ¬((⊤ : SimpleGraph (Fin 3)).toAllPos).IsSignSymmetric := by
  rintro ⟨T, ⟨φ⟩, hsw⟩
  rw [neg_toAllPos] at hsw
  have hT : T = (⊤ : SimpleGraph (Fin 3)).toAllPos := by
    refine ext_edgeSign hsw.ground_eq fun u v h₁ _ ↦ ?_
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj (φ.symm u) (φ.symm v) :=
      φ.symm.map_adj_iff.mpr h₁
    have hsign := φ.map_edgeSign hadj
    rw [edgeSign_toAllPos _ hadj] at hsign
    exact (T.edgeSign_congr (φ.apply_symm_apply u).symm (φ.apply_symm_apply v).symm h₁ _).trans
      hsign
  rw [hT] at hsw
  exact not_isSwitchingEquiv_toAllPos_toAllNeg_top_fin_three hsw

end SignedGraph

end SimpleGraph
