module

public import PaperLib.Combinatorics.Digraph.OrientedPathCycle
public import PaperLib.Combinatorics.Digraph.ShortCycle
public import PaperLib.Combinatorics.Digraph.Subgraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Canonical Oriented Path, Antipath, and Oriented/Antidirected Tree Conjectures

This module provides canonical `Prop` predicates for the major open conjectures on oriented paths,
antipaths, oriented trees, and antidirected trees in finite (and, for Burr's conjecture, arbitrary
possibly infinite) oriented graphs, together with cross-universe finite-type equivalences,
elementary implications, and directed cycle blowup tightness witnesses:

1. **Stein's oriented path conjecture (`Digraph.SteinOrientedPathConjecture`)**:
   for every integer `k ≥ 1`, every finite oriented digraph `G` with `δ^±(G) > k / 2` contains a
   copy of every oriented path of length `k` (`Digraph.IsOrientedPath`).
2. **Stein's antipath conjecture (`Digraph.SteinAntipathConjecture`) and pseudo-semidegree
   variant (`Digraph.SteinPseudoSemidegreeAntipathConjecture`)**:
   for every `k ≥ 1`, every finite oriented digraph `G` with `δ^±(G) > k / 2` (respectively,
   `minPseudoSemidegree(G) > k / 2`) contains both antipaths of length `k` (equivalently, some
   antipath of length `k`, via six-copy double cover).
3. **Addario-Berry–Havet–Linhares Sales–Reed–Thomassé antidirected tree conjecture
   (`Digraph.AddarioBerryAntidirectedTreeConjecture`)**:
   for every integer `k ≥ 1`, every finite oriented digraph `G` on `n` vertices with strictly more
   than `(k - 1) * n` arcs contains every antidirected tree with `k` arcs.
4. **Burr's oriented tree conjecture (`Digraph.BurrOrientedTreeConjecture`)**:
   for every integer `k ≥ 1`, every `2k`-chromatic oriented digraph (on an arbitrary, possibly
   infinite vertex type `V : Type u` with `2 * k ≤ (G.toSimpleGraphInclusive).chromaticNumber`)
   contains every oriented tree with `k` arcs.
5. **Tightness witnesses**:
   `Digraph.directedCycleBlowup_tight_for_antipath`, witnessing that for all `ℓ ≥ 3` and `b ≥ 1`,
   `directedCycleBlowup ℓ b` is oriented with `minSemidegree = b` yet contains no antipath of
   length `2 * b`.

## Main declarations

- `Digraph.minPseudoSemidegree` (canonical definition matching `minSemidegree`)
- `Digraph.antipathDirs`, `Digraph.antipath`
- `Digraph.SteinOrientedPathConjecture`, `Digraph.steinOrientedPathConjecture_iff_fintype`
- `Digraph.SteinAntipathConjecture`, `Digraph.steinAntipathConjecture_iff_fintype`
- `Digraph.SteinPseudoSemidegreeAntipathConjecture`,
  `Digraph.steinPseudoSemidegreeAntipathConjecture_iff_fintype`
- `Digraph.AddarioBerryAntidirectedTreeConjecture`,
  `Digraph.addarioBerryAntidirectedTreeConjecture_iff_fintype`
- `Digraph.BurrOrientedTreeConjecture`, `Digraph.burrOrientedTreeConjecture_iff_fintype`
- `Digraph.not_containsCopy_antipath_directedCycleBlowup`
- `Digraph.directedCycleBlowup_tight_for_antipath`

## References

* Andrzej Grzesik, Marek Skrzypczyk, *Antidirected paths in oriented graphs*, arXiv:2506.11866
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### Section 1: Canonical Antipath, Tree, and Pseudo-Semidegree Predicates -/

section CanonicalPredicates

/-- Alternating Boolean direction tuple of length `k` starting with `b`. -/
def antipathDirs (b : Bool) (k : ℕ) : Fin k → Bool :=
  fun i ↦ if i.val % 2 = 0 then b else !b

/-- Definitional unfolding of `Digraph.antipathDirs`. -/
lemma antipathDirs_def (b : Bool) (k : ℕ) :
    antipathDirs b k = fun i ↦ if i.val % 2 = 0 then b else !b := rfl

/-- Evaluation of `Digraph.antipathDirs`. -/
@[simp, grind =] theorem antipathDirs_apply (b : Bool) (k : ℕ) (i : Fin k) :
    antipathDirs b k i = if i.val % 2 = 0 then b else !b := rfl

/-- Canonical antipath on `Fin (k + 1)` starting with arc direction `b`. -/
def antipath (b : Bool) (k : ℕ) : Digraph (Fin (k + 1)) :=
  orientedPath k (antipathDirs b k)

/-- Definitional unfolding of `Digraph.antipath`. -/
lemma antipath_def (b : Bool) (k : ℕ) :
    antipath b k = orientedPath k (antipathDirs b k) := rfl

/-- Every `Digraph.antipath b k` is an oriented path. -/
theorem isOrientedPath_antipath (b : Bool) (k : ℕ) : (antipath b k).IsOrientedPath :=
  isOrientedPath_orientedPath k (antipathDirs b k)

/-- Every `Digraph.antipath b k` is anti-directed. -/
theorem isAntiDirected_antipath (b : Bool) (k : ℕ) : (antipath b k).IsAntiDirected := by
  rw [antipath_def, isAntiDirected_orientedPath_iff]
  intro i hi
  simp only [antipathDirs_apply]
  by_cases hev : i % 2 = 0
  · have hodd : (i + 1) % 2 ≠ 0 := by omega
    simp [hev, hodd]
  · have hev' : (i + 1) % 2 = 0 := by omega
    simp [hev, hev']

/-- Inclusive oriented-tree predicate (`D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree`) matching
`Digraph.IsOrientedTree` without colliding on duplicate `RootedForest` declarations. -/
def IsInclusiveOrientedTree {U : Type*} (T : Digraph U) : Prop :=
  T.IsOriented ∧ T.toSimpleGraphInclusive.IsTree

/-- Definitional unfolding of `Digraph.IsInclusiveOrientedTree`. -/
lemma isInclusiveOrientedTree_def {U : Type*} (T : Digraph U) :
    IsInclusiveOrientedTree T = (T.IsOriented ∧ T.toSimpleGraphInclusive.IsTree) := rfl

/-- Logical characterization of `Digraph.IsInclusiveOrientedTree`. -/
@[grind =] theorem isInclusiveOrientedTree_iff {U : Type*} {T : Digraph U} :
    IsInclusiveOrientedTree T ↔ T.IsOriented ∧ T.toSimpleGraphInclusive.IsTree := .rfl

/-- Inclusive antidirected-tree predicate: an oriented tree whose arcs are anti-directed. -/
def IsInclusiveAntidirectedTree {U : Type*} (T : Digraph U) : Prop :=
  IsInclusiveOrientedTree T ∧ T.IsAntiDirected

/-- Definitional unfolding of `Digraph.IsInclusiveAntidirectedTree`. -/
lemma isInclusiveAntidirectedTree_def {U : Type*} (T : Digraph U) :
    IsInclusiveAntidirectedTree T = (IsInclusiveOrientedTree T ∧ T.IsAntiDirected) := rfl

/-- Logical characterization of `Digraph.IsInclusiveAntidirectedTree`. -/
@[grind =] theorem isInclusiveAntidirectedTree_iff {U : Type*} {T : Digraph U} :
    IsInclusiveAntidirectedTree T ↔ IsInclusiveOrientedTree T ∧ T.IsAntiDirected := .rfl

/-- Predicate expressing that `d : ℕ` is a valid pseudo-semidegree lower bound on `D`: every
vertex has out-degree either `0` or at least `d`, and in-degree either `0` or at least `d`. -/
def HasPseudoSemidegreeAtLeast {V : Type*} [Fintype V] (D : Digraph V) (d : ℕ) : Prop :=
  ∀ v : V, (D.outDegree v = 0 ∨ d ≤ D.outDegree v) ∧ (D.inDegree v = 0 ∨ d ≤ D.inDegree v)

/-- Definitional unfolding of `Digraph.HasPseudoSemidegreeAtLeast`. -/
lemma hasPseudoSemidegreeAtLeast_def {V : Type*} [Fintype V] (D : Digraph V) (d : ℕ) :
    HasPseudoSemidegreeAtLeast D d =
      ∀ v : V, (D.outDegree v = 0 ∨ d ≤ D.outDegree v) ∧ (D.inDegree v = 0 ∨ d ≤ D.inDegree v) :=
  rfl

/-- Logical characterization of `Digraph.HasPseudoSemidegreeAtLeast`. -/
@[simp, grind =] theorem hasPseudoSemidegreeAtLeast_iff {V : Type*} [Fintype V] {D : Digraph V}
    {d : ℕ} :
    HasPseudoSemidegreeAtLeast D d ↔
      ∀ v : V, (D.outDegree v = 0 ∨ d ≤ D.outDegree v) ∧ (D.inDegree v = 0 ∨ d ≤ D.inDegree v) :=
  .rfl

/-- The **minimum pseudo-semidegree** `minPseudoSemidegree D` (`0` if `D = ⊥`, else the largest
`d : ℕ` such that every vertex has `outDegree v = 0 ∨ d ≤ outDegree v` and
`inDegree v = 0 ∨ d ≤ inDegree v`). -/
noncomputable def minPseudoSemidegree {V : Type*} [Fintype V] (D : Digraph V) : ℕ := by
  classical
  exact if D = ⊥ then 0 else sSup {d : ℕ | HasPseudoSemidegreeAtLeast D d}

/-- For `D = ⊥`, `minPseudoSemidegree D = 0`. -/
@[simp] theorem minPseudoSemidegree_bot {V : Type*} [Fintype V] :
    minPseudoSemidegree (⊥ : Digraph V) = 0 := by
  simp [minPseudoSemidegree]

private theorem hasPseudoSemidegreeAtLeast_bddAbove {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D ≠ ⊥) : BddAbove {d : ℕ | HasPseudoSemidegreeAtLeast D d} := by
  have hex : ∃ u v : V, D.Adj u v := by
    by_contra hnone
    push Not at hnone
    apply hD
    ext u v
    exact ⟨fun h ↦ absurd h (hnone u v), False.elim⟩
  obtain ⟨u, v, huv⟩ := hex
  refine ⟨D.outDegree u, fun d hd ↦ ?_⟩
  rcases (hd u).1 with h0 | hle
  · exact absurd (outDegree_pos_iff.mpr ⟨v, huv⟩) (by omega)
  · exact hle

private theorem hasPseudoSemidegreeAtLeast_nonempty {V : Type*} [Fintype V] (D : Digraph V) :
    {d : ℕ | HasPseudoSemidegreeAtLeast D d}.Nonempty :=
  ⟨0, fun _ ↦ ⟨.inr (Nat.zero_le _), .inr (Nat.zero_le _)⟩⟩

/-- When `D ≠ ⊥`, `d ≤ minPseudoSemidegree D ↔ HasPseudoSemidegreeAtLeast D d`. -/
theorem le_minPseudoSemidegree_iff {V : Type*} [Fintype V] {D : Digraph V} (hD : D ≠ ⊥)
    {d : ℕ} :
    d ≤ minPseudoSemidegree D ↔ HasPseudoSemidegreeAtLeast D d := by
  classical
  have hdef : minPseudoSemidegree D = sSup {m : ℕ | HasPseudoSemidegreeAtLeast D m} := by
    simp [minPseudoSemidegree, hD]
  rw [hdef]
  constructor
  · intro hle v
    have hmem := Nat.sSup_mem (hasPseudoSemidegreeAtLeast_nonempty D)
      (hasPseudoSemidegreeAtLeast_bddAbove hD)
    rcases (hmem v).1 with h0 | hdeg
    · exact ⟨.inl h0, (hmem v).2.imp id (hle.trans ·)⟩
    · exact ⟨.inr (hle.trans hdeg), (hmem v).2.imp id (hle.trans ·)⟩
  · intro hd
    exact le_csSup (hasPseudoSemidegreeAtLeast_bddAbove hD) hd

/-- `D.minSemidegree ≤ D.minPseudoSemidegree` for every finite digraph `D`. -/
theorem minSemidegree_le_minPseudoSemidegree {V : Type*} [Fintype V] (D : Digraph V) :
    D.minSemidegree ≤ D.minPseudoSemidegree := by
  by_cases hD : D = ⊥
  · subst hD; simp
  · rw [le_minPseudoSemidegree_iff hD]
    intro v
    exact ⟨.inr (D.minSemidegree_le_outDegree v), .inr (D.minSemidegree_le_inDegree v)⟩

end CanonicalPredicates

/-! ### Section 2: Canonical Open Conjecture Predicates -/

section OpenConjectures

private lemma iso_isAntiDirected_iff {V₁ : Type*} {V₂ : Type*}
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) :
    D₁.IsAntiDirected ↔ D₂.IsAntiDirected := by
  refine ⟨fun h x y z ⟨hxy, hyz⟩ ↦ ?_,
    fun h u v w ⟨huv, hvw⟩ ↦ h (φ u) (φ v) (φ w)
      ⟨φ.map_rel_iff.mpr huv, φ.map_rel_iff.mpr hvw⟩⟩
  obtain ⟨u, rfl⟩ := φ.surjective x
  obtain ⟨v, rfl⟩ := φ.surjective y
  obtain ⟨w, rfl⟩ := φ.surjective z
  exact h u v w ⟨φ.map_rel_iff.mp hxy, φ.map_rel_iff.mp hyz⟩

private def iso_toSimpleGraphInclusive {V₁ : Type*} {V₂ : Type*}
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) :
    D₁.toSimpleGraphInclusive ≃g D₂.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {u v} ↦ by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨fun heq ↦ hne (congrArg φ heq), ?_⟩
      rcases h with huv | hvu
      · exact .inl (φ.map_rel_iff.mp huv)
      · exact .inr (φ.map_rel_iff.mp hvu)
    · rintro ⟨hne, h⟩
      refine ⟨fun heq ↦ hne (φ.injective heq), ?_⟩
      rcases h with huv | hvu
      · exact .inl (φ.map_rel_iff.mpr huv)
      · exact .inr (φ.map_rel_iff.mpr hvu)

private lemma iso_isInclusiveOrientedTree_iff {V₁ : Type*} {V₂ : Type*}
    {T₁ : Digraph V₁} {T₂ : Digraph V₂} (φ : T₁.Iso T₂) :
    IsInclusiveOrientedTree T₁ ↔ IsInclusiveOrientedTree T₂ :=
  and_congr φ.isOriented_iff (iso_toSimpleGraphInclusive φ).isTree_iff

private lemma iso_isInclusiveAntidirectedTree_iff {V₁ : Type*} {V₂ : Type*}
    {T₁ : Digraph V₁} {T₂ : Digraph V₂} (φ : T₁.Iso T₂) :
    IsInclusiveAntidirectedTree T₁ ↔ IsInclusiveAntidirectedTree T₂ :=
  and_congr (iso_isInclusiveOrientedTree_iff φ) (iso_isAntiDirected_iff φ)

private lemma iso_hasPseudoSemidegreeAtLeast_iff {V₁ : Type*} {V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) (d : ℕ) :
    HasPseudoSemidegreeAtLeast D₁ d ↔ HasPseudoSemidegreeAtLeast D₂ d := by
  refine ⟨fun h w ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective w
    simpa [φ.outDegree_eq u, φ.inDegree_eq u] using h u
  · simpa [φ.outDegree_eq u, φ.inDegree_eq u] using h (φ u)

private lemma iso_eq_bot_iff {V₁ : Type*} {V₂ : Type*}
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) :
    D₁ = ⊥ ↔ D₂ = ⊥ := by
  constructor
  · rintro rfl
    ext x y
    obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    exact ⟨fun h ↦ (φ.map_rel_iff.mp h).elim, False.elim⟩
  · rintro rfl
    ext u v
    exact ⟨fun h ↦ (φ.map_rel_iff.mpr h).elim, False.elim⟩

private lemma iso_minPseudoSemidegree_eq {V₁ : Type*} {V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) :
    minPseudoSemidegree D₁ = minPseudoSemidegree D₂ := by
  by_cases h₁ : D₁ = ⊥
  · have h₂ : D₂ = ⊥ := (iso_eq_bot_iff φ).mp h₁
    simp [h₁, h₂]
  · have h₂ : D₂ ≠ ⊥ := fun h ↦ h₁ ((iso_eq_bot_iff φ).mpr h)
    apply le_antisymm
    · rw [le_minPseudoSemidegree_iff h₂, ← iso_hasPseudoSemidegreeAtLeast_iff φ]
      exact (le_minPseudoSemidegree_iff h₁).mp le_rfl
    · rw [le_minPseudoSemidegree_iff h₁, iso_hasPseudoSemidegreeAtLeast_iff φ]
      exact (le_minPseudoSemidegree_iff h₂).mp le_rfl

/-- **Stein's Oriented Path Conjecture** (Stein 2020): for every integer `k ≥ 1`, every finite
oriented digraph `G` with `(k : ℝ) / 2 < G.minSemidegree` contains a copy of every oriented path
`P` of length `k`. -/
def SteinOrientedPathConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (n : ℕ) (G : Digraph (Fin n)),
      G.IsOriented → (k : ℝ) / 2 < (G.minSemidegree : ℝ) →
        ∀ P : Digraph (Fin (k + 1)), P.IsOrientedPath → P.ContainsCopy G

/-- Definitional unfolding of `Digraph.SteinOrientedPathConjecture`. -/
lemma steinOrientedPathConjecture_def :
    SteinOrientedPathConjecture =
      (∀ k : ℕ, 1 ≤ k →
        ∀ (n : ℕ) (G : Digraph (Fin n)),
          G.IsOriented → (k : ℝ) / 2 < (G.minSemidegree : ℝ) →
            ∀ P : Digraph (Fin (k + 1)), P.IsOrientedPath → P.ContainsCopy G) := rfl

/-- Logical characterization of `Digraph.SteinOrientedPathConjecture`. -/
theorem steinOrientedPathConjecture_iff :
    SteinOrientedPathConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (n : ℕ) (G : Digraph (Fin n)),
          G.IsOriented → (k : ℝ) / 2 < (G.minSemidegree : ℝ) →
            ∀ P : Digraph (Fin (k + 1)), P.IsOrientedPath → P.ContainsCopy G := .rfl

/-- `SteinOrientedPathConjecture` is equivalent to the same statement quantified over arbitrary
finite vertex types in any universes `u` and `v`. -/
theorem steinOrientedPathConjecture_iff_fintype.{u, v} :
    SteinOrientedPathConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (V : Type u) [Fintype V] (G : Digraph V),
          G.IsOriented → (k : ℝ) / 2 < (G.minSemidegree : ℝ) →
            ∀ (U : Type v) [Fintype U] (P : Digraph U),
              Fintype.card U = k + 1 → P.IsOrientedPath → P.ContainsCopy G := by
  refine ⟨fun h k hk V _ G hG hdeg U _ P hcard hP ↦ ?_,
    fun h k hk n G hG hdeg P hP ↦ ?_⟩
  · let eV := Fintype.equivFin V
    let G' := G.mapEquiv eV
    let φG : G.Iso G' := G.isoMapEquiv eV
    let eU := Fintype.equivFinOfCardEq hcard
    let P' := P.mapEquiv eU
    let φP : P.Iso P' := P.isoMapEquiv eU
    have hcopy' := h k hk (Fintype.card V) G' (φG.isOriented_iff.mp hG)
      (by simpa [φG.minSemidegree_eq] using hdeg) P' (φP.isOrientedPath_iff.mp hP)
    exact (φP.containsCopy_iff_left).mpr ((φG.containsCopy_iff_right).mpr hcopy')
  · let eV : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let G' := G.mapEquiv eV
    let φG : G.Iso G' := G.isoMapEquiv eV
    let eU : Fin (k + 1) ≃ ULift.{v} (Fin (k + 1)) := Equiv.ulift.symm
    let P' := P.mapEquiv eU
    let φP : P.Iso P' := P.isoMapEquiv eU
    have hcard : Fintype.card (ULift.{v} (Fin (k + 1))) = k + 1 := by simp
    have hcopy' := h k hk (ULift.{u} (Fin n)) G' (φG.isOriented_iff.mp hG)
      (by simpa [φG.minSemidegree_eq] using hdeg) (ULift.{v} (Fin (k + 1))) P' hcard
      (φP.isOrientedPath_iff.mp hP)
    exact (φP.containsCopy_iff_left).mpr ((φG.containsCopy_iff_right).mpr hcopy')

/-- **Stein's Antipath Conjecture**: specialization of `SteinOrientedPathConjecture` to
antipaths: for every `k ≥ 1`, every finite oriented digraph `G` with `(k : ℝ) / 2 < G.minSemidegree`
contains copies of both `antipath true k` and `antipath false k`. -/
def SteinAntipathConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (n : ℕ) (G : Digraph (Fin n)),
      G.IsOriented → (k : ℝ) / 2 < (G.minSemidegree : ℝ) →
        ∀ b : Bool, (antipath b k).ContainsCopy G

/-- Definitional unfolding of `Digraph.SteinAntipathConjecture`. -/
lemma steinAntipathConjecture_def :
    SteinAntipathConjecture =
      (∀ k : ℕ, 1 ≤ k →
        ∀ (n : ℕ) (G : Digraph (Fin n)),
          G.IsOriented → (k : ℝ) / 2 < (G.minSemidegree : ℝ) →
            ∀ b : Bool, (antipath b k).ContainsCopy G) := rfl

/-- Logical characterization of `Digraph.SteinAntipathConjecture`. -/
theorem steinAntipathConjecture_iff :
    SteinAntipathConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (n : ℕ) (G : Digraph (Fin n)),
          G.IsOriented → (k : ℝ) / 2 < (G.minSemidegree : ℝ) →
            ∀ b : Bool, (antipath b k).ContainsCopy G := .rfl

/-- `SteinAntipathConjecture` is equivalent to the same statement quantified over arbitrary
finite vertex types in any universe `u`. -/
theorem steinAntipathConjecture_iff_fintype.{u} :
    SteinAntipathConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (V : Type u) [Fintype V] (G : Digraph V),
          G.IsOriented → (k : ℝ) / 2 < (G.minSemidegree : ℝ) →
            ∀ b : Bool, (antipath b k).ContainsCopy G := by
  refine ⟨fun h k hk V _ G hG hdeg b ↦ ?_, fun h k hk n G hG hdeg b ↦ ?_⟩
  · let e := Fintype.equivFin V
    let G' := G.mapEquiv e
    let φ : G.Iso G' := G.isoMapEquiv e
    have hcopy' := h k hk (Fintype.card V) G' (φ.isOriented_iff.mp hG)
      (by simpa [φ.minSemidegree_eq] using hdeg) b
    exact (φ.containsCopy_iff_right).mpr hcopy'
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let G' := G.mapEquiv e
    let φ : G.Iso G' := G.isoMapEquiv e
    have hcopy' := h k hk (ULift.{u} (Fin n)) G' (φ.isOriented_iff.mp hG)
      (by simpa [φ.minSemidegree_eq] using hdeg) b
    exact (φ.containsCopy_iff_right).mpr hcopy'

/-- **Stein's Pseudo-Semidegree Antipath Conjecture** (Grzesik–Skrzypczyk 2025, Conjecture 2):
for every integer `k ≥ 1`, every finite oriented digraph `G` with
`(k : ℝ) / 2 < G.minPseudoSemidegree` contains copies of both `antipath true k` and
`antipath false k`. -/
def SteinPseudoSemidegreeAntipathConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (n : ℕ) (G : Digraph (Fin n)),
      G.IsOriented → (k : ℝ) / 2 < (G.minPseudoSemidegree : ℝ) →
        ∀ b : Bool, (antipath b k).ContainsCopy G

/-- Definitional unfolding of `Digraph.SteinPseudoSemidegreeAntipathConjecture`. -/
lemma steinPseudoSemidegreeAntipathConjecture_def :
    SteinPseudoSemidegreeAntipathConjecture =
      (∀ k : ℕ, 1 ≤ k →
        ∀ (n : ℕ) (G : Digraph (Fin n)),
          G.IsOriented → (k : ℝ) / 2 < (G.minPseudoSemidegree : ℝ) →
            ∀ b : Bool, (antipath b k).ContainsCopy G) := rfl

/-- Logical characterization of `Digraph.SteinPseudoSemidegreeAntipathConjecture`. -/
theorem steinPseudoSemidegreeAntipathConjecture_iff :
    SteinPseudoSemidegreeAntipathConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (n : ℕ) (G : Digraph (Fin n)),
          G.IsOriented → (k : ℝ) / 2 < (G.minPseudoSemidegree : ℝ) →
            ∀ b : Bool, (antipath b k).ContainsCopy G := .rfl

/-- `SteinPseudoSemidegreeAntipathConjecture` is equivalent to the same statement quantified over
arbitrary finite vertex types in any universe `u`. -/
theorem steinPseudoSemidegreeAntipathConjecture_iff_fintype.{u} :
    SteinPseudoSemidegreeAntipathConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (V : Type u) [Fintype V] (G : Digraph V),
          G.IsOriented → (k : ℝ) / 2 < (G.minPseudoSemidegree : ℝ) →
            ∀ b : Bool, (antipath b k).ContainsCopy G := by
  refine ⟨fun h k hk V _ G hG hdeg b ↦ ?_, fun h k hk n G hG hdeg b ↦ ?_⟩
  · let e := Fintype.equivFin V
    let G' := G.mapEquiv e
    let φ : G.Iso G' := G.isoMapEquiv e
    have hcopy' := h k hk (Fintype.card V) G' (φ.isOriented_iff.mp hG)
      (by simpa [iso_minPseudoSemidegree_eq φ] using hdeg) b
    exact (φ.containsCopy_iff_right).mpr hcopy'
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let G' := G.mapEquiv e
    let φ : G.Iso G' := G.isoMapEquiv e
    have hcopy' := h k hk (ULift.{u} (Fin n)) G' (φ.isOriented_iff.mp hG)
      (by simpa [iso_minPseudoSemidegree_eq φ] using hdeg) b
    exact (φ.containsCopy_iff_right).mpr hcopy'

/-- `SteinOrientedPathConjecture` implies `SteinAntipathConjecture`. -/
theorem SteinOrientedPathConjecture.steinAntipathConjecture
    (h : SteinOrientedPathConjecture) : SteinAntipathConjecture :=
  fun k hk n G hG hdeg b ↦
    h k hk n G hG hdeg (antipath b k) (isOrientedPath_antipath b k)

/-- `SteinPseudoSemidegreeAntipathConjecture` implies `SteinAntipathConjecture` because
`G.minSemidegree ≤ G.minPseudoSemidegree`. -/
theorem SteinPseudoSemidegreeAntipathConjecture.steinAntipathConjecture
    (h : SteinPseudoSemidegreeAntipathConjecture) : SteinAntipathConjecture :=
  fun k hk n G hG hdeg b ↦
    h k hk n G hG
      (lt_of_lt_of_le hdeg (Nat.cast_le.mpr G.minSemidegree_le_minPseudoSemidegree)) b

/-- **Addario-Berry–Havet–Linhares Sales–Reed–Thomassé Conjecture** (2013): for every `k ≥ 1`,
every finite oriented digraph `G` on `n` vertices with strictly more than `(k - 1) * n` arcs
contains every antidirected tree with `k` arcs (`IsInclusiveAntidirectedTree T`). -/
def AddarioBerryAntidirectedTreeConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (n : ℕ) (G : Digraph (Fin n)),
      G.IsOriented → (k - 1) * n < G.arcCount →
        ∀ (m : ℕ) (T : Digraph (Fin m)),
          IsInclusiveAntidirectedTree T → T.arcCount = k → T.ContainsCopy G

/-- Definitional unfolding of `Digraph.AddarioBerryAntidirectedTreeConjecture`. -/
lemma addarioBerryAntidirectedTreeConjecture_def :
    AddarioBerryAntidirectedTreeConjecture =
      (∀ k : ℕ, 1 ≤ k →
        ∀ (n : ℕ) (G : Digraph (Fin n)),
          G.IsOriented → (k - 1) * n < G.arcCount →
            ∀ (m : ℕ) (T : Digraph (Fin m)),
              IsInclusiveAntidirectedTree T → T.arcCount = k → T.ContainsCopy G) := rfl

/-- Logical characterization of `Digraph.AddarioBerryAntidirectedTreeConjecture`. -/
theorem addarioBerryAntidirectedTreeConjecture_iff :
    AddarioBerryAntidirectedTreeConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (n : ℕ) (G : Digraph (Fin n)),
          G.IsOriented → (k - 1) * n < G.arcCount →
            ∀ (m : ℕ) (T : Digraph (Fin m)),
              IsInclusiveAntidirectedTree T → T.arcCount = k → T.ContainsCopy G := .rfl

/-- `AddarioBerryAntidirectedTreeConjecture` is equivalent to the same statement quantified over
arbitrary finite vertex types in any universes `u` and `v`. -/
theorem addarioBerryAntidirectedTreeConjecture_iff_fintype.{u, v} :
    AddarioBerryAntidirectedTreeConjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (V : Type u) [Fintype V] (G : Digraph V),
          G.IsOriented → (k - 1) * Fintype.card V < G.arcCount →
            ∀ (U : Type v) [Fintype U] (T : Digraph U),
              IsInclusiveAntidirectedTree T → T.arcCount = k → T.ContainsCopy G := by
  refine ⟨fun h k hk V _ G hG harc U _ T hT hTarc ↦ ?_,
    fun h k hk n G hG harc m T hT hTarc ↦ ?_⟩
  · let eV := Fintype.equivFin V
    let G' := G.mapEquiv eV
    let φG : G.Iso G' := G.isoMapEquiv eV
    let eU := Fintype.equivFin U
    let T' := T.mapEquiv eU
    let φT : T.Iso T' := T.isoMapEquiv eU
    have hcopy' := h k hk (Fintype.card V) G' (φG.isOriented_iff.mp hG)
      (by simpa [φG.arcCount_eq] using harc) (Fintype.card U) T'
      ((iso_isInclusiveAntidirectedTree_iff φT).mp hT) (by simpa [φT.arcCount_eq] using hTarc)
    exact (φT.containsCopy_iff_left).mpr ((φG.containsCopy_iff_right).mpr hcopy')
  · let eV : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let G' := G.mapEquiv eV
    let φG : G.Iso G' := G.isoMapEquiv eV
    let eU : Fin m ≃ ULift.{v} (Fin m) := Equiv.ulift.symm
    let T' := T.mapEquiv eU
    let φT : T.Iso T' := T.isoMapEquiv eU
    have harc' : (k - 1) * Fintype.card (ULift.{u} (Fin n)) < G'.arcCount := by
      simpa [φG.arcCount_eq] using harc
    have hcopy' := h k hk (ULift.{u} (Fin n)) G' (φG.isOriented_iff.mp hG) harc'
      (ULift.{v} (Fin m)) T' ((iso_isInclusiveAntidirectedTree_iff φT).mp hT)
      (by simpa [φT.arcCount_eq] using hTarc)
    exact (φT.containsCopy_iff_left).mpr ((φG.containsCopy_iff_right).mpr hcopy')

/-- **Burr's Conjecture** (1980): for every integer `k ≥ 1`, every `2k`-chromatic oriented digraph
`G` (on an arbitrary, possibly infinite vertex type `V : Type u` with
`(2 * k : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber`) contains every oriented tree `T` with
`k` arcs (`IsInclusiveOrientedTree T` and `T.arcCount = k`). -/
def BurrOrientedTreeConjecture.{u} : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∀ (V : Type u) (G : Digraph V),
      G.IsOriented → (2 * k : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber →
        ∀ (m : ℕ) (T : Digraph (Fin m)),
          IsInclusiveOrientedTree T → T.arcCount = k → T.ContainsCopy G

/-- Definitional unfolding of `Digraph.BurrOrientedTreeConjecture`. -/
lemma burrOrientedTreeConjecture_def.{u} :
    BurrOrientedTreeConjecture.{u} =
      (∀ k : ℕ, 1 ≤ k →
        ∀ (V : Type u) (G : Digraph V),
          G.IsOriented → (2 * k : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber →
            ∀ (m : ℕ) (T : Digraph (Fin m)),
              IsInclusiveOrientedTree T → T.arcCount = k → T.ContainsCopy G) := rfl

/-- Logical characterization of `Digraph.BurrOrientedTreeConjecture`. -/
theorem burrOrientedTreeConjecture_iff.{u} :
    BurrOrientedTreeConjecture.{u} ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (V : Type u) (G : Digraph V),
          G.IsOriented → (2 * k : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber →
            ∀ (m : ℕ) (T : Digraph (Fin m)),
              IsInclusiveOrientedTree T → T.arcCount = k → T.ContainsCopy G := .rfl

/-- `BurrOrientedTreeConjecture.{u}` is equivalent to quantifying over finite oriented trees `T` on
arbitrary finite vertex types in any universe `v`. -/
theorem burrOrientedTreeConjecture_iff_fintype.{u, v} :
    BurrOrientedTreeConjecture.{u} ↔
      ∀ k : ℕ, 1 ≤ k →
        ∀ (V : Type u) (G : Digraph V),
          G.IsOriented → (2 * k : ℕ∞) ≤ G.toSimpleGraphInclusive.chromaticNumber →
            ∀ (U : Type v) [Fintype U] (T : Digraph U),
              IsInclusiveOrientedTree T → T.arcCount = k → T.ContainsCopy G := by
  refine ⟨fun h k hk V G hG hchi U _ T hT hTarc ↦ ?_,
    fun h k hk V G hG hchi m T hT hTarc ↦ ?_⟩
  · let eU := Fintype.equivFin U
    let T' := T.mapEquiv eU
    let φT : T.Iso T' := T.isoMapEquiv eU
    have hcopy' := h k hk V G hG hchi (Fintype.card U) T'
      ((iso_isInclusiveOrientedTree_iff φT).mp hT) (by simpa [φT.arcCount_eq] using hTarc)
    exact (φT.containsCopy_iff_left).mpr hcopy'
  · let eU : Fin m ≃ ULift.{v} (Fin m) := Equiv.ulift.symm
    let T' := T.mapEquiv eU
    let φT : T.Iso T' := T.isoMapEquiv eU
    have hcopy' := h k hk V G hG hchi (ULift.{v} (Fin m)) T'
      ((iso_isInclusiveOrientedTree_iff φT).mp hT) (by simpa [φT.arcCount_eq] using hTarc)
    exact (φT.containsCopy_iff_left).mpr hcopy'

end OpenConjectures

/-! ### Section 3: Tightness Witness via Directed Cycle Blowups -/

section Witnesses

/-- Helper: if `(a + 1) % ℓ = (b + 1) % ℓ` with `a < ℓ` and `b < ℓ`, then `a = b`. -/
private lemma eq_of_add_one_mod_eq {ℓ a b : ℕ} (ha : a < ℓ) (hb : b < ℓ)
    (h : (a + 1) % ℓ = (b + 1) % ℓ) : a = b := by
  have : NeZero ℓ := ⟨by omega⟩
  have hz : ((a : ZMod ℓ) + 1) = ((b : ZMod ℓ) + 1) := by
    apply ZMod.val_injective
    rw [ZMod.val_add, ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
      Nat.mod_add_mod, ZMod.val_add, ZMod.val_natCast, ZMod.val_one_eq_one_mod,
      Nat.add_mod_mod, Nat.mod_add_mod]
    exact h
  have hab : (a : ZMod ℓ) = (b : ZMod ℓ) := add_right_cancel hz
  have hval := congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hval

private lemma antipath_adj_step {d : Bool} {n i : ℕ} (hi : i < n) :
    (if (if i % 2 = 0 then d else !d) then
      (antipath d n).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩
    else
      (antipath d n).Adj ⟨i + 1, by omega⟩ ⟨i, by omega⟩) := by
  cases hd : (if i % 2 = 0 then d else !d)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [antipath_def, orientedPath_adj]
    refine .inr ⟨hi, rfl, ?_⟩
    simpa [antipathDirs_apply] using hd
  · simp only [↓reduceIte]
    rw [antipath_def, orientedPath_adj]
    refine .inl ⟨hi, rfl, ?_⟩
    simpa [antipathDirs_apply] using hd

/-- Every directed cycle blowup `directedCycleBlowup ℓ b` (`b ≥ 1`) contains no copy of
`antipath d (2 * b)` for any `d : Bool`. -/
theorem not_containsCopy_antipath_directedCycleBlowup {ℓ b : ℕ} (hb : 1 ≤ b) (d : Bool) :
    ¬ (antipath d (2 * b)).ContainsCopy (directedCycleBlowup ℓ b) := by
  rintro ⟨f⟩
  have heven_eq : ∀ i : ℕ, ∀ hi : 2 * i + 1 < 2 * b + 1,
      (f ⟨2 * i, by omega⟩).1 = (f ⟨0, by omega⟩).1 ∧
      (f ⟨2 * i + 1, hi⟩).1 = (f ⟨1, by omega⟩).1 := by
    intro i
    induction i with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ r ih =>
      intro hi
      have hr : 2 * r + 1 < 2 * b + 1 := by omega
      have hr' := ih hr
      have hs1 := antipath_adj_step (d := d) (n := 2 * b) (i := 2 * r) (by omega)
      have hs2 := antipath_adj_step (d := d) (n := 2 * b) (i := 2 * r + 1) (by omega)
      have hs3 := antipath_adj_step (d := d) (n := 2 * b) (i := 2 * r + 2) (by omega)
      have hodd : (2 * r + 1) % 2 ≠ 0 := by omega
      have hev1 : (2 * r) % 2 = 0 := by omega
      have hev2 : (2 * r + 2) % 2 = 0 := by omega
      cases d
      · simp only [hev1, hodd, hev2, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at hs1 hs2 hs3
        have hf1 := f.map_adj hs1
        have hf2 := f.map_adj hs2
        have hf3 := f.map_adj hs3
        rw [directedCycleBlowup_adj] at hf1 hf2 hf3
        have heq_even : (f ⟨2 * (r + 1), by omega⟩).1 = (f ⟨0, by omega⟩).1 := by
          apply Fin.ext
          rw [← hr'.1]
          change ((f ⟨2 * r + 2, by omega⟩).1 : ℕ) = ((f ⟨2 * r, by omega⟩).1 : ℕ)
          rw [← hf2, ← hf1]
        have heq_odd : (f ⟨2 * (r + 1) + 1, hi⟩).1 = (f ⟨1, by omega⟩).1 := by
          apply Fin.ext
          rw [← hr'.2]
          exact eq_of_add_one_mod_eq (f _).1.isLt (f _).1.isLt (hf3.trans hf2.symm)
        exact ⟨heq_even, heq_odd⟩
      · simp only [hev1, hodd, hev2, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hs1 hs2 hs3
        have hf1 := f.map_adj hs1
        have hf2 := f.map_adj hs2
        have hf3 := f.map_adj hs3
        rw [directedCycleBlowup_adj] at hf1 hf2 hf3
        have heq_even : (f ⟨2 * (r + 1), by omega⟩).1 = (f ⟨0, by omega⟩).1 := by
          apply Fin.ext
          rw [← hr'.1]
          exact eq_of_add_one_mod_eq (f _).1.isLt (f _).1.isLt (hf2.trans hf1.symm)
        have heq_odd : (f ⟨2 * (r + 1) + 1, hi⟩).1 = (f ⟨1, by omega⟩).1 := by
          apply Fin.ext
          rw [← hr'.2]
          change ((f ⟨2 * r + 3, hi⟩).1 : ℕ) = ((f ⟨2 * r + 1, hr⟩).1 : ℕ)
          rw [← hf3, ← hf2]
        exact ⟨heq_even, heq_odd⟩
  have hlast_even : (f ⟨2 * b, by omega⟩).1 = (f ⟨0, by omega⟩).1 := by
    have hprev := heven_eq (b - 1) (by omega)
    have hprev1 : (⟨2 * (b - 1) + 1, by omega⟩ : Fin (2 * b + 1)) = ⟨2 * b - 1, by omega⟩ := by
      ext; dsimp; omega
    have hprev_eq : (f ⟨2 * b - 1, by omega⟩).1 = (f ⟨1, by omega⟩).1 := by
      rw [← hprev1]; exact hprev.2
    have hs_last := antipath_adj_step (d := d) (n := 2 * b) (i := 2 * b - 1) (by omega)
    have hs0 := antipath_adj_step (d := d) (n := 2 * b) (i := 0) (by omega)
    have hodd : (2 * b - 1) % 2 ≠ 0 := by omega
    have hev0 : (0 : ℕ) % 2 = 0 := rfl
    have hidx_last : (⟨2 * b - 1 + 1, by omega⟩ : Fin (2 * b + 1)) = ⟨2 * b, by omega⟩ := by
      ext; dsimp; omega
    cases d
    · simp only [hodd, hev0, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at hs_last hs0
      rw [hidx_last] at hs_last
      have hf_last := f.map_adj hs_last
      have hf0 := f.map_adj hs0
      rw [directedCycleBlowup_adj] at hf_last hf0
      apply Fin.ext
      change ((f ⟨2 * b, by omega⟩).1 : ℕ) = ((f ⟨0, by omega⟩).1 : ℕ)
      rw [← hf_last, ← hf0, hprev_eq]
    · simp only [hodd, hev0, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hs_last hs0
      rw [hidx_last] at hs_last
      have hf_last := f.map_adj hs_last
      have hf0 := f.map_adj hs0
      rw [directedCycleBlowup_adj] at hf_last hf0
      apply Fin.ext
      apply eq_of_add_one_mod_eq (f _).1.isLt (f _).1.isLt
      rw [hf_last, hprev_eq, hf0]
  let g : Fin (b + 1) → Fin b := fun j ↦
    (f ⟨2 * j.val, by omega⟩).2
  have hg_inj : Injective g := by
    intro j₁ j₂ hj
    have heq_fst : (f ⟨2 * j₁.val, by omega⟩).1 = (f ⟨2 * j₂.val, by omega⟩).1 := by
      have h1 : (f ⟨2 * j₁.val, by omega⟩).1 = (f ⟨0, by omega⟩).1 := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ j₁.isLt) with hb_eq | hb_lt
        · have hidx : (⟨2 * j₁.val, by omega⟩ : Fin (2 * b + 1)) = ⟨2 * b, by omega⟩ := by
            ext; dsimp; omega
          rw [hidx]; exact hlast_even
        · exact (heven_eq j₁.val (by omega)).1
      have h2 : (f ⟨2 * j₂.val, by omega⟩).1 = (f ⟨0, by omega⟩).1 := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ j₂.isLt) with hb_eq | hb_lt
        · have hidx : (⟨2 * j₂.val, by omega⟩ : Fin (2 * b + 1)) = ⟨2 * b, by omega⟩ := by
            ext; dsimp; omega
          rw [hidx]; exact hlast_even
        · exact (heven_eq j₂.val (by omega)).1
      exact h1.trans h2.symm
    have hprod : f ⟨2 * j₁.val, by omega⟩ = f ⟨2 * j₂.val, by omega⟩ := Prod.ext heq_fst hj
    have hfin := congrArg Fin.val (f.injective hprod)
    ext
    dsimp only at hfin
    omega
  have hle := Fintype.card_le_of_injective g hg_inj
  simp at hle

/-- Tightness witness for `SteinOrientedPathConjecture` and `SteinAntipathConjecture`:
for every `ℓ ≥ 3` and every even `k = 2 * b` (`b ≥ 1`), `directedCycleBlowup ℓ b` is oriented
and satisfies `minSemidegree = k / 2 = b` yet contains no antipath of length `k`. -/
theorem directedCycleBlowup_tight_for_antipath {ℓ b : ℕ} (hℓ : 3 ≤ ℓ) (hb : 1 ≤ b) (d : Bool) :
    (directedCycleBlowup ℓ b).IsOriented ∧
      (directedCycleBlowup ℓ b).minSemidegree = b ∧
      ¬ (antipath d (2 * b)).ContainsCopy (directedCycleBlowup ℓ b) :=
  ⟨isOriented_directedCycleBlowup hℓ, minSemidegree_directedCycleBlowup (by omega),
    not_containsCopy_antipath_directedCycleBlowup hb d⟩

end Witnesses

end Digraph
