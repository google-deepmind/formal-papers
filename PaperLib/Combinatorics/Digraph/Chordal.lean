module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Hero
public import PaperLib.Combinatorics.Digraph.Semicomplete
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.Digraph.WeaklySymmetric
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chordal Digraphs, Elimination Orderings, Induced Cycles, and Forbidden Subdigraphs

Chordal digraphs (`Digraph.IsChordal`), di-simplicial vertices (`Digraph.IsDiSimplicial`), perfect
elimination orderings (`Digraph.IsPerfectElimination`), induced directed/asymmetric cycles, and
Meister–Telle forbidden semicomplete subdigraphs on `Digraph V`.

## Main declarations

- `Digraph.symmPart`, `Digraph.asymPart`, `Digraph.symmPart_sup_asymPart`,
  `Digraph.toSimpleGraphInclusive_symmPart`, `Digraph.isSymmetric_symmPart`,
  `Digraph.isOriented_asymPart`
- `Digraph.IsDiSimplicial`, `Digraph.IsChordal`, `Digraph.IsPerfectElimination`,
  `Digraph.IsDiSimplicial.symmPart`, `Digraph.IsChordal.isChordal_symmPart`,
  `Digraph.isChordal_iff_exists_isPerfectElimination`,
  `Digraph.IsOriented.isTrans_iff_forall_isDiSimplicial`
- `Digraph.isDiSimplicial_iff_isSimplicial_toSimpleGraphInclusive`,
  `Digraph.IsChordal.isChordal_toSimpleGraphStrict`,
  `Digraph.isChordal_iff_isChordal_toSimpleGraphInclusive`,
  `Digraph.isChordal_symmPart_iff_isChordal_toSimpleGraphStrict`
- `Digraph.IsInducedDirectedCycle`, `Digraph.IsInducedAsymCycle`,
  `Digraph.IsInducedAsymCycle.not_isChordal`, `Digraph.IsChordal.not_exists_isInducedAsymCycle`
- `Digraph.forbiddenSemA`, `Digraph.forbiddenSemB`, `Digraph.forbiddenSemC`,
  `Digraph.IsForbiddenSemicompleteFree`, `Digraph.IsChordal.isForbiddenSemicompleteFree`

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Digraph

/-! ### 1. Symmetric and Non-Symmetric Arc Subdigraphs -/

section SymmAsymPart
variable {V W : Type*}

/-- Adjacency characterization of `Digraph.toSimpleGraphInclusive`. -/
theorem toSimpleGraphInclusive_adj (D : Digraph V) (u v : V) :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Adjacency characterization of `Digraph.toSimpleGraphStrict`. -/
theorem toSimpleGraphStrict_adj (D : Digraph V) (u v : V) :
    D.toSimpleGraphStrict.Adj u v ↔ u ≠ v ∧ D.Adj u v ∧ D.Adj v u := .rfl

/-- Taking the inclusive underlying simple graph commutes with induced subdigraphs. -/
theorem toSimpleGraphInclusive_induce (D : Digraph V) (S : Set V) :
    (D.induce S).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce S := by
  ext; simp [toSimpleGraphInclusive_adj, Subtype.ext_iff]

/-- The symmetric arc subdigraph `S(D) := D ⊓ D.reverse` of all digon arcs (and loops) of `D`. -/
def symmPart (D : Digraph V) : Digraph V := D ⊓ D.reverse

lemma symmPart_def (D : Digraph V) : D.symmPart = D ⊓ D.reverse := rfl

@[simp, grind =] theorem symmPart_adj (D : Digraph V) (u v : V) :
    D.symmPart.Adj u v ↔ D.Adj u v ∧ D.Adj v u := .rfl

/-- The non-symmetric arc subdigraph `D \ D.reverse` of all unreciprocated arcs of `D`. -/
def asymPart (D : Digraph V) : Digraph V := D \ D.reverse

lemma asymPart_def (D : Digraph V) : D.asymPart = D \ D.reverse := rfl

@[simp, grind =] theorem asymPart_adj (D : Digraph V) (u v : V) :
    D.asymPart.Adj u v ↔ D.Adj u v ∧ ¬ D.Adj v u := .rfl

@[simp] theorem symmPart_bot : (⊥ : Digraph V).symmPart = ⊥ := by ext; simp

@[simp] theorem asymPart_bot : (⊥ : Digraph V).asymPart = ⊥ := by ext; simp

@[simp] theorem symmPart_top : (⊤ : Digraph V).symmPart = ⊤ := by ext; simp

@[simp] theorem asymPart_top : (⊤ : Digraph V).asymPart = ⊥ := by ext; simp

/-- `D.symmPart` is a spanning subdigraph of `D`. -/
theorem symmPart_le (D : Digraph V) : D.symmPart ≤ D := inf_le_left

/-- `D.asymPart` is a spanning subdigraph of `D`. -/
theorem asymPart_le (D : Digraph V) : D.asymPart ≤ D := sdiff_le

/-- Disjoint union decomposition `D.symmPart ⊔ D.asymPart = D`. -/
theorem symmPart_sup_asymPart (D : Digraph V) : D.symmPart ⊔ D.asymPart = D := by
  ext; simp only [sup_adj, symmPart_adj, asymPart_adj]; tauto

/-- `D.symmPart` and `D.asymPart` are arc-disjoint. -/
theorem symmPart_inf_asymPart (D : Digraph V) : D.symmPart ⊓ D.asymPart = ⊥ := by
  ext; simp only [inf_adj, symmPart_adj, asymPart_adj, bot_adj]; tauto

/-- Taking the symmetric part is monotone under spanning subdigraph inclusion. -/
@[gcongr, mono] theorem symmPart_mono : Monotone (symmPart (V := V)) :=
  fun _ _ h _ _ hadj ↦ ⟨h hadj.1, h hadj.2⟩

@[simp] theorem symmPart_idem (D : Digraph V) : D.symmPart.symmPart = D.symmPart := by
  ext; simp only [symmPart_adj]; tauto

@[simp] theorem asymPart_idem (D : Digraph V) : D.asymPart.asymPart = D.asymPart := by
  ext; simp only [asymPart_adj]; tauto

@[simp] theorem symmPart_reverse (D : Digraph V) : D.reverse.symmPart = D.symmPart := by
  ext; simp [and_comm]

/-- Arc reversal commutes with `asymPart`. -/
theorem asymPart_reverse (D : Digraph V) : D.reverse.asymPart = D.asymPart.reverse := by
  rw [asymPart_def, asymPart_def, reverse_sdiff, reverse_reverse]

@[simp] theorem symmPart_induce (D : Digraph V) (S : Set V) :
    (D.induce S).symmPart = D.symmPart.induce S := by ext; simp

@[simp] theorem asymPart_induce (D : Digraph V) (S : Set V) :
    (D.induce S).asymPart = D.asymPart.induce S := by ext; simp

section Morphisms
variable {D : Digraph V} {E : Digraph W}
/-- Transport a digraph embedding along arc reversal. -/
def Embedding.reverse (f : D.Embedding E) : D.reverse.Embedding E.reverse :=
  { toEmbedding := f.toEmbedding, map_rel_iff' := f.map_rel_iff }

@[simp] theorem Embedding.reverse_apply (f : D.Embedding E) (v : V) : f.reverse v = f v := rfl

/-- Transport a digraph embedding to `toSimpleGraphInclusive`. -/
def Embedding.toSimpleGraphInclusive (f : D.Embedding E) :
    D.toSimpleGraphInclusive ↪g E.toSimpleGraphInclusive where
  toEmbedding := f.toEmbedding
  map_rel_iff' := by intro _ _; simp [toSimpleGraphInclusive_adj, f.injective.ne_iff, f.map_rel_iff]

@[simp] theorem Embedding.toSimpleGraphInclusive_apply (f : D.Embedding E) (v : V) :
    f.toSimpleGraphInclusive v = f v := rfl

/-- Transport a digraph embedding `D.Embedding E` to `D.symmPart.Embedding E.symmPart`. -/
def Embedding.symmPart (f : D.Embedding E) : D.symmPart.Embedding E.symmPart :=
  { toEmbedding := f.toEmbedding, map_rel_iff' := and_congr f.map_rel_iff f.map_rel_iff }

/-- Transport a digraph embedding `D.Embedding E` to `D.asymPart.Embedding E.asymPart`. -/
def Embedding.asymPart (f : D.Embedding E) : D.asymPart.Embedding E.asymPart :=
  { toEmbedding := f.toEmbedding
    map_rel_iff' := and_congr f.map_rel_iff (not_congr f.map_rel_iff) }

/-- Transport a digraph isomorphism `D.Iso E` to `D.symmPart.Iso E.symmPart`. -/
def Iso.symmPart (φ : D.Iso E) : D.symmPart.Iso E.symmPart :=
  { toEquiv := φ.toEquiv, map_rel_iff' := and_congr φ.map_rel_iff φ.map_rel_iff }

@[simp] theorem Iso.symmPart_apply (φ : D.Iso E) (v : V) : φ.symmPart v = φ v := rfl

@[simp] theorem Iso.symmPart_symm_apply (φ : D.Iso E) (w : W) : φ.symmPart.symm w = φ.symm w := rfl

/-- Transport a digraph isomorphism `D.Iso E` to `D.asymPart.Iso E.asymPart`. -/
def Iso.asymPart (φ : D.Iso E) : D.asymPart.Iso E.asymPart :=
  { toEquiv := φ.toEquiv, map_rel_iff' := and_congr φ.map_rel_iff (not_congr φ.map_rel_iff) }

@[simp] theorem Iso.asymPart_apply (φ : D.Iso E) (v : V) : φ.asymPart v = φ v := rfl

@[simp] theorem Iso.asymPart_symm_apply (φ : D.Iso E) (w : W) : φ.asymPart.symm w = φ.symm w := rfl
end Morphisms

/-- The symmetric part `D.symmPart` is always symmetric. -/
theorem isSymmetric_symmPart (D : Digraph V) : D.symmPart.IsSymmetric :=
  isSymmetric_iff.mpr fun _ _ h ↦ ⟨h.2, h.1⟩

/-- The non-symmetric part `D.asymPart` is always oriented (asymmetric). -/
theorem isOriented_asymPart (D : Digraph V) : D.asymPart.IsOriented :=
  isOriented_iff.mpr fun _ _ h h' ↦ h.2 h'.1

/-- The non-symmetric part `D.asymPart` is unconditionally loopless. -/
theorem isLoopless_asymPart (D : Digraph V) : D.asymPart.IsLoopless :=
  D.isOriented_asymPart.isLoopless

/-- The symmetric part of a loopless digraph is loopless. -/
theorem IsLoopless.symmPart {D : Digraph V} (h : D.IsLoopless) : D.symmPart.IsLoopless :=
  h.anti D.symmPart_le

/-- The non-symmetric part of a loopless digraph is loopless. -/
theorem IsLoopless.asymPart {D : Digraph V} (h : D.IsLoopless) : D.asymPart.IsLoopless :=
  h.anti D.asymPart_le

@[simp] theorem toSimpleGraphInclusive_symmPart (D : Digraph V) :
    D.symmPart.toSimpleGraphInclusive = D.toSimpleGraphStrict := by
  ext; simp only [toSimpleGraphInclusive_adj, symmPart_adj, toSimpleGraphStrict_adj]; tauto

@[simp] theorem toSimpleGraphStrict_symmPart (D : Digraph V) :
    D.symmPart.toSimpleGraphStrict = D.toSimpleGraphStrict := by
  ext; simp only [toSimpleGraphStrict_adj, symmPart_adj]; tauto

/-- For a loopless digraph `D`, `D.symmPart` equals `D.toSimpleGraphStrict.toDigraph`. -/
theorem IsLoopless.symmPart_eq_toSimpleGraphStrict_toDigraph {D : Digraph V} (h : D.IsLoopless) :
    D.symmPart = D.toSimpleGraphStrict.toDigraph := by
  ext; simp only [symmPart_adj, SimpleGraph.toDigraph_adj, toSimpleGraphStrict_adj]
  exact ⟨fun huv ↦ ⟨h.ne_of_adj huv.1, huv⟩, And.right⟩

/-- For a symmetric digraph `D`, `D.symmPart = D`. -/
theorem symmPart_of_isSymmetric {D : Digraph V} (h : D.IsSymmetric) : D.symmPart = D := by
  ext; exact ⟨And.left, fun huv ↦ ⟨huv, h huv⟩⟩

/-- For a symmetric digraph `D`, `D.asymPart = ⊥`. -/
theorem asymPart_of_isSymmetric {D : Digraph V} (h : D.IsSymmetric) : D.asymPart = ⊥ := by
  ext; exact ⟨fun ⟨huv, hnvu⟩ ↦ hnvu (h huv), False.elim⟩

/-- For an oriented digraph `D`, `D.symmPart = ⊥`. -/
theorem symmPart_of_isOriented {D : Digraph V} (h : D.IsOriented) : D.symmPart = ⊥ :=
  isOriented_iff_inf_reverse_eq_bot.mp h

/-- For an oriented digraph `D`, `D.asymPart = D`. -/
theorem asymPart_of_isOriented {D : Digraph V} (h : D.IsOriented) : D.asymPart = D := by
  ext; exact ⟨And.left, fun huv ↦ ⟨huv, h huv⟩⟩

theorem isSymmetric_iff_symmPart_eq {D : Digraph V} : D.IsSymmetric ↔ D.symmPart = D :=
  ⟨symmPart_of_isSymmetric, fun h ↦ h ▸ isSymmetric_symmPart D⟩

theorem isOriented_iff_asymPart_eq {D : Digraph V} : D.IsOriented ↔ D.asymPart = D :=
  ⟨asymPart_of_isOriented, fun h ↦ h ▸ isOriented_asymPart D⟩
end SymmAsymPart

/-! ### 2. Di-Simplicial Vertices, Chordal Digraphs, and Perfect Elimination Orderings -/

section ChordalAndPEO
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- A vertex `v` is *di-simplicial* in `D` if `u → v → w` with `u ≠ w` implies `u → w`. -/
def IsDiSimplicial (D : Digraph V) (v : V) : Prop :=
  ∀ ⦃u w : V⦄, D.Adj u v → D.Adj v w → u ≠ w → D.Adj u w

lemma isDiSimplicial_def (D : Digraph V) (v : V) :
    D.IsDiSimplicial v = ∀ ⦃u w : V⦄, D.Adj u v → D.Adj v w → u ≠ w → D.Adj u w := rfl

@[grind =] theorem isDiSimplicial_iff {v : V} :
    D.IsDiSimplicial v ↔ ∀ ⦃u w : V⦄, D.Adj u v → D.Adj v w → u ≠ w → D.Adj u w := .rfl

/-- Decidability of `Digraph.IsDiSimplicial` on a finite digraph with decidable adjacency. -/
instance instDecidableIsDiSimplicial [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (v : V) : Decidable (D.IsDiSimplicial v) :=
  decidable_of_iff' _ isDiSimplicial_iff

@[simp] theorem isDiSimplicial_bot (v : V) : (⊥ : Digraph V).IsDiSimplicial v := fun _ _ h ↦ h.elim

@[simp] theorem isDiSimplicial_top (v : V) : (⊤ : Digraph V).IsDiSimplicial v := fun _ _ _ _ _ ↦ ⟨⟩

/-- A di-simplicial vertex of `D` remains di-simplicial in `D.reverse`. -/
theorem IsDiSimplicial.reverse {v : V} (h : D.IsDiSimplicial v) : D.reverse.IsDiSimplicial v :=
  fun _ _ huv hvw huw ↦ h hvw huv huw.symm

@[simp] theorem isDiSimplicial_reverse_iff {v : V} :
    D.reverse.IsDiSimplicial v ↔ D.IsDiSimplicial v :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsDiSimplicial.reverse⟩

private lemma isDiSimplicial_of_embedding (f : D.Embedding E) {v : V}
    (h : E.IsDiSimplicial (f v)) : D.IsDiSimplicial v := fun _ _ huv hvw hne ↦
  f.map_rel_iff.mp (h (f.map_rel_iff.mpr huv) (f.map_rel_iff.mpr hvw) (f.injective.ne hne))

theorem Iso.isDiSimplicial_iff (φ : D.Iso E) (v : V) :
    E.IsDiSimplicial (φ v) ↔ D.IsDiSimplicial v :=
  ⟨isDiSimplicial_of_embedding φ.toRelEmbedding,
   fun h ↦ isDiSimplicial_of_embedding φ.symm.toRelEmbedding (by simpa using h)⟩

/-- Every di-simplicial vertex of `D` is also a di-simplicial vertex of `D.symmPart`. -/
theorem IsDiSimplicial.symmPart {v : V} (h : D.IsDiSimplicial v) : D.symmPart.IsDiSimplicial v :=
  fun _ _ huv hvw hne ↦ ⟨h huv.1 hvw.1 hne, h hvw.2 huv.2 hne.symm⟩

/-- A digraph `D` is *chordal* if every nonempty `D.induce S` has a di-simplicial vertex. -/
def IsChordal (D : Digraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ v : S, (D.induce S).IsDiSimplicial v

lemma isChordal_def (D : Digraph V) :
    D.IsChordal = ∀ S : Set V, S.Nonempty → ∃ v : S, (D.induce S).IsDiSimplicial v := rfl

@[grind =] theorem isChordal_iff :
    D.IsChordal ↔ ∀ S : Set V, S.Nonempty → ∃ v : S, (D.induce S).IsDiSimplicial v := .rfl

/-- Every nonempty chordal digraph possesses at least one di-simplicial vertex. -/
theorem IsChordal.exists_isDiSimplicial [Nonempty V] (hD : D.IsChordal) :
    ∃ v : V, D.IsDiSimplicial v :=
  let ⟨v, hv⟩ := hD Set.univ Set.univ_nonempty
  ⟨v.val, fun u w huv hvw hne ↦ induce_adj.mp (hv (u := ⟨u, trivial⟩) (induce_adj.mpr huv)
    (w := ⟨w, trivial⟩) (induce_adj.mpr hvw) (Subtype.coe_ne_coe.mp hne))⟩

/-- A nonempty digraph with no di-simplicial vertex is not chordal. -/
theorem not_isChordal_of_forall_not_isDiSimplicial [Nonempty V]
    (h : ∀ v : V, ¬ D.IsDiSimplicial v) : ¬ D.IsChordal :=
  fun hD ↦ let ⟨v, hv⟩ := hD.exists_isDiSimplicial; h v hv

@[simp] theorem isChordal_bot : (⊥ : Digraph V).IsChordal :=
  fun _ ⟨v, hv⟩ ↦ ⟨⟨v, hv⟩, fun _ _ h ↦ False.elim (induce_adj.mp h)⟩

@[simp] theorem isChordal_top : (⊤ : Digraph V).IsChordal :=
  fun _ ⟨v, hv⟩ ↦ ⟨⟨v, hv⟩, fun _ _ _ _ _ ↦ induce_adj.mpr trivial⟩

/-- Arc reversal preserves chordality of digraphs. -/
theorem IsChordal.reverse (hD : D.IsChordal) : D.reverse.IsChordal := fun S hS ↦
  let ⟨v, hv⟩ := hD S hS; ⟨v, by simpa [reverse_induce] using hv.reverse⟩

@[simp] theorem isChordal_reverse_iff : D.reverse.IsChordal ↔ D.IsChordal :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsChordal.reverse⟩

/-- Pulling back along a digraph embedding `D.Embedding E` preserves chordality. -/
theorem Embedding.isChordal (f : D.Embedding E) (hE : E.IsChordal) : D.IsChordal := fun S hS ↦ by
  obtain ⟨⟨_, x, hx, rfl⟩, hy⟩ := hE (f '' S) (hS.image f)
  exact ⟨⟨x, hx⟩, fun u w huv hvw huw ↦ induce_adj.mpr (f.map_rel_iff.mp (induce_adj.mp
    (hy (u := ⟨f u.val, u.val, u.property, rfl⟩) (induce_adj.mpr (f.map_rel_iff.mpr
        (induce_adj.mp huv)))
      (w := ⟨f w.val, w.val, w.property, rfl⟩) (induce_adj.mpr (f.map_rel_iff.mpr
          (induce_adj.mp hvw)))
      fun heq ↦ huw (Subtype.ext (f.injective (Subtype.mk.inj heq))))))⟩

/-- Chordality of digraphs is hereditary under taking induced subdigraphs. -/
theorem IsChordal.induce (hD : D.IsChordal) (S : Set V) : (D.induce S).IsChordal :=
  (D.induceEmbedding S).isChordal hD

theorem Iso.isChordal_iff (φ : D.Iso E) : D.IsChordal ↔ E.IsChordal :=
  ⟨Embedding.isChordal φ.symm.toRelEmbedding, Embedding.isChordal φ.toRelEmbedding⟩

/-- If `D` is chordal, then its symmetric part `D.symmPart` is also chordal. -/
theorem IsChordal.isChordal_symmPart (hD : D.IsChordal) : D.symmPart.IsChordal := fun S hS ↦
  let ⟨v, hv⟩ := hD S hS; ⟨v, symmPart_induce D S ▸ hv.symmPart⟩

/-- A bijection `σ : Fin n ≃ V` is a *perfect elimination ordering* of `D` if `i < j`, `i < k`,
`j ≠ k`, `(σ j, σ i) ∈ A`, and `(σ i, σ k) ∈ A` force `(σ j, σ k) ∈ A`. -/
def IsPerfectElimination (D : Digraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
    D.Adj (σ j) (σ i) → D.Adj (σ i) (σ k) → D.Adj (σ j) (σ k)

lemma isPerfectElimination_def (D : Digraph V) {n : ℕ} (σ : Fin n ≃ V) :
    D.IsPerfectElimination σ = ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
      D.Adj (σ j) (σ i) → D.Adj (σ i) (σ k) → D.Adj (σ j) (σ k) := rfl

@[grind =] theorem isPerfectElimination_iff {n : ℕ} {σ : Fin n ≃ V} :
    D.IsPerfectElimination σ ↔ ∀ ⦃i j k : Fin n⦄, i < j → i < k → j ≠ k →
      D.Adj (σ j) (σ i) → D.Adj (σ i) (σ k) → D.Adj (σ j) (σ k) := .rfl

/-- Perfect elimination orderings remain valid under arc reversal. -/
theorem IsPerfectElimination.reverse {n : ℕ} {σ : Fin n ≃ V}
    (hσ : D.IsPerfectElimination σ) : D.reverse.IsPerfectElimination σ :=
  fun _ _ _ hij hik hjk hji hik' ↦ hσ hik hij hjk.symm hik' hji

@[simp] theorem isPerfectElimination_reverse_iff {n : ℕ} {σ : Fin n ≃ V} :
    D.reverse.IsPerfectElimination σ ↔ D.IsPerfectElimination σ :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsPerfectElimination.reverse⟩

theorem Iso.isPerfectElimination_iff (φ : D.Iso E) {n : ℕ} (σ : Fin n ≃ V) :
    E.IsPerfectElimination (σ.trans φ.toEquiv) ↔ D.IsPerfectElimination σ :=
  ⟨fun h _ _ _ hij hik hjk hji hik' ↦
    φ.map_rel_iff.mp (h hij hik hjk (φ.map_rel_iff.mpr hji) (φ.map_rel_iff.mpr hik')),
   fun h _ _ _ hij hik hjk hji hik' ↦
    φ.map_rel_iff.mpr (h hij hik hjk (φ.map_rel_iff.mp hji) (φ.map_rel_iff.mp hik'))⟩

/-- Every perfect elimination ordering of `D` is also a PEO of `D.symmPart`. -/
theorem IsPerfectElimination.symmPart {n : ℕ} {σ : Fin n ≃ V} (hσ : D.IsPerfectElimination σ) :
    D.symmPart.IsPerfectElimination σ := fun _ _ _ hij hik hjk hji hik' ↦
  ⟨hσ hij hik hjk hji.1 hik'.1, hσ hik hij hjk.symm hik'.2 hji.2⟩

/-- `σ` is a PEO of `D` iff each `σ i` is di-simplicial in `{σ r | i ≤ r}`. -/
theorem isPerfectElimination_iff_forall_isDiSimplicial_induce {n : ℕ} (σ : Fin n ≃ V) :
    D.IsPerfectElimination σ ↔ ∀ i : Fin n,
      (D.induce {v : V | ∃ r : Fin n, i ≤ r ∧ σ r = v}).IsDiSimplicial ⟨σ i, ⟨i, le_rfl, rfl⟩⟩ := by
  refine ⟨fun hσ i ⟨_, j, hij, rfl⟩ ⟨_, k, hik, rfl⟩ hji hik_adj hne ↦ induce_adj.mpr ?_,
    fun h i j k hij hik hjk hji hik_adj ↦ induce_adj.mp (h i (u := ⟨σ j, j, hij.le, rfl⟩)
      (induce_adj.mpr hji) (w := ⟨σ k, k, hik.le, rfl⟩) (induce_adj.mpr hik_adj)
      fun heq ↦ hjk (σ.injective (Subtype.mk.inj heq)))⟩
  rcases eq_or_lt_of_le hij with rfl | hij'; · exact induce_adj.mp hik_adj
  rcases eq_or_lt_of_le hik with rfl | hik'; · exact induce_adj.mp hji
  exact hσ hij' hik' (fun heq ↦ hne (by subst heq; rfl))
    (induce_adj.mp hji) (induce_adj.mp hik_adj)

/-- Any digraph admitting a perfect elimination ordering `σ : Fin n ≃ V` is chordal. -/
theorem IsPerfectElimination.isChordal {n : ℕ} {σ : Fin n ≃ V}
    (hσ : D.IsPerfectElimination σ) : D.IsChordal := by
  classical
  intro S ⟨s₀, hs₀⟩
  let A : Finset (Fin n) := univ.filter fun i ↦ σ i ∈ S
  let i₀ := A.min' ⟨σ.symm s₀, mem_filter.mpr ⟨mem_univ _, by simpa⟩⟩
  refine ⟨⟨σ i₀, (mem_filter.mp (A.min'_mem _)).2⟩, fun u w huv hvw huw ↦ induce_adj.mpr ?_⟩
  have hmin (x : S) : i₀ ≤ σ.symm x.val := A.min'_le _ (mem_filter.mpr ⟨mem_univ _, by simp⟩)
  rcases eq_or_lt_of_le (hmin u) with hji | hij; · simpa [hji] using induce_adj.mp hvw
  rcases eq_or_lt_of_le (hmin w) with hki | hik; · simpa [hki] using induce_adj.mp huv
  simpa using hσ hij hik (fun heq ↦ huw (Subtype.ext (σ.symm.injective heq)))
    (by simpa using induce_adj.mp huv) (by simpa using induce_adj.mp hvw)

private lemma exists_isPerfectElimination_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : Digraph W), Fintype.card W = n →
      H.IsChordal → ∃ σ : Fin n ≃ W, H.IsPerfectElimination σ
  | 0, W, _, _, hn, _ => (have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
      ⟨Equiv.equivOfIsEmpty (Fin 0) W, fun i ↦ Fin.elim0 i⟩)
  | m + 1, W, _, H, hn, hH => by
    classical
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hH.exists_isDiSimplicial
    let U : Set W := {v₀}ᶜ
    have hcardU : Fintype.card U = m := by
      have h1 := Fintype.card_compl_set ({v₀} : Set W)
      simp only [Set.card_singleton, U] at *; omega
    obtain ⟨τ, hτ⟩ := exists_isPerfectElimination_aux m (H.induce U) hcardU (hH.induce U)
    let eOpt : Option U ≃ W :=
      { toFun := fun o ↦ o.elim v₀ Subtype.val
        invFun := fun w ↦ if hw : w = v₀ then none else some ⟨w, hw⟩
        left_inv := fun | none => by simp | some u => by simp [show u.val ≠ v₀ from u.property]
        right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
    let σ : Fin (m + 1) ≃ W := (finSuccEquiv m).trans ((Equiv.optionCongr τ).trans eOpt)
    refine ⟨σ, fun i j k hij hik hjk hji hik' ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      exact hv₀ (by simpa [σ, eOpt] using hji) (by simpa [σ, eOpt] using hik')
        (σ.injective.ne hjk)
    | succ i' =>
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (i := j) fun h ↦ Fin.not_lt_zero _ (h ▸ hij)
      obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (i := k) fun h ↦ Fin.not_lt_zero _ (h ▸ hik)
      simp_rw [show ∀ r : Fin m, σ r.succ = (τ r).val by intro r; simp [σ, eOpt]] at hji hik' ⊢
      exact induce_adj.mp (hτ (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hik)
        (fun h ↦ hjk (congrArg Fin.succ h)) (induce_adj.mpr hji) (induce_adj.mpr hik'))

/-- **Digraph Fulkerson–Gross**: finite `D` is chordal iff it admits a PEO `Fin |V| ≃ V`. -/
theorem isChordal_iff_exists_isPerfectElimination [Fintype V] :
    D.IsChordal ↔ ∃ σ : Fin (Fintype.card V) ≃ V, D.IsPerfectElimination σ :=
  ⟨exists_isPerfectElimination_aux (Fintype.card V) D rfl, fun ⟨_, hσ⟩ ↦ hσ.isChordal⟩

private lemma isSymmetric_toSimpleGraphInclusive_adj (hsymm : D.IsSymmetric) {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ D.Adj u v := by
  simp only [toSimpleGraphInclusive_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id (@hsymm _ _), .inl⟩

/-- In symmetric `D`, `v` is di-simplicial iff `v` is simplicial in `D.toSimpleGraphInclusive`. -/
theorem isDiSimplicial_iff_isSimplicial_toSimpleGraphInclusive (hsymm : D.IsSymmetric) (v : V) :
    D.IsDiSimplicial v ↔ D.toSimpleGraphInclusive.IsSimplicial v := by
  rw [SimpleGraph.isSimplicial_iff, SimpleGraph.isClique_iff]
  refine ⟨fun h u hu w hw hne ↦ ?_, fun h u w huv hvw hne ↦ ?_⟩
  · rw [SimpleGraph.mem_neighborSet, isSymmetric_toSimpleGraphInclusive_adj hsymm] at hu hw
    exact (isSymmetric_toSimpleGraphInclusive_adj hsymm).mpr ⟨hne, h (@hsymm _ _ hu.2) hw.2 hne⟩
  · by_cases huv_eq : u = v; · exact huv_eq ▸ hvw
    by_cases hwv_eq : w = v; · exact hwv_eq ▸ huv
    exact ((isSymmetric_toSimpleGraphInclusive_adj hsymm).mp
      (h ((isSymmetric_toSimpleGraphInclusive_adj hsymm).mpr ⟨Ne.symm huv_eq, @hsymm _ _ huv⟩)
        ((isSymmetric_toSimpleGraphInclusive_adj hsymm).mpr ⟨Ne.symm hwv_eq, hvw⟩) hne)).2

theorem isDiSimplicial_toDigraph_iff (G : SimpleGraph V) (v : V) :
    G.toDigraph.IsDiSimplicial v ↔ G.IsSimplicial v := by
  simpa using isDiSimplicial_iff_isSimplicial_toSimpleGraphInclusive G.isSymmetric_toDigraph v

/-- In symmetric `D`, `σ` is a PEO iff `σ` is a PEO of `D.toSimpleGraphInclusive`. -/
theorem isPerfectElimination_iff_simpleGraph_isPerfectElimination (hsymm : D.IsSymmetric)
    {n : ℕ} (σ : Fin n ≃ V) :
    D.IsPerfectElimination σ ↔ D.toSimpleGraphInclusive.IsPerfectElimination σ := by
  simp only [isPerfectElimination_iff, SimpleGraph.isPerfectElimination_iff,
    isSymmetric_toSimpleGraphInclusive_adj hsymm]
  exact ⟨fun h _ _ _ hij hik hjk hij' hik' ↦
      ⟨σ.injective.ne hjk, h hij hik hjk (@hsymm _ _ hij'.2) hik'.2⟩,
    fun h _ _ _ hij hik hjk hji hik' ↦
      (h hij hik hjk ⟨σ.injective.ne hij.ne, @hsymm _ _ hji⟩
        ⟨σ.injective.ne hik.ne, hik'⟩).2⟩

theorem isPerfectElimination_toDigraph_iff (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) :
    G.toDigraph.IsPerfectElimination σ ↔ G.IsPerfectElimination σ := by
  simpa using isPerfectElimination_iff_simpleGraph_isPerfectElimination G.isSymmetric_toDigraph σ

/-- Every vertex of a digraph with transitive adjacency relation is di-simplicial. -/
theorem isDiSimplicial_of_isTrans (htrans : IsTrans V D.Adj) (v : V) : D.IsDiSimplicial v :=
  fun _ _ huv hvw _ ↦ htrans.trans _ _ _ huv hvw

/-- Every digraph with transitive adjacency relation is chordal. -/
theorem isChordal_of_isTrans (htrans : IsTrans V D.Adj) : D.IsChordal :=
  fun _ ⟨v, hv⟩ ↦ ⟨⟨v, hv⟩, fun _ _ huv hvw _ ↦
    induce_adj.mpr (htrans.trans _ _ _ (induce_adj.mp huv) (induce_adj.mp hvw))⟩

/-- Every linear-order transitive tournament `ofLinearOrder l` is chordal. -/
theorem isChordal_ofLinearOrder (l : LinearOrder V) : (ofLinearOrder l).IsChordal :=
  isChordal_of_isTrans (isTrans_ofLinearOrder l)

/-- An oriented digraph has transitive adjacency if and only if every vertex is di-simplicial. -/
theorem IsOriented.isTrans_iff_forall_isDiSimplicial (hor : D.IsOriented) :
    IsTrans V D.Adj ↔ ∀ v : V, D.IsDiSimplicial v :=
  ⟨isDiSimplicial_of_isTrans,
   fun hsimp ↦ ⟨fun _ _ _ huv hvw ↦ hsimp _ huv hvw fun heq ↦ hor huv (heq ▸ hvw)⟩⟩

/-- An oriented digraph in which every vertex is di-simplicial is chordal. -/
theorem IsOriented.isChordal_of_forall_isDiSimplicial (hor : D.IsOriented)
    (hsimp : ∀ v : V, D.IsDiSimplicial v) : D.IsChordal :=
  isChordal_of_isTrans ((hor.isTrans_iff_forall_isDiSimplicial).mpr hsimp)
end ChordalAndPEO

/-! ### 3. Induced Directed Cycles, Simple-Graph Bridges, and Asymmetric Cycle Obstructions -/

section InducedCyclesAndBridges
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

private lemma mod_add_one_eq_ite {x L : ℕ} (hx : x < L) :
    (x + 1) % L = if x + 1 < L then x + 1 else 0 := by
  split_ifs with h <;> first | exact Nat.mod_eq_of_lt h | rw [show x + 1 = L by omega, Nat.mod_self]

private lemma isDirectedCycle_reverse {C : List V} (hC : D.IsDirectedCycle C) :
    D.reverse.IsDirectedCycle C.reverse := by
  refine ⟨List.reverse_ne_nil_iff.mpr hC.ne_nil, List.nodup_reverse.mpr hC.nodup,
    List.isChain_reverse.mpr hC.isChain, ?_⟩
  rw [List.getLast_reverse, List.head_reverse, reverse_adj]; exact hC.adj_getLast_head

/-- Every cyclic step along a directed cycle `C` is an arc of `D`. -/
theorem IsDirectedCycle.adj_mod_succ {C : List V} (hC : D.IsDirectedCycle C) (i : Fin C.length) :
    D.Adj (C[i.val]'i.isLt)
      (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hC.ne_nil))) := by
  by_cases hlt : i.val + 1 < C.length
  · simp_rw [Nat.mod_eq_of_lt hlt]; exact List.isChain_iff_getElem.mp hC.isChain i.val hlt
  · simp_rw [show (i.val + 1) % C.length = 0 by rw [show i.val + 1 =
      C.length by omega, Nat.mod_self]]
    rw [show C[i.val]'i.isLt = C.getLast hC.ne_nil by rw [List.getLast_eq_getElem]; congr 1; omega,
      ← List.head_eq_getElem_zero]; exact hC.adj_getLast_head

/-- Every directed cycle in an oriented digraph has length at least `3`. -/
theorem IsDirectedCycle.three_le_length_of_isOriented {C : List V} (hC : D.IsDirectedCycle C)
    (hor : D.IsOriented) : 3 ≤ C.length := by
  have h2 := hC.two_le_length_of_isLoopless hor.isLoopless
  by_contra hlt; have hlen : C.length = 2 := by omega
  have h01 := hC.adj_mod_succ ⟨0, by omega⟩; have h10 := hC.adj_mod_succ ⟨1, by omega⟩
  simp only [hlen] at h01 h10; exact hor h01 h10

/-- A directed cycle `C` is *induced* if `D.toSimpleGraphInclusive` has no non-cycle chords. -/
def IsInducedDirectedCycle (D : Digraph V) (C : List V) : Prop :=
  D.IsDirectedCycle C ∧ ∀ ⦃i j : Fin C.length⦄, D.toSimpleGraphInclusive.Adj C[i.val] C[j.val] →
    (i.val + 1) % C.length = j.val ∨ (j.val + 1) % C.length = i.val

lemma isInducedDirectedCycle_def (D : Digraph V) (C : List V) : D.IsInducedDirectedCycle C =
    (D.IsDirectedCycle C ∧ ∀ ⦃i j : Fin C.length⦄, D.toSimpleGraphInclusive.Adj C[i.val] C[j.val] →
      (i.val + 1) % C.length = j.val ∨ (j.val + 1) % C.length = i.val) := rfl

@[grind =] theorem isInducedDirectedCycle_iff {C : List V} : D.IsInducedDirectedCycle C ↔
    D.IsDirectedCycle C ∧ ∀ ⦃i j : Fin C.length⦄, D.toSimpleGraphInclusive.Adj C[i.val] C[j.val] →
      (i.val + 1) % C.length = j.val ∨ (j.val + 1) % C.length = i.val := .rfl

/-- Every induced directed cycle is a directed cycle of `D`. -/
theorem IsInducedDirectedCycle.isDirectedCycle {C : List V} (hC : D.IsInducedDirectedCycle C) :
    D.IsDirectedCycle C := hC.1

/-- Reversing `D` and `C` preserves induced directed cycles. -/
theorem IsInducedDirectedCycle.reverse {C : List V} (hC : D.IsInducedDirectedCycle C) :
    D.reverse.IsInducedDirectedCycle C.reverse := by
  refine ⟨isDirectedCycle_reverse hC.1, fun i j hadj ↦ ?_⟩
  rw [toSimpleGraphInclusive_reverse] at hadj; simp only [List.getElem_reverse] at hadj
  have hi := Nat.lt_of_lt_of_eq i.isLt List.length_reverse
  have hj := Nat.lt_of_lt_of_eq j.isLt List.length_reverse
  have step (a b : ℕ) (ha : a < C.length) (hb : b < C.length)
      (h : (C.length - 1 - a + 1) % C.length = C.length - 1 - b) : (b + 1) % C.length = a := by
    rw [mod_add_one_eq_ite (by omega : C.length - 1 - a < C.length)] at h
    rw [mod_add_one_eq_ite hb]; split_ifs at h ⊢ <;> omega
  rw [congrArg ((i.val + 1) % ·) List.length_reverse, congrArg ((j.val +
      1) % ·) List.length_reverse]
  exact (hC.2 (i := ⟨C.length - 1 - i.val, by omega⟩) (j := ⟨C.length - 1 - j.val, by omega⟩)
    hadj).elim (fun h ↦ .inr (step i.val j.val hi hj h)) (fun h ↦ .inl (step j.val i.val hj hi h))

@[simp] theorem isInducedDirectedCycle_reverse_iff {C : List V} :
    D.reverse.IsInducedDirectedCycle C.reverse ↔ D.IsInducedDirectedCycle C :=
  ⟨fun h ↦ reverse_reverse D ▸ List.reverse_reverse C ▸ h.reverse, IsInducedDirectedCycle.reverse⟩

/-- Cyclic rotation preserves induced directed cycles. -/
theorem IsInducedDirectedCycle.rotate {C : List V} (hC : D.IsInducedDirectedCycle C) (k : ℕ) :
    D.IsInducedDirectedCycle (C.rotate k) := by
  refine ⟨hC.1.rotate k, fun i j hadj ↦ ?_⟩
  rw [List.getElem_rotate, List.getElem_rotate] at hadj
  have hi := Nat.lt_of_lt_of_eq i.isLt (List.length_rotate C k)
  have hj := Nat.lt_of_lt_of_eq j.isLt (List.length_rotate C k)
  have step (a b : ℕ) (hb : b < C.length)
      (h : ((a + k) % C.length + 1) % C.length = (b + k) % C.length) :
      (a + 1) % C.length = b := by
    have hm : k + (a + 1) % C.length ≡ k + b [MOD C.length] := by
      change _ % _ = _; rwa [Nat.add_mod_mod, show k + (a + 1) = a + k + 1 by omega,
        ← Nat.mod_add_mod, Nat.add_comm k b]
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hb] using hm.add_left_cancel' k
  rw [congrArg ((i.val + 1) % ·) (List.length_rotate C k),
    congrArg ((j.val + 1) % ·) (List.length_rotate C k)]
  exact (hC.2 (i := ⟨(i.val + k) % C.length, Nat.mod_lt _ (by omega)⟩)
      (j := ⟨(j.val + k) % C.length, Nat.mod_lt _ (by omega)⟩) hadj).elim
    (fun h ↦ .inl (step i.val j.val hj h)) (fun h ↦ .inr (step j.val i.val hi h))

/-- Cyclic list equivalence preserves induced directed cycles. -/
theorem IsInducedDirectedCycle.of_isRotated {C C' : List V} (hC : D.IsInducedDirectedCycle C)
    (hrot : C ~r C') : D.IsInducedDirectedCycle C' := let ⟨k, hk⟩ := hrot; hk ▸ hC.rotate k

/-- Pushing forward an induced directed cycle along `D.Embedding E` preserves it. -/
theorem IsInducedDirectedCycle.map_embedding (f : D.Embedding E) {C : List V}
    (hC : D.IsInducedDirectedCycle C) : E.IsInducedDirectedCycle (C.map f) := by
  refine ⟨⟨List.map_eq_nil_iff.not.mpr hC.1.ne_nil, hC.1.nodup.map f.injective, ?_, ?_⟩, ?_⟩
  · rw [List.isChain_map]; exact hC.1.isChain.imp fun _ _ h ↦ f.map_rel_iff.mpr h
  · rw [List.getLast_map, List.head_map]; exact f.map_rel_iff.mpr hC.1.adj_getLast_head
  · intro i j hadj; simp only [List.getElem_map] at hadj
    rw [congrArg ((i.val + 1) % ·) (List.length_map f), congrArg ((j.val +
        1) % ·) (List.length_map f)]
    exact hC.2 (i := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (List.length_map f)⟩)
      (j := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (List.length_map f)⟩)
      (f.toSimpleGraphInclusive.map_adj_iff.mp hadj)

private lemma exists_cycle_prev_next {L i : ℕ} (h3 : 3 ≤ L) (hi : i < L) :
    ∃ p q : ℕ, p < L ∧ q < L ∧ (p + 1) % L = i ∧ (i + 1) % L = q ∧ p ≠ q ∧
      (L = 3 → (q + 1) % L = p) ∧ (4 ≤ L → (p + 1) % L ≠ q ∧ (q + 1) % L ≠ p) := by
  let p := if i = 0 then L - 1 else i - 1; let q := if i + 1 < L then i + 1 else 0
  have hp : p < L := by dsimp [p]; split_ifs <;> omega
  have hq : q < L := by dsimp [q]; split_ifs <;> omega
  have hp1 : (p + 1) % L = i := by rw [mod_add_one_eq_ite hp]; dsimp [p]; split_ifs <;> omega
  have hq1 : (i + 1) % L = q := by rw [mod_add_one_eq_ite hi]
  refine ⟨p, q, hp, hq, hp1, hq1, by dsimp [p, q]; split_ifs <;> omega, fun _ ↦ ?_,
    fun _ ↦ ⟨by rw [hp1]; dsimp [q]; split_ifs <;> omega, ?_⟩⟩
  · rw [mod_add_one_eq_ite hq]; dsimp [p, q]; split_ifs <;> omega
  · rw [mod_add_one_eq_ite hq]; dsimp [p, q]; split_ifs <;> omega

private lemma exists_chord_of_isChordal_isDirectedCycle {C : List V} (hC : D.IsDirectedCycle C)
    (h3 : 3 ≤ C.length) (hD : D.IsChordal) :
    ∃ p q : Fin C.length, C[p.val] ≠ C[q.val] ∧ D.Adj C[p.val] C[q.val] ∧
      (C.length = 3 → (q.val + 1) % C.length = p.val) ∧
      (4 ≤ C.length → (p.val + 1) % C.length ≠ q.val ∧ (q.val + 1) % C.length ≠ p.val) := by
  obtain ⟨v, hv⟩ := hD {x | x ∈ C} (List.exists_mem_of_ne_nil C hC.ne_nil)
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem v.property
  obtain ⟨p, q, hp_lt, hq_lt, hp_succ, hq_succ, hpq_idx, h3c, h4c⟩ := exists_cycle_prev_next h3 hi
  have hpq_ne : C[p] ≠ C[q] := fun heq ↦ hpq_idx (Fin.mk.inj
    ((List.nodup_iff_injective_getElem.mp hC.nodup) (a₁ := ⟨p, hp_lt⟩) (a₂ := ⟨q, hq_lt⟩) heq))
  exact ⟨⟨p, hp_lt⟩, ⟨q, hq_lt⟩, hpq_ne, induce_adj.mp (hv (u := ⟨C[p], List.getElem_mem _⟩)
    (induce_adj.mpr (by simpa only [hp_succ, hiv] using hC.adj_mod_succ ⟨p, hp_lt⟩))
    (w := ⟨C[q], List.getElem_mem _⟩)
    (induce_adj.mpr (by simpa only [hq_succ, hiv] using hC.adj_mod_succ ⟨i, hi⟩))
    (Subtype.coe_ne_coe.mp hpq_ne)), h3c, h4c⟩

/-- No chordal digraph contains an induced directed cycle of length at least `4`. -/
theorem IsInducedDirectedCycle.not_isChordal_of_four_le {C : List V}
    (hC : D.IsInducedDirectedCycle C) (hlen : 4 ≤ C.length) : ¬ D.IsChordal := fun hD ↦ by
  obtain ⟨p, q, hne, hadj, _, h4⟩ := exists_chord_of_isChordal_isDirectedCycle hC.1 (by omega) hD
  rcases hC.2 ((toSimpleGraphInclusive_adj D _ _).mpr ⟨hne, .inl hadj⟩) with h1 | h2
  exacts [(h4 hlen).1 h1, (h4 hlen).2 h2]

/-- If `D` is chordal, `D.symmPart` contains no induced directed cycle of length at least `4`. -/
theorem IsChordal.not_exists_isInducedDirectedCycle_symmPart_four_le (hD : D.IsChordal) :
    ¬ ∃ C : List V, D.symmPart.IsInducedDirectedCycle C ∧ 4 ≤ C.length :=
  fun ⟨_, hC, hlen⟩ ↦ hC.not_isChordal_of_four_le hlen hD.isChordal_symmPart

private lemma cycleGraph_to_isInducedDirectedCycle {H : Digraph V} (hsymm : H.IsSymmetric)
    {m : ℕ} (hm : 4 ≤ m) (f : SimpleGraph.cycleGraph m ↪g H.toSimpleGraphInclusive) :
    H.IsInducedDirectedCycle (List.ofFn f) ∧ (List.ofFn f).length = m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 4 := ⟨m - 4, by omega⟩
  have hClen : (List.ofFn f).length = d + 4 := List.length_ofFn
  have hstep (k : Fin (d + 4)) : H.Adj (f k) (f (k + 1)) :=
    ((isSymmetric_toSimpleGraphInclusive_adj hsymm).mp
      (f.map_adj_iff.2 (TauCeti.cycleGraph_adj_add_one (by omega) k))).2
  have add1_val (x : Fin (d + 4)) : (x + 1).val = (x.val + 1) % (d + 4) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < d + 4)]
  refine ⟨⟨⟨by rw [List.ne_nil_iff_length_pos, hClen]; omega, (List.nodup_ofFn).mpr f.injective,
    ?_, ?_⟩, fun i j hadj ↦ ?_⟩, hClen⟩
  · rw [List.isChain_iff_getElem]; intro i hi; rw [hClen] at hi; simp only [List.getElem_ofFn]
    exact (Fin.ext (by rw [add1_val, Nat.mod_eq_of_lt hi]) :
      (⟨i, by omega⟩ + 1 : Fin (d + 4)) = ⟨i + 1, hi⟩) ▸ hstep ⟨i, by omega⟩
  · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]; simp only [hClen, List.getElem_ofFn]
    exact (Fin.ext (by rw [add1_val]; simp) :
      (⟨d + 3, by omega⟩ + 1 : Fin (d + 4)) = ⟨0, by omega⟩) ▸ hstep ⟨d + 3, by omega⟩
  · simp only [List.getElem_ofFn] at hadj
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (f.map_adj_iff.mp hadj) with h1 | h2
    · exact .inl (by simpa [hClen, add1_val] using (congrArg Fin.val h1).symm)
    · exact .inr (by simpa [hClen, add1_val] using (congrArg Fin.val h2).symm)

/-- For any chordal digraph `D`, `D.toSimpleGraphStrict` is chordal. -/
theorem IsChordal.isChordal_toSimpleGraphStrict (hD : D.IsChordal) :
    D.toSimpleGraphStrict.IsChordal := by
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm; refine ⟨fun f ↦ ?_⟩
  rw [← toSimpleGraphInclusive_symmPart D] at f
  obtain ⟨hC, hlen⟩ := cycleGraph_to_isInducedDirectedCycle (isSymmetric_symmPart D) hm f
  exact hC.not_isChordal_of_four_le (hlen.symm ▸ hm) hD.isChordal_symmPart

/-- For any symmetric chordal digraph `D`, `D.toSimpleGraphInclusive` is chordal. -/
theorem IsChordal.isChordal_toSimpleGraphInclusive (hD : D.IsChordal) (hsymm : D.IsSymmetric) :
    D.toSimpleGraphInclusive.IsChordal := by
  simpa only [← toSimpleGraphInclusive_symmPart, symmPart_of_isSymmetric hsymm] using
    hD.isChordal_toSimpleGraphStrict

/-- A finite symmetric digraph `D` is chordal iff `D.toSimpleGraphInclusive` is chordal. -/
theorem isChordal_iff_isChordal_toSimpleGraphInclusive [Finite V] (hsymm : D.IsSymmetric) :
    D.IsChordal ↔ D.toSimpleGraphInclusive.IsChordal := by
  cases nonempty_fintype V; rw [isChordal_iff_exists_isPerfectElimination,
    SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  exact exists_congr fun σ ↦ isPerfectElimination_iff_simpleGraph_isPerfectElimination hsymm σ

theorem isChordal_toDigraph_iff [Finite V] (G : SimpleGraph V) :
    G.toDigraph.IsChordal ↔ G.IsChordal := by
  simpa using isChordal_iff_isChordal_toSimpleGraphInclusive G.isSymmetric_toDigraph

theorem isChordal_symmPart_iff_isChordal_toSimpleGraphStrict [Finite V] (D : Digraph V) :
    D.symmPart.IsChordal ↔ D.toSimpleGraphStrict.IsChordal := by
  rw [isChordal_iff_isChordal_toSimpleGraphInclusive (isSymmetric_symmPart D),
    toSimpleGraphInclusive_symmPart]

/-- Golumbic cycle characterization for finite symmetric digraphs via `cycleGraph m` embeddings. -/
theorem isChordal_iff_forall_isEmpty_cycleGraph_embedding_of_isSymmetric [Finite V]
    (hsymm : D.IsSymmetric) : D.IsChordal ↔
      ∀ m : ℕ, 4 ≤ m → IsEmpty (SimpleGraph.cycleGraph m ↪g D.toSimpleGraphInclusive) :=
  (isChordal_iff_isChordal_toSimpleGraphInclusive hsymm).trans
    SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding

/-- Golumbic cycle characterization for finite loopless symmetric digraphs via bidirected cycles. -/
theorem isChordal_iff_forall_isEmpty_cycleGraph_toDigraph_of_isSymmetric [Finite V]
    (hsymm : D.IsSymmetric) (hloop : D.IsLoopless) : D.IsChordal ↔
      ∀ m : ℕ, 4 ≤ m → IsEmpty ((SimpleGraph.cycleGraph m).toDigraph.Embedding D) := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding_of_isSymmetric hsymm]
  refine forall₂_congr fun m _ ↦ ⟨fun he ↦ ⟨fun f ↦ he.false
    { toEmbedding := f.toEmbedding
      map_rel_iff' := fun {_ _} ↦ (isSymmetric_toSimpleGraphInclusive_adj hsymm).trans
        ⟨fun ⟨_, h⟩ ↦ f.map_rel_iff.mp h, fun h ↦ ⟨f.injective.ne h.ne, f.map_rel_iff.mpr h⟩⟩ }⟩,
    fun he ↦ ⟨fun f ↦ he.false { toEmbedding := f.toEmbedding, map_rel_iff' := fun {_ _} ↦
      ⟨fun h ↦ f.map_adj_iff.mp ((isSymmetric_toSimpleGraphInclusive_adj hsymm).mpr
        ⟨hloop.ne_of_adj h, h⟩),
       fun h ↦ ((isSymmetric_toSimpleGraphInclusive_adj hsymm).mp (f.map_adj_iff.mpr h)).2⟩ }⟩⟩

/-- Golumbic induced-cycle characterization for finite symmetric digraphs. -/
theorem isChordal_iff_not_exists_isInducedDirectedCycle_four_le_of_isSymmetric [Finite V]
    (hsymm : D.IsSymmetric) :
    D.IsChordal ↔ ¬ ∃ C : List V, D.IsInducedDirectedCycle C ∧ 4 ≤ C.length :=
  ⟨fun hD ⟨_, hC, hlen⟩ ↦ hC.not_isChordal_of_four_le hlen hD, fun hno ↦
    (isChordal_iff_forall_isEmpty_cycleGraph_embedding_of_isSymmetric hsymm).mpr fun _ hm ↦
      ⟨fun f ↦ let ⟨hC, hlen⟩ := cycleGraph_to_isInducedDirectedCycle hsymm hm f
        hno ⟨_, hC, hlen.symm ▸ hm⟩⟩⟩

theorem isChordal_symmPart_iff_not_exists_isInducedDirectedCycle_four_le [Finite V]
    (D : Digraph V) :
    D.symmPart.IsChordal ↔ ¬ ∃ C : List V, D.symmPart.IsInducedDirectedCycle C ∧ 4 ≤ C.length :=
  isChordal_iff_not_exists_isInducedDirectedCycle_four_le_of_isSymmetric (isSymmetric_symmPart D)

/-- An *induced asymmetric cycle* is a directed cycle in `D.asymPart` induced in `D`. -/
def IsInducedAsymCycle (D : Digraph V) (C : List V) : Prop :=
  D.asymPart.IsDirectedCycle C ∧ D.IsInducedDirectedCycle C

lemma isInducedAsymCycle_def (D : Digraph V) (C : List V) :
    D.IsInducedAsymCycle C = (D.asymPart.IsDirectedCycle C ∧ D.IsInducedDirectedCycle C) := rfl

@[grind =] theorem isInducedAsymCycle_iff {C : List V} :
    D.IsInducedAsymCycle C ↔ D.asymPart.IsDirectedCycle C ∧ D.IsInducedDirectedCycle C := .rfl

theorem isInducedAsymCycle_iff_isInducedDirectedCycle_and_not_reverse_adj {C : List V} :
    D.IsInducedAsymCycle C ↔ D.IsInducedDirectedCycle C ∧
      ∀ i : Fin C.length,
        ¬ D.Adj (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i))) (C[i.val]'i.isLt) := by
  refine ⟨fun ⟨hA, hI⟩ ↦ ⟨hI, fun i ↦ (hA.adj_mod_succ i).2⟩, fun ⟨hI, hrev⟩ ↦ ⟨?_, hI⟩⟩
  refine ⟨hI.1.ne_nil, hI.1.nodup, ?_, ⟨hI.1.adj_getLast_head, ?_⟩⟩
  · rw [List.isChain_iff_getElem]; intro i hi
    refine ⟨List.isChain_iff_getElem.mp hI.1.isChain i hi, ?_⟩
    simpa [Nat.mod_eq_of_lt (show i + 1 < C.length by omega)] using hrev ⟨i, by omega⟩
  · have hpos : 0 < C.length := List.length_pos_iff.mpr hI.1.ne_nil
    have hlast := hrev ⟨C.length - 1, Nat.sub_lt hpos zero_lt_one⟩
    simp_rw [show (C.length - 1 + 1) % C.length = 0 by rw [Nat.sub_add_cancel hpos, Nat.mod_self]]
      at hlast
    rwa [List.getLast_eq_getElem, List.head_eq_getElem_zero]

/-- Every induced asymmetric directed cycle in `D` has length at least `3`. -/
theorem IsInducedAsymCycle.three_le_length {C : List V} (hC : D.IsInducedAsymCycle C) :
    3 ≤ C.length := hC.1.three_le_length_of_isOriented D.isOriented_asymPart

/-- Reversing `D` and `C` preserves induced asymmetric directed cycles. -/
theorem IsInducedAsymCycle.reverse {C : List V} (hC : D.IsInducedAsymCycle C) :
    D.reverse.IsInducedAsymCycle C.reverse :=
  ⟨by simpa [asymPart_reverse] using isDirectedCycle_reverse hC.1, hC.2.reverse⟩

/-- Cyclic rotation preserves induced asymmetric directed cycles. -/
theorem IsInducedAsymCycle.rotate {C : List V} (hC : D.IsInducedAsymCycle C) (k : ℕ) :
    D.IsInducedAsymCycle (C.rotate k) := ⟨hC.1.rotate k, hC.2.rotate k⟩

/-- Pushing forward an induced asymmetric directed cycle along a digraph embedding preserves it. -/
theorem IsInducedAsymCycle.map_embedding (f : D.Embedding E) {C : List V}
    (hC : D.IsInducedAsymCycle C) : E.IsInducedAsymCycle (C.map f) := by
  refine ⟨⟨List.map_eq_nil_iff.not.mpr hC.1.ne_nil, hC.1.nodup.map f.injective, ?_, ?_⟩,
    hC.2.map_embedding f⟩
  · rw [List.isChain_map]; exact hC.1.isChain.imp fun _ _ h ↦ f.asymPart.map_rel_iff.mpr h
  · rw [List.getLast_map, List.head_map]; exact f.asymPart.map_rel_iff.mpr hC.1.adj_getLast_head

/-- No chordal digraph contains an induced asymmetric directed cycle. -/
theorem IsInducedAsymCycle.not_isChordal {C : List V} (hC : D.IsInducedAsymCycle C) :
    ¬ D.IsChordal := fun hD ↦ by
  by_cases h4 : 4 ≤ C.length
  · exact hC.2.not_isChordal_of_four_le h4 hD
  · obtain ⟨p, q, _, hadj, h3c, _⟩ :=
      exists_chord_of_isChordal_isDirectedCycle hC.2.1 hC.three_le_length hD
    exact (by simpa only [h3c (by have := hC.three_le_length; omega)] using
      hC.1.adj_mod_succ q : D.asymPart.Adj C[q.val] C[p.val]).2 hadj

/-- Every chordal digraph is free of induced asymmetric directed cycles. -/
theorem IsChordal.not_exists_isInducedAsymCycle (hD : D.IsChordal) :
    ¬ ∃ C : List V, D.IsInducedAsymCycle C := fun ⟨_, hC⟩ ↦ hC.not_isChordal hD
end InducedCyclesAndBridges

/-! ### 4. Meister–Telle Forbidden Semicomplete Subdigraphs and Witnesses -/

section SemicompleteForbidden
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- Decidability of `Digraph.IsLoopless` on a finite digraph. -/
scoped instance instDecidableIsLoopless [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Decidable D.IsLoopless := decidable_of_iff' _ isLoopless_iff

/-- Decidability of `Digraph.IsSemicomplete` on a finite digraph. -/
scoped instance instDecidableIsSemicomplete [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Decidable D.IsSemicomplete := decidable_of_iff' _ isSemicomplete_iff

/-- Meister–Telle forbidden 4-vertex semicomplete digraph (a): `0→1,1→2,2→3,3→0,3→2,0↔2,1↔3`. -/
def forbiddenSemA : Digraph (Fin 4) := ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ (v = 0 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2))⟩

lemma forbiddenSemA_def : forbiddenSemA = ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ (v = 0 ∨ v = 3)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2))⟩ := rfl

@[simp, grind =] theorem forbiddenSemA_adj (u v : Fin 4) : forbiddenSemA.Adj u v ↔
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2)) := .rfl

/-- Decidable adjacency instance for `forbiddenSemA`. -/
instance instDecidableRelForbiddenSemAAdj : DecidableRel forbiddenSemA.Adj :=
  fun u v ↦ decidable_of_iff' _ (forbiddenSemA_adj u v)

/-- Meister–Telle forbidden 4-vertex semicomplete digraph (b): `0→1,1→2,2→3,3→0,0↔2,1↔3`. -/
def forbiddenSemB : Digraph (Fin 4) := ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ (v = 0 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 1))⟩

lemma forbiddenSemB_def : forbiddenSemB = ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ (v = 0 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 1))⟩ := rfl

@[simp, grind =] theorem forbiddenSemB_adj (u v : Fin 4) : forbiddenSemB.Adj u v ↔
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ (v = 0 ∨ v = 3)) ∨ (u = 3 ∧ (v = 0 ∨ v = 1)) := .rfl

/-- Decidable adjacency instance for `forbiddenSemB`. -/
instance instDecidableRelForbiddenSemBAdj : DecidableRel forbiddenSemB.Adj :=
  fun u v ↦ decidable_of_iff' _ (forbiddenSemB_adj u v)

/-- Meister–Telle forbidden 4-vertex semicomplete digraph (c): `0→1,1→2,3→2,3→0,0↔2,1↔3`. -/
def forbiddenSemC : Digraph (Fin 4) := ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2))⟩

lemma forbiddenSemC_def : forbiddenSemC = ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
  (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2))⟩ := rfl

@[simp, grind =] theorem forbiddenSemC_adj (u v : Fin 4) : forbiddenSemC.Adj u v ↔
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ (v = 0 ∨ v = 1 ∨ v = 2)) := .rfl

/-- Decidable adjacency instance for `forbiddenSemC`. -/
instance instDecidableRelForbiddenSemCAdj : DecidableRel forbiddenSemC.Adj :=
  fun u v ↦ decidable_of_iff' _ (forbiddenSemC_adj u v)

/-- `forbiddenSemA` is loopless. -/
theorem isLoopless_forbiddenSemA : forbiddenSemA.IsLoopless := by decide

/-- `forbiddenSemB` is loopless. -/
theorem isLoopless_forbiddenSemB : forbiddenSemB.IsLoopless := by decide

/-- `forbiddenSemC` is loopless. -/
theorem isLoopless_forbiddenSemC : forbiddenSemC.IsLoopless := by decide

/-- `forbiddenSemA` is semicomplete. -/
theorem isSemicomplete_forbiddenSemA : forbiddenSemA.IsSemicomplete := by decide

/-- `forbiddenSemB` is semicomplete. -/
theorem isSemicomplete_forbiddenSemB : forbiddenSemB.IsSemicomplete := by decide

/-- `forbiddenSemC` is semicomplete. -/
theorem isSemicomplete_forbiddenSemC : forbiddenSemC.IsSemicomplete := by decide

/-- `forbiddenSemA` is not chordal (no vertex is di-simplicial). -/
theorem not_isChordal_forbiddenSemA : ¬ forbiddenSemA.IsChordal :=
  not_isChordal_of_forall_not_isDiSimplicial (by decide)

/-- `forbiddenSemB` is not chordal (no vertex is di-simplicial). -/
theorem not_isChordal_forbiddenSemB : ¬ forbiddenSemB.IsChordal :=
  not_isChordal_of_forall_not_isDiSimplicial (by decide)

/-- `forbiddenSemC` is not chordal (no vertex is di-simplicial). -/
theorem not_isChordal_forbiddenSemC : ¬ forbiddenSemC.IsChordal :=
  not_isChordal_of_forall_not_isDiSimplicial (by decide)

/-- `cycTournamentFinThree` contains `[0, 1, 2]` as an induced asymmetric directed cycle. -/
theorem isInducedAsymCycle_cycTournamentFinThree :
    cycTournamentFinThree.IsInducedAsymCycle [0, 1, 2] := by
  refine ⟨⟨List.cons_ne_nil _ _, by decide, by simp [List.isChain_cons_cons, asymPart_adj],
    by simp [asymPart_adj]⟩, ⟨List.cons_ne_nil _ _, by decide, by simp [List.isChain_cons_cons],
    by decide⟩, fun i j _ ↦ ?_⟩; fin_cases i <;> fin_cases j <;> simp_all

/-- `cycTournamentFinThree` is not chordal. -/
theorem not_isChordal_cycTournamentFinThree : ¬ cycTournamentFinThree.IsChordal :=
  isInducedAsymCycle_cycTournamentFinThree.not_isChordal

/-- `forbiddenSemA` is self-converse. -/
def forbiddenSemAReverseIso : forbiddenSemA.reverse.Iso forbiddenSemA :=
  { toFun := ![1, 0, 3, 2], invFun := ![1, 0, 3, 2], left_inv := by decide, right_inv := by decide,
    map_rel_iff' := fun {u v} ↦ by
      rw [reverse_adj]; dsimp; fin_cases u <;> fin_cases v <;> decide }

/-- `forbiddenSemB` is self-converse. -/
def forbiddenSemBReverseIso : forbiddenSemB.reverse.Iso forbiddenSemB :=
  { toFun := ![0, 3, 2, 1], invFun := ![0, 3, 2, 1], left_inv := by decide, right_inv := by decide,
    map_rel_iff' := fun {u v} ↦ by
      rw [reverse_adj]; dsimp; fin_cases u <;> fin_cases v <;> decide }

/-- `forbiddenSemC` is self-converse. -/
def forbiddenSemCReverseIso : forbiddenSemC.reverse.Iso forbiddenSemC :=
  { toFun := ![1, 0, 3, 2], invFun := ![1, 0, 3, 2], left_inv := by decide, right_inv := by decide,
    map_rel_iff' := fun {u v} ↦ by
      rw [reverse_adj]; dsimp; fin_cases u <;> fin_cases v <;> decide }

/-- `cycTournamentFinThree` is self-converse. -/
def cycTournamentFinThreeReverseIso : cycTournamentFinThree.reverse.Iso cycTournamentFinThree :=
  { toFun := ![0, 2, 1], invFun := ![0, 2, 1], left_inv := by decide, right_inv := by decide,
    map_rel_iff' := fun {u v} ↦ by
      rw [reverse_adj]; dsimp; fin_cases u <;> fin_cases v <;> decide }

/-- `D` is *forbidden-semicomplete-free* if none of the four forbidden digraphs embeds in `D`. -/
def IsForbiddenSemicompleteFree (D : Digraph V) : Prop :=
  IsEmpty (forbiddenSemA.Embedding D) ∧ IsEmpty (forbiddenSemB.Embedding D) ∧
    IsEmpty (forbiddenSemC.Embedding D) ∧ IsEmpty (cycTournamentFinThree.Embedding D)

lemma isForbiddenSemicompleteFree_def (D : Digraph V) : D.IsForbiddenSemicompleteFree =
    (IsEmpty (forbiddenSemA.Embedding D) ∧ IsEmpty (forbiddenSemB.Embedding D) ∧
      IsEmpty (forbiddenSemC.Embedding D) ∧ IsEmpty (cycTournamentFinThree.Embedding D)) := rfl

@[grind =] theorem isForbiddenSemicompleteFree_iff : D.IsForbiddenSemicompleteFree ↔
    IsEmpty (forbiddenSemA.Embedding D) ∧ IsEmpty (forbiddenSemB.Embedding D) ∧
      IsEmpty (forbiddenSemC.Embedding D) ∧ IsEmpty (cycTournamentFinThree.Embedding D) := .rfl

/-- Pulling back along a digraph embedding preserves `IsForbiddenSemicompleteFree`. -/
theorem Embedding.isForbiddenSemicompleteFree (f : D.Embedding E)
    (hE : E.IsForbiddenSemicompleteFree) : D.IsForbiddenSemicompleteFree :=
  ⟨⟨fun g ↦ hE.1.false (g.trans f)⟩, ⟨fun g ↦ hE.2.1.false (g.trans f)⟩,
   ⟨fun g ↦ hE.2.2.1.false (g.trans f)⟩, ⟨fun g ↦ hE.2.2.2.false (g.trans f)⟩⟩

/-- Induced subdigraphs inherit `Digraph.IsForbiddenSemicompleteFree`. -/
theorem IsForbiddenSemicompleteFree.induce (hD : D.IsForbiddenSemicompleteFree) (S : Set V) :
    (D.induce S).IsForbiddenSemicompleteFree := (D.induceEmbedding S).isForbiddenSemicompleteFree hD

theorem Iso.isForbiddenSemicompleteFree_iff (φ : D.Iso E) :
    D.IsForbiddenSemicompleteFree ↔ E.IsForbiddenSemicompleteFree :=
  ⟨Embedding.isForbiddenSemicompleteFree φ.symm.toRelEmbedding,
   Embedding.isForbiddenSemicompleteFree φ.toRelEmbedding⟩

/-- Arc reversal preserves `IsForbiddenSemicompleteFree`. -/
theorem IsForbiddenSemicompleteFree.reverse (hD : D.IsForbiddenSemicompleteFree) :
    D.reverse.IsForbiddenSemicompleteFree :=
  ⟨⟨fun f ↦ hD.1.false (forbiddenSemAReverseIso.symm.toRelEmbedding.trans f.reverse)⟩,
   ⟨fun f ↦ hD.2.1.false (forbiddenSemBReverseIso.symm.toRelEmbedding.trans f.reverse)⟩,
   ⟨fun f ↦ hD.2.2.1.false (forbiddenSemCReverseIso.symm.toRelEmbedding.trans f.reverse)⟩,
   ⟨fun f ↦ hD.2.2.2.false (cycTournamentFinThreeReverseIso.symm.toRelEmbedding.trans f.reverse)⟩⟩

@[simp] theorem isForbiddenSemicompleteFree_reverse_iff :
    D.reverse.IsForbiddenSemicompleteFree ↔ D.IsForbiddenSemicompleteFree :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsForbiddenSemicompleteFree.reverse⟩

/-- Every chordal digraph is free of the four Meister–Telle forbidden semicomplete subdigraphs. -/
theorem IsChordal.isForbiddenSemicompleteFree (hD : D.IsChordal) :
    D.IsForbiddenSemicompleteFree :=
  ⟨⟨fun f ↦ not_isChordal_forbiddenSemA (f.isChordal hD)⟩,
   ⟨fun f ↦ not_isChordal_forbiddenSemB (f.isChordal hD)⟩,
   ⟨fun f ↦ not_isChordal_forbiddenSemC (f.isChordal hD)⟩,
   ⟨fun f ↦ not_isChordal_cycTournamentFinThree (f.isChordal hD)⟩⟩

private lemma symm_no_emb {n : ℕ} {F : Digraph (Fin (n + 1))} (hsymm : D.IsSymmetric)
    (h : F.Adj 0 1 ∧ ¬ F.Adj 1 0) : IsEmpty (F.Embedding D) :=
  ⟨fun f ↦ h.2 (f.map_rel_iff.mp (hsymm (f.map_rel_iff.mpr h.1)))⟩

/-- Every symmetric digraph is forbidden-semicomplete-free (each contains non-symmetric `0 → 1`). -/
theorem IsSymmetric.isForbiddenSemicompleteFree (hsymm : D.IsSymmetric) :
    D.IsForbiddenSemicompleteFree :=
  ⟨symm_no_emb hsymm (by decide), symm_no_emb hsymm (by decide),
   symm_no_emb hsymm (by decide), symm_no_emb hsymm (by decide)⟩

@[simp] theorem isForbiddenSemicompleteFree_bot : (⊥ : Digraph V).IsForbiddenSemicompleteFree :=
  (isSymmetric_iff.mpr fun _ _ ↦ False.elim).isForbiddenSemicompleteFree

/-- Every transitive tournament `ofLinearOrder l` is forbidden-semicomplete-free. -/
theorem isForbiddenSemicompleteFree_ofLinearOrder (l : LinearOrder V) :
    (ofLinearOrder l).IsForbiddenSemicompleteFree :=
  (isChordal_ofLinearOrder l).isForbiddenSemicompleteFree

/-- `symmPart` is chordal for all four Meister–Telle forbidden semicomplete subdigraphs. -/
theorem isChordal_symmPart_forbiddenSem :
    forbiddenSemA.symmPart.IsChordal ∧ forbiddenSemB.symmPart.IsChordal ∧
    forbiddenSemC.symmPart.IsChordal ∧ cycTournamentFinThree.symmPart.IsChordal := by
  refine ⟨IsPerfectElimination.isChordal (σ := Equiv.refl (Fin 4)) ?_,
    IsPerfectElimination.isChordal (σ := Equiv.refl (Fin 4)) ?_,
    IsPerfectElimination.isChordal (σ := Equiv.refl (Fin 4)) ?_,
    symmPart_of_isOriented isTournament_cycTournamentFinThree.isOriented ▸ isChordal_bot⟩
  all_goals intro i j k hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- Separation witnesses for transitivity, `symmPart`, symmetric `C₄`, and forbidden subgraphs. -/
theorem exists_chordal_and_independence_witnesses :
    ((ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsSemicomplete ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsChordal ∧
      (ofLinearOrder (inferInstance : LinearOrder (Fin 3))).IsForbiddenSemicompleteFree) ∧
    (cycTournamentFinThree.IsSemicomplete ∧ cycTournamentFinThree.symmPart.IsChordal ∧
      ¬ cycTournamentFinThree.IsChordal ∧ ¬ cycTournamentFinThree.IsForbiddenSemicompleteFree) ∧
    ((SimpleGraph.cycleGraph 4).toDigraph.IsSymmetric ∧
      (SimpleGraph.cycleGraph 4).toDigraph.IsForbiddenSemicompleteFree ∧
      ¬ (SimpleGraph.cycleGraph 4).toDigraph.IsChordal) := by
  refine ⟨⟨(isTournament_ofLinearOrder _).isSemicomplete, isChordal_ofLinearOrder _,
      isForbiddenSemicompleteFree_ofLinearOrder _⟩,
    ⟨isTournament_cycTournamentFinThree.isSemicomplete, isChordal_symmPart_forbiddenSem.2.2.2,
      not_isChordal_cycTournamentFinThree,
      fun h ↦ h.2.2.2.false (@RelEmbedding.refl _ cycTournamentFinThree.Adj)⟩,
    ⟨(SimpleGraph.cycleGraph 4).isSymmetric_toDigraph,
      (SimpleGraph.cycleGraph 4).isSymmetric_toDigraph.isForbiddenSemicompleteFree,
      fun hc ↦ SimpleGraph.not_isChordal_cycleGraph_four ((isChordal_toDigraph_iff _).mp hc)⟩⟩

end SemicompleteForbidden

end Digraph
