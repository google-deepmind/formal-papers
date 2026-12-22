module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Modular

/-!
# Generalized Digraph Substitution, Synchronous Neighbors, and Modules

This module develops generalized digraph substitution `D.subst H` ($D[H_i]$), synchronous
external neighbor compatibility (`Digraph.AreSyncNeighbors`), and digraph modular contraction
(`Digraph.IsNontrivialModule`, building on canonical `Digraph.IsModule` from
`PaperLib.Combinatorics.Digraph.Modular`) on arbitrary (possibly looped, empty, or infinite)
vertex types, building on `PaperLib.Combinatorics.Digraph.Connectivity` and
`PaperLib.Combinatorics.Digraph.Modular`:
1. **Generalized digraph substitution (`D[H_i]`)**: `Digraph.subst` on `Σ i: I, V i` with
   definitional/`simp` adjacency, looplessness, converse, symmetry, orientation, inclusive
   simple-graph and symmetric-core laws, `Iso.subst`, fiber/section embeddings, and strong
   connectivity (`subst_isStronglyConnected`, `IsStronglyConnected.of_subst`).
2. **Synchronous neighbors and modules**: `Digraph.AreSyncNeighbors`, synchronous-neighbor
   characterization of `Digraph.IsModule` (`Digraph.IsModule.syncNeighbors_or_not_adj`,
   `Digraph.isModule_iff_syncNeighbors`), `Digraph.IsNontrivialModule`, fiber modularity
   (`Digraph.IsModule.subst_fiber`), the **module-contraction substitution theorem**
   (`Digraph.moduleFiber`, `Digraph.moduleContractIso`, `Digraph.exists_iso_subst_moduleFiber`,
   strict finite cardinality reduction), and `Fin 3`/`Fin 4` witnesses.

### Boundary regimes
Because `D.subst H` ignores loops of `D`, `subst_isLoopless` needs no looplessness on `D`,
`isOriented_subst_iff` requires `D.IsLoopless` with nonempty fibers, and `sectionEmbedding`
requires `(H i).Adj (f i) (f i) ↔ D.Adj i i` (automatic when `D` and `H i` are loopless).
Every fiber `{p | p.1 = i}` of `D.subst H` (even an empty fiber) is a module of `D.subst H`,
`IsModule.syncNeighbors_or_not_adj` holds without nonemptiness (vacuously on `∅`), and
`moduleContractIso` holds even on looped digraphs.

## Main declarations

- `Digraph.subst`, `Digraph.subst_adj`, `Digraph.subst_adj_same`, `Digraph.subst_adj_of_ne`,
  `Digraph.subst_isLoopless`, `Digraph.subst_reverse`, `Digraph.subst_isSymmetric`,
  `Digraph.isSymmetric_subst_iff`, `Digraph.subst_isOriented`, `Digraph.isOriented_subst_iff`,
  `Digraph.subst_toSimpleGraphInclusive`, `Digraph.subst_inf_reverse`, `Digraph.Iso.subst`,
  `Digraph.fiberEmbedding`, `Digraph.sectionEmbedding`, `Digraph.IsLoopless.sectionEmbedding`,
  `Digraph.subst_isStronglyConnected`, `Digraph.IsStronglyConnected.of_subst`,
  `Digraph.isStronglyConnected_subst_iff`
- `Digraph.AreSyncNeighbors`, `Digraph.areSyncNeighbors_iff_adj`,
  `Digraph.AreSyncNeighbors.symm`, `Digraph.AreSyncNeighbors.trans`,
  `Digraph.AreSyncNeighbors.adj_left`, `Digraph.AreSyncNeighbors.adj_right`,
  `Digraph.AreSyncNeighbors.adj_in_iff`, `Digraph.AreSyncNeighbors.adj_out_iff`,
  `Digraph.areSyncNeighbors_reverse_iff`, `Digraph.AreSyncNeighbors.reverse`,
  `Digraph.Iso.areSyncNeighbors_iff`, `Digraph.areSyncNeighbors_induce_iff`,
  `Digraph.AreSyncNeighbors.induce`
- `Digraph.IsModule.syncNeighbors_or_not_adj`, `Digraph.isModule_iff_syncNeighbors`,
  `Digraph.IsModule.adj_in_iff`, `Digraph.IsModule.adj_out_iff`, `Digraph.IsModule.reverse`,
  `Digraph.Iso.isModule_iff`, `Digraph.IsNontrivialModule`, `Digraph.IsNontrivialModule.nonempty`,
  `Digraph.isNontrivialModule_reverse_iff`, `Digraph.Iso.isNontrivialModule_iff`,
  `Digraph.IsModule.subst_fiber`, `Digraph.moduleFiber`, `Digraph.moduleContractIso`,
  `Digraph.exists_iso_subst_moduleFiber`, `Digraph.card_quotient_lt_of_isNontrivialModule`,
  `Digraph.card_moduleFiber_lt_of_isNontrivialModule`
- `Digraph.modFinThree`, `Digraph.nonModFinThree`, `Digraph.modFinFour`,
  `Digraph.exists_fin_three_isNontrivialModule_and_not`,
  `Digraph.exists_fin_four_isStronglyConnected_isNontrivialModule`

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Relation

namespace Digraph

section Substitution
variable {I : Type*} {V : I → Type*}

/-- The generalized digraph substitution `D.subst H` ($D[H_i]$) on `Σ i : I, V i`, obtained by
substituting each vertex `i : I` of `D` with the digraph `H i` on `V i`. -/
def subst (D : Digraph I) (H : ∀ i : I, Digraph (V i)) : Digraph (Σ i : I, V i) where
  Adj p q := (∃ h : p.1 = q.1, (H q.1).Adj (h ▸ p.2) q.2) ∨ (p.1 ≠ q.1 ∧ D.Adj p.1 q.1)

/-- Definitional unfolding of `Digraph.subst`. -/
lemma subst_def (D : Digraph I) (H : ∀ i : I, Digraph (V i)) : D.subst H =
    ⟨fun p q ↦ (∃ h : p.1 = q.1, (H q.1).Adj (h ▸ p.2) q.2) ∨ (p.1 ≠ q.1 ∧ D.Adj p.1 q.1)⟩ := rfl

/-- Adjacency characterization for `Digraph.subst`. -/
@[simp, grind =] theorem subst_adj (D : Digraph I) (H : ∀ i : I, Digraph (V i))
    (p q : Σ i : I, V i) : (D.subst H).Adj p q ↔
      (∃ h : p.1 = q.1, (H q.1).Adj (h ▸ p.2) q.2) ∨ (p.1 ≠ q.1 ∧ D.Adj p.1 q.1) := .rfl

/-- Intra-fiber adjacency in `D.subst H` reduces to adjacency in `H i`. -/
@[grind =] theorem subst_adj_same (D : Digraph I) (H : ∀ i : I, Digraph (V i))
    (i : I) (x y : V i) : (D.subst H).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (H i).Adj x y := by simp

/-- Inter-fiber adjacency in `D.subst H` between distinct fibers reduces to `D.Adj p.1 q.1`. -/
theorem subst_adj_of_ne (D : Digraph I) (H : ∀ i : I, Digraph (V i)) {p q : Σ i : I, V i}
    (hpq : p.1 ≠ q.1) : (D.subst H).Adj p q ↔ D.Adj p.1 q.1 := by simp [hpq]

/-- Decidable adjacency relation on `D.subst H` when `I` has decidable equality and `D` and every
`H i` have decidable adjacency. -/
instance instDecidableRelSubstAdj [DecidableEq I] {D : Digraph I} [DecidableRel D.Adj]
    {H : ∀ i : I, Digraph (V i)} [∀ i, DecidableRel (H i).Adj] :
    DecidableRel (D.subst H).Adj := fun p q ↦
  if h : p.1 = q.1 then
    decidable_of_iff ((H q.1).Adj (h ▸ p.2) q.2)
      (by rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩; dsimp at h; subst h; simp)
  else decidable_of_iff (D.Adj p.1 q.1) (subst_adj_of_ne D H h).symm

/-- `D.subst H` is loopless iff every fiber `H i` is loopless (loops of `D` are ignored). -/
@[simp] theorem subst_isLoopless (D : Digraph I) (H : ∀ i : I, Digraph (V i)) :
    (D.subst H).IsLoopless ↔ ∀ i, (H i).IsLoopless := by
  simp only [isLoopless_iff]
  exact ⟨fun h i x hadj ↦ h ⟨i, x⟩ ((subst_adj_same D H i x x).mpr hadj),
    fun h ⟨i, x⟩ hadj ↦ h i x ((subst_adj_same D H i x x).mp hadj)⟩

/-- Arc reversal commutes with generalized digraph substitution. -/
@[simp] theorem subst_reverse (D : Digraph I) (H : ∀ i : I, Digraph (V i)) :
    (D.subst H).reverse = D.reverse.subst (fun i ↦ (H i).reverse) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; simp [reverse_adj]
  · simp [reverse_adj, hij, Ne.symm hij]

/-- Generalized substitution of symmetric digraphs is symmetric. -/
theorem subst_isSymmetric {D : Digraph I} {H : ∀ i : I, Digraph (V i)} (hD : D.IsSymmetric)
    (hH : ∀ i, (H i).IsSymmetric) : (D.subst H).IsSymmetric := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hadj
  by_cases hij : i = j
  · subst hij; exact (subst_adj_same D H i y x).mpr (hH i ((subst_adj_same D H i x y).mp hadj))
  · exact (subst_adj_of_ne D H (Ne.symm hij)).mpr (hD ((subst_adj_of_ne D H hij).mp hadj))

/-- When all fibers are nonempty, `D.subst H` is symmetric iff `D` and every `H i` are
symmetric. -/
theorem isSymmetric_subst_iff [∀ i, Nonempty (V i)] {D : Digraph I} {H : ∀ i : I, Digraph (V i)} :
    (D.subst H).IsSymmetric ↔ D.IsSymmetric ∧ ∀ i, (H i).IsSymmetric := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ ?_, fun i x y hxy ↦ ?_⟩, fun ⟨hD, hH⟩ ↦ subst_isSymmetric hD hH⟩
  · by_cases heq : i = j
    · subst heq; exact hij
    · obtain ⟨x⟩ := ‹∀ k, Nonempty (V k)› i; obtain ⟨y⟩ := ‹∀ k, Nonempty (V k)› j
      exact (subst_adj_of_ne D H (Ne.symm heq)).mp
        (h ((subst_adj_of_ne D H heq).mpr hij : (D.subst H).Adj ⟨i, x⟩ ⟨j, y⟩))
  · exact (subst_adj_same D H i y x).mp (h ((subst_adj_same D H i x y).mpr hxy))

/-- Generalized substitution of oriented digraphs is oriented. -/
theorem subst_isOriented {D : Digraph I} {H : ∀ i : I, Digraph (V i)} (hD : D.IsOriented)
    (hH : ∀ i, (H i).IsOriented) : (D.subst H).IsOriented := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hadj hadj'
  by_cases hij : i = j
  · subst hij
    exact hH i ((subst_adj_same D H i x y).mp hadj) ((subst_adj_same D H i y x).mp hadj')
  · exact hD ((subst_adj_of_ne D H hij).mp hadj) ((subst_adj_of_ne D H (Ne.symm hij)).mp hadj')

/-- When `D` is loopless and all fibers are nonempty, `D.subst H` is oriented iff `D` and every
`H i` are oriented. -/
theorem isOriented_subst_iff [∀ i, Nonempty (V i)] {D : Digraph I} (hD : D.IsLoopless)
    {H : ∀ i : I, Digraph (V i)} :
    (D.subst H).IsOriented ↔ D.IsOriented ∧ ∀ i, (H i).IsOriented := by
  refine ⟨fun h ↦ ⟨fun i j hij hji ↦ ?_, fun i x y hxy hyx ↦ ?_⟩,
    fun ⟨hD', hH⟩ ↦ subst_isOriented hD' hH⟩
  · have hne : i ≠ j := fun heq ↦ hD i (heq ▸ hij)
    obtain ⟨x⟩ := ‹∀ k, Nonempty (V k)› i; obtain ⟨y⟩ := ‹∀ k, Nonempty (V k)› j
    exact h ((subst_adj_of_ne D H hne).mpr hij : (D.subst H).Adj ⟨i, x⟩ ⟨j, y⟩)
      ((subst_adj_of_ne D H hne.symm).mpr hji)
  · exact h ((subst_adj_same D H i x y).mpr hxy) ((subst_adj_same D H i y x).mpr hyx)

/-- Adjacency characterization of `(D.subst H).toSimpleGraphInclusive`. -/
theorem subst_toSimpleGraphInclusive_adj (D : Digraph I) (H : ∀ i : I, Digraph (V i))
    (p q : Σ i : I, V i) :
    (D.subst H).toSimpleGraphInclusive.Adj p q ↔
      (∃ h : p.1 = q.1, (H q.1).toSimpleGraphInclusive.Adj (h ▸ p.2) q.2) ∨
        (p.1 ≠ q.1 ∧ D.toSimpleGraphInclusive.Adj p.1 q.1) := by
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq]
  by_cases hij : i = j
  · subst hij
    simp only [subst_adj_same, Sigma.mk.inj_iff, heq_eq_eq, true_and, exists_true_left,
      not_true_eq_false, false_and, or_false]
  · have hpq : (⟨i, x⟩ : Σ k, V k) ≠ ⟨j, y⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    simp [hpq, hij, Ne.symm hij]

/-- The inclusive underlying simple graph of `D.subst H` substitutes each
`(H i).toSimpleGraphInclusive` into `D.toSimpleGraphInclusive`. -/
theorem subst_toSimpleGraphInclusive (D : Digraph I) (H : ∀ i : I, Digraph (V i)) :
    (D.subst H).toSimpleGraphInclusive =
      { Adj := fun p q ↦
          (∃ h : p.1 = q.1, (H q.1).toSimpleGraphInclusive.Adj (h ▸ p.2) q.2) ∨
            (p.1 ≠ q.1 ∧ D.toSimpleGraphInclusive.Adj p.1 q.1)
        symm := ⟨fun _ _ h ↦ by rw [← subst_toSimpleGraphInclusive_adj] at h ⊢; exact h.symm⟩
        loopless := ⟨fun _ h ↦ ((subst_toSimpleGraphInclusive_adj D H _ _).mpr h).ne rfl⟩ } := by
  ext p q; exact subst_toSimpleGraphInclusive_adj D H p q

/-- The bidirected symmetric core `(D.subst H) ⊓ (D.subst H).reverse` equals the substitution of
the symmetric cores `H i ⊓ (H i).reverse` into `D ⊓ D.reverse`. -/
theorem subst_inf_reverse (D : Digraph I) (H : ∀ i : I, Digraph (V i)) :
    (D.subst H) ⊓ (D.subst H).reverse = (D ⊓ D.reverse).subst (fun i ↦ H i ⊓ (H i).reverse) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; simp [inf_adj, reverse_adj]
  · simp [inf_adj, reverse_adj, hij]

section IsoSubst
variable {I₁ I₂ : Type*} {V₁ : I₁ → Type*} {V₂ : I₂ → Type*} {D₁ : Digraph I₁} {D₂ : Digraph I₂}
variable {H₁ : ∀ i, Digraph (V₁ i)} {H₂ : ∀ j, Digraph (V₂ j)}

/-- Functorial isomorphism of generalized digraph substitutions induced by `φ : D₁.Iso D₂` and
a coherent family of fiber isomorphisms `ψ : ∀ i, (H₁ i).Iso (H₂ (φ i))`. -/
def Iso.subst (φ : D₁.Iso D₂) (ψ : ∀ i, (H₁ i).Iso (H₂ (φ i))) :
    (D₁.subst H₁).Iso (D₂.subst H₂) where
  toEquiv := Equiv.sigmaCongr φ.toEquiv (fun i ↦ (ψ i).toEquiv)
  map_rel_iff' := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst hij
      change (D₂.subst H₂).Adj ⟨φ i, ψ i x⟩ ⟨φ i, ψ i y⟩ ↔ (D₁.subst H₁).Adj ⟨i, x⟩ ⟨i, y⟩
      simp only [subst_adj_same, (ψ i).map_rel_iff]
    · have hφ : φ i ≠ φ j := φ.injective.ne hij
      change (D₂.subst H₂).Adj ⟨φ i, ψ i x⟩ ⟨φ j, ψ j y⟩ ↔ (D₁.subst H₁).Adj ⟨i, x⟩ ⟨j, y⟩
      rw [subst_adj_of_ne D₂ H₂ hφ, subst_adj_of_ne D₁ H₁ hij, φ.map_rel_iff]

/-- Evaluation of `Iso.subst φ ψ` on `⟨i, x⟩`. -/
@[simp] theorem Iso.subst_apply (φ : D₁.Iso D₂) (ψ : ∀ i, (H₁ i).Iso (H₂ (φ i))) (i : I₁)
    (x : V₁ i) : φ.subst ψ ⟨i, x⟩ = ⟨φ i, ψ i x⟩ := rfl

/-- Evaluation of `(Iso.subst φ ψ).symm` on `⟨φ i, y⟩`. -/
@[simp] theorem Iso.subst_symm_apply (φ : D₁.Iso D₂) (ψ : ∀ i, (H₁ i).Iso (H₂ (φ i))) (i : I₁)
    (y : V₂ (φ i)) : (φ.subst ψ).symm ⟨φ i, y⟩ = ⟨i, (ψ i).symm y⟩ :=
  (φ.subst ψ).symm_apply_eq.mpr (by simp)
end IsoSubst
/-- Canonical embedding of the fiber digraph `H i` into `D.subst H` via `x ↦ ⟨i, x⟩`. -/
def fiberEmbedding (D : Digraph I) (H : ∀ i : I, Digraph (V i)) (i : I) :
    (H i).Embedding (D.subst H) where
  toFun x := ⟨i, x⟩
  inj' := sigma_mk_injective
  map_rel_iff' := subst_adj_same D H i _ _

/-- Evaluation of `D.fiberEmbedding H i`. -/
@[simp] theorem fiberEmbedding_apply (D : Digraph I) (H : ∀ i : I, Digraph (V i)) (i : I)
    (x : V i) : D.fiberEmbedding H i x = ⟨i, x⟩ := rfl

/-- Canonical section embedding `i ↦ ⟨i, f i⟩` of `D` into `D.subst H`, assuming diagonal
loop compatibility `(H i).Adj (f i) (f i) ↔ D.Adj i i` for every `i : I`. -/
def sectionEmbedding (D : Digraph I) (H : ∀ i : I, Digraph (V i)) (f : ∀ i, V i)
    (hdiag : ∀ i, (H i).Adj (f i) (f i) ↔ D.Adj i i) : D.Embedding (D.subst H) where
  toFun i := ⟨i, f i⟩
  inj' _ _ h := congrArg Sigma.fst h
  map_rel_iff' {i j} := by
    by_cases hij : i = j
    · subst hij; exact (subst_adj_same D H i (f i) (f i)).trans (hdiag i)
    · exact subst_adj_of_ne D H hij

/-- Evaluation of `D.sectionEmbedding H f hdiag`. -/
@[simp] theorem sectionEmbedding_apply (D : Digraph I) (H : ∀ i : I, Digraph (V i)) (f : ∀ i, V i)
    (hdiag : ∀ i, (H i).Adj (f i) (f i) ↔ D.Adj i i) (i : I) :
    D.sectionEmbedding H f hdiag i = ⟨i, f i⟩ := rfl

/-- When both `D` and every fiber `H i` are loopless, any section `f : ∀ i, V i` gives an
embedding `D.Embedding (D.subst H)`. -/
def IsLoopless.sectionEmbedding {D : Digraph I} (hD : D.IsLoopless) {H : ∀ i : I, Digraph (V i)}
    (hH : ∀ i, (H i).IsLoopless) (f : ∀ i, V i) : D.Embedding (D.subst H) :=
  D.sectionEmbedding H f fun i ↦ iff_of_false (hH i (f i)) (hD i)

private lemma subst_reflTransGen_of_ne {D : Digraph I} {H : ∀ i : I, Digraph (V i)}
    [∀ k, Nonempty (V k)] {i j : I} (h : ReflTransGen D.Adj i j) :
    i ≠ j → ∀ (x : V i) (y : V j), ReflTransGen (D.subst H).Adj ⟨i, x⟩ ⟨j, y⟩ := by
  induction h with
  | refl => exact fun hne _ _ ↦ (hne rfl).elim
  | @tail k j _ hkj ih =>
    intro hij x y
    by_cases hkj_eq : k = j
    · subst hkj_eq; exact ih hij x y
    · by_cases hik_eq : i = k
      · subst hik_eq; exact .single ((subst_adj_of_ne D H hkj_eq).mpr hkj)
      · obtain ⟨z⟩ := ‹∀ m, Nonempty (V m)› k
        exact (ih hik_eq x z).tail ((subst_adj_of_ne D H hkj_eq).mpr hkj)

private lemma reflTransGen_of_subst_subsingleton [Subsingleton I] {D : Digraph I}
    {H : ∀ i : I, Digraph (V i)} {i : I} {x y : V i}
    (hw : ReflTransGen (D.subst H).Adj ⟨i, x⟩ ⟨i, y⟩) : ReflTransGen (H i).Adj x y := by
  have hgen : ∀ {p q : Σ k, V k}, ReflTransGen (D.subst H).Adj p q →
      ∀ (hp : p.1 = i) (hq : q.1 = i), ReflTransGen (H i).Adj (hp ▸ p.2) (hq ▸ q.2) := by
    intro p q h'
    induction h' with
    | refl => rcases p with ⟨k, z⟩; intro hp _; dsimp at hp; cases hp; exact .refl
    | @tail a b _ hab ih =>
      intro hp hq
      have ha : a.1 = i := Subsingleton.elim a.1 i
      have hadj : (H i).Adj (ha ▸ a.2) (hq ▸ b.2) := by
        rcases a with ⟨k, z⟩; rcases b with ⟨j, w⟩
        dsimp at ha hq; cases ha; cases hq; exact (subst_adj_same D H _ z w).mp hab
      exact (ih hp ha).tail hadj
  exact hgen hw rfl rfl

/-- If `I` is nontrivial, every fiber `V i` is nonempty, and `D` is strongly connected, then
`D.subst H` is strongly connected (even if fibers are disconnected). -/
theorem subst_isStronglyConnected_of_nontrivial [Nontrivial I] [∀ i, Nonempty (V i)]
    {D : Digraph I} (hD : D.IsStronglyConnected) (H : ∀ i : I, Digraph (V i)) :
    (D.subst H).IsStronglyConnected := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases hij : i = j
  · subst hij; obtain ⟨k, hki⟩ := exists_ne i; obtain ⟨z⟩ := ‹∀ m, Nonempty (V m)› k
    exact (subst_reflTransGen_of_ne (hD.reflTransGen i k) hki.symm x z).trans
      (subst_reflTransGen_of_ne (hD.reflTransGen k i) hki z y)
  · exact subst_reflTransGen_of_ne (hD.reflTransGen i j) hij x y

/-- If `I` is subsingleton and every fiber `H i` is strongly connected, then `D.subst H` is
strongly connected. -/
theorem subst_isStronglyConnected_of_subsingleton [Subsingleton I] {D : Digraph I}
    {H : ∀ i : I, Digraph (V i)} (hH : ∀ i, (H i).IsStronglyConnected) :
    (D.subst H).IsStronglyConnected := by
  rintro ⟨i, x⟩ ⟨j, y⟩; obtain rfl : i = j := Subsingleton.elim i j
  exact ReflTransGen.lift (Sigma.mk i) (fun a b hab ↦ (subst_adj_same D H i a b).mpr hab) x y
    ((hH i).reflTransGen x y)

/-- If `I` has a unique index `default` and `H default` is strongly connected, then `D.subst H` is
strongly connected. -/
theorem subst_isStronglyConnected_of_unique [Unique I] {D : Digraph I}
    {H : ∀ i : I, Digraph (V i)} (hH : (H default).IsStronglyConnected) :
    (D.subst H).IsStronglyConnected :=
  subst_isStronglyConnected_of_subsingleton (D := D) fun i ↦ Unique.eq_default i ▸ hH

/-- Unified forward criterion for strong connectivity of `D.subst H` assuming nonempty fibers. -/
theorem subst_isStronglyConnected [∀ i, Nonempty (V i)] {D : Digraph I}
    {H : ∀ i : I, Digraph (V i)} (hD : D.IsStronglyConnected)
    (hH : Nontrivial I ∨ ∀ i, (H i).IsStronglyConnected) : (D.subst H).IsStronglyConnected := by
  rcases hH with _ | hall
  · exact subst_isStronglyConnected_of_nontrivial hD H
  · rcases subsingleton_or_nontrivial I with _ | _
    exacts [subst_isStronglyConnected_of_subsingleton hall,
      subst_isStronglyConnected_of_nontrivial hD H]

/-- If `D.subst H` is strongly connected and every fiber `V i` is nonempty, then `D` is strongly
connected. -/
theorem IsStronglyConnected.of_subst [∀ i, Nonempty (V i)] {D : Digraph I}
    {H : ∀ i : I, Digraph (V i)} (h : (D.subst H).IsStronglyConnected) :
    D.IsStronglyConnected := by
  intro i j; obtain ⟨x⟩ := ‹∀ k, Nonempty (V k)› i; obtain ⟨y⟩ := ‹∀ k, Nonempty (V k)› j
  have hwalk : ∀ {p q : Σ k, V k},
      ReflTransGen (D.subst H).Adj p q → ReflTransGen D.Adj p.1 q.1 := by
    intro p q hpq
    induction hpq with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      by_cases heq : a.1 = b.1
      · exact heq ▸ ih
      · exact ih.tail ((subst_adj_of_ne D H heq).mp hab)
  exact hwalk (h.reflTransGen ⟨i, x⟩ ⟨j, y⟩)

/-- Exact characterization of strong connectivity for `D.subst H` with nonempty fibers. -/
theorem isStronglyConnected_subst_iff [∀ i, Nonempty (V i)] {D : Digraph I}
    {H : ∀ i : I, Digraph (V i)} :
    (D.subst H).IsStronglyConnected ↔
      D.IsStronglyConnected ∧ (Subsingleton I → ∀ i, (H i).IsStronglyConnected) := by
  refine ⟨fun h ↦ ⟨IsStronglyConnected.of_subst h, fun _ i x y ↦
    reflTransGen_of_subst_subsingleton (h.reflTransGen ⟨i, x⟩ ⟨i, y⟩)⟩, fun ⟨hD, hsub⟩ ↦ ?_⟩
  rcases subsingleton_or_nontrivial I with hss | _
  exacts [subst_isStronglyConnected_of_subsingleton (hsub hss),
    subst_isStronglyConnected_of_nontrivial hD H]

end Substitution

section SyncNeighbors
variable {V : Type*}

/-- Two vertices `u` and `w` are *synchronous neighbors* of `v` in `D` if both have identical
incoming and outgoing adjacency to `v` and at least one arc connects them with `v`. -/
def AreSyncNeighbors (D : Digraph V) (v u w : V) : Prop :=
  (D.Adj u v ∧ ¬ D.Adj v u ∧ D.Adj w v ∧ ¬ D.Adj v w) ∨
    (D.Adj v u ∧ ¬ D.Adj u v ∧ D.Adj v w ∧ ¬ D.Adj w v) ∨
    (D.Adj u v ∧ D.Adj v u ∧ D.Adj w v ∧ D.Adj v w)

/-- Definitional unfolding of `Digraph.AreSyncNeighbors`. -/
lemma areSyncNeighbors_def (D : Digraph V) (v u w : V) : D.AreSyncNeighbors v u w =
    ((D.Adj u v ∧ ¬ D.Adj v u ∧ D.Adj w v ∧ ¬ D.Adj v w) ∨
      (D.Adj v u ∧ ¬ D.Adj u v ∧ D.Adj v w ∧ ¬ D.Adj w v) ∨
      (D.Adj u v ∧ D.Adj v u ∧ D.Adj w v ∧ D.Adj v w)) := rfl

/-- Characterization of `Digraph.AreSyncNeighbors` via its three adjacency patterns. -/
@[grind =] theorem areSyncNeighbors_iff {D : Digraph V} {v u w : V} : D.AreSyncNeighbors v u w ↔
    (D.Adj u v ∧ ¬ D.Adj v u ∧ D.Adj w v ∧ ¬ D.Adj v w) ∨
      (D.Adj v u ∧ ¬ D.Adj u v ∧ D.Adj v w ∧ ¬ D.Adj w v) ∨
      (D.Adj u v ∧ D.Adj v u ∧ D.Adj w v ∧ D.Adj v w) := .rfl

/-- Boolean equivalence form of `Digraph.AreSyncNeighbors`. -/
theorem areSyncNeighbors_iff_adj {D : Digraph V} {v u w : V} :
    D.AreSyncNeighbors v u w ↔
      (D.Adj u v ∨ D.Adj v u) ∧ (D.Adj u v ↔ D.Adj w v) ∧ (D.Adj v u ↔ D.Adj v w) := by
  rw [areSyncNeighbors_iff]; tauto

/-- Synchronous neighbor compatibility is symmetric in `u` and `w`. -/
@[symm] theorem AreSyncNeighbors.symm {D : Digraph V} {v u w : V} (h : D.AreSyncNeighbors v u w) :
    D.AreSyncNeighbors v w u := by rw [areSyncNeighbors_iff_adj] at h ⊢; tauto

/-- Synchronous neighbor compatibility is transitive in its last two arguments. -/
@[trans] theorem AreSyncNeighbors.trans {D : Digraph V} {v u w z : V}
    (h₁ : D.AreSyncNeighbors v u w) (h₂ : D.AreSyncNeighbors v w z) :
    D.AreSyncNeighbors v u z := by rw [areSyncNeighbors_iff_adj] at h₁ h₂ ⊢; tauto

/-- If `u` and `w` are synchronous neighbors of `v`, then `u` is connected to `v` by an arc. -/
theorem AreSyncNeighbors.adj_left {D : Digraph V} {v u w : V} (h : D.AreSyncNeighbors v u w) :
    D.Adj u v ∨ D.Adj v u := (areSyncNeighbors_iff_adj.mp h).1

/-- If `u` and `w` are synchronous neighbors of `v`, then `w` is connected to `v` by an arc. -/
theorem AreSyncNeighbors.adj_right {D : Digraph V} {v u w : V} (h : D.AreSyncNeighbors v u w) :
    D.Adj w v ∨ D.Adj v w := (areSyncNeighbors_iff_adj.mp h.symm).1

/-- Synchronous neighbors of `v` agree on incoming arcs into `v`. -/
theorem AreSyncNeighbors.adj_in_iff {D : Digraph V} {v u w : V} (h : D.AreSyncNeighbors v u w) :
    D.Adj u v ↔ D.Adj w v := (areSyncNeighbors_iff_adj.mp h).2.1

/-- Synchronous neighbors of `v` agree on outgoing arcs from `v`. -/
theorem AreSyncNeighbors.adj_out_iff {D : Digraph V} {v u w : V} (h : D.AreSyncNeighbors v u w) :
    D.Adj v u ↔ D.Adj v w := (areSyncNeighbors_iff_adj.mp h).2.2

/-- Arc reversal preserves and reflects `AreSyncNeighbors`. -/
@[simp] theorem areSyncNeighbors_reverse_iff {D : Digraph V} {v u w : V} :
    D.reverse.AreSyncNeighbors v u w ↔ D.AreSyncNeighbors v u w := by
  simp only [areSyncNeighbors_iff_adj, reverse_adj]; tauto

/-- Arc reversal preserves `AreSyncNeighbors`. -/
theorem AreSyncNeighbors.reverse {D : Digraph V} {v u w : V} (h : D.AreSyncNeighbors v u w) :
    D.reverse.AreSyncNeighbors v u w := areSyncNeighbors_reverse_iff.mpr h

/-- Digraph isomorphisms preserve and reflect `AreSyncNeighbors`. -/
theorem Iso.areSyncNeighbors_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {v u w : V} : E.AreSyncNeighbors (φ v) (φ u) (φ w) ↔ D.AreSyncNeighbors v u w := by
  simp only [areSyncNeighbors_iff_adj, φ.map_rel_iff]

/-- Induced subdigraphs preserve and reflect `AreSyncNeighbors`. -/
@[simp] theorem areSyncNeighbors_induce_iff {D : Digraph V} {S : Set V} {v u w : S} :
    (D.induce S).AreSyncNeighbors v u w ↔ D.AreSyncNeighbors v.val u.val w.val := by
  simp only [areSyncNeighbors_iff_adj, induce_adj]

/-- Restriction of synchronous neighbors to an induced subdigraph preserves compatibility. -/
theorem AreSyncNeighbors.induce {D : Digraph V} {S : Set V} {v u w : S}
    (h : D.AreSyncNeighbors v.val u.val w.val) : (D.induce S).AreSyncNeighbors v u w :=
  areSyncNeighbors_induce_iff.mpr h

end SyncNeighbors

section Modules
variable {V : Type*}

/-- Every external vertex `x ∉ S` of a module `S` either has no edge to `S` in
`D.toSimpleGraphInclusive` or has all pairs in `S` as synchronous neighbors of `x`. -/
theorem IsModule.syncNeighbors_or_not_adj {D : Digraph V} {S : Set V} (hM : D.IsModule S)
    {x : V} (hx : x ∉ S) :
    (∀ ⦃y : V⦄, y ∈ S → ¬ D.toSimpleGraphInclusive.Adj x y) ∨
      (∀ ⦃y₁ y₂ : V⦄, y₁ ∈ S → y₂ ∈ S → D.AreSyncNeighbors x y₁ y₂) := by
  by_cases hex : ∃ y₀ ∈ S, D.toSimpleGraphInclusive.Adj x y₀
  · obtain ⟨y₀, hy₀, hadj₀⟩ := hex
    change x ≠ y₀ ∧ (D.Adj x y₀ ∨ D.Adj y₀ x) at hadj₀
    refine .inr fun y₁ y₂ hy₁ hy₂ ↦ areSyncNeighbors_iff_adj.mpr ⟨?_, ?_, ?_⟩
    · rcases hadj₀.2 with hxy₀ | hy₀x
      · exact .inr ((hM.adj_iff_right hx hy₀ hy₁).mp hxy₀)
      · exact .inl ((hM.adj_iff_left hx hy₀ hy₁).mp hy₀x)
    · exact hM.adj_iff_left hx hy₁ hy₂
    · exact hM.adj_iff_right hx hy₁ hy₂
  · push Not at hex
    exact .inl hex

/-- Characterization of `Digraph.IsModule` on nonempty vertex subsets via synchronous external
neighbors. -/
theorem isModule_iff_syncNeighbors {D : Digraph V} {S : Set V} (hS : S.Nonempty) :
    D.IsModule S ↔ ∀ ⦃x : V⦄, x ∉ S →
      (∀ ⦃y : V⦄, y ∈ S → ¬ D.toSimpleGraphInclusive.Adj x y) ∨
        (∀ ⦃y₁ y₂ : V⦄, y₁ ∈ S → y₂ ∈ S → D.AreSyncNeighbors x y₁ y₂) := by
  rw [isModule_iff]
  refine ⟨fun hM x hx ↦ (isModule_iff.mpr hM).syncNeighbors_or_not_adj hx,
    fun h x hx y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hS
  rcases h hx with hno | hsync
  · have hm₁ : ¬ D.Adj x y₁ ∧ ¬ D.Adj y₁ x := by
      have hne : x ≠ y₁ := fun heq ↦ hx (heq ▸ hy₁)
      have hsg : ¬ (x ≠ y₁ ∧ (D.Adj x y₁ ∨ D.Adj y₁ x)) := hno hy₁
      exact ⟨fun hadj ↦ hsg ⟨hne, .inl hadj⟩, fun hadj ↦ hsg ⟨hne, .inr hadj⟩⟩
    have hm₂ : ¬ D.Adj x y₂ ∧ ¬ D.Adj y₂ x := by
      have hne : x ≠ y₂ := fun heq ↦ hx (heq ▸ hy₂)
      have hsg : ¬ (x ≠ y₂ ∧ (D.Adj x y₂ ∨ D.Adj y₂ x)) := hno hy₂
      exact ⟨fun hadj ↦ hsg ⟨hne, .inl hadj⟩, fun hadj ↦ hsg ⟨hne, .inr hadj⟩⟩
    exact ⟨iff_of_false hm₁.1 hm₂.1, iff_of_false hm₁.2 hm₂.2⟩
  · exact ⟨(hsync hy₁ hy₀).adj_out_iff.trans (hsync hy₂ hy₀).adj_out_iff.symm,
      (hsync hy₁ hy₀).adj_in_iff.trans (hsync hy₂ hy₀).adj_in_iff.symm⟩

/-- An external vertex `x ∉ S` of a module `S` has uniform incoming adjacency to `S`. -/
theorem IsModule.adj_in_iff {D : Digraph V} {S : Set V} (hM : D.IsModule S) {x : V} (hx : x ∉ S)
    {y₁ y₂ : V} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) : D.Adj y₁ x ↔ D.Adj y₂ x :=
  hM.adj_iff_left hx hy₁ hy₂

/-- An external vertex `x ∉ S` of a module `S` has uniform outgoing adjacency to `S`. -/
theorem IsModule.adj_out_iff {D : Digraph V} {S : Set V} (hM : D.IsModule S) {x : V} (hx : x ∉ S)
    {y₁ y₂ : V} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) : D.Adj x y₁ ↔ D.Adj x y₂ :=
  hM.adj_iff_right hx hy₁ hy₂

/-- Arc reversal preserves digraph modules. -/
theorem IsModule.reverse {D : Digraph V} {S : Set V} (h : D.IsModule S) : D.reverse.IsModule S :=
  isModule_reverse_iff.mpr h

/-- Digraph isomorphisms preserve and reflect modules via set image. -/
theorem Iso.isModule_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    E.IsModule (φ '' S) ↔ D.IsModule S :=
  φ.isModule_image_iff

/-- A module `S : Set V` is *nontrivial* if it contains at least two vertices and `S ≠ Set.univ`. -/
def IsNontrivialModule (D : Digraph V) (S : Set V) : Prop :=
  D.IsModule S ∧ S.Nontrivial ∧ S ≠ Set.univ

/-- Definitional unfolding of `Digraph.IsNontrivialModule`. -/
lemma isNontrivialModule_def (D : Digraph V) (S : Set V) :
    D.IsNontrivialModule S = (D.IsModule S ∧ S.Nontrivial ∧ S ≠ Set.univ) := rfl

/-- Characterization of `Digraph.IsNontrivialModule`. -/
@[grind =] theorem isNontrivialModule_iff {D : Digraph V} {S : Set V} :
    D.IsNontrivialModule S ↔ D.IsModule S ∧ S.Nontrivial ∧ S ≠ Set.univ := .rfl

/-- Every nontrivial module of a digraph is nonempty. -/
theorem IsNontrivialModule.nonempty {D : Digraph V} {S : Set V} (h : D.IsNontrivialModule S) :
    S.Nonempty := h.2.1.nonempty

/-- Arc reversal preserves and reflects nontrivial modules. -/
@[simp] theorem isNontrivialModule_reverse_iff {D : Digraph V} {S : Set V} :
    D.reverse.IsNontrivialModule S ↔ D.IsNontrivialModule S := by
  simp only [isNontrivialModule_iff, isModule_reverse_iff]

/-- Digraph isomorphisms preserve and reflect nontrivial modules via set image. -/
theorem Iso.isNontrivialModule_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} : E.IsNontrivialModule (φ '' S) ↔ D.IsNontrivialModule S := by
  rw [Digraph.isNontrivialModule_iff, Digraph.isNontrivialModule_iff, φ.isModule_iff]
  refine and_congr_right fun _ ↦ and_congr
    ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ ↦ ⟨a, ha, b, hb, fun h ↦ hab (congrArg φ h)⟩,
     fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨φ a, Set.mem_image_of_mem φ ha, φ b,
       Set.mem_image_of_mem φ hb, φ.injective.ne hab⟩⟩ ?_
  conv_lhs => rw [← Set.image_univ_of_surjective φ.surjective (f := φ)]
  exact (Set.image_injective.mpr φ.injective).ne_iff

/-- Every fiber `{p | p.1 = i}` of a generalized substitution `D.subst H` is a module in
`D.subst H`. -/
theorem IsModule.subst_fiber {I : Type*} {V : I → Type*} (D : Digraph I)
    (H : ∀ i : I, Digraph (V i)) (i : I) :
    (D.subst H).IsModule {p : Σ j, V j | p.1 = i} := by
  rw [isModule_iff]
  intro q hq y₁ y₂ hy₁ hy₂
  have hne : q.1 ≠ i := hq
  have hy₁' : q.1 ≠ y₁.1 := (hy₁ : y₁.1 = i).symm ▸ hne
  have hy₂' : q.1 ≠ y₂.1 := (hy₂ : y₂.1 = i).symm ▸ hne
  rw [subst_adj_of_ne D H hy₁', subst_adj_of_ne D H hy₂',
    subst_adj_of_ne D H hy₁'.symm, subst_adj_of_ne D H hy₂'.symm,
    (hy₁ : y₁.1 = i), (hy₂ : y₂.1 = i)]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The fiber subset family associated with contracting a module `S` onto a representative
`s₀ ∈ S`: `s₀` carries `S`, while every external vertex `u ∉ S` carries `{u}`. -/
noncomputable def moduleFiber (S : Set V) (s₀ : V) (u : ↥(insert s₀ Sᶜ)) : Set V := by
  classical exact if u.val = s₀ then S else {u.val}

/-- Definitional unfolding of `Digraph.moduleFiber`. -/
lemma moduleFiber_def (S : Set V) (s₀ : V) (u : ↥(insert s₀ Sᶜ)) :
    moduleFiber S s₀ u = @ite (Set V) (u.val = s₀) (Classical.propDecidable _) S {u.val} := rfl

/-- Evaluation of `moduleFiber S s₀` at the representative `s₀`. -/
@[simp] theorem moduleFiber_self (S : Set V) (s₀ : V) :
    moduleFiber S s₀ ⟨s₀, Set.mem_insert s₀ Sᶜ⟩ = S := by classical simp [moduleFiber]

/-- Evaluation of `moduleFiber S s₀` at any quotient vertex `u` with `u.1 = s₀`. -/
theorem moduleFiber_eq_of_eq {S : Set V} {s₀ : V} {u : ↥(insert s₀ Sᶜ)} (hu : u.val = s₀) :
    moduleFiber S s₀ u = S := by classical simp [moduleFiber, hu]

/-- Evaluation of `moduleFiber S s₀` at any quotient vertex `u` distinct from `s₀`. -/
theorem moduleFiber_of_ne {S : Set V} {s₀ : V} {u : ↥(insert s₀ Sᶜ)} (hu : u.val ≠ s₀) :
    moduleFiber S s₀ u = {u.val} := by classical simp [moduleFiber, hu]

/-- **Module-contraction substitution theorem (explicit isomorphism)**: any digraph `D` with a
module `S` and representative `s₀ ∈ S` is canonically isomorphic to substituting the fibers
`D.induce (moduleFiber S s₀ u)` into `D.induce (insert s₀ Sᶜ)`. -/
noncomputable def moduleContractIso (D : Digraph V) {S : Set V} (hM : D.IsModule S) {s₀ : V}
    (hs₀ : s₀ ∈ S) :
    D.Iso ((D.induce (insert s₀ Sᶜ)).subst (fun u ↦ D.induce (moduleFiber S s₀ u))) := by
  classical
  let Q : Set V := insert s₀ Sᶜ; let q₀ : Q := ⟨s₀, Set.mem_insert s₀ Sᶜ⟩
  have hv_mem : ∀ {v : V} (hv : v ∉ S),
      v ∈ moduleFiber S s₀ ⟨v, Set.mem_insert_of_mem s₀ hv⟩ := fun {v} hv ↦ by
    have hne : (⟨v, Set.mem_insert_of_mem s₀ hv⟩ : Q).val ≠ s₀ :=
      fun h ↦ by change v = s₀ at h; exact hv (h ▸ hs₀)
    rw [moduleFiber_of_ne hne]; exact Set.mem_singleton v
  let toFun : V → Σ u : Q, ↥(moduleFiber S s₀ u) := fun v ↦
    if hv : v ∈ S then ⟨q₀, ⟨v, (moduleFiber_self S s₀).symm ▸ hv⟩⟩
    else ⟨⟨v, Set.mem_insert_of_mem s₀ hv⟩, ⟨v, hv_mem hv⟩⟩
  have hmem : ∀ {v} (hv : v ∈ S),
      toFun v = ⟨q₀, ⟨v, (moduleFiber_self S s₀).symm ▸ hv⟩⟩ := fun hv ↦ by simp [toFun, hv]
  have hnot : ∀ {v} (hv : v ∉ S),
      toFun v = ⟨⟨v, Set.mem_insert_of_mem s₀ hv⟩, ⟨v, hv_mem hv⟩⟩ :=
    fun hv ↦ by simp [toFun, hv]
  refine
    { toFun := toFun, invFun := fun p ↦ p.2.val
      left_inv := fun v ↦ by
        change (toFun v).2.val = v; by_cases hv : v ∈ S <;> [rw [hmem hv]; rw [hnot hv]]
      right_inv := ?_, map_rel_iff' := ?_ }
  · rintro ⟨u, ⟨y, hy⟩⟩; change toFun y = ⟨u, ⟨y, hy⟩⟩
    by_cases hu : u.val = s₀
    · have hyS : y ∈ S := by rwa [moduleFiber_eq_of_eq hu] at hy
      have hq : q₀ = u := Subtype.ext hu.symm
      rw [hmem hyS]
      exact Sigma.ext hq ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp; rw [hq])).mpr rfl)
    · have hu_mem : u.val ∈ Sᶜ := (Set.mem_insert_iff.mp u.property).resolve_left hu
      have hyu : y = u.val := by rwa [moduleFiber_of_ne hu] at hy
      have hyS : y ∉ S := hyu ▸ hu_mem
      have hqu : (⟨y, Set.mem_insert_of_mem s₀ hyS⟩ : Q) = u := Subtype.ext hyu
      rw [hnot hyS]
      exact Sigma.ext hqu ((Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp; rw [hqu])).mpr rfl)
  · intro a b
    change ((D.induce (insert s₀ Sᶜ)).subst fun u ↦ D.induce (moduleFiber S s₀ u)).Adj
      (toFun a) (toFun b) ↔ D.Adj a b
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · rw [hmem ha, hmem hb, subst_adj_same, induce_adj]
    · have hne : q₀ ≠ ⟨b, Set.mem_insert_of_mem s₀ hb⟩ := fun h ↦ by
        have h' : s₀ = b := congrArg Subtype.val h; exact hb (h' ▸ hs₀)
      rw [hmem ha, hnot hb, subst_adj_of_ne _ _ hne, induce_adj]; exact hM.adj_in_iff hb hs₀ ha
    · have hne : (⟨a, Set.mem_insert_of_mem s₀ ha⟩ : Q) ≠ q₀ := fun h ↦ by
        have h' : a = s₀ := congrArg Subtype.val h; exact ha (h' ▸ hs₀)
      rw [hnot ha, hmem hb, subst_adj_of_ne _ _ hne, induce_adj]; exact hM.adj_out_iff ha hs₀ hb
    · by_cases hab : a = b
      · subst hab; rw [hnot ha, subst_adj_same, induce_adj]
      · have hne : (⟨a, Set.mem_insert_of_mem s₀ ha⟩ : Q) ≠ ⟨b, Set.mem_insert_of_mem s₀ hb⟩ :=
          fun h ↦ hab (congrArg Subtype.val h)
        rw [hnot ha, hnot hb, subst_adj_of_ne _ _ hne, induce_adj]

/-- Existence version of the module-contraction substitution theorem. -/
theorem exists_iso_subst_moduleFiber (D : Digraph V) {S : Set V} (hM : D.IsModule S) {s₀ : V}
    (hs₀ : s₀ ∈ S) :
    Nonempty (D.Iso ((D.induce (insert s₀ Sᶜ)).subst (fun u ↦ D.induce (moduleFiber S s₀ u)))) :=
  ⟨D.moduleContractIso hM hs₀⟩

/-- Contracting a nontrivial module `S` strictly reduces the vertex count of `insert s₀ Sᶜ`. -/
theorem card_quotient_lt_of_isNontrivialModule [Fintype V] {D : Digraph V} {S : Set V}
    (hS : D.IsNontrivialModule S) (s₀ : V) [Fintype ↥(insert s₀ Sᶜ)] :
    Fintype.card ↥(insert s₀ Sᶜ) < Fintype.card V := by
  obtain ⟨s₁, hs₁, hne⟩ := hS.2.1.exists_ne s₀
  refine Fintype.card_lt_of_injective_of_notMem (b := s₁) (↑) Subtype.val_injective ?_
  rintro ⟨⟨x, hx⟩, hEq⟩; change x = s₁ at hEq
  rcases hx with rfl | hx_compl
  · exact hne hEq.symm
  · exact hx_compl (hEq ▸ hs₁)

/-- Every fiber `moduleFiber S s₀ u` of a nontrivial module `S` has strictly fewer vertices than
`V`. -/
theorem card_moduleFiber_lt_of_isNontrivialModule [Fintype V] {D : Digraph V} {S : Set V}
    (hS : D.IsNontrivialModule S) (s₀ : V) (u : ↥(insert s₀ Sᶜ))
    [Fintype ↥(moduleFiber S s₀ u)] :
    Fintype.card ↥(moduleFiber S s₀ u) < Fintype.card V := by
  by_cases hu : u.val = s₀
  · obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hS.2.2
    refine Fintype.card_lt_of_injective_of_notMem (b := x) (↑) Subtype.val_injective ?_
    rintro ⟨⟨y, hy⟩, hEq⟩; change y = x at hEq
    rw [moduleFiber_eq_of_eq hu] at hy; exact hx (hEq ▸ hy)
  · obtain ⟨s, hs⟩ := hS.2.1.nonempty
    have hu_notS : u.val ∉ S := (Set.mem_insert_iff.mp u.property).resolve_left hu
    refine Fintype.card_lt_of_injective_of_notMem (b := s) (↑) Subtype.val_injective ?_
    rintro ⟨⟨y, hy⟩, hEq⟩; change y = s at hEq
    rw [moduleFiber_of_ne hu] at hy; exact hu_notS ((hEq.symm.trans hy) ▸ hs)

end Modules

section Witnesses

/-- Concrete `Fin 3` digraph with arcs `(0, 1)`, `(0, 2)`, and `(1, 2)`, having `{0, 1}` as a
nontrivial module. -/
def modFinThree : Digraph (Fin 3) := ofArcSet {(0, 1), (0, 2), (1, 2)}

/-- Definitional unfolding of `Digraph.modFinThree`. -/
lemma modFinThree_def : modFinThree = ofArcSet {(0, 1), (0, 2), (1, 2)} := rfl

/-- Adjacency characterization for `Digraph.modFinThree`. -/
@[simp, grind =] theorem modFinThree_adj (u v : Fin 3) :
    modFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
  simp only [modFinThree_def, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]

/-- Concrete `Fin 3` digraph with arcs `(0, 2)` and `(2, 1)`, where `{0, 1}` is not a module. -/
def nonModFinThree : Digraph (Fin 3) := ofArcSet {(0, 2), (2, 1)}

/-- Definitional unfolding of `Digraph.nonModFinThree`. -/
lemma nonModFinThree_def : nonModFinThree = ofArcSet {(0, 2), (2, 1)} := rfl

/-- Adjacency characterization for `Digraph.nonModFinThree`. -/
@[simp, grind =] theorem nonModFinThree_adj (u v : Fin 3) :
    nonModFinThree.Adj u v ↔ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
  simp only [nonModFinThree_def, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]

/-- Concrete `Fin 4` oriented strongly connected digraph with arcs `(0, 1)`, `(0, 2)`, `(1, 2)`,
`(2, 3)`, `(3, 0)`, and `(3, 1)`, having `{0, 1}` as a nontrivial module. -/
def modFinFour : Digraph (Fin 4) := ofArcSet {(0, 1), (0, 2), (1, 2), (2, 3), (3, 0), (3, 1)}

/-- Definitional unfolding of `Digraph.modFinFour`. -/
lemma modFinFour_def :
    modFinFour = ofArcSet {(0, 1), (0, 2), (1, 2), (2, 3), (3, 0), (3, 1)} := rfl

/-- Adjacency characterization for `Digraph.modFinFour`. -/
@[simp, grind =] theorem modFinFour_adj (u v : Fin 4) :
    modFinFour.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) := by
  simp only [modFinFour_def, ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]

/-- Nontrivial positive and negative witnesses on `Fin 3`: `{0, 1}` is a nontrivial module of
`modFinThree` with contraction isomorphism, whereas `{0, 1}` is not a module of `nonModFinThree`. -/
theorem exists_fin_three_isNontrivialModule_and_not :
    (modFinThree.IsNontrivialModule ({0, 1} : Set (Fin 3)) ∧
        Nonempty (modFinThree.Iso ((modFinThree.induce (insert 0 ({0, 1} : Set (Fin 3))ᶜ)).subst
          (fun u ↦ modFinThree.induce (moduleFiber ({0, 1} : Set (Fin 3)) 0 u))))) ∧
      ¬ nonModFinThree.IsModule ({0, 1} : Set (Fin 3)) := by
  have hM : modFinThree.IsModule ({0, 1} : Set (Fin 3)) := by
    refine (isModule_iff_syncNeighbors ⟨0, by simp⟩).mpr fun x hx ↦ ?_
    have hx2 : x = 2 := by fin_cases x <;> simp_all
    subst hx2; refine .inr fun y₁ y₂ hy₁ hy₂ ↦ ?_
    rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
      simp only [areSyncNeighbors_iff_adj, modFinThree_adj] <;> decide
  have hN : modFinThree.IsNontrivialModule ({0, 1} : Set (Fin 3)) :=
    ⟨hM, ⟨0, by simp, 1, by simp, by decide⟩,
      fun h ↦ absurd (h.symm ▸ Set.mem_univ (2 : Fin 3)) (by simp)⟩
  refine ⟨⟨hN, modFinThree.exists_iso_subst_moduleFiber hM (by simp)⟩, fun hbad ↦ ?_⟩
  rcases hbad.syncNeighbors_or_not_adj (x := 2) (by simp) with hno | hsync
  · refine hno (y := 0) (by simp) ?_
    rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]; exact ⟨by decide, .inr (by simp)⟩
  · have hcontra := (hsync (y₁ := 0) (y₂ := 1) (by simp) (by simp)).adj_in_iff
    simp only [nonModFinThree_adj] at hcontra; exact absurd hcontra (by decide)

/-- Strongly connected oriented witness on `Fin 4`: `modFinFour` is oriented and strongly
connected with nontrivial module `{0, 1}` (whose induced fiber is not strongly connected), and
contraction strictly reduces the quotient below `4` vertices. -/
theorem exists_fin_four_isStronglyConnected_isNontrivialModule :
    modFinFour.IsOriented ∧ modFinFour.IsStronglyConnected ∧
      modFinFour.IsNontrivialModule ({0, 1} : Set (Fin 4)) ∧
      ¬ (modFinFour.induce ({0, 1} : Set (Fin 4))).IsStronglyConnected ∧
      (∀ [Fintype ↥(insert (0 : Fin 4) ({0, 1} : Set (Fin 4))ᶜ)],
        Fintype.card ↥(insert (0 : Fin 4) ({0, 1} : Set (Fin 4))ᶜ) < Fintype.card (Fin 4)) := by
  have hor : modFinFour.IsOriented := by
    intro u v huv hvu; fin_cases u <;> fin_cases v <;> simp_all [modFinFour_adj]
  have h1 : ∀ u : Fin 4, ReflTransGen modFinFour.Adj u (u + 1) := fun u ↦
    .single (by fin_cases u <;> simp only [modFinFour_adj] <;> decide)
  have h2 : ∀ u : Fin 4, ReflTransGen modFinFour.Adj u (u + 2) := fun u ↦
    (h1 u).trans (by simpa [add_assoc] using h1 (u + 1))
  have hsc : modFinFour.IsStronglyConnected := fun u v ↦ by
    rcases show v = u ∨ v = u + 1 ∨ v = u + 2 ∨ v = u + 3 by
        fin_cases u <;> fin_cases v <;> decide with
      rfl | rfl | rfl | rfl
    exacts [.refl, h1 u, h2 u, (h2 u).trans (by simpa [add_assoc] using h1 (u + 2))]
  have hM : modFinFour.IsModule ({0, 1} : Set (Fin 4)) := by
    refine (isModule_iff_syncNeighbors ⟨0, by simp⟩).mpr fun x hx ↦ ?_
    have hx23 : x = 2 ∨ x = 3 := by fin_cases x <;> simp_all
    rcases hx23 with rfl | rfl <;> refine .inr fun y₁ y₂ hy₁ hy₂ ↦ ?_ <;>
      rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
      · rw [areSyncNeighbors_iff_adj]; refine ⟨?_, ?_, ?_⟩ <;> simp only [modFinFour_adj] <;> decide
  have hN : modFinFour.IsNontrivialModule ({0, 1} : Set (Fin 4)) :=
    ⟨hM, ⟨0, by simp, 1, by simp, by decide⟩,
      fun h ↦ absurd (h.symm ▸ Set.mem_univ (2 : Fin 4)) (by simp)⟩
  have hnot : ¬ (modFinFour.induce ({0, 1} : Set (Fin 4))).IsStronglyConnected := by
    intro hbad
    have hz : ∀ a b : ↥({0, 1} : Set (Fin 4)),
        ReflTransGen (modFinFour.induce ({0, 1} : Set (Fin 4))).Adj a b → b.val = 0 →
            a.val = 0 := by
      intro a b hab; induction hab with
      | refl => exact id
      | @tail c d _ hcd ih =>
        intro hd; refine ih ?_; rcases c with ⟨x, rfl | rfl⟩ <;> simp_all [induce_adj]
    exact absurd (hz ⟨1, by simp⟩ ⟨0, by simp⟩ (hbad _ _) rfl) (by decide)
  exact ⟨hor, hsc, hN, hnot, @fun _ ↦ card_quotient_lt_of_isNontrivialModule hN 0⟩

end Witnesses

end Digraph
