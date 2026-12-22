module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flag Algebras: Flags, Densities, and Chain Rules

Foundational combinatorics of Razborov's flag algebras for finite simple graphs: types $\sigma$ on
$\mathrm{Fin}\, k$, $\sigma$-flags and isomorphism classes $\mathcal{F}^\sigma_n$, induced
subflags, subflag densities $P(F, G)$, pair densities $P(F_1, F_2; G)$, partition of unity, density
and pair chain rules, and the product-versus-pair discrepancy bound.

## Main declarations

- Types, flags, quotients, induced subflags: `FlagAlgebra.emptyType`, `FlagAlgebra.Flag`,
  `FlagAlgebra.Flag.ofGraph`, `FlagAlgebra.typeFlag`, `FlagAlgebra.Flag.Iso`,
  `FlagAlgebra.Flag.IsIso`, `FlagAlgebra.Flag.isoSetoid`, `FlagAlgebra.FlagClass`,
  `FlagAlgebra.typeFlagClass`, `FlagAlgebra.Flag.unlabeled`, `FlagAlgebra.Flag.induce`,
  `FlagAlgebra.Flag.toFlagClass`, `FlagAlgebra.Flag.induceClass`.
- Subflag matching, counts, densities, chain rule: `FlagAlgebra.Flag.Matches`,
  `FlagAlgebra.subflagCount`, `FlagAlgebra.subflagDensity`, `FlagAlgebra.FlagClass.densityIn`,
  `FlagAlgebra.FlagClass.density`, `FlagAlgebra.FlagClass.sum_density_eq_one`,
  `FlagAlgebra.FlagClass.density_eq_sum_mul`.
- Pair counts, densities, chain rules, discrepancy: `FlagAlgebra.disjointPairs`,
  `FlagAlgebra.pairCount`, `FlagAlgebra.pairDensity`, `FlagAlgebra.FlagClass.pairDensity`,
  `FlagAlgebra.FlagClass.pairDensity_comm`, `FlagAlgebra.FlagClass.pairDensity_typeFlag_left`,
  `FlagAlgebra.FlagClass.pairDensity_typeFlag_right`,
  `FlagAlgebra.FlagClass.pairDensity_eq_sum_mul`,
  `FlagAlgebra.FlagClass.abs_density_mul_sub_pairDensity_le`,
  `FlagAlgebra.sum_density_mul_pairDensity_succ`.
- Non-vacuity and separation witnesses ($k = 0, 1$): `FlagAlgebra.singleVertexType`,
  `FlagAlgebra.edgeFlagOne`, `FlagAlgebra.nonEdgeFlagOne`, `FlagAlgebra.isolatedRootFlag`,
  `FlagAlgebra.edgeFlagEmpty`, `FlagAlgebra.nonEdgeFlagEmpty`.
-/

public section

noncomputable section

open Finset Function SimpleGraph

namespace FlagAlgebra

/-! ### 1. Types, `σ`-flags, isomorphisms, and induced subflags -/

/-- The empty type $\emptyset$ on `Fin 0`. -/
def emptyType : SimpleGraph (Fin 0) := ⊥

/-- A `σ`-flag on a vertex set `V`: a simple graph `graph` on `V` with a labeled embedding
`embed : Fin k ↪ V` that is an induced isomorphism from `σ` onto its image. -/
@[ext]
structure Flag {k : ℕ} (σ : SimpleGraph (Fin k)) (V : Type*) where
  /-- The underlying simple graph on `V`. -/
  graph : SimpleGraph V
  /-- The labeled embedding of the type `σ` into `V`. -/
  embed : Fin k ↪ V
  /-- The embedding preserves adjacency and non-adjacency. -/
  map_adj_iff : ∀ i j : Fin k, graph.Adj (embed i) (embed j) ↔ σ.Adj i j

/-- An unlabeled simple graph viewed as an `emptyType`-flag. -/
@[expose] def Flag.ofGraph {V : Type*} (G : SimpleGraph V) : Flag emptyType V :=
  ⟨G, Function.Embedding.ofIsEmpty, fun i ↦ Fin.elim0 i⟩

/-- The canonical `σ`-flag of order `k` with `0` unlabeled vertices. -/
@[expose] def typeFlag {k : ℕ} (σ : SimpleGraph (Fin k)) : Flag σ (Fin (k + 0)) :=
  ⟨σ, Function.Embedding.refl (Fin k), fun _ _ ↦ Iff.rfl⟩

/-- An isomorphism between `σ`-flags: a graph isomorphism fixing the labeled copy of `σ`. -/
@[ext]
structure Flag.Iso {k : ℕ} {σ : SimpleGraph (Fin k)} {U V : Type*}
    (F₁ : Flag σ U) (F₂ : Flag σ V) where
  /-- The underlying graph isomorphism. -/
  toIso : F₁.graph ≃g F₂.graph
  /-- Pointwise preservation of the labeled embedding of `σ`. -/
  map_embed : ∀ i : Fin k, toIso (F₁.embed i) = F₂.embed i

section FlagBasic

variable {k : ℕ} {σ : SimpleGraph (Fin k)} {U V W : Type*}

/-- The identity isomorphism of a `σ`-flag. -/
@[expose] def Flag.Iso.refl (F : Flag σ U) : Flag.Iso F F := ⟨.refl, fun _ ↦ rfl⟩

/-- The inverse of a `σ`-flag isomorphism. -/
@[expose] def Flag.Iso.symm {F₁ : Flag σ U} {F₂ : Flag σ V} (φ : Flag.Iso F₁ F₂) :
    Flag.Iso F₂ F₁ :=
  ⟨φ.toIso.symm, fun i ↦ by rw [← φ.map_embed i]; exact φ.toIso.symm_apply_apply _⟩

/-- Composition of `σ`-flag isomorphisms. -/
@[expose] def Flag.Iso.trans {F₁ : Flag σ U} {F₂ : Flag σ V} {F₃ : Flag σ W}
    (φ : Flag.Iso F₁ F₂) (ψ : Flag.Iso F₂ F₃) : Flag.Iso F₁ F₃ :=
  ⟨φ.toIso.trans ψ.toIso, fun i ↦ by
    change ψ.toIso (φ.toIso (F₁.embed i)) = F₃.embed i; rw [φ.map_embed i, ψ.map_embed i]⟩

@[simp] lemma Flag.Iso.refl_toIso (F : Flag σ U) : (Flag.Iso.refl F).toIso = .refl := rfl

@[simp] lemma Flag.Iso.symm_toIso {F₁ : Flag σ U} {F₂ : Flag σ V} (φ : Flag.Iso F₁ F₂) :
    φ.symm.toIso = φ.toIso.symm := rfl

@[simp] lemma Flag.Iso.trans_toIso {F₁ : Flag σ U} {F₂ : Flag σ V} {F₃ : Flag σ W}
    (φ : Flag.Iso F₁ F₂) (ψ : Flag.Iso F₂ F₃) : (φ.trans ψ).toIso = φ.toIso.trans ψ.toIso := rfl

/-- Two `σ`-flags are isomorphic if there exists a `Flag.Iso` between them. -/
@[expose] def Flag.IsIso (F₁ : Flag σ U) (F₂ : Flag σ V) : Prop := Nonempty (Flag.Iso F₁ F₂)

lemma Flag.IsIso.refl (F : Flag σ U) : F.IsIso F := ⟨Flag.Iso.refl F⟩

lemma Flag.IsIso.symm {F₁ : Flag σ U} {F₂ : Flag σ V} (h : F₁.IsIso F₂) : F₂.IsIso F₁ :=
  h.map Flag.Iso.symm

lemma Flag.IsIso.trans {F₁ : Flag σ U} {F₂ : Flag σ V} {F₃ : Flag σ W}
    (h₁ : F₁.IsIso F₂) (h₂ : F₂.IsIso F₃) : F₁.IsIso F₃ :=
  h₁.elim fun φ ↦ h₂.map fun ψ ↦ φ.trans ψ

lemma Flag.IsIso.card_eq [Fintype U] [Fintype V] {F₁ : Flag σ U} {F₂ : Flag σ V}
    (h : F₁.IsIso F₂) : Fintype.card U = Fintype.card V :=
  h.elim fun φ ↦ Fintype.card_congr φ.toIso.toEquiv

/-- Transport a `σ`-flag across an equivalence `e : U ≃ V`. -/
def Flag.mapEquiv (F : Flag σ U) (e : U ≃ V) : Flag σ V :=
  ⟨F.graph.comap e.symm, F.embed.trans e.toEmbedding, fun i j ↦ by simp [F.map_adj_iff]⟩

/-- The canonical flag isomorphism between `F` and `F.mapEquiv e`. -/
def Flag.isoMapEquiv (F : Flag σ U) (e : U ≃ V) : Flag.Iso F (F.mapEquiv e) :=
  ⟨⟨e, fun {a b} ↦ by simp [Flag.mapEquiv]⟩, fun _ ↦ rfl⟩

lemma Flag.isIso_mapEquiv (F : Flag σ U) (e : U ≃ V) : F.IsIso (F.mapEquiv e) := ⟨F.isoMapEquiv e⟩

/-- The isomorphism equivalence relation on `σ`-flags with vertex set `Fin (k + n)`. -/
@[expose] def Flag.isoSetoid (σ : SimpleGraph (Fin k)) (n : ℕ) : Setoid (Flag σ (Fin (k + n))) :=
  ⟨Flag.IsIso, ⟨Flag.IsIso.refl, Flag.IsIso.symm, Flag.IsIso.trans⟩⟩

/-- Finiteness of `σ`-flags on any finite vertex set `V`. -/
instance instFiniteFlag [Finite V] : Finite (Flag σ V) :=
  Finite.of_injective (fun F : Flag σ V ↦ (F.graph.Adj, (F.embed : Fin k → V)))
    fun _ _ h ↦ Flag.ext (SimpleGraph.ext (congrArg Prod.fst h))
      (DFunLike.coe_injective (congrArg Prod.snd h))

/-- Finite enumeration of `σ`-flags on any `Fintype` vertex set `V`. -/
instance instFintypeFlag [Fintype V] : Fintype (Flag σ V) := Fintype.ofFinite _

end FlagBasic

/-- Isomorphism classes of `σ`-flags with `n` unlabeled vertices (total order `k + n`). -/
@[expose] def FlagClass {k : ℕ} (σ : SimpleGraph (Fin k)) (n : ℕ) : Type :=
  Quotient (Flag.isoSetoid σ n)

namespace FlagClass

variable {k n n₁ n₂ n₃ : ℕ} {σ : SimpleGraph (Fin k)}

/-- The isomorphism class of a `σ`-flag on `Fin (k + n)`. -/
@[expose] def mk (F : Flag σ (Fin (k + n))) : FlagClass σ n := Quotient.mk (Flag.isoSetoid σ n) F

/-- A chosen representative of a `FlagClass σ n`. -/
def out (F : FlagClass σ n) : Flag σ (Fin (k + n)) := Quotient.out F

@[simp] lemma mk_out (F : FlagClass σ n) : mk F.out = F := Quotient.out_eq F

@[elab_as_elim] lemma ind {motive : FlagClass σ n → Prop}
    (h : ∀ F : Flag σ (Fin (k + n)), motive (mk F)) (x : FlagClass σ n) : motive x :=
  Quotient.ind h x

@[elab_as_elim] lemma ind₂ {motive : FlagClass σ n₁ → FlagClass σ n₂ → Prop}
    (h : ∀ F₁ F₂, motive (mk F₁) (mk F₂)) (x : FlagClass σ n₁) (y : FlagClass σ n₂) :
    motive x y := Quotient.inductionOn₂ x y h

@[elab_as_elim] lemma ind₃ {motive : FlagClass σ n₁ → FlagClass σ n₂ → FlagClass σ n₃ → Prop}
    (h : ∀ F₁ F₂ F₃, motive (mk F₁) (mk F₂) (mk F₃))
    (x : FlagClass σ n₁) (y : FlagClass σ n₂) (z : FlagClass σ n₃) :
    motive x y z := Quotient.inductionOn₃ x y z h

lemma sound {F₁ F₂ : Flag σ (Fin (k + n))} (h : F₁.IsIso F₂) : mk F₁ = mk F₂ := Quotient.sound h

lemma exact {F₁ F₂ : Flag σ (Fin (k + n))} (h : mk F₁ = mk F₂) : F₁.IsIso F₂ := Quotient.exact h

@[simp] lemma mk_eq_mk_iff {F₁ F₂ : Flag σ (Fin (k + n))} : mk F₁ = mk F₂ ↔ F₁.IsIso F₂ :=
  ⟨exact, sound⟩

/-- Lift a function invariant under `Flag.IsIso` to `FlagClass σ n`. -/
@[expose] def lift {α : Sort*} (f : Flag σ (Fin (k + n)) → α)
    (hf : ∀ F₁ F₂, F₁.IsIso F₂ → f F₁ = f F₂) : FlagClass σ n → α := Quotient.lift f hf

@[simp] lemma lift_mk {α : Sort*} (f : Flag σ (Fin (k + n)) → α)
    (hf : ∀ F₁ F₂, F₁.IsIso F₂ → f F₁ = f F₂) (F : Flag σ (Fin (k + n))) :
    lift f hf (mk F) = f F := rfl

/-- Finite enumeration of isomorphism classes of `σ`-flags with `n` unlabeled vertices. -/
instance instFintype : Fintype (FlagClass σ n) := by
  have : Finite (FlagClass σ n) := Quotient.finite (Flag.isoSetoid σ n); exact Fintype.ofFinite _

end FlagClass

/-- The isomorphism class of the canonical `σ`-flag with `0` unlabeled vertices. -/
@[expose] def typeFlagClass {k : ℕ} (σ : SimpleGraph (Fin k)) : FlagClass σ 0 :=
  FlagClass.mk (typeFlag σ)

lemma typeFlagClass_def {k : ℕ} (σ : SimpleGraph (Fin k)) :
    typeFlagClass σ = FlagClass.mk (typeFlag σ) := rfl

section Induce

variable {k n : ℕ} {σ : SimpleGraph (Fin k)} {U V : Type*}

/-- Every `σ`-flag on a finite vertex set `V` has at least `k` vertices. -/
lemma Flag.le_card [Fintype V] (G : Flag σ V) : k ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective G.embed G.embed.injective

/-- The finite set of unlabeled vertices of a `σ`-flag on a finite vertex set `V`. -/
def Flag.unlabeled [Fintype V] (G : Flag σ V) : Finset V := by
  classical exact Finset.univ \ Finset.univ.image G.embed

@[simp] lemma Flag.mem_unlabeled_iff [Fintype V] (G : Flag σ V) {v : V} :
    v ∈ G.unlabeled ↔ v ∉ Set.range G.embed := by classical simp [Flag.unlabeled]

lemma Flag.card_unlabeled [Fintype V] (G : Flag σ V) : G.unlabeled.card = Fintype.card V - k := by
  classical
  rw [Flag.unlabeled, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_univ, Finset.card_image_of_injective _ G.embed.injective, Finset.card_univ,
    Fintype.card_fin]

@[simp] lemma Flag.card_unlabeled_fin (G : Flag σ (Fin (k + n))) : G.unlabeled.card = n := by
  rw [G.card_unlabeled, Fintype.card_fin]; omega

lemma Flag.subset_unlabeled_iff [Fintype V] (G : Flag σ V) {W : Finset V} :
    W ⊆ G.unlabeled ↔ Disjoint (Set.range G.embed) (W : Set V) := by
  rw [Finset.subset_iff, Set.disjoint_left]
  exact ⟨fun h _ hv hvW ↦ (G.mem_unlabeled_iff.mp (h hvW)) hv,
    fun h _ hvW ↦ G.mem_unlabeled_iff.mpr fun hv ↦ h hv hvW⟩

/-- Canonical embedding of `Fin k ⊕ ↥W` into `V` when `W` is disjoint from `Set.range G.embed`. -/
def Flag.induceEmbedding (G : Flag σ V) (W : Finset V)
    (hW : Disjoint (Set.range G.embed) (W : Set V)) : (Fin k ⊕ ↥W) ↪ V where
  toFun := Sum.elim G.embed Subtype.val
  inj' := by
    rintro (i | ⟨u, hu⟩) (j | ⟨v, hv⟩) h
    · exact congrArg Sum.inl (G.embed.injective h)
    · have heq : G.embed i = v := h; exact False.elim (Set.disjoint_left.mp hW ⟨i, rfl⟩ (heq ▸ hv))
    · have heq : u = G.embed j := h; exact False.elim (Set.disjoint_left.mp hW ⟨j, rfl⟩ (heq ▸ hu))
    · exact congrArg Sum.inr (Subtype.ext h)

/-- The induced subflag of `G` on `Fin k ⊕ ↥W` for a finite subset `W` of unlabeled vertices. -/
def Flag.induce (G : Flag σ V) (W : Finset V)
    (hW : Disjoint (Set.range G.embed) (W : Set V)) : Flag σ (Fin k ⊕ ↥W) :=
  ⟨G.graph.comap (G.induceEmbedding W hW), Function.Embedding.inl, fun i j ↦ G.map_adj_iff i j⟩

lemma Flag.induce_adj_iff (G : Flag σ V) {W : Finset V}
    (hW : Disjoint (Set.range G.embed) (W : Set V)) (x y : Fin k ⊕ ↥W) :
    (G.induce W hW).graph.Adj x y ↔
      G.graph.Adj (Sum.elim G.embed Subtype.val x) (Sum.elim G.embed Subtype.val y) := Iff.rfl

@[simp] theorem Flag.induce_embed (G : Flag σ V) {W : Finset V}
    (hW : Disjoint (Set.range G.embed) (W : Set V)) (i : Fin k) :
    (G.induce W hW).embed i = Sum.inl i := by simp [Flag.induce]

@[simp] lemma Flag.ofGraph_graph {V : Type*} (G : SimpleGraph V) :
    (Flag.ofGraph G).graph = G := rfl

@[simp] lemma Flag.typeFlag_graph {k : ℕ} (σ : SimpleGraph (Fin k)) :
    (typeFlag σ).graph = σ := rfl

@[simp] lemma Flag.typeFlag_embed {k : ℕ} (σ : SimpleGraph (Fin k)) :
    (typeFlag σ).embed = Function.Embedding.refl (Fin k) := rfl

/-- Transporting an induced subflag across a flag isomorphism. -/
def Flag.induceIsoOfIso {G₁ : Flag σ U} {G₂ : Flag σ V} (φ : Flag.Iso G₁ G₂)
    (W : Finset U) (hW : Disjoint (Set.range G₁.embed) (W : Set U))
    (hW' : Disjoint (Set.range G₂.embed)
      ((W.map φ.toIso.toEquiv.toEmbedding : Finset V) : Set V)) :
    Flag.Iso (G₁.induce W hW) (G₂.induce (W.map φ.toIso.toEquiv.toEmbedding) hW') where
  toIso :=
    { toEquiv := Equiv.sumCongr (Equiv.refl (Fin k))
        ⟨fun ⟨u, hu⟩ ↦ ⟨φ.toIso u, Finset.mem_map.mpr ⟨u, hu, rfl⟩⟩,
         fun ⟨v, hv⟩ ↦ ⟨φ.toIso.symm v, by
           rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩; simpa using hu⟩,
         fun ⟨u, _⟩ ↦ Subtype.ext (φ.toIso.symm_apply_apply u),
         fun ⟨v, _⟩ ↦ Subtype.ext (φ.toIso.apply_symm_apply v)⟩
      map_rel_iff' := by
        rintro (i | ⟨u₁, _⟩) (j | ⟨u₂, _⟩) <;>
          simp only [Flag.induce_adj_iff, Equiv.sumCongr_apply, Equiv.refl_apply,
            Sum.map_inl, Sum.map_inr, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
        · rw [← φ.map_embed i, ← φ.map_embed j]; exact φ.toIso.map_rel_iff
        · rw [← φ.map_embed i]; exact φ.toIso.map_rel_iff
        · rw [← φ.map_embed j]; exact φ.toIso.map_rel_iff
        · exact φ.toIso.map_rel_iff }
  map_embed _ := rfl

/-- Inducing on all unlabeled vertices yields a flag isomorphic to `G`. -/
def Flag.induceUnlabeledIso [Fintype V] (G : Flag σ V) :
    Flag.Iso (G.induce G.unlabeled (G.subset_unlabeled_iff.mp (Finset.Subset.refl _))) G :=
  ⟨⟨Equiv.ofBijective (Sum.elim G.embed Subtype.val)
    ⟨(G.induceEmbedding G.unlabeled (G.subset_unlabeled_iff.mp (Finset.Subset.refl _))).injective,
      fun v ↦ by
        by_cases hv : v ∈ Set.range G.embed
        · rcases hv with ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr ⟨v, G.mem_unlabeled_iff.mpr hv⟩, rfl⟩⟩, Iff.rfl⟩, fun _ ↦ rfl⟩

/-- Inducing on the empty subset of unlabeled vertices yields a flag isomorphic to `typeFlag σ`. -/
def Flag.induceEmptyIso (G : Flag σ V) : Flag.Iso (typeFlag σ) (G.induce ∅ (by simp)) :=
  ⟨⟨⟨Sum.inl, fun | Sum.inl i => i | Sum.inr ⟨_, h⟩ => absurd h (Finset.notMem_empty _),
    fun _ ↦ rfl, fun | Sum.inl _ => rfl | Sum.inr ⟨_, h⟩ => absurd h (Finset.notMem_empty _)⟩,
    fun {i j} ↦ G.map_adj_iff i j⟩, fun _ ↦ rfl⟩

/-- The canonical `FlagClass σ n` of any `σ`-flag on a finite type of cardinality `k + n`. -/
def Flag.toFlagClass [Fintype V] (G : Flag σ V) (hcard : Fintype.card V = k + n) : FlagClass σ n :=
  FlagClass.mk (G.mapEquiv (Fintype.equivFinOfCardEq hcard))

lemma Flag.toFlagClass_def [Fintype V] (G : Flag σ V) (hcard : Fintype.card V = k + n) :
    G.toFlagClass hcard = FlagClass.mk (G.mapEquiv (Fintype.equivFinOfCardEq hcard)) := by
  rw [Flag.toFlagClass]

lemma Flag.toFlagClass_eq_mk_iff [Fintype V] (G : Flag σ V) (hcard : Fintype.card V = k + n)
    (F : Flag σ (Fin (k + n))) : G.toFlagClass hcard = FlagClass.mk F ↔ G.IsIso F := by
  rw [Flag.toFlagClass, FlagClass.mk_eq_mk_iff]
  exact ⟨fun h ↦ (G.isIso_mapEquiv _).trans h, fun h ↦ (G.isIso_mapEquiv _).symm.trans h⟩

/-- Isomorphic `σ`-flags on finite vertex sets determine equal `FlagClass σ n` elements. -/
lemma Flag.toFlagClass_congr {U V : Type*} [Fintype U] [Fintype V]
    {G₁ : Flag σ U} {G₂ : Flag σ V} (h₁ : Fintype.card U = k + n) (h₂ : Fintype.card V = k + n)
    (hG : G₁.IsIso G₂) : G₁.toFlagClass h₁ = G₂.toFlagClass h₂ := by
  rw [Flag.toFlagClass, Flag.toFlagClass, FlagClass.mk_eq_mk_iff]
  exact (G₁.isIso_mapEquiv _).symm.trans (hG.trans (G₂.isIso_mapEquiv _))

/-- The `FlagClass σ n` of `G.induce W hW` for `W ⊆ G.unlabeled` of size `n`. -/
def Flag.induceClass [Fintype V] (G : Flag σ V) (W : Finset V) (hW : W ⊆ G.unlabeled)
    (hcard : W.card = n) : FlagClass σ n :=
  (G.induce W (G.subset_unlabeled_iff.mp hW)).toFlagClass (by simp [hcard])

lemma Flag.induceClass_eq_mk_iff [Fintype V] (G : Flag σ V) {W : Finset V}
    (hW : W ⊆ G.unlabeled) (hcard : W.card = n) (F : Flag σ (Fin (k + n))) :
    G.induceClass W hW hcard = FlagClass.mk F ↔
      F.IsIso (G.induce W (G.subset_unlabeled_iff.mp hW)) := by
  rw [Flag.induceClass, Flag.toFlagClass_eq_mk_iff]; exact ⟨Flag.IsIso.symm, Flag.IsIso.symm⟩

end Induce

/-! ### 2. Subflag densities, pair densities, and chain rules -/

section Densities

variable {k : ℕ} {σ : SimpleGraph (Fin k)}

/-- Predicate stating that an unlabeled vertex subset `W` of `G` induces a `σ`-flag isomorphic
to `F`. -/
def Flag.Matches {U V : Type*} (F : Flag σ U) (G : Flag σ V) (W : Finset V) : Prop :=
  ∃ hW : Disjoint (Set.range G.embed) (W : Set V), F.IsIso (G.induce W hW)

lemma Flag.matches_def {U V : Type*} (F : Flag σ U) (G : Flag σ V) (W : Finset V) :
    F.Matches G W ↔ ∃ hW : Disjoint (Set.range G.embed) (W : Set V), F.IsIso (G.induce W hW) :=
  Iff.rfl

lemma Flag.matches_iff_of_subset {U V : Type*} [Fintype V] {F : Flag σ U} {G : Flag σ V}
    {W : Finset V} (hW : W ⊆ G.unlabeled) :
    F.Matches G W ↔ F.IsIso (G.induce W (G.subset_unlabeled_iff.mp hW)) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨G.subset_unlabeled_iff.mp hW, h⟩⟩

/-- The number of `(|U| - k)`-element subsets of `G.unlabeled` inducing a `σ`-flag isomorphic
to `F`. -/
def subflagCount {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) : ℕ := by
  classical exact ((G.unlabeled.powersetCard (Fintype.card U - k)).filter (F.Matches G)).card

lemma subflagCount_def {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) :
    subflagCount F G = by
      classical
      exact ((G.unlabeled.powersetCard (Fintype.card U - k)).filter (F.Matches G)).card := by
  classical unfold subflagCount; convert rfl

/-- The subflag density $P(F, G)$: the fraction of `(|U| - k)`-subsets of the unlabeled vertices
of `G` inducing a `σ`-flag isomorphic to `F` (and `0` when `|U| > |V|`). -/
def subflagDensity {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) : ℝ :=
  (subflagCount F G : ℝ) / ((Fintype.card V - k).choose (Fintype.card U - k) : ℝ)

lemma subflagDensity_def {U V : Type*} [Fintype U] [Fintype V] (F : Flag σ U) (G : Flag σ V) :
    subflagDensity F G = by
      classical exact (((G.unlabeled.powersetCard (Fintype.card U - k)).filter
        (fun W : Finset V ↦ ∃ hW : Disjoint (Set.range G.embed) (W : Set V),
          F.IsIso (G.induce W hW))).card : ℝ) /
        ((Fintype.card V - k).choose (Fintype.card U - k) : ℝ) := by
  classical unfold subflagDensity subflagCount Flag.Matches; convert rfl

lemma subflagDensity_nonneg {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) : 0 ≤ subflagDensity F G := by unfold subflagDensity; positivity

lemma subflagDensity_le_one {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) : subflagDensity F G ≤ 1 := by
  classical
  unfold subflagDensity subflagCount
  have hle : ((G.unlabeled.powersetCard (Fintype.card U - k)).filter (F.Matches G)).card ≤
      (Fintype.card V - k).choose (Fintype.card U - k) :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_powersetCard, G.card_unlabeled])
  by_cases h0 : (Fintype.card V - k).choose (Fintype.card U - k) = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]; exact Nat.cast_le.mpr hle

lemma subflagDensity_eq_zero_of_lt {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) (h : Fintype.card V < Fintype.card U) :
    subflagDensity F G = 0 := by
  have hk := G.le_card; have hlt : Fintype.card V - k < Fintype.card U - k := by omega
  simp [subflagDensity, Nat.choose_eq_zero_of_lt hlt]

/-- Transporting an unlabeled vertex subset across a flag isomorphism preserves unlabeledness. -/
lemma map_subset_unlabeled {U V : Type*} [Fintype U] [Fintype V]
    {G₁ : Flag σ U} {G₂ : Flag σ V} (φ : Flag.Iso G₁ G₂) {W : Finset U} (hW : W ⊆ G₁.unlabeled) :
    W.map φ.toIso.toEquiv.toEmbedding ⊆ G₂.unlabeled := by
  intro v hv; rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
  rw [G₂.mem_unlabeled_iff]; rintro ⟨i, hi⟩
  exact (G₁.mem_unlabeled_iff.mp (hW hu))
    ⟨i, φ.toIso.injective (by simpa [φ.map_embed i] using hi)⟩

/-- Mapping a vertex subset back and forth across a flag isomorphism and its inverse is the
identity. -/
lemma map_symm_map_eq {U V : Type*} {G₁ : Flag σ U} {G₂ : Flag σ V}
    (φ : Flag.Iso G₁ G₂) (W : Finset V) :
    (W.map φ.symm.toIso.toEquiv.toEmbedding).map φ.toIso.toEquiv.toEmbedding = W := by
  ext v; simp only [Finset.mem_map, Equiv.toEmbedding_apply, Flag.Iso.symm_toIso]
  exact ⟨fun ⟨_, ⟨v', hv', h1⟩, h2⟩ ↦
      (show v = v' by rw [← h2, ← h1]; exact φ.toIso.apply_symm_apply v') ▸ hv',
    fun hv ↦ ⟨φ.toIso.symm v, ⟨v, hv, rfl⟩, φ.toIso.apply_symm_apply v⟩⟩

/-- Transporting an unlabeled subset across a flag isomorphism preserves subflag matching. -/
lemma matches_map_of_iso {U₁ U₂ V₁ V₂ : Type*} [Fintype V₁]
    {F₁ : Flag σ U₁} {F₂ : Flag σ U₂} {G₁ : Flag σ V₁} {G₂ : Flag σ V₂}
    (hF : F₁.IsIso F₂) (φ : Flag.Iso G₁ G₂) {W : Finset V₁} (hW : W ⊆ G₁.unlabeled)
    (hm : F₁.Matches G₁ W) : F₂.Matches G₂ (W.map φ.toIso.toEquiv.toEmbedding) := by
  have hsub2 : Disjoint (Set.range G₂.embed)
      ((W.map φ.toIso.toEquiv.toEmbedding : Finset V₂) : Set V₂) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ hv
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨u, hu, hu_eq⟩
    exact (G₁.mem_unlabeled_iff.mp (hW hu))
      ⟨i, φ.toIso.injective (by rw [φ.map_embed i]; exact hu_eq.symm)⟩
  rcases hm with ⟨hd1, hiso⟩
  exact ⟨hsub2, hF.symm.trans (hiso.trans ⟨G₁.induceIsoOfIso φ W hd1 hsub2⟩)⟩

/-- Invariance of `subflagCount` under flag isomorphism in both arguments. -/
lemma subflagCount_congr {U₁ U₂ V₁ V₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype V₁] [Fintype V₂]
    {F₁ : Flag σ U₁} {F₂ : Flag σ U₂} {G₁ : Flag σ V₁} {G₂ : Flag σ V₂}
    (hF : F₁.IsIso F₂) (hG : G₁.IsIso G₂) : subflagCount F₁ G₁ = subflagCount F₂ G₂ := by
  classical
  rcases hG with ⟨φ⟩; unfold subflagCount; rw [← hF.card_eq]
  refine Finset.card_bij (fun W _ ↦ W.map φ.toIso.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro W hW; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hW ⊢
    exact ⟨⟨map_subset_unlabeled φ hW.1.1, by rw [Finset.card_map, hW.1.2]⟩,
      matches_map_of_iso hF φ hW.1.1 hW.2⟩
  · intro _ _ _ _ h; exact Finset.map_injective _ h
  · intro W₂ hW₂; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hW₂
    refine ⟨W₂.map φ.symm.toIso.toEquiv.toEmbedding, ?_, map_symm_map_eq φ W₂⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨map_subset_unlabeled φ.symm hW₂.1.1, by rw [Finset.card_map, hW₂.1.2]⟩,
      matches_map_of_iso hF.symm φ.symm hW₂.1.1 hW₂.2⟩

/-- Invariance of `subflagDensity` under flag isomorphism in both arguments. -/
lemma subflagDensity_congr {U₁ U₂ V₁ V₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype V₁] [Fintype V₂]
    {F₁ : Flag σ U₁} {F₂ : Flag σ U₂} {G₁ : Flag σ V₁} {G₂ : Flag σ V₂}
    (hF : F₁.IsIso F₂) (hG : G₁.IsIso G₂) : subflagDensity F₁ G₁ = subflagDensity F₂ G₂ := by
  unfold subflagDensity; rw [subflagCount_congr hF hG, hF.card_eq, hG.card_eq]

lemma subflagDensity_of_card_eq {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) (hcard : Fintype.card U = Fintype.card V) :
    subflagDensity F G = by classical exact if F.IsIso G then 1 else 0 := by
  classical
  unfold subflagDensity subflagCount
  rw [hcard, Nat.choose_self, Nat.cast_one, div_one,
    show G.unlabeled.powersetCard (Fintype.card V - k) = {G.unlabeled} by
      rw [← G.card_unlabeled, Finset.powersetCard_self], Finset.filter_singleton]
  have hiff : F.Matches G G.unlabeled ↔ F.IsIso G := by
    rw [F.matches_iff_of_subset (Finset.Subset.refl _)]
    exact ⟨fun h ↦ h.trans ⟨G.induceUnlabeledIso⟩, fun h ↦ h.trans ⟨G.induceUnlabeledIso.symm⟩⟩
  by_cases h : F.IsIso G <;> simp [h, hiff]

lemma subflagDensity_self {V : Type*} [Fintype V] (F : Flag σ V) : subflagDensity F F = 1 := by
  classical rw [subflagDensity_of_card_eq F F rfl]; simp [Flag.IsIso.refl F]

/-- Density of a `FlagClass σ n` inside an arbitrary finite `σ`-flag `G`. -/
@[expose] def FlagClass.densityIn {n : ℕ} {V : Type*} [Fintype V]
    (F : FlagClass σ n) (G : Flag σ V) : ℝ :=
  F.lift (fun f ↦ subflagDensity f G) (fun _ _ h ↦ subflagDensity_congr h (Flag.IsIso.refl G))

@[simp] lemma FlagClass.densityIn_mk {n : ℕ} {V : Type*} [Fintype V]
    (F : Flag σ (Fin (k + n))) (G : Flag σ V) : (FlagClass.mk F).densityIn G = subflagDensity F G :=
  rfl

lemma FlagClass.densityIn_congr {n : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (F : FlagClass σ n) {G₁ : Flag σ V₁} {G₂ : Flag σ V₂} (hG : G₁.IsIso G₂) :
    F.densityIn G₁ = F.densityIn G₂ :=
  FlagClass.ind (fun f ↦ subflagDensity_congr (Flag.IsIso.refl f) hG) F

/-- Subflag density descended to isomorphism classes `FlagClass σ n₁` and `FlagClass σ n₂`. -/
@[expose] def FlagClass.density {n₁ n₂ : ℕ} (F : FlagClass σ n₁) (G : FlagClass σ n₂) : ℝ :=
  G.lift (fun g ↦ F.densityIn g) (fun _ _ h ↦ F.densityIn_congr h)

@[simp] lemma FlagClass.density_mk {n₁ n₂ : ℕ}
    (F : Flag σ (Fin (k + n₁))) (G : Flag σ (Fin (k + n₂))) :
    (FlagClass.mk F).density (FlagClass.mk G) = subflagDensity F G := rfl

lemma FlagClass.density_nonneg {n₁ n₂ : ℕ} (F : FlagClass σ n₁) (G : FlagClass σ n₂) :
    0 ≤ F.density G := FlagClass.ind₂ (fun f g ↦ subflagDensity_nonneg f g) F G

lemma FlagClass.density_le_one {n₁ n₂ : ℕ} (F : FlagClass σ n₁) (G : FlagClass σ n₂) :
    F.density G ≤ 1 := FlagClass.ind₂ (fun f g ↦ subflagDensity_le_one f g) F G

@[simp] lemma FlagClass.density_self {n : ℕ} (F : FlagClass σ n) : F.density F = 1 :=
  FlagClass.ind (fun f ↦ subflagDensity_self f) F

lemma FlagClass.density_eq_zero_of_ne {n : ℕ} {F₁ F₂ : FlagClass σ n} (h : F₁ ≠ F₂) :
    F₁.density F₂ = 0 := by
  classical
  refine FlagClass.ind₂ (fun f₁ f₂ hne ↦ ?_) F₁ F₂ h
  have hni : ¬ f₁.IsIso f₂ := fun hiso ↦ hne (FlagClass.sound hiso)
  simp [FlagClass.density_mk, subflagDensity_of_card_eq f₁ f₂ rfl, hni]

lemma FlagClass.density_eq_zero_of_lt {n₁ n₂ : ℕ} (F : FlagClass σ n₁) (G : FlagClass σ n₂)
    (h : n₂ < n₁) : F.density G = 0 :=
  FlagClass.ind₂ (fun f g ↦ subflagDensity_eq_zero_of_lt f g (by simp; omega)) F G

/-! #### Factored combinatorial double-counting helpers -/

private lemma card_prod_powersetCard_subset {α V : Type*} [DecidableEq V]
    (U : Finset V) (S : Finset α) (base : α → Finset V) (r m : ℕ) (hrm : r ≤ m)
    (hbase : ∀ x ∈ S, base x ⊆ U ∧ (base x).card = r) :
    S.card * (U.card - r).choose (m - r) =
      ∑ W ∈ U.powersetCard m, (S.filter (fun x ↦ base x ⊆ W)).card := by
  let P := (S ×ˢ U.powersetCard m).filter (fun q ↦ base q.1 ⊆ q.2)
  have h1 : P.card = S.card * (U.card - r).choose (m - r) := by
    have hbij : P.card = ∑ x ∈ S, ((U \ base x).powersetCard (m - r)).card := by
      rw [← Finset.card_sigma]; refine Finset.card_bij (fun q _ ↦ ⟨q.1, q.2 \ base q.1⟩) ?_ ?_ ?_
      · intro ⟨x, W⟩ hq; simp only [P, Finset.mem_filter, Finset.mem_product,
          Finset.mem_powersetCard] at hq
        exact Finset.mem_sigma.mpr ⟨hq.1.1, Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff hq.1.2.1 (Finset.Subset.refl _), by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hq.2, hq.1.2.2, (hbase x hq.1.1).2]⟩⟩
      · intro ⟨x₁, W₁⟩ hA ⟨x₂, W₂⟩ hB hEq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq; rcases hEq with ⟨rfl, hdiff⟩
        simp only [P, Finset.mem_filter] at hA hB
        exact Prod.ext rfl (by
          rw [← Finset.sdiff_union_of_subset hA.2, ← Finset.sdiff_union_of_subset hB.2, hdiff])
      · intro ⟨x, D⟩ hD; simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hD
        have hdisj : Disjoint (base x) D := Disjoint.mono_right hD.2.1 Finset.disjoint_sdiff
        refine ⟨(x, base x ∪ D), ?_, ?_⟩
        · simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
          exact ⟨⟨hD.1, Finset.union_subset (hbase x hD.1).1 (hD.2.1.trans Finset.sdiff_subset), by
            rw [Finset.card_union_of_disjoint hdisj, (hbase x hD.1).2, hD.2.2]; omega⟩,
            Finset.subset_union_left⟩
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
          exact Finset.union_sdiff_cancel_left hdisj
    rw [hbij]
    have hconst : ∀ x ∈ S, ((U \ base x).powersetCard (m - r)).card =
        (U.card - r).choose (m - r) := fun x hx ↦ by
      rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr (hbase x hx).1,
        (hbase x hx).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have h2 : P.card = ∑ W ∈ U.powersetCard m, (S.filter (fun x ↦ base x ⊆ W)).card := by
    rw [← Finset.card_sigma]; refine Finset.card_bij (fun q _ ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_
    · intro ⟨x, W⟩ hq; simp only [P, Finset.mem_filter, Finset.mem_product] at hq
      exact Finset.mem_sigma.mpr ⟨hq.1.2, Finset.mem_filter.mpr ⟨hq.1.1, hq.2⟩⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.2 h.1
    · intro ⟨W, x⟩ h; simp only [Finset.mem_sigma, Finset.mem_filter] at h
      exact ⟨(x, W), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.2.1, h.1⟩, h.2.2⟩, rfl⟩
  exact h1.symm.trans h2

private lemma card_filter_induceClass {n : ℕ} {V : Type} [Fintype V] [DecidableEq (FlagClass σ n)]
    (G : Flag σ V) (H : FlagClass σ n) :
    ((G.unlabeled.powersetCard n).attach.filter (fun W : {x // x ∈ G.unlabeled.powersetCard n} ↦
      G.induceClass W.val (Finset.mem_powersetCard.mp W.property).1
        (Finset.mem_powersetCard.mp W.property).2 = H)).card = subflagCount H.out G := by
  classical
  unfold subflagCount; simp only [Fintype.card_fin, add_tsub_cancel_left]
  refine Finset.card_bij (fun W _ ↦ W.val) ?_ ?_ ?_
  · intro W hW; have hcls := (Finset.mem_filter.mp hW).2; rw [← H.mk_out] at hcls
    exact Finset.mem_filter.mpr ⟨W.property, (H.out.matches_iff_of_subset
      (Finset.mem_powersetCard.mp W.property).1).mpr ((G.induceClass_eq_mk_iff _ _ _).mp hcls)⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro W hW; rcases Finset.mem_filter.mp hW with ⟨hWmem, hm⟩
    refine ⟨⟨W, hWmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
    rw [← H.mk_out]; exact (G.induceClass_eq_mk_iff _ _ _).mpr
      ((H.out.matches_iff_of_subset (Finset.mem_powersetCard.mp hWmem).1).mp hm)

private lemma sum_powersetCard_eq_sum_flagClass {n : ℕ} {V : Type} [Fintype V]
    (G : Flag σ V) (f : ∀ {W : Type} [Fintype W], Flag σ W → ℕ)
    (hf : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] {H₁ : Flag σ W₁} {H₂ : Flag σ W₂},
      H₁.IsIso H₂ → f H₁ = f H₂) :
    ∑ W ∈ (G.unlabeled.powersetCard n).attach,
        f (G.induce W.val (G.subset_unlabeled_iff.mp (Finset.mem_powersetCard.mp W.property).1)) =
      ∑ H : FlagClass σ n, f H.out * subflagCount H.out G := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun W : {x // x ∈ G.unlabeled.powersetCard n} ↦ G.induceClass W.val
      (Finset.mem_powersetCard.mp W.property).1 (Finset.mem_powersetCard.mp W.property).2)
    (t := (Finset.univ : Finset (FlagClass σ n))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hconst : ∀ W ∈ (G.unlabeled.powersetCard n).attach.filter
      (fun W : {x // x ∈ G.unlabeled.powersetCard n} ↦ G.induceClass W.val
        (Finset.mem_powersetCard.mp W.property).1 (Finset.mem_powersetCard.mp W.property).2 = H),
      f (G.induce W.val (G.subset_unlabeled_iff.mp (Finset.mem_powersetCard.mp W.property).1)) =
      f H.out := fun W hW ↦ by
    have hcls := (Finset.mem_filter.mp hW).2; rw [← H.mk_out] at hcls
    exact hf ((G.induceClass_eq_mk_iff _ _ _).mp hcls).symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, card_filter_induceClass]

/-- Partition of unity: the densities of all `σ`-flags of order `k + n₁` in a `σ`-flag `G` of
order `k + n₂` (`n₁ ≤ n₂`) sum to `1`. -/
theorem FlagClass.sum_density_eq_one {n₁ n₂ : ℕ} (G : FlagClass σ n₂) (h : n₁ ≤ n₂) :
    ∑ F : FlagClass σ n₁, F.density G = 1 := by
  classical
  refine FlagClass.ind (fun G ↦ ?_) G
  have hpos : (0 : ℝ) < (n₂.choose n₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h)
  have hsum_nat := sum_powersetCard_eq_sum_flagClass (n := n₁) G (fun _ ↦ 1) (fun _ ↦ rfl)
  simp only [Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one, one_mul,
    Finset.card_powersetCard, G.card_unlabeled_fin] at hsum_nat
  have hden : ∀ F : FlagClass σ n₁,
      F.density (FlagClass.mk G) = (subflagCount F.out G : ℝ) / (n₂.choose n₁ : ℝ) := fun F ↦ by
    rw [← F.mk_out, FlagClass.density_mk, subflagDensity]; simp
  simp_rw [hden, ← Finset.sum_div, ← Nat.cast_sum, ← hsum_nat]; exact div_self hpos.ne'

private def projFromInduce {V : Type*} {W₂ : Finset V}
    (W₁' : Finset (Fin k ⊕ ↥W₂)) : Finset V := by
  classical exact (Finset.univ.filter (fun w : ↥W₂ ↦ Sum.inr w ∈ W₁')).image Subtype.val

private def liftToInduce {V : Type*} {W₂ : Finset V} (W₁ : Finset V) (h : W₁ ⊆ W₂) :
    Finset (Fin k ⊕ ↥W₂) :=
  Finset.univ.map ⟨fun x : ↥W₁ ↦ Sum.inr ⟨x.val, h x.property⟩, by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq; simp only [Sum.inr.injEq, Subtype.mk.injEq] at heq
    exact Subtype.ext heq⟩

private lemma mem_liftToInduce_inr {V : Type*} {W₁ W₂ : Finset V} (h : W₁ ⊆ W₂) (w : ↥W₂) :
    Sum.inr w ∈ liftToInduce (k := k) W₁ h ↔ w.val ∈ W₁ := by
  unfold liftToInduce; rw [Finset.mem_map]; simp only [Finset.mem_univ, true_and]
  exact ⟨fun ⟨⟨_, ha⟩, heq⟩ ↦ by cases heq; exact ha, fun hw ↦ ⟨⟨w.val, hw⟩, rfl⟩⟩

private lemma projFromInduce_liftToInduce {V : Type*} {W₁ W₂ : Finset V} (h : W₁ ⊆ W₂) :
    projFromInduce (liftToInduce (k := k) W₁ h) = W₁ := by
  classical
  ext v; simp only [projFromInduce, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_liftToInduce_inr]
  exact ⟨fun ⟨_, hv, heq⟩ ↦ heq ▸ hv, fun hv ↦ ⟨⟨v, h hv⟩, hv, rfl⟩⟩

private lemma liftToInduce_subset_unlabeled {V : Type*} (G : Flag σ V) {W₁ W₂ : Finset V}
    (hW₂ : Disjoint (Set.range G.embed) (W₂ : Set V)) (h : W₁ ⊆ W₂) :
    liftToInduce (k := k) W₁ h ⊆ (G.induce W₂ hW₂).unlabeled := by
  intro x hx; unfold liftToInduce at hx; rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
  rw [Flag.mem_unlabeled_iff]; rintro ⟨i, hi⟩
  simp only [Flag.induce, Function.Embedding.inl_apply, reduceCtorEq] at hi

private lemma projFromInduce_subset {V : Type*} {W₂ : Finset V}
    (W₁' : Finset (Fin k ⊕ ↥W₂)) : projFromInduce W₁' ⊆ W₂ := by
  classical intro v hv; rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩; exact w.property

private lemma mem_projFromInduce_iff {V : Type*} {W₂ : Finset V}
    (W₁' : Finset (Fin k ⊕ ↥W₂)) (w : ↥W₂) :
    Sum.inr w ∈ W₁' ↔ w.val ∈ projFromInduce W₁' := by
  classical
  exact ⟨fun hw ↦ Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩,
    fun hw ↦ by rcases Finset.mem_image.mp hw with ⟨w', hw', heq⟩
                exact (Subtype.ext heq) ▸ (Finset.mem_filter.mp hw').2⟩

private lemma liftToInduce_projFromInduce {V : Type*} (G : Flag σ V) {W₂ : Finset V}
    (hW₂ : Disjoint (Set.range G.embed) (W₂ : Set V))
    {W₁' : Finset (Fin k ⊕ ↥W₂)} (hsub : W₁' ⊆ (G.induce W₂ hW₂).unlabeled) :
    liftToInduce (k := k) (projFromInduce W₁') (projFromInduce_subset W₁') = W₁' := by
  ext (i | w)
  · have h1 : Sum.inl i ∉ liftToInduce (k := k) (projFromInduce W₁') (projFromInduce_subset W₁') :=
      fun h ↦ ((Flag.mem_unlabeled_iff _).mp (liftToInduce_subset_unlabeled G hW₂ _ h)) ⟨i, rfl⟩
    have h2 : Sum.inl i ∉ W₁' := fun h ↦ ((Flag.mem_unlabeled_iff _).mp (hsub h)) ⟨i, rfl⟩
    simp [h1, h2]
  · rw [mem_liftToInduce_inr, ← mem_projFromInduce_iff]

private lemma projFromInduce_inj {V : Type*} (G : Flag σ V) {W₂ : Finset V}
    (hW₂ : Disjoint (Set.range G.embed) (W₂ : Set V))
    {A B : Finset (Fin k ⊕ ↥W₂)} (hA : A ⊆ (G.induce W₂ hW₂).unlabeled)
    (hB : B ⊆ (G.induce W₂ hW₂).unlabeled) (h : projFromInduce A = projFromInduce B) : A = B := by
  rw [← liftToInduce_projFromInduce G hW₂ hA, ← liftToInduce_projFromInduce G hW₂ hB]; congr 1

private lemma card_projFromInduce {V : Type*} (G : Flag σ V) {W₂ : Finset V}
    (hW₂ : Disjoint (Set.range G.embed) (W₂ : Set V))
    {W₁' : Finset (Fin k ⊕ ↥W₂)} (hsub : W₁' ⊆ (G.induce W₂ hW₂).unlabeled) :
    (projFromInduce W₁').card = W₁'.card := by
  have hc : (liftToInduce (k := k) (projFromInduce W₁') (projFromInduce_subset W₁')).card =
      (projFromInduce W₁').card := by simp [liftToInduce]
  rw [← hc, liftToInduce_projFromInduce G hW₂ hsub]

private lemma matches_induce_iff {U V : Type*} [Fintype V] (F : Flag σ U) (G : Flag σ V)
    {W₂ : Finset V} (hW₂ : W₂ ⊆ G.unlabeled) {W₁' : Finset (Fin k ⊕ ↥W₂)}
    (hsub : W₁' ⊆ (G.induce W₂ (G.subset_unlabeled_iff.mp hW₂)).unlabeled) :
    F.Matches (G.induce W₂ (G.subset_unlabeled_iff.mp hW₂)) W₁' ↔
      F.Matches G (projFromInduce W₁') := by
  set hW₂d := G.subset_unlabeled_iff.mp hW₂
  have h12 : projFromInduce W₁' ⊆ W₂ := projFromInduce_subset W₁'
  have hW₁'d := (G.induce W₂ hW₂d).subset_unlabeled_iff.mp hsub
  rw [F.matches_iff_of_subset hsub, F.matches_iff_of_subset (h12.trans hW₂)]
  have hiso : Flag.Iso ((G.induce W₂ hW₂d).induce W₁' hW₁'d)
      (G.induce (projFromInduce W₁') (G.subset_unlabeled_iff.mp (h12.trans hW₂))) :=
    { toIso :=
        { toEquiv := Equiv.sumCongr (Equiv.refl (Fin k))
            ⟨fun | ⟨Sum.inl i, hx⟩ => absurd hx (Set.disjoint_left.mp hW₁'d ⟨i, rfl⟩)
                 | ⟨Sum.inr w, hx⟩ => ⟨w.val, (mem_projFromInduce_iff W₁' w).mp hx⟩,
             fun ⟨v, hv⟩ ↦ ⟨Sum.inr ⟨v, h12 hv⟩, (mem_projFromInduce_iff W₁' ⟨v, h12 hv⟩).mpr hv⟩,
             fun | ⟨Sum.inl i, hx⟩ => absurd hx (Set.disjoint_left.mp hW₁'d ⟨i, rfl⟩)
                 | ⟨Sum.inr _, _⟩ => rfl,
             fun ⟨_, _⟩ ↦ rfl⟩
          map_rel_iff' := by
            rintro (i | ⟨i' | ⟨_, _⟩, ha⟩) (j | ⟨j' | ⟨_, _⟩, hb⟩) <;> first
              | exact Iff.rfl | exact absurd ha (Set.disjoint_left.mp hW₁'d ⟨_, rfl⟩)
              | exact absurd hb (Set.disjoint_left.mp hW₁'d ⟨_, rfl⟩) }
      map_embed := fun _ ↦ rfl }
  exact ⟨fun h ↦ h.trans ⟨hiso⟩, fun h ↦ h.trans ⟨hiso.symm⟩⟩

/-- Subflag count of `F` in an induced subflag `G.induce W₂ _` equals the number of matching
subsets of `W₂`. -/
lemma subflagCount_induce {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) {W₂ : Finset V} (hW₂ : W₂ ⊆ G.unlabeled) :
    subflagCount F (G.induce W₂ (G.subset_unlabeled_iff.mp hW₂)) =
      by classical exact ((W₂.powersetCard (Fintype.card U - k)).filter (F.Matches G)).card := by
  classical
  set hW₂d := G.subset_unlabeled_iff.mp hW₂; unfold subflagCount
  refine Finset.card_bij (fun W₁' _ ↦ projFromInduce W₁') ?_ ?_ ?_
  · intro W₁' hW₁'; rcases Finset.mem_filter.mp hW₁' with ⟨hmem, hm⟩
    rcases Finset.mem_powersetCard.mp hmem with ⟨hsub, hcard⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨projFromInduce_subset W₁',
      by rw [card_projFromInduce G hW₂d hsub, hcard]⟩, (matches_induce_iff F G hW₂ hsub).mp hm⟩
  · intro A hA B hB hAB
    exact projFromInduce_inj G hW₂d (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).1 hAB
  · intro W₁ hW₁; rcases Finset.mem_filter.mp hW₁ with ⟨hmem, hm⟩
    rcases Finset.mem_powersetCard.mp hmem with ⟨h12, hcard⟩
    have hsub' := liftToInduce_subset_unlabeled G hW₂d h12
    refine ⟨liftToInduce W₁ h12, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hsub', by simp [liftToInduce, hcard]⟩, ?_⟩, projFromInduce_liftToInduce h12⟩
    rw [matches_induce_iff F G hW₂ hsub', projFromInduce_liftToInduce h12]; exact hm

/-- **Chain rule for subflag densities**: for `n₁ ≤ n₂ ≤ n₃`,
`P(F, G) = ∑ H ∈ FlagClass σ n₂, P(F, H) * P(H, G)`. -/
theorem FlagClass.density_eq_sum_mul {n₁ n₂ n₃ : ℕ} (F : FlagClass σ n₁) (G : FlagClass σ n₃)
    (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) :
    F.density G = ∑ H : FlagClass σ n₂, F.density H * H.density G := by
  classical
  refine FlagClass.ind₂ (fun F G ↦ ?_) F G
  let S₁ := (G.unlabeled.powersetCard n₁).filter (F.Matches G)
  have hcount : subflagCount F G * (n₃ - n₁).choose (n₂ - n₁) =
      ∑ H : FlagClass σ n₂, subflagCount F H.out * subflagCount H.out G := by
    have hdc := card_prod_powersetCard_subset G.unlabeled S₁ (fun W ↦ W) n₁ n₂ h₁₂ (fun W hW ↦
      Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1)
    rw [G.card_unlabeled_fin] at hdc
    rw [show subflagCount F G = S₁.card by simp [S₁, subflagCount], hdc,
      ← Finset.sum_attach (G.unlabeled.powersetCard n₂)]
    have hstep : ∀ W₂ ∈ (G.unlabeled.powersetCard n₂).attach,
        (S₁.filter (fun W₁ ↦ W₁ ⊆ W₂.val)).card = subflagCount F (G.induce W₂.val
          (G.subset_unlabeled_iff.mp (Finset.mem_powersetCard.mp W₂.property).1)) := fun W₂ _ ↦ by
      have hsub := (Finset.mem_powersetCard.mp W₂.property).1
      rw [subflagCount_induce F G hsub]; congr 1; ext W₁
      simp only [S₁, Finset.mem_filter, Finset.mem_powersetCard, Fintype.card_fin,
        add_tsub_cancel_left]
      exact ⟨fun ⟨⟨⟨_, hc⟩, hm⟩, h12⟩ ↦ ⟨⟨h12, hc⟩, hm⟩,
        fun ⟨⟨h12, hc⟩, hm⟩ ↦ ⟨⟨⟨h12.trans hsub, hc⟩, hm⟩, h12⟩⟩
    rw [Finset.sum_congr rfl hstep]
    exact sum_powersetCard_eq_sum_flagClass G (fun H ↦ subflagCount F H)
      (fun h ↦ subflagCount_congr (Flag.IsIso.refl F) h)
  have hpos3 : (0 : ℝ) < (n₃.choose n₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (h₁₂.trans h₂₃))
  have hpos4 : (0 : ℝ) < ((n₃ - n₁).choose (n₂ - n₁) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right h₂₃ n₁))
  have hterm : ∀ H : FlagClass σ n₂,
      (FlagClass.mk F).density H * H.density (FlagClass.mk G) =
        ((subflagCount F H.out : ℝ) * (subflagCount H.out G : ℝ)) /
          ((n₃.choose n₂ : ℝ) * (n₂.choose n₁ : ℝ)) := fun H ↦ by
    conv_lhs => rw [← H.mk_out]
    simp only [FlagClass.density_mk, subflagDensity, Fintype.card_fin, add_tsub_cancel_left]; ring
  simp_rw [hterm, ← Finset.sum_div, ← (by exact_mod_cast hcount : (subflagCount F G : ℝ) *
      ((n₃ - n₁).choose (n₂ - n₁) : ℝ) =
      ∑ H : FlagClass σ n₂, (subflagCount F H.out : ℝ) * (subflagCount H.out G : ℝ)),
    (by exact_mod_cast Nat.choose_mul (n := n₃) h₁₂ : (n₃.choose n₂ : ℝ) * (n₂.choose n₁ : ℝ) =
      (n₃.choose n₁ : ℝ) * ((n₃ - n₁).choose (n₂ - n₁) : ℝ)),
    FlagClass.density_mk, subflagDensity, Fintype.card_fin, add_tsub_cancel_left]
  field_simp [hpos3.ne', hpos4.ne']

/-! #### Pair densities, pair chain rule, error bound, and multiplication helpers -/

/-- Ordered pairs of disjoint subsets of `S` of sizes `n₁` and `n₂`. -/
def disjointPairs {V : Type*} (S : Finset V) (n₁ n₂ : ℕ) : Finset (Finset V × Finset V) := by
  classical exact ((S.powersetCard n₁) ×ˢ (S.powersetCard n₂)).filter (fun p ↦ Disjoint p.1 p.2)

@[simp] lemma mem_disjointPairs {V : Type*} {S : Finset V} {n₁ n₂ : ℕ} {p : Finset V × Finset V} :
    p ∈ disjointPairs S n₁ n₂ ↔
      p.1 ⊆ S ∧ p.1.card = n₁ ∧ p.2 ⊆ S ∧ p.2.card = n₂ ∧ Disjoint p.1 p.2 := by
  classical simp [disjointPairs, Finset.mem_powersetCard, and_assoc]

/-- Cardinality of `disjointPairs S n₁ n₂`. -/
lemma card_disjointPairs {V : Type*} (S : Finset V) (n₁ n₂ : ℕ) :
    (disjointPairs S n₁ n₂).card = S.card.choose n₁ * (S.card - n₁).choose n₂ := by
  classical
  have hbij : (disjointPairs S n₁ n₂).card =
      ((S.powersetCard n₁).sigma (fun W₁ ↦ (S \ W₁).powersetCard n₂)).card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro ⟨W₁, W₂⟩ hp; rw [mem_disjointPairs] at hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hp.1, hp.2.1⟩,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_sdiff.mpr ⟨hp.2.2.1, hp.2.2.2.2.symm⟩, hp.2.2.2.1⟩⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Prod.ext h.1 h.2
    · intro ⟨W₁, W₂⟩ h; simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h
      exact ⟨(W₁, W₂), mem_disjointPairs.mpr ⟨h.1.1, h.1.2, h.2.1.trans Finset.sdiff_subset,
        h.2.2, (Finset.subset_sdiff.mp h.2.1).2.symm⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  have hconst : ∀ W₁ ∈ S.powersetCard n₁,
      ((S \ W₁).powersetCard n₂).card = (S.card - n₁).choose n₂ := fun W₁ hW₁ ↦ by
    rcases Finset.mem_powersetCard.mp hW₁ with ⟨hsub, hcard⟩
    rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

private lemma choose_mul_choose_sub_comm (m n₁ n₂ : ℕ) :
    m.choose n₁ * (m - n₁).choose n₂ = m.choose n₂ * (m - n₂).choose n₁ := by
  have h1 : m.choose (n₁ + n₂) * (n₁ + n₂).choose n₁ = m.choose n₁ * (m - n₁).choose n₂ := by
    simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := m) (Nat.le_add_right n₁ n₂)
  have h2 : m.choose (n₁ + n₂) * (n₁ + n₂).choose n₂ = m.choose n₂ * (m - n₂).choose n₁ := by
    simpa [Nat.add_sub_cancel] using Nat.choose_mul (n := m) (Nat.le_add_left n₂ n₁)
  rw [← h1, ← h2, Nat.choose_symm_add]

/-- The number of ordered pairs of disjoint unlabeled subsets of `G` inducing `F₁` and `F₂`. -/
def pairCount {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂] [Fintype V]
    (F₁ : Flag σ U₁) (F₂ : Flag σ U₂) (G : Flag σ V) : ℕ := by
  classical
  exact ((disjointPairs G.unlabeled (Fintype.card U₁ - k) (Fintype.card U₂ - k)).filter
    (fun p ↦ F₁.Matches G p.1 ∧ F₂.Matches G p.2)).card

lemma pairCount_def {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂] [Fintype V]
    (F₁ : Flag σ U₁) (F₂ : Flag σ U₂) (G : Flag σ V) :
    pairCount F₁ F₂ G = by
      classical exact ((disjointPairs G.unlabeled (Fintype.card U₁ - k)
        (Fintype.card U₂ - k)).filter (fun p ↦ F₁.Matches G p.1 ∧ F₂.Matches G p.2)).card := by
  classical unfold pairCount; convert rfl

/-- The pair density $P(F_1, F_2; G)$: the fraction of ordered pairs of disjoint subsets
`(W₁, W₂)` of the unlabeled vertices of `G` of sizes `|U₁| - k` and `|U₂| - k` inducing `F₁`
and `F₂` respectively (and `0` when `|U₁| + |U₂| - k > |V|`). -/
def pairDensity {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂] [Fintype V]
    (F₁ : Flag σ U₁) (F₂ : Flag σ U₂) (G : Flag σ V) : ℝ :=
  (pairCount F₁ F₂ G : ℝ) / (((Fintype.card V - k).choose (Fintype.card U₁ - k) *
    (Fintype.card V - k - (Fintype.card U₁ - k)).choose (Fintype.card U₂ - k) : ℕ) : ℝ)

lemma pairDensity_def {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂] [Fintype V]
    (F₁ : Flag σ U₁) (F₂ : Flag σ U₂) (G : Flag σ V) :
    pairDensity F₁ F₂ G = (pairCount F₁ F₂ G : ℝ) /
      (((Fintype.card V - k).choose (Fintype.card U₁ - k) *
        (Fintype.card V - k - (Fintype.card U₁ - k)).choose (Fintype.card U₂ - k) : ℕ) : ℝ) := by
  rw [pairDensity]

lemma pairDensity_nonneg {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂] [Fintype V]
    (F₁ : Flag σ U₁) (F₂ : Flag σ U₂) (G : Flag σ V) : 0 ≤ pairDensity F₁ F₂ G := by
  unfold pairDensity; positivity

lemma pairDensity_le_one {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂] [Fintype V]
    (F₁ : Flag σ U₁) (F₂ : Flag σ U₂) (G : Flag σ V) : pairDensity F₁ F₂ G ≤ 1 := by
  classical
  unfold pairDensity pairCount
  set d := (Fintype.card V - k).choose (Fintype.card U₁ - k) *
      (Fintype.card V - k - (Fintype.card U₁ - k)).choose (Fintype.card U₂ - k)
  have hle : ((disjointPairs G.unlabeled (Fintype.card U₁ - k) (Fintype.card U₂ - k)).filter
      (fun p ↦ F₁.Matches G p.1 ∧ F₂.Matches G p.2)).card ≤ d :=
    (Finset.card_filter_le _ _).trans_eq (by rw [card_disjointPairs, G.card_unlabeled])
  by_cases h0 : d = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]; exact Nat.cast_le.mpr hle

lemma pairDensity_comm {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂] [Fintype V]
    (F₁ : Flag σ U₁) (F₂ : Flag σ U₂) (G : Flag σ V) :
    pairDensity F₁ F₂ G = pairDensity F₂ F₁ G := by
  classical
  unfold pairDensity; rw [choose_mul_choose_sub_comm]; congr 1; norm_cast; unfold pairCount
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨_, _⟩ hp; simp only [Finset.mem_filter, mem_disjointPairs] at hp ⊢
    exact ⟨⟨hp.1.2.2.1, hp.1.2.2.2.1, hp.1.1, hp.1.2.1, hp.1.2.2.2.2.symm⟩, hp.2.2, hp.2.1⟩
  · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro ⟨W₂, W₁⟩ hp; simp only [Finset.mem_filter, mem_disjointPairs] at hp
    refine ⟨(W₁, W₂), ?_, rfl⟩; simp only [Finset.mem_filter, mem_disjointPairs]
    exact ⟨⟨hp.1.2.2.1, hp.1.2.2.2.1, hp.1.1, hp.1.2.1, hp.1.2.2.2.2.symm⟩, hp.2.2, hp.2.1⟩

/-- Mapping disjoint finite sets through an embedding preserves disjointness. -/
lemma disjoint_map_embedding {α β : Type*} {A B : Finset α} (e : α ↪ β)
    (h : Disjoint A B) : Disjoint (A.map e) (B.map e) := by
  rw [Finset.disjoint_left] at h ⊢; intro b hbA hbB
  rcases Finset.mem_map.mp hbA with ⟨a₁, ha₁, rfl⟩
  rcases Finset.mem_map.mp hbB with ⟨a₂, ha₂, heq⟩
  exact h ha₁ (e.injective heq ▸ ha₂)

/-- Invariance of `pairCount` under flag isomorphism in all three arguments. -/
lemma pairCount_congr {U₁ U₁' U₂ U₂' V₁ V₂ : Type*}
    [Fintype U₁] [Fintype U₁'] [Fintype U₂] [Fintype U₂'] [Fintype V₁] [Fintype V₂]
    {F₁ : Flag σ U₁} {F₁' : Flag σ U₁'} {F₂ : Flag σ U₂} {F₂' : Flag σ U₂'}
    {G₁ : Flag σ V₁} {G₂ : Flag σ V₂} (h₁ : F₁.IsIso F₁') (h₂ : F₂.IsIso F₂')
    (hG : G₁.IsIso G₂) : pairCount F₁ F₂ G₁ = pairCount F₁' F₂' G₂ := by
  classical
  rcases hG with ⟨φ⟩; unfold pairCount; rw [← h₁.card_eq, ← h₂.card_eq]
  let emb := φ.toIso.toEquiv.toEmbedding; let embS := φ.symm.toIso.toEquiv.toEmbedding
  refine Finset.card_bij (fun p _ ↦ (p.1.map emb, p.2.map emb)) ?_ ?_ ?_
  · intro ⟨_, _⟩ hp; simp only [Finset.mem_filter, mem_disjointPairs] at hp ⊢
    exact ⟨⟨map_subset_unlabeled φ hp.1.1, by rw [Finset.card_map, hp.1.2.1],
      map_subset_unlabeled φ hp.1.2.2.1, by rw [Finset.card_map, hp.1.2.2.2.1],
      disjoint_map_embedding emb hp.1.2.2.2.2⟩,
      matches_map_of_iso h₁ φ hp.1.1 hp.2.1, matches_map_of_iso h₂ φ hp.1.2.2.1 hp.2.2⟩
  · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
    exact Prod.ext (Finset.map_injective emb (congrArg Prod.fst h))
      (Finset.map_injective emb (congrArg Prod.snd h))
  · intro ⟨W₁, W₂⟩ hp; simp only [Finset.mem_filter, mem_disjointPairs] at hp
    refine ⟨(W₁.map embS, W₂.map embS), ?_,
      Prod.ext (map_symm_map_eq φ W₁) (map_symm_map_eq φ W₂)⟩
    simp only [Finset.mem_filter, mem_disjointPairs]
    exact ⟨⟨map_subset_unlabeled φ.symm hp.1.1, by rw [Finset.card_map, hp.1.2.1],
      map_subset_unlabeled φ.symm hp.1.2.2.1, by rw [Finset.card_map, hp.1.2.2.2.1],
      disjoint_map_embedding embS hp.1.2.2.2.2⟩,
      matches_map_of_iso h₁.symm φ.symm hp.1.1 hp.2.1,
      matches_map_of_iso h₂.symm φ.symm hp.1.2.2.1 hp.2.2⟩

/-- Invariance of `pairDensity` under flag isomorphism in all three arguments. -/
lemma pairDensity_congr {U₁ U₁' U₂ U₂' V₁ V₂ : Type*}
    [Fintype U₁] [Fintype U₁'] [Fintype U₂] [Fintype U₂'] [Fintype V₁] [Fintype V₂]
    {F₁ : Flag σ U₁} {F₁' : Flag σ U₁'} {F₂ : Flag σ U₂} {F₂' : Flag σ U₂'}
    {G₁ : Flag σ V₁} {G₂ : Flag σ V₂} (h₁ : F₁.IsIso F₁') (h₂ : F₂.IsIso F₂')
    (hG : G₁.IsIso G₂) : pairDensity F₁ F₂ G₁ = pairDensity F₁' F₂' G₂ := by
  unfold pairDensity; rw [pairCount_congr h₁ h₂ hG, h₁.card_eq, h₂.card_eq, hG.card_eq]

lemma pairDensity_typeFlag_left {U V : Type*} [Fintype U] [Fintype V]
    (F : Flag σ U) (G : Flag σ V) : pairDensity (typeFlag σ) F G = subflagDensity F G := by
  classical
  unfold pairDensity subflagDensity
  simp only [Fintype.card_fin, add_zero, tsub_self, Nat.choose_zero_right, one_mul, tsub_zero]
  congr 1; norm_cast; unfold pairCount subflagCount
  simp only [Fintype.card_fin, add_zero, tsub_self]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro ⟨_, _⟩ hp; simp only [Finset.mem_filter, mem_disjointPairs] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hp.1.2.2.1, hp.1.2.2.2.1⟩, hp.2.2⟩
  · intro ⟨_, _⟩ hA ⟨_, _⟩ hB h; simp only [Finset.mem_filter, mem_disjointPairs] at hA hB
    exact Prod.ext
      ((Finset.card_eq_zero.mp hA.1.2.1).trans (Finset.card_eq_zero.mp hB.1.2.1).symm) h
  · intro W hW; rcases Finset.mem_filter.mp hW with ⟨hWmem, hm⟩
    rcases Finset.mem_powersetCard.mp hWmem with ⟨hsub, hcard⟩
    refine ⟨(∅, W), ?_, rfl⟩; simp only [Finset.mem_filter, mem_disjointPairs]
    exact ⟨⟨Finset.empty_subset _, Finset.card_empty, hsub, hcard, Finset.disjoint_empty_left W⟩,
      ⟨by simp, ⟨G.induceEmptyIso⟩⟩, hm⟩

/-- Pair density descended to isomorphism classes. -/
@[expose] def FlagClass.pairDensity {n₁ n₂ m : ℕ}
    (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂) (G : FlagClass σ m) : ℝ :=
  F₁.lift (fun f₁ ↦ F₂.lift (fun f₂ ↦ G.lift (fun g ↦ _root_.FlagAlgebra.pairDensity f₁ f₂ g)
    (fun _ _ hG ↦ pairDensity_congr (Flag.IsIso.refl f₁) (Flag.IsIso.refl f₂) hG))
    (fun _ _ h₂ ↦ FlagClass.ind (fun g ↦
      pairDensity_congr (Flag.IsIso.refl f₁) h₂ (Flag.IsIso.refl g)) G))
    (fun _ _ h₁ ↦ FlagClass.ind₂ (fun f₂ g ↦
      pairDensity_congr h₁ (Flag.IsIso.refl f₂) (Flag.IsIso.refl g)) F₂ G)

@[simp] lemma FlagClass.pairDensity_mk {n₁ n₂ m : ℕ}
    (F₁ : Flag σ (Fin (k + n₁))) (F₂ : Flag σ (Fin (k + n₂))) (G : Flag σ (Fin (k + m))) :
    (FlagClass.mk F₁).pairDensity (FlagClass.mk F₂) (FlagClass.mk G) =
      _root_.FlagAlgebra.pairDensity F₁ F₂ G := rfl

lemma FlagClass.pairDensity_nonneg {n₁ n₂ m : ℕ}
    (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂) (G : FlagClass σ m) : 0 ≤ F₁.pairDensity F₂ G :=
  FlagClass.ind₃ (fun f₁ f₂ g ↦ _root_.FlagAlgebra.pairDensity_nonneg f₁ f₂ g) F₁ F₂ G

lemma FlagClass.pairDensity_le_one {n₁ n₂ m : ℕ}
    (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂) (G : FlagClass σ m) : F₁.pairDensity F₂ G ≤ 1 :=
  FlagClass.ind₃ (fun f₁ f₂ g ↦ _root_.FlagAlgebra.pairDensity_le_one f₁ f₂ g) F₁ F₂ G

lemma FlagClass.pairDensity_comm {n₁ n₂ m : ℕ}
    (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂) (G : FlagClass σ m) :
    F₁.pairDensity F₂ G = F₂.pairDensity F₁ G :=
  FlagClass.ind₃ (fun f₁ f₂ g ↦ _root_.FlagAlgebra.pairDensity_comm f₁ f₂ g) F₁ F₂ G

@[simp] lemma FlagClass.pairDensity_typeFlag_left {n m : ℕ}
    (F : FlagClass σ n) (G : FlagClass σ m) : (typeFlagClass σ).pairDensity F G = F.density G :=
  FlagClass.ind₂ (fun f g ↦ _root_.FlagAlgebra.pairDensity_typeFlag_left f g) F G

@[simp] lemma FlagClass.pairDensity_typeFlag_right {n m : ℕ}
    (F : FlagClass σ n) (G : FlagClass σ m) : F.pairDensity (typeFlagClass σ) G = F.density G := by
  rw [FlagClass.pairDensity_comm, FlagClass.pairDensity_typeFlag_left]

/-- Pair count of `(F₁, F₂)` in an induced subflag `G.induce W _` equals the number of
matching disjoint pairs inside `W`. -/
lemma pairCount_induce {U₁ U₂ V : Type*} [Fintype U₁] [Fintype U₂] [Fintype V]
    (F₁ : Flag σ U₁) (F₂ : Flag σ U₂) (G : Flag σ V) {W : Finset V} (hW : W ⊆ G.unlabeled) :
    pairCount F₁ F₂ (G.induce W (G.subset_unlabeled_iff.mp hW)) =
      by classical exact ((disjointPairs W (Fintype.card U₁ - k) (Fintype.card U₂ - k)).filter
        (fun p ↦ F₁.Matches G p.1 ∧ F₂.Matches G p.2)).card := by
  classical
  set hWd := G.subset_unlabeled_iff.mp hW; unfold pairCount
  refine Finset.card_bij (fun p _ ↦ (projFromInduce p.1, projFromInduce p.2)) ?_ ?_ ?_
  · intro ⟨A, B⟩ hp; simp only [Finset.mem_filter, mem_disjointPairs] at hp ⊢
    refine ⟨⟨projFromInduce_subset A, by rw [card_projFromInduce G hWd hp.1.1, hp.1.2.1],
      projFromInduce_subset B, by rw [card_projFromInduce G hWd hp.1.2.2.1, hp.1.2.2.2.1], ?_⟩,
      (matches_induce_iff F₁ G hW hp.1.1).mp hp.2.1,
      (matches_induce_iff F₂ G hW hp.1.2.2.1).mp hp.2.2⟩
    rw [Finset.disjoint_left]; intro v hvA hvB
    exact Finset.disjoint_left.mp hp.1.2.2.2.2
      ((mem_projFromInduce_iff A ⟨v, projFromInduce_subset A hvA⟩).mpr hvA)
      ((mem_projFromInduce_iff B ⟨v, projFromInduce_subset A hvA⟩).mpr hvB)
  · intro ⟨_, _⟩ hA ⟨_, _⟩ hB hAB; simp only [Finset.mem_filter, mem_disjointPairs] at hA hB
    exact Prod.ext (projFromInduce_inj G hWd hA.1.1 hB.1.1 (congrArg Prod.fst hAB))
      (projFromInduce_inj G hWd hA.1.2.2.1 hB.1.2.2.1 (congrArg Prod.snd hAB))
  · intro ⟨W₁, W₂⟩ hp; simp only [Finset.mem_filter, mem_disjointPairs] at hp
    have hsub1 := liftToInduce_subset_unlabeled G hWd hp.1.1
    have hsub2 := liftToInduce_subset_unlabeled G hWd hp.1.2.2.1
    refine ⟨(liftToInduce W₁ hp.1.1, liftToInduce W₂ hp.1.2.2.1), ?_,
      Prod.ext (projFromInduce_liftToInduce hp.1.1) (projFromInduce_liftToInduce hp.1.2.2.1)⟩
    simp only [Finset.mem_filter, mem_disjointPairs]
    refine ⟨⟨hsub1, by simp [liftToInduce, hp.1.2.1], hsub2, by simp [liftToInduce, hp.1.2.2.2.1],
      ?_⟩, by rw [matches_induce_iff F₁ G hW hsub1, projFromInduce_liftToInduce]; exact hp.2.1,
      by rw [matches_induce_iff F₂ G hW hsub2, projFromInduce_liftToInduce]; exact hp.2.2⟩
    rw [Finset.disjoint_left]; rintro (i | w) hx1 hx2
    · exact ((Flag.mem_unlabeled_iff _).mp (hsub1 hx1)) ⟨i, rfl⟩
    · exact Finset.disjoint_left.mp hp.1.2.2.2.2
        ((mem_liftToInduce_inr hp.1.1 w).mp hx1) ((mem_liftToInduce_inr hp.1.2.2.1 w).mp hx2)

/-- **Pair chain rule**: for `n₁ + n₂ ≤ m₁ ≤ m₂`,
`P(F₁, F₂; G) = ∑ H ∈ FlagClass σ m₁, P(F₁, F₂; H) * P(H, G)`. -/
theorem FlagClass.pairDensity_eq_sum_mul {n₁ n₂ m₁ m₂ : ℕ}
    (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂) (G : FlagClass σ m₂)
    (h₁ : n₁ + n₂ ≤ m₁) (h₂ : m₁ ≤ m₂) :
    F₁.pairDensity F₂ G = ∑ H : FlagClass σ m₁, F₁.pairDensity F₂ H * H.density G := by
  classical
  refine FlagClass.ind₃ (fun F₁ F₂ G ↦ ?_) F₁ F₂ G
  let SP := (disjointPairs G.unlabeled n₁ n₂).filter (fun p ↦ F₁.Matches G p.1 ∧ F₂.Matches G p.2)
  have hcount : pairCount F₁ F₂ G * (m₂ - (n₁ + n₂)).choose (m₁ - (n₁ + n₂)) =
      ∑ H : FlagClass σ m₁, pairCount F₁ F₂ H.out * subflagCount H.out G := by
    have hdc := card_prod_powersetCard_subset G.unlabeled SP (fun p ↦ p.1 ∪ p.2) (n₁ + n₂) m₁ h₁
      (fun p hp ↦ by
        have hdp := mem_disjointPairs.mp (Finset.mem_filter.mp hp).1
        exact ⟨Finset.union_subset hdp.1 hdp.2.2.1,
          by rw [Finset.card_union_of_disjoint hdp.2.2.2.2, hdp.2.1, hdp.2.2.2.1]⟩)
    rw [G.card_unlabeled_fin] at hdc
    rw [show pairCount F₁ F₂ G = SP.card by simp [SP, pairCount], hdc,
      ← Finset.sum_attach (G.unlabeled.powersetCard m₁)]
    have hstep : ∀ W ∈ (G.unlabeled.powersetCard m₁).attach,
        (SP.filter (fun p ↦ p.1 ∪ p.2 ⊆ W.val)).card = pairCount F₁ F₂ (G.induce W.val
          (G.subset_unlabeled_iff.mp (Finset.mem_powersetCard.mp W.property).1)) := fun W _ ↦ by
      have hsub := (Finset.mem_powersetCard.mp W.property).1
      rw [pairCount_induce F₁ F₂ G hsub]; congr 1; ext ⟨W₁, W₂⟩
      simp only [SP, Finset.mem_filter, mem_disjointPairs, Finset.union_subset_iff,
        Fintype.card_fin, add_tsub_cancel_left]
      exact ⟨fun ⟨⟨⟨_, hc1, _, hc2, hd⟩, hm⟩, h1, h2⟩ ↦ ⟨⟨h1, hc1, h2, hc2, hd⟩, hm⟩,
        fun ⟨⟨h1, hc1, h2, hc2, hd⟩, hm⟩ ↦
          ⟨⟨⟨h1.trans hsub, hc1, h2.trans hsub, hc2, hd⟩, hm⟩, h1, h2⟩⟩
    rw [Finset.sum_congr rfl hstep]
    exact sum_powersetCard_eq_sum_flagClass G (fun H ↦ pairCount F₁ F₂ H)
      (fun h ↦ pairCount_congr (Flag.IsIso.refl F₁) (Flag.IsIso.refl F₂) h)
  have hposA : (0 : ℝ) < ((m₂.choose n₁ * (m₂ - n₁).choose n₂ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  have hposB : (0 : ℝ) < ((m₂ - (n₁ + n₂)).choose (m₁ - (n₁ + n₂)) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hbinomR : (m₂.choose m₁ : ℝ) * ((m₁.choose n₁ * (m₁ - n₁).choose n₂ : ℕ) : ℝ) =
      ((m₂.choose n₁ * (m₂ - n₁).choose n₂ : ℕ) : ℝ) *
        ((m₂ - (n₁ + n₂)).choose (m₁ - (n₁ + n₂)) : ℝ) := by
    norm_cast
    have ha : m₁.choose (n₁ + n₂) * (n₁ + n₂).choose n₁ = m₁.choose n₁ * (m₁ - n₁).choose n₂ := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := m₁) (Nat.le_add_right n₁ n₂)
    have hb : m₂.choose (n₁ + n₂) * (n₁ + n₂).choose n₁ = m₂.choose n₁ * (m₂ - n₁).choose n₂ := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := m₂) (Nat.le_add_right n₁ n₂)
    calc m₂.choose m₁ * (m₁.choose n₁ * (m₁ - n₁).choose n₂)
        = (m₂.choose m₁ * m₁.choose (n₁ + n₂)) * (n₁ + n₂).choose n₁ := by rw [← ha]; ring
      _ = (m₂.choose (n₁ + n₂) * (n₁ + n₂).choose n₁) *
            (m₂ - (n₁ + n₂)).choose (m₁ - (n₁ + n₂)) := by rw [Nat.choose_mul (n := m₂) h₁]; ring
      _ = _ := by rw [hb]
  have hterm : ∀ H : FlagClass σ m₁,
      (FlagClass.mk F₁).pairDensity (FlagClass.mk F₂) H * H.density (FlagClass.mk G) =
        ((pairCount F₁ F₂ H.out : ℝ) * (subflagCount H.out G : ℝ)) /
          ((m₂.choose m₁ : ℝ) * ((m₁.choose n₁ * (m₁ - n₁).choose n₂ : ℕ) : ℝ)) := fun H ↦ by
    conv_lhs => rw [← H.mk_out]
    simp only [FlagClass.pairDensity_mk, FlagClass.density_mk, _root_.FlagAlgebra.pairDensity,
      subflagDensity, Fintype.card_fin, add_tsub_cancel_left]; ring
  simp_rw [hterm, ← Finset.sum_div, ← (by exact_mod_cast hcount :
    (pairCount F₁ F₂ G : ℝ) * ((m₂ - (n₁ + n₂)).choose (m₁ - (n₁ + n₂)) : ℝ) =
      ∑ H : FlagClass σ m₁, (pairCount F₁ F₂ H.out : ℝ) * (subflagCount H.out G : ℝ)),
    hbinomR, FlagClass.pairDensity_mk, _root_.FlagAlgebra.pairDensity, Fintype.card_fin,
    add_tsub_cancel_left]
  field_simp [hposA.ne', hposB.ne']

private lemma card_filter_add_card_filter_not_eq {α : Type*}
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h)]
  congr 1; ext x; by_cases hx : p x <;> simp [hx]

/-- **Product-versus-pair error bound**: for `n₁ + n₂ ≤ m`,
`|P(F₁, G) * P(F₂, G) - P(F₁, F₂; G)| ≤ 1 - ((m - n₁).choose n₂ : ℝ) / (m.choose n₂ : ℝ)`. -/
theorem FlagClass.abs_density_mul_sub_pairDensity_le {n₁ n₂ m : ℕ}
    (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂) (G : FlagClass σ m) (h : n₁ + n₂ ≤ m) :
    |F₁.density G * F₂.density G - F₁.pairDensity F₂ G| ≤
      1 - ((m - n₁).choose n₂ : ℝ) / (m.choose n₂ : ℝ) := by
  classical
  refine FlagClass.ind₃ (fun F₁ F₂ G ↦ ?_) F₁ F₂ G
  set S₁ := (G.unlabeled.powersetCard n₁).filter (F₁.Matches G)
  set S₂ := (G.unlabeled.powersetCard n₂).filter (F₂.Matches G)
  set All := G.unlabeled.powersetCard n₁ ×ˢ G.unlabeled.powersetCard n₂
  set P := (S₁ ×ˢ S₂).filter (fun p ↦ Disjoint p.1 p.2)
  set Q := (S₁ ×ˢ S₂).filter (fun p ↦ ¬ Disjoint p.1 p.2)
  have hPQ : S₁.card * S₂.card = P.card + Q.card := by
    rw [← Finset.card_product, card_filter_add_card_filter_not_eq]
  have hPeq : P.card = pairCount F₁ F₂ G := by
    unfold pairCount disjointPairs; simp only [Fintype.card_fin, add_tsub_cancel_left, P, S₁, S₂]
    congr 1; ext ⟨_, _⟩; simp [and_assoc, and_left_comm, and_comm]
  have hP_le : P.card ≤ m.choose n₁ * (m - n₁).choose n₂ := by
    rw [hPeq]; unfold pairCount; simp only [Fintype.card_fin, add_tsub_cancel_left]
    exact (Finset.card_filter_le _ _).trans_eq (by rw [card_disjointPairs, G.card_unlabeled_fin])
  have hQ_le : Q.card ≤ m.choose n₁ * m.choose n₂ - m.choose n₁ * (m - n₁).choose n₂ := by
    have hsub : Q ⊆ All.filter (fun p ↦ ¬ Disjoint p.1 p.2) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hprod, hnd⟩
      rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩, hnd⟩
    have hcomp := card_filter_add_card_filter_not_eq All (fun p ↦ Disjoint p.1 p.2)
    have hAll : All.card = m.choose n₁ * m.choose n₂ := by
      simp [All, Finset.card_product, Finset.card_powersetCard, G.card_unlabeled_fin]
    have hdisj : (All.filter (fun p ↦ Disjoint p.1 p.2)).card =
        m.choose n₁ * (m - n₁).choose n₂ := by
      rw [show All.filter (fun p ↦ Disjoint p.1 p.2) = disjointPairs G.unlabeled n₁ n₂ by
        ext ⟨W₁, W₂⟩; simp [All, mem_disjointPairs, Finset.mem_powersetCard, and_assoc],
        card_disjointPairs, G.card_unlabeled_fin]
    have := Finset.card_le_card hsub; omega
  set N_all : ℝ := (m.choose n₁ : ℝ) * (m.choose n₂ : ℝ)
  set N_disj : ℝ := (m.choose n₁ : ℝ) * ((m - n₁).choose n₂ : ℝ)
  have hpos1 : (0 : ℝ) < (m.choose n₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpos2 : (0 : ℝ) < (m.choose n₂ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hNall_pos : 0 < N_all := mul_pos hpos1 hpos2
  have hNdisj_pos : 0 < N_disj :=
    mul_pos hpos1 (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hNle : N_disj ≤ N_all := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.choose_le_choose n₂ (Nat.sub_le m n₁))) hpos1.le
  have hratio : N_disj / N_all = ((m - n₁).choose n₂ : ℝ) / (m.choose n₂ : ℝ) := by
    dsimp only [N_disj, N_all]; field_simp [hpos1.ne', hpos2.ne']
  have hprod : (FlagClass.mk F₁).density (FlagClass.mk G) *
      (FlagClass.mk F₂).density (FlagClass.mk G) = ((P.card : ℝ) + (Q.card : ℝ)) / N_all := by
    simp only [FlagClass.density_mk, subflagDensity, subflagCount, Fintype.card_fin,
      add_tsub_cancel_left]
    dsimp only [N_all]; rw [div_mul_div_comm, ← (by exact_mod_cast hPQ :
      ((S₁.card : ℝ) * (S₂.card : ℝ)) = (P.card : ℝ) + (Q.card : ℝ))]
  have hpair : (FlagClass.mk F₁).pairDensity (FlagClass.mk F₂) (FlagClass.mk G) =
      (P.card : ℝ) / N_disj := by
    simp only [FlagClass.pairDensity_mk, _root_.FlagAlgebra.pairDensity, Fintype.card_fin,
      add_tsub_cancel_left, hPeq, Nat.cast_mul, N_disj]
  have hPR : (P.card : ℝ) ≤ N_disj := by
    simpa [N_disj] using (Nat.cast_le.mpr hP_le : (P.card : ℝ) ≤ _)
  have hQR : (Q.card : ℝ) ≤ N_all - N_disj := by
    have hle_nat := Nat.mul_le_mul_left (m.choose n₁) (Nat.choose_le_choose n₂ (Nat.sub_le m n₁))
    have h1 : (Q.card : ℝ) ≤ ((m.choose n₁ * m.choose n₂ -
        m.choose n₁ * (m - n₁).choose n₂ : ℕ) : ℝ) := Nat.cast_le.mpr hQ_le
    rwa [Nat.cast_sub hle_nat, Nat.cast_mul, Nat.cast_mul] at h1
  rw [hprod, hpair, ← hratio, abs_le]
  have hsplit : ((P.card : ℝ) + (Q.card : ℝ)) / N_all =
      (P.card : ℝ) / N_all + (Q.card : ℝ) / N_all := add_div _ _ _
  constructor
  · have hQ0 : (0 : ℝ) ≤ (Q.card : ℝ) / N_all := by positivity
    have h2 := mul_le_mul_of_nonneg_right hPR
      (sub_nonneg.mpr (one_div_le_one_div_of_le hNdisj_pos hNle))
    have h3 : N_disj * (1 / N_disj - 1 / N_all) = 1 - N_disj / N_all := by
      field_simp [hNdisj_pos.ne', hNall_pos.ne']
    have h4 : (P.card : ℝ) / N_disj - (P.card : ℝ) / N_all =
        (P.card : ℝ) * (1 / N_disj - 1 / N_all) := by ring
    linarith
  · have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg P.card) hNdisj_pos hNle
    have h2 := div_le_div_of_nonneg_right hQR hNall_pos.le
    have h3 : (N_all - N_disj) / N_all = 1 - N_disj / N_all := by field_simp [hNall_pos.ne']
    linarith

/-- Fiberwise summation over disjoint pairs whose second component matches `F₂`, grouped by the
`FlagClass` induced on the first component. -/
lemma sum_disjointPairs_eq_sum_flagClass {n₁ n₂ : ℕ} {V : Type} [Fintype V]
    (F₂ : Flag σ (Fin (k + n₂))) (G : Flag σ V)
    [DecidablePred fun p : Finset V × Finset V ↦ F₂.Matches G p.2]
    (f : ∀ {W : Type} [Fintype W], Flag σ W → ℕ)
    (hf : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] {H₁ : Flag σ W₁} {H₂ : Flag σ W₂},
      H₁.IsIso H₂ → f H₁ = f H₂) :
    ∑ p ∈ ((disjointPairs G.unlabeled n₁ n₂).filter
        (fun p : Finset V × Finset V ↦ F₂.Matches G p.2)).attach,
        f (G.induce p.val.1 (G.subset_unlabeled_iff.mp
          (mem_disjointPairs.mp (Finset.mem_filter.mp p.property).1).1)) =
      ∑ H : FlagClass σ n₁, f H.out * pairCount H.out F₂ G := by
  set SP := (disjointPairs G.unlabeled n₁ n₂).filter
    (fun p : Finset V × Finset V ↦ F₂.Matches G p.2)
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : {x // x ∈ SP} ↦ G.induceClass p.val.1
      (mem_disjointPairs.mp (Finset.mem_filter.mp p.property).1).1
      (mem_disjointPairs.mp (Finset.mem_filter.mp p.property).1).2.1)
    (t := (Finset.univ : Finset (FlagClass σ n₁))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hconst : ∀ p ∈ SP.attach.filter (fun p : {x // x ∈ SP} ↦
      G.induceClass p.val.1 (mem_disjointPairs.mp (Finset.mem_filter.mp p.property).1).1
        (mem_disjointPairs.mp (Finset.mem_filter.mp p.property).1).2.1 = H),
      f (G.induce p.val.1 (G.subset_unlabeled_iff.mp
        (mem_disjointPairs.mp (Finset.mem_filter.mp p.property).1).1)) = f H.out := fun p hp ↦ by
    have hcls := (Finset.mem_filter.mp hp).2; rw [← H.mk_out] at hcls
    exact hf ((G.induceClass_eq_mk_iff _ _ _).mp hcls).symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1; unfold pairCount; simp only [Fintype.card_fin, add_tsub_cancel_left]
  refine Finset.card_bij (fun p _ ↦ p.val) ?_ ?_ ?_
  · intro p hp; have hcls := (Finset.mem_filter.mp hp).2; rw [← H.mk_out] at hcls
    rcases Finset.mem_filter.mp p.property with ⟨hdp, hm2⟩; simp only [Finset.mem_filter]
    exact ⟨hdp, (H.out.matches_iff_of_subset (mem_disjointPairs.mp hdp).1).mpr
      ((G.induceClass_eq_mk_iff _ _ _).mp hcls), hm2⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro p hp; simp only [Finset.mem_filter] at hp; rcases hp with ⟨hdp, hm1, hm2⟩
    refine ⟨⟨p, Finset.mem_filter.mpr ⟨hdp, hm2⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, rfl⟩
    rw [← H.mk_out]; exact (G.induceClass_eq_mk_iff _ _ _).mpr
      ((H.out.matches_iff_of_subset (mem_disjointPairs.mp hdp).1).mp hm1)

/-- One-step left compatibility identity for pair densities:
`∑ K ∈ FlagClass σ (n₁ + 1), P(F₁, K) * P(K, F₂; G) = P(F₁, F₂; G)`. -/
lemma sum_density_mul_pairDensity_succ {n₁ n₂ : ℕ}
    (F₁ : FlagClass σ n₁) (F₂ : FlagClass σ n₂) (G : FlagClass σ (n₁ + 1 + n₂)) :
    ∑ K : FlagClass σ (n₁ + 1), F₁.density K * K.pairDensity F₂ G = F₁.pairDensity F₂ G := by
  classical
  refine FlagClass.ind₃ (fun F₁ F₂ G ↦ ?_) F₁ F₂ G
  let SP := (disjointPairs G.unlabeled n₁ n₂).filter (fun p ↦ F₁.Matches G p.1 ∧ F₂.Matches G p.2)
  let SP' := (disjointPairs G.unlabeled (n₁ + 1) n₂).filter (fun p ↦ F₂.Matches G p.2)
  have hcount : pairCount F₁ F₂ G =
      ∑ K : FlagClass σ (n₁ + 1), subflagCount F₁ K.out * pairCount K.out F₂ G := by
    have hbij : SP.card = ∑ p ∈ SP', ((p.1.powersetCard n₁).filter (F₁.Matches G)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨(G.unlabeled \ p.2, p.2), p.1⟩) ?_ ?_ ?_
      · intro ⟨W₁, W₂⟩ hp; simp only [SP, Finset.mem_filter, mem_disjointPairs] at hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨mem_disjointPairs.mpr
          ⟨Finset.sdiff_subset, by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hp.1.2.2.1, G.card_unlabeled_fin,
              hp.1.2.2.2.1]; omega, hp.1.2.2.1, hp.1.2.2.2.1, Finset.sdiff_disjoint⟩, hp.2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_sdiff.mpr ⟨hp.1.1, hp.1.2.2.2.2⟩, hp.1.2.1⟩, hp.2.1⟩⟩
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1.2
      · intro ⟨⟨WK, W₂⟩, W₁⟩ h
        simp only [Finset.mem_sigma, SP', Finset.mem_filter, mem_disjointPairs,
          Finset.mem_powersetCard] at h
        have hWK : G.unlabeled \ W₂ = WK := (Finset.eq_of_subset_of_card_le
          (Finset.subset_sdiff.mpr ⟨h.1.1.1, h.1.1.2.2.2.2⟩) (by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h.1.1.2.2.1, G.card_unlabeled_fin,
              h.1.1.2.2.2.1, h.1.1.2.1]; omega)).symm
        exact ⟨(W₁, W₂), Finset.mem_filter.mpr ⟨mem_disjointPairs.mpr ⟨h.2.1.1.trans h.1.1.1,
          h.2.1.2, h.1.1.2.2.1, h.1.1.2.2.2.1, Disjoint.mono_left h.2.1.1 h.1.1.2.2.2.2⟩,
          h.2.2, h.1.2⟩, by simp [hWK]⟩
    rw [show pairCount F₁ F₂ G = SP.card by simp [SP, pairCount], hbij, ← Finset.sum_attach SP']
    have hstep : ∀ p ∈ SP'.attach, ((p.val.1.powersetCard n₁).filter (F₁.Matches G)).card =
        subflagCount F₁ (G.induce p.val.1 (G.subset_unlabeled_iff.mp
          (mem_disjointPairs.mp (Finset.mem_filter.mp p.property).1).1)) := fun p _ ↦ by
      rw [subflagCount_induce F₁ G (mem_disjointPairs.mp
        (Finset.mem_filter.mp p.property).1).1]; simp
    rw [Finset.sum_congr rfl hstep]
    exact sum_disjointPairs_eq_sum_flagClass F₂ G (fun H ↦ subflagCount F₁ H)
      (fun h ↦ subflagCount_congr (Flag.IsIso.refl F₁) h)
  have hbinomR : ((n₁ + 1).choose n₁ : ℝ) * (((n₁ + 1 + n₂).choose (n₁ + 1) *
      (n₁ + 1 + n₂ - (n₁ + 1)).choose n₂ : ℕ) : ℝ) =
      (((n₁ + 1 + n₂).choose n₁ * (n₁ + 1 + n₂ - n₁).choose n₂ : ℕ) : ℝ) := by
    norm_cast; have h1 := Nat.choose_mul (n := n₁ + 1 + n₂) (Nat.le_succ n₁)
    rw [show n₁ + 1 + n₂ - (n₁ + 1) = n₂ by omega, Nat.choose_self, mul_one, mul_comm, h1,
      show n₁ + 1 + n₂ - n₁ = n₂ + 1 by omega, show n₁ + 1 - n₁ = 1 by omega,
      Nat.choose_one_right, Nat.choose_succ_self_right]
  have hterm : ∀ K : FlagClass σ (n₁ + 1),
      (FlagClass.mk F₁).density K * K.pairDensity (FlagClass.mk F₂) (FlagClass.mk G) =
        ((subflagCount F₁ K.out : ℝ) * (pairCount K.out F₂ G : ℝ)) /
          (((n₁ + 1).choose n₁ : ℝ) * (((n₁ + 1 + n₂).choose (n₁ + 1) *
            (n₁ + 1 + n₂ - (n₁ + 1)).choose n₂ : ℕ) : ℝ)) := fun K ↦ by
    conv_lhs => rw [← K.mk_out]
    simp only [FlagClass.density_mk, FlagClass.pairDensity_mk, subflagDensity,
      _root_.FlagAlgebra.pairDensity, Fintype.card_fin, add_tsub_cancel_left]; ring
  simp_rw [hterm, ← Finset.sum_div, ← (by exact_mod_cast hcount : (pairCount F₁ F₂ G : ℝ) =
    ∑ K : FlagClass σ (n₁ + 1), (subflagCount F₁ K.out : ℝ) * (pairCount K.out F₂ G : ℝ)),
    hbinomR, FlagClass.pairDensity_mk, _root_.FlagAlgebra.pairDensity, Fintype.card_fin,
    add_tsub_cancel_left]

end Densities

/-! ### 3. Concrete non-vacuity and separation witnesses -/

section Witnesses

/-- The canonical 1-vertex type `Fin 1` with no edges. -/
def singleVertexType : SimpleGraph (Fin 1) := ⊥

/-- The `singleVertexType`-flag on `Fin (1 + 1)` whose two vertices are adjacent ($K_2$ rooted
at `0`). -/
def edgeFlagOne : Flag singleVertexType (Fin (1 + 1)) where
  graph := ⊤; embed := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  map_adj_iff i j := by change (⊤ : SimpleGraph _).Adj 0 0 ↔ _; simp [singleVertexType]

/-- The `singleVertexType`-flag on `Fin (1 + 1)` whose two vertices are non-adjacent
($\overline{K}_2$ rooted at `0`). -/
def nonEdgeFlagOne : Flag singleVertexType (Fin (1 + 1)) where
  graph := ⊥; embed := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  map_adj_iff i j := by change (⊥ : SimpleGraph _).Adj 0 0 ↔ _; simp [singleVertexType]

/-- A `singleVertexType`-flag on `Fin (1 + 2)` whose root `0` is isolated and whose two
unlabeled vertices `1` and `2` are adjacent. -/
def isolatedRootFlag : Flag singleVertexType (Fin (1 + 2)) where
  graph := SimpleGraph.fromRel (fun a b : Fin (1 + 2) ↦ a = 1 ∧ b = 2)
  embed := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  map_adj_iff i j := by change (SimpleGraph.fromRel _).Adj 0 0 ↔ _; simp [singleVertexType]

/-- An edge $K_2$ viewed as an `emptyType`-flag on `Fin (0 + 2)`. -/
def edgeFlagEmpty : Flag emptyType (Fin (0 + 2)) := Flag.ofGraph (⊤ : SimpleGraph (Fin (0 + 2)))

/-- A non-edge $\overline{K}_2$ viewed as an `emptyType`-flag on `Fin (0 + 2)`. -/
def nonEdgeFlagEmpty : Flag emptyType (Fin (0 + 2)) := Flag.ofGraph (⊥ : SimpleGraph (Fin (0 + 2)))

/-- Positive/negative $k = 1$ separation: `edgeFlagOne` and `nonEdgeFlagOne` are not isomorphic. -/
theorem edgeFlagOne_not_isIso_nonEdgeFlagOne : ¬ edgeFlagOne.IsIso nonEdgeFlagOne := by
  rintro ⟨φ⟩; simpa [nonEdgeFlagOne] using
    φ.toIso.map_adj_iff.mpr (by simp [edgeFlagOne] : edgeFlagOne.graph.Adj 0 1)

/-- The `FlagClass` classes of `edgeFlagOne` and `nonEdgeFlagOne` are distinct. -/
theorem mk_edgeFlagOne_ne_nonEdgeFlagOne : FlagClass.mk edgeFlagOne ≠ FlagClass.mk nonEdgeFlagOne :=
  FlagClass.mk_eq_mk_iff.not.mpr edgeFlagOne_not_isIso_nonEdgeFlagOne

/-- Positive/negative $k = 0$ separation: `edgeFlagEmpty` and `nonEdgeFlagEmpty` are not
isomorphic. -/
theorem edgeFlagEmpty_not_isIso_nonEdgeFlagEmpty : ¬ edgeFlagEmpty.IsIso nonEdgeFlagEmpty := by
  rintro ⟨φ⟩; simpa [nonEdgeFlagEmpty] using
    φ.toIso.map_adj_iff.mpr (by simp [edgeFlagEmpty] : edgeFlagEmpty.graph.Adj 0 1)

/-- The `FlagClass` classes of `edgeFlagEmpty` and `nonEdgeFlagEmpty` are distinct. -/
theorem mk_edgeFlagEmpty_ne_nonEdgeFlagEmpty :
    FlagClass.mk edgeFlagEmpty ≠ FlagClass.mk nonEdgeFlagEmpty := by
  simp [edgeFlagEmpty_not_isIso_nonEdgeFlagEmpty]

/-- The $k = 0$ edge flag has density `0` in `nonEdgeFlagEmpty` (and `1` in `edgeFlagEmpty`). -/
theorem density_edgeFlagEmpty_nonEdgeFlagEmpty :
    (FlagClass.mk edgeFlagEmpty).density (FlagClass.mk nonEdgeFlagEmpty) = 0 :=
  FlagClass.density_eq_zero_of_ne mk_edgeFlagEmpty_ne_nonEdgeFlagEmpty

@[simp] lemma edgeFlagOne_graph : edgeFlagOne.graph = ⊤ := by rfl

@[simp] lemma nonEdgeFlagOne_graph : nonEdgeFlagOne.graph = ⊥ := by rfl

@[simp] lemma isolatedRootFlag_embed : isolatedRootFlag.embed 0 = 0 := by rfl

lemma isolatedRootFlag_adj_one_two : isolatedRootFlag.graph.Adj 1 2 := by
  simp [isolatedRootFlag, SimpleGraph.fromRel_adj]

lemma isolatedRootFlag_not_adj_zero (x : Fin (1 + 2)) : ¬ isolatedRootFlag.graph.Adj 0 x := by
  simp [isolatedRootFlag, SimpleGraph.fromRel_adj]

private lemma isolatedRootFlag_adj_zero_iff (x : Fin (1 + 2)) :
    ¬ isolatedRootFlag.graph.Adj 0 x := isolatedRootFlag_not_adj_zero x

/-- The $k = 1$ edge flag has subflag density `0` in `isolatedRootFlag`. -/
theorem subflagDensity_edgeFlagOne_isolatedRootFlag :
    subflagDensity edgeFlagOne isolatedRootFlag = 0 := by
  classical
  have hzero : subflagCount edgeFlagOne isolatedRootFlag = 0 := by
    rw [subflagCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro W _ ⟨hW, ⟨φ⟩⟩
    have hadj' : (isolatedRootFlag.induce W hW).graph.Adj
        ((isolatedRootFlag.induce W hW).embed 0) (φ.toIso 1) := by
      rw [← φ.map_embed 0]; exact φ.toIso.map_adj_iff.mpr
        (by simp [edgeFlagOne] : edgeFlagOne.graph.Adj 0 1)
    have hne : φ.toIso 1 ≠ (isolatedRootFlag.induce W hW).embed 0 := by
      rw [← φ.map_embed 0]; exact φ.toIso.injective.ne (by change (1 : Fin (1 + 1)) ≠ 0; decide)
    rcases hx : φ.toIso 1 with i | ⟨w, hw⟩
    · exact hne (by rw [hx, Subsingleton.elim i 0]; rfl)
    · rw [hx, Flag.induce_adj_iff] at hadj'; exact isolatedRootFlag_adj_zero_iff w hadj'
  simp [subflagDensity, hzero]

/-- The $k = 1$ non-edge flag has subflag density `1` in `isolatedRootFlag`. -/
theorem subflagDensity_nonEdgeFlagOne_isolatedRootFlag :
    subflagDensity nonEdgeFlagOne isolatedRootFlag = 1 := by
  classical
  have hmatch : ∀ W ∈ isolatedRootFlag.unlabeled.powersetCard 1,
      nonEdgeFlagOne.Matches isolatedRootFlag W := fun W hW ↦ by
    rcases Finset.mem_powersetCard.mp hW with ⟨hsub, hcard⟩
    rcases Finset.card_eq_one.mp hcard with ⟨w, rfl⟩
    refine ⟨isolatedRootFlag.subset_unlabeled_iff.mp hsub, ⟨{
      toEquiv := {
        toFun := fun | 0 => Sum.inl 0 | 1 => Sum.inr ⟨w, Finset.mem_singleton_self w⟩
        invFun := fun | Sum.inl _ => 0 | Sum.inr _ => 1
        left_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        right_inv := fun | Sum.inl i => by simp [Subsingleton.elim i 0]
                         | Sum.inr ⟨_, hu⟩ => by simp [Finset.mem_singleton.mp hu] }
      map_rel_iff' := fun {a b} ↦ by
        simp only [nonEdgeFlagOne, Flag.induce_adj_iff, Equiv.coe_fn_mk, bot_adj]
        rcases a with ⟨_ | _ | n, hn⟩ <;> rcases b with ⟨_ | _ | m, hm⟩ <;> first
          | omega
          | (dsimp; try rw [show isolatedRootFlag.embed 0 = 0 from rfl]
             simp only [iff_false]
             first | exact isolatedRootFlag_adj_zero_iff _
                   | (rw [SimpleGraph.adj_comm]; exact isolatedRootFlag_adj_zero_iff _)
                   | exact isolatedRootFlag.graph.irrefl)
    }, fun i ↦ by rw [Fin.eq_zero i]; rfl⟩⟩
  have hcount : subflagCount nonEdgeFlagOne isolatedRootFlag = 2 := by
    rw [subflagCount_def]; simp only [Fintype.card_fin, add_tsub_cancel_left]
    rw [Finset.filter_true_of_mem hmatch, Finset.card_powersetCard,
      isolatedRootFlag.card_unlabeled_fin]; decide
  rw [subflagDensity, hcount]; norm_num

/-- Distinct $k = 1$ density separation on `FlagClass`: `edgeFlagOne` and `nonEdgeFlagOne` have
densities `0` and `1` respectively in `isolatedRootFlag`. -/
theorem density_edgeFlagOne_ne_nonEdgeFlagOne_isolatedRootFlag :
    (FlagClass.mk edgeFlagOne).density (FlagClass.mk isolatedRootFlag) ≠
      (FlagClass.mk nonEdgeFlagOne).density (FlagClass.mk isolatedRootFlag) := by
  simp [subflagDensity_edgeFlagOne_isolatedRootFlag, subflagDensity_nonEdgeFlagOne_isolatedRootFlag]

end Witnesses

end FlagAlgebra
