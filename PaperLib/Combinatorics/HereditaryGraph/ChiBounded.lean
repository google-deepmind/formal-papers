module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# $\chi$-Bounded Graph Classes, Stars, Star Forests, and Radius-Two Trees

This module develops the foundations of $\chi$-bounded hereditary graph classes on canonical
Mathlib `SimpleGraph` carriers: the $\chi$-boundedness predicates `SimpleGraph.IsChiBoundedForWith`
and `SimpleGraph.IsChiBoundedFor`, the open Gyárfás–Sumner Conjecture
`SimpleGraph.GyarfasSumnerConjecture`, colorability subadditivity and greedy degree coloring via
graph degeneracy, stars $K_{1,k}$, star forests $n K_{1,k}$, universal radius-two trees $T_{d,k}$,
the universal induced embedding of every finite tree of radius at most $2$ into $T_{|V|, |V|}$,
unconditional $\chi$-boundedness of stars and star forests (Atminas / Gyárfás), and nontrivial
positive and negative witnesses.

## Main declarations

- `SimpleGraph.IsChiBoundedForWith`, `SimpleGraph.isChiBoundedForWith_def`,
  `SimpleGraph.IsChiBoundedFor`, `SimpleGraph.isChiBoundedFor_def`,
  `SimpleGraph.IsChiBoundedForWith.chromaticNumber_le`,
  `SimpleGraph.IsChiBoundedForWith.colorable`,
  `SimpleGraph.IsChiBoundedForWith.mono_right`,
  `SimpleGraph.IsChiBoundedForWith.mono_left`,
  `SimpleGraph.IsChiBoundedForWith.congr_left`,
  `SimpleGraph.IsChiBoundedFor.mono_left`,
  `SimpleGraph.IsChiBoundedFor.congr_left`,
  `SimpleGraph.IsChiBoundedForWith.of_forall_cliqueFree_colorable`,
  `SimpleGraph.IsChiBoundedFor.exists_monotone_chiBound`.
- `SimpleGraph.GyarfasSumnerConjecture`, `SimpleGraph.gyarfasSumnerConjecture_def`,
  `SimpleGraph.GyarfasSumnerConjecture.isChiBoundedFor`.
- `SimpleGraph.Colorable.induce`, `SimpleGraph.Colorable.induce_mono`,
  `SimpleGraph.colorable_induce_of_natCard_le`,
  `SimpleGraph.colorable_induce_of_subset_union`,
  `SimpleGraph.colorable_of_union_induce`,
  `SimpleGraph.colorable_induce_of_subset_biUnion`,
  `SimpleGraph.colorable_of_forall_natCard_neighborSet_lt`,
  `SimpleGraph.CliqueFree.induce_neighborSet`.
- `SimpleGraph.optionStarGraph`, `SimpleGraph.optionStarGraphIsoCompleteBipartite`,
  `SimpleGraph.starForest`, `SimpleGraph.starForestOneIsoOptionStarGraph`,
  `SimpleGraph.starForest_isIndContained_of_le`,
  `SimpleGraph.radiusTwoTree`, `SimpleGraph.starForest_isIndContained_radiusTwoTree`,
  `SimpleGraph.isTree_radiusTwoTree`, `SimpleGraph.radius_radiusTwoTree_le_two`,
  `SimpleGraph.radius_radiusTwoTree_eq_two`,
  `SimpleGraph.isIndContained_radiusTwoTree_of_isTree_of_radius_le_two`.
- `SimpleGraph.optionStarGraphChiBound`, `SimpleGraph.optionStarGraphChiBound_mono`,
  `SimpleGraph.colorable_of_optionStarGraph_free_of_cliqueFree`,
  `SimpleGraph.starForestChiBound`, `SimpleGraph.starForestChiBound_mono`,
  `SimpleGraph.colorable_of_starForest_free_of_cliqueFree`,
  `SimpleGraph.isChiBoundedForWith_optionStarGraph`,
  `SimpleGraph.isChiBoundedFor_optionStarGraph`,
  `SimpleGraph.isChiBoundedForWith_starForest`,
  `SimpleGraph.isChiBoundedFor_starForest`.
- `SimpleGraph.isChiBoundedForWith_top_fin_two`,
  `SimpleGraph.not_isChiBoundedForWith_top_fin_three_zero`,
  `SimpleGraph.radiusTwoTree_two_one_witness`.

## Source correspondence

- (corresponding also to
 of `arXiv:1711.01483`): Section 4 (`optionStarGraphChiBound`,
  `colorable_of_optionStarGraph_free_of_cliqueFree`, `starForestChiBound`,
  `colorable_of_starForest_free_of_cliqueFree`, `isChiBoundedFor_optionStarGraph`,
  `isChiBoundedFor_starForest`).
- Section 5 (`isChiBoundedForWith_top_fin_two`,
  `not_isChiBoundedForWith_top_fin_three_zero`, `radiusTwoTree_two_one_witness`).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. $\chi$-Boundedness and the Gyárfás–Sumner Conjecture -/

section ChiBounded

variable {V W W₁ W₂ : Type*}

/-- A graph `H` defines a **$\chi$-bounded** hereditary class with binding function `f : ℕ → ℕ`
if every finite induced-`H`-free graph `G` (on `Type`) satisfies `χ(G) ≤ f(ω(G))`. -/
def IsChiBoundedForWith (H : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.IsInducedSubgraphFree H → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

lemma isChiBoundedForWith_def (H : SimpleGraph W) (f : ℕ → ℕ) :
    H.IsChiBoundedForWith f ↔
      ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree H → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := Iff.rfl

/-- A graph `H` defines a **$\chi$-bounded** hereditary class if there exists a binding function
`f : ℕ → ℕ` such that every finite induced-`H`-free graph `G` satisfies `χ(G) ≤ f(ω(G))`. -/
def IsChiBoundedFor (H : SimpleGraph W) : Prop :=
  ∃ f : ℕ → ℕ, H.IsChiBoundedForWith f

lemma isChiBoundedFor_def (H : SimpleGraph W) :
    H.IsChiBoundedFor ↔ ∃ f : ℕ → ℕ, H.IsChiBoundedForWith f := Iff.rfl

/-- Universe-polymorphic chromatic-number bound from `SimpleGraph.IsChiBoundedForWith`. -/
theorem IsChiBoundedForWith.chromaticNumber_le [Finite V] {H : SimpleGraph W} {f : ℕ → ℕ}
    {G : SimpleGraph V} (hf : H.IsChiBoundedForWith f) (hG : G.IsInducedSubgraphFree H) :
    G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
  have hbound := hf (Fin (Nat.card V)) (G.comap e.symm)
    ((iso.isInducedSubgraphFree_iff_left H).mpr hG)
  rwa [chromaticNumber_congr iso, cliqueNum_congr iso] at hbound

/-- Universe-polymorphic colorability bound from `SimpleGraph.IsChiBoundedForWith`. -/
theorem IsChiBoundedForWith.colorable [Finite V] {H : SimpleGraph W} {f : ℕ → ℕ}
    {G : SimpleGraph V} (hf : H.IsChiBoundedForWith f) (hG : G.IsInducedSubgraphFree H) :
    G.Colorable (f G.cliqueNum) :=
  chromaticNumber_le_iff_colorable.mp (hf.chromaticNumber_le hG)

/-- Pointwise larger functions remain $\chi$-binding functions. -/
lemma IsChiBoundedForWith.mono_right {H : SimpleGraph W} {f g : ℕ → ℕ}
    (hf : H.IsChiBoundedForWith f) (hfg : ∀ ω, f ω ≤ g ω) : H.IsChiBoundedForWith g :=
  fun V _ G hG ↦ (hf V G hG).trans (Nat.cast_le.mpr (hfg G.cliqueNum))

/-- If `H₁` is an induced subgraph of `H₂`, every $\chi$-binding function for `H₂` is also a
$\chi$-binding function for `H₁`. -/
lemma IsChiBoundedForWith.mono_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {f : ℕ → ℕ}
    (hH₂ : H₂.IsChiBoundedForWith f) (h : H₁ ⊴ H₂) : H₁.IsChiBoundedForWith f :=
  fun V _ G hG ↦ hH₂ V G (hG.mono_right h)

/-- Isomorphic forbidden graphs share the same $\chi$-binding functions. -/
lemma IsChiBoundedForWith.congr_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {f : ℕ → ℕ}
    (e : H₁ ≃g H₂) : H₁.IsChiBoundedForWith f ↔ H₂.IsChiBoundedForWith f :=
  ⟨fun h ↦ h.mono_left e.symm.isIndContained, fun h ↦ h.mono_left e.isIndContained⟩

/-- If `H₁` is an induced subgraph of `H₂` and `H₂` is $\chi$-bounded, then so is `H₁`. -/
lemma IsChiBoundedFor.mono_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hH₂ : H₂.IsChiBoundedFor) (h : H₁ ⊴ H₂) : H₁.IsChiBoundedFor :=
  let ⟨f, hf⟩ := hH₂; ⟨f, hf.mono_left h⟩

/-- Isomorphic forbidden graphs are $\chi$-bounded together. -/
lemma IsChiBoundedFor.congr_left {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    H₁.IsChiBoundedFor ↔ H₂.IsChiBoundedFor :=
  ⟨fun h ↦ h.mono_left e.symm.isIndContained, fun h ↦ h.mono_left e.isIndContained⟩

/-- To prove `H.IsChiBoundedForWith f`, it suffices to show that every finite `H`-free and
`K_{ω + 1}`-free graph is `f ω`-colorable. -/
theorem IsChiBoundedForWith.of_forall_cliqueFree_colorable {H : SimpleGraph W} {f : ℕ → ℕ}
    (h : ∀ (V : Type) [Finite V] (G : SimpleGraph V) (ω : ℕ),
      G.IsInducedSubgraphFree H → G.CliqueFree (ω + 1) → G.Colorable (f ω)) :
    H.IsChiBoundedForWith f := by
  intro V _ G hG
  have hcf : G.CliqueFree (G.cliqueNum + 1) := fun s hs ↦ by
    have hle := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq] at hle
    omega
  exact chromaticNumber_le_iff_colorable.mpr (h V G G.cliqueNum hG hcf)

/-- Every $\chi$-bounded graph admits a monotone $\chi$-binding function. -/
theorem IsChiBoundedFor.exists_monotone_chiBound {H : SimpleGraph W} (hH : H.IsChiBoundedFor) :
    ∃ f : ℕ → ℕ, Monotone f ∧ H.IsChiBoundedForWith f := by
  obtain ⟨g, hg⟩ := hH
  let f : ℕ → ℕ := Nat.rec (g 0) fun n acc ↦ max acc (g (n + 1))
  have hf_mono : Monotone f := monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  have hgf : ∀ ω, g ω ≤ f ω := by
    rintro (_ | n)
    · exact le_rfl
    · exact le_max_right _ _
  exact ⟨f, hf_mono, hg.mono_right hgf⟩

/-- The **Gyárfás–Sumner Conjecture** asserts that for every finite tree `T`, the class of
induced-`T`-free graphs is $\chi$-bounded. -/
def GyarfasSumnerConjecture : Prop :=
  ∀ (W : Type) [Finite W] (T : SimpleGraph W), T.IsTree → T.IsChiBoundedFor

lemma gyarfasSumnerConjecture_def :
    GyarfasSumnerConjecture ↔
      ∀ (W : Type) [Finite W] (T : SimpleGraph W), T.IsTree → T.IsChiBoundedFor := Iff.rfl

/-- Universe-polymorphic elimination of `SimpleGraph.GyarfasSumnerConjecture`. -/
lemma GyarfasSumnerConjecture.isChiBoundedFor [Finite W] {T : SimpleGraph W}
    (hGS : GyarfasSumnerConjecture) (hT : T.IsTree) : T.IsChiBoundedFor := by
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let iso : T.comap e.symm ≃g T := Iso.comap e.symm T
  exact (IsChiBoundedFor.congr_left iso).mp
    (hGS (Fin (Nat.card W)) (T.comap e.symm) (iso.isTree_iff.mpr hT))

end ChiBounded

/-! ### 2. Colorability Subadditivity and Greedy Degree Bound -/

section ColorabilitySubadditivity

variable {V : Type*}

/-- Any induced subgraph of an `n`-colorable graph is `n`-colorable. -/
lemma Colorable.induce {G : SimpleGraph V} {n : ℕ} (h : G.Colorable n) (s : Set V) :
    (G.induce s).Colorable n :=
  h.of_hom (Embedding.induce s).toHom

/-- Colorability of induced subgraphs is antitone in the vertex subset. -/
lemma Colorable.induce_mono {G : SimpleGraph V} {s t : Set V} {n : ℕ}
    (h : (G.induce t).Colorable n) (hst : s ⊆ t) : (G.induce s).Colorable n :=
  h.of_hom ⟨fun x ↦ ⟨x.val, hst x.property⟩, fun hadj ↦ hadj⟩

/-- An induced subgraph on a finite subset of cardinality at most `n` is `n`-colorable. -/
lemma colorable_induce_of_natCard_le {G : SimpleGraph V} {s : Set V} {n : ℕ} [Finite s]
    (h : Nat.card s ≤ n) : (G.induce s).Colorable n := by
  have : Fintype s := Fintype.ofFinite s
  rw [Nat.card_eq_fintype_card] at h
  exact (G.induce s).colorable_of_fintype.mono h

/-- Colorability is subadditive over binary unions of induced subgraphs. -/
theorem colorable_induce_of_subset_union {G : SimpleGraph V} {s t₁ t₂ : Set V} {c₁ c₂ : ℕ}
    (hst : s ⊆ t₁ ∪ t₂) (h₁ : (G.induce t₁).Colorable c₁) (h₂ : (G.induce t₂).Colorable c₂) :
    (G.induce s).Colorable (c₁ + c₂) := by
  classical
  obtain ⟨C₁⟩ := h₁
  obtain ⟨C₂⟩ := h₂
  let C : (G.induce s).Coloring (Fin c₁ ⊕ Fin c₂) :=
    Coloring.mk
      (fun v ↦ if hv : v.val ∈ t₁ then Sum.inl (C₁ ⟨v.val, hv⟩)
        else Sum.inr (C₂ ⟨v.val, (hst v.property).resolve_left hv⟩))
      (by
        intro u v hadj
        by_cases hu : u.val ∈ t₁ <;> by_cases hv : v.val ∈ t₁
        · simp only [hu, hv, ↓reduceDIte]
          exact Sum.inl_injective.ne (C₁.valid hadj)
        · simp [hu, hv]
        · simp [hu, hv]
        · simp only [hu, hv, ↓reduceDIte]
          exact Sum.inr_injective.ne (C₂.valid hadj))
  simpa [Fintype.card_sum] using C.colorable

/-- If a graph is covered by two induced subgraphs that are `c₁`- and `c₂`-colorable, then the
graph is `(c₁ + c₂)`-colorable. -/
theorem colorable_of_union_induce {G : SimpleGraph V} {t₁ t₂ : Set V} {c₁ c₂ : ℕ}
    (ht : ∀ v : V, v ∈ t₁ ∨ v ∈ t₂) (h₁ : (G.induce t₁).Colorable c₁)
    (h₂ : (G.induce t₂).Colorable c₂) : G.Colorable (c₁ + c₂) :=
  (colorable_induce_of_subset_union (s := Set.univ) (fun v _ ↦ ht v) h₁ h₂).of_hom
    G.induceUnivIso.symm.toHom

/-- Colorability is subadditive over finite indexed unions of induced subgraphs. -/
theorem colorable_induce_of_subset_biUnion {ι : Type*} {G : SimpleGraph V} {s : Set V}
    {A : Finset ι} {t : ι → Set V} {c : ι → ℕ}
    (hst : s ⊆ ⋃ i ∈ A, t i) (h : ∀ i ∈ A, (G.induce (t i)).Colorable (c i)) :
    (G.induce s).Colorable (∑ i ∈ A, c i) := by
  classical
  induction A using Finset.induction generalizing s with
  | empty =>
    have hempty : s = ∅ := Set.subset_empty_iff.mp (by simpa using hst)
    have : IsEmpty s := hempty ▸ inferInstanceAs (IsEmpty (∅ : Set V))
    simpa using Colorable.of_isEmpty (G := G.induce s) 0
  | @insert a A' ha ih =>
    rw [Finset.sum_insert ha]
    have hst' : s ⊆ t a ∪ ⋃ i ∈ A', t i := by
      simpa [Finset.set_biUnion_insert] using hst
    exact colorable_induce_of_subset_union hst' (h a (Finset.mem_insert_self a A'))
      (ih Set.Subset.rfl fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Greedy degree coloring: if every vertex of a finite graph `G` has strictly fewer than `d`
neighbors, then `G` is `d`-colorable. -/
theorem colorable_of_forall_natCard_neighborSet_lt [Finite V] {G : SimpleGraph V} {d : ℕ}
    (hdeg : ∀ v : V, Nat.card (G.neighborSet v) < d) : G.Colorable d := by
  cases d with
  | zero =>
    have : IsEmpty V := ⟨fun v ↦ Nat.not_lt_zero _ (hdeg v)⟩
    exact Colorable.of_isEmpty 0
  | succ k =>
    have hsub : G.IsSubgraphDegenerate k := fun S _ ⟨v, hv⟩ ↦ by
      refine ⟨v, hv, ?_⟩
      have hle : {w ∈ S | G.Adj v w}.ncard ≤ (G.neighborSet v).ncard :=
        Set.ncard_le_ncard (fun _ hw ↦ hw.2) (Set.toFinite _)
      rw [Set.ncard_def] at hle
      exact hle.trans (Nat.lt_succ_iff.mp (hdeg v))
    exact hsub.colorable_of_finite

/-- The open neighborhood of any vertex in a `K_{ω + 1}`-free graph induces a `K_ω`-free graph. -/
lemma CliqueFree.induce_neighborSet {G : SimpleGraph V} {ω : ℕ} (h : G.CliqueFree (ω + 1))
    (v : V) : (G.induce (G.neighborSet v)).CliqueFree ω := by
  rw [G.cliqueFree_induce_iff]
  simpa using CliqueFreeOn.of_succ G (h.cliqueFreeOn (s := Set.univ)) (Set.mem_univ v)

end ColorabilitySubadditivity

/-! ### 3. Stars, Star Forests, and Universal Radius-Two Trees -/

section StarsAndRadiusTwoTrees

/-- The star $K_{1, k}$ on `Option (Fin k)` with center `none` and `k` leaves `some i`. -/
def optionStarGraph (k : ℕ) : SimpleGraph (Option (Fin k)) where
  Adj u v := (u = none ∧ v.isSome) ∨ (u.isSome ∧ v = none)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

/-- Decidability of adjacency in `optionStarGraph k`. -/
instance instDecidableRelAdjOptionStarGraph (k : ℕ) : DecidableRel (optionStarGraph k).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

lemma optionStarGraph_adj (k : ℕ) (u v : Option (Fin k)) :
    (optionStarGraph k).Adj u v ↔ (u = none ∧ v.isSome) ∨ (u.isSome ∧ v = none) := Iff.rfl

@[simp] lemma optionStarGraph_adj_none_some (k : ℕ) (i : Fin k) :
    (optionStarGraph k).Adj none (some i) := Or.inl ⟨rfl, rfl⟩

@[simp] lemma optionStarGraph_adj_some_none (k : ℕ) (i : Fin k) :
    (optionStarGraph k).Adj (some i) none := Or.inr ⟨rfl, rfl⟩

@[simp] lemma not_optionStarGraph_adj_some_some (k : ℕ) (i j : Fin k) :
    ¬ (optionStarGraph k).Adj (some i) (some j) := by simp [optionStarGraph]

/-- Canonical graph isomorphism between `optionStarGraph k` and
`completeBipartiteGraph Unit (Fin k)`. -/
def optionStarGraphIsoCompleteBipartite (k : ℕ) :
    optionStarGraph k ≃g completeBipartiteGraph Unit (Fin k) where
  toFun
    | none => Sum.inl ()
    | some i => Sum.inr i
  invFun
    | Sum.inl () => none
    | Sum.inr i => some i
  left_inv u := by cases u <;> rfl
  right_inv v := by rcases v with ⟨⟩ | i <;> rfl
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp [optionStarGraph, completeBipartiteGraph]

@[simp] lemma optionStarGraphIsoCompleteBipartite_none (k : ℕ) :
    optionStarGraphIsoCompleteBipartite k none = Sum.inl () := rfl

@[simp] lemma optionStarGraphIsoCompleteBipartite_some (k : ℕ) (i : Fin k) :
    optionStarGraphIsoCompleteBipartite k (some i) = Sum.inr i := rfl

@[simp] lemma optionStarGraphIsoCompleteBipartite_symm_inl (k : ℕ) :
    (optionStarGraphIsoCompleteBipartite k).symm (Sum.inl ()) = none := rfl

@[simp] lemma optionStarGraphIsoCompleteBipartite_symm_inr (k : ℕ) (i : Fin k) :
    (optionStarGraphIsoCompleteBipartite k).symm (Sum.inr i) = some i := rfl

/-- The star forest $n K_{1, k}$: the disjoint union of `n` copies of `optionStarGraph k`. -/
def starForest (n k : ℕ) : SimpleGraph (Fin n × Option (Fin k)) where
  Adj u v := u.1 = v.1 ∧ (optionStarGraph k).Adj u.2 v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ (optionStarGraph k).loopless.irrefl _ h.2⟩

/-- Decidability of adjacency in `starForest n k`. -/
instance instDecidableRelAdjStarForest (n k : ℕ) : DecidableRel (starForest n k).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

@[simp, grind =] lemma starForest_adj (n k : ℕ) (u v : Fin n × Option (Fin k)) :
    (starForest n k).Adj u v ↔ u.1 = v.1 ∧ (optionStarGraph k).Adj u.2 v.2 := Iff.rfl

/-- Canonical graph isomorphism between `starForest 1 k` and `optionStarGraph k`. -/
def starForestOneIsoOptionStarGraph (k : ℕ) : starForest 1 k ≃g optionStarGraph k where
  toFun u := u.2
  invFun x := (0, x)
  left_inv u := Prod.ext (Subsingleton.elim _ _) rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by simp [Subsingleton.elim u.1 v.1]

@[simp] lemma starForestOneIsoOptionStarGraph_apply (k : ℕ) (u : Fin 1 × Option (Fin k)) :
    starForestOneIsoOptionStarGraph k u = u.2 := rfl

@[simp] lemma starForestOneIsoOptionStarGraph_symm_apply (k : ℕ) (x : Option (Fin k)) :
    (starForestOneIsoOptionStarGraph k).symm x = (0, x) := rfl

/-- Star forests are monotone in both the number of stars and the leaf count under induced
subgraph containment. -/
theorem starForest_isIndContained_of_le {n₁ n₂ k₁ k₂ : ℕ} (hn : n₁ ≤ n₂) (hk : k₁ ≤ k₂) :
    starForest n₁ k₁ ⊴ starForest n₂ k₂ := by
  refine ⟨⟨⟨fun u ↦ (Fin.castLE hn u.1, u.2.map (Fin.castLE hk)), ?_⟩, ?_⟩⟩
  · intro u v h
    exact Prod.ext (Fin.castLE_injective hn (congrArg Prod.fst h))
      (Option.map_injective (Fin.castLE_injective hk) (congrArg Prod.snd h))
  · rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
    change (starForest n₂ k₂).Adj (Fin.castLE hn i₁, x₁.map (Fin.castLE hk))
        (Fin.castLE hn i₂, x₂.map (Fin.castLE hk)) ↔
      (starForest n₁ k₁).Adj (i₁, x₁) (i₂, x₂)
    cases x₁ <;> cases x₂ <;> simp [optionStarGraph]

/-- The universal radius-two tree $T_{d, k}$: a root `none` joined to `d` centers
`some (i, none)`, each joined to `k` leaves `some (i, some j)`. -/
def radiusTwoTree (d k : ℕ) : SimpleGraph (Option (Fin d × Option (Fin k))) where
  Adj u v :=
    match u, v with
    | none, some (_, none) => True
    | some (_, none), none => True
    | some (i₁, none), some (i₂, some _) => i₁ = i₂
    | some (i₁, some _), some (i₂, none) => i₁ = i₂
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases v with _ | ⟨i₂, _ | j₂⟩ <;> simp_all⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | ⟨i, _ | j⟩ <;> simp at h⟩

/-- Decidability of adjacency in `radiusTwoTree d k`. -/
instance instDecidableRelAdjRadiusTwoTree (d k : ℕ) :
    DecidableRel (radiusTwoTree d k).Adj := fun u v ↦ by
  rcases u with _ | ⟨i₁, _ | j₁⟩ <;> rcases v with _ | ⟨i₂, _ | j₂⟩ <;>
    dsimp [radiusTwoTree] <;> infer_instance

@[simp] lemma radiusTwoTree_adj_none_some_none (d k : ℕ) (i : Fin d) :
    (radiusTwoTree d k).Adj none (some (i, none)) := trivial

@[simp] lemma radiusTwoTree_adj_some_none_none (d k : ℕ) (i : Fin d) :
    (radiusTwoTree d k).Adj (some (i, none)) none := trivial

@[simp] lemma not_radiusTwoTree_adj_none_some_some (d k : ℕ) (i : Fin d) (j : Fin k) :
    ¬ (radiusTwoTree d k).Adj none (some (i, some j)) := id

@[simp] lemma not_radiusTwoTree_adj_some_some_none (d k : ℕ) (i : Fin d) (j : Fin k) :
    ¬ (radiusTwoTree d k).Adj (some (i, some j)) none := id

@[simp] lemma radiusTwoTree_adj_some_iff (d k : ℕ) (u v : Fin d × Option (Fin k)) :
    (radiusTwoTree d k).Adj (some u) (some v) ↔ (starForest d k).Adj u v := by
  rcases u with ⟨i₁, _ | j₁⟩ <;> rcases v with ⟨i₂, _ | j₂⟩ <;>
    simp [radiusTwoTree, starForest, optionStarGraph]

/-- Deleting the root of `radiusTwoTree d k` yields `starForest d k` as an induced subgraph. -/
theorem starForest_isIndContained_radiusTwoTree (d k : ℕ) :
    starForest d k ⊴ radiusTwoTree d k :=
  ⟨⟨⟨some, Option.some_injective _⟩, fun {u v} ↦ radiusTwoTree_adj_some_iff d k u v⟩⟩

private def radiusTwoDepth {d k : ℕ} : Option (Fin d × Option (Fin k)) → ℕ
  | none => 0
  | some (_, none) => 1
  | some (_, some _) => 2

/-- For every `d, k : ℕ`, `radiusTwoTree d k` is a tree. -/
theorem isTree_radiusTwoTree (d k : ℕ) : (radiusTwoTree d k).IsTree := by
  have hreach_root : ∀ v, (radiusTwoTree d k).Reachable none v := by
    rintro (_ | ⟨i, _ | j⟩)
    · exact Reachable.refl _
    · exact (radiusTwoTree_adj_none_some_none d k i).reachable
    · exact (radiusTwoTree_adj_none_some_none d k i).reachable.trans
        (Adj.reachable (by simp [radiusTwoTree]))
  have hconn : (radiusTwoTree d k).Connected :=
    { preconnected := fun u v ↦ (hreach_root u).symm.trans (hreach_root v)
      nonempty := ⟨none⟩ }
  refine ⟨hconn, ?_⟩
  intro u c hc
  classical
  have hne_fin : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨w, hw_fin, hmax⟩ := Finset.exists_max_image c.support.toFinset radiusTwoDepth hne_fin
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_fin
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have ha_adj : (radiusTwoTree d k).Adj w c'.snd := c'.adj_snd hc'.not_nil
  have hb_adj : (radiusTwoTree d k).Adj w c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
  have ha_mem : c'.snd ∈ c.support :=
    (c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support 1)
  have hb_mem : c'.penultimate ∈ c.support :=
    (c.mem_support_rotate_iff w hw).mp (c'.getVert_mem_support (c'.length - 1))
  have hda : radiusTwoDepth c'.snd ≤ radiusTwoDepth w :=
    hmax _ (List.mem_toFinset.mpr ha_mem)
  have hdb : radiusTwoDepth c'.penultimate ≤ radiusTwoDepth w :=
    hmax _ (List.mem_toFinset.mpr hb_mem)
  have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  rcases w with _ | ⟨i, _ | j⟩
  · rcases h1 : c'.snd with _ | ⟨i₁, _ | j₁⟩
    · rw [h1] at ha_adj; exact (radiusTwoTree d k).loopless.irrefl _ ha_adj
    · rw [h1] at hda; simp [radiusTwoDepth] at hda
    · rw [h1] at ha_adj; exact not_radiusTwoTree_adj_none_some_some d k i₁ j₁ ha_adj
  · have ha_none : c'.snd = none := by
      rcases h1 : c'.snd with _ | ⟨i₁, _ | j₁⟩
      · rfl
      · rw [h1] at ha_adj; simp [radiusTwoTree] at ha_adj
      · rw [h1] at hda; simp [radiusTwoDepth] at hda
    have hb_none : c'.penultimate = none := by
      rcases h1 : c'.penultimate with _ | ⟨i₁, _ | j₁⟩
      · rfl
      · rw [h1] at hb_adj; simp [radiusTwoTree] at hb_adj
      · rw [h1] at hdb; simp [radiusTwoDepth] at hdb
    exact hne (ha_none.trans hb_none.symm)
  · have ha_eq : c'.snd = some (i, none) := by
      rcases h1 : c'.snd with _ | ⟨i₁, _ | j₁⟩
      · rw [h1] at ha_adj; exact (not_radiusTwoTree_adj_some_some_none d k i j ha_adj).elim
      · rw [h1] at ha_adj; simp only [radiusTwoTree] at ha_adj; simp [ha_adj]
      · rw [h1] at ha_adj; simp [radiusTwoTree] at ha_adj
    have hb_eq : c'.penultimate = some (i, none) := by
      rcases h1 : c'.penultimate with _ | ⟨i₁, _ | j₁⟩
      · rw [h1] at hb_adj; exact (not_radiusTwoTree_adj_some_some_none d k i j hb_adj).elim
      · rw [h1] at hb_adj; simp only [radiusTwoTree] at hb_adj; simp [hb_adj]
      · rw [h1] at hb_adj; simp [radiusTwoTree] at hb_adj
    exact hne (ha_eq.trans hb_eq.symm)

/-- The radius of `radiusTwoTree d k` is at most `2`. -/
theorem radius_radiusTwoTree_le_two (d k : ℕ) : (radiusTwoTree d k).radius ≤ 2 := by
  refine radius_le_eccent (u := none) |>.trans (eccent_le_iff _ _ |>.mpr ?_)
  rintro (_ | ⟨i, _ | j⟩)
  · simp
  · exact (edist_eq_one_iff_adj.mpr (radiusTwoTree_adj_none_some_none d k i)).trans_le one_le_two
  · have h1 : (radiusTwoTree d k).Adj none (some (i, none)) :=
      radiusTwoTree_adj_none_some_none d k i
    have h2 : (radiusTwoTree d k).Adj (some (i, none)) (some (i, some j)) := by
      simp [radiusTwoTree]
    simpa using (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le

private lemma two_le_edist_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : 2 ≤ G.edist u v := by
  by_contra hlt
  push Not at hlt
  have hle1 : G.edist u v ≤ 1 := by
    have : G.edist u v < (1 : ℕ∞) + 1 := by simpa [one_add_one_eq_two] using hlt
    exact Order.le_of_lt_add_one this
  rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
  · exact hnadj hadj
  · exact hne heq

/-- Whenever `2 ≤ d` and `1 ≤ k`, `radiusTwoTree d k` has radius exactly `2`. -/
theorem radius_radiusTwoTree_eq_two {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    (radiusTwoTree d k).radius = 2 := by
  refine le_antisymm (radius_radiusTwoTree_le_two d k) (le_iInf fun u ↦ ?_)
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  rcases u with _ | ⟨i, _ | j⟩
  · exact (two_le_edist_of_ne_of_not_adj (v := some (i₀, some j₀)) (by simp)
      (not_radiusTwoTree_adj_none_some_some d k i₀ j₀)).trans edist_le_eccent
  · by_cases hi : i = i₀
    · exact (two_le_edist_of_ne_of_not_adj (v := some (i₁, some j₀)) (by simp)
        (by simp [radiusTwoTree, hi, hi01])).trans edist_le_eccent
    · exact (two_le_edist_of_ne_of_not_adj (v := some (i₀, some j₀)) (by simp)
        (by simp [radiusTwoTree, hi])).trans edist_le_eccent
  · exact (two_le_edist_of_ne_of_not_adj (v := none) (by simp)
      (not_radiusTwoTree_adj_some_some_none d k i j)).trans edist_le_eccent

private lemma eq_of_adj_of_adj_of_isAcyclic {W : Type*} {T : SimpleGraph W} (hA : T.IsAcyclic)
    {r u v w : W} (hru : T.Adj r u) (huv : T.Adj u v) (hrw : T.Adj r w) (hwv : T.Adj w v)
    (hrv : r ≠ v) : u = w := by
  have hp1 : (Walk.cons hru (Walk.cons huv Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp [hru.ne, huv.ne, hrv]
  have hp2 : (Walk.cons hrw (Walk.cons hwv Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp [hrw.ne, hwv.ne, hrv]
  have heq := congrArg (fun p : T.Path r v ↦ p.val.snd)
    ((hA.subsingleton_path r v).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
  simpa using heq

private lemma not_adj_of_adj_of_adj_of_isAcyclic {W : Type*} {T : SimpleGraph W} (hA : T.IsAcyclic)
    {r u v : W} (hru : T.Adj r u) (hrv : T.Adj r v) : ¬ T.Adj u v := by
  intro huv
  have hp1 : (Walk.cons hru (Walk.cons huv Walk.nil)).IsPath := by
    rw [Walk.isPath_def]
    simp [hru.ne, huv.ne, hrv.ne]
  have hp2 : (Walk.cons hrv Walk.nil).IsPath := by
    rw [Walk.isPath_def]
    simp [hrv.ne]
  have hlen := congrArg (fun p : T.Path r v ↦ p.val.length)
    ((hA.subsingleton_path r v).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
  simp at hlen

private lemma not_adj_layer_two_of_isAcyclic {W : Type*} {T : SimpleGraph W} (hA : T.IsAcyclic)
    {r pu pv u v : W} (hrpu : T.Adj r pu) (hpuu : T.Adj pu u)
    (hrpv : T.Adj r pv) (hpvv : T.Adj pv v) (hru : r ≠ u) (hrv : r ≠ v)
    (hnrv : ¬ T.Adj r v) : ¬ T.Adj u v := by
  intro huv
  by_cases hp : pu = pv
  · subst hp
    exact not_adj_of_adj_of_adj_of_isAcyclic hA hpuu hpvv huv
  · have hpuv : pu ≠ v := fun h ↦ hnrv (h ▸ hrpu)
    have hp1 : (Walk.cons hrpu (Walk.cons hpuu (Walk.cons huv Walk.nil))).IsPath := by
      rw [Walk.isPath_def]
      simp [hrpu.ne, hru, hrv, hpuu.ne, hpuv, huv.ne]
    have hp2 : (Walk.cons hrpv (Walk.cons hpvv Walk.nil)).IsPath := by
      rw [Walk.isPath_def]
      simp [hrpv.ne, hrv, hpvv.ne]
    have hlen := congrArg (fun p : T.Path r v ↦ p.val.length)
      ((hA.subsingleton_path r v).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
    simp at hlen

/-- **Universal radius-two tree embedding.** Every finite tree `T` on `W` of radius at most `2`
embeds as an induced subgraph of `radiusTwoTree (Nat.card W) (Nat.card W)`. -/
theorem isIndContained_radiusTwoTree_of_isTree_of_radius_le_two {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (hr : T.radius ≤ 2) :
    T ⊴ radiusTwoTree (Nat.card W) (Nat.card W) := by
  classical
  have : Nonempty W := hT.connected.nonempty
  obtain ⟨r, hr_eq⟩ := T.exists_eccent_eq_radius
  have hdist : ∀ v : W, T.edist r v ≤ 2 :=
    fun v ↦ T.edist_le_eccent.trans (hr_eq.trans_le hr)
  have hlayer2 : ∀ {v : W}, v ≠ r → ¬ T.Adj r v → T.edist r v = 2 := fun {v} hne hnadj ↦
    le_antisymm (hdist v) (two_le_edist_of_ne_of_not_adj hne.symm hnadj)
  let parent : ∀ v : W, v ≠ r → ¬ T.Adj r v → W :=
    fun v hne hnadj ↦ ((edist_eq_two_iff.mp (hlayer2 hne hnadj)).2.2).choose
  have hparent_spec : ∀ (v : W) (hne : v ≠ r) (hnadj : ¬ T.Adj r v),
      T.Adj r (parent v hne hnadj) ∧ T.Adj (parent v hne hnadj) v := by
    intro v hne hnadj
    have hmem := ((edist_eq_two_iff.mp (hlayer2 hne hnadj)).2.2).choose_spec
    exact ⟨hmem.1, hmem.2.symm⟩
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let f : W → Option (Fin (Nat.card W) × Option (Fin (Nat.card W))) := fun v ↦
    if hv : v = r then none
    else if hadj : T.Adj r v then some (e v, none)
    else some (e (parent v hv hadj), some (e v))
  have hf_inj : Function.Injective f := by
    intro u v heq
    by_cases hu : u = r <;> by_cases hv : v = r
    · exact hu.trans hv.symm
    · by_cases hrv : T.Adj r v <;> simp [f, hu, hv, hrv] at heq
    · by_cases hru : T.Adj r u <;> simp [f, hu, hv, hru] at heq
    · by_cases hru : T.Adj r u <;> by_cases hrv : T.Adj r v
      · simp only [f, hu, hv, hru, hrv, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
          and_true] at heq
        exact e.injective heq
      · simp [f, hu, hv, hru, hrv] at heq
      · simp [f, hu, hv, hru, hrv] at heq
      · simp only [f, hu, hv, hru, hrv, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at heq
        exact e.injective heq.2
  refine ⟨⟨⟨f, hf_inj⟩, fun {u v} ↦ ?_⟩⟩
  change (radiusTwoTree (Nat.card W) (Nat.card W)).Adj (f u) (f v) ↔ T.Adj u v
  by_cases hu : u = r <;> by_cases hv : v = r
  · rw [hu, hv]; simp [f, radiusTwoTree]
  · rw [hu]
    by_cases hrv : T.Adj r v <;> simp [f, hv, hrv]
  · rw [hv]
    by_cases hru : T.Adj r u <;> simp [f, hu, hru, adj_comm]
  · by_cases hru : T.Adj r u <;> by_cases hrv : T.Adj r v
    · simp only [f, hu, hv, hru, hrv, ↓reduceDIte, radiusTwoTree_adj_some_iff, starForest_adj,
        SimpleGraph.irrefl, and_false, false_iff]
      exact not_adj_of_adj_of_adj_of_isAcyclic hT.isAcyclic hru hrv
    · simp only [f, hu, hv, hru, hrv, ↓reduceDIte, radiusTwoTree_adj_some_iff, starForest_adj,
        optionStarGraph_adj_none_some, and_true, e.injective.eq_iff]
      have hp := hparent_spec v hv hrv
      refine ⟨fun h ↦ h ▸ hp.2, fun huv ↦ ?_⟩
      exact eq_of_adj_of_adj_of_isAcyclic hT.isAcyclic hru huv hp.1 hp.2 (Ne.symm hv)
    · simp only [f, hu, hv, hru, hrv, ↓reduceDIte, radiusTwoTree_adj_some_iff, starForest_adj,
        optionStarGraph_adj_some_none, and_true, e.injective.eq_iff]
      have hp := hparent_spec u hu hru
      refine ⟨fun h ↦ h ▸ hp.2.symm, fun huv ↦ ?_⟩
      exact eq_of_adj_of_adj_of_isAcyclic hT.isAcyclic hp.1 hp.2 hrv huv.symm (Ne.symm hu)
    · simp only [f, hu, hv, hru, hrv, ↓reduceDIte, radiusTwoTree_adj_some_iff, starForest_adj,
        not_optionStarGraph_adj_some_some, and_false, false_iff]
      have hpu := hparent_spec u hu hru
      have hpv := hparent_spec v hv hrv
      exact not_adj_layer_two_of_isAcyclic hT.isAcyclic hpu.1 hpu.2 hpv.1 hpv.2
        (Ne.symm hu) (Ne.symm hv) hrv

end StarsAndRadiusTwoTrees

/-! ### 4. Unconditional $\chi$-Boundedness of Stars and Star Forests -/

section UnconditionalStarForests

/-- Explicit $\chi$-binding function for the star $K_{1, k}$. -/
def optionStarGraphChiBound (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | ω + 1 => (k - 1) * optionStarGraphChiBound k ω + 1

@[simp] lemma optionStarGraphChiBound_zero (k : ℕ) : optionStarGraphChiBound k 0 = 0 := rfl

lemma optionStarGraphChiBound_succ (k ω : ℕ) :
    optionStarGraphChiBound k (ω + 1) = (k - 1) * optionStarGraphChiBound k ω + 1 := rfl

/-- The $\chi$-binding function `optionStarGraphChiBound k` is monotone in the clique bound. -/
lemma optionStarGraphChiBound_mono (k : ℕ) : Monotone (optionStarGraphChiBound k) := by
  refine monotone_nat_of_le_succ fun ω ↦ ?_
  induction ω with
  | zero => exact Nat.zero_le _
  | succ ω ih =>
    simp only [optionStarGraphChiBound_succ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (k - 1) ih) 1

/-- Every finite $K_{1, k}$-free and $K_{\omega + 1}$-free graph is
`optionStarGraphChiBound k ω`-colorable. -/
theorem colorable_of_optionStarGraph_free_of_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} {k ω : ℕ}
    (hS : G.IsInducedSubgraphFree (optionStarGraph k)) (hC : G.CliqueFree (ω + 1)) :
    G.Colorable (optionStarGraphChiBound k ω) := by
  induction ω generalizing V with
  | zero =>
    have : IsEmpty V := cliqueFree_one.mp hC
    exact Colorable.of_isEmpty 0
  | succ ω ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : IsEmpty V := ⟨fun v ↦ hS ⟨⟨⟨fun _ ↦ v, fun a b _ ↦ by
        rcases a with _ | a
        · rcases b with _ | b
          · rfl
          · exact b.elim0
        · exact a.elim0⟩, fun {a b} ↦ by
          rcases a with _ | a
          · rcases b with _ | b
            · simp [optionStarGraph]
            · exact b.elim0
          · exact a.elim0⟩⟩⟩
      exact Colorable.of_isEmpty _
    · apply colorable_of_forall_natCard_neighborSet_lt
      intro v
      classical
      have : Fintype (G.neighborSet v) := Fintype.ofFinite _
      let c := optionStarGraphChiBound k ω
      obtain ⟨col⟩ : (G.induce (G.neighborSet v)).Colorable c :=
        ih (hS.induce (G.neighborSet v)) (hC.induce_neighborSet v)
      have hfiber_lt : ∀ i : Fin c, (Finset.univ.filter fun u : G.neighborSet v ↦ col u = i).card ≤
          k - 1 := by
        intro i
        by_contra hgt
        have hle : k ≤ (Finset.univ.filter fun u : G.neighborSet v ↦ col u = i).card := by omega
        let S : Finset (G.neighborSet v) := Finset.univ.filter fun u ↦ col u = i
        obtain ⟨g⟩ : Nonempty (Fin k ↪ S) := Function.Embedding.nonempty_of_card_le <| by
          rw [Fintype.card_fin, Fintype.card_coe]; exact hle
        let φ : Option (Fin k) → V
          | none => v
          | some j => (g j).val.val
        have hφ_inj : Function.Injective φ := by
          rintro (_ | j₁) (_ | j₂) h
          · rfl
          · dsimp [φ] at h
            have hv : G.Adj v (g j₂).val.val := (g j₂).val.property
            rw [← h] at hv
            exact (G.loopless.irrefl v hv).elim
          · dsimp [φ] at h
            have hv : G.Adj v (g j₁).val.val := (g j₁).val.property
            rw [h] at hv
            exact (G.loopless.irrefl v hv).elim
          · exact congrArg some (g.injective (Subtype.ext (Subtype.ext h)))
        have hφ_rel :
            ∀ {a b : Option (Fin k)}, G.Adj (φ a) (φ b) ↔ (optionStarGraph k).Adj a b := by
          rintro (_ | j₁) (_ | j₂)
          · simp [φ, optionStarGraph]
          · simp only [φ, optionStarGraph_adj_none_some, iff_true]
            exact (g j₂).val.property
          · simp only [φ, optionStarGraph_adj_some_none, iff_true]
            exact ((g j₁).val.property).symm
          · simp only [φ, not_optionStarGraph_adj_some_some, iff_false]
            intro hadj
            have hcol1 : col (g j₁).val = i := (Finset.mem_filter.mp (g j₁).property).2
            have hcol2 : col (g j₂).val = i := (Finset.mem_filter.mp (g j₂).property).2
            exact col.valid hadj (hcol1.trans hcol2.symm)
        exact hS ⟨⟨⟨φ, hφ_inj⟩, hφ_rel⟩⟩
      have hcard : Nat.card (G.neighborSet v) ≤ (k - 1) * c := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
          Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
        calc ∑ i : Fin c, (Finset.univ.filter fun u : G.neighborSet v ↦ col u = i).card
            ≤ ∑ _i : Fin c, (k - 1) := Finset.sum_le_sum fun i _ ↦ hfiber_lt i
          _ = (k - 1) * c := by simp [Nat.mul_comm]
      exact Nat.lt_succ_of_le hcard

/-- Explicit $\chi$-binding function for the star forest $n K_{1, k}$. -/
def starForestChiBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, k, ω => optionStarGraphChiBound k ω
  | _ + 2, _, 0 => 0
  | n + 2, k, ω + 1 =>
      (k + 1) + (k + 1) * starForestChiBound (n + 2) k ω +
        starForestChiBound (n + 1) k (ω + 1) + optionStarGraphChiBound k (ω + 1)

@[simp] lemma starForestChiBound_zero (k ω : ℕ) : starForestChiBound 0 k ω = 0 := by
  rw [starForestChiBound]

@[simp] lemma starForestChiBound_one (k ω : ℕ) :
    starForestChiBound 1 k ω = optionStarGraphChiBound k ω := by
  rw [starForestChiBound]

@[simp] lemma starForestChiBound_add_two_zero (n k : ℕ) :
    starForestChiBound (n + 2) k 0 = 0 := by
  rw [starForestChiBound]

lemma starForestChiBound_add_two_succ (n k ω : ℕ) :
    starForestChiBound (n + 2) k (ω + 1) =
      (k + 1) + (k + 1) * starForestChiBound (n + 2) k ω +
        starForestChiBound (n + 1) k (ω + 1) + optionStarGraphChiBound k (ω + 1) := by
  rw [starForestChiBound]

/-- The $\chi$-binding function `starForestChiBound n k` is monotone in the clique bound. -/
lemma starForestChiBound_mono (n k : ℕ) : Monotone (starForestChiBound n k) := by
  induction n with
  | zero =>
    intro a b _
    simp
  | succ m ih =>
    cases m with
    | zero =>
      intro a b hab
      simp only [Nat.zero_add, starForestChiBound_one]
      exact optionStarGraphChiBound_mono k hab
    | succ n =>
      refine monotone_nat_of_le_succ fun ω ↦ ?_
      induction ω with
      | zero =>
        rw [show n + 1 + 1 = n + 2 from rfl, starForestChiBound_add_two_zero]
        exact Nat.zero_le _
      | succ ω ihω =>
        rw [show n + 1 + 1 = n + 2 from rfl] at ihω ⊢
        rw [starForestChiBound_add_two_succ, starForestChiBound_add_two_succ]
        have h1 := Nat.mul_le_mul_left (k + 1) ihω
        have h2 := ih (Nat.le_add_right (ω + 1) 1)
        have h3 := optionStarGraphChiBound_mono k (Nat.le_add_right (ω + 1) 1)
        omega

/-- Every finite $n K_{1, k}$-free and $K_{\omega + 1}$-free graph is
`starForestChiBound n k ω`-colorable. -/
theorem colorable_of_starForest_free_of_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} {n k ω : ℕ}
    (hS : G.IsInducedSubgraphFree (starForest n k)) (hC : G.CliqueFree (ω + 1)) :
    G.Colorable (starForestChiBound n k ω) := by
  induction n generalizing V ω with
  | zero =>
    exfalso
    exact hS ⟨⟨⟨fun u ↦ u.1.elim0, fun u ↦ u.1.elim0⟩, fun {u} ↦ u.1.elim0⟩⟩
  | succ m ih_n =>
    cases m with
    | zero =>
      rw [Nat.zero_add, starForestChiBound_one]
      have hS' : G.IsInducedSubgraphFree (optionStarGraph k) :=
        ((starForestOneIsoOptionStarGraph k).isInducedSubgraphFree_iff_right G).mp hS
      exact colorable_of_optionStarGraph_free_of_cliqueFree hS' hC
    | succ n =>
      induction ω generalizing V G with
      | zero =>
        rw [show n + 1 + 1 = n + 2 from rfl, starForestChiBound_add_two_zero]
        have : IsEmpty V := cliqueFree_one.mp hC
        exact Colorable.of_isEmpty 0
      | succ ω ih_ω =>
        rw [show n + 1 + 1 = n + 2 from rfl, starForestChiBound_add_two_succ]
        by_cases hstar : G.IsInducedSubgraphFree (optionStarGraph k)
        · exact (colorable_of_optionStarGraph_free_of_cliqueFree hstar hC).mono
            (Nat.le_add_left _ _)
        · classical
          have : Fintype V := Fintype.ofFinite V
          rw [isInducedSubgraphFree_def, IsIndContained, not_not] at hstar
          obtain ⟨φ⟩ := hstar
          let A : Finset V := Finset.univ.image φ
          have hA_card : A.card = k + 1 := by
            rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ,
              Fintype.card_option, Fintype.card_fin]
          let S₁ : Set V := (A : Set V)
          let S₂ : Set V := ⋃ v ∈ A, G.neighborSet v
          let S₃ : Set V := {w : V | w ∉ A ∧ ∀ v ∈ A, ¬ G.Adj v w}
          have hcol₁ : (G.induce S₁).Colorable (k + 1) :=
            colorable_induce_of_natCard_le (by simpa [S₁] using hA_card.le)
          have hcol₂ : (G.induce S₂).Colorable ((k + 1) * starForestChiBound (n + 2) k ω) := by
            have hbi := colorable_induce_of_subset_biUnion (s := S₂) (A := A)
              (t := fun v ↦ G.neighborSet v) (c := fun _ ↦ starForestChiBound (n + 2) k ω)
              Set.Subset.rfl fun v _ ↦
                ih_ω (hC.induce_neighborSet v) (hS.induce (G.neighborSet v))
            simpa [Finset.sum_const, hA_card] using hbi
          have hS₃_free : (G.induce S₃).IsInducedSubgraphFree (starForest (n + 1) k) := by
            intro ⟨ψ⟩
            let Φ : Fin (n + 2) × Option (Fin k) → V := fun p ↦
              Fin.lastCases (φ p.2) (fun i ↦ (ψ (i, p.2)).val) p.1
            have hΦ_last : ∀ x, Φ (Fin.last (n + 1), x) = φ x := fun x ↦ by
              simp [Φ]
            have hΦ_cast : ∀ (i : Fin (n + 1)) x, Φ (i.castSucc, x) = (ψ (i, x)).val := fun i x ↦ by
              simp [Φ]
            have hΦ_inj : Function.Injective Φ := by
              rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
              refine Fin.lastCases (motive := fun i₁ ↦ ∀ i₂, Φ (i₁, x₁) = Φ (i₂, x₂) →
                (i₁, x₁) = (i₂, x₂)) ?_ (fun i₁' ↦ ?_) i₁ i₂ heq
              · refine Fin.lastCases (fun h ↦ ?_) (fun i₂' h ↦ ?_)
                · rw [hΦ_last, hΦ_last] at h
                  exact Prod.ext rfl (φ.injective h)
                · rw [hΦ_last, hΦ_cast] at h
                  have hmem : φ x₁ ∈ A := Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, rfl⟩
                  exact ((ψ (i₂', x₂)).property.1 (h ▸ hmem)).elim
              · refine Fin.lastCases (fun h ↦ ?_) (fun i₂' h ↦ ?_)
                · rw [hΦ_cast, hΦ_last] at h
                  have hmem : φ x₂ ∈ A := Finset.mem_image.mpr ⟨x₂, Finset.mem_univ _, rfl⟩
                  exact ((ψ (i₁', x₁)).property.1 (h.symm ▸ hmem)).elim
                · rw [hΦ_cast, hΦ_cast] at h
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ψ.injective (Subtype.ext h))
                  rfl
            have hΦ_rel : ∀ {u v : Fin (n + 2) × Option (Fin k)},
                G.Adj (Φ u) (Φ v) ↔ (starForest (n + 2) k).Adj u v := by
              rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
              refine Fin.lastCases (motive := fun i₁ ↦ ∀ i₂, G.Adj (Φ (i₁, x₁)) (Φ (i₂, x₂)) ↔
                (starForest (n + 2) k).Adj (i₁, x₁) (i₂, x₂)) ?_ (fun i₁' ↦ ?_) i₁ i₂
              · refine Fin.lastCases ?_ fun i₂' ↦ ?_
                · simp [hΦ_last, φ.map_rel_iff]
                · rw [hΦ_last, hΦ_cast]
                  have hmem : φ x₁ ∈ A := Finset.mem_image.mpr ⟨x₁, Finset.mem_univ _, rfl⟩
                  have hna : ¬ G.Adj (φ x₁) (ψ (i₂', x₂)).val := (ψ (i₂', x₂)).property.2 _ hmem
                  simp [hna, (Fin.castSucc_ne_last i₂').symm]
              · refine Fin.lastCases ?_ fun i₂' ↦ ?_
                · rw [hΦ_cast, hΦ_last]
                  have hmem : φ x₂ ∈ A := Finset.mem_image.mpr ⟨x₂, Finset.mem_univ _, rfl⟩
                  have hna : ¬ G.Adj (ψ (i₁', x₁)).val (φ x₂) :=
                    fun h ↦ (ψ (i₁', x₁)).property.2 _ hmem h.symm
                  simp [hna, Fin.castSucc_ne_last i₁']
                · rw [hΦ_cast, hΦ_cast]
                  have hrel : G.Adj (ψ (i₁', x₁)).val (ψ (i₂', x₂)).val ↔
                      (starForest (n + 1) k).Adj (i₁', x₁) (i₂', x₂) := ψ.map_rel_iff
                  simpa [Fin.castSucc_inj] using hrel
            exact hS ⟨⟨⟨Φ, hΦ_inj⟩, hΦ_rel⟩⟩
          have hS₃_cf : (G.induce S₃).CliqueFree (ω + 2) :=
            (G.cliqueFree_induce_iff S₃ (ω + 2)).mpr hC.cliqueFreeOn
          have hcol₃ : (G.induce S₃).Colorable (starForestChiBound (n + 1) k (ω + 1)) :=
            ih_n hS₃_free hS₃_cf
          have hcol₁₂ : (G.induce (S₁ ∪ S₂)).Colorable
              ((k + 1) + (k + 1) * starForestChiBound (n + 2) k ω) :=
            colorable_induce_of_subset_union Set.Subset.rfl hcol₁ hcol₂
          have hcov : ∀ w : V, w ∈ (S₁ ∪ S₂) ∨ w ∈ S₃ := fun w ↦ by
            by_cases hwA : w ∈ A
            · exact Or.inl (Or.inl hwA)
            · by_cases hnbr : ∃ v ∈ A, G.Adj v w
              · obtain ⟨v, hvA, hadj⟩ := hnbr
                exact Or.inl (Or.inr (Set.mem_biUnion hvA hadj))
              · push Not at hnbr
                exact Or.inr ⟨hwA, hnbr⟩
          exact (colorable_of_union_induce hcov hcol₁₂ hcol₃).mono (Nat.le_add_right _ _)

/-- Every star $K_{1, k}$ is $\chi$-bounded with binding function `optionStarGraphChiBound k`. -/
theorem isChiBoundedForWith_optionStarGraph (k : ℕ) :
    (optionStarGraph k).IsChiBoundedForWith (optionStarGraphChiBound k) :=
  IsChiBoundedForWith.of_forall_cliqueFree_colorable fun _ _ _ _ hS hC ↦
    colorable_of_optionStarGraph_free_of_cliqueFree hS hC

/-- Every star $K_{1, k}$ defines a $\chi$-bounded hereditary graph class. -/
theorem isChiBoundedFor_optionStarGraph (k : ℕ) : (optionStarGraph k).IsChiBoundedFor :=
  ⟨optionStarGraphChiBound k, isChiBoundedForWith_optionStarGraph k⟩

/-- Every star forest $n K_{1, k}$ is $\chi$-bounded with binding function
`starForestChiBound n k`. -/
theorem isChiBoundedForWith_starForest (n k : ℕ) :
    (starForest n k).IsChiBoundedForWith (starForestChiBound n k) :=
  IsChiBoundedForWith.of_forall_cliqueFree_colorable fun _ _ _ _ hS hC ↦
    colorable_of_starForest_free_of_cliqueFree hS hC

/-- Every star forest $n K_{1, k}$ unconditionally defines a $\chi$-bounded hereditary graph
class. -/
theorem isChiBoundedFor_starForest (n k : ℕ) : (starForest n k).IsChiBoundedFor :=
  ⟨starForestChiBound n k, isChiBoundedForWith_starForest n k⟩

end UnconditionalStarForests

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness on a nontrivial forbidden graph: excluding $K_2$ forces every graph to be
edgeless, giving `χ(G) ≤ ω(G)` (identity $\chi$-binding function). -/
theorem isChiBoundedForWith_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsChiBoundedForWith id := by
  intro V _ G hG
  have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ by
    let φ : Fin 2 → V := ![u, v]
    have hφ_inj : Function.Injective φ := by
      intro a b h
      fin_cases a <;> fin_cases b
      · rfl
      · exact (hadj.ne h).elim
      · exact (hadj.ne h.symm).elim
      · rfl
    have hφ_rel : ∀ {a b : Fin 2}, G.Adj (φ a) (φ b) ↔ (⊤ : SimpleGraph (Fin 2)).Adj a b := by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [φ, hadj, hadj.symm]
    exact hG ⟨⟨⟨φ, hφ_inj⟩, hφ_rel⟩⟩
  subst hbot
  cases isEmpty_or_nonempty V
  · simp
  · rw [chromaticNumber_bot, id_eq, cliqueNum_bot, Nat.cast_one]

/-- Non-tautology witness: $K_3$-free graphs are not bounded by the constant-zero function
(witnessed by the nontrivial $K_3$-free graph $K_2$ with $\chi(K_2) = 2$). -/
theorem not_isChiBoundedForWith_top_fin_three_zero :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsChiBoundedForWith (fun _ ↦ 0) := by
  intro h
  have hfree : (⊤ : SimpleGraph (Fin 2)).IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 3)) := by
    rintro ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp at hle
  have hbound := h (Fin 2) (⊤ : SimpleGraph (Fin 2)) hfree
  rw [chromaticNumber_top] at hbound
  simp at hbound

/-- Nontrivial witness for universal radius-two trees: $T_{2, 1}$ is a tree of radius `2`. -/
theorem radiusTwoTree_two_one_witness :
    (radiusTwoTree 2 1).IsTree ∧ (radiusTwoTree 2 1).radius = 2 :=
  ⟨isTree_radiusTwoTree 2 1, radius_radiusTwoTree_eq_two le_rfl le_rfl⟩

end Witnesses

end SimpleGraph
