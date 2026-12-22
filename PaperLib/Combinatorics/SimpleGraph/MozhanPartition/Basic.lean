module

public import PaperLib.Combinatorics.SimpleGraph.BorodinKostochka
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Mozhan Partitions and the Cranston–Rabern Conjecture: Core Definitions and Existence

Core definitions, existence results, and minimum-degree bounds for the Cranston–Rabern equivalent
form of the Borodin–Kostochka conjecture (`SimpleGraph.CranstonRabernConjecture`) and Mozhan
partitions (`SimpleGraph.MozhanPartition`):

1. **Cranston–Rabern conjecture (`SimpleGraph.k3JoinE6`, `SimpleGraph.CranstonRabernConjecture`)**:
   definition of $K_3 \lor E_6$, isomorphism invariance, reduction to $9$-vertex-critical graphs
   with $\chi = \Delta = 9$, and implication from `SimpleGraph.BorodinKostochkaConjecture`.
2. **Mozhan partitions (`SimpleGraph.MozhanPartition`)**: `(t₁, ..., tₚ)`-partitions `(v, X₁, ...,
   Xₚ)`, active components `Xᵢ^*` (`partCompSet` / `partComp`), part degrees (`partDegree`),
   internal edge weight (`edgeWeight`), optimal and proper partitions (`IsOptimal`, `IsProper`),
   and high/low vertices (`IsHighVertex`, `IsLowVertex`).
3. **Existence and vertex-critical minimum degree**: $\delta(G) \ge k - 1$ for every
   $k$-vertex-critical graph (`IsVertexCritical.chromaticNumber_sub_one_le_degree`) and existence of
   optimal $t$-partitions whenever $1 + \sum_i t_i = k$ with $t_i \ge 1$
   (`exists_mozhanPartition`, `exists_optimal_mozhanPartition`).

## Main declarations

- `SimpleGraph.k3JoinE6`, `SimpleGraph.HasCranstonRabernProperty`,
  `SimpleGraph.CranstonRabernConjecture`,
  `SimpleGraph.cranstonRabernConjecture_iff_forall_fintype`,
  `SimpleGraph.cranstonRabernConjecture_iff_forall_isVertexCritical`,
  `SimpleGraph.cranstonRabernConjecture_of_borodinKostochka`.
- `SimpleGraph.MozhanPartition`, `SimpleGraph.MozhanPartition.partCompSet`,
  `SimpleGraph.MozhanPartition.partComp`, `SimpleGraph.partDegree`,
  `SimpleGraph.MozhanPartition.edgeWeight`, `SimpleGraph.MozhanPartition.IsOptimal`,
  `SimpleGraph.IsHighVertex`, `SimpleGraph.IsLowVertex`, `SimpleGraph.MozhanPartition.IsProper`.
- `SimpleGraph.IsVertexCritical.chromaticNumber_sub_one_le_degree`,
  `SimpleGraph.exists_mozhanPartition`, `SimpleGraph.exists_optimal_mozhanPartition`.

## References

* Rachel Galindo, Jessica McDonald, *On graphs with chromatic number and maximum degree both
  equal to nine*, arXiv:2408.12693 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. The Cranston–Rabern Conjecture -/

section CranstonRabern

universe u

/-- The complete join $K_3 \lor E_6$ on `Fin 3 ⊕ Fin 6`, formed by joining a triangle `K₃` to an
edgeless graph `E₆` on six vertices. -/
def k3JoinE6 : SimpleGraph (Fin 3 ⊕ Fin 6) :=
  (⊤ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 6))

/-- Definitional expansion of `SimpleGraph.k3JoinE6`. -/
theorem k3JoinE6_def :
    k3JoinE6 = (⊤ : SimpleGraph (Fin 3)).join (⊥ : SimpleGraph (Fin 6)) := rfl

@[simp, grind =]
theorem k3JoinE6_adj_inl {a b : Fin 3} :
    k3JoinE6.Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp]
theorem not_k3JoinE6_adj_inr {a b : Fin 6} :
    ¬ k3JoinE6.Adj (.inr a) (.inr b) := not_false

@[simp]
theorem k3JoinE6_adj_inl_inr (a : Fin 3) (b : Fin 6) :
    k3JoinE6.Adj (.inl a) (.inr b) := trivial

@[simp]
theorem k3JoinE6_adj_inr_inl (b : Fin 6) (a : Fin 3) :
    k3JoinE6.Adj (.inr b) (.inl a) := trivial

/-- Decidable adjacency instance for `SimpleGraph.k3JoinE6`. -/
instance instDecidableRelK3JoinE6 : DecidableRel k3JoinE6.Adj :=
  instDecidableRelJoinAdj (⊤ : SimpleGraph (Fin 3)) (⊥ : SimpleGraph (Fin 6))

private theorem copy_k3JoinE6_of_isNClique_nine {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsNClique 9 S) : k3JoinE6 ⊑ G := by
  classical
  have hcard : Fintype.card (Fin 3 ⊕ Fin 6) = Fintype.card S := by
    simp [hS.card_eq]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨⟨⟨fun x ↦ (e x).val, fun {x y} hxy ↦ ?_⟩,
    Subtype.val_injective.comp e.injective⟩⟩
  exact hS.isClique (e x).property (e y).property
    (Subtype.val_injective.ne (e.injective.ne (k3JoinE6.ne_of_adj hxy)))

/-- A finite simple graph `G` has the **Cranston–Rabern property** if `G.chromaticNumber = 9` and
`G.maxDegree = 9` imply that `G` contains a copy of `k3JoinE6`. -/
def HasCranstonRabernProperty {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  G.chromaticNumber = 9 → G.maxDegree = 9 → k3JoinE6 ⊑ G

/-- Definitional expansion of `SimpleGraph.HasCranstonRabernProperty`. -/
lemma hasCranstonRabernProperty_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.HasCranstonRabernProperty =
      (G.chromaticNumber = 9 → G.maxDegree = 9 → k3JoinE6 ⊑ G) := rfl

/-- Logical characterization of `SimpleGraph.HasCranstonRabernProperty`. -/
@[grind =]
theorem hasCranstonRabernProperty_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.HasCranstonRabernProperty ↔
      (G.chromaticNumber = 9 → G.maxDegree = 9 → k3JoinE6 ⊑ G) := Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.HasCranstonRabernProperty`. -/
theorem Iso.hasCranstonRabernProperty_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.HasCranstonRabernProperty ↔ H.HasCranstonRabernProperty := by
  have hχ : G.chromaticNumber = H.chromaticNumber := chromaticNumber_congr e
  have hΔ : G.maxDegree = H.maxDegree := e.maxDegree_eq
  have hcopy : (k3JoinE6 ⊑ G) ↔ (k3JoinE6 ⊑ H) :=
    ⟨fun ⟨f⟩ ↦ ⟨e.toCopy.comp f⟩, fun ⟨f⟩ ↦ ⟨e.symm.toCopy.comp f⟩⟩
  simp only [HasCranstonRabernProperty, hχ, hΔ, hcopy]

/-- **Cranston–Rabern Conjecture (2015)** (open): every finite simple graph with chromatic number
`9` and maximum degree `9` contains `K₃ ∨ E₆` (`SimpleGraph.k3JoinE6`) as a subgraph. -/
def CranstonRabernConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.HasCranstonRabernProperty

/-- Definitional expansion of `SimpleGraph.CranstonRabernConjecture`. -/
lemma cranstonRabernConjecture_def :
    CranstonRabernConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.HasCranstonRabernProperty := rfl

private def isoMapEquivCR {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding :=
  ⟨e, fun {a b} ↦
    ⟨fun ⟨_, _, _, hadj, ha, hb⟩ ↦ by rw [← e.injective ha, ← e.injective hb]; exact hadj,
      fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩⟩⟩

/-- `SimpleGraph.CranstonRabernConjecture` holds if and only if every finite simple graph on an
arbitrary `[Fintype V]` carrier satisfies `SimpleGraph.HasCranstonRabernProperty`. -/
theorem cranstonRabernConjecture_iff_forall_fintype :
    CranstonRabernConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.HasCranstonRabernProperty :=
  ⟨fun h V _ G _ ↦ by
      classical
      exact ((isoMapEquivCR G (Fintype.equivFin V)).hasCranstonRabernProperty_iff).mpr
        (h (Fintype.card V) _),
    fun h n G _ ↦ by
      classical
      exact ((isoMapEquivCR G (Equiv.ulift.{u}.symm)).hasCranstonRabernProperty_iff).mpr (h _)⟩

private lemma exists_induce_isVertexCritical_cr {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, (G.induce (S : Set V)).chromaticNumber = G.chromaticNumber ∧
      (G.induce (S : Set V)).IsVertexCritical G.chromaticNumber.toNat := by
  classical
  have := Fintype.ofFinite V
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card V, G.colorable_of_fintype⟩
  have hP : ∃ n : ℕ, ∃ S : Finset V, #S = n ∧
      (G.induce (S : Set V)).chromaticNumber = G.chromaticNumber :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by
      rw [Finset.coe_univ]; exact chromaticNumber_congr ⟨Equiv.Set.univ V, Iff.rfl⟩⟩
  obtain ⟨S, hScard, hSch⟩ := Nat.find_spec hP
  refine ⟨S, hSch, hSch.trans (ENat.natCast_toNat hne_top).symm, fun v ↦ ?_⟩
  have iso : (G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V)) ≃g
      G.induce ((S.erase v.val : Finset V) : Set V) :=
    ⟨⟨fun x ↦ ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h ↦ x.property
        (Subtype.ext h), x.val.property⟩⟩,
      fun y ↦ ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩, fun h ↦
        (Finset.mem_erase.mp y.property).1
            (congrArg Subtype.val h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  rw [chromaticNumber_congr iso, ENat.natCast_toNat hne_top]
  refine lt_of_le_of_ne (chromaticNumber_mono_of_hom (Embedding.induce _).toHom) fun heq ↦ ?_
  have hlt : #(S.erase v.val) < Nat.find hP := by
    rw [Finset.card_erase_of_mem v.property, hScard]; have :=
        Finset.card_pos.mpr ⟨v.val, v.property⟩; omega
  exact Nat.find_min hP hlt ⟨S.erase v.val, rfl, heq⟩

private lemma maxDegree_induce_le_cr {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun v ↦
    (Finset.card_le_card_of_injOn Subtype.val
      (fun w hw ↦ Finset.mem_coe.mpr
        ((mem_neighborFinset G v.val w.val).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
      (fun _ _ _ _ h ↦ Subtype.ext h)).trans (G.degree_le_maxDegree v.val)

/-- `SimpleGraph.CranstonRabernConjecture` holds if and only if every finite `9`-vertex-critical
graph with maximum degree `9` contains `SimpleGraph.k3JoinE6` as a subgraph. -/
theorem cranstonRabernConjecture_iff_forall_isVertexCritical :
    CranstonRabernConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsVertexCritical 9 → G.maxDegree = 9 → k3JoinE6 ⊑ G := by
  rw [cranstonRabernConjecture_iff_forall_fintype.{u}]
  refine ⟨fun h V _ G _ hcrit hΔ ↦ h G hcrit.chromaticNumber_eq hΔ, ?_⟩
  intro h9 V _ G _ hχ hΔ
  classical
  obtain ⟨S, hSch, hScrit⟩ := exists_induce_isVertexCritical_cr G
  let H := G.induce (S : Set V)
  have hHχ : H.chromaticNumber = 9 := hSch.trans hχ
  have hHcrit : H.IsVertexCritical 9 := by simpa [hχ] using hScrit
  have hHΔle : H.maxDegree ≤ 9 := maxDegree_induce_le_cr.trans hΔ.le
  have hcopyH : k3JoinE6 ⊑ H := by
    by_cases hHΔ9 : H.maxDegree = 9
    · exact h9 H hHcrit hHΔ9
    · have hHΔ3 : 3 ≤ H.maxDegree := by
        by_contra hlt3; push Not at hlt3
        have hgr := H.chromaticNumber_le_degeneracy_add_one.trans
          (Nat.cast_le.mpr (Nat.add_le_add_right H.degeneracy_le_maxDegree 1))
        rw [hHχ] at hgr
        have : 9 ≤ H.maxDegree + 1 := by exact_mod_cast hgr
        omega
      have hbr := chromaticNumber_le_max_cliqueNum_maxDegree hHΔ3
      rw [hHχ] at hbr
      have hmax : 9 ≤ max H.cliqueNum H.maxDegree := by exact_mod_cast hbr
      have hω9 : 9 ≤ H.cliqueNum := by omega
      obtain ⟨Q, hQ⟩ := H.exists_isNClique_cliqueNum
      obtain ⟨Q', hQ'Q, hQ'card⟩ := Finset.exists_subset_card_eq (hQ.card_eq.symm ▸ hω9)
      exact copy_k3JoinE6_of_isNClique_nine ⟨hQ.isClique.subset
          (Finset.coe_subset.mpr hQ'Q), hQ'card⟩
  exact hcopyH.trans ⟨(Embedding.induce (S : Set V)).toCopy⟩

/-- The Borodin–Kostochka conjecture implies the Cranston–Rabern conjecture. -/
theorem cranstonRabernConjecture_of_borodinKostochka :
    BorodinKostochkaConjecture → CranstonRabernConjecture := by
  rw [borodinKostochkaConjecture_iff_forall_fintype.{0},
    cranstonRabernConjecture_iff_forall_fintype.{0}]
  intro hBK V _ G _ hχ hΔ
  have hbound := hBK G (by omega : 9 ≤ G.maxDegree)
  rw [hχ, hΔ] at hbound
  have hmax : 9 ≤ max (9 - 1) G.cliqueNum := by exact_mod_cast hbound
  have hω : 9 ≤ G.cliqueNum := by omega
  obtain ⟨Q, hQ⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨Q', hQ'Q, hQ'card⟩ := Finset.exists_subset_card_eq (hQ.card_eq.symm ▸ hω)
  exact copy_k3JoinE6_of_isNClique_nine ⟨hQ.isClique.subset (Finset.coe_subset.mpr hQ'Q), hQ'card⟩

end CranstonRabern

/-! ### 2. Mozhan Partitions, Active Components, Degrees, Weights, and High/Low Vertices -/

section MozhanDefs

variable {V : Type*} {G : SimpleGraph V} {p : ℕ} {t : Fin p → ℕ}

/-- A **Mozhan `t`-partition** of a simple graph `G` consists of a special vertex `special` and a
partition `part : Fin p → Set V` of `{special}ᶜ` such that each induced subgraph `G[part i]` has
chromatic number `t i`. -/
@[ext]
structure MozhanPartition (G : SimpleGraph V) {p : ℕ} (t : Fin p → ℕ) where
  /-- The special vertex outside all parts `part i`. -/
  special : V
  /-- The `p` pairwise disjoint vertex parts partitioning `{special}ᶜ`. -/
  part : Fin p → Set V
  /-- The special vertex does not belong to any part `part i`. -/
  special_notMem : ∀ i, special ∉ part i
  /-- Distinct parts `part i` and `part j` are disjoint. -/
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (part i) (part j)
  /-- The parts `part i` cover every vertex other than `special`. -/
  iUnion_eq : (⋃ i, part i) = {special}ᶜ
  /-- Each induced subgraph `G.induce (part i)` has chromatic number `t i`. -/
  chromaticNumber_part : ∀ i, (G.induce (part i)).chromaticNumber = t i

namespace MozhanPartition

/-- Every vertex in `P.part i` is distinct from `P.special`. -/
theorem ne_special_of_mem_part (P : G.MozhanPartition t) {i : Fin p} {u : V}
    (hu : u ∈ P.part i) : u ≠ P.special :=
  fun h ↦ P.special_notMem i (h ▸ hu)

/-- A vertex belongs to some part `P.part i` if and only if it is not `P.special`. -/
theorem mem_part_iff_ne (P : G.MozhanPartition t) {u : V} :
    (∃ i, u ∈ P.part i) ↔ u ≠ P.special := by
  rw [← Set.mem_iUnion, P.iUnion_eq, Set.mem_compl_iff, Set.mem_singleton_iff]

/-- Every vertex distinct from `P.special` belongs to a unique part `P.part i`. -/
theorem exists_unique_part_of_ne (P : G.MozhanPartition t) {u : V} (hu : u ≠ P.special) :
    ∃! i, u ∈ P.part i := by
  obtain ⟨i, hi⟩ := P.mem_part_iff_ne.mpr hu
  exact ⟨i, hi, fun j hj ↦ by
    by_contra hij
    exact Set.disjoint_left.mp (P.pairwise_disjoint (Ne.symm hij)) hi hj⟩

/-- Two vertices in distinct parts `P.part i` and `P.part j` (`i ≠ j`) are distinct. -/
theorem ne_of_mem_part_of_mem_part (P : G.MozhanPartition t) {i j : Fin p} (hij : i ≠ j)
    {u v : V} (hu : u ∈ P.part i) (hv : v ∈ P.part j) : u ≠ v :=
  fun h ↦ Set.disjoint_left.mp (P.pairwise_disjoint hij) hu (h ▸ hv)

/-- The vertex subset of `Xᵢ^*`, i.e., the connected component of `P.special` in
`G.induce (insert P.special (P.part i))`. -/
def partCompSet (P : G.MozhanPartition t) (i : Fin p) : Set V :=
  Subtype.val ''
    ((G.induce (insert P.special (P.part i))).connectedComponentMk
      ⟨P.special, Set.mem_insert _ _⟩).supp

/-- Definitional expansion of `SimpleGraph.MozhanPartition.partCompSet`. -/
lemma partCompSet_def (P : G.MozhanPartition t) (i : Fin p) :
    P.partCompSet i = Subtype.val ''
      ((G.induce (insert P.special (P.part i))).connectedComponentMk
        ⟨P.special, Set.mem_insert _ _⟩).supp := rfl

/-- The induced subgraph `Xᵢ^* = G[partCompSet P i]`. -/
abbrev partComp (P : G.MozhanPartition t) (i : Fin p) : SimpleGraph (P.partCompSet i) :=
  G.induce (P.partCompSet i)

/-- Membership in `P.partCompSet i` in terms of reachability in `G[insert P.special (P.part i)]`. -/
theorem mem_partCompSet_iff (P : G.MozhanPartition t) (i : Fin p) {u : V} :
    u ∈ P.partCompSet i ↔
      ∃ hu : u ∈ insert P.special (P.part i),
        (G.induce (insert P.special (P.part i))).Reachable
          ⟨P.special, Set.mem_insert _ _⟩ ⟨u, hu⟩ := by
  simp only [partCompSet, Set.mem_image, ConnectedComponent.mem_supp_iff,
    ConnectedComponent.eq]
  constructor
  · rintro ⟨⟨x, hx⟩, hreach, rfl⟩
    exact ⟨hx, hreach.symm⟩
  · rintro ⟨hu, hreach⟩
    exact ⟨⟨u, hu⟩, hreach.symm, rfl⟩

/-- `P.special` always belongs to `P.partCompSet i`. -/
@[simp]
theorem special_mem_partCompSet (P : G.MozhanPartition t) (i : Fin p) :
    P.special ∈ P.partCompSet i :=
  (P.mem_partCompSet_iff i).mpr ⟨Set.mem_insert _ _, Reachable.refl _⟩

/-- Every vertex in `P.partCompSet i` belongs to `insert P.special (P.part i)`. -/
theorem partCompSet_subset_insert (P : G.MozhanPartition t) (i : Fin p) :
    P.partCompSet i ⊆ insert P.special (P.part i) := fun _ hu ↦
  ((P.mem_partCompSet_iff i).mp hu).1

/-- Every vertex in `P.partCompSet i \ {P.special}` belongs to `P.part i`. -/
theorem sdiff_singleton_partCompSet_subset (P : G.MozhanPartition t) (i : Fin p) :
    P.partCompSet i \ {P.special} ⊆ P.part i := by
  rintro u ⟨hu, hne⟩
  exact (Set.mem_insert_iff.mp (P.partCompSet_subset_insert i hu)).resolve_left
    (Set.mem_singleton_iff.not.mp hne)

/-- Any vertex in `P.partCompSet i` other than `P.special` lies in `P.part i`. -/
theorem mem_part_of_mem_partCompSet_ne (P : G.MozhanPartition t) (i : Fin p) {u : V}
    (hu : u ∈ P.partCompSet i) (hne : u ≠ P.special) : u ∈ P.part i :=
  P.sdiff_singleton_partCompSet_subset i ⟨hu, hne⟩

/-- Adjacency in `G` from a vertex of `P.partCompSet i` into `insert P.special (P.part i)` keeps
the neighbor inside `P.partCompSet i`. -/
theorem mem_partCompSet_of_adj (P : G.MozhanPartition t) (i : Fin p) {u w : V}
    (hu : u ∈ P.partCompSet i) (hw : w ∈ insert P.special (P.part i)) (huw : G.Adj u w) :
    w ∈ P.partCompSet i := by
  obtain ⟨hu_ins, hreach⟩ := (P.mem_partCompSet_iff i).mp hu
  exact (P.mem_partCompSet_iff i).mpr
    ⟨hw, hreach.trans (Adj.reachable (show (G.induce (insert P.special (P.part i))).Adj
      ⟨u, hu_ins⟩ ⟨w, hw⟩ from huw))⟩

/-- No vertex of `P.partCompSet i` is adjacent in `G` to any vertex in
`insert P.special (P.part i) \ P.partCompSet i`. -/
theorem not_adj_of_mem_partCompSet_of_notMem (P : G.MozhanPartition t) (i : Fin p) {u w : V}
    (hu : u ∈ P.partCompSet i) (hw : w ∈ insert P.special (P.part i))
    (hw_not : w ∉ P.partCompSet i) : ¬ G.Adj u w :=
  fun hadj ↦ hw_not (P.mem_partCompSet_of_adj i hu hw hadj)

/-- The active component `P.partComp i` is connected. -/
theorem partComp_connected (P : G.MozhanPartition t) (i : Fin p) :
    (P.partComp i).Connected := by
  let U := insert P.special (P.part i)
  let c : (G.induce U).ConnectedComponent :=
    (G.induce U).connectedComponentMk ⟨P.special, Set.mem_insert _ _⟩
  let e : (P.partComp i) ≃g (G.induce U).induce c.supp :=
    { toFun := fun x ↦ ⟨⟨x.val, P.partCompSet_subset_insert i x.property⟩, by
        obtain ⟨hx_ins, hreach⟩ := (P.mem_partCompSet_iff i).mp x.property
        simpa [c, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] using hreach.symm⟩
      invFun := fun y ↦ ⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact e.connected_iff.mpr c.connected_toSimpleGraph

end MozhanPartition

/-- The number of neighbors of `u` in `G` belonging to `S : Set V`, written `d_S(u)`. -/
noncomputable def partDegree (G : SimpleGraph V) (u : V) (S : Set V) : ℕ :=
  (G.neighborSet u ∩ S).ncard

/-- Definitional expansion of `SimpleGraph.partDegree`. -/
lemma partDegree_def (G : SimpleGraph V) (u : V) (S : Set V) :
    G.partDegree u S = (G.neighborSet u ∩ S).ncard := rfl

/-- On finite graphs with decidable adjacency, `G.partDegree u S` equals the cardinality of the
filtered neighbor finset `(G.neighborFinset u).filter (· ∈ S)`. -/
theorem partDegree_eq_card_filter [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (S : Set V) [DecidablePred (· ∈ S)] :
    G.partDegree u S = #((G.neighborFinset u).filter (· ∈ S)) := by
  rw [partDegree_def, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [mem_neighborFinset]

/-- Across a Mozhan partition `P`, the part degrees `G.partDegree P.special (P.part i)` sum to
`(G.neighborSet P.special).ncard`. -/
theorem MozhanPartition.sum_partDegree_eq_ncard [Finite V] {G : SimpleGraph V}
    {p : ℕ} {t : Fin p → ℕ} (P : G.MozhanPartition t) :
    ∑ i : Fin p, G.partDegree P.special (P.part i) = (G.neighborSet P.special).ncard := by
  have := Fintype.ofFinite V
  classical
  have hpart : G.neighborSet P.special = ⋃ i : Fin p, (G.neighborSet P.special ∩ P.part i) := by
    rw [← Set.inter_iUnion, P.iUnion_eq]
    ext w
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨h, h.ne'⟩, fun ⟨h, _⟩ ↦ h⟩
  have hdisj : Pairwise fun i j : Fin p ↦
      Disjoint ((G.neighborSet P.special ∩ P.part i).toFinset)
        ((G.neighborSet P.special ∩ P.part j).toFinset) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Set.mem_toFinset, Set.mem_inter_iff] at hw1 hw2
    exact Set.disjoint_left.mp (P.pairwise_disjoint hij) hw1.2 hw2.2
  have hunion : (G.neighborSet P.special).toFinset =
      (Finset.univ : Finset (Fin p)).biUnion
        fun i ↦ (G.neighborSet P.special ∩ P.part i).toFinset := by
    ext w
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_inter_iff,
      mem_neighborSet]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := P.mem_part_iff_ne.mpr h.ne'
      exact ⟨i, h, hi⟩
    · rintro ⟨_, h, _⟩
      exact h
  have hcard : #(G.neighborSet P.special).toFinset =
      ∑ i : Fin p, #(G.neighborSet P.special ∩ P.part i).toFinset := by
    rw [hunion, Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  have hL : (∑ i : Fin p, G.partDegree P.special (P.part i)) =
      ∑ i : Fin p, #(G.neighborSet P.special ∩ P.part i).toFinset := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := Set.ncard_coe_finset (G.neighborSet P.special ∩ P.part i).toFinset
    simpa [partDegree_def] using h
  have hR : (G.neighborSet P.special).ncard = #(G.neighborSet P.special).toFinset := by
    simpa using Set.ncard_coe_finset (G.neighborSet P.special).toFinset
  omega

/-- Across a Mozhan partition `P`, the part degrees `G.partDegree P.special (P.part i)` sum to
`G.degree P.special`. -/
theorem MozhanPartition.sum_partDegree_eq_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p : ℕ} {t : Fin p → ℕ} (P : G.MozhanPartition t) :
    ∑ i : Fin p, G.partDegree P.special (P.part i) = G.degree P.special := by
  rw [P.sum_partDegree_eq_ncard, ncard_neighborSet]

namespace MozhanPartition

/-- The total internal edge weight `∑ i, |E(G[part i])|` of a Mozhan partition `P`. -/
noncomputable def edgeWeight (P : G.MozhanPartition t) : ℕ :=
  ∑ i : Fin p, (G.induce (P.part i)).edgeSet.ncard

/-- Definitional expansion of `SimpleGraph.MozhanPartition.edgeWeight`. -/
lemma edgeWeight_def (P : G.MozhanPartition t) :
    P.edgeWeight = ∑ i : Fin p, (G.induce (P.part i)).edgeSet.ncard := rfl

/-- A Mozhan `t`-partition `P` is **optimal** if it minimizes `edgeWeight` among all `t`-partitions
of `G`. -/
def IsOptimal (P : G.MozhanPartition t) : Prop :=
  ∀ Q : G.MozhanPartition t, P.edgeWeight ≤ Q.edgeWeight

/-- Definitional expansion of `SimpleGraph.MozhanPartition.IsOptimal`. -/
lemma isOptimal_def (P : G.MozhanPartition t) :
    P.IsOptimal = (∀ Q : G.MozhanPartition t, P.edgeWeight ≤ Q.edgeWeight) := rfl

/-- Logical characterization of `SimpleGraph.MozhanPartition.IsOptimal`. -/
@[grind =]
theorem isOptimal_iff {P : G.MozhanPartition t} :
    P.IsOptimal ↔ ∀ Q : G.MozhanPartition t, P.edgeWeight ≤ Q.edgeWeight := Iff.rfl

end MozhanPartition

/-- A vertex `v` in a graph `G` is **high** if its degree is at least `G.chromaticNumber`. -/
def IsHighVertex (G : SimpleGraph V) (v : V) : Prop :=
  G.chromaticNumber ≤ ((G.neighborSet v).ncard : ℕ∞)

/-- Definitional expansion of `SimpleGraph.IsHighVertex`. -/
lemma isHighVertex_def (G : SimpleGraph V) (v : V) :
    G.IsHighVertex v = (G.chromaticNumber ≤ ((G.neighborSet v).ncard : ℕ∞)) := rfl

/-- Logical characterization of `SimpleGraph.IsHighVertex`. -/
@[grind =]
theorem isHighVertex_iff {G : SimpleGraph V} {v : V} :
    G.IsHighVertex v ↔ G.chromaticNumber ≤ ((G.neighborSet v).ncard : ℕ∞) := Iff.rfl

/-- Decidable characterization of `SimpleGraph.IsHighVertex` in terms of `G.degree v`. -/
@[simp]
theorem isHighVertex_iff_chromaticNumber_le_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} :
    G.IsHighVertex v ↔ G.chromaticNumber ≤ (G.degree v : ℕ∞) := by
  rw [isHighVertex_iff, ncard_neighborSet]

/-- A vertex `v` in a graph `G` is **low** if its degree is strictly less than
`G.chromaticNumber`. -/
def IsLowVertex (G : SimpleGraph V) (v : V) : Prop :=
  ((G.neighborSet v).ncard : ℕ∞) < G.chromaticNumber

/-- Definitional expansion of `SimpleGraph.IsLowVertex`. -/
lemma isLowVertex_def (G : SimpleGraph V) (v : V) :
    G.IsLowVertex v = (((G.neighborSet v).ncard : ℕ∞) < G.chromaticNumber) := rfl

/-- Logical characterization of `SimpleGraph.IsLowVertex`. -/
@[grind =]
theorem isLowVertex_iff {G : SimpleGraph V} {v : V} :
    G.IsLowVertex v ↔ ((G.neighborSet v).ncard : ℕ∞) < G.chromaticNumber := Iff.rfl

/-- Decidable characterization of `SimpleGraph.IsLowVertex` in terms of `G.degree v`. -/
@[simp]
theorem isLowVertex_iff_degree_lt_chromaticNumber [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} :
    G.IsLowVertex v ↔ (G.degree v : ℕ∞) < G.chromaticNumber := by
  rw [isLowVertex_iff, ncard_neighborSet]

/-- A vertex fails to be low if and only if it is high. -/
@[simp]
theorem not_isLowVertex_iff_isHighVertex {G : SimpleGraph V} {v : V} :
    ¬ G.IsLowVertex v ↔ G.IsHighVertex v :=
  not_lt

/-- A vertex fails to be high if and only if it is low. -/
@[simp]
theorem not_isHighVertex_iff_isLowVertex {G : SimpleGraph V} {v : V} :
    ¬ G.IsHighVertex v ↔ G.IsLowVertex v :=
  not_le

/-- A Mozhan `t`-partition `P` is **proper** if it is optimal and its special vertex `P.special`
is low in `G`. -/
def MozhanPartition.IsProper (P : G.MozhanPartition t) : Prop :=
  P.IsOptimal ∧ G.IsLowVertex P.special

/-- Definitional expansion of `SimpleGraph.MozhanPartition.IsProper`. -/
lemma MozhanPartition.isProper_def (P : G.MozhanPartition t) :
    P.IsProper = (P.IsOptimal ∧ G.IsLowVertex P.special) := rfl

/-- Logical characterization of `SimpleGraph.MozhanPartition.IsProper`. -/
@[grind =]
theorem MozhanPartition.isProper_iff {P : G.MozhanPartition t} :
    P.IsProper ↔ P.IsOptimal ∧ G.IsLowVertex P.special := Iff.rfl

theorem MozhanPartition.IsProper.isOptimal {P : G.MozhanPartition t}
    (h : P.IsProper) : P.IsOptimal := h.1

theorem MozhanPartition.IsProper.isLowVertex {P : G.MozhanPartition t}
    (h : P.IsProper) : G.IsLowVertex P.special := h.2

end MozhanDefs

/-! ### 3. Minimum Degree and Existence of Optimal Mozhan Partitions -/

section Existence

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex `u` of a finite `k`-vertex-critical graph satisfies
`k - 1 ≤ (G.neighborSet u).ncard`. -/
theorem IsVertexCritical.chromaticNumber_sub_one_le_ncard_neighborSet [Finite V] {k : ℕ}
    (hG : G.IsVertexCritical k) (u : V) : k - 1 ≤ (G.neighborSet u).ncard := by
  have := Fintype.ofFinite V
  classical
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hG
    obtain ⟨c⟩ := hc u
    by_contra hlt; push Not at hlt
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree] at hlt
    let used : Finset (Fin m) := (G.neighborFinset u).attach.image
      fun w ↦ c ⟨w.val, ((mem_neighborFinset G u w.val).mp w.property).ne'⟩
    have hused : #used < m := by
      calc #used ≤ #(G.neighborFinset u).attach := Finset.card_image_le
        _ = #(G.neighborFinset u) := Finset.card_attach
        _ < m := hlt
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by simpa using hused : #used < #(Finset.univ : Finset (Fin m)))
    refine hnc ⟨Coloring.mk (fun x ↦ if hx : x = u then c₀ else c ⟨x, hx⟩) ?_⟩
    intro a b hab
    by_cases ha : a = u <;> by_cases hb : b = u
    · exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
    · simp only [ha, hb, ↓reduceDIte]
      intro hEq
      apply hc₀
      exact Finset.mem_image.mpr ⟨⟨b, (mem_neighborFinset G u b).mpr (ha ▸ hab)⟩,
        Finset.mem_attach _ _, hEq.symm⟩
    · simp only [ha, hb, ↓reduceDIte]
      intro hEq
      apply hc₀
      exact Finset.mem_image.mpr ⟨⟨a, (mem_neighborFinset G u a).mpr (hb ▸ hab.symm)⟩,
        Finset.mem_attach _ _, hEq⟩
    · simp only [ha, hb, ↓reduceDIte]
      exact c.valid hab

/-- Every vertex `u` of a finite `k`-vertex-critical graph satisfies `k - 1 ≤ G.degree u`. -/
theorem IsVertexCritical.chromaticNumber_sub_one_le_degree [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hG : G.IsVertexCritical k) (u : V) : k - 1 ≤ G.degree u := by
  rw [← ncard_neighborSet]
  exact hG.chromaticNumber_sub_one_le_ncard_neighborSet u

/-- In a finite `k`-vertex-critical graph (`k ≥ 1`), every low vertex has degree `k - 1`. -/
theorem IsVertexCritical.degree_eq_sub_one_of_isLowVertex [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hG : G.IsVertexCritical k) {u : V} (hu : G.IsLowVertex u) :
    G.degree u = k - 1 := by
  have h1 := hG.chromaticNumber_sub_one_le_degree u
  have h2 := isLowVertex_iff_degree_lt_chromaticNumber.mp hu
  rw [hG.chromaticNumber_eq] at h2
  have h3 : G.degree u < k := by exact_mod_cast h2
  omega

/-- In a finite `k`-vertex-critical graph with `G.maxDegree = k`, every high vertex has degree
`k`. -/
theorem IsVertexCritical.degree_eq_of_isHighVertex_of_maxDegree_eq [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} (hG : G.IsVertexCritical k) (hΔ : G.maxDegree = k)
    {u : V} (hu : G.IsHighVertex u) : G.degree u = k := by
  have h1 := isHighVertex_iff_chromaticNumber_le_degree.mp hu
  rw [hG.chromaticNumber_eq] at h1
  have h2 : k ≤ G.degree u := by exact_mod_cast h1
  have h3 := (G.degree_le_maxDegree u).trans hΔ.le
  omega

private def prefixSum {p : ℕ} (t : Fin p → ℕ) (i : Fin p) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), t j

private lemma prefixSum_add_eq_sum_le {p : ℕ} (t : Fin p → ℕ) (i : Fin p) :
    prefixSum t i + t i = ∑ j ∈ Finset.univ.filter (· ≤ i), t j := by
  have hsub : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inr Or.inl,
      fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) le_of_lt⟩
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  rw [prefixSum, hsub, Finset.sum_insert hnot, add_comm]

private lemma prefixSum_add_le_sum {p : ℕ} (t : Fin p → ℕ) (i : Fin p) :
    prefixSum t i + t i ≤ ∑ j : Fin p, t j := by
  rw [prefixSum_add_eq_sum_le]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _

private lemma prefixSum_disjoint {p : ℕ} (t : Fin p → ℕ) {i j : Fin p} (hij : i < j) :
    prefixSum t i + t i ≤ prefixSum t j := by
  rw [prefixSum_add_eq_sum_le, prefixSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun r hr ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, lt_of_le_of_lt (Finset.mem_filter.mp hr).2 hij⟩)
    fun _ _ _ ↦ Nat.zero_le _

private lemma prefixSum_succ {p : ℕ} (t : Fin p → ℕ) {i : ℕ} (hi : i + 1 < p) :
    prefixSum t ⟨i + 1, hi⟩ =
      prefixSum t ⟨i, Nat.lt_of_succ_lt hi⟩ + t ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  rw [prefixSum, prefixSum_add_eq_sum_le]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

private lemma exists_mem_prefixSum {p : ℕ} (t : Fin p → ℕ) (x : ℕ)
    (hx : x < ∑ i : Fin p, t i) :
    ∃ i : Fin p, prefixSum t i ≤ x ∧ x < prefixSum t i + t i := by
  have hp : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    subst hp0
    simp at hx
  let S : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ prefixSum t j ≤ x
  have h0S : (⟨0, hp⟩ : Fin p) ∈ S := by
    have hpre0 : prefixSum t ⟨0, hp⟩ = 0 := by
      simp [prefixSum, Fin.lt_def]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  let i := S.max' ⟨⟨0, hp⟩, h0S⟩
  have hiS : prefixSum t i ≤ x := (Finset.mem_filter.mp (S.max'_mem ⟨⟨0, hp⟩, h0S⟩)).2
  refine ⟨i, hiS, ?_⟩
  by_cases hlast : i.val + 1 < p
  · let i' : Fin p := ⟨i.val + 1, hlast⟩
    have hii' : i < i' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
    have hi'not : i' ∉ S := fun h ↦ absurd (S.le_max' i' h) (not_le_of_gt hii')
    have hgt : x < prefixSum t i' := by
      by_contra hle; push Not at hle
      exact hi'not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hstep : prefixSum t i' = prefixSum t i + t i := by
      simpa [i'] using prefixSum_succ t hlast
    omega
  · have huniv : Finset.univ.filter (· ≤ i) = Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      omega
    rw [prefixSum_add_eq_sum_le, huniv]
    exact hx

private lemma colorable_of_mozhan_parts {V : Type*} {G : SimpleGraph V} {p : ℕ}
    {t : Fin p → ℕ} (v : V) (part : Fin p → Set V) (hcov : (⋃ i, part i) = {v}ᶜ)
    (hcol : ∀ i, (G.induce (part i)).Colorable (t i)) :
    G.Colorable (1 + ∑ i : Fin p, t i) := by
  classical
  let C : ∀ i, (G.induce (part i)).Coloring (Fin (t i)) := fun i ↦ (hcol i).some
  have hmem : ∀ u : V, u ≠ v → ∃ i : Fin p, u ∈ part i := fun u hu ↦ by
    have : u ∈ ⋃ i, part i := hcov.symm ▸ hu
    exact Set.mem_iUnion.mp this
  let colFun : V → Fin (1 + ∑ i : Fin p, t i) := fun u ↦
    if hu : u = v then ⟨∑ i : Fin p, t i, by omega⟩
    else
      let i := (hmem u hu).choose
      have hi := (hmem u hu).choose_spec
      ⟨prefixSum t i + (C i ⟨u, hi⟩).val, by
        have h1 := (C i ⟨u, hi⟩).isLt
        have h2 := prefixSum_add_le_sum t i
        omega⟩
  refine ⟨Coloring.mk colFun ?_⟩
  intro a b hab hEq
  by_cases ha : a = v <;> by_cases hb : b = v
  · exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
  · simp only [colFun, ha, hb, ↓reduceDIte] at hEq
    set j := (hmem b hb).choose
    have hj := (hmem b hb).choose_spec
    have hval : ∑ i : Fin p, t i = prefixSum t j + (C j ⟨b, hj⟩).val :=
      congrArg Fin.val hEq
    have h1 := (C j ⟨b, hj⟩).isLt
    have h2 := prefixSum_add_le_sum t j
    omega
  · simp only [colFun, ha, hb, ↓reduceDIte] at hEq
    set i := (hmem a ha).choose
    have hi := (hmem a ha).choose_spec
    have hval : prefixSum t i + (C i ⟨a, hi⟩).val = ∑ j : Fin p, t j :=
      congrArg Fin.val hEq
    have h1 := (C i ⟨a, hi⟩).isLt
    have h2 := prefixSum_add_le_sum t i
    omega
  · simp only [colFun, ha, hb, ↓reduceDIte] at hEq
    set i := (hmem a ha).choose; have hi := (hmem a ha).choose_spec
    set j := (hmem b hb).choose; have hj := (hmem b hb).choose_spec
    have hval : prefixSum t i + (C i ⟨a, hi⟩).val = prefixSum t j + (C j ⟨b, hj⟩).val :=
      congrArg Fin.val hEq
    rcases lt_trichotomy i j with hij | hij | hij
    · have hdisj := prefixSum_disjoint t hij
      have hlt_a := (C i ⟨a, hi⟩).isLt
      omega
    · have ha' : a ∈ part j := hij ▸ hi
      have hCa_aux : ∀ {i₁ i₂ : Fin p} (heq : i₁ = i₂)
          {hi₁ : a ∈ part i₁} {hi₂ : a ∈ part i₂},
          (C i₁ ⟨a, hi₁⟩).val = (C i₂ ⟨a, hi₂⟩).val := fun heq _ _ ↦ by subst heq; rfl
      have hCa := hCa_aux hij (hi₁ := hi) (hi₂ := ha')
      have hsi : prefixSum t i = prefixSum t j := by rw [hij]
      exact (C j).valid (v := ⟨a, ha'⟩) (w := ⟨b, hj⟩) hab (Fin.ext (by omega))
    · have hdisj := prefixSum_disjoint t hij
      have hlt_b := (C j ⟨b, hj⟩).isLt
      omega

/-- Every `k`-vertex-critical graph with `1 + ∑ i, t i = k` (`t i ≥ 1`) admits at least
one Mozhan `t`-partition. -/
theorem exists_mozhanPartition {k p : ℕ} {t : Fin p → ℕ}
    (hG : G.IsVertexCritical k) (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) :
    Nonempty (G.MozhanPartition t) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsum_m : ∑ i : Fin p, t i = m := by omega
  have hG' : G.IsVertexCritical (m + 1) := hm ▸ hG
  obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hG'
  obtain ⟨v⟩ : Nonempty V := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty m)
  obtain ⟨c⟩ := hc v
  let part : Fin p → Set V := fun i ↦
    {u : V | ∃ hu : u ≠ v,
      prefixSum t i ≤ (c ⟨u, hu⟩).val ∧ (c ⟨u, hu⟩).val < prefixSum t i + t i}
  have hv_not : ∀ i, v ∉ part i := fun i ⟨hv, _⟩ ↦ hv rfl
  have hdisj : Pairwise fun i j ↦ Disjoint (part i) (part j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro u ⟨_, hia, hib⟩ ⟨_, hja, hjb⟩
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := prefixSum_disjoint t hlt; omega
    · have := prefixSum_disjoint t hlt; omega
  have hiUnion : (⋃ i, part i) = {v}ᶜ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff, part, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ?_⟩
    have hlt : (c ⟨u, hu⟩).val < ∑ i : Fin p, t i := hsum_m ▸ (c ⟨u, hu⟩).isLt
    obtain ⟨i, h1, h2⟩ := exists_mem_prefixSum t (c ⟨u, hu⟩).val hlt
    exact ⟨i, hu, h1, h2⟩
  have hcol_le : ∀ i, (G.induce (part i)).Colorable (t i) := fun i ↦ by
    refine ⟨Coloring.mk (fun u ↦
      ⟨(c ⟨u.val, u.property.1⟩).val - prefixSum t i, by have := u.property.2; omega⟩) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab hEq
    have h1 := ha.2.1; have h2 := hb.2.1
    have hval : (c ⟨a, ha.1⟩).val - prefixSum t i = (c ⟨b, hb.1⟩).val - prefixSum t i :=
      congrArg Fin.val hEq
    exact c.valid (v := ⟨a, ha.1⟩) (w := ⟨b, hb.1⟩) hab (Fin.ext (by omega))
  have hchi : ∀ i, (G.induce (part i)).chromaticNumber = t i := fun i ↦ by
    refine le_antisymm (hcol_le i).chromaticNumber_le ?_
    by_contra hlt; push Not at hlt
    obtain ⟨ti', hti'⟩ : ∃ ti', t i = ti' + 1 := ⟨t i - 1, by have := ht i; omega⟩
    rw [hti', Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff,
      chromaticNumber_le_iff_colorable] at hlt
    let t' : Fin p → ℕ := fun j ↦ if j = i then ti' else t j
    have hcolG : G.Colorable (1 + ∑ j : Fin p, t' j) :=
      colorable_of_mozhan_parts v part hiUnion fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa [t'] using hlt
        · simpa [t', hj] using hcol_le j
    have hsum_t' : 1 + ∑ j : Fin p, t' j ≤ m := by
      have hsplit : ∑ j : Fin p, t j = t i + ∑ j ∈ Finset.univ.erase i, t j :=
        (Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)).symm
      have hsplit' : ∑ j : Fin p, t' j = t' i + ∑ j ∈ Finset.univ.erase i, t' j :=
        (Finset.add_sum_erase Finset.univ t' (Finset.mem_univ i)).symm
      have hti'_eq : t' i = ti' := by simp [t']
      have hrest : ∑ j ∈ Finset.univ.erase i, t' j = ∑ j ∈ Finset.univ.erase i, t j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [t', (Finset.mem_erase.mp hj).1]
      omega
    exact hnc (hcolG.mono hsum_t')
  exact ⟨⟨v, part, hv_not, hdisj, hiUnion, hchi⟩⟩

/-- Every `k`-vertex-critical graph with `1 + ∑ i, t i = k` (`t i ≥ 1`) admits an optimal
Mozhan `t`-partition. -/
theorem exists_optimal_mozhanPartition {k p : ℕ} {t : Fin p → ℕ}
    (hG : G.IsVertexCritical k) (ht : ∀ i, 1 ≤ t i) (hsum : 1 + ∑ i : Fin p, t i = k) :
    ∃ P : G.MozhanPartition t, P.IsOptimal := by
  classical
  obtain ⟨P₀⟩ := exists_mozhanPartition hG ht hsum
  have hex : ∃ n : ℕ, ∃ P : G.MozhanPartition t, P.edgeWeight = n := ⟨P₀.edgeWeight, P₀, rfl⟩
  obtain ⟨P, hP⟩ := Nat.find_spec hex
  exact ⟨P, fun Q ↦ hP ▸ Nat.find_min' hex ⟨Q, rfl⟩⟩

end Existence

end SimpleGraph
