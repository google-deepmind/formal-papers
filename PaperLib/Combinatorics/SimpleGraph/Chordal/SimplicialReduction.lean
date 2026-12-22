module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Simplicial-Vertex Reduction and Kernelization for Maximum Independent Sets

This module develops the exact simplicial-vertex (exposed-corner) reduction theory for maximum
independent sets on finite simple graphs `SimpleGraph V`:

1. **Degree-at-most-one criterion**: isolated vertices (`G.degree v = 0`) and pendant vertices
   (`G.degree v = 1`) are simplicial (`SimpleGraph.isSimplicial_of_degree_le_one`).
2. **Simplicial-vertex inclusion and closed-neighborhood deletion**: every simplicial vertex `v`
   of a finite graph `G` belongs to at least one maximum independent set
   (`SimpleGraph.IsSimplicial.exists_isMaximumIndepSet_mem`), satisfies the independence-number
   recurrence `G.indepNum = 1 + (G.deleteClosedNeighborhood v).indepNum`
   (`SimpleGraph.IsSimplicial.indepNum_eq_one_add_deleteClosedNeighborhood`), and lifts every
   maximum independent set of `G.deleteClosedNeighborhood v` to a maximum independent set of `G`
   (`SimpleGraph.IsSimplicial.isMaximumIndepSet_insert_map_deleteClosedNeighborhood`).
3. **Simplicial kernels and iterative kernelization**: `SimpleGraph.IsSimplicialKernel`,
   sufficient conditions for triangle-free graphs of minimum degree at least `2` (and concrete
   `cycleGraph 4` witness), `SimpleGraph.IsSimplicialTrace`, exact independence-number and MIS
   preservation along any simplicial reduction trace, and existence of an irreducible simplicial
   kernelization for every finite graph (`SimpleGraph.exists_simplicialKernel_trace`).

## Main declarations

- `SimpleGraph.isSimplicial_of_degree_le_one`
- `SimpleGraph.IsSimplicial.isIndepSet_replace_of_notMem`
- `SimpleGraph.IsSimplicial.exists_isMaximumIndepSet_mem`
- `SimpleGraph.IsSimplicial.indepNum_eq_one_add_deleteClosedNeighborhood`
- `SimpleGraph.IsSimplicial.isMaximumIndepSet_insert_map_deleteClosedNeighborhood`
- `SimpleGraph.IsSimplicialKernel`, `SimpleGraph.isSimplicialKernel_def`,
  `SimpleGraph.isSimplicialKernel_iff`, `SimpleGraph.IsSimplicialKernel.two_le_indepNum`,
  `SimpleGraph.isSimplicialKernel_cycleGraph_four`
- `SimpleGraph.IsSimplicialTrace`, `SimpleGraph.remSet`,
  `SimpleGraph.IsSimplicialTrace.indepNum_eq_length_add`,
  `SimpleGraph.IsSimplicialTrace.isMaximumIndepSet_union`,
  `SimpleGraph.exists_simplicialKernel_trace`

## References

* Romina Yalovetzky, Martin J. A. Schuetz, Zichang He, Jiayu Shen, Yue Sun, et al.,
  *Quantum-Informed Portfolio Selection: An End-to-End Pipeline Validated on Trapped-Ion
  Hardware with Real Market Data*, arXiv:2607.01037 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section DegreeSimplicial

variable {V : Type*}

/-- Every vertex of degree at most `1` (isolated or pendant) in a finite simple graph is
simplicial, because its neighbor set has at most one vertex. -/
theorem isSimplicial_of_degree_le_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : G.degree v ≤ 1) : G.IsSimplicial v := by
  classical
  intro x hx y hy hxy
  exfalso
  have hsub : {x, y} ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset v z).mpr hx
    · exact (G.mem_neighborFinset v z).mpr hy
  have hcard : 2 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
      _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
  omega

end DegreeSimplicial

section SimplicialReplacement

variable {V : Type*}

/-- If `v` is simplicial in `G` and `I` is an independent finset not containing `v`, then either
`insert v I` is independent (when `v` has no neighbor in `I`), or `v` has a unique neighbor
`w ∈ I` and `insert v (I.erase w)` is an independent set of cardinality `I.card`. -/
theorem IsSimplicial.isIndepSet_replace_of_notMem [DecidableEq V] {G : SimpleGraph V} {v : V}
    (hv : G.IsSimplicial v) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hvI : v ∉ I) :
    (G.IsIndepSet ((insert v I : Finset V) : Set V) ∧ ∀ w ∈ I, ¬ G.Adj v w) ∨
      ∃ w ∈ I, G.Adj v w ∧
        G.IsIndepSet ((insert v (I.erase w) : Finset V) : Set V) ∧
        (insert v (I.erase w)).card = I.card := by
  by_cases hnbr : ∃ w ∈ I, G.Adj v w
  · rcases hnbr with ⟨w, hwI, hvw⟩
    right
    refine ⟨w, hwI, hvw, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | ⟨hxI, hxw⟩
      · rcases hy with rfl | ⟨hyI, hyw⟩
        · exact (hxy rfl).elim
        · intro hvy
          have hadj : G.Adj w y := hv hvw hvy (Ne.symm hyw)
          exact hI (Finset.mem_coe.mpr hwI) (Finset.mem_coe.mpr hyI) (Ne.symm hyw) hadj
      · rcases hy with rfl | ⟨hyI, hyw⟩
        · intro hxv
          have hadj : G.Adj x w := hv hxv.symm hvw hxw
          exact hI (Finset.mem_coe.mpr hxI) (Finset.mem_coe.mpr hwI) hxw hadj
        · exact hI (Finset.mem_coe.mpr hxI) (Finset.mem_coe.mpr hyI) hxy
    · have hvnot : v ∉ I.erase w := fun h ↦ hvI (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hvnot, Finset.card_erase_of_mem hwI]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨w, hwI⟩)
  · left
    push Not at hnbr
    refine ⟨?_, hnbr⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxI
    · rcases hy with rfl | hyI
      · exact (hxy rfl).elim
      · exact hnbr y hyI
    · rcases hy with rfl | hyI
      · exact fun h ↦ hnbr x hxI h.symm
      · exact hI (Finset.mem_coe.mpr hxI) (Finset.mem_coe.mpr hyI) hxy

/-- Every simplicial vertex `v` of a finite simple graph `G` belongs to at least one maximum
independent set of `G`. -/
theorem IsSimplicial.exists_isMaximumIndepSet_mem [Finite V] {G : SimpleGraph V} {v : V}
    (hv : G.IsSimplicial v) :
    ∃ I : Finset V, G.IsMaximumIndepSet I ∧ v ∈ I := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  by_cases hvI : v ∈ I
  · exact ⟨I, hI, hvI⟩
  · rcases hv.isIndepSet_replace_of_notMem hI.isIndepSet hvI with
      ⟨hins, _⟩ | ⟨w, _, _, hins, hcard⟩
    · exfalso
      have hle := hI.maximum (insert v I) hins
      rw [Finset.card_insert_of_notMem hvI] at hle
      omega
    · refine ⟨insert v (I.erase w), ⟨hins, fun T hT ↦ ?_⟩, Finset.mem_insert_self v _⟩
      rw [hcard]
      exact hI.maximum T hT

private lemma isIndepSet_insert_map_deleteClosedNeighborhood_iff [DecidableEq V]
    {G : SimpleGraph V} {v : V} {J : Finset {w : V // w ∉ G.closedNeighborSet v}} :
    G.IsIndepSet
      ((insert v (J.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) : Set V) ↔
      (G.deleteClosedNeighborhood v).IsIndepSet (J : Set {w : V // w ∉ G.closedNeighborSet v}) := by
  constructor
  · intro h a ha b hb hab hadj
    have ha' : a.val ∈ (insert v (J.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_coe.mp ha))
    have hb' : b.val ∈ (insert v (J.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hb))
    exact h (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr hb')
      (Subtype.coe_ne_coe.mpr hab) ((G.deleteClosedNeighborhood_adj v a b).mp hadj)
  · intro h x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with rfl | ⟨a, haJ, rfl⟩
    · rcases hy with rfl | ⟨b, hbJ, rfl⟩
      · exact (hxy rfl).elim
      · exact b.property ((G.mem_closedNeighborSet x b.val).mpr (Or.inr hadj))
    · rcases hy with rfl | ⟨b, hbJ, rfl⟩
      · exact a.property ((G.mem_closedNeighborSet y a.val).mpr (Or.inr hadj.symm))
      · exact h haJ hbJ (fun hab ↦ hxy (congrArg Subtype.val hab))
          ((G.deleteClosedNeighborhood_adj v a b).mpr hadj)

private lemma isIndepSet_deleteClosedNeighborhood_of_subset [DecidableEq V] {G : SimpleGraph V}
    {v : V} {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hvI : v ∈ I) :
    ∃ J : Finset {w : V // w ∉ G.closedNeighborSet v},
      (G.deleteClosedNeighborhood v).IsIndepSet (J : Set {w : V // w ∉ G.closedNeighborSet v}) ∧
        I = insert v (J.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let J : Finset {w : V // w ∉ G.closedNeighborSet v} :=
    I.subtype fun w ↦ w ∉ G.closedNeighborSet v
  have hsub : I = insert v (J.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    ext w
    simp only [J, Finset.mem_insert, Finset.mem_map, Finset.mem_subtype,
      Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · intro hwI
      by_cases hwv : w = v
      · exact Or.inl hwv
      · right
        refine ⟨fun hmem ↦ ?_, hwI⟩
        rcases (G.mem_closedNeighborSet v w).mp hmem with h1 | h2
        · exact hwv h1
        · exact hI (Finset.mem_coe.mpr hvI) (Finset.mem_coe.mpr hwI) (Ne.symm hwv) h2
    · rintro (rfl | ⟨_, hwI⟩)
      · exact hvI
      · exact hwI
  refine ⟨J, ?_, hsub⟩
  exact isIndepSet_insert_map_deleteClosedNeighborhood_iff.mp (hsub ▸ hI)

/-- Deleting the closed neighborhood of a simplicial vertex `v` reduces the independence number
of a finite graph by exactly `1`: `G.indepNum = 1 + (G.deleteClosedNeighborhood v).indepNum`. -/
theorem IsSimplicial.indepNum_eq_one_add_deleteClosedNeighborhood [Finite V] {G : SimpleGraph V}
    {v : V} (hv : G.IsSimplicial v) :
    G.indepNum = 1 + (G.deleteClosedNeighborhood v).indepNum := by
  classical
  obtain ⟨I, hI, hvI⟩ := hv.exists_isMaximumIndepSet_mem
  have hcardI : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
  obtain ⟨J, hJind, hIeq⟩ := isIndepSet_deleteClosedNeighborhood_of_subset hI.isIndepSet hvI
  have hvnotJ : v ∉ J.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, not_exists, not_and]
    intro x hx _ hxv
    exact hx (hxv ▸ G.self_mem_closedNeighborSet v)
  have hIcard : I.card = 1 + J.card := by
    conv_lhs => rw [hIeq]
    rw [Finset.card_insert_of_notMem hvnotJ, Finset.card_map, Nat.add_comm]
  have hle1 : G.indepNum ≤ 1 + (G.deleteClosedNeighborhood v).indepNum := by
    rw [← hcardI, hIcard]
    exact Nat.add_le_add_left hJind.card_le_indepNum 1
  obtain ⟨K, hK⟩ := (G.deleteClosedNeighborhood v).maximumIndepSet_exists
  have hKlift : G.IsIndepSet
      ((insert v (K.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) : Set V) :=
    isIndepSet_insert_map_deleteClosedNeighborhood_iff.mpr hK.isIndepSet
  have hvnotK : v ∉ K.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, not_exists, not_and]
    intro x hx _ hxv
    exact hx (hxv ▸ G.self_mem_closedNeighborSet v)
  have hle2 : 1 + (G.deleteClosedNeighborhood v).indepNum ≤ G.indepNum := by
    rw [← (G.deleteClosedNeighborhood v).maximumIndepSet_card_eq_indepNum K hK,
      ← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := K),
      Nat.add_comm, ← Finset.card_insert_of_notMem hvnotK]
    exact hKlift.card_le_indepNum
  exact le_antisymm hle1 hle2

/-- For a simplicial vertex `v` of a finite graph `G`, a finset `J` of vertices outside
`G.closedNeighborSet v` is a maximum independent set of `G.deleteClosedNeighborhood v` if and only
if `insert v J` (embedded back into `V`) is a maximum independent set of `G`. -/
theorem IsSimplicial.isMaximumIndepSet_insert_map_deleteClosedNeighborhood [Finite V]
    [DecidableEq V] {G : SimpleGraph V} {v : V} (hv : G.IsSimplicial v)
    {J : Finset {w : V // w ∉ G.closedNeighborSet v}} :
    (G.deleteClosedNeighborhood v).IsMaximumIndepSet J ↔
      G.IsMaximumIndepSet (insert v (J.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  have hvnot : v ∉ J.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, not_exists, not_and]
    intro x hx _ hxv
    exact hx (hxv ▸ G.self_mem_closedNeighborSet v)
  constructor
  · intro hJ
    refine ⟨isIndepSet_insert_map_deleteClosedNeighborhood_iff.mpr hJ.isIndepSet, fun T hT ↦ ?_⟩
    have hTle : T.card ≤ G.indepNum := hT.card_le_indepNum
    rw [hv.indepNum_eq_one_add_deleteClosedNeighborhood,
      ← (G.deleteClosedNeighborhood v).maximumIndepSet_card_eq_indepNum J hJ,
      ← Finset.card_map (f := ⟨Subtype.val, Subtype.val_injective⟩) (s := J),
      Nat.add_comm, ← Finset.card_insert_of_notMem hvnot] at hTle
    exact hTle
  · intro hI
    refine ⟨isIndepSet_insert_map_deleteClosedNeighborhood_iff.mp hI.isIndepSet, fun K hK ↦ ?_⟩
    have hKlift : G.IsIndepSet
        ((insert v (K.map ⟨Subtype.val, Subtype.val_injective⟩) : Finset V) : Set V) :=
      isIndepSet_insert_map_deleteClosedNeighborhood_iff.mpr hK
    have hvnotK : v ∉ K.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, not_exists, not_and]
      intro x hx _ hxv
      exact hx (hxv ▸ G.self_mem_closedNeighborSet v)
    have hle := hI.maximum _ hKlift
    rw [Finset.card_insert_of_notMem hvnotK, Finset.card_insert_of_notMem hvnot,
      Finset.card_map, Finset.card_map] at hle
    omega

end SimplicialReplacement

section SimplicialKernel

variable {V W : Type*}

/-- A simple graph `G` is a *simplicial kernel* (irreducible under simplicial-vertex removal)
if it contains no simplicial vertices. -/
def IsSimplicialKernel (G : SimpleGraph V) : Prop :=
  ∀ v : V, ¬ G.IsSimplicial v

/-- Definitional expansion of `SimpleGraph.IsSimplicialKernel`. -/
theorem isSimplicialKernel_def (G : SimpleGraph V) :
    G.IsSimplicialKernel = ∀ v : V, ¬ G.IsSimplicial v := by
  rfl

/-- Logical characterization of `SimpleGraph.IsSimplicialKernel`. -/
theorem isSimplicialKernel_iff {G : SimpleGraph V} :
    G.IsSimplicialKernel ↔ ∀ v : V, ¬ G.IsSimplicial v := by
  rfl

/-- An edgeless graph is a simplicial kernel if and only if its vertex type is empty. -/
theorem isSimplicialKernel_bot_iff :
    (⊥ : SimpleGraph V).IsSimplicialKernel ↔ IsEmpty V := by
  simp [IsSimplicialKernel, isEmpty_iff]

/-- Every simple graph on an empty vertex type is vacuously a simplicial kernel. -/
theorem isSimplicialKernel_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.IsSimplicialKernel :=
  fun v ↦ isEmptyElim v

/-- A nonempty finite complete graph is never a simplicial kernel. -/
theorem not_isSimplicialKernel_top [Nonempty V] : ¬ (⊤ : SimpleGraph V).IsSimplicialKernel := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  exact h v (isSimplicial_top v)

/-- Every nonempty finite simplicial kernel has independence number at least `2` (since any
non-simplicial vertex has two distinct non-adjacent neighbors). -/
theorem IsSimplicialKernel.two_le_indepNum [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsSimplicialKernel) : 2 ≤ G.indepNum := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have hns : ¬ G.IsSimplicial v := hG v
  rw [isSimplicial_iff] at hns
  unfold IsClique Set.Pairwise at hns
  push Not at hns
  obtain ⟨a, ha, b, hb, hab, hnadj⟩ := hns
  have hind : G.IsIndepSet (({a, b} : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hnadj
    · exact fun h ↦ hnadj h.symm
    · exact (hxy rfl).elim
  calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
    _ ≤ G.indepNum := hind.card_le_indepNum

/-- Being a simplicial kernel is invariant under graph isomorphism. -/
theorem Iso.isSimplicialKernel_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsSimplicialKernel ↔ H.IsSimplicialKernel := by
  simp only [SimpleGraph.isSimplicialKernel_iff]
  refine ⟨fun h w hw ↦ h (e.symm w) ((e.isSimplicial_iff (e.symm w)).mp (by simpa using hw)),
    fun h v hv ↦ h (e v) ((e.isSimplicial_iff v).mpr hv)⟩

/-- Any triangle-free finite graph of minimum degree at least `2` is a simplicial kernel. -/
theorem isSimplicialKernel_of_cliqueFree_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htri : G.CliqueFree 3) (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    G.IsSimplicialKernel := by
  classical
  intro v hv
  have hcard : 2 ≤ (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact hdeg v
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v).card)
  have hva : G.Adj v a := (G.mem_neighborFinset v a).mp ha
  have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp hb
  have hadj : G.Adj a b := hv hva hvb hab
  have hcliq : G.IsNClique 3 ({v, a, b} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first | exact (hxy rfl).elim | exact hva | exact hvb | exact hva.symm |
        exact hvb.symm | exact hadj | exact hadj.symm
    · have hva' : v ≠ a := hva.ne
      have hvb' : v ≠ b := hvb.ne
      rw [Finset.card_insert_of_notMem (by simp [hva', hvb']),
        Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  exact hcliq.not_cliqueFree htri

/-- The `4`-cycle `cycleGraph 4` is a concrete nonempty simplicial kernel. -/
theorem isSimplicialKernel_cycleGraph_four : (cycleGraph 4).IsSimplicialKernel :=
  fun v ↦ not_isSimplicial_cycleGraph_four v

end SimplicialKernel

section SimplicialTrace

variable {V : Type*}

/-- Remaining vertex set `remSet G U L` obtained by successively deleting the closed neighborhoods
of the vertices in `L` starting from the active set `U : Set V`. -/
def remSet (G : SimpleGraph V) (U : Set V) : List V → Set V
  | [] => U
  | v :: vs => remSet G (U \ G.closedNeighborSet v) vs

/-- Base case of `SimpleGraph.remSet` on the empty reduction list. -/
@[simp]
theorem remSet_nil (G : SimpleGraph V) (U : Set V) : remSet G U [] = U := by
  rfl

/-- Recursive step of `SimpleGraph.remSet` deleting one closed neighborhood. -/
@[simp]
theorem remSet_cons (G : SimpleGraph V) (U : Set V) (v : V) (vs : List V) :
    remSet G U (v :: vs) = remSet G (U \ G.closedNeighborSet v) vs := by
  rfl

/-- Closed-form expression for `remSet G U L` as `U \ G.setClosedNeighborSet {v | v ∈ L}`. -/
theorem remSet_eq_sdiff_setClosedNeighborSet (G : SimpleGraph V) (U : Set V) (L : List V) :
    remSet G U L = U \ G.setClosedNeighborSet {v : V | v ∈ L} := by
  induction L generalizing U with
  | nil =>
    simp [remSet_nil, setClosedNeighborSet_empty]
  | cons v vs ih =>
    rw [remSet_cons, ih]
    ext w
    simp only [Set.mem_sdiff, mem_setClosedNeighborSet, List.mem_cons, Set.mem_ofPred_eq,
      mem_closedNeighborSet, not_or, not_exists, not_and]
    constructor
    · rintro ⟨⟨hwU, hwnot⟩, hnotvs, hnotadj⟩
      refine ⟨hwU, ⟨hwnot.1, hnotvs⟩, ?_⟩
      rintro x (rfl | hxvs) hxw
      · exact hwnot.2 hxw
      · exact hnotadj x hxvs hxw
    · rintro ⟨hwU, ⟨hnev, hnotvs⟩, hnotadj⟩
      refine ⟨⟨hwU, hnev, fun hvw ↦ hnotadj v (Or.inl rfl) hvw⟩, hnotvs,
        fun x hx hxw ↦ hnotadj x (Or.inr hx) hxw⟩

/-- Predicate asserting that `L : List V` is a valid sequential simplicial-vertex reduction trace
starting from the active vertex set `U : Set V` in `G`: each step `v` lies in the current
active set, is simplicial in the induced subgraph, and removes its closed neighborhood. -/
def IsSimplicialTrace (G : SimpleGraph V) : Set V → List V → Prop
  | _, [] => True
  | U, v :: vs =>
    ∃ hv : v ∈ U,
      (G.induce U).IsSimplicial ⟨v, hv⟩ ∧
        G.IsSimplicialTrace (U \ G.closedNeighborSet v) vs

/-- The empty trace is always a valid simplicial reduction trace. -/
@[simp]
theorem isSimplicialTrace_nil (G : SimpleGraph V) (U : Set V) :
    G.IsSimplicialTrace U [] := by
  trivial

/-- Recursive characterization of a nonempty simplicial reduction trace. -/
@[simp]
theorem isSimplicialTrace_cons (G : SimpleGraph V) (U : Set V) (v : V) (vs : List V) :
    G.IsSimplicialTrace U (v :: vs) ↔
      ∃ hv : v ∈ U,
        (G.induce U).IsSimplicial ⟨v, hv⟩ ∧
          G.IsSimplicialTrace (U \ G.closedNeighborSet v) vs := by
  rfl

/-- Every vertex appearing in a simplicial trace from `U` belongs to `U`. -/
theorem IsSimplicialTrace.mem_of_mem {G : SimpleGraph V} {U : Set V} {L : List V}
    (hL : G.IsSimplicialTrace U L) {x : V} (hx : x ∈ L) : x ∈ U := by
  induction L generalizing U with
  | nil => simp at hx
  | cons v vs ih =>
    rcases hL with ⟨hv, _, hvs⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxvs
    · exact hv
    · exact (ih hvs hxvs).1

/-- Any simplicial trace `L` has no duplicate vertices. -/
theorem IsSimplicialTrace.nodup {G : SimpleGraph V} {U : Set V} {L : List V}
    (hL : G.IsSimplicialTrace U L) : L.Nodup := by
  induction L generalizing U with
  | nil => simp
  | cons v vs ih =>
    rcases hL with ⟨_, _, hvs⟩
    refine List.nodup_cons.mpr ⟨fun hvvs ↦ ?_, ih hvs⟩
    exact (hvs.mem_of_mem hvvs).2 (G.self_mem_closedNeighborSet v)

/-- The vertices selected along a simplicial trace form an independent set in `G`. -/
theorem IsSimplicialTrace.isIndepSet {G : SimpleGraph V} {U : Set V} {L : List V}
    (hL : G.IsSimplicialTrace U L) : G.IsIndepSet {x : V | x ∈ L} := by
  induction L generalizing U with
  | nil => simp [IsIndepSet]
  | cons v vs ih =>
    rcases hL with ⟨_, _, hvs⟩
    have ih' := ih hvs
    intro x hx y hy hxy hadj
    simp only [Set.mem_ofPred_eq, List.mem_cons] at hx hy
    rcases hx with rfl | hxvs
    · rcases hy with rfl | hyvs
      · exact hxy rfl
      · exact (hvs.mem_of_mem hyvs).2 ((G.mem_closedNeighborSet x y).mpr (Or.inr hadj))
    · rcases hy with rfl | hyvs
      · exact (hvs.mem_of_mem hxvs).2 ((G.mem_closedNeighborSet y x).mpr (Or.inr hadj.symm))
      · exact ih' hxvs hyvs hxy hadj

/-- No edge joins a vertex of a simplicial trace `L` to any vertex in `remSet G U L`. -/
theorem IsSimplicialTrace.not_adj_remSet {G : SimpleGraph V} {U : Set V} {L : List V}
    {x y : V} (hx : x ∈ L) (hy : y ∈ G.remSet U L) : ¬ G.Adj x y := by
  rw [remSet_eq_sdiff_setClosedNeighborSet] at hy
  intro hadj
  exact hy.2 ((G.mem_setClosedNeighborSet {v | v ∈ L} y).mpr (Or.inr ⟨x, hx, hadj⟩))

private def induceDeleteClosedNeighborhoodIso (G : SimpleGraph V) (U : Set V)
    (v : V) (hv : v ∈ U) :
    (G.induce U).deleteClosedNeighborhood ⟨v, hv⟩ ≃g G.induce (U \ G.closedNeighborSet v) where
  toFun x := ⟨x.val.val, x.val.property, fun h ↦ x.property (by
    rcases (G.mem_closedNeighborSet v x.val.val).mp h with heq | hadj
    · exact ((G.induce U).mem_closedNeighborSet ⟨v, hv⟩ x.val).mpr
        (Or.inl (Subtype.ext heq))
    · exact ((G.induce U).mem_closedNeighborSet ⟨v, hv⟩ x.val).mpr (Or.inr hadj))⟩
  invFun y := ⟨⟨y.val, y.property.1⟩, fun h ↦ y.property.2 (by
    rcases ((G.induce U).mem_closedNeighborSet ⟨v, hv⟩ ⟨y.val, y.property.1⟩).mp h with heq | hadj
    · exact (G.mem_closedNeighborSet v y.val).mpr (Or.inl (congrArg Subtype.val heq))
    · exact (G.mem_closedNeighborSet v y.val).mpr (Or.inr hadj))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def simplicialInduceUnivIso (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toFun x := x.val
  invFun x := ⟨x, Set.mem_univ x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma indepNum_eq_of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum = H.indepNum := by
  rw [← G.cliqueNum_compl, ← H.cliqueNum_compl]
  exact SimpleGraph.cliqueNum_congr e.compl

/-- Exact independence-number recurrence along a simplicial trace starting at `U`:
`(G.induce U).indepNum = L.length + (G.induce (G.remSet U L)).indepNum`. -/
theorem IsSimplicialTrace.indepNum_eq_length_add [Finite V] {G : SimpleGraph V}
    {U : Set V} {L : List V} (hL : G.IsSimplicialTrace U L) :
    (G.induce U).indepNum = L.length + (G.induce (G.remSet U L)).indepNum := by
  induction L generalizing U with
  | nil => rw [List.length_nil, Nat.zero_add, remSet_nil]
  | cons v vs ih =>
    rcases hL with ⟨hv, hsimp, hvs⟩
    have hstep := hsimp.indepNum_eq_one_add_deleteClosedNeighborhood
    have hiso := indepNum_eq_of_iso (induceDeleteClosedNeighborhoodIso G U v hv)
    have hrec := ih hvs
    rw [List.length_cons, remSet_cons, hstep, hiso, hrec]
    omega

/-- Specialization of `IsSimplicialTrace.indepNum_eq_length_add` to the full graph `G`
(`U = Set.univ`). -/
theorem IsSimplicialTrace.indepNum_eq_length_add_univ [Finite V] {G : SimpleGraph V}
    {L : List V} (hL : G.IsSimplicialTrace Set.univ L) :
    G.indepNum = L.length + (G.induce (G.setClosedNeighborSet {v : V | v ∈ L})ᶜ).indepNum := by
  have h1 := indepNum_eq_of_iso (simplicialInduceUnivIso G)
  have h2 := hL.indepNum_eq_length_add
  have hrem : G.remSet Set.univ L = (G.setClosedNeighborSet {v : V | v ∈ L})ᶜ := by
    rw [remSet_eq_sdiff_setClosedNeighborSet]
    ext w
    simp
  have h3 : (G.induce (G.remSet Set.univ L)).indepNum =
      (G.induce (G.setClosedNeighborSet {v : V | v ∈ L})ᶜ).indepNum := by
    rw [hrem]
  omega

/-- Lifting a maximum independent set `J` of the residual kernel
`G.induce (G.setClosedNeighborSet {v | v ∈ L})ᶜ` together with `L.toFinset` produces a maximum
independent set of `G`. -/
theorem IsSimplicialTrace.isMaximumIndepSet_union [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {L : List V} (hL : G.IsSimplicialTrace Set.univ L)
    {J : Finset {w : V // w ∉ G.setClosedNeighborSet {v : V | v ∈ L}}}
    (hJ : (G.induce (G.setClosedNeighborSet {v : V | v ∈ L})ᶜ).IsMaximumIndepSet J) :
    G.IsMaximumIndepSet (L.toFinset ∪ J.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  have hdisj : Disjoint L.toFinset (J.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hxL hxJ
    rw [List.mem_toFinset] at hxL
    rw [Finset.mem_map] at hxJ
    rcases hxJ with ⟨w, _, rfl⟩
    exact w.property ((G.mem_setClosedNeighborSet {v | v ∈ L} w.val).mpr (Or.inl hxL))
  have hind : G.IsIndepSet
      ((L.toFinset ∪ J.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_union, List.coe_toFinset, Finset.coe_map,
      Function.Embedding.coeFn_mk, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image,
      Finset.mem_coe] at hx hy
    rcases hx with hxL | ⟨a, haJ, rfl⟩
    · rcases hy with hyL | ⟨b, hbJ, rfl⟩
      · exact hL.isIndepSet hxL hyL hxy hadj
      · exact b.property ((G.mem_setClosedNeighborSet {v | v ∈ L} b.val).mpr
          (Or.inr ⟨x, hxL, hadj⟩))
    · rcases hy with hyL | ⟨b, hbJ, rfl⟩
      · exact a.property ((G.mem_setClosedNeighborSet {v | v ∈ L} a.val).mpr
          (Or.inr ⟨y, hyL, hadj.symm⟩))
      · exact hJ.isIndepSet haJ hbJ (fun hab ↦ hxy (congrArg Subtype.val hab)) hadj
  refine ⟨hind, fun T hT ↦ ?_⟩
  have hTle : T.card ≤ G.indepNum := hT.card_le_indepNum
  have hcard :
      (L.toFinset ∪ J.map ⟨Subtype.val, Subtype.val_injective⟩).card = G.indepNum := by
    rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hL.nodup,
      Finset.card_map,
      (G.induce (G.setClosedNeighborSet {v : V | v ∈ L})ᶜ).maximumIndepSet_card_eq_indepNum J hJ,
      hL.indepNum_eq_length_add_univ]
  exact hcard ▸ hTle

private lemma exists_simplicialKernel_trace_aux (G : SimpleGraph V) :
    ∀ n : ℕ, ∀ U : Finset V, U.card ≤ n →
      ∃ L : List V, G.IsSimplicialTrace (U : Set V) L ∧
        (G.induce (G.remSet (U : Set V) L)).IsSimplicialKernel
  | 0, U, hU => by
    have hUempty : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
    refine ⟨[], isSimplicialTrace_nil G U, ?_⟩
    rw [remSet_nil, hUempty, Finset.coe_empty]
    exact fun x ↦ isEmptyElim x
  | n + 1, U, hU => by
    classical
    by_cases hkern : (G.induce (U : Set V)).IsSimplicialKernel
    · refine ⟨[], isSimplicialTrace_nil G U, ?_⟩
      rw [remSet_nil]
      exact hkern
    · simp only [isSimplicialKernel_iff, not_forall, not_not] at hkern
      rcases hkern with ⟨⟨v, hvU⟩, hvsimp⟩
      let U' : Finset V := U.filter fun w ↦ w ∉ G.closedNeighborSet v
      have hU'coe : (U' : Set V) = (U : Set V) \ G.closedNeighborSet v := by
        ext w
        simp [U']
      have hvnotU' : v ∉ U' := by
        simp [U']
      have hU'ssub : U' ⊂ U :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ U, fun heq ↦
          hvnotU' (heq ▸ hvU)⟩
      have hU'card : U'.card ≤ n := by
        have hlt := Finset.card_lt_card hU'ssub
        omega
      obtain ⟨L', hL'trace, hL'kern⟩ := exists_simplicialKernel_trace_aux G n U' hU'card
      refine ⟨v :: L', ⟨hvU, hvsimp, hU'coe ▸ hL'trace⟩, ?_⟩
      rw [remSet_cons, ← hU'coe]
      exact hL'kern

/-- Every finite simple graph admits an iterative simplicial reduction trace `L` reducing it to
an irreducible simplicial kernel `G.induce (G.setClosedNeighborSet {v | v ∈ L})ᶜ`. -/
theorem exists_simplicialKernel_trace [Finite V] (G : SimpleGraph V) :
    ∃ L : List V,
      G.IsSimplicialTrace Set.univ L ∧
        (G.induce (G.setClosedNeighborSet {v : V | v ∈ L})ᶜ).IsSimplicialKernel := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨L, htrace, hkern⟩ :=
    exists_simplicialKernel_trace_aux G (Fintype.card V) Finset.univ le_rfl
  rw [Finset.coe_univ] at htrace hkern
  have hrem : G.remSet Set.univ L = (G.setClosedNeighborSet {v : V | v ∈ L})ᶜ := by
    rw [remSet_eq_sdiff_setClosedNeighborSet]
    ext w
    simp
  exact ⟨L, htrace, hrem ▸ hkern⟩

end SimplicialTrace

end SimpleGraph
