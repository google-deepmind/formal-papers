module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Directed and Undirected $(s, t)$-Hamiltonian Paths and Unconditional $\mathrm{NP}$ Membership

Formalizes fixed-endpoint $(s, t)$-Hamiltonian paths for undirected simple graphs
(`SimpleGraph.HasHamiltonianPathBetween`) and directed graphs
(`Digraph.HasDirectedHamiltonPathBetween`), their bijection characterizations on finite vertex
types, canonical finite digraph and $(s, t)$-Hamiltonian path carriers
(`Computability.FinDigraph`, `Computability.DirHamSTInstance`, `Computability.HamSTInstance`),
injective bit-string encodings (`Computability.encodeFinDigraph`, `Computability.encodeDirHamST`,
`Computability.encodeHamST`), polynomial-time extractors, unconditional $\mathrm{NP}$ membership
(`Computability.dirHamSTLanguage_inNP`, `Computability.hamSTLanguage_inNP`), and concrete
positive and negative witnesses on `Fin 3` and `Fin 4` under standard Lean axioms.

## Main declarations

- **Fixed-endpoint $(s, t)$-Hamiltonian paths**:
  `SimpleGraph.HasHamiltonianPathBetween`, `SimpleGraph.hasHamiltonianPathBetween_def`,
  `SimpleGraph.hasHamiltonianPathBetween_iff`,
  `SimpleGraph.hasHamiltonianPathBetween_iff_exists_isPath`,
  `SimpleGraph.hasHamiltonianPathBetween_symm`,
  `SimpleGraph.hasHamiltonianPathBetween_iff_symm`,
  `SimpleGraph.HasHamiltonianPathBetween.mono`,
  `SimpleGraph.Iso.hasHamiltonianPathBetween_iff`,
  `SimpleGraph.hasHamiltonianPathBetween_iff_exists_equiv`,
  `SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv`,
  `Digraph.HasDirectedHamiltonPathBetween`, `Digraph.hasDirectedHamiltonPathBetween_def`,
  `Digraph.hasDirectedHamiltonPathBetween_iff`,
  `Digraph.HasDirectedHamiltonPathBetween.reverse`,
  `Digraph.hasDirectedHamiltonPathBetween_reverse_iff`,
  `Digraph.HasDirectedHamiltonPathBetween.mono`,
  `Digraph.Iso.hasDirectedHamiltonPathBetween_iff`,
  `Digraph.hasDirectedHamiltonPathBetween_iff_exists_equiv`,
  `Digraph.hasDirectedHamiltonPathBetween_fin_iff_exists_equiv`.
- **Carriers, encodings, & decision languages**:
  `Computability.oneHotBits`, `Computability.FinDigraph`, `Computability.FinDigraph.ext`,
  `Computability.encodeFinDigraph`,
  `Computability.encodeFinDigraph_def`, `Computability.length_encodeFinDigraph`,
  `Computability.encodeFinDigraph_injective`, `Computability.DirHamSTInstance`,
  `Computability.DirHamSTInstance.ext`, `Computability.encodeDirHamST`,
  `Computability.encodeDirHamST_def`, `Computability.length_encodeDirHamST`,
  `Computability.encodeDirHamST_injective`, `Computability.getD_encodeDirHamST_source`,
  `Computability.getD_encodeDirHamST_target`, `Computability.getD_encodeDirHamST_adj`,
  `Computability.dirHamSTLanguage`, `Computability.dirHamSTLanguage_def`,
  `Computability.mem_dirHamSTLanguage_iff`, `Computability.HamSTInstance`,
  `Computability.HamSTInstance.ext`, `Computability.encodeHamST`, `Computability.encodeHamST_def`,
  `Computability.length_encodeHamST`, `Computability.encodeHamST_injective`,
  `Computability.getD_encodeHamST_source`, `Computability.getD_encodeHamST_target`,
  `Computability.getD_encodeHamST_adj`, `Computability.hamSTLanguage`,
  `Computability.hamSTLanguage_def`, `Computability.mem_hamSTLanguage_iff`.
- **Polynomial-time extractors & $\mathrm{NP}$ membership**:
  `Computability.computableInPolyTime_numVertices_dirHamST`,
  `Computability.computableInPolyTime_source_dirHamST`,
  `Computability.computableInPolyTime_target_dirHamST`,
  `Computability.computableInPolyTime_adj_dirHamST`,
  `Computability.computableInPolyTime_numVertices_hamST`,
  `Computability.computableInPolyTime_source_hamST`,
  `Computability.computableInPolyTime_target_hamST`,
  `Computability.computableInPolyTime_adj_hamST`,
  `Computability.dirHamSTLanguage_inNP`, `Computability.hamSTLanguage_inNP`.
- **Concrete witnesses**:
  `Computability.yesWitnessDirHamST`, `Computability.noWitnessDirHamST`,
  `Computability.yesWitnessDirHamST_mem`, `Computability.noWitnessDirHamST_not_mem`,
  `Computability.exists_mem_and_not_mem_dirHamSTLanguage`, `Computability.yesWitnessHamST`,
  `Computability.noWitnessHamST`, `Computability.yesWitnessHamST_mem`,
  `Computability.noWitnessHamST_not_mem`, `Computability.exists_mem_and_not_mem_hamSTLanguage`.

## References

* Peter Dankelmann, *On the Wiener Index of Orientations of Graphs*, arXiv:2209.08946 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Fixed-Endpoint $(s, t)$-Hamiltonian Paths in Simple Graphs -/

namespace SimpleGraph

/-- A simple graph `G` has an `(s, t)`-Hamiltonian path if there exists a walk from `s` to `t`
visiting every vertex of `G` exactly once. -/
def HasHamiltonianPathBetween {V : Type*} (G : SimpleGraph V) (s t : V) : Prop :=
  let _ := Classical.decEq V
  ∃ p : G.Walk s t, p.IsHamiltonian

lemma hasHamiltonianPathBetween_def {V : Type*} (G : SimpleGraph V) (s t : V) :
    G.HasHamiltonianPathBetween s t =
      (let _ := Classical.decEq V; ∃ p : G.Walk s t, p.IsHamiltonian) := rfl

@[simp, grind =]
lemma hasHamiltonianPathBetween_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s t : V} :
    G.HasHamiltonianPathBetween s t ↔ ∃ p : G.Walk s t, p.IsHamiltonian := by
  rw [hasHamiltonianPathBetween_def]
  refine exists_congr fun p ↦ ?_
  convert Iff.rfl

/-- Path-and-coverage characterization of `HasHamiltonianPathBetween` without `DecidableEq`. -/
theorem hasHamiltonianPathBetween_iff_exists_isPath {V : Type*} (G : SimpleGraph V) (s t : V) :
    G.HasHamiltonianPathBetween s t ↔ ∃ p : G.Walk s t, p.IsPath ∧ ∀ v, v ∈ p.support := by
  classical
  rw [hasHamiltonianPathBetween_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.isPath, hp.mem_support⟩,
    fun ⟨p, hp, hcov⟩ ↦ ⟨p, hp.isHamiltonian_of_mem hcov⟩⟩

/-- Symmetry of `(s, t)`-Hamiltonian paths in undirected simple graphs. -/
theorem hasHamiltonianPathBetween_symm {V : Type*} {G : SimpleGraph V} {s t : V}
    (h : G.HasHamiltonianPathBetween s t) : G.HasHamiltonianPathBetween t s := by
  classical
  obtain ⟨p, hp⟩ := hasHamiltonianPathBetween_iff.mp h
  exact hasHamiltonianPathBetween_iff.mpr ⟨p.reverse, hp.reverse⟩

/-- Endpoint reversal equivalence for `SimpleGraph.HasHamiltonianPathBetween`. -/
theorem hasHamiltonianPathBetween_iff_symm {V : Type*} (G : SimpleGraph V) (s t : V) :
    G.HasHamiltonianPathBetween s t ↔ G.HasHamiltonianPathBetween t s :=
  ⟨hasHamiltonianPathBetween_symm, hasHamiltonianPathBetween_symm⟩

/-- Monotonicity of `(s, t)`-Hamiltonian paths under spanning subgraph inclusion. -/
theorem HasHamiltonianPathBetween.mono {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {s t : V} (h : G₁.HasHamiltonianPathBetween s t) : G₂.HasHamiltonianPathBetween s t := by
  classical
  obtain ⟨p, hp⟩ := hasHamiltonianPathBetween_iff.mp h
  exact hasHamiltonianPathBetween_iff.mpr ⟨p.mapLe hle, hp.mapLe hle⟩

/-- Graph isomorphisms preserve `(s, t)`-Hamiltonian paths. -/
theorem Iso.hasHamiltonianPathBetween_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s t : V) :
    G.HasHamiltonianPathBetween s t ↔ H.HasHamiltonianPathBetween (e s) (e t) := by
  classical
  rw [SimpleGraph.hasHamiltonianPathBetween_iff, SimpleGraph.hasHamiltonianPathBetween_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.map e.toHom, hp.map e.bijective⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  refine ⟨(q.map e.symm.toHom).copy (e.symm_apply_apply s) (e.symm_apply_apply t), ?_⟩
  rw [Walk.isHamiltonian_copy]
  exact hq.map e.symm.bijective

private def walkOfChain {V : Type*} (G : SimpleGraph V) :
    ∀ (k : ℕ) (g : Fin (k + 1) → V),
      (∀ i : Fin k, G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) →
      G.Walk (g ⟨0, by omega⟩) (g ⟨k, by omega⟩)
  | 0, _, _ => Walk.nil
  | k + 1, g, hadj =>
    Walk.cons (hadj ⟨0, by omega⟩)
      (walkOfChain G k (fun j ↦ g ⟨j.val + 1, by omega⟩)
        (fun i ↦ hadj ⟨i.val + 1, by omega⟩))

private lemma support_walkOfChain {V : Type*} (G : SimpleGraph V) :
    ∀ (k : ℕ) (g : Fin (k + 1) → V)
      (hadj : ∀ i : Fin k, G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)),
      (walkOfChain G k g hadj).support = (List.finRange (k + 1)).map g
  | 0, g, _ => by simp [walkOfChain, List.finRange_succ]
  | k + 1, g, hadj => by
    rw [walkOfChain, Walk.support_cons, support_walkOfChain G k]
    conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
    rfl

/-- Bijection characterization of `(s, t)`-Hamiltonian paths in finite simple graphs:
`G.HasHamiltonianPathBetween s t` holds if and only if there is a vertex enumeration
`f : Fin (Fintype.card V) ≃ V` starting at `s`, ending at `t`, with consecutive vertices
adjacent in `G`. -/
theorem hasHamiltonianPathBetween_iff_exists_equiv {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s t : V) :
    G.HasHamiltonianPathBetween s t ↔
      ∃ f : Fin (Fintype.card V) ≃ V,
        f ⟨0, Fintype.card_pos_iff.mpr ⟨s⟩⟩ = s ∧
        f ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨s⟩) Nat.zero_lt_one⟩ = t ∧
        ∀ i : Fin (Fintype.card V - 1),
          G.Adj (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
            (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  rw [hasHamiltonianPathBetween_iff]
  constructor
  · rintro ⟨p, hp⟩
    have hlen : p.support.length = Fintype.card V := hp.length_support
    let f : Fin (Fintype.card V) ≃ V := (finCongr hlen.symm).trans hp.supportGetEquiv
    have hf_val : ∀ (k : ℕ) (hk : k < Fintype.card V), f ⟨k, hk⟩ = p.getVert k := fun k hk ↦ by
      have hk_len : k ≤ p.length := by rw [hp.length_eq]; omega
      simp only [f, Equiv.trans_apply, finCongr_apply, Walk.IsHamiltonian.supportGetEquiv_apply]
      exact p.getVert_eq_support_getElem hk_len |>.symm
    refine ⟨f, by simpa using hf_val 0 hpos, ?_, fun i ↦ ?_⟩
    · have hsub : Fintype.card V - 1 < Fintype.card V := Nat.sub_lt hpos Nat.zero_lt_one
      rw [hf_val (Fintype.card V - 1) hsub, ← hp.length_eq, p.getVert_length]
    · have hi1 : i.val < Fintype.card V := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
      have hi2 : i.val + 1 < Fintype.card V := Nat.add_lt_of_lt_sub i.isLt
      rw [hf_val i.val hi1, hf_val (i.val + 1) hi2]
      exact p.adj_getVert_succ (by rw [hp.length_eq]; exact i.isLt)
  · rintro ⟨f, hs, ht, hadj⟩
    rcases hcard : Fintype.card V with _ | k
    · rw [hcard] at hpos; exact (lt_irrefl 0 hpos).elim
    · have hks : Fintype.card V - 1 = k := by omega
      let g : Fin (k + 1) → V := fun i ↦ f ⟨i.val, by omega⟩
      have hg_adj : ∀ i : Fin k, G.Adj (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩) := fun i ↦
        hadj ⟨i.val, hks ▸ i.isLt⟩
      let w := walkOfChain G k g hg_adj
      have hw0 : g ⟨0, by omega⟩ = s := by
        dsimp only [g]; convert hs using 2
      have hwk : g ⟨k, by omega⟩ = t := by
        dsimp only [g]; convert ht using 2; exact Fin.ext hks.symm
      refine ⟨w.copy hw0 hwk, ?_⟩
      rw [Walk.isHamiltonian_copy]
      have hg_inj : Function.Injective g := fun a b hab ↦ by
        have := f.injective hab; exact Fin.ext (Fin.mk.inj this)
      have hnodup : w.support.Nodup := by
        rw [support_walkOfChain]; exact (List.nodup_finRange _).map hg_inj
      refine (Walk.IsPath.mk' hnodup).isHamiltonian_of_mem fun v ↦ ?_
      rw [support_walkOfChain, List.mem_map]
      refine ⟨⟨(f.symm v).val, by omega⟩, List.mem_finRange _, ?_⟩
      dsimp only [g]
      have hfin : (⟨(f.symm v).val, by omega⟩ : Fin (Fintype.card V)) = f.symm v := Fin.ext rfl
      rw [hfin, f.apply_symm_apply]

private lemma fin_ham_equiv_congr {m n : ℕ} (h : m = n) (hm : 0 < m) (hn : 0 < n)
    (s t : Fin n) (R : Fin n → Fin n → Prop) :
    (∃ f : Fin m ≃ Fin n,
      f ⟨0, hm⟩ = s ∧
      f ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = t ∧
      ∀ i : Fin (m - 1),
        R (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
          (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) ↔
    (∃ f : Fin n ≃ Fin n,
      f ⟨0, hn⟩ = s ∧
      f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = t ∧
      ∀ i : Fin (n - 1),
        R (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
          (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) := by
  cases h; rfl

/-- Specialized bijection characterization of `(s, t)`-Hamiltonian paths on `Fin n`. -/
theorem hasHamiltonianPathBetween_fin_iff_exists_equiv {n : ℕ}
    (G : SimpleGraph (Fin n)) (s t : Fin n) :
    G.HasHamiltonianPathBetween s t ↔
      ∃ f : Fin n ≃ Fin n,
        f ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt⟩ = s ∧
        f ⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt) Nat.zero_lt_one⟩ = t ∧
        ∀ i : Fin (n - 1),
          G.Adj (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
            (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) :=
  (hasHamiltonianPathBetween_iff_exists_equiv G s t).trans
    (fin_ham_equiv_congr (Fintype.card_fin n) _ _ s t G.Adj)

end SimpleGraph

/-! ### Section 2: Fixed-Endpoint Directed $(s, t)$-Hamiltonian Paths -/

namespace Digraph

/-- A digraph `D` has a directed `(s, t)`-Hamiltonian path if there exists a directed path
`P : List V` from `s` to `t` containing every vertex of `V`. -/
def HasDirectedHamiltonPathBetween {V : Type*} (D : Digraph V) (s t : V) : Prop :=
  ∃ P : List V, D.IsDirectedPathFromTo P s t ∧ ∀ v : V, v ∈ P

lemma hasDirectedHamiltonPathBetween_def {V : Type*} (D : Digraph V) (s t : V) :
    D.HasDirectedHamiltonPathBetween s t =
      (∃ P : List V, D.IsDirectedPathFromTo P s t ∧ ∀ v : V, v ∈ P) := rfl

@[simp, grind =]
lemma hasDirectedHamiltonPathBetween_iff {V : Type*} {D : Digraph V} {s t : V} :
    D.HasDirectedHamiltonPathBetween s t ↔
      ∃ P : List V, D.IsDirectedPathFromTo P s t ∧ ∀ v : V, v ∈ P := Iff.rfl

/-- Reversing a directed `(s, t)`-Hamiltonian path in `D` yields a directed `(t, s)`-Hamiltonian
path in the converse digraph `D.reverse`. -/
theorem HasDirectedHamiltonPathBetween.reverse {V : Type*} {D : Digraph V} {s t : V}
    (h : D.HasDirectedHamiltonPathBetween s t) :
    D.reverse.HasDirectedHamiltonPathBetween t s := by
  rcases h with ⟨P, ⟨⟨hne, hnd, hch⟩, hhd, hlst⟩, hcov⟩
  refine ⟨P.reverse, ⟨⟨List.reverse_ne_nil_iff.mpr hne, List.nodup_reverse.mpr hnd, ?_⟩, ?_, ?_⟩,
    fun v ↦ List.mem_reverse.mpr (hcov v)⟩
  · rw [List.isChain_reverse]
    exact hch.imp fun _ _ hadj ↦ hadj
  · rw [List.head?_reverse]; exact hlst
  · rw [List.getLast?_reverse]; exact hhd

/-- Converse digraph equivalence for `Digraph.HasDirectedHamiltonPathBetween`. -/
theorem hasDirectedHamiltonPathBetween_reverse_iff {V : Type*} (D : Digraph V) (s t : V) :
    D.reverse.HasDirectedHamiltonPathBetween s t ↔ D.HasDirectedHamiltonPathBetween t s :=
  ⟨fun h ↦ D.reverse_reverse ▸ h.reverse, fun h ↦ h.reverse⟩

/-- Monotonicity of directed `(s, t)`-Hamiltonian paths under spanning subdigraph inclusion. -/
theorem HasDirectedHamiltonPathBetween.mono {V : Type*} {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {s t : V} (h : D₁.HasDirectedHamiltonPathBetween s t) :
    D₂.HasDirectedHamiltonPathBetween s t :=
  let ⟨P, hP, hcov⟩ := h; ⟨P, hP.mono hle, hcov⟩

private lemma isDirectedPathFromTo_map {V W : Type*} {D : Digraph V} {E : Digraph W}
    (e : D.Iso E) {P : List V} {s t : V} (hP : D.IsDirectedPathFromTo P s t) :
    E.IsDirectedPathFromTo (P.map e) (e s) (e t) := by
  rcases hP with ⟨⟨hne, hnd, hch⟩, hhd, hlst⟩
  refine ⟨⟨mt List.map_eq_nil_iff.mp hne, hnd.map e.injective, ?_⟩, ?_, ?_⟩
  · rw [List.isChain_map]
    exact hch.imp fun _ _ h ↦ e.map_rel_iff.mpr h
  · rw [List.head?_map, hhd]; rfl
  · rw [List.getLast?_map, hlst]; rfl

/-- Digraph isomorphisms preserve directed `(s, t)`-Hamiltonian paths. -/
theorem Iso.hasDirectedHamiltonPathBetween_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (e : D.Iso E) (s t : V) :
    D.HasDirectedHamiltonPathBetween s t ↔ E.HasDirectedHamiltonPathBetween (e s) (e t) := by
  refine ⟨fun ⟨P, hP, hcov⟩ ↦ ⟨P.map e, isDirectedPathFromTo_map e hP, fun w ↦
      List.mem_map.mpr ⟨e.symm w, hcov (e.symm w), e.apply_symm_apply w⟩⟩,
    fun ⟨Q, hQ, hcov⟩ ↦ ⟨Q.map e.symm, ?_, fun v ↦
      List.mem_map.mpr ⟨e v, hcov (e v), e.symm_apply_apply v⟩⟩⟩
  have hmap := isDirectedPathFromTo_map e.symm hQ
  simpa using hmap

/-- Bijection characterization of directed `(s, t)`-Hamiltonian paths in finite digraphs. -/
theorem hasDirectedHamiltonPathBetween_iff_exists_equiv {V : Type*} [Fintype V]
    (D : Digraph V) (s t : V) :
    D.HasDirectedHamiltonPathBetween s t ↔
      ∃ f : Fin (Fintype.card V) ≃ V,
        f ⟨0, Fintype.card_pos_iff.mpr ⟨s⟩⟩ = s ∧
        f ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨s⟩) Nat.zero_lt_one⟩ = t ∧
        ∀ i : Fin (Fintype.card V - 1),
          D.Adj (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
            (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  constructor
  · rintro ⟨P, ⟨⟨hne, hnd, hch⟩, hhd, hlst⟩, hcov⟩
    have hcnt : ∀ v : V, P.count v = 1 := fun v ↦
      le_antisymm (List.nodup_iff_count_le_one.mp hnd v) (List.count_pos_iff.mpr (hcov v))
    let eP := P.getEquivOfForallCountEqOne hcnt
    have hlen : P.length = Fintype.card V :=
      (Fintype.card_fin P.length).symm.trans (Fintype.card_congr eP)
    let f : Fin (Fintype.card V) ≃ V := (finCongr hlen.symm).trans eP
    have hf_val : ∀ (k : ℕ) (hk : k < Fintype.card V),
        f ⟨k, hk⟩ = P[k]'(hlen ▸ hk) := fun _ _ ↦ rfl
    have hPpos : 0 < P.length := List.length_pos_iff.mpr hne
    refine ⟨f, ?_, ?_, fun i ↦ ?_⟩
    · rw [hf_val 0 hpos]
      have h0 : P[0]? = some s := by rw [← List.head?_eq_getElem?]; exact hhd
      rw [List.getElem?_eq_getElem hPpos, Option.some.injEq] at h0
      exact h0
    · have hsub : Fintype.card V - 1 < Fintype.card V := Nat.sub_lt hpos Nat.zero_lt_one
      rw [hf_val (Fintype.card V - 1) hsub]
      have hlast : P[P.length - 1]? = some t := by
        rw [← List.getLast?_eq_getElem?]; exact hlst
      rw [List.getElem?_eq_getElem (Nat.sub_lt hPpos Nat.zero_lt_one), Option.some.injEq] at hlast
      rw [← hlast]
      congr 1
      omega
    · have hi1 : i.val < Fintype.card V := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
      have hi2 : i.val + 1 < Fintype.card V := Nat.add_lt_of_lt_sub i.isLt
      rw [hf_val i.val hi1, hf_val (i.val + 1) hi2]
      exact (List.isChain_iff_getElem.mp hch) i.val (by omega)
  · rintro ⟨f, hs, ht, hadj⟩
    let P : List V := (List.finRange (Fintype.card V)).map f
    have hPlen : P.length = Fintype.card V := by simp [P]
    have hPpos : 0 < P.length := by rw [hPlen]; exact hpos
    have hPne : P ≠ [] := List.length_pos_iff.mp hPpos
    refine ⟨P, ⟨⟨hPne, (List.nodup_finRange _).map f.injective, ?_⟩, ?_, ?_⟩, fun v ↦ ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      have h1 : i < Fintype.card V := by omega
      have h2 : i + 1 < Fintype.card V := by omega
      have hlt : i < Fintype.card V - 1 := by omega
      simpa [P] using hadj ⟨i, hlt⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hPpos]
      simpa [P] using hs
    · rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (Nat.sub_lt hPpos Nat.zero_lt_one)]
      simp only [P, List.getElem_map, List.getElem_finRange]
      congr 1
      rw [← ht]
      exact congrArg f (Fin.ext (by simp))
    · exact List.mem_map.mpr ⟨f.symm v, List.mem_finRange _, f.apply_symm_apply v⟩

private lemma fin_dirham_equiv_congr {m n : ℕ} (h : m = n) (hm : 0 < m) (hn : 0 < n)
    (s t : Fin n) (R : Fin n → Fin n → Prop) :
    (∃ f : Fin m ≃ Fin n,
      f ⟨0, hm⟩ = s ∧
      f ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = t ∧
      ∀ i : Fin (m - 1),
        R (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
          (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) ↔
    (∃ f : Fin n ≃ Fin n,
      f ⟨0, hn⟩ = s ∧
      f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = t ∧
      ∀ i : Fin (n - 1),
        R (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
          (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) := by
  cases h; rfl

/-- Specialized bijection characterization of directed `(s, t)`-Hamiltonian paths on `Fin n`. -/
theorem hasDirectedHamiltonPathBetween_fin_iff_exists_equiv {n : ℕ}
    (D : Digraph (Fin n)) (s t : Fin n) :
    D.HasDirectedHamiltonPathBetween s t ↔
      ∃ f : Fin n ≃ Fin n,
        f ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt⟩ = s ∧
        f ⟨n - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt) Nat.zero_lt_one⟩ = t ∧
        ∀ i : Fin (n - 1),
          D.Adj (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
            (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) :=
  (hasDirectedHamiltonPathBetween_iff_exists_equiv D s t).trans
    (fin_dirham_equiv_congr (Fintype.card_fin n) _ _ s t D.Adj)

end Digraph

/-! ### Section 3: Canonical Carriers, Bit-String Encodings, and Decision Languages -/

namespace Computability

private lemma getD_append_add {α : Type*} (L₁ L₂ : List α) (k : ℕ) (d : α) :
    (L₁ ++ L₂).getD (L₁.length + k) d = L₂.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private lemma getD_append_lt {α : Type*} (L₁ L₂ : List α) {k : ℕ} (hk : k < L₁.length) (d : α) :
    (L₁ ++ L₂).getD k d = L₁.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- One-hot Boolean vector of length `n` with `true` at position `k` and `false` elsewhere. -/
def oneHotBits (n k : ℕ) : List Bool :=
  (List.range n).map fun i ↦ decide (i = k)

lemma oneHotBits_def (n k : ℕ) :
    oneHotBits n k = (List.range n).map fun i ↦ decide (i = k) := rfl

@[simp]
lemma length_oneHotBits (n k : ℕ) : (oneHotBits n k).length = n := by
  simp [oneHotBits]

lemma getD_oneHotBits {n k i : ℕ} (hi : i < n) :
    (oneHotBits n k).getD i false = decide (i = k) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
  simp [oneHotBits]

private lemma oneHotBits_inj {n k₁ k₂ : ℕ} (hk₁ : k₁ < n)
    (h : oneHotBits n k₁ = oneHotBits n k₂) : k₁ = k₂ := by
  have hg := congrArg (fun L : List Bool ↦ L.getD k₁ false) h
  rw [getD_oneHotBits hk₁, getD_oneHotBits hk₁, decide_eq_true rfl] at hg
  exact of_decide_eq_true hg.symm

/-- Canonical carrier of finite directed graphs on `Fin n`. -/
structure FinDigraph where
  /-- Number of vertices. -/
  n : ℕ
  /-- Directed adjacency relation on `Fin n`. -/
  digraph : Digraph (Fin n)

/-- Extensionality for `Computability.FinDigraph`. -/
@[ext] theorem FinDigraph.ext {I₁ I₂ : FinDigraph}
    (hn : I₁.n = I₂.n) (hd : HEq I₁.digraph I₂.digraph) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hd; subst hn; cases hd; rfl

/-- Canonical row-major $n \times n$ adjacency-matrix bit-string encoding of `I : FinDigraph`. -/
noncomputable def encodeFinDigraph (I : FinDigraph) : List Bool :=
  let _ := Classical.decRel I.digraph.Adj
  (List.finRange I.n).flatMap fun i ↦
    (List.finRange I.n).map fun j ↦ decide (I.digraph.Adj i j)

lemma encodeFinDigraph_def (I : FinDigraph) :
    encodeFinDigraph I =
      (let _ := Classical.decRel I.digraph.Adj
       (List.finRange I.n).flatMap fun i ↦
         (List.finRange I.n).map fun j ↦ decide (I.digraph.Adj i j)) := rfl

@[simp, grind =]
lemma length_encodeFinDigraph (I : FinDigraph) : (encodeFinDigraph I).length = I.n * I.n := by
  simp [encodeFinDigraph, List.length_flatMap, List.sum_replicate]

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinDigraph_getD_entry (I : FinDigraph) (i j : Fin I.n) :
    (encodeFinDigraph I).getD (i.val * I.n + j.val) false =
      let _ := Classical.decRel I.digraph.Adj; decide (I.digraph.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, encodeFinDigraph_def]
  rw [getElem?_flatMap_const (m := I.n) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

/-- `encodeFinDigraph` is injective on `FinDigraph`. -/
theorem encodeFinDigraph_injective : Function.Injective encodeFinDigraph := by
  rintro ⟨n₁, D₁⟩ ⟨n₂, D₂⟩ h
  have hlen : n₁ * n₁ = n₂ * n₂ := by simpa [length_encodeFinDigraph] using congrArg List.length h
  have hn : n₁ = n₂ := by nlinarith
  subst hn
  refine FinDigraph.ext rfl (heq_of_eq ?_)
  ext i j
  have hg := congrArg (fun L : List Bool ↦ L.getD (i.val * n₁ + j.val) false) h
  rw [encodeFinDigraph_getD_entry ⟨n₁, D₁⟩ i j, encodeFinDigraph_getD_entry ⟨n₁, D₂⟩ i j] at hg
  classical
  simpa using congrArg (· = true) hg

/-- Canonical carrier for the Directed $(s, t)$-Hamiltonian Path decision problem. -/
structure DirHamSTInstance where
  /-- Number of vertices. -/
  n : ℕ
  /-- Underlying directed graph on `Fin n`. -/
  digraph : Digraph (Fin n)
  /-- Designated start vertex `s`. -/
  source : Fin n
  /-- Designated end vertex `t`. -/
  target : Fin n

/-- Extensionality for `Computability.DirHamSTInstance`. -/
@[ext] theorem DirHamSTInstance.ext {I₁ I₂ : DirHamSTInstance}
    (hn : I₁.n = I₂.n) (hd : HEq I₁.digraph I₂.digraph)
    (hs : HEq I₁.source I₂.source) (ht : HEq I₁.target I₂.target) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hd hs ht; subst hn; cases hd; cases hs; cases ht; rfl

/-- Canonical bit-string encoding of `I : DirHamSTInstance`, concatenating the `n`-bit one-hot
indicators of `source` and `target` with the `n × n` row-major adjacency matrix of `digraph`. -/
noncomputable def encodeDirHamST (I : DirHamSTInstance) : List Bool :=
  oneHotBits I.n I.source.val ++ oneHotBits I.n I.target.val ++ encodeFinDigraph ⟨I.n, I.digraph⟩

lemma encodeDirHamST_def (I : DirHamSTInstance) :
    encodeDirHamST I =
      oneHotBits I.n I.source.val ++ oneHotBits I.n I.target.val ++
        encodeFinDigraph ⟨I.n, I.digraph⟩ := rfl

@[simp, grind =]
lemma length_encodeDirHamST (I : DirHamSTInstance) :
    (encodeDirHamST I).length = I.n * I.n + 2 * I.n := by
  simp only [encodeDirHamST_def, List.length_append, length_oneHotBits, length_encodeFinDigraph]
  omega

/-- `encodeDirHamST` is injective on `DirHamSTInstance`. -/
theorem encodeDirHamST_injective : Function.Injective encodeDirHamST := by
  rintro ⟨n₁, D₁, s₁, t₁⟩ ⟨n₂, D₂, s₂, t₂⟩ h
  have hlen : n₁ * n₁ + 2 * n₁ = n₂ * n₂ + 2 * n₂ := by
    simpa [length_encodeDirHamST] using congrArg List.length h
  have hsq : (n₁ + 1) * (n₁ + 1) = (n₂ + 1) * (n₂ + 1) := by linarith
  have hn : n₁ = n₂ := by nlinarith
  subst hn
  rw [encodeDirHamST_def, encodeDirHamST_def, List.append_assoc, List.append_assoc] at h
  obtain ⟨hs_bits, hrest⟩ := List.append_inj h (by simp)
  obtain ⟨ht_bits, hmat⟩ := List.append_inj hrest (by simp)
  have hs : s₁ = s₂ := Fin.ext (oneHotBits_inj s₁.isLt hs_bits)
  have ht : t₁ = t₂ := Fin.ext (oneHotBits_inj t₁.isLt ht_bits)
  have hD : (⟨n₁, D₁⟩ : FinDigraph) = ⟨n₁, D₂⟩ := encodeFinDigraph_injective hmat
  cases hD; subst hs; subst ht; rfl

/-- Reading bit `i < I.n` of `encodeDirHamST I` tests whether `i = I.source.1`. -/
lemma getD_encodeDirHamST_source (I : DirHamSTInstance) {i : ℕ} (hi : i < I.n) :
    (encodeDirHamST I).getD i false = decide (i = I.source.val) := by
  rw [encodeDirHamST_def, List.append_assoc,
    getD_append_lt _ _ (by simpa using hi), getD_oneHotBits hi]

/-- Reading bit `I.n + i` (`i < I.n`) of `encodeDirHamST I` tests whether `i = I.target.1`. -/
lemma getD_encodeDirHamST_target (I : DirHamSTInstance) {i : ℕ} (hi : i < I.n) :
    (encodeDirHamST I).getD (I.n + i) false = decide (i = I.target.val) := by
  rw [encodeDirHamST_def, getD_append_lt _ _ (by simp; omega)]
  have hadd := getD_append_add (oneHotBits I.n I.source.val) (oneHotBits I.n I.target.val) i false
  rw [length_oneHotBits] at hadd
  rw [hadd, getD_oneHotBits hi]

/-- Reading bit `2 * I.n + (i * I.n + j)` (`i, j < I.n`) of `encodeDirHamST I` extracts
`decide (I.digraph.Adj ⟨i, hi⟩ ⟨j, hj⟩)`. -/
lemma getD_encodeDirHamST_adj (I : DirHamSTInstance) {i j : ℕ} (hi : i < I.n) (hj : j < I.n) :
    (encodeDirHamST I).getD (2 * I.n + (i * I.n + j)) false =
      let _ := Classical.decRel I.digraph.Adj
      decide (I.digraph.Adj ⟨i, hi⟩ ⟨j, hj⟩) := by
  have hlen : (oneHotBits I.n I.source.val ++ oneHotBits I.n I.target.val).length = 2 * I.n := by
    simp; omega
  rw [encodeDirHamST_def, ← hlen, getD_append_add,
    encodeFinDigraph_getD_entry ⟨I.n, I.digraph⟩ ⟨i, hi⟩ ⟨j, hj⟩]

/-- Canonical Directed $(s, t)$-Hamiltonian Path decision language. -/
def dirHamSTLanguage : Set DirHamSTInstance :=
  {I | I.digraph.HasDirectedHamiltonPathBetween I.source I.target}

lemma dirHamSTLanguage_def :
    dirHamSTLanguage =
      {I : DirHamSTInstance | I.digraph.HasDirectedHamiltonPathBetween I.source I.target} := rfl

@[simp, grind =]
lemma mem_dirHamSTLanguage_iff {I : DirHamSTInstance} :
    I ∈ dirHamSTLanguage ↔ I.digraph.HasDirectedHamiltonPathBetween I.source I.target := Iff.rfl

/-- Canonical carrier for the Undirected $(s, t)$-Hamiltonian Path decision problem. -/
structure HamSTInstance where
  /-- Number of vertices. -/
  n : ℕ
  /-- Underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- Designated start vertex `s`. -/
  source : Fin n
  /-- Designated end vertex `t`. -/
  target : Fin n

/-- Extensionality for `Computability.HamSTInstance`. -/
@[ext] theorem HamSTInstance.ext {I₁ I₂ : HamSTInstance}
    (hn : I₁.n = I₂.n) (hg : HEq I₁.graph I₂.graph)
    (hs : HEq I₁.source I₂.source) (ht : HEq I₁.target I₂.target) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hn hg hs ht; subst hn; cases hg; cases hs; cases ht; rfl

/-- Canonical bit-string encoding of `I : HamSTInstance`, concatenating the `n`-bit one-hot
indicators of `source` and `target` with `SimpleGraph.encodeFinGraph ⟨I.n, I.graph⟩`. -/
noncomputable def encodeHamST (I : HamSTInstance) : List Bool :=
  oneHotBits I.n I.source.val ++ oneHotBits I.n I.target.val ++
    SimpleGraph.encodeFinGraph ⟨I.n, I.graph⟩

lemma encodeHamST_def (I : HamSTInstance) :
    encodeHamST I =
      oneHotBits I.n I.source.val ++ oneHotBits I.n I.target.val ++
        SimpleGraph.encodeFinGraph ⟨I.n, I.graph⟩ := rfl

@[simp, grind =]
lemma length_encodeHamST (I : HamSTInstance) :
    (encodeHamST I).length = I.n * I.n + 2 * I.n := by
  simp only [encodeHamST_def, List.length_append, length_oneHotBits,
    SimpleGraph.length_encodeFinGraph]
  omega

/-- `encodeHamST` is injective on `HamSTInstance`. -/
theorem encodeHamST_injective : Function.Injective encodeHamST := by
  rintro ⟨n₁, G₁, s₁, t₁⟩ ⟨n₂, G₂, s₂, t₂⟩ h
  have hlen : n₁ * n₁ + 2 * n₁ = n₂ * n₂ + 2 * n₂ := by
    simpa [length_encodeHamST] using congrArg List.length h
  have hsq : (n₁ + 1) * (n₁ + 1) = (n₂ + 1) * (n₂ + 1) := by linarith
  have hn : n₁ = n₂ := by nlinarith
  subst hn
  rw [encodeHamST_def, encodeHamST_def, List.append_assoc, List.append_assoc] at h
  obtain ⟨hs_bits, hrest⟩ := List.append_inj h (by simp)
  obtain ⟨ht_bits, hmat⟩ := List.append_inj hrest (by simp)
  have hs : s₁ = s₂ := Fin.ext (oneHotBits_inj s₁.isLt hs_bits)
  have ht : t₁ = t₂ := Fin.ext (oneHotBits_inj t₁.isLt ht_bits)
  have hG : (⟨n₁, G₁⟩ : SimpleGraph.FinGraph) = ⟨n₁, G₂⟩ :=
    SimpleGraph.encodeFinGraph_injective hmat
  cases hG; subst hs; subst ht; rfl

/-- Reading bit `i < I.n` of `encodeHamST I` tests whether `i = I.source.1`. -/
lemma getD_encodeHamST_source (I : HamSTInstance) {i : ℕ} (hi : i < I.n) :
    (encodeHamST I).getD i false = decide (i = I.source.val) := by
  rw [encodeHamST_def, List.append_assoc,
    getD_append_lt _ _ (by simpa using hi), getD_oneHotBits hi]

/-- Reading bit `I.n + i` (`i < I.n`) of `encodeHamST I` tests whether `i = I.target.1`. -/
lemma getD_encodeHamST_target (I : HamSTInstance) {i : ℕ} (hi : i < I.n) :
    (encodeHamST I).getD (I.n + i) false = decide (i = I.target.val) := by
  rw [encodeHamST_def, getD_append_lt _ _ (by simp; omega)]
  have hadd := getD_append_add (oneHotBits I.n I.source.val) (oneHotBits I.n I.target.val) i false
  rw [length_oneHotBits] at hadd
  rw [hadd, getD_oneHotBits hi]

/-- Reading bit `2 * I.n + (i * I.n + j)` (`i, j < I.n`) of `encodeHamST I` extracts
`decide (I.graph.Adj ⟨i, hi⟩ ⟨j, hj⟩)`. -/
lemma getD_encodeHamST_adj (I : HamSTInstance) {i j : ℕ} (hi : i < I.n) (hj : j < I.n) :
    (encodeHamST I).getD (2 * I.n + (i * I.n + j)) false =
      let _ := Classical.decRel I.graph.Adj
      decide (I.graph.Adj ⟨i, hi⟩ ⟨j, hj⟩) := by
  have hlen : (oneHotBits I.n I.source.val ++ oneHotBits I.n I.target.val).length = 2 * I.n := by
    simp; omega
  rw [encodeHamST_def, ← hlen, getD_append_add,
    encodeFinGraph_getD_entry ⟨I.n, I.graph⟩ ⟨i, hi⟩ ⟨j, hj⟩]

/-- Canonical Undirected $(s, t)$-Hamiltonian Path decision language. -/
def hamSTLanguage : Set HamSTInstance :=
  {I | I.graph.HasHamiltonianPathBetween I.source I.target}

lemma hamSTLanguage_def :
    hamSTLanguage =
      {I : HamSTInstance | I.graph.HasHamiltonianPathBetween I.source I.target} := rfl

@[simp, grind =]
lemma mem_hamSTLanguage_iff {I : HamSTInstance} :
    I ∈ hamSTLanguage ↔ I.graph.HasHamiltonianPathBetween I.source I.target := Iff.rfl

/-! ### Section 4: Polynomial-Time Extractors and Unconditional $\mathrm{NP}$ Membership -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma computableInPolyTime_extractOneHot {α : Type} (enc : α → List Bool)
    (numV off idx : α → ℕ)
    (hnum : ComputableInPolyTime enc unaryUnit numV)
    (hoff : ComputableInPolyTime enc unaryUnit off)
    (hle_len : ∀ x, numV x ≤ (enc x).length)
    (hidx_lt : ∀ x, idx x < numV x)
    (hbit : ∀ x i, i < numV x → (enc x).getD (off x + i) false = decide (i = idx x)) :
    ComputableInPolyTime enc unaryUnit idx := by
  have hencId : ComputableInPolyTime enc (id : List Bool → List Bool) enc :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦
    if (enc p.1.1).getD (off p.1.1 + p.1.2) false then List.replicate p.1.2 true else p.2
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite
      (pgetD ((pfst.comp pfst).comp hencId)
        (padd ((pfst.comp pfst).comp hoff) (pfst.comp psnd)))
      (((pfst.comp psnd).prodMk (pconst true)).comp computableInPolyTime_list_replicate)
      psnd
  have hinv : ∀ x k, k ≤ numV x →
      iterUnary step (fun _ ↦ []) x k =
        if idx x < k then List.replicate (idx x) true else [] := fun x k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ]
      dsimp only [step]
      rw [ih (by omega), hbit x k (by omega)]
      by_cases hkx : k = idx x
      · subst hkx; simp
      · have hlt_iff : (idx x < k + 1) ↔ (idx x < k) := by omega
        simp [hkx, hlt_iff]
  have hiter := hnum.iterate_unary (pconst []) hstep Polynomial.X fun x j hj ↦ by
    rw [hinv x j hj]
    split_ifs
    · simp only [List.length_replicate, Polynomial.eval_X]
      exact (hidx_lt x).le.trans (hle_len x)
    · simp
  exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun x ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [hinv x (numV x) le_rfl, ite_eq_left (hidx_lt x), List.length_replicate]

/-- Extracting `I.n` (in unary) from `encodeDirHamST I` is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_dirHamST :
    ComputableInPolyTime encodeDirHamST unaryUnit (fun I ↦ I.n) :=
  (psub (((computableInPolyTime_length encodeDirHamST).comp
    computableInPolyTime_succ_unary).comp computableInPolyTime_isqrt_unary)
    (pconst 1)).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [length_encodeDirHamST, Nat.succ_eq_add_one,
        show I.n * I.n + 2 * I.n + 1 = (I.n + 1) * (I.n + 1) by ring,
        Nat.sqrt_eq, Nat.add_sub_cancel]

/-- Extracting `I.source.1` (in unary) from `encodeDirHamST I` is computable in polynomial time. -/
theorem computableInPolyTime_source_dirHamST :
    ComputableInPolyTime encodeDirHamST unaryUnit (fun I ↦ I.source.val) :=
  computableInPolyTime_extractOneHot encodeDirHamST (fun I ↦ I.n) (fun _ ↦ 0) (fun I ↦ I.source.val)
    computableInPolyTime_numVertices_dirHamST (pconst 0)
    (fun I ↦ by rw [length_encodeDirHamST]; nlinarith)
    (fun I ↦ I.source.isLt)
    (fun I i hi ↦ by rw [Nat.zero_add]; exact getD_encodeDirHamST_source I hi)

/-- Extracting `I.target.1` (in unary) from `encodeDirHamST I` is computable in polynomial time. -/
theorem computableInPolyTime_target_dirHamST :
    ComputableInPolyTime encodeDirHamST unaryUnit (fun I ↦ I.target.val) :=
  computableInPolyTime_extractOneHot encodeDirHamST (fun I ↦ I.n) (fun I ↦ I.n)
      (fun I ↦ I.target.val)
    computableInPolyTime_numVertices_dirHamST computableInPolyTime_numVertices_dirHamST
    (fun I ↦ by rw [length_encodeDirHamST]; nlinarith)
    (fun I ↦ I.target.isLt)
    (fun I i hi ↦ getD_encodeDirHamST_target I hi)

/-- Extracting the directed adjacency bit `(I, (u, v)) ↦ decide (I.digraph.Adj u v)` for
`u, v < I.n` from `encodeDirHamST I` is computable in polynomial time. -/
theorem computableInPolyTime_adj_dirHamST :
    ComputableInPolyTime (encodeProdList encodeDirHamST (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : DirHamSTInstance × ℕ × ℕ ↦
        (encodeDirHamST q.1).getD (2 * q.1.n + (q.2.1 * q.1.n + q.2.2)) false) := by
  have henc : ComputableInPolyTime
      (encodeProdList encodeDirHamST (encodeProdList unaryUnit unaryUnit))
      (id : List Bool → List Bool) (fun q : DirHamSTInstance × ℕ × ℕ ↦ encodeDirHamST q.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn : ComputableInPolyTime
      (encodeProdList encodeDirHamST (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun q : DirHamSTInstance × ℕ × ℕ ↦ q.1.n) :=
    pfst.comp computableInPolyTime_numVertices_dirHamST
  exact pgetD henc (padd (pmul (pconst 2) hn) (padd (pmul (psnd.comp pfst) hn) (psnd.comp psnd)))

/-- Extracting `I.n` (in unary) from `encodeHamST I` is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_hamST :
    ComputableInPolyTime encodeHamST unaryUnit (fun I ↦ I.n) :=
  (psub (((computableInPolyTime_length encodeHamST).comp
    computableInPolyTime_succ_unary).comp computableInPolyTime_isqrt_unary)
    (pconst 1)).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [length_encodeHamST, Nat.succ_eq_add_one,
        show I.n * I.n + 2 * I.n + 1 = (I.n + 1) * (I.n + 1) by ring,
        Nat.sqrt_eq, Nat.add_sub_cancel]

/-- Extracting `I.source.1` (in unary) from `encodeHamST I` is computable in polynomial time. -/
theorem computableInPolyTime_source_hamST :
    ComputableInPolyTime encodeHamST unaryUnit (fun I ↦ I.source.val) :=
  computableInPolyTime_extractOneHot encodeHamST (fun I ↦ I.n) (fun _ ↦ 0) (fun I ↦ I.source.val)
    computableInPolyTime_numVertices_hamST (pconst 0)
    (fun I ↦ by rw [length_encodeHamST]; nlinarith)
    (fun I ↦ I.source.isLt)
    (fun I i hi ↦ by rw [Nat.zero_add]; exact getD_encodeHamST_source I hi)

/-- Extracting `I.target.1` (in unary) from `encodeHamST I` is computable in polynomial time. -/
theorem computableInPolyTime_target_hamST :
    ComputableInPolyTime encodeHamST unaryUnit (fun I ↦ I.target.val) :=
  computableInPolyTime_extractOneHot encodeHamST (fun I ↦ I.n) (fun I ↦ I.n) (fun I ↦ I.target.val)
    computableInPolyTime_numVertices_hamST computableInPolyTime_numVertices_hamST
    (fun I ↦ by rw [length_encodeHamST]; nlinarith)
    (fun I ↦ I.target.isLt)
    (fun I i hi ↦ getD_encodeHamST_target I hi)

/-- Extracting the undirected adjacency bit `(I, (u, v)) ↦ decide (I.graph.Adj u v)` for
`u, v < I.n` from `encodeHamST I` is computable in polynomial time. -/
theorem computableInPolyTime_adj_hamST :
    ComputableInPolyTime (encodeProdList encodeHamST (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : HamSTInstance × ℕ × ℕ ↦
        (encodeHamST q.1).getD (2 * q.1.n + (q.2.1 * q.1.n + q.2.2)) false) := by
  have henc : ComputableInPolyTime
      (encodeProdList encodeHamST (encodeProdList unaryUnit unaryUnit))
      (id : List Bool → List Bool) (fun q : HamSTInstance × ℕ × ℕ ↦ encodeHamST q.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn : ComputableInPolyTime
      (encodeProdList encodeHamST (encodeProdList unaryUnit unaryUnit))
      unaryUnit (fun q : HamSTInstance × ℕ × ℕ ↦ q.1.n) :=
    pfst.comp computableInPolyTime_numVertices_hamST
  exact pgetD henc (padd (pmul (pconst 2) hn) (padd (pmul (psnd.comp pfst) hn) (psnd.comp psnd)))

private lemma count_range_fin_eq {n : ℕ} (p : Fin n → Bool) :
    ((List.range n).filter (fun k ↦ if hk : k < n then p ⟨k, hk⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun k ↦ p k = true)).card := by
  have h1 : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun k ↦ p k = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1; ext x; simp
  rw [← h1]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun k _ ↦ by simp [k.isLt]

private lemma count_range_eq_one_of_fin {n : ℕ} (a : Fin n) :
    ((List.range n).filter (fun k ↦ decide (a.val = k))).length = 1 := by
  let p : Fin n → Bool := fun k ↦ decide (a = k)
  have hcongr : (List.range n).filter (fun k ↦ decide (a.val = k)) =
      (List.range n).filter (fun k ↦ if hk : k < n then p ⟨k, hk⟩ else false) :=
    List.filter_congr fun k hk ↦ by
      have hkn : k < n := List.mem_range.mp hk
      simp [p, hkn, Fin.ext_iff]
  rw [hcongr, count_range_fin_eq]
  have hflt : (Finset.univ : Finset (Fin n)).filter (fun k ↦ p k = true) = {a} := by
    ext k; simp [p, eq_comm]
  rw [hflt, Finset.card_singleton]

private lemma permMatrix_witness_iff {n : ℕ} (hn : 0 < n) (s t : Fin n)
    (R : Fin n → Fin n → Prop) [DecidableRel R] :
    (∃ f : Fin n ≃ Fin n,
        f ⟨0, hn⟩ = s ∧
        f ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = t ∧
        ∀ i : Fin (n - 1),
          R (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩)
            (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)) ↔
      ∃ w : List Bool, w.length ≤ n * n + 2 * n ∧
        (∀ i < n, ((List.range n).filter (fun u ↦ w.getD (i * n + u) false)).length = 1) ∧
        (∀ u < n, ((List.range n).filter (fun i ↦ w.getD (i * n + u) false)).length = 1) ∧
        w.getD s.val false = true ∧
        w.getD ((n - 1) * n + t.val) false = true ∧
        (∀ i < n - 1, ∀ u (hu : u < n) v (hv : v < n),
          !(w.getD (i * n + u) false && w.getD ((i + 1) * n + v) false) ||
            decide (R ⟨u, hu⟩ ⟨v, hv⟩) = true) := by
  constructor
  · rintro ⟨f, hs, ht, hR⟩
    let row : ℕ → List Bool := fun i ↦
      if hi : i < n then (List.range n).map fun u ↦ decide ((f ⟨i, hi⟩).val = u)
      else List.replicate n false
    have hrow_len : ∀ i, (row i).length = n := fun i ↦ by
      by_cases hi : i < n <;> simp [row, hi]
    let w : List Bool := (List.range n).flatMap row
    have hw_len : w.length = n * n := by
      rw [List.length_flatMap, List.map_congr_left fun i _ ↦ hrow_len i, List.map_const',
        List.length_range, List.sum_replicate, smul_eq_mul, mul_comm]
    have hw_get : ∀ {i u : ℕ} (hi : i < n) (hu : u < n),
        w.getD (i * n + u) false = decide ((f ⟨i, hi⟩).val = u) := fun {i u} hi hu ↦ by
      dsimp only [w]
      rw [List.getD_eq_getElem?_getD, getElem?_flatMap_const hrow_len (List.range n) i u hu]
      simp [row, hi, hu]
    refine ⟨w, by omega, fun i hi ↦ ?_, fun u hu ↦ ?_, ?_, ?_, fun i hi u hu v hv ↦ ?_⟩
    · have hcongr : (List.range n).filter (fun u ↦ w.getD (i * n + u) false) =
          (List.range n).filter (fun u ↦ decide ((f ⟨i, hi⟩).val = u)) :=
        List.filter_congr fun u hu ↦ hw_get hi (List.mem_range.mp hu)
      rw [hcongr]
      exact count_range_eq_one_of_fin (f ⟨i, hi⟩)
    · have hcongr : (List.range n).filter (fun i ↦ w.getD (i * n + u) false) =
          (List.range n).filter (fun i ↦ decide ((f.symm ⟨u, hu⟩).val = i)) :=
        List.filter_congr fun i hi ↦ by
          have hin : i < n := List.mem_range.mp hi
          rw [hw_get hin hu]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · intro heq
            have hfeq : f ⟨i, hin⟩ = ⟨u, hu⟩ := Fin.ext heq
            exact congrArg Fin.val ((f.symm_apply_eq).mpr hfeq.symm)
          · intro heq
            have hfin : (⟨i, hin⟩ : Fin n) = f.symm ⟨u, hu⟩ := Fin.ext heq.symm
            rw [hfin, f.apply_symm_apply]
      rw [hcongr]
      exact count_range_eq_one_of_fin (f.symm ⟨u, hu⟩)
    · have h0 := hw_get hn s.isLt
      rw [Nat.zero_mul, Nat.zero_add, hs] at h0
      simpa using h0
    · have hsub : n - 1 < n := Nat.sub_lt hn Nat.zero_lt_one
      have h1 := hw_get hsub t.isLt
      rw [ht] at h1
      simpa using h1
    · have hi1 : i < n := by omega
      have hi2 : i + 1 < n := by omega
      rw [hw_get hi1 hu, hw_get hi2 hv]
      by_cases h1 : (f ⟨i, hi1⟩).val = u <;> by_cases h2 : (f ⟨i + 1, hi2⟩).val = v
      · have hu' : (⟨u, hu⟩ : Fin n) = f ⟨i, hi1⟩ := Fin.ext h1.symm
        have hv' : (⟨v, hv⟩ : Fin n) = f ⟨i + 1, hi2⟩ := Fin.ext h2.symm
        rw [hu', hv']
        simp [hR ⟨i, hi⟩]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  · rintro ⟨w, _, hrow, hcol, hsrc, htgt, hedge⟩
    have hrow_card : ∀ i : Fin n,
        ((Finset.univ : Finset (Fin n)).filter
          (fun u ↦ w.getD (i.val * n + u.val) false = true)).card = 1 := fun i ↦ by
      let p : Fin n → Bool := fun u ↦ w.getD (i.val * n + u.val) false
      rw [← count_range_fin_eq p]
      have hcongr : (List.range n).filter (fun k ↦ if hk : k < n then p ⟨k, hk⟩ else false) =
          (List.range n).filter (fun u ↦ w.getD (i.val * n + u) false) :=
        List.filter_congr fun u hu ↦ by simp [p, List.mem_range.mp hu]
      rw [hcongr]
      exact hrow i.val i.isLt
    have hcol_card : ∀ u : Fin n,
        ((Finset.univ : Finset (Fin n)).filter
          (fun i ↦ w.getD (i.val * n + u.val) false = true)).card = 1 := fun u ↦ by
      let p : Fin n → Bool := fun i ↦ w.getD (i.val * n + u.val) false
      rw [← count_range_fin_eq p]
      have hcongr : (List.range n).filter (fun k ↦ if hk : k < n then p ⟨k, hk⟩ else false) =
          (List.range n).filter (fun i ↦ w.getD (i * n + u.val) false) :=
        List.filter_congr fun i hi ↦ by simp [p, List.mem_range.mp hi]
      rw [hcongr]
      exact hcol u.val u.isLt
    let fFun : Fin n → Fin n := fun i ↦ Classical.choose (Finset.card_eq_one.mp (hrow_card i))
    have hfSpec : ∀ i u : Fin n, w.getD (i.val * n + u.val) false = true ↔ fFun i = u :=
        fun i u ↦ by
      have hsng := Classical.choose_spec (Finset.card_eq_one.mp (hrow_card i))
      have hmem : u ∈ (Finset.univ : Finset (Fin n)).filter
          (fun v ↦ w.getD (i.val * n + v.val) false = true) ↔
          w.getD (i.val * n + u.val) false = true := by simp
      rw [← hmem, hsng, Finset.mem_singleton, eq_comm]
    have hfInj : Function.Injective fFun := fun i₁ i₂ heq ↦ by
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hcol_card (fFun i₁))
      have h1 : i₁ ∈ (Finset.univ : Finset (Fin n)).filter
          (fun i ↦ w.getD (i.val * n + (fFun i₁).val) false = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfSpec i₁ (fFun i₁)).mpr rfl⟩
      have h2 : i₂ ∈ (Finset.univ : Finset (Fin n)).filter
          (fun i ↦ w.getD (i.val * n + (fFun i₁).val) false = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfSpec i₂ (fFun i₁)).mpr heq.symm⟩
      rw [hi₀, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    let f : Fin n ≃ Fin n :=
      Equiv.ofBijective fFun ((Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hfInj, rfl⟩)
    refine ⟨f, ?_, ?_, fun i ↦ ?_⟩
    · exact (hfSpec ⟨0, hn⟩ s).mp (by simpa using hsrc)
    · exact (hfSpec ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ t).mp htgt
    · have hi1 : i.val < n := Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
      have hi2 : i.val + 1 < n := Nat.add_lt_of_lt_sub i.isLt
      let u := f ⟨i.val, hi1⟩
      let v := f ⟨i.val + 1, hi2⟩
      have huw : w.getD (i.val * n + u.val) false = true := (hfSpec ⟨i.val, hi1⟩ u).mpr rfl
      have hvw : w.getD ((i.val + 1) * n + v.val) false = true :=
          (hfSpec ⟨i.val + 1, hi2⟩ v).mpr rfl
      have hdec := hedge i.val i.isLt u u.isLt v v.isLt
      rw [huw, hvw] at hdec
      exact of_decide_eq_true (by simpa using hdec)

private lemma inNP_hamiltonian_of_extractors {α : Type} (enc : α → List Bool)
    (numV src tgt : α → ℕ) (adjFn : α × ℕ × ℕ → Bool)
    (hnum : ComputableInPolyTime enc unaryUnit numV)
    (hsrc : ComputableInPolyTime enc unaryUnit src)
    (htgt : ComputableInPolyTime enc unaryUnit tgt)
    (hadj : ComputableInPolyTime (encodeProdList enc (encodeProdList unaryUnit unaryUnit))
      encodeBool adjFn)
    (L : Set α)
    (hL : ∀ x, x ∈ L ↔
      ∃ w : List Bool, w.length ≤ (enc x).length ∧
        (∀ i < numV x, ((List.range (numV x)).filter
          (fun u ↦ w.getD (i * numV x + u) false)).length = 1) ∧
        (∀ u < numV x, ((List.range (numV x)).filter
          (fun i ↦ w.getD (i * numV x + u) false)).length = 1) ∧
        w.getD (src x) false = true ∧
        w.getD ((numV x - 1) * numV x + tgt x) false = true ∧
        (∀ i < numV x - 1, ∀ u < numV x, ∀ v < numV x,
          !(w.getD (i * numV x + u) false && w.getD ((i + 1) * numV x + v) false) ||
            adjFn (x, u, v) = true)) :
    InNP enc L := by
  let encW := encodeProdList enc (id : List Bool → List Bool)
  let enc1 := encodeProdList encW unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hxW : ComputableInPolyTime encW enc (fun p : α × List Bool ↦ p.1) := pfst
  have hwW : ComputableInPolyTime encW (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2) := psnd
  have hnW : ComputableInPolyTime encW unaryUnit (fun p : α × List Bool ↦ numV p.1) :=
    hxW.comp hnum
  have hsW : ComputableInPolyTime encW unaryUnit (fun p : α × List Bool ↦ src p.1) :=
    hxW.comp hsrc
  have htW : ComputableInPolyTime encW unaryUnit (fun p : α × List Bool ↦ tgt p.1) :=
    hxW.comp htgt
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q : (α × List Bool) × ℕ ↦ numV q.1.1) :=
    pfst.comp hnW
  have hw1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (α × List Bool) × ℕ ↦ q.1.2) := pfst.comp hwW
  have hi1 : ComputableInPolyTime enc1 unaryUnit (fun q : (α × List Bool) × ℕ ↦ q.2) := psnd
  have hrowCnt := hn1.count_lt
    (pgetD (pfst.comp hw1) (padd (pmul (pfst.comp hi1) (pfst.comp hn1)) psnd))
  have hrowChk := hnW.forall_lt (peq hrowCnt (pconst 1))
  have hcolCnt := hn1.count_lt
    (pgetD (pfst.comp hw1) (padd (pmul psnd (pfst.comp hn1)) (pfst.comp hi1)))
  have hcolChk := hnW.forall_lt (peq hcolCnt (pconst 1))
  have hsrcChk := pgetD hwW hsW
  have htgtChk := pgetD hwW (padd (pmul (psub hnW (pconst 1)) hnW) htW)
  have hx3 : ComputableInPolyTime enc3 enc
      (fun r : (((α × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hxW
  have hw3 : ComputableInPolyTime enc3 (id : List Bool → List Bool)
      (fun r : (((α × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp hwW
  have hn3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((α × List Bool) × ℕ) × ℕ) × ℕ ↦ numV r.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hnW
  have hi3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((α × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hu3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((α × List Bool) × ℕ) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hv3 : ComputableInPolyTime enc3 unaryUnit
      (fun r : (((α × List Bool) × ℕ) × ℕ) × ℕ ↦ r.2) := psnd
  have hb1 := pgetD hw3 (padd (pmul hi3 hn3) hu3)
  have hb2 := pgetD hw3 (padd (pmul (padd hi3 (pconst 1)) hn3) hv3)
  have hadj3 := (hx3.prodMk (hu3.prodMk hv3)).comp hadj
  have hinnerV := (pfst.comp (pfst.comp hnW)).forall_lt ((hb1.and hb2).not.or hadj3)
  have hinnerU := (pfst.comp hnW).forall_lt hinnerV
  have hedgeChk := (psub hnW (pconst 1)).forall_lt hinnerU
  refine inNP_iff.mpr ⟨Polynomial.X, _,
    (((hrowChk.and hcolChk).and hsrcChk).and htgtChk).and hedgeChk, fun x ↦ ?_⟩
  rw [hL x]
  simp only [Polynomial.eval_X, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Function.comp_apply, and_assoc]

/-- `dirHamSTLanguage` belongs unconditionally to `InNP encodeDirHamST`. -/
theorem dirHamSTLanguage_inNP : InNP encodeDirHamST dirHamSTLanguage := by
  refine inNP_hamiltonian_of_extractors encodeDirHamST (fun I ↦ I.n) (fun I ↦ I.source.val)
    (fun I ↦ I.target.val)
    (fun q : DirHamSTInstance × ℕ × ℕ ↦
      (encodeDirHamST q.1).getD (2 * q.1.n + (q.2.1 * q.1.n + q.2.2)) false)
    computableInPolyTime_numVertices_dirHamST computableInPolyTime_source_dirHamST
    computableInPolyTime_target_dirHamST computableInPolyTime_adj_dirHamST
    dirHamSTLanguage fun I ↦ ?_
  classical
  have hpos : 0 < I.n := Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.isLt
  rw [mem_dirHamSTLanguage_iff,
    Digraph.hasDirectedHamiltonPathBetween_fin_iff_exists_equiv I.digraph I.source I.target,
    permMatrix_witness_iff hpos I.source I.target I.digraph.Adj]
  refine exists_congr fun w ↦ and_congr ?_ (and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  · rw [length_encodeDirHamST]
  · refine forall₂_congr fun i _ ↦ forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ ?_
    rw [getD_encodeDirHamST_adj I hu hv]

/-- `hamSTLanguage` belongs unconditionally to `InNP encodeHamST`. -/
theorem hamSTLanguage_inNP : InNP encodeHamST hamSTLanguage := by
  refine inNP_hamiltonian_of_extractors encodeHamST (fun I ↦ I.n) (fun I ↦ I.source.val)
    (fun I ↦ I.target.val)
    (fun q : HamSTInstance × ℕ × ℕ ↦
      (encodeHamST q.1).getD (2 * q.1.n + (q.2.1 * q.1.n + q.2.2)) false)
    computableInPolyTime_numVertices_hamST computableInPolyTime_source_hamST
    computableInPolyTime_target_hamST computableInPolyTime_adj_hamST
    hamSTLanguage fun I ↦ ?_
  classical
  have hpos : 0 < I.n := Nat.lt_of_le_of_lt (Nat.zero_le _) I.source.isLt
  rw [mem_hamSTLanguage_iff,
    SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv I.graph I.source I.target,
    permMatrix_witness_iff hpos I.source I.target I.graph.Adj]
  refine exists_congr fun w ↦ and_congr ?_ (and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  · rw [length_encodeHamST]
  · refine forall₂_congr fun i _ ↦ forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ ?_
    rw [getD_encodeHamST_adj I hu hv]

/-! ### Section 5: Concrete Positive and Negative Witnesses on `Fin 3` and `Fin 4` -/

/-- Concrete positive Directed $(s, t)$-Hamiltonian Path witness on `Fin 3`: directed path
`0 → 1 → 2` from `source = 0` to `target = 2`. -/
def yesWitnessDirHamST : DirHamSTInstance where
  n := 3
  digraph := Digraph.mk' fun u v ↦ decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2))
  source := 0
  target := 2

/-- Concrete negative Directed $(s, t)$-Hamiltonian Path witness on `Fin 3`: directed path
`0 → 1 → 2` with reversed endpoints `source = 2` and `target = 0`. -/
def noWitnessDirHamST : DirHamSTInstance where
  n := 3
  digraph := Digraph.mk' fun u v ↦ decide ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2))
  source := 2
  target := 0

/-- `yesWitnessDirHamST` belongs to `dirHamSTLanguage`. -/
theorem yesWitnessDirHamST_mem : yesWitnessDirHamST ∈ dirHamSTLanguage := by
  rw [mem_dirHamSTLanguage_iff, Digraph.hasDirectedHamiltonPathBetween_fin_iff_exists_equiv]
  refine ⟨Equiv.refl (Fin 3), rfl, rfl, fun i ↦ ?_⟩
  fin_cases i <;> dsimp [yesWitnessDirHamST] <;> decide

/-- `noWitnessDirHamST` does not belong to `dirHamSTLanguage`. -/
theorem noWitnessDirHamST_not_mem : noWitnessDirHamST ∉ dirHamSTLanguage := by
  change (⟨3, noWitnessDirHamST.digraph, 2, 0⟩ : DirHamSTInstance) ∉ dirHamSTLanguage
  rw [mem_dirHamSTLanguage_iff, Digraph.hasDirectedHamiltonPathBetween_fin_iff_exists_equiv]
  dsimp only
  rintro ⟨f, hs, _, hadj⟩
  have h01 := hadj ⟨0, by decide⟩
  have h0 : f ⟨0, by omega⟩ = 2 := hs
  rw [h0] at h01
  change decide ((2 = 0 ∧ (f ⟨1, by omega⟩).val = 1) ∨
    (2 = 1 ∧ (f ⟨1, by omega⟩).val = 2)) = true at h01
  simp at h01

/-- Non-vacuity: `dirHamSTLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_dirHamSTLanguage :
    ∃ I₁ I₂ : DirHamSTInstance, I₁ ∈ dirHamSTLanguage ∧ I₂ ∉ dirHamSTLanguage :=
  ⟨yesWitnessDirHamST, noWitnessDirHamST, yesWitnessDirHamST_mem, noWitnessDirHamST_not_mem⟩

/-- Concrete positive Undirected $(s, t)$-Hamiltonian Path witness on `Fin 3`: simple path
`0 - 1 - 2` with `source = 0` and `target = 2`. -/
def yesWitnessHamST : HamSTInstance where
  n := 3
  graph :=
    { Adj := fun u v ↦ (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
        (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun u h ↦ by omega⟩ }
  source := 0
  target := 2

/-- Concrete negative Undirected $(s, t)$-Hamiltonian Path witness on `Fin 4`: the star graph
$K_{1, 3}$ centered at `0` with leaves `{1, 2, 3}`, `source = 1`, and `target = 2`. -/
def noWitnessHamST : HamSTInstance where
  n := 4
  graph :=
    { Adj := fun u v ↦ (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun u h ↦ by omega⟩ }
  source := 1
  target := 2

/-- `yesWitnessHamST` belongs to `hamSTLanguage`. -/
theorem yesWitnessHamST_mem : yesWitnessHamST ∈ hamSTLanguage := by
  rw [mem_hamSTLanguage_iff, SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv]
  refine ⟨Equiv.refl (Fin 3), rfl, rfl, fun i ↦ ?_⟩
  fin_cases i <;> simp only [yesWitnessHamST] <;> decide

/-- `noWitnessHamST` does not belong to `hamSTLanguage`. -/
theorem noWitnessHamST_not_mem : noWitnessHamST ∉ hamSTLanguage := by
  change (⟨4, noWitnessHamST.graph, 1, 2⟩ : HamSTInstance) ∉ hamSTLanguage
  rw [mem_hamSTLanguage_iff, SimpleGraph.hasHamiltonianPathBetween_fin_iff_exists_equiv]
  dsimp only
  rintro ⟨f, hs, ht, hadj⟩
  have h01 := hadj ⟨0, by decide⟩
  have h34 := hadj ⟨2, by decide⟩
  have hf0 : f ⟨0, by omega⟩ = 1 := hs
  have hf3 : f ⟨3, by omega⟩ = 2 := ht
  rw [hf0] at h01
  change (1 = 0 ∧ (f ⟨1, by omega⟩).val ≠ 0) ∨ ((f ⟨1, by omega⟩).val = 0 ∧ 1 ≠ 0) at h01
  have hf1 : f ⟨1, by omega⟩ = 0 := Fin.ext (by omega)
  have hf3' : (⟨2 + 1, by omega⟩ : Fin 4) = ⟨3, by omega⟩ := Fin.ext rfl
  rw [hf3', hf3] at h34
  change ((f ⟨2, by omega⟩).val = 0 ∧ 2 ≠ 0) ∨ (2 = 0 ∧ (f ⟨2, by omega⟩).val ≠ 0) at h34
  have hf2 : f ⟨2, by omega⟩ = 0 := Fin.ext (by omega)
  exact absurd (f.injective (hf1.trans hf2.symm)) (by simp [Fin.ext_iff])

/-- Non-vacuity: `hamSTLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_hamSTLanguage :
    ∃ I₁ I₂ : HamSTInstance, I₁ ∈ hamSTLanguage ∧ I₂ ∉ hamSTLanguage :=
  ⟨yesWitnessHamST, noWitnessHamST, yesWitnessHamST_mem, noWitnessHamST_not_mem⟩

end Computability
