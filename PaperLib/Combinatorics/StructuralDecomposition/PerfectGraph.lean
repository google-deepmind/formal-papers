module

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Split
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.MathlibForm
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Berge Graphs and the Strong Perfect Graph Theorem

This module develops the theory of odd holes, Berge graphs, the (under standard Lean axioms) forward
direction of the
Strong Perfect Graph Theorem (`IsPerfect → IsBerge`), (under standard Lean axioms) base-case
perfection witnesses and
hypothesis-sharpness counterexamples on `C₅` and `C₇`, the Strong Perfect Graph Theorem
(Chudnovsky–Robertson–Seymour–Thomas, 2006), and its consequences including Lovász's Weak Perfect
Graph Theorem (`Gᶜ.IsPerfect ↔ G.IsPerfect`), all under standard Lean axioms. The Strong Perfect
Graph Theorem is proved in `PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.MathlibForm`
from the formalization of the paper in the directory
`PaperLib/Combinatorics/StructuralDecomposition/PerfectGraph/`.

1. **Odd holes and Berge graphs (`def:sd_odd_hole_berge`)**:
   - `PaperLib.SimpleGraph.HasOddHole`: existence of an induced odd cycle `cycleGraph n ↪g G` with
     odd `n ≥ 5`, together with definitional and logical characterizations, forward pushforward
     along induced embeddings, isomorphism invariance, and absence in `⊥` and `⊤`.
   - `PaperLib.SimpleGraph.IsBerge`: simultaneous absence of odd holes in `G` and odd antiholes
     (odd holes in `Gᶜ`), with induced-cycle exclusion characterization, complement invariance
     `PaperLib.SimpleGraph.isBerge_compl_iff`, hereditary closure under induced embeddings and
     subsets, isomorphism invariance, and base instances on `⊥` and `⊤`.
2. **Under standard Lean axioms, forward direction (`thm:sd_perfect_imp_berge`)**:
   - Exact clique numbers `PaperLib.SimpleGraph.cliqueNum_cycleGraph_of_four_le` (`ω(Cₙ) = 2` for
     `n ≥ 4`) and `PaperLib.SimpleGraph.cliqueNum_compl_cycleGraph_of_odd_five_le`
     (`ω(C_{2k+1}ᶜ) = k` for `k ≥ 2`), non-`k`-colorability
     `PaperLib.SimpleGraph.not_colorable_compl_cycleGraph_of_odd_five_le`, imperfection of all odd
     holes and odd antiholes
     (`PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le`,
     `PaperLib.SimpleGraph.not_isPerfect_compl_cycleGraph_of_odd_five_le`), and the unconditional
     forward direction `PaperLib.SimpleGraph.IsPerfect.isBerge` on arbitrary vertex types
     `V : Type*`.
3. **Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples
   (`prop:sd_spgt_base_and_sharpness`)**:
   - Under standard Lean axioms, perfection and Berge-ness of `2`-colorable (bipartite) graphs
     (`PaperLib.SimpleGraph.Colorable.isPerfect_of_two`,
     `PaperLib.SimpleGraph.Colorable.isBerge_of_two`), forests
     (`PaperLib.SimpleGraph.IsAcyclic.isPerfect`, `PaperLib.SimpleGraph.IsAcyclic.isBerge`),
     chordal graphs (`PaperLib.SimpleGraph.IsChordal.isBerge`), cographs
     (`PaperLib.SimpleGraph.IsCograph.isBerge`), and split graphs
     (`PaperLib.SimpleGraph.IsSplit.isBerge`).
   - Sharpness counterexamples on `cycleGraph 5` and `cycleGraph 7` witnessing independent
     necessity of both odd-hole exclusion (`¬ HasOddHole G`) and odd-antihole exclusion
     (`¬ HasOddHole Gᶜ`).
4. **Strong Perfect Graph Theorem and consequences (`subsec:sd_spgt`, `thm:sd_spgt`,
   `cor:sd_spgt_consequences`)**:
   - Canonical finite pillar `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite`, lifted to
     arbitrary (possibly infinite) vertex types in `PaperLib.SimpleGraph.IsBerge.isPerfect` and the
     full biconditional `PaperLib.SimpleGraph.isPerfect_iff_isBerge`.
   - Lovász's Weak Perfect Graph Theorem (`PaperLib.SimpleGraph.IsPerfect.compl`,
     `PaperLib.SimpleGraph.isPerfect_compl_iff`), finite chromatic-clique identity and optimal
     colorability (`PaperLib.SimpleGraph.IsBerge.chromaticNumber_eq_cliqueNum`,
     `PaperLib.SimpleGraph.IsBerge.colorable_cliqueNum`), and perfection of complements of chordal
     and bipartite graphs (`PaperLib.SimpleGraph.IsChordal.isPerfect_compl`,
     `PaperLib.SimpleGraph.Colorable.isPerfect_compl_of_two`).

## Main declarations

- `PaperLib.SimpleGraph.HasOddHole`, `PaperLib.SimpleGraph.IsBerge`,
  `PaperLib.SimpleGraph.isBerge_compl_iff`
- `PaperLib.SimpleGraph.cliqueNum_cycleGraph_of_four_le`,
  `PaperLib.SimpleGraph.cliqueNum_compl_cycleGraph_of_odd_five_le`,
  `PaperLib.SimpleGraph.not_colorable_compl_cycleGraph_of_odd_five_le`,
  `PaperLib.SimpleGraph.not_isPerfect_cycleGraph_of_odd_five_le`,
  `PaperLib.SimpleGraph.not_isPerfect_compl_cycleGraph_of_odd_five_le`,
  `PaperLib.SimpleGraph.IsPerfect.isBerge`
- `PaperLib.SimpleGraph.Colorable.isPerfect_of_two`, `PaperLib.SimpleGraph.IsAcyclic.isPerfect`,
  `PaperLib.SimpleGraph.IsChordal.isBerge`, `PaperLib.SimpleGraph.IsCograph.isBerge`,
  `PaperLib.SimpleGraph.IsSplit.isBerge`
- `PaperLib.SimpleGraph.hasOddHole_cycleGraph_seven`,
  `PaperLib.SimpleGraph.not_hasOddHole_compl_cycleGraph_seven`,
  `PaperLib.SimpleGraph.not_isPerfect_cycleGraph_seven`,
  `PaperLib.SimpleGraph.not_isPerfect_compl_cycleGraph_seven`
- `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite`
- `PaperLib.SimpleGraph.IsBerge.isPerfect`, `PaperLib.SimpleGraph.isPerfect_iff_isBerge`,
  `PaperLib.SimpleGraph.IsPerfect.compl`, `PaperLib.SimpleGraph.isPerfect_compl_iff`,
  `PaperLib.SimpleGraph.IsBerge.chromaticNumber_eq_cliqueNum`,
  `PaperLib.SimpleGraph.IsBerge.colorable_cliqueNum`,
  `PaperLib.SimpleGraph.IsChordal.isPerfect_compl`,
  `PaperLib.SimpleGraph.Colorable.isPerfect_compl_of_two`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Odd holes and Berge graphs -/

section OddHoleAndBerge

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` has an *odd hole* if some odd cycle graph `cycleGraph n` with `n ≥ 5` embeds
into `G` as an induced subgraph. -/
@[expose] def HasOddHole (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G)

/-- Definitional expansion of `PaperLib.SimpleGraph.HasOddHole`. -/
lemma hasOddHole_def (G : SimpleGraph V) :
    HasOddHole G = ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G) := rfl

-- `@[simp]` omitted on `hasOddHole_iff` so `not_hasOddHole_bot` and `not_hasOddHole_top` stay in
-- `simpNF`.
/-- Logical characterization of `PaperLib.SimpleGraph.HasOddHole`. -/
@[grind =]
theorem hasOddHole_iff :
    HasOddHole G ↔ ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G) :=
  Iff.rfl

/-- An induced graph embedding `G ↪g H` pushes odd holes forward from `G` to `H`. -/
theorem Embedding.hasOddHole (f : G ↪g H) (hG : HasOddHole G) : HasOddHole H :=
  let ⟨n, hodd, hn, ⟨e⟩⟩ := hG
  ⟨n, hodd, hn, ⟨f.comp e⟩⟩

/-- Existence of an odd hole is invariant under graph isomorphism. -/
theorem Iso.hasOddHole_iff (e : G ≃g H) : HasOddHole G ↔ HasOddHole H :=
  ⟨Embedding.hasOddHole e.toEmbedding, Embedding.hasOddHole e.symm.toEmbedding⟩

/-- The edgeless simple graph `⊥` contains no odd hole. -/
@[simp]
theorem not_hasOddHole_bot : ¬ HasOddHole (⊥ : SimpleGraph V) := by
  rintro ⟨n, _, hn, ⟨f⟩⟩
  have : NeZero n := ⟨by omega⟩
  exact f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (m := n) (by omega) 0)

/-- The complete simple graph `⊤` contains no odd hole. -/
@[simp]
theorem not_hasOddHole_top : ¬ HasOddHole (⊤ : SimpleGraph V) := by
  rintro ⟨n, _, hn, ⟨f⟩⟩
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨2, by omega⟩
  have huv : u ≠ v := by simp [u, v]
  have hadj : (cycleGraph n).Adj u v := f.map_adj_iff.mp ((top_adj _ _).mpr (f.injective.ne huv))
  rcases cycleGraph_adj'.mp hadj with h1 | h2
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by simp [u, v]))] at h1
    simp only [u, v] at h1
    omega
  · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp [u, v]))] at h2
    simp only [u, v] at h2
    omega

/-- A simple graph `G` is a *Berge graph* if neither `G` nor its complement `Gᶜ` contains an odd
hole (equivalently, `G` contains neither an odd hole nor an odd antihole). -/
@[expose] def IsBerge (G : SimpleGraph V) : Prop :=
  ¬ HasOddHole G ∧ ¬ HasOddHole Gᶜ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsBerge`. -/
lemma isBerge_def (G : SimpleGraph V) : IsBerge G = (¬ HasOddHole G ∧ ¬ HasOddHole Gᶜ) := rfl

-- `@[simp]` omitted on `isBerge_iff` so `isBerge_compl_iff`, `isBerge_bot`, and `isBerge_top`
-- stay in `simpNF`.
/-- Logical characterization of `PaperLib.SimpleGraph.IsBerge`. -/
@[grind =]
theorem isBerge_iff : IsBerge G ↔ ¬ HasOddHole G ∧ ¬ HasOddHole Gᶜ := Iff.rfl

/-- A simple graph `G` is Berge if and only if for every odd integer `n ≥ 5`, `cycleGraph n`
embeds as an induced subgraph into neither `G` nor `Gᶜ`. -/
theorem isBerge_iff_forall_isEmpty_cycleGraph_embedding :
    IsBerge G ↔ ∀ n : ℕ, Odd n → 5 ≤ n →
      IsEmpty (cycleGraph n ↪g G) ∧ IsEmpty (cycleGraph n ↪g Gᶜ) := by
  simp only [isBerge_iff, hasOddHole_iff, not_exists, not_and, not_nonempty_iff, forall_and]

/-- A Berge graph contains no odd hole. -/
theorem IsBerge.not_hasOddHole (hG : IsBerge G) : ¬ HasOddHole G := hG.1

/-- The complement of a Berge graph contains no odd hole (no odd antihole in `G`). -/
theorem IsBerge.not_hasOddHole_compl (hG : IsBerge G) : ¬ HasOddHole Gᶜ := hG.2

/-- The complement `Gᶜ` of any Berge graph `G` is Berge. -/
theorem IsBerge.compl (hG : IsBerge G) : IsBerge Gᶜ :=
  ⟨hG.2, by rw [compl_compl]; exact hG.1⟩

/-- A simple graph's complement `Gᶜ` is Berge if and only if `G` is Berge. -/
@[simp]
theorem isBerge_compl_iff : IsBerge Gᶜ ↔ IsBerge G :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsBerge.compl⟩

/-- Pulling back along an induced graph embedding `G ↪g H` preserves the Berge property. -/
theorem Embedding.isBerge (f : G ↪g H) (hH : IsBerge H) : IsBerge G :=
  ⟨fun h ↦ hH.1 (Embedding.hasOddHole f h),
    fun h ↦ hH.2 (Embedding.hasOddHole (Embedding.complEquiv f) h)⟩

/-- Being Berge is hereditary: every induced subgraph `G.induce S` of a Berge graph `G` is
Berge. -/
theorem IsBerge.induce (hG : IsBerge G) (S : Set V) : IsBerge (G.induce S) :=
  Embedding.isBerge (Embedding.induce S) hG

/-- Being Berge is invariant under graph isomorphism. -/
theorem Iso.isBerge_iff (e : G ≃g H) : IsBerge G ↔ IsBerge H :=
  ⟨Embedding.isBerge e.symm.toEmbedding, Embedding.isBerge e.toEmbedding⟩

/-- The edgeless simple graph `⊥` on any vertex type is Berge. -/
@[simp]
theorem isBerge_bot : IsBerge (⊥ : SimpleGraph V) :=
  ⟨not_hasOddHole_bot, by rw [compl_bot]; exact not_hasOddHole_top⟩

/-- The complete simple graph `⊤` on any vertex type is Berge. -/
@[simp]
theorem isBerge_top : IsBerge (⊤ : SimpleGraph V) :=
  ⟨not_hasOddHole_top, by rw [compl_top]; exact not_hasOddHole_bot⟩

end OddHoleAndBerge

/-! ### Under standard Lean axioms, forward direction (`IsPerfect → IsBerge`) and base cases -/

section ForwardAndBaseCases

/-- Graph isomorphism preserves clique numbers. -/
private lemma Iso.cliqueNum_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.cliqueNum = H.cliqueNum := by
  have heq : {n | ∃ s, G.IsNClique n s} = {n | ∃ t, H.IsNClique n t} := by
    ext n
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEmbedding.toEmbedding, ⟨?_, by simp [hs.card_eq]⟩⟩,
      fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEmbedding.toEmbedding, ⟨?_, by simp [ht.card_eq]⟩⟩⟩
    · rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.map_adj_iff.2 (hs.isClique ha hb (e.injective.ne_iff.mp hne))
    · rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.symm.map_adj_iff.2 (ht.isClique ha hb (e.symm.injective.ne_iff.mp hne))
  simp only [cliqueNum, heq]

/-- For every `n ≥ 4`, the cycle graph `cycleGraph n` has clique number `2` (every adjacent pair
forms a `2`-clique, and `cycleGraph n` is triangle-free). -/
theorem cliqueNum_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).cliqueNum = 2 := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph n).exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_contra! hgt
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have h1n : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hval {x y : Fin n} (h : (cycleGraph n).Adj x y) :
        y.val = (x.val + 1) % n ∨ x.val = (y.val + 1) % n :=
      (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h).imp
        (fun h' ↦ by rw [h', Fin.val_add, h1n]) (fun h' ↦ by rw [h', Fin.val_add, h1n])
    have step_mod {x y : Fin n} (h : y.val = (x.val + 1) % n) :
        y.val = x.val + 1 ∨ (x.val = n - 1 ∧ y.val = 0) := by
      by_cases hlast : x.val + 1 = n
      · exact .inr ⟨by omega, by rwa [hlast, Nat.mod_self] at h⟩
      · exact .inl (by rwa [Nat.mod_eq_of_lt (by omega)] at h)
    have := Fin.val_ne_of_ne hab
    have := Fin.val_ne_of_ne hac
    have := Fin.val_ne_of_ne hbc
    have := a.isLt
    have := b.isLt
    have := c.isLt
    have hab' := (hval (hs.isClique (hts (by simp)) (hts (by simp)) hab)).imp step_mod step_mod
    have hac' := (hval (hs.isClique (hts (by simp)) (hts (by simp)) hac)).imp step_mod step_mod
    have hbc' := (hval (hs.isClique (hts (by simp)) (hts (by simp)) hbc)).imp step_mod step_mod
    rcases hab' with _ | _ <;> rcases hac' with _ | _ <;> rcases hbc' with _ | _ <;> omega
  · have hadj : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      have h := TauCeti.cycleGraph_adj_add_one (m := n) (by omega) ⟨0, by omega⟩
      have heq : (⟨0, by omega⟩ : Fin n) + 1 = ⟨1, by omega⟩ := by
        ext
        rw [Fin.val_add, Fin.val_one', zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rwa [heq] at h
    let t : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hcl : (cycleGraph n).IsClique (t : Set (Fin n)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
      exact ⟨isClique_singleton _, fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ hadj⟩
    have hcard : t.card = 2 := Finset.card_pair (by simp)
    simpa [hcard] using hcl.card_le_cliqueNum

/-- No odd cycle graph `cycleGraph n` with odd `n ≥ 5` is perfect (`ω(Cₙ) = 2 < 3 = χ(Cₙ)`). -/
theorem not_isPerfect_cycleGraph_of_odd_five_le {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    ¬ (cycleGraph n).IsPerfect := by
  intro h
  have huniv := h (Set.toFinite Set.univ)
  rw [chromaticNumber_congr (induceUnivIso _), Iso.cliqueNum_eq (induceUnivIso _),
    chromaticNumber_cycleGraph_of_odd n (by omega) hodd,
    cliqueNum_cycleGraph_of_four_le (by omega)] at huniv
  exact absurd (congrArg ENat.toNat huniv) (by decide)

/-- For every `k ≥ 2`, the complement `(cycleGraph (2 * k + 1))ᶜ` of an odd cycle has clique number
`k` (equivalently, the independence number of `C_{2k+1}` is `k`). -/
theorem cliqueNum_compl_cycleGraph_of_odd_five_le {k : ℕ} (hk : 2 ≤ k) :
    (cycleGraph (2 * k + 1))ᶜ.cliqueNum = k := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := (cycleGraph (2 * k + 1))ᶜ.exists_isNClique_cliqueNum
    have hindep : (cycleGraph (2 * k + 1)).IsIndepSet (s : Set (Fin (2 * k + 1))) :=
      (cycleGraph (2 * k + 1)).isClique_compl.mp hs.isClique
    let shift : Fin (2 * k + 1) → Fin (2 * k + 1) := fun v ↦ v + 1
    have hshift_inj : Function.Injective shift := fun _ _ h ↦ add_right_cancel h
    have hdisj : Disjoint s (s.image shift) := by
      rw [Finset.disjoint_left]
      intro v hv hv_img
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv_img
      have hadj : (cycleGraph (2 * k + 1)).Adj u (u + 1) :=
        TauCeti.cycleGraph_adj_add_one (m := 2 * k + 1) (by omega) u
      exact hindep hu hv hadj.ne hadj
    have hsum : s.card + (s.image shift).card ≤ Fintype.card (Fin (2 * k + 1)) := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    rw [Finset.card_image_of_injective s hshift_inj, Fintype.card_fin, hs.card_eq] at hsum
    omega
  · let emb : Fin k → Fin (2 * k + 1) := fun i ↦ ⟨2 * i.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun i j hij ↦ by
      have hval : 2 * i.val = 2 * j.val := Fin.mk.inj hij
      exact Fin.ext (by omega)
    let s : Finset (Fin (2 * k + 1)) := Finset.univ.image emb
    have hcl : (cycleGraph (2 * k + 1))ᶜ.IsClique (s : Set (Fin (2 * k + 1))) := by
      rw [isClique_compl]
      rintro _ hu _ hv hne hadj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      have hi := i.isLt
      have hj := j.isLt
      have step : ∀ {a b : Fin k}, ((emb a - emb b).val = 1) → False := fun {a b} hsub ↦ by
        have ha := a.isLt
        have hb := b.isLt
        rcases lt_or_ge a.val b.val with hlt | hge
        · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp [emb]; omega))] at hsub
          dsimp [emb] at hsub
          omega
        · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp [emb]; omega))] at hsub
          dsimp [emb] at hsub
          omega
      exact (cycleGraph_adj'.mp hadj).elim step step
    have hcard : s.card = k := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fin]
    simpa [hcard] using hcl.card_le_cliqueNum

/-- For every `k ≥ 2`, the odd antihole `(cycleGraph (2 * k + 1))ᶜ` is not `k`-colorable, since
each color class is a clique of `cycleGraph (2 * k + 1)` and therefore has cardinality at most
`2`. -/
theorem not_colorable_compl_cycleGraph_of_odd_five_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ (cycleGraph (2 * k + 1))ᶜ.Colorable k := by
  rintro ⟨c⟩
  have hfiber_le : ∀ a : Fin k, (Finset.univ.filter fun v ↦ c v = a).card ≤ 2 := fun a ↦ by
    have hcl : (cycleGraph (2 * k + 1)).IsClique
        ((Finset.univ.filter fun v ↦ c v = a : Finset (Fin (2 * k + 1))) :
          Set (Fin (2 * k + 1))) := by
      intro u hu v hv hne
      have hcu : c u = a := (Finset.mem_filter.mp hu).2
      have hcv : c v = a := (Finset.mem_filter.mp hv).2
      have hnc : ¬ (cycleGraph (2 * k + 1))ᶜ.Adj u v := fun hadj ↦ c.valid hadj (hcu.trans hcv.symm)
      rw [compl_adj] at hnc
      by_contra hnadj
      exact hnc ⟨hne, hnadj⟩
    exact hcl.card_le_cliqueNum.trans_eq (cliqueNum_cycleGraph_of_four_le (by omega))
  have htot : (Finset.univ : Finset (Fin (2 * k + 1))).card =
      ∑ a ∈ (Finset.univ : Finset (Fin k)), (Finset.univ.filter fun v ↦ c v = a).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  have hle : ∑ a ∈ (Finset.univ : Finset (Fin k)), (Finset.univ.filter fun v ↦ c v = a).card ≤
      ∑ _a ∈ (Finset.univ : Finset (Fin k)), 2 :=
    Finset.sum_le_sum fun a _ ↦ hfiber_le a
  rw [Finset.card_univ, Fintype.card_fin] at htot
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

/-- No odd antihole `(cycleGraph n)ᶜ` with odd `n ≥ 5` is perfect. -/
theorem not_isPerfect_compl_cycleGraph_of_odd_five_le {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    ¬ (cycleGraph n)ᶜ.IsPerfect := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 2 ≤ k := by omega
  intro h
  have huniv := h (Set.toFinite Set.univ)
  rw [chromaticNumber_congr (induceUnivIso _), Iso.cliqueNum_eq (induceUnivIso _),
    cliqueNum_compl_cycleGraph_of_odd_five_le hk] at huniv
  exact not_colorable_compl_cycleGraph_of_odd_five_le hk
    (chromaticNumber_le_iff_colorable.mp huniv.le)

/-- **Forward Direction of the Strong Perfect Graph Theorem (under standard Lean axioms)**: every
perfect simple
graph `G` on an arbitrary vertex type `V` is a Berge graph (contains neither an odd hole nor an odd
antihole). -/
theorem IsPerfect.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect) : IsBerge G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    exact not_isPerfect_cycleGraph_of_odd_five_le hodd hn (f.isPerfect hG)
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    let f' : (cycleGraph n)ᶜ ↪g G := compl_compl G ▸ Embedding.complEquiv f
    exact not_isPerfect_compl_cycleGraph_of_odd_five_le hodd hn (f'.isPerfect hG)

/-- Every `2`-colorable (bipartite) simple graph on an arbitrary vertex type `V` is perfect
(under standard Lean axioms). -/
theorem Colorable.isPerfect_of_two {V : Type*} {G : SimpleGraph V} (hG : G.Colorable 2) :
    G.IsPerfect := by
  intro S hS
  have : Finite S := hS.to_subtype
  obtain ⟨c⟩ := hG
  let H := G.induce S
  change H.chromaticNumber = H.cliqueNum
  have hH2 : H.Colorable 2 := ⟨c.comp (Embedding.induce S).toHom⟩
  have hle2 : H.chromaticNumber ≤ (2 : ℕ) := chromaticNumber_le_iff_colorable.mpr hH2
  by_cases hempty : IsEmpty S
  · rw [chromaticNumber_eq_zero_of_isEmpty, H.cliqueNum_of_isEmpty, Nat.cast_zero]
  · have : Nonempty S := not_isEmpty_iff.mp hempty
    by_cases hbot : H = ⊥
    · rw [hbot, chromaticNumber_bot, cliqueNum_bot, Nat.cast_one]
    · obtain ⟨u, v, hadj⟩ : ∃ u v : S, H.Adj u v := by
        by_contra! hall
        refine hbot (SimpleGraph.ext ?_)
        exact funext₂ fun x y ↦ propext ⟨fun h ↦ (hall x y h).elim, False.elim⟩
      have h2le : 2 ≤ H.cliqueNum := by
        classical
        let t : Finset S := {u, v}
        have hcl : H.IsClique (t : Set S) := by
          rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
          exact ⟨isClique_singleton _, fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ hadj⟩
        have hcard : t.card = 2 := Finset.card_pair hadj.ne
        simpa [hcard] using hcl.card_le_cliqueNum
      exact le_antisymm (hle2.trans (Nat.cast_le.mpr h2le)) H.cliqueNum_le_chromaticNumber

/-- Every `2`-colorable (bipartite) simple graph on an arbitrary vertex type `V` is Berge
(under standard Lean axioms). -/
theorem Colorable.isBerge_of_two {V : Type*} {G : SimpleGraph V} (hG : G.Colorable 2) :
    IsBerge G :=
  IsPerfect.isBerge (Colorable.isPerfect_of_two hG)

/-- Every acyclic simple graph (forest) on an arbitrary vertex type `V` is perfect (in Lean with
standard axioms). -/
theorem IsAcyclic.isPerfect {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) : G.IsPerfect :=
  hG.isChordal.isPerfect

/-- Every acyclic simple graph (forest) on an arbitrary vertex type `V` is Berge (in Lean with
standard axioms). -/
theorem IsAcyclic.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic) : IsBerge G :=
  IsPerfect.isBerge (IsAcyclic.isPerfect hG)

/-- Every chordal simple graph on an arbitrary vertex type `V` is Berge (in Lean with standard
axioms). -/
theorem IsChordal.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) : IsBerge G :=
  IsPerfect.isBerge hG.isPerfect

/-- Every cograph on an arbitrary vertex type `V` is Berge (under standard Lean axioms). -/
theorem IsCograph.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsCograph) : IsBerge G :=
  IsPerfect.isBerge hG.isPerfect

/-- Every split graph on an arbitrary vertex type `V` is Berge (under standard Lean axioms). -/
theorem IsSplit.isBerge {V : Type*} {G : SimpleGraph V} (hG : G.IsSplit) : IsBerge G :=
  IsPerfect.isBerge hG.isPerfect

end ForwardAndBaseCases

/-! ### Sharpness (under standard Lean axioms) and hypothesis-necessity counterexamples -/

section SharpnessCounterexamples

/-- The `5`-cycle `cycleGraph 5` contains an odd hole (itself). -/
theorem hasOddHole_cycleGraph_five : HasOddHole (cycleGraph 5) :=
  ⟨5, ⟨2, rfl⟩, le_rfl, ⟨Embedding.refl⟩⟩

/-- The `5`-cycle `cycleGraph 5` is not a Berge graph. -/
theorem not_isBerge_cycleGraph_five : ¬ IsBerge (cycleGraph 5) :=
  fun h ↦ h.not_hasOddHole hasOddHole_cycleGraph_five

/-- The `7`-cycle `cycleGraph 7` contains an odd hole (itself). -/
theorem hasOddHole_cycleGraph_seven : HasOddHole (cycleGraph 7) :=
  ⟨7, ⟨3, rfl⟩, by omega, ⟨Embedding.refl⟩⟩

/-- `cycleGraph 5` does not embed as an induced subgraph into `cycleGraph 7`. -/
private lemma isEmpty_cycleGraph_five_embedding_seven : IsEmpty (cycleGraph 5 ↪g cycleGraph 7) := by
  refine ⟨fun g ↦ ?_⟩
  have step {i j : Fin 5} (hij : (cycleGraph 5).Adj i j) :
      g j = g i + 1 ∨ g j = g i - 1 := by
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (g.map_adj_iff.mpr hij) with h | h
    · exact .inl h
    · exact .inr (eq_sub_of_add_eq h.symm)
  have next_pos {a b c : Fin 7} (hb : b = a + 1) (hca : c ≠ a) (hc : c = b + 1 ∨ c = b - 1) :
      c = b + 1 :=
    hc.resolve_right fun h ↦ hca (by rw [h, hb, add_sub_cancel_right])
  have next_neg {a b c : Fin 7} (hb : b = a - 1) (hca : c ≠ a) (hc : c = b + 1 ∨ c = b - 1) :
      c = b - 1 :=
    hc.resolve_left fun h ↦ hca (by rw [h, hb, sub_add_cancel])
  rcases step (by decide : (cycleGraph 5).Adj 0 1) with h1 | h1
  · have h2 : g 2 = g 1 + 1 :=
      next_pos h1 (g.injective.ne (by decide)) (step (by decide : (cycleGraph 5).Adj 1 2))
    have h3 : g 3 = g 2 + 1 :=
      next_pos h2 (g.injective.ne (by decide)) (step (by decide : (cycleGraph 5).Adj 2 3))
    have h4 : g 4 = g 3 + 1 :=
      next_pos h3 (g.injective.ne (by decide)) (step (by decide : (cycleGraph 5).Adj 3 4))
    have h5 : g 0 = g 4 + 1 :=
      next_pos h4 (g.injective.ne (by decide)) (step (by decide : (cycleGraph 5).Adj 4 0))
    rw [h4, h3, h2, h1, add_assoc, add_assoc, add_assoc, add_assoc] at h5
    have h0 : (0 : Fin 7) = 1 + (1 + (1 + (1 + 1))) := by
      have hsub := congrArg (· - g 0) h5
      simp only [sub_self, add_sub_cancel_left] at hsub
      exact hsub
    exact absurd h0 (by decide)
  · have h2 : g 2 = g 1 - 1 :=
      next_neg h1 (g.injective.ne (by decide)) (step (by decide : (cycleGraph 5).Adj 1 2))
    have h3 : g 3 = g 2 - 1 :=
      next_neg h2 (g.injective.ne (by decide)) (step (by decide : (cycleGraph 5).Adj 2 3))
    have h4 : g 4 = g 3 - 1 :=
      next_neg h3 (g.injective.ne (by decide)) (step (by decide : (cycleGraph 5).Adj 3 4))
    have h5 : g 0 = g 4 - 1 :=
      next_neg h4 (g.injective.ne (by decide)) (step (by decide : (cycleGraph 5).Adj 4 0))
    rw [h4, h3, h2, h1, sub_sub, sub_sub, sub_sub, sub_sub] at h5
    have h0 : (0 : Fin 7) = 1 + (1 + (1 + (1 + 1))) := by
      have hsub := congrArg (fun x ↦ g 0 - x) h5
      simp only [sub_self, sub_sub_cancel] at hsub
      exact hsub
    exact absurd h0 (by decide)

/-- The complement `(cycleGraph 7)ᶜ` contains no odd hole (`C₇` has no odd antihole, witnessing
that odd-hole exclusion cannot be dropped while retaining odd-antihole exclusion). -/
theorem not_hasOddHole_compl_cycleGraph_seven : ¬ HasOddHole (cycleGraph 7)ᶜ := by
  rintro ⟨n, hodd, hn, ⟨f⟩⟩
  have hle : n ≤ 7 := by simpa using Fintype.card_le_of_injective f f.injective
  obtain ⟨k, rfl⟩ := hodd
  have hk : k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl
  · let g : cycleGraph 5 ↪g cycleGraph 7 :=
      (compl_compl (cycleGraph 7) ▸ Embedding.complEquiv f).comp
        cycleGraphFiveIsoCompl.toEmbedding
    exact isEmpty_cycleGraph_five_embedding_seven.false g
  · have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp f.injective
    obtain ⟨a, ha⟩ := hsurj (f 0 + 2)
    obtain ⟨b, hb⟩ := hsurj (f 0 + 3)
    obtain ⟨c, hc⟩ := hsurj (f 0 + 4)
    have adj_compl : ∀ x : Fin 7,
        (cycleGraph 7)ᶜ.Adj x (x + 2) ∧ (cycleGraph 7)ᶜ.Adj x (x + 3) ∧
          (cycleGraph 7)ᶜ.Adj x (x + 4) := fun x ↦ by fin_cases x <;> decide
    have h0a : (cycleGraph 7).Adj 0 a := f.map_adj_iff.mp (ha.symm ▸ (adj_compl (f 0)).1)
    have h0b : (cycleGraph 7).Adj 0 b := f.map_adj_iff.mp (hb.symm ▸ (adj_compl (f 0)).2.1)
    have h0c : (cycleGraph 7).Adj 0 c := f.map_adj_iff.mp (hc.symm ▸ (adj_compl (f 0)).2.2)
    have hab : a ≠ b := fun h ↦ by
      have := ha.symm.trans ((congrArg f h).trans hb)
      have h23 : (2 : Fin 7) = 3 := add_left_cancel this
      exact absurd h23 (by decide)
    have hbc : b ≠ c := fun h ↦ by
      have := hb.symm.trans ((congrArg f h).trans hc)
      have h34 : (3 : Fin 7) = 4 := add_left_cancel this
      exact absurd h34 (by decide)
    have hca : c ≠ a := fun h ↦ by
      have := hc.symm.trans ((congrArg f h).trans ha)
      have h42 : (4 : Fin 7) = 2 := add_left_cancel this
      exact absurd h42 (by decide)
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj h0a h0b h0c with h | h | h
    · exact hab h
    · exact hbc h
    · exact hca h

/-- The `7`-cycle `cycleGraph 7` is not perfect (refuting perfection when `¬ HasOddHole G` is
dropped while `¬ HasOddHole Gᶜ` holds). -/
theorem not_isPerfect_cycleGraph_seven : ¬ (cycleGraph 7).IsPerfect :=
  not_isPerfect_cycleGraph_of_odd_five_le ⟨3, rfl⟩ (by omega)

/-- The `7`-antihole `(cycleGraph 7)ᶜ` is not perfect (refuting perfection when `¬ HasOddHole Gᶜ`
is dropped while `¬ HasOddHole G` holds). -/
theorem not_isPerfect_compl_cycleGraph_seven : ¬ (cycleGraph 7)ᶜ.IsPerfect :=
  not_isPerfect_compl_cycleGraph_of_odd_five_le ⟨3, rfl⟩ (by omega)

/-- The double complement `(cycleGraph 7)ᶜᶜ` contains an odd hole (witnessing that
`(cycleGraph 7)ᶜ` fails odd-antihole exclusion while satisfying `¬ HasOddHole (cycleGraph 7)ᶜ`). -/
theorem hasOddHole_compl_compl_cycleGraph_seven : HasOddHole (cycleGraph 7)ᶜᶜ := by
  rw [compl_compl]
  exact hasOddHole_cycleGraph_seven

/-- The clique number of the `7`-antihole `(cycleGraph 7)ᶜ` is `3`. -/
theorem cliqueNum_compl_cycleGraph_seven : (cycleGraph 7)ᶜ.cliqueNum = 3 :=
  cliqueNum_compl_cycleGraph_of_odd_five_le (k := 3) (by omega)

/-- The chromatic number of the `7`-antihole `(cycleGraph 7)ᶜ` is `4` (witnessing
`ω(C₇ᶜ) = 3 < 4 = χ(C₇ᶜ)`). -/
theorem chromaticNumber_compl_cycleGraph_seven : (cycleGraph 7)ᶜ.chromaticNumber = 4 := by
  have h4 : (cycleGraph 7)ᶜ.Colorable 4 :=
    ⟨Coloring.mk (fun i : Fin 7 ↦ ⟨i.val / 2, by omega⟩) (by
      intro u v huv hEq
      fin_cases u <;> fin_cases v <;> simp_all [cycleGraph])⟩
  have hle : (cycleGraph 7)ᶜ.chromaticNumber ≤ (4 : ℕ) := chromaticNumber_le_iff_colorable.mpr h4
  have hlt : ((3 : ℕ) : ℕ∞) < (cycleGraph 7)ᶜ.chromaticNumber :=
    lt_of_not_ge fun h ↦ not_colorable_compl_cycleGraph_of_odd_five_le (k := 3) (by omega)
      (chromaticNumber_le_iff_colorable.mp h)
  exact le_antisymm hle (Order.add_one_le_of_lt hlt)

end SharpnessCounterexamples

/-! ### Strong Perfect Graph Theorem and corollaries -/

section StrongPerfectGraphTheorem

/-- **Strong Perfect Graph Theorem** (Chudnovsky–Robertson–Seymour–Thomas, 2006): every finite
Berge simple graph (containing neither an odd hole nor an odd antihole) is Berge-perfect.

The proof is `PaperLib.PerfectGraph.MathlibForm.strong_perfect_graph_theorem`, which follows the
paper. It states odd holes with `SimpleGraph.IsIndContained`, which unfolds to the induced
embeddings of `PaperLib.SimpleGraph.HasOddHole`. -/
theorem IsBerge.isPerfect_of_finite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) : G.IsPerfect := by
  have hodd {H : SimpleGraph V} (hH : ¬ HasOddHole H) :
      ¬ ∃ n : ℕ, 5 ≤ n ∧ Odd n ∧ (cycleGraph n).IsIndContained H :=
    fun ⟨n, h5, hn, he⟩ ↦ hH ⟨n, hn, h5, he⟩
  intro S _
  exact (PaperLib.PerfectGraph.MathlibForm.strong_perfect_graph_theorem G).2
    ⟨hodd hG.1, hodd hG.2⟩ S

/-- **Strong Perfect Graph Theorem (arbitrary vertex type)**: every Berge simple graph on an
arbitrary (possibly infinite) vertex type `V` is Berge-perfect. -/
theorem IsBerge.isPerfect {V : Type*} {G : SimpleGraph V} (hG : IsBerge G) : G.IsPerfect := by
  intro S hS
  have : Finite S := hS.to_subtype
  have huniv := (hG.induce S).isPerfect_of_finite (Set.toFinite Set.univ)
  rwa [chromaticNumber_congr (induceUnivIso _), Iso.cliqueNum_eq (induceUnivIso _)] at huniv

/-- **Strong Perfect Graph Theorem (biconditional)**: a simple graph `G` on an arbitrary vertex
type `V` is Berge-perfect if and only if it is a Berge graph (contains neither an odd hole nor an
odd antihole). -/
theorem isPerfect_iff_isBerge {V : Type*} {G : SimpleGraph V} : G.IsPerfect ↔ IsBerge G :=
  ⟨IsPerfect.isBerge, IsBerge.isPerfect⟩

/-- **Lovász's Weak Perfect Graph Theorem (forward direction)**: the complement `Gᶜ` of any
Berge-perfect simple graph `G` on an arbitrary vertex type `V` is Berge-perfect. -/
theorem IsPerfect.compl {V : Type*} {G : SimpleGraph V} (hG : G.IsPerfect) : Gᶜ.IsPerfect :=
  (IsPerfect.isBerge hG).compl.isPerfect

/-- **Lovász's Weak Perfect Graph Theorem**: a simple graph's complement `Gᶜ` is Berge-perfect if
and only if `G` is Berge-perfect. -/
theorem isPerfect_compl_iff {V : Type*} {G : SimpleGraph V} : Gᶜ.IsPerfect ↔ G.IsPerfect :=
  ⟨fun h ↦ compl_compl G ▸ IsPerfect.compl h, IsPerfect.compl⟩

/-- Every finite Berge simple graph has chromatic number equal to its clique number. -/
theorem IsBerge.chromaticNumber_eq_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) : G.chromaticNumber = G.cliqueNum := by
  have huniv := hG.isPerfect_of_finite (Set.toFinite Set.univ)
  rwa [chromaticNumber_congr (induceUnivIso _), Iso.cliqueNum_eq (induceUnivIso _)] at huniv

/-- Every finite Berge simple graph is colorable with `G.cliqueNum` colors. -/
theorem IsBerge.colorable_cliqueNum {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsBerge G) :
    G.Colorable G.cliqueNum :=
  chromaticNumber_le_iff_colorable.mp hG.chromaticNumber_eq_cliqueNum.le

/-- The complement `Gᶜ` of any chordal simple graph `G` on an arbitrary vertex type `V` is
Berge-perfect. -/
theorem IsChordal.isPerfect_compl {V : Type*} {G : SimpleGraph V} (hG : G.IsChordal) :
    Gᶜ.IsPerfect :=
  IsPerfect.compl hG.isPerfect

/-- The complement `Gᶜ` of any `2`-colorable (bipartite) simple graph `G` on an arbitrary vertex
type `V` is Berge-perfect. -/
theorem Colorable.isPerfect_compl_of_two {V : Type*} {G : SimpleGraph V} (hG : G.Colorable 2) :
    Gᶜ.IsPerfect :=
  IsPerfect.compl (Colorable.isPerfect_of_two hG)

end StrongPerfectGraphTheorem

end PaperLib.SimpleGraph
