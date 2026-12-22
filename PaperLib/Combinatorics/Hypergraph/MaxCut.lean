module

public import PaperLib.Analysis.Matrix.SymmetricGrothendieck
public import PaperLib.Combinatorics.Hypergraph.Cut
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Tactic.FinCases

/-!
# Multi-Hypergraph Max-$k$-Cut, $k$-Surplus, Underlying $q$-Multigraphs, and Erdős–Kleitman

This module develops hypergraph Max-$k$-Cut and $k$-cut surplus over edge-indexed finite
multi-hypergraphs (`MultiHypergraph V E`), together with extremal degrees, pair codegrees,
isolated-vertex deletion invariance, underlying $q$-multigraphs, multigraph adjacency matrices
(`Matrix.cutSurplus`), Erdős–Kleitman random $k$-cut expectations, and disjoint induced $2$-cut
superadditivity.

Note on normalizations: `Matrix.cutSurplus` in `PaperLib.Analysis.Matrix.SymmetricGrothendieck`
carries a prefactor `-(1 / 2)` on `∑ u, ∑ v, A u v * x u * x v`, whereas each `2`-edge of a
`2`-uniform multi-hypergraph `G` contributes `2 * x_u * x_v` to the quadratic form of
`G.adjMatrix`; hence `G.adjMatrix.cutSurplus = 2 * G.surplus 2 2`.

## Main declarations

- `MultiHypergraph.kCutEdges`, `MultiHypergraph.kCutCard`, `MultiHypergraph.maxKCut`,
  `MultiHypergraph.IsWeakKPartition`, `MultiHypergraph.fullCutEdges`,
  `MultiHypergraph.fullCutCard`, `MultiHypergraph.surplus`
- `MultiHypergraph.maxDegree`, `MultiHypergraph.pairCodegree`,
  `MultiHypergraph.maxPairCodegree`, `MultiHypergraph.nonIsolatedVerts`,
  `MultiHypergraph.underlying`, `MultiHypergraph.adjMatrix`,
  `MultiHypergraph.cutSurplus_adjMatrix`
- `MultiHypergraph.sum_kCutCard_eq`, `MultiHypergraph.avg_kCutCard_eq`,
  `MultiHypergraph.surplus_nonneg`, `MultiHypergraph.surplus_sum_induce_le`

## References

* Eero Räty, István Tomon, *Large cuts in hypergraphs via energy*, arXiv:2410.01682 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace MultiHypergraph

/-! ### Hypergraph `k`-cuts, Max-`k`-Cut, `k`-partitions, and `k`-surplus -/

section KCut

variable {V E : Type*}

/-- Hyperedges `e ∈ H.edges` containing at least one vertex of every color `i : Fin k`. -/
noncomputable def kCutEdges (H : MultiHypergraph V E) (k : ℕ) (c : V → Fin k) : Finset E :=
  @Finset.filter E (fun e ↦ ∀ i : Fin k, ∃ v ∈ H.inc e, c v = i) (Classical.decPred _) H.edges

lemma kCutEdges_def (H : MultiHypergraph V E) (k : ℕ) (c : V → Fin k) :
    H.kCutEdges k c = @Finset.filter E (fun e ↦ ∀ i : Fin k, ∃ v ∈ H.inc e, c v = i)
      (Classical.decPred _) H.edges := rfl

@[simp, grind =] lemma mem_kCutEdges_iff {H : MultiHypergraph V E} {k : ℕ} {c : V → Fin k}
    {e : E} : e ∈ H.kCutEdges k c ↔ e ∈ H.edges ∧ ∀ i : Fin k, ∃ v ∈ H.inc e, c v = i :=
  @Finset.mem_filter E _ (Classical.decPred _) H.edges e

lemma kCutEdges_subset_edges (H : MultiHypergraph V E) (k : ℕ) (c : V → Fin k) :
    H.kCutEdges k c ⊆ H.edges := @Finset.filter_subset E _ (Classical.decPred _) H.edges

lemma kCutEdges_congr_on_verts {H : MultiHypergraph V E} {k : ℕ} {c₁ c₂ : V → Fin k}
    (h : ∀ v ∈ H.verts, c₁ v = c₂ v) : H.kCutEdges k c₁ = H.kCutEdges k c₂ := by
  ext e; simp only [mem_kCutEdges_iff]
  exact and_congr_right fun he ↦ forall_congr' fun _ ↦ exists_congr fun v ↦
    and_congr_right fun hv ↦ by rw [h v (H.inc_subset_verts he hv)]

/-- Number `#(H.kCutEdges k c)` of hyperedges of `H` containing all `k` colors under `c`. -/
noncomputable def kCutCard (H : MultiHypergraph V E) (k : ℕ) (c : V → Fin k) : ℕ :=
  #(H.kCutEdges k c)

lemma kCutCard_def (H : MultiHypergraph V E) (k : ℕ) (c : V → Fin k) :
    H.kCutCard k c = #(H.kCutEdges k c) := rfl

lemma kCutCard_le_card_edges (H : MultiHypergraph V E) (k : ℕ) (c : V → Fin k) :
    H.kCutCard k c ≤ #H.edges := Finset.card_le_card (H.kCutEdges_subset_edges k c)

lemma kCutCard_congr_on_verts {H : MultiHypergraph V E} {k : ℕ} {c₁ c₂ : V → Fin k}
    (h : ∀ v ∈ H.verts, c₁ v = c₂ v) : H.kCutCard k c₁ = H.kCutCard k c₂ := by
  rw [kCutCard_def, kCutCard_def, kCutEdges_congr_on_verts h]

/-- The Max-`k`-Cut value `sSup (Set.range fun c : V → Fin k ↦ H.kCutCard k c)` of `H`. -/
noncomputable def maxKCut (H : MultiHypergraph V E) (k : ℕ) : ℕ :=
  sSup (Set.range fun c : V → Fin k ↦ H.kCutCard k c)

lemma maxKCut_def (H : MultiHypergraph V E) (k : ℕ) :
    H.maxKCut k = sSup (Set.range fun c : V → Fin k ↦ H.kCutCard k c) := rfl

theorem kCutCard_le_maxKCut (H : MultiHypergraph V E) (k : ℕ) (c : V → Fin k) :
    H.kCutCard k c ≤ H.maxKCut k :=
  le_csSup ⟨#H.edges, by rintro _ ⟨c', rfl⟩; exact H.kCutCard_le_card_edges k c'⟩ ⟨c, rfl⟩

theorem maxKCut_le_card_edges (H : MultiHypergraph V E) (k : ℕ) : H.maxKCut k ≤ #H.edges :=
  csSup_le' fun _ ⟨c, hc⟩ ↦ hc ▸ H.kCutCard_le_card_edges k c

theorem maxKCut_le_iff (H : MultiHypergraph V E) {k a : ℕ} (hk : 0 < k) :
    H.maxKCut k ≤ a ↔ ∀ c : V → Fin k, H.kCutCard k c ≤ a :=
  ⟨fun h c ↦ (H.kCutCard_le_maxKCut k c).trans h,
    fun h ↦ csSup_le ⟨_, fun _ ↦ ⟨0, hk⟩, rfl⟩ fun _ ⟨c, hc⟩ ↦ hc ▸ h c⟩

/-- When `0 < k`, `H.maxKCut k` is attained by a coloring `c : V → Fin k`. -/
theorem exists_kCutCard_eq_maxKCut (H : MultiHypergraph V E) {k : ℕ} (hk : 0 < k) :
    ∃ c : V → Fin k, H.kCutCard k c = H.maxKCut k := by
  classical
  let extC : (H.verts → Fin k) → V → Fin k :=
    fun c₀ v ↦ if hv : v ∈ H.verts then c₀ ⟨v, hv⟩ else ⟨0, hk⟩
  have hrange : (Set.range fun c : V → Fin k ↦ H.kCutCard k c) =
      Set.range fun c₀ : H.verts → Fin k ↦ H.kCutCard k (extC c₀) := by
    ext m; exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun v ↦ c v.val, hc ▸ H.kCutCard_congr_on_verts fun v hv ↦ by
      simp [extC, hv]⟩, fun ⟨c₀, hc₀⟩ ↦ ⟨extC c₀, hc₀⟩⟩
  have hmem : H.maxKCut k ∈ Set.range fun c₀ : H.verts → Fin k ↦ H.kCutCard k (extC c₀) := by
    rw [maxKCut_def, hrange]
    exact Nat.sSup_mem ⟨_, fun _ ↦ ⟨0, hk⟩, rfl⟩ (Set.finite_range _).bddAbove
  rcases hmem with ⟨c₀, hc₀⟩; exact ⟨extC c₀, hc₀⟩

/-- Weak `k`-partition of `H.verts`: pairwise disjoint parts covering `H.verts`. -/
def IsWeakKPartition (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) : Prop :=
  Pairwise (Function.onFun Disjoint P) ∧
    @Finset.biUnion (Fin k) V (Classical.decEq V) Finset.univ P = H.verts

@[simp, grind =] lemma isWeakKPartition_iff (H : MultiHypergraph V E) {k : ℕ}
    (P : Fin k → Finset V) :
    H.IsWeakKPartition P ↔ Pairwise (Function.onFun Disjoint P) ∧
      @Finset.biUnion (Fin k) V (Classical.decEq V) Finset.univ P = H.verts := Iff.rfl

lemma IsKPartition.isWeakKPartition {H : MultiHypergraph V E} {k : ℕ} {P : Fin k → Finset V}
    (hP : H.IsKPartition P) : H.IsWeakKPartition P := by
  rw [isKPartition_iff] at hP; exact ⟨hP.2.1, hP.2.2⟩

/-- Hyperedges of `H` intersecting every part `P i` of `P : Fin k → Finset V`. -/
noncomputable def fullCutEdges (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) :
    Finset E :=
  @Finset.filter E (fun e ↦ ∀ i : Fin k, ∃ v ∈ H.inc e, v ∈ P i) (Classical.decPred _) H.edges

lemma fullCutEdges_def (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) :
    H.fullCutEdges P = @Finset.filter E (fun e ↦ ∀ i : Fin k, ∃ v ∈ H.inc e, v ∈ P i)
      (Classical.decPred _) H.edges := rfl

@[simp, grind =] lemma mem_fullCutEdges_iff {H : MultiHypergraph V E} {k : ℕ}
    {P : Fin k → Finset V} {e : E} :
    e ∈ H.fullCutEdges P ↔ e ∈ H.edges ∧ ∀ i : Fin k, ∃ v ∈ H.inc e, v ∈ P i :=
  @Finset.mem_filter E _ (Classical.decPred _) H.edges e

/-- Number `#(H.fullCutEdges P)` of hyperedges meeting every part of `P`. -/
noncomputable def fullCutCard (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) : ℕ :=
  #(H.fullCutEdges P)

lemma fullCutCard_def (H : MultiHypergraph V E) {k : ℕ} (P : Fin k → Finset V) :
    H.fullCutCard P = #(H.fullCutEdges P) := rfl

private noncomputable def colorPartition (H : MultiHypergraph V E) {k : ℕ} (c : V → Fin k)
    (i : Fin k) : Finset V := @Finset.filter V (fun v ↦ c v = i) (Classical.decPred _) H.verts

private lemma mem_colorPartition_iff {H : MultiHypergraph V E} {k : ℕ} {c : V → Fin k}
    {i : Fin k} {v : V} : v ∈ colorPartition H c i ↔ v ∈ H.verts ∧ c v = i :=
  @Finset.mem_filter V _ (Classical.decPred _) H.verts v

private lemma isWeakKPartition_colorPartition (H : MultiHypergraph V E) {k : ℕ} (c : V → Fin k) :
    H.IsWeakKPartition (colorPartition H c) := by
  classical
  refine ⟨fun _ _ hij ↦ Finset.disjoint_left.mpr fun _ hvi hvj ↦ hij
    ((mem_colorPartition_iff.mp hvi).2.symm.trans (mem_colorPartition_iff.mp hvj).2), ?_⟩
  ext v; rw [Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion]
  exact ⟨fun ⟨_, _, hv⟩ ↦ (mem_colorPartition_iff.mp hv).1,
    fun hv ↦ ⟨c v, Finset.mem_univ _, mem_colorPartition_iff.mpr ⟨hv, rfl⟩⟩⟩

private lemma fullCutEdges_colorPartition (H : MultiHypergraph V E) {k : ℕ} (c : V → Fin k) :
    H.fullCutEdges (colorPartition H c) = H.kCutEdges k c := by
  ext e; simp only [mem_fullCutEdges_iff, mem_kCutEdges_iff, mem_colorPartition_iff]
  exact and_congr_right fun he ↦ forall_congr' fun _ ↦ exists_congr fun v ↦
    ⟨fun ⟨hv, _, hcv⟩ ↦ ⟨hv, hcv⟩, fun ⟨hv, hcv⟩ ↦ ⟨hv, H.inc_subset_verts he hv, hcv⟩⟩

theorem exists_isWeakKPartition_fullCutCard_eq_kCutCard (H : MultiHypergraph V E) {k : ℕ}
    (c : V → Fin k) :
    ∃ P : Fin k → Finset V, H.IsWeakKPartition P ∧ H.fullCutCard P = H.kCutCard k c :=
  ⟨colorPartition H c, isWeakKPartition_colorPartition H c, by
    rw [fullCutCard_def, kCutCard_def, fullCutEdges_colorPartition]⟩

theorem exists_kCutCard_eq_fullCutCard_of_isWeakKPartition (H : MultiHypergraph V E) {k : ℕ}
    (hk : 0 < k) {P : Fin k → Finset V} (hP : H.IsWeakKPartition P) :
    ∃ c : V → Fin k, H.kCutCard k c = H.fullCutCard P := by
  classical
  have hex : ∀ v ∈ H.verts, ∃ i : Fin k, v ∈ P i := fun v hv ↦ by
    have hv' := hv
    rw [← hP.2, Subsingleton.elim (Classical.decEq V) inferInstance, Finset.mem_biUnion] at hv'
    rcases hv' with ⟨i, _, hvi⟩; exact ⟨i, hvi⟩
  let c : V → Fin k := fun v ↦ if hv : v ∈ H.verts then (hex v hv).choose else ⟨0, hk⟩
  have hcv : ∀ {v : V} {i : Fin k}, v ∈ H.verts → (c v = i ↔ v ∈ P i) := fun {v i} hv ↦ by
    have hmem : v ∈ P (c v) := by simp only [c, hv, ↓reduceDIte]; exact (hex v hv).choose_spec
    exact ⟨fun h ↦ h ▸ hmem, fun hi ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hP.1 hne) hmem hi⟩
  refine ⟨c, ?_⟩
  rw [kCutCard_def, fullCutCard_def]; congr 1; ext e
  simp only [mem_kCutEdges_iff, mem_fullCutEdges_iff]
  exact and_congr_right fun he ↦ forall_congr' fun _ ↦ exists_congr fun v ↦
    and_congr_right fun hv ↦ hcv (H.inc_subset_verts he hv)

theorem maxKCut_eq_sSup_isWeakKPartition (H : MultiHypergraph V E) {k : ℕ} (hk : 0 < k) :
    H.maxKCut k = sSup { H.fullCutCard P | (P : Fin k → Finset V) (_ : H.IsWeakKPartition P) } := by
  classical
  refine le_antisymm ?_ (csSup_le' fun _ ⟨P, hP, hm⟩ ↦ ?_)
  · obtain ⟨c, hc⟩ := H.exists_kCutCard_eq_maxKCut hk
    obtain ⟨P, hP, hPc⟩ := H.exists_isWeakKPartition_fullCutCard_eq_kCutCard c
    rw [← hc, ← hPc]
    have hbdd : BddAbove { H.fullCutCard Q | (Q : Fin k → Finset V) (_ : H.IsWeakKPartition Q) } :=
      ⟨#H.edges, fun _ ⟨_, _, h⟩ ↦ h ▸ Finset.card_le_card
        (@Finset.filter_subset _ _ (Classical.decPred _) _)⟩
    exact le_csSup hbdd ⟨P, hP, rfl⟩
  · obtain ⟨c, hc⟩ := H.exists_kCutCard_eq_fullCutCard_of_isWeakKPartition hk hP
    rw [← hm, ← hc]; exact H.kCutCard_le_maxKCut k c

theorem exists_isKPartition_of_kCutCard_pos (H : MultiHypergraph V E) {k : ℕ} {c : V → Fin k}
    (hpos : 1 ≤ H.kCutCard k c) :
    ∃ P : Fin k → Finset V, H.IsKPartition P ∧ H.fullCutCard P = H.kCutCard k c := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos; rw [mem_kCutEdges_iff] at he
  have hweak := isWeakKPartition_colorPartition H c
  refine ⟨colorPartition H c, ?_, ?_⟩
  · rw [isKPartition_iff]; refine ⟨fun i ↦ ?_, hweak.1, hweak.2⟩
    obtain ⟨v, hv, hcv⟩ := he.2 i
    exact ⟨v, mem_colorPartition_iff.mpr ⟨H.inc_subset_verts he.1 hv, hcv⟩⟩
  · rw [fullCutCard_def, kCutCard_def, fullCutEdges_colorPartition]

theorem exists_isKPartition_fullCutCard_eq_maxKCut (H : MultiHypergraph V E) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ #H.verts) :
    ∃ P : Fin k → Finset V, H.IsKPartition P ∧ H.fullCutCard P = H.maxKCut k := by
  by_cases hzero : H.maxKCut k = 0
  · obtain ⟨P, hP⟩ := H.exists_isKPartition_of_le hk1 hk
    obtain ⟨c, hc⟩ := H.exists_kCutCard_eq_fullCutCard_of_isWeakKPartition hk1 hP.isWeakKPartition
    have hle : H.fullCutCard P ≤ 0 := hzero ▸ hc ▸ H.kCutCard_le_maxKCut k c
    exact ⟨P, hP, by omega⟩
  · obtain ⟨c, hc⟩ := H.exists_kCutCard_eq_maxKCut hk1
    obtain ⟨P, hP, hPc⟩ := H.exists_isKPartition_of_kCutCard_pos (by omega : 1 ≤ H.kCutCard k c)
    exact ⟨P, hP, hPc.trans hc⟩

theorem maxKCut_eq_sSup_isKPartition (H : MultiHypergraph V E) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ #H.verts) :
    H.maxKCut k = sSup { H.fullCutCard P | (P : Fin k → Finset V) (_ : H.IsKPartition P) } := by
  classical
  refine le_antisymm ?_ (csSup_le' fun _ ⟨P, hP, hm⟩ ↦ ?_)
  · obtain ⟨P, hP, hPm⟩ := H.exists_isKPartition_fullCutCard_eq_maxKCut hk1 hk
    rw [← hPm]
    have hbdd : BddAbove { H.fullCutCard Q | (Q : Fin k → Finset V) (_ : H.IsKPartition Q) } :=
      ⟨#H.edges, fun _ ⟨_, _, h⟩ ↦ h ▸ Finset.card_le_card
        (@Finset.filter_subset _ _ (Classical.decPred _) _)⟩
    exact le_csSup hbdd ⟨P, hP, rfl⟩
  · obtain ⟨c, hc⟩ := H.exists_kCutCard_eq_fullCutCard_of_isWeakKPartition hk1 hP.isWeakKPartition
    rw [← hm, ← hc]; exact H.kCutCard_le_maxKCut k c

theorem kCutEdges_two_eq_cutEdges (H : MultiHypergraph V E) (c : V → Fin 2) :
    H.kCutEdges 2 c =
      H.cutEdges (@Finset.filter V (fun v ↦ c v = 0) (Classical.decPred _) H.verts) := by
  ext e; simp only [mem_kCutEdges_iff, mem_cutEdges_iff, Fin.forall_fin_two,
    @Finset.mem_filter V _ (Classical.decPred _)]
  refine and_congr_right fun he ↦ ⟨fun ⟨⟨u, hu, hu0⟩, ⟨v, hv, hv1⟩⟩ ↦
    ⟨⟨u, hu, H.inc_subset_verts he hu, hu0⟩,
      ⟨v, hv, fun h ↦ by have : (1 : Fin 2) = 0 := hv1.symm.trans h.2; revert this; decide⟩⟩,
    fun ⟨⟨u, hu, _, hu0⟩, ⟨v, hv, hvnot⟩⟩ ↦ ?_⟩
  have hcv : c v ≠ 0 := fun h ↦ hvnot ⟨H.inc_subset_verts he hv, h⟩
  have hne : (c v).val ≠ 0 := fun h ↦ hcv (Fin.ext h)
  have hlt := (c v).isLt
  exact ⟨⟨u, hu, hu0⟩, ⟨v, hv, Fin.ext (by change (c v).val = 1; omega)⟩⟩

theorem fullCutEdges_two_eq_partitionCutEdges (H : MultiHypergraph V E) (P : Fin 2 → Finset V) :
    H.fullCutEdges P = H.partitionCutEdges P := by
  ext e; simp only [mem_fullCutEdges_iff, mem_partitionCutEdges_iff, Fin.forall_fin_two]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h0, h1⟩ ↦ ⟨0, 1, by decide, h0, h1⟩, ?_⟩
  rintro ⟨i, j, hij, hi, hj⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact ⟨hi, hj⟩ | exact ⟨hj, hi⟩

theorem maxKCut_two_eq_sSup_cutCard (H : MultiHypergraph V E) :
    H.maxKCut 2 = sSup (Set.range fun U : Finset V ↦ H.cutCard U) := by
  classical
  refine le_antisymm ?_ (csSup_le' fun _ ⟨U, hm⟩ ↦ ?_)
  · obtain ⟨c, hc⟩ := H.exists_kCutCard_eq_maxKCut (k := 2) (by decide)
    let U := @Finset.filter V (fun v ↦ c v = 0) (Classical.decPred _) H.verts
    rw [← hc, show H.kCutCard 2 c = H.cutCard U by
      rw [kCutCard_def, cutCard_def, kCutEdges_two_eq_cutEdges]]
    exact le_csSup ⟨#H.edges, by
      rintro _ ⟨W, rfl⟩; dsimp only; rw [cutCard_def]
      exact Finset.card_le_card (H.cutEdges_subset_edges W)⟩ ⟨U, rfl⟩
  · let c : V → Fin 2 := fun v ↦ if v ∈ U then 0 else 1
    have hcard : H.kCutCard 2 c = H.cutCard U := by
      rw [kCutCard_def, cutCard_def]; congr 1; ext e
      simp only [mem_kCutEdges_iff, mem_cutEdges_iff, Fin.forall_fin_two]
      exact and_congr_right fun _ ↦ and_congr (exists_congr fun _ ↦ by simp [c])
        (exists_congr fun _ ↦ by simp [c])
    dsimp only at hm; rw [← hm, ← hcard]; exact H.kCutCard_le_maxKCut 2 c

theorem exists_cutCard_eq_maxKCut_two (H : MultiHypergraph V E) :
    ∃ U : Finset V, U ⊆ H.verts ∧ H.cutCard U = H.maxKCut 2 := by
  classical
  obtain ⟨c, hc⟩ := H.exists_kCutCard_eq_maxKCut (k := 2) (by decide)
  exact ⟨_, @Finset.filter_subset V _ (Classical.decPred _) H.verts, by
    rw [cutCard_def, ← hc, kCutCard_def, kCutEdges_two_eq_cutEdges]⟩

/-- The *`(r, k)`-cut surplus* of `H`:
`(H.maxKCut k : ℝ) - ((stirlingSecond r k * k!) / k^r) * #H.edges`. -/
noncomputable def surplus (H : MultiHypergraph V E) (r k : ℕ) : ℝ :=
  (H.maxKCut k : ℝ) -
    ((Nat.stirlingSecond r k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ r) * (#H.edges : ℝ)

lemma surplus_def (H : MultiHypergraph V E) (r k : ℕ) :
    H.surplus r k = (H.maxKCut k : ℝ) -
      ((Nat.stirlingSecond r k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ r) * (#H.edges : ℝ) := rfl

end KCut

/-! ### Extremal degrees, pair codegrees, isolated vertices, `underlying`, and `adjMatrix` -/

section DegreesCodegreesUnderlying

variable {V E : Type*}

/-- Maximum vertex degree `Δ(H) = max_{v ∈ H.verts} d_H(v)` of `H`. -/
noncomputable def maxDegree (H : MultiHypergraph V E) : ℕ := H.verts.sup H.degree

lemma maxDegree_def (H : MultiHypergraph V E) : H.maxDegree = H.verts.sup H.degree := rfl

lemma degree_le_maxDegree (H : MultiHypergraph V E) (v : V) : H.degree v ≤ H.maxDegree := by
  by_cases hv : v ∈ H.verts
  · exact Finset.le_sup hv
  · rw [H.degree_eq_zero_of_notMem hv]; exact Nat.zero_le _

lemma maxDegree_le_iff {H : MultiHypergraph V E} {d : ℕ} :
    H.maxDegree ≤ d ↔ ∀ v ∈ H.verts, H.degree v ≤ d := Finset.sup_le_iff

/-- Pair codegree of `u, v : V` in `H`: `0` if `u = v`, else count of edges containing both. -/
noncomputable def pairCodegree (H : MultiHypergraph V E) (u v : V) : ℕ :=
  @ite _ (u = v) (Classical.dec _) 0
    #(@Finset.filter E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e) (Classical.decPred _) H.edges)

lemma pairCodegree_def (H : MultiHypergraph V E) (u v : V) :
    H.pairCodegree u v = @ite _ (u = v) (Classical.dec _) 0
      #(@Finset.filter E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e) (Classical.decPred _) H.edges) := rfl

@[simp, grind =] lemma pairCodegree_self (H : MultiHypergraph V E) (u : V) :
    H.pairCodegree u u = 0 := by
  classical
  change @ite _ (u = u) (Classical.dec _) 0 _ = 0
  rw [Subsingleton.elim (Classical.dec (u = u)) inferInstance, ite_eq_left_iff]
  exact fun h ↦ absurd rfl h

lemma pairCodegree_of_ne (H : MultiHypergraph V E) {u v : V} (huv : u ≠ v) :
    H.pairCodegree u v =
      #(@Finset.filter E (fun e ↦ u ∈ H.inc e ∧ v ∈ H.inc e) (Classical.decPred _) H.edges) := by
  classical
  change @ite _ (u = v) (Classical.dec _) 0 _ = _
  rw [Subsingleton.elim (Classical.dec (u = v)) inferInstance, ite_eq_right_iff]
  exact fun h ↦ absurd h huv

lemma pairCodegree_comm (H : MultiHypergraph V E) (u v : V) :
    H.pairCodegree u v = H.pairCodegree v u := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [H.pairCodegree_of_ne huv, H.pairCodegree_of_ne (Ne.symm huv)]
    congr 1; ext e; simp only [@Finset.mem_filter E _ (Classical.decPred _)]
    exact and_congr_right fun _ ↦ and_comm

lemma pairCodegree_eq_zero_of_notMem_left (H : MultiHypergraph V E) {u : V} (hu : u ∉ H.verts)
    (v : V) : H.pairCodegree u v = 0 := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [H.pairCodegree_of_ne huv, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he; rw [@Finset.mem_filter E _ (Classical.decPred _)] at he
    exact hu (H.inc_subset_verts he.1 he.2.1)

lemma pairCodegree_eq_zero_of_notMem_right (H : MultiHypergraph V E) (u : V) {v : V}
    (hv : v ∉ H.verts) : H.pairCodegree u v = 0 := by
  rw [H.pairCodegree_comm]; exact H.pairCodegree_eq_zero_of_notMem_left hv u

theorem sum_pairCodegree_right_of_isUniform {H : MultiHypergraph V E} {r : ℕ}
    (hH : H.IsUniform r) (u : V) :
    ∑ v ∈ H.verts, H.pairCodegree u v = (r - 1) * H.degree u := by
  classical
  have hterm : ∀ v ∈ H.verts, H.pairCodegree u v =
      ∑ e ∈ H.edges, if u ≠ v ∧ u ∈ H.inc e ∧ v ∈ H.inc e then 1 else 0 := fun v _ ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · rw [H.pairCodegree_of_ne huv, Finset.card_filter,
        Subsingleton.elim (Classical.decPred _) inferInstance]
      exact Finset.sum_congr rfl fun e _ ↦ by
        by_cases h : u ∈ H.inc e ∧ v ∈ H.inc e <;> simp [huv, h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hedge : ∀ e ∈ H.edges,
      (∑ v ∈ H.verts, if u ≠ v ∧ u ∈ H.inc e ∧ v ∈ H.inc e then 1 else 0) =
        if u ∈ H.inc e then r - 1 else 0 := fun e he ↦ by
    by_cases hu : u ∈ H.inc e
    · have hflt : (H.verts.filter fun v ↦ u ≠ v ∧ u ∈ H.inc e ∧ v ∈ H.inc e) =
          (H.inc e).erase u := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨_, hne, _, hv⟩ ↦ ⟨hne.symm, hv⟩,
          fun ⟨hne, hv⟩ ↦ ⟨H.inc_subset_verts he hv, hne.symm, hu, hv⟩⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), ← Finset.card_filter, hflt,
        Finset.card_erase_of_mem hu, hH e he]
    · simp [hu]
  rw [Finset.sum_congr rfl hedge, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm,
    degree_def]
  congr 2; ext e; rw [mem_incEdges_iff, Finset.mem_filter]

/-- Maximum pair codegree `max_{u, v ∈ H.verts} H.pairCodegree u v` of `H`. -/
noncomputable def maxPairCodegree (H : MultiHypergraph V E) : ℕ :=
  H.verts.sup fun u ↦ H.verts.sup fun v ↦ H.pairCodegree u v

lemma maxPairCodegree_def (H : MultiHypergraph V E) :
    H.maxPairCodegree = H.verts.sup fun u ↦ H.verts.sup fun v ↦ H.pairCodegree u v := rfl

lemma pairCodegree_le_maxPairCodegree (H : MultiHypergraph V E) (u v : V) :
    H.pairCodegree u v ≤ H.maxPairCodegree := by
  by_cases hu : u ∈ H.verts
  · by_cases hv : v ∈ H.verts
    · exact (Finset.le_sup (f := fun w ↦ H.pairCodegree u w) hv).trans
        (Finset.le_sup (f := fun x ↦ H.verts.sup fun w ↦ H.pairCodegree x w) hu)
    · rw [H.pairCodegree_eq_zero_of_notMem_right u hv]; exact Nat.zero_le _
  · rw [H.pairCodegree_eq_zero_of_notMem_left hu v]; exact Nat.zero_le _

lemma maxPairCodegree_le_iff {H : MultiHypergraph V E} {d : ℕ} :
    H.maxPairCodegree ≤ d ↔ ∀ u ∈ H.verts, ∀ v ∈ H.verts, H.pairCodegree u v ≤ d := by
  simp only [maxPairCodegree_def, Finset.sup_le_iff]

/-- Non-isolated vertices `{v ∈ H.verts | 0 < H.degree v}` of `H`. -/
noncomputable def nonIsolatedVerts (H : MultiHypergraph V E) : Finset V :=
  @Finset.filter V (fun v ↦ 0 < H.degree v) (Classical.decPred _) H.verts

lemma nonIsolatedVerts_def (H : MultiHypergraph V E) :
    H.nonIsolatedVerts = @Finset.filter V (fun v ↦ 0 < H.degree v)
      (Classical.decPred _) H.verts := rfl

@[simp, grind =] lemma mem_nonIsolatedVerts_iff {H : MultiHypergraph V E} {v : V} :
    v ∈ H.nonIsolatedVerts ↔ ∃ e ∈ H.edges, v ∈ H.inc e := by
  rw [nonIsolatedVerts_def, @Finset.mem_filter V _ (Classical.decPred _),
    degree_def, Finset.card_pos]
  exact ⟨fun ⟨_, e, he⟩ ↦ ⟨e, mem_incEdges_iff.mp he⟩,
    fun ⟨e, he, hv⟩ ↦ ⟨H.inc_subset_verts he hv, e, mem_incEdges_iff.mpr ⟨he, hv⟩⟩⟩

lemma nonIsolatedVerts_subset_verts (H : MultiHypergraph V E) : H.nonIsolatedVerts ⊆ H.verts :=
  @Finset.filter_subset V _ (Classical.decPred _) H.verts

theorem card_nonIsolatedVerts_le_mul_card_edges {H : MultiHypergraph V E} {r : ℕ}
    (hH : H.IsUniform r) : #H.nonIsolatedVerts ≤ r * #H.edges := by
  classical
  have hsub : H.nonIsolatedVerts ⊆ H.edges.biUnion H.inc := fun v hv ↦ by
    obtain ⟨e, he, hve⟩ := mem_nonIsolatedVerts_iff.mp hv; exact Finset.mem_biUnion.mpr ⟨e, he, hve⟩
  calc #H.nonIsolatedVerts ≤ #(H.edges.biUnion H.inc) := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ H.edges, #(H.inc e) := Finset.card_biUnion_le
    _ = r * #H.edges := by
        rw [Finset.sum_congr rfl fun e he ↦ hH e he, Finset.sum_const, smul_eq_mul, mul_comm]

section InduceInvariance

variable (H : MultiHypergraph V E) {S : Finset V}

lemma induce_edges_eq_self_of_forall_inc_subset (hS : ∀ e ∈ H.edges, H.inc e ⊆ S) :
    (H.induce S).edges = H.edges := by
  ext e; simp only [mem_induce_edges_iff]; exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, hS e he⟩⟩

lemma induce_inc_eq_self_of_forall_inc_subset (hS : ∀ e ∈ H.edges, H.inc e ⊆ S) (e : E) :
    (H.induce S).inc e = H.inc e := by
  by_cases he : e ∈ H.edges
  · exact induce_inc_of_mem ((H.induce_edges_eq_self_of_forall_inc_subset hS).symm ▸ he)
  · have he' : e ∉ (H.induce S).edges :=
      fun h ↦ he (H.induce_edges_eq_self_of_forall_inc_subset hS ▸ h)
    rw [(H.induce S).inc_eq_empty_of_notMem he', H.inc_eq_empty_of_notMem he]

lemma induce_kCutCard_eq_of_forall_inc_subset (hS : ∀ e ∈ H.edges, H.inc e ⊆ S) (k : ℕ)
    (c : V → Fin k) : (H.induce S).kCutCard k c = H.kCutCard k c := by
  rw [kCutCard_def, kCutCard_def]; congr 1; ext e
  simp only [mem_kCutEdges_iff, H.induce_edges_eq_self_of_forall_inc_subset hS,
    H.induce_inc_eq_self_of_forall_inc_subset hS]

theorem induce_maxKCut_eq_of_forall_inc_subset (hS : ∀ e ∈ H.edges, H.inc e ⊆ S) (k : ℕ) :
    (H.induce S).maxKCut k = H.maxKCut k := by
  simp only [maxKCut_def, H.induce_kCutCard_eq_of_forall_inc_subset hS]

theorem induce_surplus_eq_of_forall_inc_subset (hS : ∀ e ∈ H.edges, H.inc e ⊆ S) (r k : ℕ) :
    (H.induce S).surplus r k = H.surplus r k := by
  rw [surplus_def, surplus_def, H.induce_maxKCut_eq_of_forall_inc_subset hS,
    H.induce_edges_eq_self_of_forall_inc_subset hS]

lemma induce_degree_eq_of_forall_inc_subset (hS : ∀ e ∈ H.edges, H.inc e ⊆ S) (v : V) :
    (H.induce S).degree v = H.degree v := by
  simp only [degree_def]; congr 1; ext e
  simp only [mem_incEdges_iff, H.induce_edges_eq_self_of_forall_inc_subset hS,
    H.induce_inc_eq_self_of_forall_inc_subset hS]

theorem induce_maxDegree_eq_of_forall_inc_subset (hS : ∀ e ∈ H.edges, H.inc e ⊆ S) :
    (H.induce S).maxDegree = H.maxDegree :=
  le_antisymm (maxDegree_le_iff.mpr fun v _ ↦ by
    rw [H.induce_degree_eq_of_forall_inc_subset hS]; exact H.degree_le_maxDegree v)
    (maxDegree_le_iff.mpr fun v _ ↦ by
      rw [← H.induce_degree_eq_of_forall_inc_subset hS]; exact (H.induce S).degree_le_maxDegree v)

lemma induce_pairCodegree_eq_of_forall_inc_subset (hS : ∀ e ∈ H.edges, H.inc e ⊆ S) (u v : V) :
    (H.induce S).pairCodegree u v = H.pairCodegree u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [(H.induce S).pairCodegree_of_ne huv, H.pairCodegree_of_ne huv]; congr 1; ext e
    simp only [@Finset.mem_filter E _ (Classical.decPred _),
      H.induce_edges_eq_self_of_forall_inc_subset hS,
      H.induce_inc_eq_self_of_forall_inc_subset hS]

theorem induce_maxPairCodegree_eq_of_forall_inc_subset (hS : ∀ e ∈ H.edges, H.inc e ⊆ S) :
    (H.induce S).maxPairCodegree = H.maxPairCodegree :=
  le_antisymm (maxPairCodegree_le_iff.mpr fun u _ v _ ↦ by
    rw [H.induce_pairCodegree_eq_of_forall_inc_subset hS]
    exact H.pairCodegree_le_maxPairCodegree u v)
    (maxPairCodegree_le_iff.mpr fun u _ v _ ↦ by
      rw [← H.induce_pairCodegree_eq_of_forall_inc_subset hS]
      exact (H.induce S).pairCodegree_le_maxPairCodegree u v)

lemma inc_subset_nonIsolatedVerts {e : E} (he : e ∈ H.edges) : H.inc e ⊆ H.nonIsolatedVerts :=
  fun _ hv ↦ mem_nonIsolatedVerts_iff.mpr ⟨e, he, hv⟩

end InduceInvariance

/-- The *underlying `q`-multigraph* `H.underlying q`, replacing each `e ∈ H.edges` by all
`q`-subsets `f ⊆ H.inc e` indexed by `(e, f) : E × Finset V`. -/
noncomputable def underlying (H : MultiHypergraph V E) (q : ℕ) :
    MultiHypergraph V (E × Finset V) where
  verts := H.verts
  edges := @Finset.biUnion E (E × Finset V) (Classical.decEq _) H.edges fun e ↦
    ((H.inc e).powersetCard q).map ⟨fun f ↦ (e, f), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  inc p := @ite _ (p.1 ∈ H.edges ∧ p.2 ⊆ H.inc p.1 ∧ #p.2 = q) (Classical.dec _) p.2 ∅
  inc_subset_verts p hp := by
    classical
    rw [Subsingleton.elim (Classical.decEq _) inferInstance, Finset.mem_biUnion] at hp
    rcases hp with ⟨e, he, hp'⟩; rcases Finset.mem_map.mp hp' with ⟨f, hf, rfl⟩
    rcases Finset.mem_powersetCard.mp hf with ⟨hsub, hcard⟩
    change (@ite _ (e ∈ H.edges ∧ f ⊆ H.inc e ∧ #f = q) (Classical.dec _) f ∅) ⊆ H.verts
    rw [Subsingleton.elim (Classical.dec _) inferInstance,
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨he, hsub, hcard⟩ h]
    exact hsub.trans (H.inc_subset_verts he)
  inc_eq_empty_of_notMem p hp := by
    classical
    have hnot : ¬ (p.1 ∈ H.edges ∧ p.2 ⊆ H.inc p.1 ∧ #p.2 = q) := fun ⟨he, hsub, hcard⟩ ↦ hp <| by
      rw [Subsingleton.elim (Classical.decEq _) inferInstance, Finset.mem_biUnion]
      exact ⟨p.1, he, Finset.mem_map.mpr ⟨p.2, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, rfl⟩⟩
    change @ite _ (p.1 ∈ H.edges ∧ p.2 ⊆ H.inc p.1 ∧ #p.2 = q) (Classical.dec _) p.2 ∅ = ∅
    rw [Subsingleton.elim (Classical.dec _) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

lemma underlying_def (H : MultiHypergraph V E) (q : ℕ) :
    (H.underlying q).verts = H.verts ∧
      ∀ p : E × Finset V, (H.underlying q).inc p =
        @ite _ (p.1 ∈ H.edges ∧ p.2 ⊆ H.inc p.1 ∧ #p.2 = q) (Classical.dec _) p.2 ∅ :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma underlying_verts (H : MultiHypergraph V E) (q : ℕ) :
    (H.underlying q).verts = H.verts := rfl

@[simp, grind =] lemma mem_underlying_edges_iff {H : MultiHypergraph V E} {q : ℕ}
    {p : E × Finset V} :
    p ∈ (H.underlying q).edges ↔ p.1 ∈ H.edges ∧ p.2 ⊆ H.inc p.1 ∧ #p.2 = q := by
  classical
  change p ∈ @Finset.biUnion E (E × Finset V) (Classical.decEq _) H.edges _ ↔ _
  rw [Subsingleton.elim (Classical.decEq _) inferInstance, Finset.mem_biUnion]
  exact ⟨fun ⟨_, he, hp⟩ ↦ by
      rcases Finset.mem_map.mp hp with ⟨f, hf, rfl⟩
      exact ⟨he, (Finset.mem_powersetCard.mp hf).1, (Finset.mem_powersetCard.mp hf).2⟩,
    fun ⟨he, hsub, hcard⟩ ↦ ⟨p.1, he, Finset.mem_map.mpr
      ⟨p.2, Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, rfl⟩⟩⟩

lemma underlying_inc_of_mem {H : MultiHypergraph V E} {q : ℕ} {p : E × Finset V}
    (hp : p ∈ (H.underlying q).edges) : (H.underlying q).inc p = p.2 := by
  classical
  rw [(H.underlying_def q).2 p, Subsingleton.elim (Classical.dec _) inferInstance,
    ite_eq_left_iff.mpr fun h ↦ absurd (mem_underlying_edges_iff.mp hp) h]

theorem isUniform_underlying (H : MultiHypergraph V E) (q : ℕ) :
    (H.underlying q).IsUniform q := fun p hp ↦ by
  rw [underlying_inc_of_mem hp]; exact (mem_underlying_edges_iff.mp hp).2.2

private lemma card_underlying_filter_superset {H : MultiHypergraph V E} {r q : ℕ}
    (hH : H.IsUniform r) (A : Finset V) (hq : #A ≤ q) :
    #(@Finset.filter (E × Finset V) (fun p ↦ A ⊆ (H.underlying q).inc p)
        (Classical.decPred _) (H.underlying q).edges) =
      (r - #A).choose (q - #A) *
        #(@Finset.filter E (fun e ↦ A ⊆ H.inc e) (Classical.decPred _) H.edges) := by
  classical
  rw [Subsingleton.elim (Classical.decPred _) inferInstance,
    Subsingleton.elim (Classical.decPred _) inferInstance]
  let EA := H.edges.filter fun e ↦ A ⊆ H.inc e
  let S : Finset (Σ _ : E, Finset V) := EA.sigma fun e ↦ (H.inc e \ A).powersetCard (q - #A)
  have hbij : #S = #((H.underlying q).edges.filter fun p ↦ A ⊆ (H.underlying q).inc p) := by
    refine Finset.card_bij (fun x _ ↦ (x.1, A ∪ x.2)) ?_ ?_ ?_
    · rintro ⟨e, g⟩ hx; rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hx
      have hdisj : Disjoint A g :=
        Finset.disjoint_left.mpr fun _ hvA hvg ↦ (Finset.mem_sdiff.mp (hx.2.1 hvg)).2 hvA
      have hmem : (e, A ∪ g) ∈ (H.underlying q).edges := mem_underlying_edges_iff.mpr ⟨hx.1.1,
        Finset.union_subset hx.1.2 (hx.2.1.trans Finset.sdiff_subset),
        by rw [Finset.card_union_of_disjoint hdisj, hx.2.2]; omega⟩
      rw [Finset.mem_filter, underlying_inc_of_mem hmem]; exact ⟨hmem, Finset.subset_union_left⟩
    · rintro ⟨e₁, g₁⟩ h₁ ⟨e₂, g₂⟩ h₂ hEq
      rw [Finset.mem_sigma, Finset.mem_powersetCard] at h₁ h₂
      obtain rfl : e₁ = e₂ := (Prod.mk.inj hEq).1
      have hd₁ : Disjoint A g₁ := Finset.disjoint_left.mpr
        fun _ ha hg ↦ (Finset.mem_sdiff.mp (h₁.2.1 hg)).2 ha
      have hd₂ : Disjoint A g₂ := Finset.disjoint_left.mpr
        fun _ ha hg ↦ (Finset.mem_sdiff.mp (h₂.2.1 hg)).2 ha
      have hg : g₁ = g₂ := by
        simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂] using
          congrArg (fun s ↦ s \ A) (Prod.mk.inj hEq).2
      subst hg; rfl
    · intro p hp; rw [Finset.mem_filter] at hp; have hp' := mem_underlying_edges_iff.mp hp.1
      rw [underlying_inc_of_mem hp.1] at hp
      exact ⟨⟨p.1, p.2 \ A⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hp'.1,
          hp.2.trans hp'.2.1⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hp'.2.1 Finset.Subset.rfl,
          by rw [Finset.card_sdiff_of_subset hp.2, hp'.2.2]⟩⟩,
        Prod.ext rfl (Finset.union_sdiff_of_subset hp.2)⟩
  rw [← hbij, Finset.card_sigma]
  have hterm : ∀ e ∈ EA, #((H.inc e \ A).powersetCard (q - #A)) = (r - #A).choose (q - #A) :=
    fun e he ↦ by
      rw [Finset.mem_filter] at he
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset he.2, hH e he.1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

theorem card_edges_underlying_of_isUniform {H : MultiHypergraph V E} {r : ℕ}
    (hH : H.IsUniform r) (q : ℕ) : #(H.underlying q).edges = r.choose q * #H.edges := by
  classical
  have h := card_underlying_filter_superset (q := q) hH (∅ : Finset V) (Nat.zero_le q)
  simpa [Subsingleton.elim (Classical.decPred _) inferInstance] using h

theorem degree_underlying_of_isUniform {H : MultiHypergraph V E} {r q : ℕ}
    (hH : H.IsUniform r) (hq : 1 ≤ q) (v : V) :
    (H.underlying q).degree v = (r - 1).choose (q - 1) * H.degree v := by
  classical
  have h := card_underlying_filter_superset (q := q) hH ({v} : Finset V) (by simpa using hq)
  rw [Finset.card_singleton] at h
  have h1 : #((H.underlying q).incEdges v) =
      #(@Finset.filter (E × Finset V) (fun p ↦ {v} ⊆ (H.underlying q).inc p)
        (Classical.decPred _) (H.underlying q).edges) := by
    congr 1; ext p; simp [mem_incEdges_iff, Finset.singleton_subset_iff]
  have h2 : #(H.incEdges v) =
      #(@Finset.filter E (fun e ↦ {v} ⊆ H.inc e) (Classical.decPred _) H.edges) := by
    congr 1; ext e; simp [mem_incEdges_iff, Finset.singleton_subset_iff]
  rw [degree_def, degree_def, h1, h2]; exact h

theorem pairCodegree_underlying_of_isUniform {H : MultiHypergraph V E} {r q : ℕ}
    (hH : H.IsUniform r) (hq : 2 ≤ q) (u v : V) :
    (H.underlying q).pairCodegree u v = (r - 2).choose (q - 2) * H.pairCodegree u v := by
  classical
  by_cases huv : u = v
  · subst huv; simp
  · have h := card_underlying_filter_superset (q := q) hH ({u, v} : Finset V)
      (by simpa [Finset.card_pair huv] using hq)
    rw [Finset.card_pair huv] at h
    have h1 : (H.underlying q).pairCodegree u v =
        #(@Finset.filter (E × Finset V) (fun p ↦ {u, v} ⊆ (H.underlying q).inc p)
          (Classical.decPred _) (H.underlying q).edges) := by
      rw [(H.underlying q).pairCodegree_of_ne huv]
      congr 1; ext p; simp [Finset.insert_subset_iff]
    have h2 : H.pairCodegree u v =
        #(@Finset.filter E (fun e ↦ {u, v} ⊆ H.inc e) (Classical.decPred _) H.edges) := by
      rw [H.pairCodegree_of_ne huv]; congr 1; ext e; simp [Finset.insert_subset_iff]
    rw [h1, h2]; exact h

theorem maxDegree_underlying_of_isUniform {H : MultiHypergraph V E} {r q : ℕ}
    (hH : H.IsUniform r) (hq : 1 ≤ q) :
    (H.underlying q).maxDegree = (r - 1).choose (q - 1) * H.maxDegree := by
  refine le_antisymm (maxDegree_le_iff.mpr fun v _ ↦ by
    rw [degree_underlying_of_isUniform hH hq v]
    exact Nat.mul_le_mul_left _ (H.degree_le_maxDegree v)) ?_
  by_cases hc : (r - 1).choose (q - 1) = 0
  · simp [hc]
  · have hcpos : 0 < (r - 1).choose (q - 1) := Nat.pos_of_ne_zero hc
    have hle : H.maxDegree ≤ (H.underlying q).maxDegree / (r - 1).choose (q - 1) :=
      maxDegree_le_iff.mpr fun v _ ↦ by
        rw [Nat.le_div_iff_mul_le hcpos, mul_comm, ← degree_underlying_of_isUniform hH hq v]
        exact (H.underlying q).degree_le_maxDegree v
    rw [Nat.le_div_iff_mul_le hcpos, mul_comm] at hle; exact hle

theorem maxPairCodegree_underlying_of_isUniform {H : MultiHypergraph V E} {r q : ℕ}
    (hH : H.IsUniform r) (hq : 2 ≤ q) :
    (H.underlying q).maxPairCodegree = (r - 2).choose (q - 2) * H.maxPairCodegree := by
  refine le_antisymm (maxPairCodegree_le_iff.mpr fun u _ v _ ↦ by
    rw [pairCodegree_underlying_of_isUniform hH hq u v]
    exact Nat.mul_le_mul_left _ (H.pairCodegree_le_maxPairCodegree u v)) ?_
  by_cases hc : (r - 2).choose (q - 2) = 0
  · simp [hc]
  · have hcpos : 0 < (r - 2).choose (q - 2) := Nat.pos_of_ne_zero hc
    have hle : H.maxPairCodegree ≤ (H.underlying q).maxPairCodegree / (r - 2).choose (q - 2) :=
      maxPairCodegree_le_iff.mpr fun u _ v _ ↦ by
        rw [Nat.le_div_iff_mul_le hcpos, mul_comm, ← pairCodegree_underlying_of_isUniform hH hq u v]
        exact (H.underlying q).pairCodegree_le_maxPairCodegree u v
    rw [Nat.le_div_iff_mul_le hcpos, mul_comm] at hle; exact hle

/-- Real adjacency matrix of `G` on `G.verts`, with `(u, v)` entry
`(G.pairCodegree u.1 v.1 : ℝ)`. -/
noncomputable def adjMatrix (G : MultiHypergraph V E) : Matrix G.verts G.verts ℝ :=
  Matrix.of fun u v ↦ (G.pairCodegree u.val v.val : ℝ)

lemma adjMatrix_def (G : MultiHypergraph V E) :
    G.adjMatrix = Matrix.of fun u v ↦ (G.pairCodegree u.val v.val : ℝ) := rfl

@[simp] lemma adjMatrix_apply (G : MultiHypergraph V E) (u v : G.verts) :
    G.adjMatrix u v = (G.pairCodegree u.val v.val : ℝ) := rfl

theorem isSymm_adjMatrix (G : MultiHypergraph V E) : G.adjMatrix.IsSymm := by
  ext u v; simp [G.pairCodegree_comm]

theorem isHermitian_adjMatrix (G : MultiHypergraph V E) : G.adjMatrix.IsHermitian :=
  G.isSymm_adjMatrix

theorem adjMatrix_diag (G : MultiHypergraph V E) (u : G.verts) :
    G.adjMatrix u u = 0 := by simp

theorem sum_adjMatrix_eq_two_mul_card_edges {G : MultiHypergraph V E} (hG : G.IsUniform 2) :
    ∑ u : G.verts, ∑ v : G.verts, G.adjMatrix u v = 2 * (#G.edges : ℝ) := by
  have hnat : ∑ u : G.verts, ∑ v : G.verts, G.pairCodegree u.val v.val = 2 * #G.edges := by
    rw [Finset.sum_coe_sort G.verts (fun u ↦ ∑ v : G.verts, G.pairCodegree u v)]
    simp only [Finset.sum_coe_sort]
    have hrow : ∀ u ∈ G.verts, ∑ v ∈ G.verts, G.pairCodegree u v = G.degree u := fun u _ ↦ by
      simpa using sum_pairCodegree_right_of_isUniform hG u
    rw [Finset.sum_congr rfl hrow, G.sum_degree_eq_sum_card_inc,
      Finset.sum_congr rfl fun e he ↦ hG e he, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcast : (∑ u : G.verts, ∑ v : G.verts, G.adjMatrix u v) =
      ((∑ u : G.verts, ∑ v : G.verts, G.pairCodegree u.val v.val : ℕ) : ℝ) := by push_cast; simp
  rw [hcast, hnat]; push_cast; ring

private lemma mem_kCutEdges_two_pair_iff [DecidableEq V] {G : MultiHypergraph V E} {e : E}
    (he : e ∈ G.edges) {a b : V} (hinc : G.inc e = {a, b}) (c : V → Fin 2) :
    e ∈ G.kCutEdges 2 c ↔ c a ≠ c b := by
  rw [mem_kCutEdges_iff]
  refine ⟨fun ⟨_, h⟩ hEq ↦ ?_, fun hne ↦ ⟨he, fun i ↦ ?_⟩⟩
  · obtain ⟨u, hu, hu0⟩ := h 0; obtain ⟨v, hv, hv1⟩ := h 1
    rw [hinc, Finset.mem_insert, Finset.mem_singleton] at hu hv
    have : c u = c v := by rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      first | rfl | exact hEq | exact hEq.symm
    rw [hu0, hv1] at this; exact (by decide : (0 : Fin 2) ≠ 1) this
  · have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 :=
      fun z ↦ (eq_or_ne z 0).imp id fun hz ↦ Fin.ext (by omega)
    rcases hfin2 i with rfl | rfl
    · rcases hfin2 (c a) with ha | ha
      · exact ⟨a, hinc ▸ Finset.mem_insert_self _ _, ha⟩
      · exact ⟨b, hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          (hfin2 (c b)).resolve_right fun hb ↦ hne (ha.trans hb.symm)⟩
    · rcases hfin2 (c a) with ha | ha
      · exact ⟨b, hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          (hfin2 (c b)).resolve_left fun hb ↦ hne (ha.trans hb.symm)⟩
      · exact ⟨a, hinc ▸ Finset.mem_insert_self _ _, ha⟩

private lemma sum_adjMatrix_mul_eq_cutCard {G : MultiHypergraph V E} (hG : G.IsUniform 2)
    [DecidableEq V] {x : G.verts → ℝ} (hx : ∀ u, x u ∈ ({-1, 1} : Set ℝ)) :
    -(1 / 2 : ℝ) * ∑ u : G.verts, ∑ v : G.verts, G.adjMatrix u v * x u * x v =
      2 * (G.kCutCard 2 (fun v ↦ if hv : v ∈ G.verts then (if x ⟨v, hv⟩ = 1 then 0 else 1)
        else 0) : ℝ) - (#G.edges : ℝ) := by
  classical
  let c : V → Fin 2 := fun v ↦ if hv : v ∈ G.verts then (if x ⟨v, hv⟩ = 1 then 0 else 1) else 0
  have hexpand : ∀ u v : G.verts, G.adjMatrix u v * x u * x v =
      ∑ e ∈ G.edges, if u ≠ v ∧ u.val ∈ G.inc e ∧ v.val ∈ G.inc e then x u * x v else 0 :=
    fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · rw [adjMatrix_apply, G.pairCodegree_of_ne (fun h ↦ huv (Subtype.ext h)),
          Finset.card_filter, Subsingleton.elim (Classical.decPred _) inferInstance,
          Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ ↦ by
          by_cases hc : u.val ∈ G.inc e ∧ v.val ∈ G.inc e <;> simp [huv, hc]
  have hedge : ∀ e ∈ G.edges,
      (∑ u : G.verts, ∑ v : G.verts,
        if u ≠ v ∧ u.val ∈ G.inc e ∧ v.val ∈ G.inc e then x u * x v else 0) =
        if e ∈ G.kCutEdges 2 c then (-2 : ℝ) else 2 := fun e he ↦ by
    obtain ⟨a₀, b₀, hab, hinc⟩ := Finset.card_eq_two.mp (hG e he)
    let a : G.verts := ⟨a₀, G.inc_subset_verts he (hinc ▸ Finset.mem_insert_self _ _)⟩
    let b : G.verts :=
      ⟨b₀, G.inc_subset_verts he (hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hab' : a ≠ b := fun h ↦ hab (congrArg Subtype.val h)
    have hsub : ∀ {f : G.verts → ℝ}, (∀ u, u ≠ a → u ≠ b → f u = 0) →
        ∑ u : G.verts, f u = f a + f b := fun {f} hf ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun u _ hu ↦
        hf u (fun h ↦ hu (by simp [h])) (fun h ↦ hu (by simp [h]))), Finset.sum_pair hab']
    have hkill : ∀ u : G.verts, u ≠ a → u ≠ b → u.val ∉ G.inc e := fun u hua hub hmem ↦ by
      rw [hinc, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim (fun h ↦ hua (Subtype.ext h)) (fun h ↦ hub (Subtype.ext h))
    have hsum2 : (∑ u : G.verts, ∑ v : G.verts,
        if u ≠ v ∧ u.val ∈ G.inc e ∧ v.val ∈ G.inc e then x u * x v else 0) = 2 * (x a * x b) := by
      rw [hsub fun u hua hub ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hkill u hua hub]]
      have ha_s : (∑ v : G.verts,
          if a ≠ v ∧ a.val ∈ G.inc e ∧ v.val ∈ G.inc e then x a * x v else 0) = x a * x b := by
        rw [hsub fun v hva hvb ↦ by simp [hkill v hva hvb]]; simp [a, b, hab', hinc]
      have hb_s : (∑ v : G.verts,
          if b ≠ v ∧ b.val ∈ G.inc e ∧ v.val ∈ G.inc e then x b * x v else 0) = x b * x a := by
        rw [hsub fun v hva hvb ↦ by simp [hkill v hva hvb]]; simp [a, b, hab'.symm, hinc]
      rw [ha_s, hb_s, mul_comm (x b) (x a)]; ring
    rw [hsum2]; simp only [mem_kCutEdges_two_pair_iff he hinc c]
    have ha := hx a; have hb := hx b
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [c, a, b, G.inc_subset_verts he (hinc ▸ Finset.mem_insert_self _ _),
        G.inc_subset_verts he (hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        ha, hb] <;> norm_num
  have hsum : ∑ u : G.verts, ∑ v : G.verts, G.adjMatrix u v * x u * x v =
      ∑ e ∈ G.edges, (if e ∈ G.kCutEdges 2 c then (-2 : ℝ) else 2) := by
    simp_rw [hexpand, Finset.sum_comm (s := Finset.univ) (t := G.edges)]
    exact Finset.sum_congr rfl hedge
  have hcut_sum : ∑ e ∈ G.edges, (if e ∈ G.kCutEdges 2 c then (-2 : ℝ) else 2) =
      2 * (#G.edges : ℝ) - 4 * (G.kCutCard 2 c : ℝ) := by
    have hsplit : ∀ e ∈ G.edges, (if e ∈ G.kCutEdges 2 c then (-2 : ℝ) else 2) =
        2 - (if e ∈ G.kCutEdges 2 c then (4 : ℝ) else 0) := fun _ _ ↦ by split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (G.kCutEdges_subset_edges 2 c), kCutCard_def]
    ring
  rw [hsum, hcut_sum]; ring

/-- For a `2`-uniform multi-hypergraph `G`, `G.adjMatrix.cutSurplus = 2 * G.surplus 2 2`. -/
theorem cutSurplus_adjMatrix {G : MultiHypergraph V E} (hG : G.IsUniform 2) :
    G.adjMatrix.cutSurplus = 2 * G.surplus 2 2 := by
  classical
  have hsurp : 2 * G.surplus 2 2 = 2 * (G.maxKCut 2 : ℝ) - (#G.edges : ℝ) := by
    have hcoef : (Nat.stirlingSecond 2 2 : ℝ) * ((2 : ℕ).factorial : ℝ) / ((2 : ℕ) : ℝ) ^ 2 =
        1 / 2 := by simp [Nat.stirlingSecond]; norm_num
    rw [surplus_def, hcoef]; ring
  rw [hsurp]
  refine le_antisymm ?_ ?_
  · rw [Matrix.cutSurplus_le_iff]; intro x hx; rw [sum_adjMatrix_mul_eq_cutCard hG hx]
    have hle : (G.kCutCard 2 (fun v ↦ if hv : v ∈ G.verts then
        (if x ⟨v, hv⟩ = 1 then 0 else 1) else 0) : ℝ) ≤ (G.maxKCut 2 : ℝ) :=
      Nat.cast_le.mpr (G.kCutCard_le_maxKCut 2 _)
    linarith
  · obtain ⟨c, hc⟩ := G.exists_kCutCard_eq_maxKCut (k := 2) (by decide)
    let x : G.verts → ℝ := fun u ↦ if c u.val = 0 then 1 else -1
    have hx : ∀ u, x u ∈ ({-1, 1} : Set ℝ) := fun u ↦ by by_cases h : c u.val = 0 <;> simp [x, h]
    have hce : G.kCutCard 2 (fun v ↦ if hv : v ∈ G.verts then
        (if x ⟨v, hv⟩ = 1 then 0 else 1) else 0) = G.kCutCard 2 c :=
      G.kCutCard_congr_on_verts fun v hv ↦ by
        simp only [hv, ↓reduceDIte, x]
        have h01 : c v = 0 ∨ c v = 1 := match c v with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        rcases h01 with h | h <;> simp [h]; norm_num
    have hval : -(1 / 2 : ℝ) * ∑ u : G.verts, ∑ v : G.verts, G.adjMatrix u v * x u * x v =
        2 * (G.maxKCut 2 : ℝ) - (#G.edges : ℝ) := by
      rw [sum_adjMatrix_mul_eq_cutCard hG hx, hce, hc]
    rw [← hval, Matrix.cutSurplus_def]
    refine le_csSup ⟨(1 / 2 : ℝ) * ∑ i, ∑ j, |G.adjMatrix i j|, ?_⟩ ⟨x, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : ∀ i, |y i| ≤ 1 := fun i ↦ by rcases hy i with h | h <;> [rw [h]; rw [h]] <;> norm_num
    have habs : |∑ i, ∑ j, G.adjMatrix i j * y i * y j| ≤ ∑ i, ∑ j, |G.adjMatrix i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]
          calc |G.adjMatrix i j| * |y i| * |y j| ≤ |G.adjMatrix i j| * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hy1 i) (abs_nonneg _)) (hy1 j)
                  (abs_nonneg _) (by positivity)
            _ = |G.adjMatrix i j| := by ring))
    calc -(1 / 2 : ℝ) * ∑ i, ∑ j, G.adjMatrix i j * y i * y j
        ≤ |-(1 / 2 : ℝ) * ∑ i, ∑ j, G.adjMatrix i j * y i * y j| := le_abs_self _
      _ = (1 / 2 : ℝ) * |∑ i, ∑ j, G.adjMatrix i j * y i * y j| := by
            rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, |G.adjMatrix i j| := mul_le_mul_of_nonneg_left habs (by norm_num)

theorem half_mul_cutSurplus_adjMatrix {G : MultiHypergraph V E} (hG : G.IsUniform 2) :
    G.adjMatrix.cutSurplus / 2 = G.surplus 2 2 := by rw [cutSurplus_adjMatrix hG]; ring

end DegreesCodegreesUnderlying

/-! ### Erdős–Kleitman Random `k`-Cut Expectation -/

section ErdosKleitman

variable {V E : Type*}

/-- **Erdős–Kleitman random `k`-cut count identity (`ℕ`)**. -/
theorem sum_kCutCard_eq_nat [DecidableEq V] {H : MultiHypergraph V E} {r k : ℕ}
    (hH : H.IsUniform r) (hk : 0 < k) :
    ∑ c : H.verts → Fin k,
        H.kCutCard k (fun v ↦ if hv : v ∈ H.verts then c ⟨v, hv⟩ else ⟨0, hk⟩) =
      Nat.stirlingSecond r k * k.factorial * k ^ (#H.verts - r) * #H.edges := by
  let extC : (H.verts → Fin k) → V → Fin k :=
    fun c v ↦ if hv : v ∈ H.verts then c ⟨v, hv⟩ else ⟨0, hk⟩
  have hcard : ∀ c : H.verts → Fin k,
      H.kCutCard k (extC c) =
        ∑ e ∈ H.edges, if ∀ i : Fin k, ∃ v ∈ H.inc e, extC c v = i then 1 else 0 := by
    intro c
    classical
    rw [kCutCard_def, kCutEdges_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun e _ ↦ by congr 1
  change ∑ c : H.verts → Fin k, H.kCutCard k (extC c) = _
  simp_rw [hcard]; rw [Finset.sum_comm]
  have hedge : ∀ e ∈ H.edges,
      (∑ c : H.verts → Fin k, if ∀ i : Fin k, ∃ v ∈ H.inc e, extC c v = i then 1 else 0) =
        Nat.stirlingSecond r k * k.factorial * k ^ (#H.verts - r) := fun e he ↦ by
    classical
    let S : Finset H.verts := H.verts.attach.filter fun v ↦ v.val ∈ H.inc e
    have hScard : #S = r := by
      have hbij : #S = #(H.inc e) := Finset.card_bij (fun v _ ↦ v.val)
        (fun _ hv ↦ (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
          ⟨⟨v, H.inc_subset_verts he hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩, rfl⟩
      rw [hbij, hH e he]
    let eqv : (H.verts → Fin k) ≃ (S → Fin k) × ({v : H.verts // v ∉ S} → Fin k) :=
      { toFun := fun c ↦ (fun v ↦ c v.val, fun v ↦ c v.val)
        invFun := fun fg v ↦ if hv : v ∈ S then fg.1 ⟨v, hv⟩ else fg.2 ⟨v, hv⟩
        left_inv := fun _ ↦ funext fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]
        right_inv := fun _ ↦ Prod.ext (funext fun v ↦ by simp [v.property])
          (funext fun v ↦ by simp [v.property]) }
    have hsurj : ∀ c : H.verts → Fin k,
        (∀ i : Fin k, ∃ v ∈ H.inc e, extC c v = i) ↔ Function.Surjective (eqv c).1 := fun c ↦
      ⟨fun h i ↦ let ⟨v, hv, hcv⟩ := h i
         ⟨⟨⟨v, H.inc_subset_verts he hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩⟩,
           by simpa [eqv, extC, H.inc_subset_verts he hv] using hcv⟩,
       fun h i ↦ let ⟨⟨⟨v, hv⟩, hvS⟩, hcv⟩ := h i
         ⟨v, (Finset.mem_filter.mp hvS).2, by simpa [eqv, extC, hv] using hcv⟩⟩
    rw [← Finset.card_filter]
    have hfilt_eq : #{c : H.verts → Fin k | ∀ i : Fin k, ∃ v ∈ H.inc e, extC c v = i} =
        #{p : (S → Fin k) × ({v : H.verts // v ∉ S} → Fin k) | Function.Surjective p.1} :=
      Finset.card_bij (fun c _ ↦ eqv c)
        (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hsurj c).mp (Finset.mem_filter.mp hc).2⟩)
        (fun _ _ _ _ h ↦ eqv.injective h) fun p hp ↦
          ⟨eqv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsurj _).mpr
            (by rw [eqv.apply_symm_apply]; exact (Finset.mem_filter.mp hp).2)⟩,
            eqv.apply_symm_apply p⟩
    have hprod_filt :
        Finset.univ.filter (fun p : (S → Fin k) × ({v : H.verts // v ∉ S} → Fin k) ↦
          Function.Surjective p.1) =
          (Finset.univ.filter (fun f : S → Fin k ↦ Function.Surjective f)) ×ˢ Finset.univ := by
      ext ⟨f, g⟩; simp
    have hcomp_card : Fintype.card {v : H.verts // v ∉ S} = #H.verts - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hScard]
    rw [hfilt_eq, hprod_filt, Finset.card_product, Finset.card_filter_surjective,
      Fintype.card_coe, hScard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      hcomp_card, mul_comm k.factorial]
  rw [Finset.sum_congr rfl hedge, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_kCutCard_eq [DecidableEq V] {H : MultiHypergraph V E} {r k : ℕ}
    (hH : H.IsUniform r) (hk : 0 < k) :
    ∑ c : H.verts → Fin k,
        (H.kCutCard k (fun v ↦ if hv : v ∈ H.verts then c ⟨v, hv⟩ else ⟨0, hk⟩) : ℝ) =
      ((Nat.stirlingSecond r k : ℝ) * (k.factorial : ℝ) * (k : ℝ) ^ (#H.verts - r)) *
        (#H.edges : ℝ) := by exact_mod_cast sum_kCutCard_eq_nat hH hk

theorem avg_kCutCard_eq [DecidableEq V] {H : MultiHypergraph V E} {r k : ℕ}
    (hH : H.IsUniform r) (hk : 0 < k) :
    (∑ c : H.verts → Fin k,
        (H.kCutCard k (fun v ↦ if hv : v ∈ H.verts then c ⟨v, hv⟩ else ⟨0, hk⟩) : ℝ)) /
        (k : ℝ) ^ #H.verts =
      ((Nat.stirlingSecond r k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ r) * (#H.edges : ℝ) := by
  rw [sum_kCutCard_eq hH hk]
  by_cases he : #H.edges = 0
  · simp [he]
  · obtain ⟨e, heH⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero he)
    have hrn : r ≤ #H.verts := by
      rw [← hH e heH]; exact Finset.card_le_card (H.inc_subset_verts heH)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hpow : (k : ℝ) ^ #H.verts = (k : ℝ) ^ (#H.verts - r) * (k : ℝ) ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hrn]
    rw [hpow]; field_simp [hk_ne]

/-- **Erdős–Kleitman surplus nonnegativity**: `0 ≤ H.surplus r k` for `r`-uniform `H`, `0 < k`. -/
theorem surplus_nonneg {H : MultiHypergraph V E} {r k : ℕ} (hH : H.IsUniform r) (hk : 0 < k) :
    0 ≤ H.surplus r k := by
  classical
  rw [surplus_def, sub_nonneg, ← avg_kCutCard_eq hH hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ #H.verts := by positivity
  rw [div_le_iff₀ hk_pos]
  calc ∑ c : H.verts → Fin k,
        (H.kCutCard k (fun v ↦ if hv : v ∈ H.verts then c ⟨v, hv⟩ else ⟨0, hk⟩) : ℝ)
      ≤ ∑ _ : H.verts → Fin k, (H.maxKCut k : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Nat.cast_le.mpr (H.kCutCard_le_maxKCut k _)
    _ = (H.maxKCut k : ℝ) * (k : ℝ) ^ #H.verts := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]

end ErdosKleitman

/-! ### Superadditivity of `2`-Cut Surplus Across Disjoint Induced Subgraphs -/

section DisjointInduce

variable {V E : Type*}

private lemma card_filter_half_of_inv {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (P : (α → Fin 2) → Prop) [DecidablePred P]
    (hP : ∀ ω, P (Function.update ω a (ω a + 1)) ↔ ¬ P ω) :
    2 * #{ω : α → Fin 2 | P ω} = Fintype.card (α → Fin 2) := by
  let flip : (α → Fin 2) → α → Fin 2 := fun ω ↦ Function.update ω a (ω a + 1)
  have h2 : ∀ t : Fin 2, t + 1 + 1 = t := by decide
  have hinv : ∀ ω, flip (flip ω) = ω := fun ω ↦ funext fun z ↦ by
    by_cases hz : z = a
    · subst hz; simp only [flip, Function.update_self, h2]
    · simp [flip, hz]
  have hbij : #{ω : α → Fin 2 | P ω} = #{ω : α → Fin 2 | ¬ P ω} :=
    Finset.card_bij (fun ω _ ↦ flip ω)
      (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hstep := hP (flip ω)
        rw [show Function.update (flip ω) a (flip ω a + 1) = flip (flip ω) from rfl, hinv] at hstep
        exact hstep.mp (Finset.mem_filter.mp hω).2⟩)
      (fun ω₁ _ ω₂ _ h ↦ by have := congrArg flip h; rwa [hinv, hinv] at this)
      fun ω hω ↦ ⟨flip ω, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hP ω).mpr (Finset.mem_filter.mp hω).2⟩, hinv ω⟩
  have htot : #{ω : α → Fin 2 | P ω} + #{ω : α → Fin 2 | ¬ P ω} = Fintype.card (α → Fin 2) := by
    convert Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (α → Fin 2))) P
    exact Finset.card_univ.symm
  rw [← hbij] at htot; omega

/-- **Superadditivity of `2`-cut surplus across disjoint vertex subsets**. -/
theorem surplus_sum_induce_le {ι : Type*} {G : MultiHypergraph V E} (hG : G.IsUniform 2)
    (s : Finset ι) (S : ι → Finset V) (hdisj : (s : Set ι).PairwiseDisjoint S)
    (hS : ∀ i ∈ s, S i ⊆ G.verts) :
    ∑ i ∈ s, (G.induce (S i)).surplus 2 2 ≤ G.surplus 2 2 := by
  classical
  have hc_ex : ∀ i, ∃ c : V → Fin 2,
      (G.induce (S i)).kCutCard 2 c = (G.induce (S i)).maxKCut 2 :=
    fun i ↦ (G.induce (S i)).exists_kCutCard_eq_maxKCut (by decide)
  let cᵢ : ι → V → Fin 2 := fun i ↦ (hc_ex i).choose
  have hcᵢ : ∀ i, (G.induce (S i)).kCutCard 2 (cᵢ i) = (G.induce (S i)).maxKCut 2 :=
    fun i ↦ (hc_ex i).choose_spec
  let R : Finset V := G.verts \ s.biUnion S
  let idx : G.verts → s ⊕ R := fun v ↦
    if h : ∃ i ∈ s, v.val ∈ S i then Sum.inl ⟨h.choose, h.choose_spec.1⟩
    else Sum.inr ⟨v.val,
      Finset.mem_sdiff.mpr ⟨v.property, fun hm ↦ h (Finset.mem_biUnion.mp hm)⟩⟩
  let baseC : G.verts → Fin 2 := fun v ↦
    if h : ∃ i ∈ s, v.val ∈ S i then cᵢ h.choose v.val else 0
  have hidx_mem : ∀ {v : G.verts} {i : ι} (hi : i ∈ s),
      v.val ∈ S i → idx v = Sum.inl ⟨i, hi⟩ ∧ baseC v = cᵢ i v.val := fun {v i} hi hvi ↦ by
    have h : ∃ j ∈ s, v.val ∈ S j := ⟨i, hi, hvi⟩
    have hch : h.choose = i := by_contra fun hne ↦
      Finset.disjoint_left.mp (hdisj h.choose_spec.1 hi hne) h.choose_spec.2 hvi
    simp only [idx, baseC, h, ↓reduceDIte, hch, and_self]
  let col : ((s ⊕ R) → Fin 2) → V → Fin 2 :=
    fun ω v ↦ if hv : v ∈ G.verts then baseC ⟨v, hv⟩ + ω (idx ⟨v, hv⟩) else 0
  let E_in : Finset E := s.biUnion fun i ↦ (G.induce (S i)).edges
  have hEdisj : (s : Set ι).PairwiseDisjoint fun i ↦ (G.induce (S i)).edges :=
    fun i hi j hj hij ↦ Finset.disjoint_left.mpr fun e hei hej ↦ by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hG e (mem_induce_edges_iff.mp hei).1]; decide)
      exact Finset.disjoint_left.mp (hdisj hi hj hij)
        ((mem_induce_edges_iff.mp hei).2 hv) ((mem_induce_edges_iff.mp hej).2 hv)
  have hEin_sub : E_in ⊆ G.edges := Finset.biUnion_subset.mpr fun _ _ _ he ↦
    (mem_induce_edges_iff.mp he).1
  have hedge_in : ∀ i ∈ s, ∀ e ∈ (G.induce (S i)).edges, ∀ ω,
      (e ∈ G.kCutEdges 2 (col ω) ↔ e ∈ (G.induce (S i)).kCutEdges 2 (cᵢ i)) := by
    intro i hi e he ω
    have heG := (mem_induce_edges_iff.mp he).1; have heS := (mem_induce_edges_iff.mp he).2
    have hshift : ∀ w ∈ G.inc e, col ω w = cᵢ i w + ω (Sum.inl ⟨i, hi⟩) := fun w hw ↦ by
      obtain ⟨h1, h2⟩ := hidx_mem (v := ⟨w, hS i hi (heS hw)⟩) hi (heS hw)
      simp only [col, hS i hi (heS hw), ↓reduceDIte, h1, h2]
    simp only [mem_kCutEdges_iff, heG, he, true_and, induce_inc_of_mem he]
    have h2 : ∀ z : Fin 2, z + z = 0 := by decide
    refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
    · obtain ⟨w, hw, hcw⟩ := h (j + ω (Sum.inl ⟨i, hi⟩))
      have h1 := hshift w hw; rw [hcw] at h1
      exact ⟨w, hw, by rw [← add_zero (cᵢ i w), ← h2 (ω (Sum.inl ⟨i, hi⟩)), ← add_assoc, ← h1,
        add_assoc, h2, add_zero]⟩
    · obtain ⟨w, hw, hcw⟩ := h (j + ω (Sum.inl ⟨i, hi⟩))
      exact ⟨w, hw, by rw [hshift w hw, hcw, add_assoc, h2, add_zero]⟩
  have hedge_out : ∀ e ∈ G.edges \ E_in,
      2 * #{ω : (s ⊕ R) → Fin 2 | e ∈ G.kCutEdges 2 (col ω)} =
        Fintype.card ((s ⊕ R) → Fin 2) := by
    intro e he; rw [Finset.mem_sdiff] at he
    obtain ⟨a₀, b₀, hab, hinc⟩ := Finset.card_eq_two.mp (hG e he.1)
    let a : G.verts := ⟨a₀, G.inc_subset_verts he.1 (hinc ▸ Finset.mem_insert_self _ _)⟩
    let b : G.verts := ⟨b₀, G.inc_subset_verts he.1
      (hinc ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    have hidx_ne : idx a ≠ idx b := fun hEq ↦ by
      cases ha_eq : idx a with
      | inl p =>
        have hb_eq : idx b = Sum.inl p := ha_eq ▸ hEq.symm
        have hmS : ∀ {v : G.verts}, idx v = Sum.inl p → v.val ∈ S p.val := fun {v} hv ↦ by
          dsimp only [idx] at hv; split_ifs at hv with hex
          obtain ⟨rfl⟩ := Sum.inl.inj hv; exact hex.choose_spec.2
        exact he.2 (Finset.mem_biUnion.mpr ⟨p.val, p.property,
          mem_induce_edges_iff.mpr ⟨he.1, fun w hw ↦ by
            rw [hinc, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> [exact hmS ha_eq; exact hmS hb_eq]⟩⟩)
      | inr qa =>
        have hb_eq : idx b = Sum.inr qa := ha_eq ▸ hEq.symm
        have hval : ∀ {v : G.verts}, idx v = Sum.inr qa → v.val = qa.val := fun {v} hv ↦ by
          dsimp only [idx] at hv; split_ifs at hv; exact congrArg Subtype.val (Sum.inr.inj hv)
        exact hab ((hval ha_eq).trans (hval hb_eq).symm)
    have hres := card_filter_half_of_inv (idx a) (fun ω ↦ e ∈ G.kCutEdges 2 (col ω)) fun ω ↦ by
      rw [mem_kCutEdges_two_pair_iff he.1 hinc, mem_kCutEdges_two_pair_iff he.1 hinc]
      have ha_f : col (Function.update ω (idx a) (ω (idx a) + 1)) a.val = col ω a.val + 1 := by
        simp only [col, a.property, ↓reduceDIte, Function.update_self, add_assoc]
      have hb_f : col (Function.update ω (idx a) (ω (idx a) + 1)) b.val = col ω b.val := by
        simp only [col, b.property, ↓reduceDIte, Function.update_of_ne hidx_ne.symm]
      rw [ha_f, hb_f]; exact (by decide : ∀ z w : Fin 2, z + 1 ≠ w ↔ ¬ z ≠ w) _ _
    convert hres
  let Ω := (s ⊕ R) → Fin 2
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
  have hsum_ω : (∑ ω : Ω, (G.kCutCard 2 (col ω) : ℝ)) =
      (Fintype.card Ω : ℝ) * (∑ i ∈ s, ((G.induce (S i)).maxKCut 2 : ℝ) +
        (1 / 2 : ℝ) * (#(G.edges \ E_in) : ℝ)) := by
    have h1 : ∀ ω : Ω, (G.kCutCard 2 (col ω) : ℝ) =
        ∑ e ∈ G.edges, if e ∈ G.kCutEdges 2 (col ω) then (1 : ℝ) else 0 := fun ω ↦ by
      rw [kCutCard_def, ← Finset.inter_eq_right.mpr (G.kCutEdges_subset_edges 2 (col ω)),
        ← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      simp only [Finset.mem_filter, he, true_and]
      by_cases h : e ∈ G.kCutEdges 2 (col ω) <;> simp [h]
    simp_rw [h1]; rw [Finset.sum_comm]
    calc (∑ e ∈ G.edges, ∑ ω : Ω, if e ∈ G.kCutEdges 2 (col ω) then (1 : ℝ) else 0)
        = (∑ e ∈ E_in, ∑ ω : Ω, if e ∈ G.kCutEdges 2 (col ω) then (1 : ℝ) else 0) +
            (∑ e ∈ G.edges \ E_in, ∑ ω : Ω, if e ∈ G.kCutEdges 2 (col ω) then (1 : ℝ) else 0) := by
          rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hEin_sub]
      _ = (Fintype.card Ω : ℝ) * ∑ i ∈ s, ((G.induce (S i)).maxKCut 2 : ℝ) +
            (Fintype.card Ω : ℝ) * ((1 / 2 : ℝ) * (#(G.edges \ E_in) : ℝ)) := by
          congr 1
          · have hterm : ∀ i ∈ s, (∑ e ∈ (G.induce (S i)).edges,
                ∑ ω : Ω, if e ∈ G.kCutEdges 2 (col ω) then (1 : ℝ) else 0) =
                (Fintype.card Ω : ℝ) * ((G.induce (S i)).maxKCut 2 : ℝ) := fun i hi ↦ by
              have hc : ∀ e ∈ (G.induce (S i)).edges,
                  (∑ ω : Ω, if e ∈ G.kCutEdges 2 (col ω) then (1 : ℝ) else 0) =
                    if e ∈ (G.induce (S i)).kCutEdges 2 (cᵢ i) then (Fintype.card Ω : ℝ) else 0 :=
                fun e he ↦ by simp_rw [hedge_in i hi e he]; split_ifs <;> simp
              rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
                Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr ((G.induce (S i)).kCutEdges_subset_edges 2 (cᵢ i)),
                ← kCutCard_def, hcᵢ i, mul_comm]
            rw [Finset.sum_biUnion hEdisj, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          · have hterm : ∀ e ∈ G.edges \ E_in,
                (∑ ω : Ω, if e ∈ G.kCutEdges 2 (col ω) then (1 : ℝ) else 0) =
                  (Fintype.card Ω : ℝ) * (1 / 2 : ℝ) := fun e he ↦ by
              have hreal : 2 * (#{ω : Ω | e ∈ G.kCutEdges 2 (col ω)} : ℝ) = (Fintype.card Ω : ℝ) :=
                by exact_mod_cast hedge_out e he
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; linarith
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      _ = _ := by ring
  have hle_max : (∑ ω : Ω, (G.kCutCard 2 (col ω) : ℝ)) ≤
      (Fintype.card Ω : ℝ) * (G.maxKCut 2 : ℝ) :=
    (Finset.sum_le_sum fun ω _ ↦ Nat.cast_le.mpr (G.kCutCard_le_maxKCut 2 (col ω))).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  rw [hsum_ω] at hle_max
  have hcut_ineq := le_of_mul_le_mul_left hle_max hΩpos
  have hedges_eq : (#G.edges : ℝ) =
      ∑ i ∈ s, (#(G.induce (S i)).edges : ℝ) + (#(G.edges \ E_in) : ℝ) := by
    have hnat : #G.edges = #E_in + #(G.edges \ E_in) :=
      (Finset.card_sdiff_add_card_eq_card hEin_sub).symm.trans (add_comm _ _)
    rw [Finset.card_biUnion hEdisj] at hnat; exact_mod_cast hnat
  have hcoef : (Nat.stirlingSecond 2 2 : ℝ) * ((2 : ℕ).factorial : ℝ) / ((2 : ℕ) : ℝ) ^ 2 =
      1 / 2 := by simp [Nat.stirlingSecond]; norm_num
  simp_rw [surplus_def, hcoef, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith

end DisjointInduce

end MultiHypergraph
