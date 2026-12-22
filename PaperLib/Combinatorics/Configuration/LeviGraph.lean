module

public import PaperLib.Combinatorics.Configuration.Tactical
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Levi Incidence Graphs, Bipartite Girth, Moore Bound, and Tutte's Cage Characterization

This module associates to any point-line configuration `(P, L)` (`[Membership P L]`) its bipartite
Levi incidence graph `Configuration.leviGraph P L` on `P ⊕ L`, relates partial linearity,
symmetric regularity, and projective-plane axioms to cycle-length and metric invariants of
`leviGraph P L`, and proves the girth-six Moore bound with sharp equality for finite projective
planes (including the 14-vertex Heawood graph).

## Main declarations

- `ENat.three_le_card_iff`: `3 ≤ ENat.card α` iff `α` has three pairwise distinct elements.
- `Configuration.leviGraph`, `Configuration.leviGraphColoring`,
  `Configuration.isBipartite_leviGraph`, `Configuration.Iso.leviGraphIso`,
  `Configuration.leviGraphDualIso`, `Configuration.leviGraphNeighborInlEquiv`,
  `Configuration.leviGraphNeighborInrEquiv`, `Configuration.isRegularOfDegree_leviGraph_iff`:
  Levi incidence graph on `P ⊕ L`, `Bool`-bicoloring, functoriality, self-duality, neighbor-set
  equivalences, and `k`-regularity iff `Configuration.IsSymmetricConfig P L k`.
- `Configuration.even_length_walk_leviGraph_inl_inl`,
  `Configuration.odd_length_walk_leviGraph_inl_inr`, `Configuration.four_le_egirth_leviGraph`,
  `Configuration.six_le_egirth_leviGraph_iff_partialLinear`,
  `Configuration.egirth_leviGraph_eq_four_iff_not_partialLinear`:
  walk parity, `4 ≤ egirth`, and `6 ≤ (leviGraph P L).egirth ↔ PartialLinear P L`.
- `Configuration.ProjectivePlane.perspectivityEquiv`,
  `Configuration.ProjectivePlane.connected_leviGraph`,
  `Configuration.ProjectivePlane.egirth_leviGraph`, `Configuration.ProjectivePlane.ediam_leviGraph`,
  `Configuration.projectivePlaneOfLeviGraph`,
  `Configuration.nonempty_projectivePlane_iff_leviGraph`,
  `Configuration.nonempty_projectivePlane_iff_leviGraph_eq`:
  perspectivity bijections and Tutte's generalized-triangle characterization of arbitrary
  projective planes.
- `SimpleGraph.moore_bound_of_six_le_egirth`, `SimpleGraph.natCard_moore_bound_of_six_le_egirth`,
  `Configuration.ProjectivePlane.fintypeCard_leviGraph_eq_mooreBound`,
  `Configuration.ProjectivePlane.natCard_leviGraph_eq_mooreBound`,
  `Configuration.instProjectivePlaneFanoCyclic`,
  `Configuration.heawoodGraph_isRegular_and_mooreBound`,
  `Configuration.zmodFourCycle_leviGraph_gt_mooreBound`,
  `Configuration.egirth_leviGraph_zmodFourTriple`:
  girth-six Moore bound `2 * (k ^ 2 - k + 1) ≤ |V|`, projective-plane cage equality, Heawood
  `(3, 6)`-cage witness, strict Moore inequality witness, and girth-`4` witness.

## References

* Grahame Erskine, Terry Griggs, Jozef Širáň, *Fragments in symmetric configurations with block
  size 3*, arXiv:2108.06795 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-- Extended cardinality `ENat.card α` is at least `3` if and only if `α` has three pairwise
distinct elements. -/
theorem ENat.three_le_card_iff {α : Type*} :
    3 ≤ ENat.card α ↔ ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  constructor
  · intro h
    obtain ⟨x⟩ := (ENat.one_le_card_iff_nonempty α).mp (le_trans (by decide) h)
    have : Nontrivial α := (ENat.one_lt_card_iff_nontrivial α).mp (lt_of_lt_of_le (by decide) h)
    obtain ⟨y, hyx⟩ := exists_ne x
    obtain ⟨z, hzx, hzy⟩ := ENat.exists_ne_ne_of_three_le h x y
    exact ⟨x, y, z, hyx.symm, hzx.symm, hzy.symm⟩
  · rintro ⟨x, y, z, hxy, hxz, hyz⟩
    let f : Fin 3 → α | 0 => x | 1 => y | 2 => z
    have hf : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [f, hxy.symm, hxz.symm, hyz.symm]
    simpa using ENat.card_le_card_of_injective hf

namespace SimpleGraph

section MooreBoundHelpers

variable {V : Type*} {G : SimpleGraph V}
private lemma not_adj_of_four_le_egirth (hg : 4 ≤ G.egirth) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : ¬ G.Adj c a := fun hca ↦ by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have hw : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [w, Walk.isPath_def, hab.ne', hbc.ne, hca.ne], by simp [w]⟩
  exact absurd (Nat.cast_le.mp ((hg.trans hw.egirth_le_length : ((4 : ℕ) : ℕ∞) ≤ (3 : ℕ))))
    (by decide)

private lemma not_four_cycle_of_five_le_egirth (hg : 5 ≤ G.egirth) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [w, Walk.isPath_def, hab.ne', hbc.ne, hcd.ne, hda.ne, hac.symm, hbd], by simp [w]⟩
  exact absurd (Nat.cast_le.mp ((hg.trans hw.egirth_le_length : ((5 : ℕ) : ℕ∞) ≤ (4 : ℕ))))
    (by decide)

private lemma not_five_cycle_of_six_le_egirth (hg : 6 ≤ G.egirth) {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  let w : G.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hde (.cons hea .nil))))
  have hw : w.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [w, Walk.isPath_def, hab.ne', hbc.ne, hcd.ne, hde.ne, hea.ne,
      hac.symm, had.symm, hbd, hbe, hce], by simp [w]⟩
  exact absurd (Nat.cast_le.mp ((hg.trans hw.egirth_le_length : ((6 : ℕ) : ℕ∞) ≤ (5 : ℕ))))
    (by decide)

section Layers

variable [DecidableEq V] [G.LocallyFinite]
private def mooreFirstLayer (G : SimpleGraph V) [G.LocallyFinite] (u v : V) : Finset V :=
  (G.neighborFinset u).erase v

private def mooreSecondLayer (G : SimpleGraph V) [G.LocallyFinite] (u v : V) : Finset V :=
  (mooreFirstLayer G u v).biUnion fun x ↦ (G.neighborFinset x).erase u

private lemma card_mooreFirstLayer {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {u v : V} (huv : G.Adj u v) : #(mooreFirstLayer G u v) = k - 1 := by
  rw [mooreFirstLayer, Finset.card_erase_of_mem (G.mem_neighborFinset u v |>.mpr huv),
    G.card_neighborFinset_eq_degree u, hreg u]

private lemma card_mooreSecondLayer {k : ℕ} (hreg : G.IsRegularOfDegree k) (hg : 5 ≤ G.egirth)
    {u v : V} (huv : G.Adj u v) : #(mooreSecondLayer G u v) = (k - 1) * (k - 1) := by
  rw [mooreSecondLayer, Finset.card_biUnion]
  · have hfib : ∀ x ∈ mooreFirstLayer G u v,
        #((G.neighborFinset x).erase u) = k - 1 := fun x hx ↦
      card_mooreFirstLayer hreg (G.mem_neighborFinset u x |>.mp (Finset.mem_of_mem_erase hx)).symm
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, card_mooreFirstLayer hreg huv, smul_eq_mul]
  · intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun z hz₁ hz₂ ↦ not_four_cycle_of_five_le_egirth hg
      (G.mem_neighborFinset u x₁ |>.mp (Finset.mem_of_mem_erase hx₁))
      (G.mem_neighborFinset x₁ z |>.mp (Finset.mem_erase.mp hz₁).2)
      (G.mem_neighborFinset x₂ z |>.mp (Finset.mem_erase.mp hz₂).2).symm
      (G.mem_neighborFinset u x₂ |>.mp (Finset.mem_of_mem_erase hx₂)).symm
      (Finset.mem_erase.mp hz₁).1.symm hne

private lemma disjoint_pair_mooreFirstLayer (u v : V) :
    Disjoint ({u, v} : Finset V) (mooreFirstLayer G u v) :=
  Finset.disjoint_left.mpr fun w hw hmem ↦ by
  rcases Finset.mem_insert.mp hw with rfl | hwv
  · exact G.notMem_neighborFinset_self w (Finset.mem_of_mem_erase hmem)
  · rw [Finset.mem_singleton.mp hwv] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl

private lemma disjoint_mooreFirstLayer_swap (hg : 4 ≤ G.egirth) {u v : V} (huv : G.Adj u v) :
    Disjoint (mooreFirstLayer G u v) (mooreFirstLayer G v u) :=
  Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ not_adj_of_four_le_egirth hg huv
    (G.mem_neighborFinset v _ |>.mp (Finset.mem_of_mem_erase hw₂))
    (G.mem_neighborFinset u _ |>.mp (Finset.mem_of_mem_erase hw₁)).symm

private lemma disjoint_pair_mooreSecondLayer (hg : 4 ≤ G.egirth) {u v : V} (huv : G.Adj u v) :
    Disjoint ({u, v} : Finset V) (mooreSecondLayer G u v) :=
  Finset.disjoint_left.mpr fun w hw hmem ↦ by
  obtain ⟨x, hx, hwx⟩ := Finset.mem_biUnion.mp hmem
  have hux : G.Adj u x := G.mem_neighborFinset u x |>.mp (Finset.mem_of_mem_erase hx)
  have hxw : G.Adj x w := G.mem_neighborFinset x w |>.mp (Finset.mem_erase.mp hwx).2
  rcases Finset.mem_insert.mp hw with rfl | hwv
  · exact (Finset.mem_erase.mp hwx).1 rfl
  · rw [Finset.mem_singleton.mp hwv] at hxw; exact not_adj_of_four_le_egirth hg hux hxw huv.symm

private lemma disjoint_mooreFirstLayer_mooreSecondLayer (hg : 4 ≤ G.egirth) (u v : V) :
    Disjoint (mooreFirstLayer G u v) (mooreSecondLayer G u v) :=
  Finset.disjoint_left.mpr fun x' hx' hmem ↦ by
  obtain ⟨x, hx, hx'x⟩ := Finset.mem_biUnion.mp hmem
  exact not_adj_of_four_le_egirth hg
    (G.mem_neighborFinset u x |>.mp (Finset.mem_of_mem_erase hx))
    (G.mem_neighborFinset x x' |>.mp (Finset.mem_erase.mp hx'x).2)
    (G.mem_neighborFinset u x' |>.mp (Finset.mem_of_mem_erase hx')).symm

private lemma disjoint_mooreFirstLayer_swap_mooreSecondLayer (hg : 5 ≤ G.egirth)
    {u v : V} (huv : G.Adj u v) : Disjoint (mooreFirstLayer G v u) (mooreSecondLayer G u v) :=
  Finset.disjoint_left.mpr fun y hy hmem ↦ by
  obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hmem
  exact not_four_cycle_of_five_le_egirth hg
    (G.mem_neighborFinset u x |>.mp (Finset.mem_of_mem_erase hx))
    (G.mem_neighborFinset x y |>.mp (Finset.mem_erase.mp hyx).2)
    (G.mem_neighborFinset v y |>.mp (Finset.mem_erase.mp hy).2).symm huv.symm
    (Finset.mem_erase.mp hy).1.symm (Finset.mem_erase.mp hx).1

private lemma disjoint_mooreSecondLayer_swap (hg : 6 ≤ G.egirth) {u v : V} (huv : G.Adj u v) :
    Disjoint (mooreSecondLayer G u v) (mooreSecondLayer G v u) := by
  have hd1 := disjoint_mooreFirstLayer_swap (le_trans (by decide) hg) huv
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz₁
  obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz₂
  exact not_five_cycle_of_six_le_egirth hg
    (G.mem_neighborFinset u x |>.mp (Finset.mem_of_mem_erase hx))
    (G.mem_neighborFinset x z |>.mp (Finset.mem_erase.mp hzx).2)
    (G.mem_neighborFinset y z |>.mp (Finset.mem_erase.mp hzy).2).symm
    (G.mem_neighborFinset v y |>.mp (Finset.mem_of_mem_erase hy)).symm huv.symm
    (Finset.mem_erase.mp hzx).1.symm (Finset.mem_erase.mp hy).1.symm
    (fun h ↦ Finset.disjoint_left.mp hd1 hx (h ▸ hy))
    (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hzy).1

end Layers

/-- **Moore lower bound for regular graphs of extended girth at least six (`Fintype.card`).**
Every nonempty finite `k`-regular simple graph (`1 ≤ k`) with extended girth `6 ≤ G.egirth` has
at least `2 * (k ^ 2 - k + 1)` vertices. -/
theorem moore_bound_of_six_le_egirth [Fintype V] [Nonempty V] [G.LocallyFinite] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) (hgirth : 6 ≤ G.egirth) :
    2 * (k ^ 2 - k + 1) ≤ Fintype.card V := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨v, hv⟩ := Finset.card_pos.mp <| by
    rw [G.card_neighborFinset_eq_degree u, hreg u]; exact hk
  have huv : G.Adj u v := G.mem_neighborFinset u v |>.mp hv
  have hg4 : 4 ≤ G.egirth := le_trans (by decide) hgirth
  have hg5 : 5 ≤ G.egirth := le_trans (by decide) hgirth
  let A₀ : Finset V := {u, v}
  let A₁ : Finset V := mooreFirstLayer G u v
  let B₁ : Finset V := mooreFirstLayer G v u
  let A₂ : Finset V := mooreSecondLayer G u v
  let B₂ : Finset V := mooreSecondLayer G v u
  have hpair : ({v, u} : Finset V) = A₀ := Finset.pair_comm v u
  have hcard : #(A₀ ∪ A₁ ∪ B₁ ∪ A₂ ∪ B₂) = #A₀ + #A₁ + #B₁ + #A₂ + #B₂ := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint
        (disjoint_pair_mooreFirstLayer u v)]
    · exact Finset.disjoint_union_left.mpr
        ⟨hpair ▸ disjoint_pair_mooreFirstLayer v u, disjoint_mooreFirstLayer_swap hg4 huv⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨disjoint_pair_mooreSecondLayer hg4 huv,
          disjoint_mooreFirstLayer_mooreSecondLayer hg4 u v⟩,
          disjoint_mooreFirstLayer_swap_mooreSecondLayer hg5 huv⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hpair ▸ disjoint_pair_mooreSecondLayer hg4 huv.symm,
          disjoint_mooreFirstLayer_swap_mooreSecondLayer hg5 huv.symm⟩,
          disjoint_mooreFirstLayer_mooreSecondLayer hg4 v u⟩,
        disjoint_mooreSecondLayer_swap hgirth huv⟩
  have hle_univ : #(A₀ ∪ A₁ ∪ B₁ ∪ A₂ ∪ B₂) ≤ Fintype.card V := Finset.card_le_univ _
  rw [hcard, Finset.card_pair huv.ne, card_mooreFirstLayer hreg huv,
    card_mooreFirstLayer hreg huv.symm, card_mooreSecondLayer hreg hg5 huv,
    card_mooreSecondLayer hreg hg5 huv.symm] at hle_univ
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsq : (m + 1) ^ 2 - (m + 1) + 1 = m * m + m + 1 := by
    have : (m + 1) ^ 2 = (m * m + m) + (m + 1) := by ring
    omega
  rw [hsq]
  simpa only [Nat.add_sub_cancel] using
    (show 2 * (m * m + m + 1) ≤ 2 + m + m + m * m + m * m by ring_nf; exact le_rfl).trans hle_univ

/-- `Nat.card` version of `SimpleGraph.moore_bound_of_six_le_egirth` over `[Finite V]`. -/
theorem natCard_moore_bound_of_six_le_egirth [Finite V] [Nonempty V] [G.LocallyFinite] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) (hgirth : 6 ≤ G.egirth) :
    2 * (k ^ 2 - k + 1) ≤ Nat.card V := by
  cases nonempty_fintype V
  simpa only [Nat.card_eq_fintype_card] using moore_bound_of_six_le_egirth hreg hk hgirth

end MooreBoundHelpers

end SimpleGraph

namespace Configuration

/-! ### Levi incidence graph, bipartition, functoriality, and regularity -/

section LeviGraphDef

variable {P L : Type*} [Membership P L]

variable (P L) in
/-- The *Levi incidence graph* of a point-line configuration `(P, L)`: the simple undirected graph
on `P ⊕ L` in which `Sum.inl p` and `Sum.inr l` are adjacent iff `p ∈ l`, with no edges inside `P`
or inside `L`. -/
def leviGraph : SimpleGraph (P ⊕ L) where
  Adj
    | Sum.inl p, Sum.inr l => p ∈ l
    | Sum.inr l, Sum.inl p => p ∈ l
    | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩

variable (P L) in
/-- Definitional unfolding of adjacency in `Configuration.leviGraph P L`. -/
lemma leviGraph_def :
    (leviGraph P L).Adj = fun u v ↦ match u, v with
      | Sum.inl p, Sum.inr l => p ∈ l
      | Sum.inr l, Sum.inl p => p ∈ l
      | _, _ => False := rfl

/-- A point vertex `Sum.inl p` is adjacent to a line vertex `Sum.inr l` in `leviGraph P L` iff
`p ∈ l`. -/
@[simp, grind =] lemma leviGraph_adj_inl_inr {p : P} {l : L} :
    (leviGraph P L).Adj (Sum.inl p) (Sum.inr l) ↔ p ∈ l := Iff.rfl

/-- A line vertex `Sum.inr l` is adjacent to a point vertex `Sum.inl p` in `leviGraph P L` iff
`p ∈ l`. -/
@[simp, grind =] lemma leviGraph_adj_inr_inl {l : L} {p : P} :
    (leviGraph P L).Adj (Sum.inr l) (Sum.inl p) ↔ p ∈ l := Iff.rfl

/-- No two point vertices are adjacent in `Configuration.leviGraph P L`. -/
@[simp] lemma not_leviGraph_adj_inl_inl {p₁ p₂ : P} :
    ¬ (leviGraph P L).Adj (Sum.inl p₁) (Sum.inl p₂) := id

/-- No two line vertices are adjacent in `Configuration.leviGraph P L`. -/
@[simp] lemma not_leviGraph_adj_inr_inr {l₁ l₂ : L} :
    ¬ (leviGraph P L).Adj (Sum.inr l₁) (Sum.inr l₂) := id

/-- Explicit characterization of adjacency in `Configuration.leviGraph P L`. -/
lemma leviGraph_adj_iff {u v : P ⊕ L} :
    (leviGraph P L).Adj u v ↔
      (∃ (p : P) (l : L), u = Sum.inl p ∧ v = Sum.inr l ∧ p ∈ l) ∨
      (∃ (l : L) (p : P), u = Sum.inr l ∧ v = Sum.inl p ∧ p ∈ l) := by
  cases u <;> cases v <;> simp

variable (P L) in
/-- Decidable adjacency on `Configuration.leviGraph P L` from decidable point-line incidence. -/
instance instDecidableRelLeviGraphAdj [∀ p : P, ∀ l : L, Decidable (p ∈ l)] :
    DecidableRel (leviGraph P L).Adj
  | Sum.inl p, Sum.inr l => ‹∀ p : P, ∀ l : L, Decidable (p ∈ l)› p l
  | Sum.inr l, Sum.inl p => ‹∀ p : P, ∀ l : L, Decidable (p ∈ l)› p l
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

variable (P L) in
/-- Canonical `Bool`-coloring of `Configuration.leviGraph P L` sending points (`Sum.inl p`) to
`false` and lines (`Sum.inr l`) to `true`. -/
def leviGraphColoring : (leviGraph P L).Coloring Bool :=
  SimpleGraph.Coloring.mk (Sum.elim (fun _ ↦ false) (fun _ ↦ true)) fun {u v} hadj ↦ by
    cases u <;> cases v <;> simp_all

variable (P L) in
/-- Definitional unfolding of `Configuration.leviGraphColoring P L`. -/
lemma leviGraphColoring_def :
    (leviGraphColoring P L : P ⊕ L → Bool) = Sum.elim (fun _ ↦ false) (fun _ ↦ true) := rfl

/-- `Configuration.leviGraphColoring` assigns `false` to every point vertex `Sum.inl p`. -/
@[simp, grind =] lemma leviGraphColoring_apply_inl (p : P) :
    leviGraphColoring P L (Sum.inl p) = false := rfl

/-- `Configuration.leviGraphColoring` assigns `true` to every line vertex `Sum.inr l`. -/
@[simp, grind =] lemma leviGraphColoring_apply_inr (l : L) :
    leviGraphColoring P L (Sum.inr l) = true := rfl

variable (P L) in
/-- The Levi incidence graph of any point-line configuration is bipartite. -/
theorem isBipartite_leviGraph : (leviGraph P L).IsBipartite := by
  simpa using (leviGraphColoring P L).colorable

end LeviGraphDef

section LeviGraphFunctoriality

variable {P₁ L₁ P₂ L₂ P₃ L₃ : Type*}
  [Membership P₁ L₁] [Membership P₂ L₂] [Membership P₃ L₃]

/-- Graph isomorphism between Levi incidence graphs induced by a bundled incidence isomorphism. -/
def Iso.leviGraphIso (e : Iso P₁ L₁ P₂ L₂) : leviGraph P₁ L₁ ≃g leviGraph P₂ L₂ where
  toEquiv := Equiv.sumCongr e.pointEquiv e.lineEquiv
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

/-- Definitional unfolding of the underlying equivalence of `Configuration.Iso.leviGraphIso`. -/
lemma Iso.leviGraphIso_def (e : Iso P₁ L₁ P₂ L₂) :
    e.leviGraphIso.toEquiv = Equiv.sumCongr e.pointEquiv e.lineEquiv := rfl

/-- Action of `e.leviGraphIso` on a point vertex `Sum.inl p`. -/
@[simp, grind =] lemma Iso.leviGraphIso_apply_inl (e : Iso P₁ L₁ P₂ L₂) (p : P₁) :
    e.leviGraphIso (Sum.inl p) = Sum.inl (e.pointEquiv p) := rfl

/-- Action of `e.leviGraphIso` on a line vertex `Sum.inr l`. -/
@[simp, grind =] lemma Iso.leviGraphIso_apply_inr (e : Iso P₁ L₁ P₂ L₂) (l : L₁) :
    e.leviGraphIso (Sum.inr l) = Sum.inr (e.lineEquiv l) := rfl

/-- `Configuration.Iso.leviGraphIso` commutes with inversion. -/
@[simp, grind =] lemma Iso.leviGraphIso_symm (e : Iso P₁ L₁ P₂ L₂) :
    e.leviGraphIso.symm = e.symm.leviGraphIso := by ext x; cases x <;> rfl

variable (P₁ L₁) in
/-- `Configuration.Iso.leviGraphIso` sends the identity incidence isomorphism to
`SimpleGraph.Iso.refl`. -/
@[simp, grind =] lemma Iso.leviGraphIso_refl :
    (Iso.refl P₁ L₁).leviGraphIso = SimpleGraph.Iso.refl := by ext x; cases x <;> rfl

/-- `Configuration.Iso.leviGraphIso` preserves composition of incidence isomorphisms. -/
@[simp, grind =] lemma Iso.leviGraphIso_trans
    (e₁ : Iso P₁ L₁ P₂ L₂) (e₂ : Iso P₂ L₂ P₃ L₃) :
    (e₁.trans e₂).leviGraphIso = e₁.leviGraphIso.trans e₂.leviGraphIso := by
  ext x; cases x <;> rfl

variable (P₁ L₁) in
/-- Summand-exchange graph isomorphism between `leviGraph P₁ L₁` and the Levi graph of the dual
configuration `(Dual L₁, Dual P₁)`. -/
def leviGraphDualIso : leviGraph P₁ L₁ ≃g leviGraph (Dual L₁) (Dual P₁) where
  toEquiv := (Equiv.sumComm P₁ L₁).trans (Equiv.sumCongr Dual.toDual Dual.toDual)
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

variable (P₁ L₁) in
/-- Definitional unfolding of the underlying equivalence of `Configuration.leviGraphDualIso`. -/
lemma leviGraphDualIso_def :
    (leviGraphDualIso P₁ L₁).toEquiv =
      (Equiv.sumComm P₁ L₁).trans (Equiv.sumCongr Dual.toDual Dual.toDual) := rfl

/-- Action of `Configuration.leviGraphDualIso` on a point vertex `Sum.inl p`. -/
@[simp, grind =] lemma leviGraphDualIso_apply_inl (p : P₁) :
    leviGraphDualIso P₁ L₁ (Sum.inl p) = Sum.inr (Dual.toDual p) := rfl

/-- Action of `Configuration.leviGraphDualIso` on a line vertex `Sum.inr l`. -/
@[simp, grind =] lemma leviGraphDualIso_apply_inr (l : L₁) :
    leviGraphDualIso P₁ L₁ (Sum.inr l) = Sum.inl (Dual.toDual l) := rfl

/-- Action of `(Configuration.leviGraphDualIso P₁ L₁).symm` on a dual line vertex `Sum.inl l`. -/
@[simp, grind =] lemma leviGraphDualIso_symm_apply_inl (l : Dual L₁) :
    (leviGraphDualIso P₁ L₁).symm (Sum.inl l) = Sum.inr (Dual.ofDual l) := rfl

/-- Action of `(Configuration.leviGraphDualIso P₁ L₁).symm` on a dual point vertex `Sum.inr p`. -/
@[simp, grind =] lemma leviGraphDualIso_symm_apply_inr (p : Dual P₁) :
    (leviGraphDualIso P₁ L₁).symm (Sum.inr p) = Sum.inl (Dual.ofDual p) := rfl

end LeviGraphFunctoriality

section LeviGraphNeighborhoodsAndRegularity

variable {P L : Type*} [Membership P L]

/-- Explicit equivalence between the neighbor set of a point vertex `Sum.inl p` in `leviGraph P L`
and the subtype `{l : L // p ∈ l}` of lines through `p`. -/
def leviGraphNeighborInlEquiv (p : P) :
    (leviGraph P L).neighborSet (Sum.inl p) ≃ {l : L // p ∈ l} where
  toFun | ⟨Sum.inr l, h⟩ => ⟨l, h⟩ | ⟨Sum.inl _, h⟩ => False.elim h
  invFun l := ⟨Sum.inr l.val, l.property⟩
  left_inv | ⟨Sum.inr _, _⟩ => rfl | ⟨Sum.inl _, h⟩ => False.elim h
  right_inv _ := rfl

/-- Definitional unfolding of `(Configuration.leviGraphNeighborInlEquiv p).symm`. -/
lemma leviGraphNeighborInlEquiv_def (p : P) :
    ((leviGraphNeighborInlEquiv (P := P) (L := L) p).symm :
      {l : L // p ∈ l} → (leviGraph P L).neighborSet (Sum.inl p)) =
      fun l ↦ ⟨Sum.inr l.val, l.property⟩ := rfl

/-- Underlying line of `leviGraphNeighborInlEquiv p ⟨Sum.inr l, h⟩`. -/
@[simp, grind =] lemma coe_leviGraphNeighborInlEquiv_inr (p : P) (l : L)
    (h : (leviGraph P L).Adj (Sum.inl p) (Sum.inr l)) :
    (leviGraphNeighborInlEquiv p ⟨Sum.inr l, h⟩ : L) = l := rfl

/-- Underlying vertex of `(leviGraphNeighborInlEquiv p).symm l`. -/
@[simp, grind =] lemma coe_leviGraphNeighborInlEquiv_symm (p : P) (l : {l : L // p ∈ l}) :
    ((leviGraphNeighborInlEquiv p).symm l : P ⊕ L) = Sum.inr l.val := rfl

/-- Explicit equivalence between the neighbor set of a line vertex `Sum.inr l` in `leviGraph P L`
and the subtype `{p : P // p ∈ l}` of points on `l`. -/
def leviGraphNeighborInrEquiv (l : L) :
    (leviGraph P L).neighborSet (Sum.inr l) ≃ {p : P // p ∈ l} where
  toFun | ⟨Sum.inl p, h⟩ => ⟨p, h⟩ | ⟨Sum.inr _, h⟩ => False.elim h
  invFun p := ⟨Sum.inl p.val, p.property⟩
  left_inv | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, h⟩ => False.elim h
  right_inv _ := rfl

/-- Definitional unfolding of `(Configuration.leviGraphNeighborInrEquiv l).symm`. -/
lemma leviGraphNeighborInrEquiv_def (l : L) :
    ((leviGraphNeighborInrEquiv (P := P) (L := L) l).symm :
      {p : P // p ∈ l} → (leviGraph P L).neighborSet (Sum.inr l)) =
      fun p ↦ ⟨Sum.inl p.val, p.property⟩ := rfl

/-- Underlying point of `leviGraphNeighborInrEquiv l ⟨Sum.inl p, h⟩`. -/
@[simp, grind =] lemma coe_leviGraphNeighborInrEquiv_inl (l : L) (p : P)
    (h : (leviGraph P L).Adj (Sum.inr l) (Sum.inl p)) :
    (leviGraphNeighborInrEquiv l ⟨Sum.inl p, h⟩ : P) = p := rfl

/-- Underlying vertex of `(leviGraphNeighborInrEquiv l).symm p`. -/
@[simp, grind =] lemma coe_leviGraphNeighborInrEquiv_symm (l : L) (p : {p : P // p ∈ l}) :
    ((leviGraphNeighborInrEquiv l).symm p : P ⊕ L) = Sum.inl p.val := rfl

/-- The `Nat.card` of the neighbor set of `Sum.inl p` in `leviGraph P L` equals `lineCount L p`. -/
@[grind =] theorem natCard_neighborSet_leviGraph_inl (p : P) :
    Nat.card ((leviGraph P L).neighborSet (Sum.inl p)) = lineCount L p :=
  Nat.card_congr (leviGraphNeighborInlEquiv p)

/-- The `Nat.card` of the neighbor set of `Sum.inr l` in `leviGraph P L` equals `pointCount P l`. -/
@[grind =] theorem natCard_neighborSet_leviGraph_inr (l : L) :
    Nat.card ((leviGraph P L).neighborSet (Sum.inr l)) = pointCount P l :=
  Nat.card_congr (leviGraphNeighborInrEquiv l)

/-- The `ENat.card` of the neighbor set of `Sum.inl p` in `leviGraph P L` equals
`ENat.card {l : L // p ∈ l}`. -/
@[grind =] theorem enatCard_neighborSet_leviGraph_inl (p : P) :
    ENat.card ((leviGraph P L).neighborSet (Sum.inl p)) = ENat.card {l : L // p ∈ l} :=
  ENat.card_congr (leviGraphNeighborInlEquiv p)

/-- The `ENat.card` of the neighbor set of `Sum.inr l` in `leviGraph P L` equals
`ENat.card {p : P // p ∈ l}`. -/
@[grind =] theorem enatCard_neighborSet_leviGraph_inr (l : L) :
    ENat.card ((leviGraph P L).neighborSet (Sum.inr l)) = ENat.card {p : P // p ∈ l} :=
  ENat.card_congr (leviGraphNeighborInrEquiv l)

variable (P L) in
/-- Construct `SimpleGraph.LocallyFinite` on `leviGraph P L` from `Fintype` instances on all
incident point and line fibers. -/
@[instance_reducible]
def locallyFiniteLeviGraph
    [∀ p : P, Fintype {l : L // p ∈ l}] [∀ l : L, Fintype {p : P // p ∈ l}] :
    (leviGraph P L).LocallyFinite
  | Sum.inl p => Fintype.ofEquiv {l : L // p ∈ l} (leviGraphNeighborInlEquiv p).symm
  | Sum.inr l => Fintype.ofEquiv {p : P // p ∈ l} (leviGraphNeighborInrEquiv l).symm

/-- When `Sum.inl p` has finitely many neighbors in `leviGraph P L`, its graph degree equals
`lineCount L p`. -/
@[simp, grind =] theorem degree_leviGraph_inl (p : P)
    [Fintype ((leviGraph P L).neighborSet (Sum.inl p))] :
    (leviGraph P L).degree (Sum.inl p) = lineCount L p := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_leviGraph_inl]

/-- When `Sum.inr l` has finitely many neighbors in `leviGraph P L`, its graph degree equals
`pointCount P l`. -/
@[simp, grind =] theorem degree_leviGraph_inr (l : L)
    [Fintype ((leviGraph P L).neighborSet (Sum.inr l))] :
    (leviGraph P L).degree (Sum.inr l) = pointCount P l := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    natCard_neighborSet_leviGraph_inr]

/-- When `leviGraph P L` is locally finite, it is `k`-regular if and only if `(P, L)` is a
`k`-symmetric configuration. -/
theorem isRegularOfDegree_leviGraph_iff [(leviGraph P L).LocallyFinite] {k : ℕ} :
    (leviGraph P L).IsRegularOfDegree k ↔ IsSymmetricConfig P L k := by
  have hfp : ∀ p : P, Finite {l : L // p ∈ l} := fun p ↦
    Finite.of_equiv _ (leviGraphNeighborInlEquiv (L := L) p)
  have hfl : ∀ l : L, Finite {p : P // p ∈ l} := fun l ↦
    Finite.of_equiv _ (leviGraphNeighborInrEquiv (P := P) l)
  rw [SimpleGraph.IsRegularOfDegree, Sum.forall, isSymmetricConfig_iff]
  simp only [degree_leviGraph_inl, degree_leviGraph_inr, hfp, hfl, implies_true, true_and]

end LeviGraphNeighborhoodsAndRegularity

/-! ### Walk parity and girth-six criterion for partial linearity -/

section WalkParityAndGirth

variable {P L : Type*} [Membership P L]

/-- Every walk in `leviGraph P L` between two point vertices has even length. -/
theorem even_length_walk_leviGraph_inl_inl {p₁ p₂ : P}
    (w : (leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₂)) : Even w.length := by
  simpa using (leviGraphColoring P L).even_length_iff_congr w

/-- Every walk in `leviGraph P L` between two line vertices has even length. -/
theorem even_length_walk_leviGraph_inr_inr {l₁ l₂ : L}
    (w : (leviGraph P L).Walk (Sum.inr l₁) (Sum.inr l₂)) : Even w.length := by
  simpa using (leviGraphColoring P L).even_length_iff_congr w

/-- Every walk in `leviGraph P L` from a point vertex to a line vertex has odd length. -/
theorem odd_length_walk_leviGraph_inl_inr {p : P} {l : L}
    (w : (leviGraph P L).Walk (Sum.inl p) (Sum.inr l)) : Odd w.length := by
  simpa using (leviGraphColoring P L).odd_length_iff_not_congr w

/-- Every walk in `leviGraph P L` from a line vertex to a point vertex has odd length. -/
theorem odd_length_walk_leviGraph_inr_inl {l : L} {p : P}
    (w : (leviGraph P L).Walk (Sum.inr l) (Sum.inl p)) : Odd w.length := by
  simpa using (leviGraphColoring P L).odd_length_iff_not_congr w

/-- Every closed walk in `leviGraph P L` has even length. -/
theorem even_length_walk_leviGraph_self {u : P ⊕ L}
    (w : (leviGraph P L).Walk u u) : Even w.length := by
  simpa using (leviGraphColoring P L).even_length_iff_congr w

/-- Every cycle in `leviGraph P L` has even length at least `4`. -/
theorem four_le_length_of_isCycle_leviGraph {u : P ⊕ L} {w : (leviGraph P L).Walk u u}
    (hw : w.IsCycle) : 4 ≤ w.length := by
  obtain ⟨m, hm⟩ := even_length_walk_leviGraph_self w
  have h3 := hw.three_le_length
  omega

variable (P L) in
/-- The extended girth of `leviGraph P L` is at least `4` for every configuration `(P, L)`. -/
theorem four_le_egirth_leviGraph : 4 ≤ (leviGraph P L).egirth :=
  SimpleGraph.le_egirth.mpr fun _ _ hw ↦ Nat.cast_le.mpr (four_le_length_of_isCycle_leviGraph hw)

private lemma not_isCycle_length_four_inl (hpl : PartialLinear P L) {p₁ : P}
    {w : (leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₁)} (hw : w.IsCycle) : w.length ≠ 4 := by
  intro hlen
  rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | _⟩⟩⟩⟩ <;> simp at hlen
  · rename_i v₁ v₂ v₃
    have hnd := hw.support_nodup
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨_, hv₁₃, _⟩, ⟨_, hv₂u⟩, _, _⟩ := hnd
    rcases v₁ with p' | l₁
    · exact ha
    · rcases v₂ with p₂ | l'
      · rcases v₃ with p'' | l₂
        · exact hc
        · exact (hpl.eq_or_eq ha hb hd hc).elim
            (fun h ↦ hv₂u (congrArg Sum.inl h.symm)) (fun h ↦ hv₁₃ (congrArg Sum.inr h))
      · exact hb


/-- `leviGraph P L` contains no cycle of length `4` if and only if `(P, L)` is partial linear. -/
theorem forall_isCycle_length_ne_four_leviGraph_iff_partialLinear :
    (∀ (u : P ⊕ L) (w : (leviGraph P L).Walk u u), w.IsCycle → w.length ≠ 4) ↔
      PartialLinear P L := by
  constructor
  · intro hno4
    rw [partialLinear_iff]
    intro p₁ p₂ l₁ l₂ h₁₁ h₂₁ h₁₂ h₂₂
    by_contra hnot
    push Not at hnot
    obtain ⟨hp, hl⟩ := hnot
    let w : (leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₁) :=
      .cons (leviGraph_adj_inl_inr.mpr h₁₁) (.cons (leviGraph_adj_inr_inl.mpr h₂₁)
        (.cons (leviGraph_adj_inl_inr.mpr h₂₂) (.cons (leviGraph_adj_inr_inl.mpr h₁₂) .nil)))
    have hw : w.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [w, SimpleGraph.Walk.isPath_def, hp.symm, hl], by simp [w]⟩
    exact hno4 (Sum.inl p₁) w hw rfl
  · intro hpl u w hw
    rcases u with p₁ | l₁
    · exact not_isCycle_length_four_inl hpl hw
    · let w' : (leviGraph (Dual L) (Dual P)).Walk
          (Sum.inl (Dual.toDual l₁)) (Sum.inl (Dual.toDual l₁)) :=
        (w.map (leviGraphDualIso P L).toHom).copy rfl rfl
      have hw' : w'.IsCycle :=
        SimpleGraph.Walk.isCycle_copy _ _ |>.mpr (hw.map (leviGraphDualIso P L).injective)
      exact fun h4 ↦ not_isCycle_length_four_inl (@Dual.instPartialLinear P L _ hpl) hw'
        ((w.length_map (leviGraphDualIso P L).toHom).trans h4)

/-- **Girth-six criterion for partial linearity.** For any (not necessarily finite) configuration
`(P, L)`, the Levi graph has extended girth at least `6` if and only if `(P, L)` is partial
linear. -/
theorem six_le_egirth_leviGraph_iff_partialLinear :
    6 ≤ (leviGraph P L).egirth ↔ PartialLinear P L := by
  rw [← forall_isCycle_length_ne_four_leviGraph_iff_partialLinear, SimpleGraph.le_egirth]
  constructor
  · intro hg u w hw hlen
    have h6 : ((6 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞) := hg u w hw
    rw [hlen] at h6
    exact absurd (Nat.cast_le.mp h6) (by decide)
  · intro hno4 u w hw
    have h4 := four_le_length_of_isCycle_leviGraph hw
    obtain ⟨m, hm⟩ := even_length_walk_leviGraph_self w
    have hne := hno4 u w hw
    change ((6 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
    exact Nat.cast_le.mpr (by omega)

/-- The extended girth of `leviGraph P L` equals `4` if and only if `(P, L)` is not partial
linear. -/
theorem egirth_leviGraph_eq_four_iff_not_partialLinear :
    (leviGraph P L).egirth = 4 ↔ ¬ PartialLinear P L := by
  rw [← six_le_egirth_leviGraph_iff_partialLinear]
  constructor
  · intro h4 h6; rw [h4] at h6; exact absurd h6 (by decide)
  · intro hnot6
    have hlt6 : (leviGraph P L).egirth < 6 := lt_of_not_ge hnot6
    have hnot_acyc : ¬ (leviGraph P L).IsAcyclic := by
      rw [← SimpleGraph.egirth_eq_top]; exact hlt6.ne_top
    obtain ⟨u, w, hw, hgw⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot_acyc
    have h4 := four_le_length_of_isCycle_leviGraph hw
    obtain ⟨m, hm⟩ := even_length_walk_leviGraph_self w
    have hlt6' : w.length < 6 :=
      Nat.cast_lt.mp ((hgw ▸ hlt6 : (w.length : ℕ∞) < ((6 : ℕ) : ℕ∞)))
    have hlen4 : w.length = 4 := by omega
    rw [hgw, hlen4]; rfl

end WalkParityAndGirth

/-! ### Tutte's generalized-triangle characterization of projective planes -/

section ProjectivePlaneCharacterization

namespace ProjectivePlane

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- **Perspectivity equivalence.** In any (not necessarily finite) projective plane `(P, L)`, a
non-incident point-line pair `o ∉ l` induces a canonical bijection between points on `l` and lines
through `o`, sending `x ∈ l` to the unique line joining `o` and `x`, with inverse sending `m ∋ o`
to the unique intersection point of `m` and `l`. -/
noncomputable def perspectivityEquiv {o : P} {l : L} (hol : o ∉ l) :
    {x : P // x ∈ l} ≃ {m : L // o ∈ m} where
  toFun x := ⟨HasLines.mkLine (ne_of_mem_of_not_mem x.property hol).symm,
    (HasLines.mkLine_ax (ne_of_mem_of_not_mem x.property hol).symm).1⟩
  invFun m := ⟨HasPoints.mkPoint (fun h : m.val = l ↦ hol (Eq.mp (congrArg (o ∈ ·) h) m.property)),
    (HasPoints.mkPoint_ax (P :=
        P) (fun h : m.val = l ↦ hol (Eq.mp (congrArg (o ∈ ·) h) m.property))).2⟩
  left_inv x := by
    ext
    have hox : o ≠ x.val := (ne_of_mem_of_not_mem x.property hol).symm
    have hax := HasLines.mkLine_ax (L := L) hox
    have hml : HasLines.mkLine hox ≠ l := fun h ↦ hol (Eq.mp (congrArg (o ∈ ·) h) hax.1)
    have hpax := HasPoints.mkPoint_ax (P := P) hml
    exact PartialLinear.eq_of_ne_line hml hpax.1 hax.2 hpax.2 x.property
  right_inv m := by
    ext
    have hml : m.val ≠ l := fun h ↦ hol (Eq.mp (congrArg (o ∈ ·) h) m.property)
    have hpax := HasPoints.mkPoint_ax (P := P) hml
    have hoq : o ≠ HasPoints.mkPoint hml := (ne_of_mem_of_not_mem hpax.2 hol).symm
    have hlax := HasLines.mkLine_ax (L := L) hoq
    exact PartialLinear.eq_of_ne_point hoq hlax.1 hlax.2 m.property hpax.1

/-- Definitional unfolding of `Configuration.ProjectivePlane.perspectivityEquiv`. -/
lemma perspectivityEquiv_def {o : P} {l : L} (hol : o ∉ l) :
    (perspectivityEquiv hol : {x : P // x ∈ l} → {m : L // o ∈ m}) =
      fun x ↦ ⟨HasLines.mkLine (ne_of_mem_of_not_mem x.property hol).symm,
        (HasLines.mkLine_ax (ne_of_mem_of_not_mem x.property hol).symm).1⟩ := rfl

/-- Underlying line of `perspectivityEquiv hol x` is the joining line of `o` and `x`. -/
@[simp, grind =] lemma coe_perspectivityEquiv {o : P} {l : L} (hol : o ∉ l)
    (x : {x : P // x ∈ l}) :
    (perspectivityEquiv hol x : L) =
        HasLines.mkLine (ne_of_mem_of_not_mem x.property hol).symm := rfl

/-- Underlying point of `(perspectivityEquiv hol).symm m` is the intersection of `m` and `l`. -/
@[simp, grind =] lemma coe_perspectivityEquiv_symm {o : P} {l : L} (hol : o ∉ l)
    (m : {m : L // o ∈ m}) :
    ((perspectivityEquiv hol).symm m : P) =
      HasPoints.mkPoint (fun h : m.val = l ↦ hol (Eq.mp (congrArg (o ∈ ·) h) m.property)) := rfl

/-- In any (possibly infinite) projective plane, every point lies on at least `3` distinct lines. -/
theorem three_le_enatCard_linesThrough (p : P) : 3 ≤ ENat.card {l : L // p ∈ l} := by
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁₂, h₁₃, h₂₁, h₂₂, h₂₃, h₃₁, h₃₂, h₃₃⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  have hl₁₂ : l₁ ≠ l₂ := fun h ↦ h₂₁ (h ▸ h₂₂)
  let q := HasPoints.mkPoint (P := P) hl₁₂
  have hq : q ∈ l₁ ∧ q ∈ l₂ := HasPoints.mkPoint_ax hl₁₂
  have hPl₂ : 3 ≤ ENat.card {x : P // x ∈ l₂} :=
    ENat.three_le_card_iff.mpr ⟨⟨q, hq.2⟩, ⟨p₂, h₂₂⟩, ⟨p₃, h₃₂⟩,
      Subtype.coe_ne_coe.mp (ne_of_mem_of_not_mem hq.1 h₂₁),
      Subtype.coe_ne_coe.mp (ne_of_mem_of_not_mem hq.1 h₃₁),
      Subtype.coe_ne_coe.mp (ne_of_mem_of_not_mem h₂₃ h₃₃)⟩
  have hLp₁ : 3 ≤ ENat.card {m : L // p₁ ∈ m} := ENat.card_congr (perspectivityEquiv h₁₂) ▸ hPl₂
  have hPl₃ : 3 ≤ ENat.card {x : P // x ∈ l₃} :=
    (ENat.card_congr (perspectivityEquiv h₁₃)).symm ▸ hLp₁
  have hLp₃ : 3 ≤ ENat.card {m : L // p₃ ∈ m} := ENat.card_congr (perspectivityEquiv h₃₃) ▸ hPl₃
  have hPl₁ : 3 ≤ ENat.card {x : P // x ∈ l₁} :=
    (ENat.card_congr (perspectivityEquiv h₃₁)).symm ▸ hLp₃
  have hLp₂ : 3 ≤ ENat.card {m : L // p₂ ∈ m} := ENat.card_congr (perspectivityEquiv h₂₁) ▸ hPl₁
  by_cases hp₂ : p ∈ l₂
  · by_cases hp₃ : p ∈ l₃
    · have hl₂₃ : l₂ ≠ l₃ := fun h ↦ h₃₃ (h ▸ h₃₂)
      exact (PartialLinear.eq_of_ne_line hl₂₃ hp₂ h₂₂ hp₃ h₂₃) ▸ hLp₂
    · exact ENat.card_congr (perspectivityEquiv hp₃) ▸ hPl₃
  · exact ENat.card_congr (perspectivityEquiv hp₂) ▸ hPl₂

/-- In any (possibly infinite) projective plane, every line contains at least `3` distinct
points. -/
theorem three_le_enatCard_pointsOn (l : L) : 3 ≤ ENat.card {p : P // p ∈ l} := by
  obtain ⟨o, hol⟩ := Nondegenerate.exists_point (P := P) l
  rw [ENat.card_congr (perspectivityEquiv hol)]
  exact three_le_enatCard_linesThrough o

/-- In any projective plane, every vertex of `leviGraph P L` has at least `3` distinct neighbors. -/
theorem three_le_enatCard_neighborSet_leviGraph (u : P ⊕ L) :
    3 ≤ ENat.card ((leviGraph P L).neighborSet u) := by
  rcases u with p | l
  · rw [enatCard_neighborSet_leviGraph_inl]; exact three_le_enatCard_linesThrough p
  · rw [enatCard_neighborSet_leviGraph_inr]; exact three_le_enatCard_pointsOn l

private lemma edist_leviGraph_inl_inr_le_three (p₁ : P) (l₂ : L) :
    (leviGraph P L).edist (Sum.inl p₁) (Sum.inr l₂) ≤ 3 := by
  by_cases hpl : p₁ ∈ l₂
  · exact ((leviGraph_adj_inl_inr.mpr hpl).toWalk.edist_le).trans (by simp)
  · obtain ⟨⟨x, hxl⟩, -⟩ := ENat.three_le_card_iff.mp (three_le_enatCard_pointsOn l₂)
    have hpx : p₁ ≠ x := (ne_of_mem_of_not_mem hxl hpl).symm
    have hax := HasLines.mkLine_ax (L := L) hpx
    let w : (leviGraph P L).Walk (Sum.inl p₁) (Sum.inr l₂) :=
      .cons (leviGraph_adj_inl_inr.mpr hax.1)
        (.cons (leviGraph_adj_inr_inl.mpr hax.2) (.cons (leviGraph_adj_inl_inr.mpr hxl) .nil))
    exact w.edist_le.trans (by simp [w])

private lemma edist_leviGraph_le_three (u v : P ⊕ L) : (leviGraph P L).edist u v ≤ 3 := by
  rcases u with p₁ | l₁ <;> rcases v with p₂ | l₂
  · by_cases hp : p₁ = p₂
    · subst hp; simp
    · have hax := HasLines.mkLine_ax (L := L) hp
      let w : (leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₂) :=
        .cons (leviGraph_adj_inl_inr.mpr hax.1) (.cons (leviGraph_adj_inr_inl.mpr hax.2) .nil)
      exact w.edist_le.trans (Nat.cast_le.mpr (by simp [w]))
  · exact edist_leviGraph_inl_inr_le_three p₁ l₂
  · rw [SimpleGraph.edist_comm]; exact edist_leviGraph_inl_inr_le_three p₂ l₁
  · by_cases hl : l₁ = l₂
    · subst hl; simp
    · have hax := HasPoints.mkPoint_ax (P := P) hl
      let w : (leviGraph P L).Walk (Sum.inr l₁) (Sum.inr l₂) :=
        .cons (leviGraph_adj_inr_inl.mpr hax.1) (.cons (leviGraph_adj_inl_inr.mpr hax.2) .nil)
      exact w.edist_le.trans (Nat.cast_le.mpr (by simp [w]))

/-- The Levi incidence graph of any projective plane is connected. -/
theorem connected_leviGraph : (leviGraph P L).Connected := by
  obtain ⟨p₁, -⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  have : Nonempty (P ⊕ L) := ⟨Sum.inl p₁⟩
  have hle : (leviGraph P L).ediam ≤ 3 := SimpleGraph.ediam_le_of_edist_le edist_leviGraph_le_three
  exact (leviGraph P L).connected_of_ediam_ne_top (lt_of_le_of_lt hle (by decide)).ne

/-- The Levi incidence graph of any projective plane has extended diameter `3`. -/
@[simp, grind =] theorem ediam_leviGraph : (leviGraph P L).ediam = 3 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le edist_leviGraph_le_three) ?_
  obtain ⟨p₁, -, -, -, l₂, -, h₁₂, -⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  obtain ⟨w, hw⟩ := (connected_leviGraph (P := P) (L := L)).exists_walk_length_eq_edist
    (Sum.inl p₁) (Sum.inr l₂)
  obtain ⟨m, hm⟩ := odd_length_walk_leviGraph_inl_inr w
  have hne1 : w.length ≠ 1 := fun h1 ↦ h₁₂ (w.adj_of_length_eq_one h1)
  have h3 : 3 ≤ w.length := by omega
  exact (Nat.cast_le.mpr h3).trans (hw.trans_le SimpleGraph.edist_le_ediam)

/-- The Levi incidence graph of any projective plane has `ℕ`-valued diameter `3`. -/
@[simp, grind =] theorem diam_leviGraph : (leviGraph P L).diam = 3 := by
  rw [SimpleGraph.diam, ediam_leviGraph]; rfl

/-- The Levi incidence graph of any projective plane has extended girth `6`. -/
@[simp, grind =] theorem egirth_leviGraph : (leviGraph P L).egirth = 6 := by
  refine le_antisymm ?_ (six_le_egirth_leviGraph_iff_partialLinear.mpr inferInstance)
  obtain ⟨p₁, p₂, p₃, _, l₂, l₃, h₁₂, _, _, h₂₂, h₂₃, _, h₃₂, h₃₃⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  have hp₁₂ : p₁ ≠ p₂ := (ne_of_mem_of_not_mem h₂₂ h₁₂).symm
  have hp₁₃ : p₁ ≠ p₃ := (ne_of_mem_of_not_mem h₃₂ h₁₂).symm
  have hp₂₃ : p₂ ≠ p₃ := ne_of_mem_of_not_mem h₂₃ h₃₃
  set m₁₂ := HasLines.mkLine (L := L) hp₁₂
  set m₁₃ := HasLines.mkLine (L := L) hp₁₃
  have hm₁₂ : p₁ ∈ m₁₂ ∧ p₂ ∈ m₁₂ := HasLines.mkLine_ax (L := L) hp₁₂
  have hm₁₃ : p₁ ∈ m₁₃ ∧ p₃ ∈ m₁₃ := HasLines.mkLine_ax (L := L) hp₁₃
  have hm₁₂_l₂ : m₁₂ ≠ l₂ := fun h ↦ h₁₂ (h ▸ hm₁₂.1)
  have hm₁₃_l₂ : m₁₃ ≠ l₂ := fun h ↦ h₁₂ (h ▸ hm₁₃.1)
  have hm₁₂_m₁₃ : m₁₂ ≠ m₁₃ := fun h ↦
    hm₁₂_l₂ (PartialLinear.eq_of_ne_point hp₂₃ hm₁₂.2 (h ▸ hm₁₃.2) h₂₂ h₃₂)
  let c : (leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₁) :=
    .cons (leviGraph_adj_inl_inr.mpr hm₁₂.1) (.cons (leviGraph_adj_inr_inl.mpr hm₁₂.2)
      (.cons (leviGraph_adj_inl_inr.mpr h₂₂) (.cons (leviGraph_adj_inr_inl.mpr h₃₂)
        (.cons (leviGraph_adj_inl_inr.mpr hm₁₃.2)
          (.cons (leviGraph_adj_inr_inl.mpr hm₁₃.1) .nil)))))
  have hc : c.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [c, SimpleGraph.Walk.isPath_def, hp₁₂.symm, hp₁₃.symm, hp₂₃, hm₁₂_l₂, hm₁₃_l₂.symm,
      hm₁₂_m₁₃], by simp [c]⟩
  exact hc.egirth_le_length

/-- The Levi incidence graph of any projective plane has `ℕ`-valued girth `6`. -/
@[simp, grind =] theorem girth_leviGraph : (leviGraph P L).girth = 6 := by
  rw [SimpleGraph.girth, egirth_leviGraph]; rfl

end ProjectivePlane

/-- **Converse of Tutte's generalized-triangle theorem.** Any (not necessarily finite)
configuration `(P, L)` whose Levi graph is connected with extended girth at least `6`, extended
diameter at most `3`, and at least `3` incident lines per point and `3` incident points per line is
a projective plane. -/
@[instance_reducible]
noncomputable def projectivePlaneOfLeviGraph {P L : Type*} [Membership P L]
    (hconn : (leviGraph P L).Connected)
    (hgirth : 6 ≤ (leviGraph P L).egirth)
    (hdiam : (leviGraph P L).ediam ≤ 3)
    (hpt : ∀ p : P, 3 ≤ ENat.card {l : L // p ∈ l})
    (hln : ∀ l : L, 3 ≤ ENat.card {p : P // p ∈ l}) : ProjectivePlane P L := by
  have hpl : PartialLinear P L := six_le_egirth_leviGraph_iff_partialLinear.mp hgirth
  have hjoin : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l := by
    intro p₁ p₂ hne
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_edist (Sum.inl p₁) (Sum.inl p₂)
    have hle3 : w.length ≤ 3 := Nat.cast_le.mp
      ((hw.trans_le (SimpleGraph.edist_le_ediam.trans hdiam) : (w.length : ℕ∞) ≤ ((3 : ℕ) : ℕ∞)))
    obtain ⟨m, hm⟩ := even_length_walk_leviGraph_inl_inl w
    have hne0 : w.length ≠ 0 := fun h0 ↦ hne (Sum.inl.inj (w.eq_of_length_eq_zero h0))
    have hlen2 : w.length = 2 := by omega
    rcases w with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ <;> simp at hlen2
    · rename_i v; cases v with | inl => exact False.elim ha | inr l => exact ⟨l, ha, hb⟩
  have hmeet : ∀ {l₁ l₂ : L}, l₁ ≠ l₂ → ∃ p : P, p ∈ l₁ ∧ p ∈ l₂ := by
    intro l₁ l₂ hne
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_edist (Sum.inr l₁) (Sum.inr l₂)
    have hle3 : w.length ≤ 3 := Nat.cast_le.mp
      ((hw.trans_le (SimpleGraph.edist_le_ediam.trans hdiam) : (w.length : ℕ∞) ≤ ((3 : ℕ) : ℕ∞)))
    obtain ⟨m, hm⟩ := even_length_walk_leviGraph_inr_inr w
    have hne0 : w.length ≠ 0 := fun h0 ↦ hne (Sum.inr.inj (w.eq_of_length_eq_zero h0))
    have hlen2 : w.length = 2 := by omega
    rcases w with _ | ⟨ha, _ | ⟨hb, _ | _⟩⟩ <;> simp at hlen2
    · rename_i v; cases v with | inl p => exact ⟨p, ha, hb⟩ | inr => exact False.elim ha
  have hex_pt : ∀ l : L, ∃ p : P, p ∉ l := fun l ↦ by
    obtain ⟨⟨p₀, hp₀l⟩, -⟩ := ENat.three_le_card_iff.mp (hln l)
    obtain ⟨⟨m, hp₀m⟩, hml, -⟩ := ENat.exists_ne_ne_of_three_le (hpt p₀) ⟨l, hp₀l⟩ ⟨l, hp₀l⟩
    obtain ⟨⟨p, hpm⟩, hpp₀, -⟩ := ENat.exists_ne_ne_of_three_le (hln m) ⟨p₀, hp₀m⟩ ⟨p₀, hp₀m⟩
    exact ⟨p, fun hpl_mem ↦ (Subtype.coe_ne_coe.mpr hml)
      (hpl.eq_of_ne_point (Subtype.coe_ne_coe.mpr hpp₀) hpm hp₀m hpl_mem hp₀l)⟩
  have hex_ln : ∀ p : P, ∃ l : L, p ∉ l := fun p ↦ by
    obtain ⟨⟨l₀, hpl₀⟩, -⟩ := ENat.three_le_card_iff.mp (hpt p)
    obtain ⟨⟨q, hql₀⟩, hqp, -⟩ := ENat.exists_ne_ne_of_three_le (hln l₀) ⟨p, hpl₀⟩ ⟨p, hpl₀⟩
    obtain ⟨⟨l, hql⟩, hll₀, -⟩ := ENat.exists_ne_ne_of_three_le (hpt q) ⟨l₀, hql₀⟩ ⟨l₀, hql₀⟩
    exact ⟨l, fun hpl_mem ↦ (Subtype.coe_ne_coe.mpr hqp)
      (hpl.eq_of_ne_line (Subtype.coe_ne_coe.mpr hll₀) hql hpl_mem hql₀ hpl₀)⟩
  have hnonemptyL : Nonempty L := by
    obtain ⟨u⟩ := hconn.nonempty
    rcases u with p | l
    · obtain ⟨⟨l, -⟩, -⟩ := ENat.three_le_card_iff.mp (hpt p); exact ⟨l⟩
    · exact ⟨l⟩
  refine { exists_point := hex_pt, exists_line := hex_ln, eq_or_eq := hpl.eq_or_eq
           mkPoint := fun hne ↦ Classical.choose (hmeet hne)
           mkPoint_ax := fun hne ↦ Classical.choose_spec (hmeet hne)
           mkLine := fun hne ↦ Classical.choose (hjoin hne)
           mkLine_ax := fun hne ↦ Classical.choose_spec (hjoin hne), exists_config := ?_ }
  obtain ⟨l₂⟩ := hnonemptyL
  obtain ⟨⟨q, hql₂⟩, ⟨p₂, h₂₂⟩, ⟨p₃, h₃₂⟩, hqp₂, hqp₃, hp₂₃⟩ :=
    ENat.three_le_card_iff.mp (hln l₂)
  obtain ⟨p₁, h₁₂⟩ := hex_pt l₂
  obtain ⟨l₁, hp₁l₁, hql₁⟩ := hjoin (ne_of_mem_of_not_mem hql₂ h₁₂).symm
  have hp₁₂ : p₁ ≠ p₂ := (ne_of_mem_of_not_mem h₂₂ h₁₂).symm
  obtain ⟨m₁₂, hp₁m₁₂, hp₂m₁₂⟩ := hjoin hp₁₂
  obtain ⟨⟨l₃, h₂₃⟩, hl₃_l₂, hl₃_m₁₂⟩ :=
    ENat.exists_ne_ne_of_three_le (hpt p₂) ⟨l₂, h₂₂⟩ ⟨m₁₂, hp₂m₁₂⟩
  have hl₁_l₂ : l₁ ≠ l₂ := fun h ↦ h₁₂ (h ▸ hp₁l₁)
  refine ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁₂, ?_, ?_, h₂₂, h₂₃, ?_, h₃₂, ?_⟩
  · exact fun h₁₃ ↦ (Subtype.coe_ne_coe.mpr hl₃_m₁₂)
      (hpl.eq_of_ne_point hp₁₂ h₁₃ h₂₃ hp₁m₁₂ hp₂m₁₂)
  · exact fun h₂₁ ↦ hl₁_l₂ (hpl.eq_of_ne_point (Subtype.coe_ne_coe.mpr hqp₂) hql₁ h₂₁ hql₂ h₂₂)
  · exact fun h₃₁ ↦ hl₁_l₂ (hpl.eq_of_ne_point (Subtype.coe_ne_coe.mpr hqp₃) hql₁ h₃₁ hql₂ h₃₂)
  · exact fun h₃₃ ↦ (Subtype.coe_ne_coe.mpr hl₃_l₂)
      (hpl.eq_of_ne_point (Subtype.coe_ne_coe.mpr hp₂₃) h₂₃ h₃₃ h₂₂ h₃₂)

/-- **Tutte's characterization of projective planes (inequality form).** A configuration `(P, L)`
admits a `ProjectivePlane` structure if and only if `leviGraph P L` is connected with extended
girth at least `6`, extended diameter at most `3`, and at least `3` incident elements on every
point and line. -/
theorem nonempty_projectivePlane_iff_leviGraph (P L : Type*) [Membership P L] :
    Nonempty (ProjectivePlane P L) ↔
      (leviGraph P L).Connected ∧ 6 ≤ (leviGraph P L).egirth ∧ (leviGraph P L).ediam ≤ 3 ∧
      (∀ p : P, 3 ≤ ENat.card {l : L // p ∈ l}) ∧ (∀ l : L, 3 ≤ ENat.card {p : P // p ∈ l}) :=
  ⟨fun ⟨hP⟩ ↦ ⟨@ProjectivePlane.connected_leviGraph P L _ hP,
      (@ProjectivePlane.egirth_leviGraph P L _ hP).symm.le,
      (@ProjectivePlane.ediam_leviGraph P L _ hP).le,
      @ProjectivePlane.three_le_enatCard_linesThrough P L _ hP,
      @ProjectivePlane.three_le_enatCard_pointsOn P L _ hP⟩,
    fun ⟨hconn, hgirth, hdiam, hpt, hln⟩ ↦
      ⟨projectivePlaneOfLeviGraph hconn hgirth hdiam hpt hln⟩⟩

/-- **Tutte's generalized-triangle characterization of projective planes (equality form).** A
configuration `(P, L)` admits a `ProjectivePlane` structure if and only if `leviGraph P L` is
connected, has `egirth = 6` and `ediam = 3`, and every vertex in `P ⊕ L` has at least `3` distinct
neighbors. -/
theorem nonempty_projectivePlane_iff_leviGraph_eq (P L : Type*) [Membership P L] :
    Nonempty (ProjectivePlane P L) ↔
      (leviGraph P L).Connected ∧ (leviGraph P L).egirth = 6 ∧ (leviGraph P L).ediam = 3 ∧
      ∀ u : P ⊕ L, 3 ≤ ENat.card ((leviGraph P L).neighborSet u) := by
  refine ⟨fun ⟨hP⟩ ↦ ⟨@ProjectivePlane.connected_leviGraph P L _ hP,
    @ProjectivePlane.egirth_leviGraph P L _ hP, @ProjectivePlane.ediam_leviGraph P L _ hP,
    @ProjectivePlane.three_le_enatCard_neighborSet_leviGraph P L _ hP⟩, ?_⟩
  rintro ⟨hconn, hgirth, hdiam, hdeg⟩
  refine ⟨projectivePlaneOfLeviGraph hconn hgirth.symm.le hdiam.le ?_ ?_⟩
  · intro p; simpa only [enatCard_neighborSet_leviGraph_inl] using hdeg (Sum.inl p)
  · intro l; simpa only [enatCard_neighborSet_leviGraph_inr] using hdeg (Sum.inr l)

end ProjectivePlaneCharacterization

/-! ### Finite projective planes as Moore girth-six cages and concrete witnesses -/

section CageEqualityAndWitnesses

namespace ProjectivePlane

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- For any finite projective plane `(P, L)` of order `n` whose Levi graph is locally finite,
`leviGraph P L` is `(n + 1)`-regular. -/
theorem isRegularOfDegree_leviGraph [Finite P] [Finite L] [(leviGraph P L).LocallyFinite] :
    (leviGraph P L).IsRegularOfDegree (order P L + 1) :=
  isRegularOfDegree_leviGraph_iff.mpr inferInstance

/-- The Levi graph of any `Fintype` projective plane `(P, L)` of order `n` has
`2 * ((n + 1) ^ 2 - (n + 1) + 1)` vertices, attaining the girth-six Moore bound with equality. -/
theorem fintypeCard_leviGraph_eq_mooreBound [Fintype P] [Fintype L] :
    Fintype.card (P ⊕ L) = 2 * ((order P L + 1) ^ 2 - (order P L + 1) + 1) := by
  set n := order P L
  have hsq : (n + 1) ^ 2 - (n + 1) + 1 = n ^ 2 + n + 1 := by
    have : (n + 1) ^ 2 = (n ^ 2 + n) + (n + 1) := by ring
    omega
  rw [Fintype.card_sum, card_points P L, card_lines P L, hsq, two_mul]

/-- `Nat.card` version of `ProjectivePlane.fintypeCard_leviGraph_eq_mooreBound` over
`[Finite P] [Finite L]`. -/
theorem natCard_leviGraph_eq_mooreBound [Finite P] [Finite L] :
    Nat.card (P ⊕ L) = 2 * ((order P L + 1) ^ 2 - (order P L + 1) + 1) := by
  cases nonempty_fintype P; cases nonempty_fintype L
  simpa only [Nat.card_eq_fintype_card] using fintypeCard_leviGraph_eq_mooreBound (P := P) (L := L)

end ProjectivePlane

/-- `ProjectivePlane` structure on the cyclic Fano configuration `(ZMod 7, FanoCyclicLine)`
(`PG(2, 2)`). -/
noncomputable instance instProjectivePlaneFanoCyclic : ProjectivePlane (ZMod 7) FanoCyclicLine := by
  have hex_pt : ∀ l : FanoCyclicLine, ∃ p : ZMod 7, p ∉ l := fun l ↦
    ⟨l.shift + 2, by rw [CyclicLine.mem_iff, add_sub_cancel_left, fanoDiffSet_def]; decide⟩
  have hex_ln : ∀ p : ZMod 7, ∃ l : FanoCyclicLine, p ∉ l := fun p ↦
    ⟨⟨p - 2⟩, by rw [CyclicLine.mem_iff, sub_sub_cancel, fanoDiffSet_def]; decide⟩
  let hlines : HasLines (ZMod 7) FanoCyclicLine :=
    { exists_point := hex_pt, exists_line := hex_ln, eq_or_eq := PartialLinear.eq_or_eq
      mkLine := fun {p₁ p₂} hne ↦ Classical.choose (card_fanoCyclic_eq_bound.2 p₁ p₂ hne)
      mkLine_ax := fun {p₁ p₂} hne ↦ Classical.choose_spec (card_fanoCyclic_eq_bound.2 p₁ p₂ hne) }
  let _ : HasLines (ZMod 7) FanoCyclicLine := hlines
  have hcard : Fintype.card (ZMod 7) = Fintype.card FanoCyclicLine := by simp
  let hpts : HasPoints (ZMod 7) FanoCyclicLine := HasLines.hasPoints hcard
  refine { hpts, hlines with exists_config := ⟨2, 0, 1, ⟨2⟩, ⟨0⟩, ⟨4⟩, ?_⟩ }
  simp only [fanoDiffSet_def]; decide

/-- The cyclic Fano plane `(ZMod 7, FanoCyclicLine)` has projective order `2`. -/
@[simp, grind =] theorem order_fanoCyclic :
    ProjectivePlane.order (ZMod 7) FanoCyclicLine = 2 := by
  have h := ProjectivePlane.lineCount_eq FanoCyclicLine (0 : ZMod 7)
  have h3 : lineCount FanoCyclicLine (0 : ZMod 7) = 3 :=
    IsPointRegular.lineCount_eq (L := FanoCyclicLine) (r := 3) 0
  omega

/-- **Heawood `(3, 6)`-cage witness.** The Levi graph of `(ZMod 7, FanoCyclicLine)` is `3`-regular,
connected, of extended girth `6` and extended diameter `3`, on `14 = 2 * (3 ^ 2 - 3 + 1)` vertices
(attaining `SimpleGraph.moore_bound_of_six_le_egirth` with equality). -/
theorem heawoodGraph_isRegular_and_mooreBound :
    (leviGraph (ZMod 7) FanoCyclicLine).IsRegularOfDegree 3 ∧
    (leviGraph (ZMod 7) FanoCyclicLine).Connected ∧
    (leviGraph (ZMod 7) FanoCyclicLine).egirth = 6 ∧
    (leviGraph (ZMod 7) FanoCyclicLine).ediam = 3 ∧
    Fintype.card (ZMod 7 ⊕ FanoCyclicLine) = 14 ∧
    Fintype.card (ZMod 7 ⊕ FanoCyclicLine) = 2 * (3 ^ 2 - 3 + 1) := by
  have hreg : (leviGraph (ZMod 7) FanoCyclicLine).IsRegularOfDegree 3 :=
    isRegularOfDegree_leviGraph_iff.mpr inferInstance
  have hcard : Fintype.card (ZMod 7 ⊕ FanoCyclicLine) = 14 := by simp
  exact ⟨hreg, ProjectivePlane.connected_leviGraph, ProjectivePlane.egirth_leviGraph,
    ProjectivePlane.ediam_leviGraph, hcard, hcard⟩

/-- **Strict Moore inequality witness.** The Levi graph of `(ZMod 4, ZModFourCycleLine)` is
`2`-regular (`C_8`) with `6 ≤ egirth`, and has `8 > 6 = 2 * (2 ^ 2 - 2 + 1)` vertices. -/
theorem zmodFourCycle_leviGraph_gt_mooreBound :
    (leviGraph (ZMod 4) ZModFourCycleLine).IsRegularOfDegree 2 ∧
    6 ≤ (leviGraph (ZMod 4) ZModFourCycleLine).egirth ∧
    2 * (2 ^ 2 - 2 + 1) < Fintype.card (ZMod 4 ⊕ ZModFourCycleLine) :=
  ⟨isRegularOfDegree_leviGraph_iff.mpr inferInstance,
    six_le_egirth_leviGraph_iff_partialLinear.mpr inferInstance, by simp⟩

/-- **Girth-four non-partial-linear witness.** The Levi graph of the cyclic configuration
`(ZMod 4, CyclicLine 4 {0, 1, 2})` has extended girth `4` and `ℕ`-valued girth `4`. -/
theorem egirth_leviGraph_zmodFourTriple :
    (leviGraph (ZMod 4) (CyclicLine 4 ({0, 1, 2} : Finset (ZMod 4)))).egirth = 4 ∧
    (leviGraph (ZMod 4) (CyclicLine 4 ({0, 1, 2} : Finset (ZMod 4)))).girth = 4 := by
  have heg : (leviGraph (ZMod 4) (CyclicLine 4 ({0, 1, 2} : Finset (ZMod 4)))).egirth = 4 :=
    egirth_leviGraph_eq_four_iff_not_partialLinear.mpr not_partialLinear_zmodFourTriple
  exact ⟨heg, by rw [SimpleGraph.girth, heg]; rfl⟩

end CageEqualityAndWitnesses

end Configuration

end
