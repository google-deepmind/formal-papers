module

public import PaperLib.Combinatorics.Digraph.LocalSemicomplete.Defs
public import PaperLib.Combinatorics.Digraph.Connectivity

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Tactic.FinCases

/-!
# Canonical Violating Triples and Mixed Circuit Elimination

This module proves the canonical violating triple lifting lemma and mixed-circuit elimination
for finite loopless locally semicomplete digraphs:

1. **Forbidden small patterns**:
   `Digraph.not_three_asym_cycle` and `Digraph.not_four_forbidden_pattern`.
2. **Canonical violating triple lifting**:
   `Digraph.IsLocallySemicomplete.exists_isCanonicalViolatingTriple_left`,
   `Digraph.IsLocallySemicomplete.exists_isCanonicalViolatingTriple_right`, and
   `Digraph.IsLocallySemicomplete.exists_isCanonicalViolatingTriple`.
3. **Mixed circuits and their nonexistence**:
   `Digraph.MixedCircuitStep`, `Digraph.exists_mixed_circuit_of_step`, and
   `Digraph.no_mixed_circuit`.

## Main declarations

- `Digraph.not_three_asym_cycle`, `Digraph.not_four_forbidden_pattern`
- `Digraph.IsLocallySemicomplete.exists_isCanonicalViolatingTriple_left`,
  `Digraph.IsLocallySemicomplete.exists_isCanonicalViolatingTriple_right`,
  `Digraph.IsLocallySemicomplete.exists_isCanonicalViolatingTriple`
- `Digraph.MixedCircuitStep`, `Digraph.exists_mixed_circuit_of_step`, `Digraph.no_mixed_circuit`

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Digraph

namespace Digraph

section CanonicalViolatingTriple
variable {V : Type*} {D : Digraph V}

/-- A loopless, forbidden-semicomplete-free digraph contains no asymmetric directed `3`-cycle. -/
theorem not_three_asym_cycle (hL : D.IsLoopless) (hfree : D.IsForbiddenSemicompleteFree)
    {a b c : V} (hab : D.asymPart.Adj a b) (hbc : D.asymPart.Adj b c)
    (hca : D.asymPart.Adj c a) : False := by
  have hab_ne := hL.ne_of_adj hab.1; have hbc_ne := hL.ne_of_adj hbc.1
  have hca_ne := hL.ne_of_adj hca.1; let f : Fin 3 → V := ![a, b, c]
  have hinj : Function.Injective f := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp only [f] at h
    all_goals first | rfl | exact (hab_ne h).elim | exact (hab_ne h.symm).elim |
      exact (hbc_ne h).elim | exact (hbc_ne h.symm).elim |
      exact (hca_ne h).elim | exact (hca_ne h.symm).elim
  refine hfree.2.2.2.false ⟨⟨f, hinj⟩, fun {i j} ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp only [f, cycTournamentFinThree_adj]
  all_goals first | exact iff_of_false (hL.not_adj_self _) (by decide) |
    exact iff_of_true hab.1 (by decide) | exact iff_of_false hab.2 (by decide) |
    exact iff_of_true hbc.1 (by decide) | exact iff_of_false hbc.2 (by decide) |
    exact iff_of_true hca.1 (by decide) | exact iff_of_false hca.2 (by decide)

/-- A loopless, forbidden-semicomplete-free digraph cannot contain the `4`-vertex configuration
with symmetric diagonals `(a₀, a₂)` and `(a₁, a₃)`, non-symmetric arcs `a₀ → a₁ → a₂` and
`a₃ → a₀`, and an arc between `a₂` and `a₃`. -/
theorem not_four_forbidden_pattern (hL : D.IsLoopless)
    (hfree : D.IsForbiddenSemicompleteFree) {a₀ a₁ a₂ a₃ : V}
    (h02 : D.symmPart.Adj a₀ a₂) (h13 : D.symmPart.Adj a₁ a₃)
    (h01 : D.asymPart.Adj a₀ a₁) (h12 : D.asymPart.Adj a₁ a₂)
    (h30 : D.asymPart.Adj a₃ a₀) (h23 : D.Adj a₂ a₃ ∨ D.Adj a₃ a₂) : False := by
  have h01_ne := hL.ne_of_adj h01.1; have h02_ne := hL.ne_of_adj h02.1
  have h03_ne := (hL.ne_of_adj h30.1).symm; have h12_ne := hL.ne_of_adj h12.1
  have h13_ne := hL.ne_of_adj h13.1
  have h23_ne : a₂ ≠ a₃ := h23.elim hL.ne_of_adj fun h ↦ (hL.ne_of_adj h).symm
  let f : Fin 4 → V := ![a₀, a₁, a₂, a₃]
  have hinj : Function.Injective f := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp only [f] at h
    all_goals first | rfl | exact (h01_ne h).elim | exact (h01_ne h.symm).elim |
      exact (h02_ne h).elim | exact (h02_ne h.symm).elim |
      exact (h03_ne h).elim | exact (h03_ne h.symm).elim |
      exact (h12_ne h).elim | exact (h12_ne h.symm).elim |
      exact (h13_ne h).elim | exact (h13_ne h.symm).elim |
      exact (h23_ne h).elim | exact (h23_ne h.symm).elim
  have hmk : ∀ {F : Digraph (Fin 4)} {b23 b32 : Prop}
      (hF : ∀ i j : Fin 4, F.Adj i j ↔
        (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 2 ∨ j = 3)) ∨
        (i = 2 ∧ (j = 0 ∨ b23 ∧ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 1 ∨ b32 ∧ j = 2))),
      (D.Adj a₂ a₃ ↔ b23) → (D.Adj a₃ a₂ ↔ b32) → F.Embedding D := fun {F b23 b32} hF hb1 hb2 ↦
    ⟨⟨f, hinj⟩, fun {i j} ↦ by
      rw [hF]; fin_cases i <;> fin_cases j <;> simp only [f]
      all_goals first |
        simpa using (iff_of_false (hL.not_adj_self _) (by decide) : _ ↔ False) |
        simpa using (iff_of_true h01.1 trivial) | simpa using (iff_of_true h02.1 trivial) |
        simpa using (iff_of_false h30.2 (by decide) : _ ↔ False) |
        simpa using (iff_of_false h01.2 (by decide) : _ ↔ False) |
        simpa using (iff_of_true h12.1 trivial) | simpa using (iff_of_true h13.1 trivial) |
        simpa using (iff_of_true h02.2 trivial) |
        simpa using (iff_of_false h12.2 (by decide) : _ ↔ False) |
        simpa using (iff_of_true h30.1 trivial) | simpa using (iff_of_true h13.2 trivial) |
        (simpa using hb1) | (simpa using hb2)⟩
  by_cases h23_adj : D.Adj a₂ a₃ <;> by_cases h32_adj : D.Adj a₃ a₂
  · exact hfree.1.false (hmk (b23 := True) (b32 := True)
      (fun i j ↦ by simp [forbiddenSemA_adj]) (iff_true_intro h23_adj) (iff_true_intro h32_adj))
  · exact hfree.2.1.false (hmk (b23 := True) (b32 := False)
      (fun i j ↦ by simp [forbiddenSemB_adj]) (iff_true_intro h23_adj) (iff_false_intro h32_adj))
  · exact hfree.2.2.1.false (hmk (b23 := False) (b32 := True)
      (fun i j ↦ by simp [forbiddenSemC_adj]) (iff_false_intro h23_adj) (iff_true_intro h32_adj))
  · exact (h23.elim h23_adj h32_adj).elim

private lemma exists_simplicial_in_component_boundary {G : SimpleGraph V} [Finite V]
    (hG : G.IsChordal) {u w : V} (huw : u ≠ w) (hnuw : ¬ G.Adj u w) :
    ∃ u' : V, G.IsSimplicial u' ∧
      ∃ r : G.Walk u u', ∀ z ∈ r.support, z ≠ w ∧ ¬ G.Adj z w := by
  classical
  have hex_nbr : ∀ {a b : V} (q : G.Walk a b), a ≠ b → ∃ y ∈ q.support, G.Adj y b := by
    intro a b q hne; induction q with
    | nil => exact (hne rfl).elim
    | @cons a x b hadj q' ih =>
      by_cases hxb : x = b
      · exact ⟨a, by simp, hxb ▸ hadj⟩
      · obtain ⟨y, hy, hyb⟩ := ih hxb; exact ⟨y, by simp [hy], hyb⟩
  have hsep0 : G.IsVertexSep u w (G.neighborSet w) := by
    rw [SimpleGraph.isVertexSep_iff]
    exact ⟨fun h ↦ hnuw h.symm, G.loopless.irrefl w, fun p ↦
      let ⟨y, hy, hyw⟩ := hex_nbr p huw; ⟨y, hy, hyw.symm⟩⟩
  obtain ⟨S, _, hS⟩ := SimpleGraph.exists_subset_isMinVertexSep (Set.toFinite _) hsep0
  have hSclique : G.IsClique S := hG.isClique_of_isMinVertexSep hS
  obtain ⟨huS, hwS, hnreach⟩ :=
    SimpleGraph.isVertexSep_iff_not_reachable_induce_compl.mp hS.1
  let Ku : Set V := {x | ∃ hx : x ∉ S, (G.induce Sᶜ).Reachable ⟨u, huS⟩ ⟨x, hx⟩}
  have huKu : u ∈ Ku := ⟨huS, .refl _⟩
  have hKu_nw : ∀ {x : V}, x ∈ Ku → x ≠ w ∧ ¬ G.Adj x w := by
    rintro x ⟨hxS, hreach⟩
    exact ⟨by rintro rfl; exact hnreach hreach,
      fun hadj ↦ hnreach (hreach.trans (SimpleGraph.Adj.reachable hadj))⟩
  have hnbr : ∀ {x : V}, x ∈ Ku → G.neighborSet x ⊆ Ku ∪ S := by
    rintro x ⟨hxS, hreach⟩ y (hy : G.Adj x y)
    exact by_cases (fun hyS : y ∈ S ↦ .inr hyS)
      fun hyS ↦ .inl ⟨hyS, hreach.trans (SimpleGraph.Adj.reachable hy)⟩
  have hsim_of : ∀ {x : V} (hx : x ∈ Ku),
      (G.induce (Ku ∪ S)).IsSimplicial ⟨x, .inl hx⟩ → G.IsSimplicial x := by
    intro x hx hxsim; rw [SimpleGraph.isSimplicial_iff] at hxsim ⊢
    intro a ha b hb hne
    exact hxsim (x := ⟨a, hnbr hx ha⟩) (y := ⟨b, hnbr hx hb⟩)
      (show (G.induce (Ku ∪ S)).Adj ⟨x, .inl hx⟩ ⟨a, hnbr hx ha⟩ from ha)
      (show (G.induce (Ku ∪ S)).Adj ⟨x, .inl hx⟩ ⟨b, hnbr hx hb⟩ from hb)
      (Subtype.coe_ne_coe.mp hne)
  have hwalk_of : ∀ {x : V}, x ∈ Ku →
      ∃ r : G.Walk u x, ∀ z ∈ r.support, z ≠ w ∧ ¬ G.Adj z w := by
    rintro x ⟨hxS, hreach⟩; obtain ⟨q⟩ := hreach
    refine ⟨q.map (SimpleGraph.Embedding.induce Sᶜ).toHom, fun z hz ↦ ?_⟩
    obtain ⟨⟨z, hzS⟩, hzq, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map _ q ▸ hz)
    exact hKu_nw ⟨hzS, ⟨q.takeUntil ⟨z, hzS⟩ hzq⟩⟩
  let H := G.induce (Ku ∪ S); have hH : H.IsChordal := hG.induce (Ku ∪ S)
  by_cases htop : H = ⊤
  · refine ⟨u, hsim_of huKu ?_, hwalk_of huKu⟩
    rw [SimpleGraph.isSimplicial_iff]; intro a _ b _ hne
    change H.Adj a b; rw [htop]; exact hne
  · obtain ⟨s₁, s₂, hsne, hsnadj, hs₁, hs₂⟩ := hH.exists_two_not_adj_isSimplicial_of_ne_top htop
    have hnot_both : ¬ (s₁.val ∈ S ∧ s₂.val ∈ S) := fun ⟨h1, h2⟩ ↦
      hsnadj (hSclique h1 h2 (Subtype.coe_ne_coe.mpr hsne))
    have hex_Ku : ∃ s : ↥(Ku ∪ S), s.val ∈ Ku ∧ H.IsSimplicial s := by
      by_cases h1 : s₁.val ∈ S
      · exact ⟨s₂, s₂.property.resolve_right fun h2 ↦ hnot_both ⟨h1, h2⟩, hs₂⟩
      · exact ⟨s₁, s₁.property.resolve_right h1, hs₁⟩
    obtain ⟨⟨u', hu'mem⟩, hu'Ku, hu'sim⟩ := hex_Ku
    exact ⟨u', hsim_of hu'Ku hu'sim, hwalk_of hu'Ku⟩

private lemma walk_step_violating (hlsc : D.IsLocallySemicomplete) (hL : D.IsLoopless)
    (hnocyc : ¬ ∃ c : List V, D.IsInducedAsymCycle c)
    (hfree : D.IsForbiddenSemicompleteFree) {x z v w : V}
    (hx_viol : D.IsViolatingTriple x v w) (hxv : D.asymPart.Adj x v)
    (hxz : D.symmPart.Adj x z) (hz : z ≠ w ∧ ¬ D.symmPart.Adj z w) :
    D.IsViolatingTriple z v w ∧ D.asymPart.Adj z v := by
  have hzv_ne : z ≠ v := fun heq ↦ hxv.2 (heq ▸ hxz.2)
  have hvw_ne : v ≠ w := hL.ne_of_adj hx_viol.2.2.1
  have hxw_ne : x ≠ w := hx_viol.2.2.2.1; have hnxw : ¬ D.Adj x w := hx_viol.2.2.2.2
  by_cases hwv : D.Adj w v
  · have hwx : D.Adj w x :=
      (hlsc.adj_of_mem_inNeighbor hxw_ne.symm hwv hx_viol.2.1).resolve_right hnxw
    have hwz_adj := hlsc.adj_of_mem_inNeighbor hz.1.symm hwx hxz.2
    have hzv_adj := hlsc.adj_of_mem_outNeighbor hzv_ne hxz.1 hxv.1
    have hnvz_sym : ¬ (D.Adj v z ∧ D.Adj z v) := fun ⟨hvz, hzv⟩ ↦
      hz.2 (hx_viol.1 ⟨hzv, hvz⟩ ⟨hx_viol.2.2.1, hwv⟩ hz.1)
    by_cases hvz : D.Adj v z
    · have hvz_asym : D.asymPart.Adj v z := ⟨hvz, fun hzv ↦ hnvz_sym ⟨hvz, hzv⟩⟩
      by_cases hzw : D.Adj z w
      · exact (not_four_forbidden_pattern hL hfree ⟨hwv, hx_viol.2.2.1⟩ hxz
          ⟨hwx, hnxw⟩ hxv ⟨hzw, fun hwz ↦ hz.2 ⟨hzw, hwz⟩⟩ (.inl hvz)).elim
      · have hwz_asym : D.asymPart.Adj w z := ⟨hwz_adj.resolve_right hzw, hzw⟩
        exact (not_four_forbidden_pattern hL hfree hxz ⟨hx_viol.2.2.1, hwv⟩
          hxv hvz_asym ⟨hwx, hnxw⟩ (.inr hwz_asym.1)).elim
    · have hzv : D.Adj z v := hzv_adj.resolve_right hvz
      by_cases hzw : D.Adj z w
      · exact (not_four_forbidden_pattern hL hfree ⟨hwv, hx_viol.2.2.1⟩ hxz
          ⟨hwx, hnxw⟩ hxv ⟨hzw, fun hwz ↦ hz.2 ⟨hzw, hwz⟩⟩ (.inr hzv)).elim
      · exact ⟨⟨hx_viol.1, hzv, hx_viol.2.2.1, hz.1, hzw⟩, ⟨hzv, hvz⟩⟩
  · have hnwx : ¬ D.Adj w x := fun hwx ↦ hnocyc ⟨[x, v, w], by
      refine ⟨⟨List.cons_ne_nil _ _, by simp [List.nodup_cons, hL.ne_of_adj hxv.1, hxw_ne, hvw_ne],
        ?_, ⟨hwx, hnxw⟩⟩,
        ⟨List.cons_ne_nil _ _, by simp [List.nodup_cons, hL.ne_of_adj hxv.1, hxw_ne, hvw_ne],
        by simp [List.isChain_cons_cons, hxv.1, hx_viol.2.2.1], hwx⟩, fun i j hij ↦ ?_⟩
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hxv, hx_viol.2.2.1, hwv⟩
      · fin_cases i <;> fin_cases j <;> simp_all⟩
    have hnzw : ¬ D.Adj z w := fun hzw ↦
      (hlsc.adj_of_mem_outNeighbor hxw_ne hxz.2 hzw).elim hnxw hnwx
    have hnwz : ¬ D.Adj w z := fun hwz ↦
      (hlsc.adj_of_mem_inNeighbor hxw_ne hxz.1 hwz).elim hnxw hnwx
    have hzv_adj := hlsc.adj_of_mem_outNeighbor hzv_ne hxz.1 hxv.1
    have hnvz : ¬ D.Adj v z := fun hvz ↦
      (hlsc.adj_of_mem_outNeighbor hz.1 hvz hx_viol.2.2.1).elim hnzw hnwz
    exact ⟨⟨hx_viol.1, hzv_adj.resolve_right hnvz, hx_viol.2.2.1, hz.1, hnzw⟩,
      ⟨hzv_adj.resolve_right hnvz, hnvz⟩⟩

/-- **Canonical Violating Triple Lemma (left leg)**: in a finite loopless locally semicomplete
digraph `D` whose symmetric part is chordal, with no induced asymmetric directed cycle and no
Meister–Telle forbidden semicomplete subdigraph, every violating triple `(u, v, w)` with
non-symmetric `(u, v)` can be replaced on the left by a violating triple `(u', v, w)` with `u'`
di-simplicial in `D.symmPart` and `(u', v)` non-symmetric. -/
theorem IsLocallySemicomplete.exists_isCanonicalViolatingTriple_left [Finite V]
    (hlsc : D.IsLocallySemicomplete) (hL : D.IsLoopless) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ c : List V, D.IsInducedAsymCycle c) (hfree : D.IsForbiddenSemicompleteFree)
    {u v w : V} (hviol : D.IsViolatingTriple u v w) (huv : D.asymPart.Adj u v) :
    ∃ u' : V, D.symmPart.IsDiSimplicial u' ∧ D.IsViolatingTriple u' v w ∧ D.asymPart.Adj u' v := by
  let G := D.symmPart.toSimpleGraphInclusive
  have hG : G.IsChordal := (isChordal_iff_isChordal_toSimpleGraphInclusive
    (isSymmetric_symmPart D)).mp hS
  have hadj_symm : ∀ {a b : V}, G.Adj a b ↔ a ≠ b ∧ D.symmPart.Adj a b := fun {a b} ↦ by
    simp only [G, toSimpleGraphInclusive_adj, symmPart_adj]; tauto
  obtain ⟨u', hu'sim, r, hr⟩ := exists_simplicial_in_component_boundary hG hviol.2.2.2.1
    fun huw ↦ hviol.2.2.2.2 (hadj_symm.mp huw).2.1
  have hwalk : ∀ {a b : V} (p : G.Walk a b), (∀ z ∈ p.support, z ≠ w ∧ ¬ G.Adj z w) →
      D.IsViolatingTriple a v w → D.asymPart.Adj a v →
      D.IsViolatingTriple b v w ∧ D.asymPart.Adj b v := by
    intro a b p hp haviol haasym; induction p with
    | nil => exact ⟨haviol, haasym⟩
    | @cons x z b hxz p' ih =>
      have hz_mem := hp z (by simp [SimpleGraph.Walk.support_cons])
      obtain ⟨hzviol, hzasym⟩ := walk_step_violating hlsc hL hnocyc hfree haviol haasym
        (hadj_symm.mp hxz).2 ⟨hz_mem.1, fun h ↦ hz_mem.2 (hadj_symm.mpr ⟨hz_mem.1, h⟩)⟩
      exact ih (fun y hy ↦ hp y (by simp [SimpleGraph.Walk.support_cons, hy])) hzviol hzasym
  obtain ⟨hu'viol, hu'asym⟩ := hwalk r hr hviol huv
  exact ⟨u', (isDiSimplicial_iff_isSimplicial_toSimpleGraphInclusive
    (isSymmetric_symmPart D) u').mpr hu'sim, hu'viol, hu'asym⟩

/-- **Canonical Violating Triple Lemma (right leg)**: dual to
`IsLocallySemicomplete.exists_isCanonicalViolatingTriple_left` via `D.reverse`. -/
theorem IsLocallySemicomplete.exists_isCanonicalViolatingTriple_right [Finite V]
    (hlsc : D.IsLocallySemicomplete) (hL : D.IsLoopless) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ c : List V, D.IsInducedAsymCycle c) (hfree : D.IsForbiddenSemicompleteFree)
    {u v w : V} (hviol : D.IsViolatingTriple u v w) (hvw : D.asymPart.Adj v w) :
    ∃ w' : V, D.symmPart.IsDiSimplicial w' ∧ D.IsViolatingTriple u v w' ∧ D.asymPart.Adj v w' := by
  have hnocyc_rev : ¬ ∃ c : List V, D.reverse.IsInducedAsymCycle c := fun ⟨c, hc⟩ ↦
    hnocyc ⟨c.reverse, by simpa [reverse_reverse] using hc.reverse⟩
  obtain ⟨w', hw'sim, hw'viol, hw'asym⟩ :=
    hlsc.reverse.exists_isCanonicalViolatingTriple_left hL (by simpa using hS.reverse)
      hnocyc_rev hfree.reverse hviol.reverse (by simpa [asymPart_reverse] using hvw)
  exact ⟨w', by simpa [symmPart_reverse] using hw'sim, hw'viol.reverse,
    by simpa [asymPart_reverse] using hw'asym⟩

/-- **Canonical Violating Triple Lemma**: every violating triple centered at `v` can be upgraded
to a canonical violating triple centered at `v`. -/
theorem IsLocallySemicomplete.exists_isCanonicalViolatingTriple [Finite V]
    (hlsc : D.IsLocallySemicomplete) (hL : D.IsLoopless) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ c : List V, D.IsInducedAsymCycle c) (hfree : D.IsForbiddenSemicompleteFree)
    {u v w : V} (hviol : D.IsViolatingTriple u v w) :
    ∃ u' w' : V, D.IsCanonicalViolatingTriple u' v w' := by
  rcases hviol.exists_asym with huv | hvw
  · obtain ⟨u', hu'sim, hu'viol, _⟩ :=
      hlsc.exists_isCanonicalViolatingTriple_left hL hS hnocyc hfree hviol huv
    by_cases hvw : D.asymPart.Adj v w
    · obtain ⟨w', hw'sim, hw'viol, _⟩ :=
        hlsc.exists_isCanonicalViolatingTriple_right hL hS hnocyc hfree hu'viol hvw
      exact ⟨u', w', hw'viol, fun _ ↦ hu'sim, fun _ ↦ hw'sim⟩
    · exact ⟨u', w, hu'viol, fun _ ↦ hu'sim, fun h ↦ (hvw h).elim⟩
  · obtain ⟨w', hw'sim, hw'viol, _⟩ :=
      hlsc.exists_isCanonicalViolatingTriple_right hL hS hnocyc hfree hviol hvw
    by_cases huv : D.asymPart.Adj u v
    · obtain ⟨u', hu'sim, hu'viol, _⟩ :=
        hlsc.exists_isCanonicalViolatingTriple_left hL hS hnocyc hfree hw'viol huv
      exact ⟨u', w', hu'viol, fun _ ↦ hu'sim, fun _ ↦ hw'sim⟩
    · exact ⟨u, w', hw'viol, fun h ↦ (huv h).elim, fun _ ↦ hw'sim⟩

end CanonicalViolatingTriple

section MixedCircuits
variable {V : Type*} {D : Digraph V}

/-- One alternating step in a mixed circuit from `z₁` to `z₂` with partner `w`: either
`(z₂, z₁, w)` is a violating triple with `(z₂, z₁)` non-symmetric and `(z₁, w)` symmetric, or
`(w, z₁, z₂)` is a violating triple with `(w, z₁)` symmetric and `(z₁, z₂)` non-symmetric. -/
def MixedCircuitStep (D : Digraph V) (z₁ z₂ w : V) : Prop :=
  (D.IsViolatingTriple z₂ z₁ w ∧ D.asymPart.Adj z₂ z₁ ∧ D.symmPart.Adj z₁ w) ∨
    (D.IsViolatingTriple w z₁ z₂ ∧ D.symmPart.Adj w z₁ ∧ D.asymPart.Adj z₁ z₂)

private lemma mixedCircuitStep_reverse_iff {z₁ z₂ w : V} :
    MixedCircuitStep D.reverse z₁ z₂ w ↔ MixedCircuitStep D z₁ z₂ w := by
  have fwd : ∀ {E : Digraph V}, MixedCircuitStep E.reverse z₁ z₂ w → MixedCircuitStep E z₁ z₂ w :=
    fun {E} h ↦ by
      simp only [MixedCircuitStep, isViolatingTriple_reverse_iff, asymPart_reverse,
        symmPart_reverse, reverse_adj] at h
      exact h.elim (fun h1 ↦ .inr ⟨h1.1, h1.2.2.symm, h1.2.1⟩)
        (fun h2 ↦ .inl ⟨h2.1, h2.2.2, h2.2.1.symm⟩)
  exact ⟨fwd, fun h ↦ fwd (by simpa [reverse_reverse] using h)⟩

private lemma exists_periodic_segment {T : Type*} [Finite T] (next : T → T) (x₀ : T) :
    ∃ a b : ℕ, a < b ∧ next^[a] x₀ = next^[b] x₀ ∧
      ∀ b' < b, ∀ a' < b', next^[a'] x₀ ≠ next^[b'] x₀ := by
  classical
  let seq : ℕ → T := fun n ↦ next^[n] x₀
  obtain ⟨a₀, b₀, hab₀, heq₀⟩ := Finite.exists_ne_map_eq_of_infinite seq
  wlog hlt₀ : a₀ < b₀ generalizing a₀ b₀
  · exact this b₀ a₀ hab₀.symm heq₀.symm (lt_of_le_of_ne (not_lt.mp hlt₀) hab₀.symm)
  let Q : ℕ → Prop := fun b ↦ ∃ a < b, seq a = seq b
  have hexQ : ∃ b, Q b := ⟨b₀, a₀, hlt₀, heq₀⟩
  obtain ⟨a, hab, heq⟩ := Nat.find_spec hexQ
  exact ⟨a, Nat.find hexQ, hab, heq, fun b' hb' a' ha' h ↦ Nat.find_min hexQ hb' ⟨a', ha', h⟩⟩

private lemma fin_ofNat_add {L : ℕ} [NeZero L] (a b : ℕ) :
    Fin.ofNat L a + Fin.ofNat L b = Fin.ofNat L (a + b) :=
  Fin.ext (by simp [Fin.val_add])

private lemma fin_ofNat_inj {L : ℕ} [NeZero L] {a b : ℕ} (ha : a < L) (hb : b < L)
    (h : Fin.ofNat L a = Fin.ofNat L b) : a = b := by
  have := congrArg Fin.val h
  simpa [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

private lemma fin_succ_val {n : ℕ} [NeZero n] (hn : 1 < n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [Fin.val_add, show (1 : Fin n).val = 1 from Nat.mod_eq_of_lt hn]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have := i.isLt; rw [show i.val + 1 = n by omega, Nat.mod_self]

private lemma shorter_cycle_of_chord {W : Type*} {H : Digraph W} {C : List W}
    (hC : H.IsDirectedCycle C) {i j : Fin C.length} (hij_ne : i ≠ j)
    (hnot : ¬ ((i.val + 1) % C.length = j.val ∨ (j.val + 1) % C.length = i.val))
    (hadj : H.Adj C[i.val] C[j.val]) :
    ∃ C' : List W, H.IsDirectedCycle C' ∧ C'.length < C.length ∧ ∀ x ∈ C', x ∈ C := by
  let L := C.length; let C' := C.rotate j.val; let k := (i.val + L - j.val) % L
  have hL : 0 < L := List.length_pos_iff.mpr hC.ne_nil
  have hkj : (k + j.val) % L = i.val := by
    dsimp [k]; rw [Nat.mod_add_mod, show i.val + L - j.val + j.val = i.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hk_pos : 0 < k := by
    by_contra hk0; rw [show k = 0 by omega, zero_add, Nat.mod_eq_of_lt j.isLt] at hkj
    exact hij_ne (Fin.ext hkj.symm)
  have hk_lt : k + 1 < L := by
    have hk_le : k < L := Nat.mod_lt _ hL; by_contra hkge; have hkeq : k + 1 = L := by omega
    exact hnot (.inl (by rw [← hkj, Nat.mod_add_mod, show k + j.val + 1 = (k + 1) + j.val by omega,
      hkeq, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]))
  let C₂ := C'.take (k + 1); have hC' := hC.rotate j.val
  have hlenC2 : C₂.length = k + 1 := List.length_take_of_le (by rw [List.length_rotate]; omega)
  refine ⟨C₂, ⟨List.ne_nil_iff_length_pos.mpr (by omega), hC'.nodup.sublist (List.take_sublist _ _),
    hC'.isChain.take (k + 1), ?_⟩, by omega,
    fun x hx ↦ List.mem_rotate.mp (List.mem_of_mem_take hx)⟩
  rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
  simp only [C₂, List.getElem_take, hlenC2, Nat.add_sub_cancel, C', List.getElem_rotate,
    zero_add, Nat.mod_eq_of_lt j.isLt]
  simpa only [L, hkj] using hadj

private lemma exists_symm_chord_of_fin (hL : D.IsLoopless)
    (hnocyc : ¬ ∃ c : List V, D.IsInducedAsymCycle c) {L : ℕ} [NeZero L] (hL3 : 3 ≤ L)
    (g : Fin L → V) (hinj : Function.Injective g)
    (hfwd : ∀ i : Fin L, D.asymPart.Adj (g i) (g (i + 1))) :
    ∃ i j : Fin L, i.val < j.val ∧ D.symmPart.Adj (g i) (g j) := by
  classical
  by_contra hnosym; push Not at hnosym
  have hnosym' : ∀ i j : Fin L, i ≠ j → ¬ D.symmPart.Adj (g i) (g j) := fun i j hne h ↦ by
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    exacts [hnosym i j hlt h, hne (Fin.ext heq), hnosym j i hgt h.symm]
  let Z : Set V := Set.range g
  have horZ : (D.induce Z).IsOriented := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hab hba
    by_cases hij : i = j
    · subst hij; exact hL.not_adj_self _ (induce_adj.mp hab)
    · exact hnosym' i j hij ⟨induce_adj.mp hab, induce_adj.mp hba⟩
  let C₁ : List Z := List.ofFn fun i : Fin L ↦ ⟨g i, ⟨i, rfl⟩⟩
  have hC₁ : (D.induce Z).IsDirectedCycle C₁ := by
    refine ⟨List.ne_nil_iff_length_pos.mpr (by simp [C₁]; omega),
      List.nodup_ofFn.mpr fun i j h ↦ hinj (Subtype.mk.inj h), ?_, ?_⟩
    · rw [List.isChain_iff_getElem]; intro i hi
      simp only [C₁, List.length_ofFn, List.getElem_ofFn, induce_adj] at hi ⊢
      have hi1 : (⟨i, by omega⟩ + 1 : Fin L) = ⟨i + 1, hi⟩ :=
        Fin.ext (by rw [fin_succ_val (by omega), ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)])
      exact hi1 ▸ (hfwd ⟨i, by omega⟩).1
    · rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      simp only [C₁, List.length_ofFn, List.getElem_ofFn]
      have hlast : (⟨L - 1, by omega⟩ + 1 : Fin L) = 0 := by
        ext; simp [fin_succ_val (n := L) (by omega)]; omega
      exact induce_adj.mpr (by simpa [hlast] using (hfwd ⟨L - 1, by omega⟩).1)
  let P : ℕ → Prop := fun n ↦ ∃ C : List Z, (D.induce Z).IsDirectedCycle C ∧ C.length = n
  have hex : ∃ n, P n := ⟨C₁.length, C₁, hC₁, rfl⟩
  obtain ⟨C, hC, hClen⟩ := Nat.find_spec hex
  have hmin : ∀ C' : List Z, (D.induce Z).IsDirectedCycle C' → C.length ≤ C'.length :=
    fun C' hC' ↦ hClen ▸ Nat.find_min' hex ⟨C', hC', rfl⟩
  have hCind : (D.induce Z).IsInducedDirectedCycle C := by
    refine ⟨hC, fun i j hadj ↦ ?_⟩; by_contra hnot
    have hij_ne : i ≠ j := fun h ↦ hadj.ne (congrArg (fun k : Fin C.length ↦ C[k.val]) h)
    rcases ((toSimpleGraphInclusive_adj _ _ _).mp hadj).2 with hij | hji
    · obtain ⟨C', hC', hlen', _⟩ := shorter_cycle_of_chord hC hij_ne hnot hij
      exact absurd (hmin C' hC') (by omega)
    · obtain ⟨C', hC', hlen', _⟩ := shorter_cycle_of_chord hC hij_ne.symm (by tauto) hji
      exact absurd (hmin C' hC') (by omega)
  have hCasym : (D.induce Z).IsInducedAsymCycle C := ⟨by rwa [asymPart_of_isOriented horZ], hCind⟩
  exact hnocyc ⟨C.map Subtype.val, hCasym.map_embedding (D.induceEmbedding Z)⟩

private lemma exists_min_symm_chord (hL : D.IsLoopless)
    (hnocyc : ¬ ∃ c : List V, D.IsInducedAsymCycle c) {L : ℕ} [NeZero L] (hL3 : 3 ≤ L)
    (g : Fin L → V) (hinj : Function.Injective g)
    (hfwd : ∀ i : Fin L, D.asymPart.Adj (g i) (g (i + 1))) :
    ∃ (s : ℕ) (i₀ : Fin L), 2 ≤ s ∧ s ≤ L - 2 ∧
      D.symmPart.Adj (g i₀) (g (i₀ + Fin.ofNat L s)) ∧
      ∀ d < s, 2 ≤ d → d ≤ L - 2 → ∀ i : Fin L,
        ¬ D.symmPart.Adj (g i) (g (i + Fin.ofNat L d)) := by
  classical
  obtain ⟨a, b, hab_lt, hab_sym⟩ := exists_symm_chord_of_fin hL hnocyc hL3 g hinj hfwd
  have hba2 : 2 ≤ b.val - a.val := by
    by_contra hlt; have hba1 : b.val = a.val + 1 := by omega
    have hb : b = a + 1 := Fin.ext (by
      rw [fin_succ_val (by omega), ite_eq_left_iff.mpr (fun h ↦ by omega), hba1])
    exact (hfwd a).2 (hb ▸ ((symmPart_adj _ _ _).mp hab_sym).2)
  have hbale : b.val - a.val ≤ L - 2 := by
    by_contra hgt; have ha0 : a.val = 0 := by have := b.isLt; omega
    have hbL : b.val = L - 1 := by have := b.isLt; omega
    have ha : a = b + 1 := Fin.ext (by
      rw [fin_succ_val (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega), ha0])
    exact (hfwd b).2 (ha ▸ ((symmPart_adj _ _ _).mp hab_sym).1)
  have hsum : a + Fin.ofNat L (b.val - a.val) = b := Fin.ext (by
    rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : b.val - a.val < L),
      Nat.add_sub_cancel' (le_of_lt hab_lt), Nat.mod_eq_of_lt b.isLt])
  let Q : ℕ → Prop := fun d ↦ 2 ≤ d ∧ d ≤ L - 2 ∧ ∃ i : Fin L,
    D.symmPart.Adj (g i) (g (i + Fin.ofNat L d))
  have hexQ : ∃ d, Q d := ⟨b.val - a.val, hba2, hbale, a, by rwa [hsum]⟩
  obtain ⟨hs2, hsle, i₀, hi₀⟩ := Nat.find_spec hexQ
  exact ⟨Nat.find hexQ, i₀, hs2, hsle, hi₀,
    fun d hds hd2 hdle i hsym ↦ Nat.find_min hexQ hds ⟨hd2, hdle, i, hsym⟩⟩

private lemma no_mixed_circuit_of_forward (hlsc : D.IsLocallySemicomplete) (hL : D.IsLoopless)
    (hnocyc : ¬ ∃ c : List V, D.IsInducedAsymCycle c) (hfree : D.IsForbiddenSemicompleteFree)
    (m : ℕ) (z w : Fin (m + 3) → V) (hinj : Function.Injective z)
    (hstep : ∀ i : Fin (m + 3), MixedCircuitStep D (z i) (z (i + 1)) (w i))
    (hfwd : ∀ i : Fin (m + 3), D.asymPart.Adj (z i) (z (i + 1))) : False := by
  have hviol_at : ∀ i : Fin (m + 3),
      D.IsViolatingTriple (w i) (z i) (z (i + 1)) ∧ D.symmPart.Adj (w i) (z i) := fun i ↦
    (hstep i).elim (fun h ↦ ((hfwd i).2 h.2.1.1).elim) fun h ↦ ⟨h.1, h.2.1⟩
  obtain ⟨s, i₀, hs2, hsle, hi₀, hsmin⟩ :=
    exists_min_symm_chord hL hnocyc (by omega : 3 ≤ m + 3) z hinj hfwd
  let i_sm1 : Fin (m + 3) := i₀ + Fin.ofNat (m + 3) (s - 1)
  let i_s : Fin (m + 3) := i₀ + Fin.ofNat (m + 3) s
  have hsm1_succ : i_sm1 + 1 = i_s := by
    change i₀ + Fin.ofNat (m + 3) (s - 1) + Fin.ofNat (m + 3) 1 = i₀ + Fin.ofNat (m + 3) s
    rw [add_assoc, fin_ofNat_add, show s - 1 + 1 = s by omega]
  have hsm1_fwd : D.asymPart.Adj (z i_sm1) (z i_s) := hsm1_succ ▸ hfwd i_sm1
  have hz0_zsm1 : D.asymPart.Adj (z i₀) (z i_sm1) := by
    by_cases hs2' : s = 2
    · exact (Fin.ext (by simp [i_sm1, hs2', Fin.val_add]) : i_sm1 = i₀ + 1) ▸ hfwd i₀
    · have hs3 : 3 ≤ s := by omega
      have hne0 : z i₀ ≠ z i_sm1 := fun h ↦ by
        have := fin_ofNat_inj (by omega : s - 1 < m + 3) (by omega : 0 < m + 3)
          (by simpa [i_sm1] using hinj h.symm)
        omega
      have hadj := hlsc.adj_of_mem_inNeighbor hne0 hi₀.1 hsm1_fwd.1
      have hnsym := hsmin (s - 1) (by omega) (by omega) (by omega) i₀
      by_cases hrev : D.Adj (z i_sm1) (z i₀)
      · have hrev_asym : D.asymPart.Adj (z i_sm1) (z i₀) := ⟨hrev, fun h ↦ hnsym ⟨h, hrev⟩⟩
        obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
        let z' : Fin (k + 3) → V := fun j ↦ z (i₀ + Fin.ofNat (m + 3) j.val)
        have hz'inj : Function.Injective z' := fun a' b' h ↦ Fin.ext (fin_ofNat_inj
          (by omega : a'.val < m + 3) (by omega : b'.val < m + 3) (add_left_cancel (hinj h)))
        have hz'fwd : ∀ j : Fin (k + 3), D.asymPart.Adj (z' j) (z' (j + 1)) := fun j ↦ by
          by_cases hj : j.val + 1 < k + 3
          · have hidx : i₀ + Fin.ofNat (m + 3) (j + 1).val = i₀ + Fin.ofNat (m + 3) j.val + 1 := by
              change _ = _ + Fin.ofNat (m + 3) 1
              rw [add_assoc, fin_ofNat_add, fin_succ_val (by omega),
                ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
            simpa only [z', hidx] using hfwd (i₀ + Fin.ofNat (m + 3) j.val)
          · have hj0 : j + 1 = 0 := Fin.ext (by
              rw [fin_succ_val (by omega), ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]; rfl)
            simpa [z', hj0, show j.val = k + 2 by omega, i_sm1] using hrev_asym
        obtain ⟨a', b', hlt, hab'sym⟩ :=
          exists_symm_chord_of_fin hL hnocyc (by omega : 3 ≤ k + 3) z' hz'inj hz'fwd
        have hdiff_ge : 2 ≤ b'.val - a'.val := by
          by_contra h1
          have hidx : i₀ + Fin.ofNat (m + 3) b'.val = i₀ + Fin.ofNat (m + 3) a'.val + 1 := by
            change _ = _ + Fin.ofNat (m + 3) 1
            rw [add_assoc, fin_ofNat_add, show b'.val = a'.val + 1 by omega]
          have h2 := ((symmPart_adj _ _ _).mp hab'sym).2
          dsimp only [z'] at h2; rw [hidx] at h2
          exact (hfwd (i₀ + Fin.ofNat (m + 3) a'.val)).2 h2
        have hdiff_lt : b'.val - a'.val < k + 3 := by
          by_contra hge
          exact hnsym (by simpa [z', show a'.val = 0 by omega,
            show b'.val = k + 2 by omega, i_sm1] using hab'sym)
        have hsum : i₀ + Fin.ofNat (m + 3) a'.val + Fin.ofNat (m + 3) (b'.val - a'.val) =
            i₀ + Fin.ofNat (m + 3) b'.val := by
          rw [add_assoc, fin_ofNat_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact (hsmin (b'.val - a'.val) hdiff_lt hdiff_ge (by omega) (i₀ + Fin.ofNat (m + 3) a'.val)
          (by dsimp only [z'] at hab'sym; rwa [hsum])).elim
      · exact ⟨hadj.resolve_right hrev, hrev⟩
  obtain ⟨hw_viol, hw_sym⟩ := hviol_at i_sm1
  have ⟨hwsm1_zsm1, hzsm1_wsm1⟩ := (symmPart_adj _ _ _).mp hw_sym
  have ⟨hz0_zs, _⟩ := (symmPart_adj _ _ _).mp hi₀
  have hzs_w : D.asymPart.Adj (z i_s) (w i_sm1) := by
    have hne : z i_s ≠ w i_sm1 := fun h ↦ hsm1_fwd.2 (h ▸ hwsm1_zsm1)
    have hn : ¬ D.Adj (w i_sm1) (z i_s) := hsm1_succ ▸ hw_viol.2.2.2.2
    exact ⟨(hlsc.adj_of_mem_outNeighbor hne (hsm1_succ ▸ hw_viol.2.2.1)
      hzsm1_wsm1).resolve_right hn, hn⟩
  have hz0_w_adj := hlsc.adj_of_mem_inNeighbor
    (fun h ↦ hzs_w.2 (show D.Adj (w i_sm1) (z i_s) from by rw [← h]; exact hz0_zs))
    hz0_zsm1.1 hwsm1_zsm1
  by_cases hz0w : D.Adj (z i₀) (w i_sm1)
  · exact not_four_forbidden_pattern hL hfree hw_sym.symm hi₀.symm
      hsm1_fwd hzs_w hz0_zsm1 (.inr hz0w)
  · exact not_four_forbidden_pattern hL hfree hi₀ hw_sym.symm hz0_zsm1
      hsm1_fwd ⟨hz0_w_adj.resolve_left hz0w, hz0w⟩ (.inl hzs_w.1)

private lemma no_mixed_circuit_two (hlsc : D.IsLocallySemicomplete) (hL : D.IsLoopless)
    (hfree : D.IsForbiddenSemicompleteFree) {z w : Fin 2 → V}
    (hstep : ∀ i : Fin 2, MixedCircuitStep D (z i) (z (i + 1)) (w i)) : False := by
  have run : ∀ {E : Digraph V}, E.IsLocallySemicomplete → E.IsLoopless →
      E.IsForbiddenSemicompleteFree →
      (∀ i : Fin 2, MixedCircuitStep E (z i) (z (i + 1)) (w i)) →
      E.asymPart.Adj (z 0) (z 1) → False := by
    intro E hElsc hEL hEfree hEstep h01'
    have h0 := (hEstep 0).elim (fun h ↦ (h01'.2 h.2.1.1).elim) id
    have h1 := (hEstep 1).elim id fun h ↦ (h01'.2 h.2.2.1).elim
    have hw0z0 := ((symmPart_adj _ _ _).mp h0.2.1).1
    have hz0w0 := ((symmPart_adj _ _ _).mp h0.2.1).2
    have hz1w1 := ((symmPart_adj _ _ _).mp h1.2.2).1
    have hw1z1 := ((symmPart_adj _ _ _).mp h1.2.2).2
    have hz1w0 : E.asymPart.Adj (z 1) (w 0) :=
      ⟨(hElsc.adj_of_mem_outNeighbor (fun h ↦ h01'.2 (by rw [h]; exact hw0z0))
        h01'.1 hz0w0).resolve_right h0.1.2.2.2.2, h0.1.2.2.2.2⟩
    have hw1z0 : E.asymPart.Adj (w 1) (z 0) :=
      ⟨(hElsc.adj_of_mem_inNeighbor
        (fun h ↦ h01'.2 (show E.Adj (z 1) (z 0) from by rw [← h]; exact hz1w1))
        hw1z1 h01'.1).resolve_right h1.1.2.2.2.2, h1.1.2.2.2.2⟩
    exact not_four_forbidden_pattern hEL hEfree h0.2.1.symm h1.2.2 h01' hz1w0 hw1z0
      (hElsc.adj_of_mem_inNeighbor (fun h ↦ h1.1.2.2.2.2 (h ▸ hz0w0)) hw0z0 hw1z0.1)
  rcases (hstep 0).elim (fun h ↦ Or.inr h.2.1) (fun h ↦ Or.inl h.2.2) with h01 | h10
  · exact run hlsc hL hfree hstep h01
  · exact run hlsc.reverse hL hfree.reverse
      (fun i ↦ mixedCircuitStep_reverse_iff.mpr (hstep i)) (by simpa [asymPart_reverse] using h10)

/-- Iterating a step relation producing `MixedCircuitStep D v v' w` inside a finite predicate
yields an injective closed mixed circuit of length `m + 2`. -/
theorem exists_mixed_circuit_of_step [Finite V] (P : V → Prop) (v₀ : V) (hv₀ : P v₀)
    (hstep : ∀ v : V, P v → ∃ v' w : V, P v' ∧ MixedCircuitStep D v v' w) :
    ∃ (m : ℕ) (z w : Fin (m + 2) → V), Function.Injective z ∧
      ∀ i : Fin (m + 2), MixedCircuitStep D (z i) (z (i + 1)) (w i) := by
  let T := {v : V // P v}
  let next : T → T :=
      fun x ↦ ⟨(hstep x.val x.property).choose, (hstep x.val x.property).choose_spec.choose_spec.1⟩
  let partner : T → V := fun x ↦ (hstep x.val x.property).choose_spec.choose
  have hnext_step : ∀ x : T, MixedCircuitStep D x.val (next x).val (partner x) :=
    fun x ↦ (hstep x.val x.property).choose_spec.choose_spec.2
  have hnext_ne : ∀ x : T, next x ≠ x := fun x h ↦ by
    have hs := hnext_step x; rw [congrArg Subtype.val h] at hs
    exact hs.elim (fun h1 ↦ D.isLoopless_asymPart x.val h1.2.1)
      fun h2 ↦ D.isLoopless_asymPart x.val h2.2.2
  obtain ⟨a, b, hab, heq, hbmin⟩ := exists_periodic_segment next ⟨v₀, hv₀⟩
  obtain ⟨m, hr⟩ : ∃ m, b - a = m + 2 := ⟨b - a - 2, by
    by_contra hne; have hba1 : b = a + 1 := by omega
    exact hnext_ne (next^[a] ⟨v₀, hv₀⟩)
      ((Function.iterate_succ_apply' next a ⟨v₀, hv₀⟩) ▸ (hba1 ▸ heq).symm)⟩
  let z : Fin (m + 2) → V := fun i ↦ (next^[a + i.val] ⟨v₀, hv₀⟩).val
  let w : Fin (m + 2) → V := fun i ↦ partner (next^[a + i.val] ⟨v₀, hv₀⟩)
  refine ⟨m, z, w, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · wlog hlt : i.val < j.val generalizing i j
    · exact if h : i = j then h else (this j i hij.symm (by omega)).symm
    exact (hbmin (a + j.val) (by omega) (a + i.val) (by omega) (Subtype.ext hij)).elim
  · have hseq : next^[a + (i + 1).val] ⟨v₀, hv₀⟩ = next (next^[a + i.val] ⟨v₀, hv₀⟩) := by
      by_cases hi : i.val + 1 < m + 2
      · rw [fin_succ_val (by omega), ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), ← add_assoc]
        exact Function.iterate_succ_apply' next _ _
      · have hi1 : i + 1 = 0 := Fin.ext (by
          rw [fin_succ_val (by omega), ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]; rfl)
        rw [hi1]; simp only [Fin.val_zero, add_zero, heq]
        rw [show b = (a + i.val) + 1 by omega]; exact Function.iterate_succ_apply' next _ _
    dsimp [z, w]; rw [hseq]; exact hnext_step (next^[a + i.val] ⟨v₀, hv₀⟩)

/-- A finite loopless locally semicomplete digraph with no induced asymmetric directed cycle and
no forbidden semicomplete subdigraph contains no closed mixed circuit. -/
theorem no_mixed_circuit (hlsc : D.IsLocallySemicomplete) (hL : D.IsLoopless)
    (hnocyc : ¬ ∃ c : List V, D.IsInducedAsymCycle c) (hfree : D.IsForbiddenSemicompleteFree) :
    ∀ m : ℕ, ∀ (z w : Fin (m + 2) → V), Function.Injective z →
      (∀ i : Fin (m + 2), MixedCircuitStep D (z i) (z (i + 1)) (w i)) → False := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro z w hinj hstep
    have hnocyc_rev : ¬ ∃ c : List V, D.reverse.IsInducedAsymCycle c := fun ⟨c, hc⟩ ↦
      hnocyc ⟨c.reverse, by simpa [reverse_reverse] using hc.reverse⟩
    cases m with
    | zero => exact no_mixed_circuit_two hlsc hL hfree hstep
    | succ m =>
      by_cases hfwd : ∀ i : Fin (m + 3), D.asymPart.Adj (z i) (z (i + 1))
      · exact no_mixed_circuit_of_forward hlsc hL hnocyc hfree m z w hinj hstep hfwd
      · by_cases hbwd : ∀ i : Fin (m + 3), D.asymPart.Adj (z (i + 1)) (z i)
        · exact no_mixed_circuit_of_forward hlsc.reverse hL hnocyc_rev hfree.reverse
            m z w hinj (fun i ↦ mixedCircuitStep_reverse_iff.mpr (hstep i))
            (fun i ↦ by simpa [asymPart_reverse] using hbwd i)
        · have hex_turn : ∃ k : Fin (m + 3),
              ¬ D.asymPart.Adj (z (k - 1)) (z k) ∧ D.asymPart.Adj (z k) (z (k + 1)) := by
            classical
            obtain ⟨a, ha⟩ := Classical.not_forall.mp hbwd
            obtain ⟨b, hb⟩ := Classical.not_forall.mp hfwd
            let P : ℕ → Prop := fun t ↦
              ¬ D.asymPart.Adj (z (a - Fin.ofNat (m + 3) t)) (z (a - Fin.ofNat (m + 3) t + 1))
            have hP0 : ¬ P 0 := not_not.mpr (by
              simpa using (hstep a).elim (fun h ↦ (ha h.2.1).elim) fun h ↦ h.2.2)
            have hexP : ∃ t, P t := ⟨(a - b).val, by
              have hab : a - Fin.ofNat (m + 3) (a - b).val = b := by
                have : Fin.ofNat (m + 3) (a - b).val = a - b := Fin.ext (by simp)
                rw [this, sub_sub_cancel]
              simpa [P, hab] using hb⟩
            obtain ⟨t', ht'⟩ : ∃ t', Nat.find hexP = t' + 1 :=
              Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hP0 (h0 ▸ Nat.find_spec hexP)
            refine ⟨a - Fin.ofNat (m + 3) t', ?_,
              not_not.mp (Nat.find_min hexP (by omega : t' < Nat.find hexP))⟩
            have hpred : a - Fin.ofNat (m + 3) t' - 1 = a - Fin.ofNat (m + 3) (t' + 1) := by
              change _ - Fin.ofNat (m + 3) 1 = _; rw [sub_sub, fin_ofNat_add]
            have hspec : P (Nat.find hexP) := Nat.find_spec hexP
            dsimp only [P] at hspec
            rw [ht', ← hpred, sub_add_cancel] at hspec
            exact hspec
          obtain ⟨k, hkm1, hk⟩ := hex_turn
          let z' : Fin (m + 3) → V := fun i ↦ z (i + k)
          let w' : Fin (m + 3) → V := fun i ↦ w (i + k)
          have hz'inj : Function.Injective z' := fun i j h ↦ add_right_cancel (hinj h)
          have hstep' : ∀ i : Fin (m + 3), MixedCircuitStep D (z' i) (z' (i + 1)) (w' i) :=
            fun i ↦ by simpa only [z', w', add_right_comm i 1 k] using hstep (i + k)
          let last : Fin (m + 3) := ⟨m + 2, by omega⟩
          have hlast_succ : last + 1 = 0 := by
            ext; simp [last, fin_succ_val (n := m + 3) (by omega)]
          have h01 : D.asymPart.Adj (z' 0) (z' 1) := by
            simpa only [z', zero_add, add_comm 1 k] using hk
          have h0last : D.asymPart.Adj (z' 0) (z' last) := by
            have hlast_eq : last + k = k - 1 := by
              rw [sub_eq_add_neg, add_comm k (-1 : Fin (m + 3))]
              congr 1; exact Fin.ext (by simp [last, Fin.val_neg])
            rcases hstep (k - 1) with h1 | h2
            · simpa only [z', zero_add, hlast_eq, sub_add_cancel] using h1.2.1
            · exact (hkm1 (by simpa [sub_add_cancel] using h2.2.2)).elim
          have hw0_viol :=
            (hstep' 0).elim (fun h ↦ (h01.2 h.2.1.1).elim) fun h ↦ And.intro h.1 h.2.1
          have hwlast_viol := (hlast_succ ▸ hstep' last).elim
            (fun h ↦ And.intro h.1 h.2.2) (fun h ↦ (h0last.2 h.2.2.1).elim)
          have ⟨hw0z1, hz0w0⟩ := (symmPart_adj _ _ _).mp hw0_viol.2
          have ⟨hzlast_w, hw_zlast⟩ := (symmPart_adj _ _ _).mp hwlast_viol.2
          have hz1_w0 : D.asymPart.Adj (z' 1) (w' 0) :=
            ⟨(hlsc.adj_of_mem_outNeighbor (fun h ↦ h01.2 (by rw [h]; exact hw0z1))
              h01.1 hz0w0).resolve_right hw0_viol.1.2.2.2.2, hw0_viol.1.2.2.2.2⟩
          have hwlast_z0 : D.asymPart.Adj (w' last) (z' 0) :=
            ⟨(hlsc.adj_of_mem_inNeighbor (fun h ↦ h0last.2 (by rw [← h]; exact hzlast_w))
              hw_zlast h0last.1).resolve_right hwlast_viol.1.2.2.2.2, hwlast_viol.1.2.2.2.2⟩
          have hw0_wlast_adj := hlsc.adj_of_mem_inNeighbor
            (fun h ↦ hwlast_viol.1.2.2.2.2 (by rw [← h]; exact hz0w0)) hw0z1 hwlast_z0.1
          have hz1_wlast_ne : z' 1 ≠ w' last := fun h ↦ hwlast_viol.1.2.2.2.2 (h ▸ h01.1)
          have h1last_ne : (1 : Fin (m + 3)) ≠ last := fun h ↦ by
            have := congrArg Fin.val h; simp [last] at this
          have hz1_zlast_adj := hlsc.adj_of_mem_outNeighbor (hz'inj.ne h1last_ne) h01.1 h0last.1
          have hwlast_z1 : D.asymPart.Adj (w' last) (z' 1) := by
            have hnsym : ¬ D.symmPart.Adj (z' 1) (w' last) := fun hsym ↦
              not_four_forbidden_pattern hL hfree hw0_viol.2.symm hsym h01 hz1_w0 hwlast_z0
                hw0_wlast_adj
            by_cases h1l : D.Adj (z' 1) (w' last)
            · exact (not_three_asym_cycle hL hfree h01
                ⟨h1l, fun hl1 ↦ hnsym ⟨h1l, hl1⟩⟩ hwlast_z0).elim
            · have hadj := hz1_zlast_adj.elim
                (fun h ↦ hlsc.adj_of_mem_inNeighbor hz1_wlast_ne h hw_zlast)
                (fun h ↦ hlsc.adj_of_mem_outNeighbor hz1_wlast_ne h hzlast_w)
              exact ⟨hadj.resolve_left h1l, h1l⟩
          have hz1_zlast_nsym : ¬ D.symmPart.Adj (z' 1) (z' last) := fun hsym ↦
            hwlast_z1.2 (hwlast_viol.1.1 hsym hwlast_viol.2 hz1_wlast_ne).1
          have cut_circuit :
              ∀ wlast' : V, MixedCircuitStep D (z' last) (z' 1) wlast' → False := by
            intro wlast' hwlast'
            let z'' : Fin (m + 2) → V := fun i ↦ z' i.succ
            let w'' : Fin (m + 2) → V := fun i ↦ if i.val < m + 1 then w' i.succ else wlast'
            refine ih m (by omega) z'' w'' (hz'inj.comp (Fin.succ_injective _)) fun i ↦ ?_
            dsimp only [z'', w'']; split_ifs with hi
            · have hi_succ : (i + 1).succ = i.succ + 1 := Fin.ext (by
                simp only [Fin.val_succ, fin_succ_val (by omega : 1 < m + 2),
                  fin_succ_val (by omega : 1 < m + 3)]
                split_ifs <;> omega)
              rw [hi_succ]; exact hstep' i.succ
            · have hisucc : i.succ = last := Fin.ext (by simp [last]; omega)
              have hi1 : i + 1 = 0 := by
                ext; simp [fin_succ_val (n := m + 2) (by omega)]; omega
              rw [hisucc, hi1]; exact hwlast'
          by_cases h1last : D.Adj (z' 1) (z' last)
          · exact cut_circuit (w' last) (.inl ⟨⟨hwlast_viol.1.1, h1last, hwlast_viol.2.1,
              hz1_wlast_ne, hwlast_z1.2⟩, ⟨h1last, fun hl1 ↦ hz1_zlast_nsym ⟨h1last, hl1⟩⟩,
              hwlast_viol.2⟩)
          · have hlast_z1 : D.asymPart.Adj (z' last) (z' 1) :=
              ⟨hz1_zlast_adj.resolve_left h1last, h1last⟩
            have hw0_z1_ne : w' 0 ≠ z' 1 := (hL.ne_of_adj hz1_w0.1).symm
            have hw0_zlast_ne : w' 0 ≠ z' last := fun h ↦ hw0_viol.1.2.2.2.2 (h ▸ hlast_z1.1)
            have hw0_zlast_adj := hlsc.adj_of_mem_outNeighbor hw0_zlast_ne hz0w0 h0last.1
            by_cases hsym : D.symmPart.Adj (w' 0) (z' last)
            · exact cut_circuit (w' 0) (.inr ⟨⟨hwlast_viol.1.1, hsym.1, hlast_z1.1,
                hw0_z1_ne, hz1_w0.2⟩, hsym, hlast_z1⟩)
            · by_cases hw0zlast : D.Adj (w' 0) (z' last)
              · exact not_three_asym_cycle hL hfree ⟨hw0zlast, fun h ↦ hsym ⟨hw0zlast, h⟩⟩
                  hlast_z1 hz1_w0
              · exact not_four_forbidden_pattern hL hfree hw0_viol.2.symm hwlast_viol.2
                  h0last ⟨hw0_zlast_adj.resolve_left hw0zlast, hw0zlast⟩ hwlast_z0 hw0_wlast_adj

end MixedCircuits

end Digraph
