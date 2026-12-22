module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.Polyomino
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Trails

/-!
# Eulerian Cycle Extraction, Planar Lattice Bond Duality, and Peierls Contours

Eulerian odd-parity cycle extraction on arbitrary simple graphs, planar bond duality on
`Combinatorics.Grid.gridGraphZ2`, $\mathbb{F}_2$ ray-winding coboundary parity, and Peierls contour
enumeration bounded by $L \cdot 4^{L - 1}$.

## Main declarations

- `SimpleGraph.IsEvenDegreeEdgeSet`, `SimpleGraph.exists_isCycle_of_isEvenDegreeEdgeSet`,
  `SimpleGraph.exists_cycle_decomposition_of_isEvenDegreeEdgeSet`,
  `SimpleGraph.exists_odd_inter_isCycle_of_isEvenDegreeEdgeSet`.
- `Combinatorics.Grid.gridGraphZ2IsoIntLatticeTwo`, `Combinatorics.Grid.isBipartite_gridGraphZ2`,
  `Combinatorics.Grid.planarDualEdgeEquiv`, `Combinatorics.Grid.planarDualConfigEquiv`,
  `Combinatorics.Grid.map_planarDualConfigEquiv_bernoulliHomMeasure`.
- `Combinatorics.Grid.dualRayPos`, `Combinatorics.Grid.dualBoundary`,
  `Combinatorics.Grid.oddWindingDualCycles`, `Combinatorics.Grid.ncard_oddWindingDualCycles_le`.

## References

* Noam Benson-Tilsen, Samuel Brock, Brandon Faunce, Monish Kumar, Noah Dokko Stein, et al.,
  *Total Difference Labeling of Regular Infinite Graphs*, arXiv:2107.11706 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped symmDiff

private lemma ncard_symmDiff_mod_two {α : Type*} {A B : Set α} (hA : A.Finite) (hB : B.Finite) :
    (A ∆ B).ncard % 2 = (A.ncard + B.ncard) % 2 := by
  have h1 := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (t := B)) hA
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (Set.inter_subset_left (t := A)) hB
  have hd1 : A \ (A ∩ B) = A \ B := by ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hd2 : B \ (B ∩ A) = B \ A := by ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
  rw [hd1] at h1; rw [hd2, Set.inter_comm B A] at h2
  rw [Set.symmDiff_def, Set.ncard_union_eq disjoint_sdiff_sdiff hA.sdiff hB.sdiff]; omega

namespace SimpleGraph

section EulerianCycleExtraction

/-- A subset $F \subseteq E(H)$ is a *finite even-degree (Eulerian) edge set* if $F \subseteq
E(H)$, $F$ is finite, and every vertex $v \in V$ is incident to an even number of edges in $F$. -/
def IsEvenDegreeEdgeSet {V : Type*} (H : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ H.edgeSet ∧ F.Finite ∧ ∀ v : V, Even {e ∈ F | v ∈ e}.ncard

/-- Definitional expansion of `IsEvenDegreeEdgeSet`. -/
theorem isEvenDegreeEdgeSet_def {V : Type*} (H : SimpleGraph V) (F : Set (Sym2 V)) :
    H.IsEvenDegreeEdgeSet F =
      (F ⊆ H.edgeSet ∧ F.Finite ∧ ∀ v : V, Even {e ∈ F | v ∈ e}.ncard) := rfl

/-- Characterization of a finite even-degree edge set `H.IsEvenDegreeEdgeSet F`. -/
@[simp, grind =] theorem isEvenDegreeEdgeSet_iff {V : Type*} {H : SimpleGraph V}
    {F : Set (Sym2 V)} :
    H.IsEvenDegreeEdgeSet F ↔ F ⊆ H.edgeSet ∧ F.Finite ∧ ∀ v : V, Even {e ∈ F | v ∈ e}.ncard :=
  Iff.rfl

/-- The empty edge set is trivially a finite even-degree edge set in any simple graph. -/
theorem isEvenDegreeEdgeSet_empty {V : Type*} (H : SimpleGraph V) :
    H.IsEvenDegreeEdgeSet ∅ := by simp

/-- The edge set of any simple cycle $c$ has cardinality equal to `c.length`. -/
theorem Walk.IsCycle.edgeSet_ncard {V : Type*} {H : SimpleGraph V} {u : V} {c : H.Walk u u}
    (hc : c.IsCycle) : c.edgeSet.ncard = c.length := by
  classical
  have hfin : c.edgeSet = (c.edges.toFinset : Set (Sym2 V)) := by ext e; simp [Walk.edgeSet]
  rw [hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]

/-- Every simple cycle $c$ in $H$ forms a finite even-degree edge set (`0` or `2` edges at each
vertex). -/
theorem Walk.IsCycle.isEvenDegreeEdgeSet {V : Type*} {H : SimpleGraph V} {u : V} {c : H.Walk u u}
    (hc : c.IsCycle) : H.IsEvenDegreeEdgeSet c.edgeSet := by
  classical
  refine ⟨c.edges_subset_edgeSet, c.edges.finite_toSet, fun v ↦ ?_⟩
  have hnodup : (c.edges.filter (fun e ↦ decide (v ∈ e))).Nodup := hc.edges_nodup.filter _
  have hset : {e ∈ c.edgeSet | v ∈ e} =
      ((c.edges.filter (fun e ↦ decide (v ∈ e))).toFinset : Set (Sym2 V)) := by
    ext e; simp [Walk.edgeSet]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup,
    ← List.countP_eq_length_filter]
  exact (hc.isTrail.even_countP_edges_iff v).mpr fun hne ↦ absurd rfl hne

/-- Finite even-degree edge sets in $H$ are closed under symmetric difference $\Delta$. -/
theorem IsEvenDegreeEdgeSet.symmDiff {V : Type*} {H : SimpleGraph V}
    {F₁ F₂ : Set (Sym2 V)} (h₁ : H.IsEvenDegreeEdgeSet F₁) (h₂ : H.IsEvenDegreeEdgeSet F₂) :
    H.IsEvenDegreeEdgeSet (F₁ ∆ F₂) := by
  refine ⟨Set.symmDiff_subset_union.trans (Set.union_subset h₁.1 h₂.1),
    h₁.2.1.symmDiff h₂.2.1, fun v ↦ ?_⟩
  have hdist : {e ∈ F₁ ∆ F₂ | v ∈ e} = {e ∈ F₁ | v ∈ e} ∆ {e ∈ F₂ | v ∈ e} := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_symmDiff]; tauto
  have hf₁ : {e ∈ F₁ | v ∈ e}.Finite := h₁.2.1.subset fun _ h ↦ h.1
  have hf₂ : {e ∈ F₂ | v ∈ e}.Finite := h₂.2.1.subset fun _ h ↦ h.1
  rw [hdist, Nat.even_iff, ncard_symmDiff_mod_two hf₁ hf₂]
  obtain ⟨k₁, hk₁⟩ := h₁.2.2 v; obtain ⟨k₂, hk₂⟩ := h₂.2.2 v; omega

/-- Removing an included even-degree edge set $C \subseteq F$ preserves `IsEvenDegreeEdgeSet`. -/
theorem IsEvenDegreeEdgeSet.sdiff_of_subset {V : Type*} {H : SimpleGraph V}
    {F C : Set (Sym2 V)} (hF : H.IsEvenDegreeEdgeSet F) (hC : H.IsEvenDegreeEdgeSet C)
    (hCF : C ⊆ F) : H.IsEvenDegreeEdgeSet (F \ C) := by
  have hsym : F ∆ C = F \ C := by
    ext e; simp only [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim id fun ⟨heC, heF⟩ ↦ (heF (hCF heC)).elim, Or.inl⟩
  rw [← hsym]; exact hF.symmDiff hC

/-- **Eulerian simple-cycle extraction**: every nonempty finite even-degree edge set $F \subseteq
E(H)$ contains the edge set of a simple cycle of length at least $3$. -/
theorem exists_isCycle_of_isEvenDegreeEdgeSet {V : Type*} {H : SimpleGraph V}
    {F : Set (Sym2 V)} (hF : H.IsEvenDegreeEdgeSet F) (hFne : F.Nonempty) :
    ∃ (u : V) (c : H.Walk u u), c.IsCycle ∧ 3 ≤ c.length ∧ c.edgeSet ⊆ F := by
  classical
  let H' : SimpleGraph V := fromEdgeSet F
  have hH'le : H' ≤ H := H.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hF.1)
  have hH'edge : H'.edgeSet = F := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left]
    exact Set.disjoint_left.mpr fun e heF hd ↦ H.not_isDiag_of_mem_edgeSet (hF.1 heF) hd
  obtain ⟨e₀, he₀F⟩ := hFne
  induction e₀ using Sym2.ind with | _ u₀ w₀ =>
  have hadj₀ : H'.Adj u₀ w₀ := by rw [← H'.mem_edgeSet, hH'edge]; exact he₀F
  let P : ℕ → Prop := fun k ↦ ∃ (a b : V) (p : H'.Walk a b), p.IsPath ∧ p.length = k
  have hP1 : P 1 :=
    ⟨u₀, w₀, hadj₀.toWalk, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj₀.ne]), rfl⟩
  have hPbdd : ∀ k, P k → k ≤ F.ncard := by
    rintro k ⟨a, b, p, hp, rfl⟩
    have hp_sub : (p.edges.toFinset : Set (Sym2 V)) ⊆ F := fun e he ↦ by
      rw [← hH'edge]; exact p.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [← Walk.length_edges p, ← List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
      ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hp_sub hF.2.1
  let k_max := Nat.findGreatest P F.ncard
  have hk_ge : 1 ≤ k_max := Nat.le_findGreatest (hPbdd 1 hP1) hP1
  obtain ⟨a, b, q, hq, hq_len⟩ : P k_max :=
    Nat.findGreatest_spec (n := F.ncard) (m := 1) (hPbdd 1 hP1) hP1
  cases q with
  | nil => rw [Walk.length_nil] at hq_len; omega
  | @cons _ w _ hadj_aw q_tail =>
    have ha_inc : s(a, w) ∈ {e ∈ F | a ∈ e} :=
      ⟨by rw [← hH'edge]; exact H'.mem_edgeSet.mpr hadj_aw, Sym2.mem_mk_left a w⟩
    have hfin_a : {e ∈ F | a ∈ e}.Finite := hF.2.1.subset fun _ h ↦ h.1
    have hcard_ge_two : 2 ≤ {e ∈ F | a ∈ e}.ncard := by
      obtain ⟨m, hm⟩ := hF.2.2 a
      have hpos := (Set.ncard_pos hfin_a).mpr ⟨s(a, w), ha_inc⟩; omega
    obtain ⟨e₁, ⟨he₁F, ha_e₁⟩, he₁_ne⟩ :=
      Set.exists_ne_of_one_lt_ncard (s := {e ∈ F | a ∈ e}) (by omega) s(a, w)
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp ha_e₁
    have hadj_ax : H'.Adj a x := by rw [← H'.mem_edgeSet, hH'edge]; exact he₁F
    have hx_mem : x ∈ (Walk.cons hadj_aw q_tail).support := by
      by_contra hx_not
      have hPlong : P (k_max + 1) :=
        ⟨x, b, Walk.cons hadj_ax.symm (Walk.cons hadj_aw q_tail), hq.cons hx_not,
          by rw [Walk.length_cons, hq_len]⟩
      have hle := Nat.le_findGreatest (hPbdd _ hPlong) hPlong
      change k_max + 1 ≤ k_max at hle; omega
    let q₀ := Walk.cons hadj_aw q_tail
    let c₀ : H'.Walk x x := Walk.cons hadj_ax.symm (q₀.takeUntil x hx_mem)
    have he₁_not_in : s(x, a) ∉ (q₀.takeUntil x hx_mem).edges := fun hmem ↦ by
      have hsub := Walk.edges_takeUntil_subset_edges q₀ hx_mem hmem
      simp only [q₀, Walk.edges_cons, List.mem_cons] at hsub
      rcases hsub with heq | htail
      · rw [Sym2.eq_swap] at heq; exact he₁_ne heq
      · exact ((Walk.cons_isPath_iff hadj_aw q_tail).mp hq).2
          (Walk.fst_mem_support_of_mem_edges q_tail (by simpa [Sym2.eq_swap] using htail))
    have hc_cyc : (c₀.mapLe hH'le).IsCycle :=
      ((Walk.cons_isCycle_iff _ _).mpr ⟨hq.takeUntil hx_mem, he₁_not_in⟩).mapLe hH'le
    refine ⟨x, c₀.mapLe hH'le, hc_cyc, hc_cyc.three_le_length, fun e he ↦ ?_⟩
    rw [← hH'edge]; exact c₀.edges_subset_edgeSet (by simpa [Walk.edgeSet] using he)

/-- **Eulerian cycle decomposition**: every finite even-degree edge set $F \subseteq E(H)$
decomposes into a finite list of pairwise edge-disjoint simple cycles whose edge sets partition
$F$. -/
theorem exists_cycle_decomposition_of_isEvenDegreeEdgeSet {V : Type*} {H : SimpleGraph V}
    {F : Set (Sym2 V)} (hF : H.IsEvenDegreeEdgeSet F) :
    ∃ cycles : List ((u : V) × {c : H.Walk u u // c.IsCycle}),
      (cycles.Pairwise fun a b ↦ Disjoint a.2.val.edgeSet b.2.val.edgeSet) ∧
      (⋃ x ∈ cycles, x.2.val.edgeSet) = F := by
  have hmain : ∀ n : ℕ, ∀ {F : Set (Sym2 V)}, H.IsEvenDegreeEdgeSet F → F.ncard = n →
      ∃ cycles : List ((u : V) × {c : H.Walk u u // c.IsCycle}),
        (cycles.Pairwise fun a b ↦ Disjoint a.2.val.edgeSet b.2.val.edgeSet) ∧
        (⋃ x ∈ cycles, x.2.val.edgeSet) = F := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro F hF hn
      rcases F.eq_empty_or_nonempty with rfl | hne
      · exact ⟨[], List.Pairwise.nil, by simp⟩
      · obtain ⟨u, c, hc, hlen, hcF⟩ := exists_isCycle_of_isEvenDegreeEdgeSet hF hne
        have hF' : H.IsEvenDegreeEdgeSet (F \ c.edgeSet) :=
          hF.sdiff_of_subset hc.isEvenDegreeEdgeSet hcF
        have hadd := Set.ncard_sdiff_add_ncard_of_subset hcF hF.2.1
        rw [hc.edgeSet_ncard, hn] at hadd
        obtain ⟨rest, hpair, hunion⟩ := ih (F \ c.edgeSet).ncard (by omega) hF' rfl
        refine ⟨⟨u, ⟨c, hc⟩⟩ :: rest, List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, hpair⟩, ?_⟩
        · have hy_sub : y.2.val.edgeSet ⊆ F \ c.edgeSet := by
            rw [← hunion]; exact fun e he ↦ Set.mem_iUnion₂.mpr ⟨y, hy, he⟩
          exact disjoint_sdiff_self_right.mono_right hy_sub
        · ext e; simp only [List.mem_cons, Set.mem_iUnion, exists_prop]
          refine ⟨fun ⟨x, hx, he⟩ ↦ hx.elim (fun h ↦ by subst h; exact hcF he) fun hxr ↦ ?_,
            fun heF ↦ ?_⟩
          · have he' : e ∈ ⋃ z ∈ rest, z.2.val.edgeSet := Set.mem_iUnion₂.mpr ⟨x, hxr, he⟩
            rw [hunion] at he'; exact he'.1
          · by_cases hec : e ∈ c.edgeSet
            · exact ⟨⟨u, ⟨c, hc⟩⟩, Or.inl rfl, hec⟩
            · have he' : e ∈ ⋃ z ∈ rest, z.2.val.edgeSet := by rw [hunion]; exact ⟨heF, hec⟩
              obtain ⟨x, hx, he_x⟩ := Set.mem_iUnion₂.mp he'
              exact ⟨x, Or.inr hx, he_x⟩
  exact hmain F.ncard hF rfl

/-- **Odd-parity simple-cycle extraction**: if $F \subseteq E(H)$ is a finite even-degree edge set
and $T$ is any set of edges such that $|F \cap T|$ is odd, then $F$ contains a simple cycle $c$ of
length at least $3$ such that $|E(c) \cap T|$ is odd. -/
theorem exists_odd_inter_isCycle_of_isEvenDegreeEdgeSet {V : Type*} {H : SimpleGraph V}
    {F : Set (Sym2 V)} (hF : H.IsEvenDegreeEdgeSet F) {T : Set (Sym2 V)}
    (hodd : Odd (F ∩ T).ncard) :
    ∃ (u : V) (c : H.Walk u u),
      c.IsCycle ∧ 3 ≤ c.length ∧ c.edgeSet ⊆ F ∧ Odd (c.edgeSet ∩ T).ncard := by
  obtain ⟨cycles, hpair, hunion⟩ := exists_cycle_decomposition_of_isEvenDegreeEdgeSet hF
  suffices ∃ x ∈ cycles, Odd (x.2.val.edgeSet ∩ T).ncard by
    obtain ⟨⟨u, ⟨c, hc⟩⟩, hmem, hcodd⟩ := this
    refine ⟨u, c, hc, hc.three_le_length, ?_, hcodd⟩
    rw [← hunion]; exact fun e he ↦ Set.mem_iUnion₂.mpr ⟨⟨u, ⟨c, hc⟩⟩, hmem, he⟩
  by_contra! hall
  suffices Even ((⋃ x ∈ cycles, x.2.val.edgeSet) ∩ T).ncard by
    rw [hunion] at this; exact Nat.not_even_iff_odd.mpr hodd this
  clear hunion hodd
  induction cycles with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hpair
    have hdisj : Disjoint (a.2.val.edgeSet ∩ T) ((⋃ x ∈ rest, x.2.val.edgeSet) ∩ T) :=
      Set.disjoint_left.mpr fun _ ⟨ha, _⟩ ⟨hr, _⟩ ↦
        let ⟨y, hy, hey⟩ := Set.mem_iUnion₂.mp hr; Set.disjoint_left.mp (hd y hy) ha hey
    have hfa : (a.2.val.edgeSet ∩ T).Finite := a.2.val.edges.finite_toSet.inter_of_left T
    have hfr : ((⋃ x ∈ rest, x.2.val.edgeSet) ∩ T).Finite :=
      (rest.finite_toSet.biUnion fun x _ ↦ x.2.val.edges.finite_toSet).inter_of_left T
    have hu : (⋃ x ∈ a :: rest, x.2.val.edgeSet) ∩ T =
        (a.2.val.edgeSet ∩ T) ∪ ((⋃ x ∈ rest, x.2.val.edgeSet) ∩ T) := by ext; simp [or_and_right]
    rw [hu, Set.ncard_union_eq hdisj hfa hfr]
    exact (hall a List.mem_cons_self).add
      (ih hp fun x hx ↦ hall x (List.mem_cons_of_mem a hx))

/-- In a bipartite simple graph $H$, every simple cycle has even length at least $4$. -/
theorem Walk.IsCycle.even_length_and_four_le_of_isBipartite {V : Type*} {H : SimpleGraph V}
    (hBip : H.IsBipartite) {u : V} {c : H.Walk u u} (hc : c.IsCycle) :
    Even c.length ∧ 4 ≤ c.length := by
  obtain ⟨col⟩ := hBip
  obtain ⟨k, hk⟩ := ((recolorOfEquiv H finTwoEquiv col).even_length_iff_congr c).mpr Iff.rfl
  have h3 := hc.three_le_length; exact ⟨⟨k, hk⟩, by omega⟩

/-- **Bipartite odd-parity simple-cycle extraction**: in a bipartite graph $H$, any finite
even-degree edge set $F \subseteq E(H)$ with $|F \cap T|$ odd contains a simple cycle of even
length $L \ge 4$ whose intersection with $T$ has odd cardinality. -/
theorem exists_odd_inter_isCycle_of_isEvenDegreeEdgeSet_of_isBipartite {V : Type*}
    {H : SimpleGraph V} (hBip : H.IsBipartite) {F : Set (Sym2 V)} (hF : H.IsEvenDegreeEdgeSet F)
    {T : Set (Sym2 V)} (hodd : Odd (F ∩ T).ncard) :
    ∃ (u : V) (c : H.Walk u u),
      c.IsCycle ∧ Even c.length ∧ 4 ≤ c.length ∧ c.edgeSet ⊆ F ∧ Odd (c.edgeSet ∩ T).ncard := by
  obtain ⟨u, c, hc, _, hcF, hcodd⟩ := exists_odd_inter_isCycle_of_isEvenDegreeEdgeSet hF hodd
  obtain ⟨heven, h4⟩ := hc.even_length_and_four_le_of_isBipartite hBip
  exact ⟨u, c, hc, heven, h4, hcF, hcodd⟩

end EulerianCycleExtraction
end SimpleGraph

namespace Combinatorics.Grid

open SimpleGraph ProbabilityTheory

section LatticeBridgeAndDuality

/-- Explicit graph isomorphism `gridGraphZ2 ≃g intLatticeGraph 2` sending $(x, y)$ to `![x, y]`. -/
def gridGraphZ2IsoIntLatticeTwo : gridGraphZ2 ≃g intLatticeGraph 2 where
  toFun u := ![u.1, u.2]
  invFun f := (f 0, f 1)
  left_inv u := by simp
  right_inv f := by ext i; fin_cases i <;> rfl
  map_rel_iff' := fun {u v} ↦ by
    rw [gridGraphZ2_adj, intLatticeGraph_adj, Fin.sum_univ_two]
    simp only [Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Int.natCast_natAbs (u.1 - v.1); have h2 := Int.natCast_natAbs (u.2 - v.2); omega

/-- Definitional expansion of `gridGraphZ2IsoIntLatticeTwo` on vertices. -/
@[simp, grind =] theorem gridGraphZ2IsoIntLatticeTwo_apply (u : ℤ × ℤ) :
    gridGraphZ2IsoIntLatticeTwo u = ![u.1, u.2] := rfl

/-- Inverse evaluation of `gridGraphZ2IsoIntLatticeTwo`, sending `f : Fin 2 → ℤ` to `(f 0,
f 1)`. -/
@[simp, grind =] theorem gridGraphZ2IsoIntLatticeTwo_symm_apply (f : Fin 2 → ℤ) :
    gridGraphZ2IsoIntLatticeTwo.symm f = (f 0, f 1) := rfl

/-- The planar square lattice graph `gridGraphZ2` is bipartite (partitioned by
$(x + y) \bmod 2$). -/
theorem isBipartite_gridGraphZ2 : gridGraphZ2.IsBipartite := by
  refine IsBipartiteWith.isBipartite (s := {u : ℤ × ℤ | (u.1 + u.2) % 2 = 0})
    (t := {u : ℤ × ℤ | (u.1 + u.2) % 2 = 1}) ⟨Set.disjoint_left.mpr fun u h0 h1 ↦ by
      simp only [Set.mem_ofPred_eq] at h0 h1; omega, fun {u v} hadj ↦ ?_⟩
  rw [gridGraphZ2_adj_iff] at hadj; simp only [Set.mem_ofPred_eq]; omega

/-- Horizontal grid edge $e_{\mathrm{h}}(x, y) = \{(x, y), (x + 1, y)\} \in E(\mathbb{Z}^2)$. -/
def horizGridEdge (x y : ℤ) : gridGraphZ2.edgeSet :=
  ⟨s((x, y), (x + 1, y)), gridGraphZ2.mem_edgeSet.mpr (gridGraphZ2_adj_add_one_fst x y)⟩

/-- Definitional value of `horizGridEdge`. -/
@[simp, grind =] theorem coe_horizGridEdge (x y : ℤ) :
    (horizGridEdge x y : Sym2 (ℤ × ℤ)) = s((x, y), (x + 1, y)) := rfl

/-- Vertical grid edge $e_{\mathrm{v}}(x, y) = \{(x, y), (x, y + 1)\} \in E(\mathbb{Z}^2)$. -/
def vertGridEdge (x y : ℤ) : gridGraphZ2.edgeSet :=
  ⟨s((x, y), (x, y + 1)), gridGraphZ2.mem_edgeSet.mpr (by rw [gridGraphZ2_adj]; omega)⟩

/-- Definitional value of `vertGridEdge`. -/
@[simp, grind =] theorem coe_vertGridEdge (x y : ℤ) :
    (vertGridEdge x y : Sym2 (ℤ × ℤ)) = s((x, y), (x, y + 1)) := rfl

/-- Horizontal grid edges are uniquely indexed by their basepoint `(x, y)`. -/
@[simp] theorem horizGridEdge_inj {x₁ y₁ x₂ y₂ : ℤ} :
    horizGridEdge x₁ y₁ = horizGridEdge x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simp only [Subtype.ext_iff, coe_horizGridEdge, Sym2.eq_iff, Prod.ext_iff]; omega

/-- Vertical grid edges are uniquely indexed by their basepoint `(x, y)`. -/
@[simp] theorem vertGridEdge_inj {x₁ y₁ x₂ y₂ : ℤ} :
    vertGridEdge x₁ y₁ = vertGridEdge x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simp only [Subtype.ext_iff, coe_vertGridEdge, Sym2.eq_iff, Prod.ext_iff]; omega

/-- No horizontal grid edge equals any vertical grid edge. -/
@[simp] theorem horizGridEdge_ne_vertGridEdge (x₁ y₁ x₂ y₂ : ℤ) :
    horizGridEdge x₁ y₁ ≠ vertGridEdge x₂ y₂ := fun h ↦ by
  have hs := congrArg Subtype.val h
  simp only [coe_horizGridEdge, coe_vertGridEdge, Sym2.eq_iff, Prod.ext_iff] at hs; omega

/-- Canonical equivalence decomposing `gridGraphZ2.edgeSet` into horizontal and vertical lattice
edges `(ℤ × ℤ) ⊕ (ℤ × ℤ)`. -/
noncomputable def gridEdgeSumEquiv : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ≃ gridGraphZ2.edgeSet where
  toFun | .inl (x, y) => horizGridEdge x y | .inr (x, y) => vertGridEdge x y
  invFun e := Sym2.lift ⟨fun (u v : ℤ × ℤ) ↦
    if decide (u.2 = v.2) then Sum.inl (min u.1 v.1, min u.2 v.2)
    else Sum.inr (min u.1 v.1, min u.2 v.2),
    fun u v ↦ by by_cases h : u.2 = v.2 <;> simp [h, Ne.symm, min_comm]⟩ e.val
  left_inv
    | .inl (x, y) => by simp [horizGridEdge]
    | .inr (x, y) => by simp [vertGridEdge]
  right_inv := fun ⟨e₀, he₀⟩ ↦ by
    induction e₀ using Sym2.ind with | _ u v =>
    apply Subtype.ext; dsimp only
    rw [gridGraphZ2.mem_edgeSet, gridGraphZ2_adj_iff] at he₀
    rcases he₀ with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
    · rw [show u = (v.1, v.2 + 1) from Prod.ext hx hy]; simp [vertGridEdge, Sym2.eq_swap]
    · rw [show v = (u.1, u.2 + 1) from Prod.ext hx.symm (by omega)]; simp [vertGridEdge]
    · rw [show u = (v.1 + 1, v.2) from Prod.ext hx hy]; simp [horizGridEdge, Sym2.eq_swap]
    · rw [show v = (u.1 + 1, u.2) from Prod.ext (by omega) hy.symm]; simp [horizGridEdge]

/-- Left injection of `gridEdgeSumEquiv` yields `horizGridEdge x y`. -/
@[simp] theorem gridEdgeSumEquiv_inl (x y : ℤ) :
    gridEdgeSumEquiv (.inl (x, y)) = horizGridEdge x y := rfl

/-- Right injection of `gridEdgeSumEquiv` yields `vertGridEdge x y`. -/
@[simp] theorem gridEdgeSumEquiv_inr (x y : ℤ) :
    gridEdgeSumEquiv (.inr (x, y)) = vertGridEdge x y := rfl

/-- Every edge of `gridGraphZ2` is uniquely either `horizGridEdge x y` or `vertGridEdge x y` for a
unique basepoint `(x, y) : ℤ × ℤ`. -/
theorem existsUnique_horizGridEdge_or_vertGridEdge (e : gridGraphZ2.edgeSet) :
    ((∃! p : ℤ × ℤ, e = horizGridEdge p.1 p.2) ∧ ¬∃ p : ℤ × ℤ, e = vertGridEdge p.1 p.2) ∨
      ((∃! p : ℤ × ℤ, e = vertGridEdge p.1 p.2) ∧ ¬∃ p : ℤ × ℤ, e = horizGridEdge p.1 p.2) := by
  obtain ⟨⟨x, y⟩ | ⟨x, y⟩, rfl⟩ := gridEdgeSumEquiv.surjective e
  · exact Or.inl ⟨⟨(x, y), rfl, fun ⟨x', y'⟩ h ↦ by
      obtain ⟨rfl, rfl⟩ := horizGridEdge_inj.mp h.symm; rfl⟩,
      fun ⟨⟨x', y'⟩, h⟩ ↦ horizGridEdge_ne_vertGridEdge x y x' y' h⟩
  · exact Or.inr ⟨⟨(x, y), rfl, fun ⟨x', y'⟩ h ↦ by
      obtain ⟨rfl, rfl⟩ := vertGridEdge_inj.mp h.symm; rfl⟩,
      fun ⟨⟨x', y'⟩, h⟩ ↦ horizGridEdge_ne_vertGridEdge x' y' x y h.symm⟩

/-- **Planar bond-duality edge bijection** $e \mapsto e^*$ on `gridGraphZ2.edgeSet`, sending
$e_{\mathrm{h}}(x, y) \mapsto e_{\mathrm{v}}(x, y - 1)$ and
$e_{\mathrm{v}}(x, y) \mapsto e_{\mathrm{h}}(x - 1, y)$. -/
noncomputable def planarDualEdgeEquiv : gridGraphZ2.edgeSet ≃ gridGraphZ2.edgeSet :=
  gridEdgeSumEquiv.symm.trans
    ((Equiv.mk
      (fun | .inl (x, y) => Sum.inr (x, y - 1) | .inr (x, y) => Sum.inl (x - 1, y))
      (fun | .inl (a, b) => Sum.inr (a + 1, b) | .inr (a, b) => Sum.inl (a, b + 1))
      (fun | .inl (_, _) | .inr (_, _) => by simp)
      (fun | .inl (_, _) | .inr (_, _) => by simp)).trans gridEdgeSumEquiv)

/-- Definitional characterization of `planarDualEdgeEquiv` via `gridEdgeSumEquiv`. -/
theorem planarDualEdgeEquiv_def (e : gridGraphZ2.edgeSet) :
    planarDualEdgeEquiv e =
      match gridEdgeSumEquiv.symm e with
      | .inl (x, y) => vertGridEdge x (y - 1)
      | .inr (x, y) => horizGridEdge (x - 1) y := by
  simp only [planarDualEdgeEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rcases gridEdgeSumEquiv.symm e with ⟨x, y⟩ | ⟨x, y⟩ <;> simp

/-- Action of `planarDualEdgeEquiv` on horizontal grid edges:
$e_{\mathrm{h}}(x, y)^* = e_{\mathrm{v}}(x, y - 1)$. -/
@[simp, grind =] theorem planarDualEdgeEquiv_horizGridEdge (x y : ℤ) :
    planarDualEdgeEquiv (horizGridEdge x y) = vertGridEdge x (y - 1) := by
  rw [planarDualEdgeEquiv_def, ← gridEdgeSumEquiv_inl, Equiv.symm_apply_apply]

/-- Action of `planarDualEdgeEquiv` on vertical grid edges:
$e_{\mathrm{v}}(x, y)^* = e_{\mathrm{h}}(x - 1, y)$. -/
@[simp, grind =] theorem planarDualEdgeEquiv_vertGridEdge (x y : ℤ) :
    planarDualEdgeEquiv (vertGridEdge x y) = horizGridEdge (x - 1) y := by
  rw [planarDualEdgeEquiv_def, ← gridEdgeSumEquiv_inr, Equiv.symm_apply_apply]

/-- Inverse action of `planarDualEdgeEquiv` on vertical dual edges. -/
@[simp, grind =] theorem planarDualEdgeEquiv_symm_vertGridEdge (a b : ℤ) :
    planarDualEdgeEquiv.symm (vertGridEdge a b) = horizGridEdge a (b + 1) :=
  planarDualEdgeEquiv.injective (by simp)

/-- Inverse action of `planarDualEdgeEquiv` on horizontal dual edges. -/
@[simp, grind =] theorem planarDualEdgeEquiv_symm_horizGridEdge (a b : ℤ) :
    planarDualEdgeEquiv.symm (horizGridEdge a b) = vertGridEdge (a + 1) b :=
  planarDualEdgeEquiv.injective (by simp)

/-- **Planar dual configuration measurable isomorphism** $\omega \mapsto \omega^*$ on
`gridGraphZ2.edgeSet → Bool`, defined by $\omega^*(e^*) = \neg \omega(e)$. -/
noncomputable def planarDualConfigEquiv :
    (gridGraphZ2.edgeSet → Bool) ≃ᵐ (gridGraphZ2.edgeSet → Bool) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) planarDualEdgeEquiv).trans
    ⟨⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩,
      measurable_flipConfig, measurable_flipConfig⟩

/-- Definitional evaluation of `planarDualConfigEquiv`. -/
@[simp, grind =] theorem planarDualConfigEquiv_apply
    (ω : gridGraphZ2.edgeSet → Bool) (e' : gridGraphZ2.edgeSet) :
    planarDualConfigEquiv ω e' = !ω (planarDualEdgeEquiv.symm e') := by
  simp [planarDualConfigEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Evaluating the dual configuration $\omega^*$ at the dual edge $e^*$ yields $\neg \omega(e)$. -/
@[grind =] theorem planarDualConfigEquiv_apply_planarDualEdgeEquiv
    (ω : gridGraphZ2.edgeSet → Bool) (e : gridGraphZ2.edgeSet) :
    planarDualConfigEquiv ω (planarDualEdgeEquiv e) = !ω e := by simp

/-- Inverse evaluation of `planarDualConfigEquiv` at primal edge $e$. -/
@[simp, grind =] theorem planarDualConfigEquiv_symm_apply
    (η : gridGraphZ2.edgeSet → Bool) (e : gridGraphZ2.edgeSet) :
    planarDualConfigEquiv.symm η e = !η (planarDualEdgeEquiv e) := by
  have h : planarDualConfigEquiv (planarDualConfigEquiv.symm η) (planarDualEdgeEquiv e) =
      η (planarDualEdgeEquiv e) :=
    congrFun (planarDualConfigEquiv.apply_symm_apply η) (planarDualEdgeEquiv e)
  rw [planarDualConfigEquiv_apply_planarDualEdgeEquiv] at h
  simpa using congrArg Bool.not h

/-- **Planar bond-duality pushforward identity**: pushing
`bernoulliHomMeasure gridGraphZ2.edgeSet p` forward by `planarDualConfigEquiv` yields
`bernoulliHomMeasure gridGraphZ2.edgeSet (1 - p)`. -/
theorem map_planarDualConfigEquiv_bernoulliHomMeasure (p : unitInterval) :
    (bernoulliHomMeasure gridGraphZ2.edgeSet p).map planarDualConfigEquiv =
      bernoulliHomMeasure gridGraphZ2.edgeSet (unitInterval.symm p) := by
  have hcomp : (planarDualConfigEquiv : (gridGraphZ2.edgeSet → Bool) → _) =
      flipConfig ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) planarDualEdgeEquiv := rfl
  rw [hcomp, ← MeasureTheory.Measure.map_map measurable_flipConfig
    (MeasurableEquiv.measurable _), bernoulliHomMeasure_def,
    map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ p) planarDualEdgeEquiv,
    ← bernoulliHomMeasure_def, map_flipConfig_bernoulliHomMeasure]

end LatticeBridgeAndDuality
section PeierlsContours

/-- Positive horizontal dual ray $R_0 = \{\{(k, -1), (k, 0)\} : k \in \mathbb{N}\}$. -/
def dualRayPos : Set (Sym2 (ℤ × ℤ)) := {e | ∃ k : ℕ, e = s(((k : ℤ), -1), ((k : ℤ), 0))}

/-- Definitional expansion of `dualRayPos`. -/
theorem dualRayPos_def : dualRayPos = {e | ∃ k : ℕ, e = s(((k : ℤ), -1), ((k : ℤ), 0))} := rfl

/-- Membership characterization of the positive horizontal dual ray `dualRayPos`. -/
@[simp, grind =] theorem mem_dualRayPos {e : Sym2 (ℤ × ℤ)} :
    e ∈ dualRayPos ↔ ∃ k : ℕ, e = s(((k : ℤ), -1), ((k : ℤ), 0)) := Iff.rfl

/-- Negative horizontal dual ray $R_- = \{\{(k, -1), (k, 0)\} : k \in \mathbb{Z},\, k \le -1\}$. -/
def dualRayNeg : Set (Sym2 (ℤ × ℤ)) := {e | ∃ k : ℤ, k ≤ -1 ∧ e = s((k, -1), (k, 0))}

/-- Definitional expansion of `dualRayNeg`. -/
theorem dualRayNeg_def : dualRayNeg = {e | ∃ k : ℤ, k ≤ -1 ∧ e = s((k, -1), (k, 0))} := rfl

/-- Membership characterization of the negative horizontal dual ray `dualRayNeg`. -/
@[simp, grind =] theorem mem_dualRayNeg {e : Sym2 (ℤ × ℤ)} :
    e ∈ dualRayNeg ↔ ∃ k : ℤ, k ≤ -1 ∧ e = s((k, -1), (k, 0)) := Iff.rfl

/-- Disjointness of the positive and negative horizontal dual rays $R_0$ and $R_-$. -/
theorem disjoint_dualRayPos_dualRayNeg : Disjoint dualRayPos dualRayNeg := by
  refine Set.disjoint_left.mpr fun e h1 h2 ↦ ?_
  obtain ⟨k, rfl⟩ := h1; obtain ⟨m, hm, heq⟩ := h2
  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [Prod.ext_iff] at h <;> omega

/-- Primal edge boundary $\partial_E S \subseteq E(\mathbb{Z}^2)$ of $S \subseteq \mathbb{Z}^2$. -/
def primalEdgeBoundary (S : Set (ℤ × ℤ)) : Set gridGraphZ2.edgeSet :=
  {e | ∃ u w : ℤ × ℤ, e.val = s(u, w) ∧ u ∈ S ∧ w ∉ S}

/-- Definitional expansion of `primalEdgeBoundary`. -/
theorem primalEdgeBoundary_def (S : Set (ℤ × ℤ)) :
    primalEdgeBoundary S = {e | ∃ u w : ℤ × ℤ, e.val = s(u, w) ∧ u ∈ S ∧ w ∉ S} := rfl

/-- Membership characterization of the primal edge boundary `primalEdgeBoundary S`. -/
@[simp, grind =] theorem mem_primalEdgeBoundary {S : Set (ℤ × ℤ)} {e : gridGraphZ2.edgeSet} :
    e ∈ primalEdgeBoundary S ↔ ∃ u w : ℤ × ℤ, e.val = s(u, w) ∧ u ∈ S ∧ w ∉ S := Iff.rfl

/-- Dual edge boundary $\partial^* S \subseteq E(\mathbb{Z}^2)$ of $S \subseteq \mathbb{Z}^2$. -/
noncomputable def dualBoundary (S : Set (ℤ × ℤ)) : Set (Sym2 (ℤ × ℤ)) :=
  Subtype.val '' (planarDualEdgeEquiv '' primalEdgeBoundary S)

/-- Definitional expansion of `dualBoundary`. -/
theorem dualBoundary_def (S : Set (ℤ × ℤ)) :
    dualBoundary S = Subtype.val '' (planarDualEdgeEquiv '' primalEdgeBoundary S) := rfl

/-- Membership characterization of the dual edge boundary `dualBoundary S`. -/
@[simp, grind =] theorem mem_dualBoundary {S : Set (ℤ × ℤ)} {e : Sym2 (ℤ × ℤ)} :
    e ∈ dualBoundary S ↔
      ∃ e₀ ∈ primalEdgeBoundary S, (planarDualEdgeEquiv e₀ : Sym2 (ℤ × ℤ)) = e := by
  simp only [dualBoundary_def, Set.mem_image, exists_exists_and_eq_and]

/-- The dual edge boundary of the empty vertex set is empty. -/
@[simp] theorem dualBoundary_empty : dualBoundary ∅ = ∅ := by
  simp [dualBoundary, primalEdgeBoundary]

private def dualPlaquetteWalk (z : ℤ × ℤ) :
    gridGraphZ2.Walk (z.1 - 1, z.2 - 1) (z.1 - 1, z.2 - 1) :=
  Walk.cons (v := (z.1, z.2 - 1)) (by rw [gridGraphZ2_adj]; omega)
    (Walk.cons (v := (z.1, z.2)) (by rw [gridGraphZ2_adj]; omega)
      (Walk.cons (v := (z.1 - 1, z.2)) (by rw [gridGraphZ2_adj]; omega)
        (Walk.cons (v := (z.1 - 1, z.2 - 1)) (by rw [gridGraphZ2_adj]; omega) Walk.nil)))

private lemma isCycle_dualPlaquetteWalk (z : ℤ × ℤ) : (dualPlaquetteWalk z).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [dualPlaquetteWalk], ?_⟩
  · simp only [dualPlaquetteWalk, Walk.edges_cons, Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true,
      Sym2.eq_iff, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; omega)
  · simp only [dualPlaquetteWalk, Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true, Prod.ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; omega)

private lemma edgeSet_dualPlaquetteWalk_eq_dualBoundary_singleton (z : ℤ × ℤ) :
    (dualPlaquetteWalk z).edgeSet = dualBoundary {z} := by
  ext d
  simp only [dualPlaquetteWalk, Walk.edgeSet, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
    List.not_mem_nil, or_false, Set.mem_ofPred_eq, mem_dualBoundary, mem_primalEdgeBoundary,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨vertGridEdge z.1 (z.2 - 1), ⟨z, (z.1, z.2 - 1),
        by rw [coe_vertGridEdge, Sym2.eq_swap]; simp, rfl, by simp [Prod.ext_iff]⟩, by simp⟩
    · exact ⟨horizGridEdge z.1 z.2, ⟨z, (z.1 + 1, z.2), rfl, rfl, by simp [Prod.ext_iff]⟩, by simp⟩
    · exact ⟨vertGridEdge z.1 z.2, ⟨z, (z.1, z.2 + 1), rfl, rfl, by simp [Prod.ext_iff]⟩,
        by rw [planarDualEdgeEquiv_vertGridEdge, coe_horizGridEdge, Sym2.eq_swap]; simp⟩
    · exact ⟨horizGridEdge (z.1 - 1) z.2, ⟨z, (z.1 - 1, z.2),
        by rw [coe_horizGridEdge, Sym2.eq_swap]; simp, rfl, by simp [Prod.ext_iff]⟩,
        by rw [planarDualEdgeEquiv_horizGridEdge, coe_vertGridEdge, Sym2.eq_swap]; simp⟩
  · rintro ⟨e₀, ⟨u, w, he₀, rfl, _⟩, rfl⟩
    obtain ⟨⟨x, y⟩ | ⟨x, y⟩, rfl⟩ := gridEdgeSumEquiv.surjective e₀
    · simp only [gridEdgeSumEquiv_inl, coe_horizGridEdge, Sym2.eq_iff] at he₀
      rcases he₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inl (by simp)), Or.inr (Or.inr (Or.inr (by simp [Sym2.eq_swap])))]
    · simp only [gridEdgeSumEquiv_inr, coe_vertGridEdge, Sym2.eq_iff] at he₀
      rcases he₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inr (Or.inl (by simp [Sym2.eq_swap]))), Or.inl (by simp)]

private lemma dualBoundary_symmDiff (S₁ S₂ : Set (ℤ × ℤ)) :
    dualBoundary (S₁ ∆ S₂) = dualBoundary S₁ ∆ dualBoundary S₂ := by
  have hprim : primalEdgeBoundary (S₁ ∆ S₂) = primalEdgeBoundary S₁ ∆ primalEdgeBoundary S₂ := by
    ext ⟨d, hd⟩; induction d using Sym2.ind with | _ a b =>
    have hmem : ∀ T : Set (ℤ × ℤ), (⟨s(a, b), hd⟩ : gridGraphZ2.edgeSet) ∈ primalEdgeBoundary T ↔
        (a ∈ T ∧ b ∉ T) ∨ (b ∈ T ∧ a ∉ T) := fun T ↦
      ⟨fun ⟨u, w, huw, hu, hw⟩ ↦ (Sym2.eq_iff.mp huw).elim
        (fun ⟨rfl, rfl⟩ ↦ Or.inl ⟨hu, hw⟩) (fun ⟨rfl, rfl⟩ ↦ Or.inr ⟨hu, hw⟩),
       fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ⟨a, b, rfl, ha, hb⟩)
        (fun ⟨hb, ha⟩ ↦ ⟨b, a, Sym2.eq_swap, hb, ha⟩)⟩
    rw [Set.mem_symmDiff, hmem, hmem, hmem, Set.mem_symmDiff, Set.mem_symmDiff]
    by_cases ha1 : a ∈ S₁ <;> by_cases ha2 : a ∈ S₂ <;>
      by_cases hb1 : b ∈ S₁ <;> by_cases hb2 : b ∈ S₂ <;> simp [ha1, ha2, hb1, hb2]
  simp only [dualBoundary, ← Set.image_comp, hprim]
  exact Set.image_symmDiff (Subtype.val_injective.comp planarDualEdgeEquiv.injective) _ _

private lemma vert_mem_dualRayPos_iff (x y : ℤ) :
    s((x, y - 1), (x, y)) ∈ dualRayPos ↔ 0 ≤ x ∧ y = 0 := by
  simp only [mem_dualRayPos, Sym2.eq_iff, Prod.ext_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨x.toNat,
    Or.inl ⟨⟨(Int.toNat_of_nonneg hx).symm, by omega⟩, ⟨(Int.toNat_of_nonneg hx).symm, hy⟩⟩⟩⟩
  rcases hk with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> omega

private lemma ncard_dualBoundary_singleton_inter_dualRayPos_mod_two (z : ℤ × ℤ) :
    (dualBoundary {z} ∩ dualRayPos).ncard % 2 = if z = (0, 0) then 1 else 0 := by
  classical
  rw [← edgeSet_dualPlaquetteWalk_eq_dualBoundary_singleton]
  have hh : ∀ a b c : ℤ, s((a, b), (c, b)) ∉ dualRayPos := fun a b c ⟨k, hk⟩ ↦ by
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Prod.ext_iff] at h1 h2 <;> omega
  let eR : Sym2 (ℤ × ℤ) := s((z.1, z.2 - 1), (z.1, z.2))
  let eL : Sym2 (ℤ × ℤ) := s((z.1 - 1, z.2), (z.1 - 1, z.2 - 1))
  have heR : eR ∈ dualRayPos ↔ 0 ≤ z.1 ∧ z.2 = 0 := vert_mem_dualRayPos_iff z.1 z.2
  have heL : eL ∈ dualRayPos ↔ 1 ≤ z.1 ∧ z.2 = 0 := by
    rw [show eL = s((z.1 - 1, z.2 - 1), (z.1 - 1, z.2)) from Sym2.eq_swap,
      vert_mem_dualRayPos_iff]; omega
  have hne : eR ≠ eL := by simp only [eR, eL, ne_eq, Sym2.eq_iff, Prod.ext_iff]; omega
  let F : Finset (Sym2 (ℤ × ℤ)) := ({eR, eL} : Finset (Sym2 (ℤ × ℤ))).filter (· ∈ dualRayPos)
  have hinter : (dualPlaquetteWalk z).edgeSet ∩ dualRayPos = (F : Set (Sym2 (ℤ × ℤ))) := by
    ext d; simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, dualPlaquetteWalk, Walk.edgeSet, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_inter_iff, Set.mem_ofPred_eq, eR, eL]
    refine ⟨fun ⟨hd, hr⟩ ↦ ⟨?_, hr⟩, fun ⟨hd, hr⟩ ↦ ⟨?_, hr⟩⟩
    · rcases hd with rfl | rfl | rfl | rfl
      exacts [(hh _ _ _ hr).elim, Or.inl rfl, (hh _ _ _ hr).elim, Or.inr rfl]
    · rcases hd with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))]
  rw [hinter, Set.ncard_coe_finset]
  simp only [F, Finset.filter_insert, Finset.filter_singleton]
  by_cases hR : eR ∈ dualRayPos <;> by_cases hL : eL ∈ dualRayPos <;> simp only [hR, hL, ↓reduceIte]
  · rw [Finset.card_pair hne]
    simp [show z ≠ (0, 0) from fun h ↦ by have := (heL.mp hL).1; rw [h] at this; omega]
  · have h1 := heR.mp hR; have h2 := mt heL.mpr hL; simp [Prod.ext_iff, (by omega : z.1 = 0), h1.2]
  · exfalso; have h1 := heL.mp hL; exact hR (heR.mpr ⟨by omega, h1.2⟩)
  · simp [show z ≠ (0, 0) from fun h ↦ hR (heR.mpr (by rw [h]; exact ⟨le_rfl, rfl⟩))]

/-- **Coboundary Eulerianity**: for every finite vertex subset $S \subseteq \mathbb{Z}^2$, the dual
boundary $\partial^* S$ is a finite even-degree edge set in `gridGraphZ2`. -/
theorem isEvenDegreeEdgeSet_dualBoundary {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    gridGraphZ2.IsEvenDegreeEdgeSet (dualBoundary S) := by
  classical
  have hfin : ∀ T : Finset (ℤ × ℤ),
      gridGraphZ2.IsEvenDegreeEdgeSet (dualBoundary (T : Set (ℤ × ℤ))) := by
    intro T; induction T using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.insert_eq,
        ← (Set.disjoint_singleton_left.mpr ha).symmDiff_eq_sup, dualBoundary_symmDiff]
      have hsingle : gridGraphZ2.IsEvenDegreeEdgeSet (dualBoundary {a}) := by
        rw [← edgeSet_dualPlaquetteWalk_eq_dualBoundary_singleton]
        exact (isCycle_dualPlaquetteWalk a).isEvenDegreeEdgeSet
      exact hsingle.symmDiff ih
  simpa [hS.coe_toFinset] using hfin hS.toFinset

/-- **$\mathbb{F}_2$ ray-winding parity**: for every finite subset $S \subseteq \mathbb{Z}^2$,
$|\partial^* S \cap R_0| \bmod 2 = 1$ if $(0, 0) \in S$ and $0$ if $(0, 0) \notin S$. -/
theorem ncard_dualBoundary_inter_dualRayPos_mod_two {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    (dualBoundary S ∩ dualRayPos).ncard % 2 = S.indicator (1 : (ℤ × ℤ) → ℕ) (0, 0) := by
  classical
  have hfin : ∀ T : Finset (ℤ × ℤ),
      (dualBoundary (T : Set (ℤ × ℤ)) ∩ dualRayPos).ncard % 2 =
        (T : Set (ℤ × ℤ)).indicator (1 : (ℤ × ℤ) → ℕ) (0, 0) := by
    intro T; induction T using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have hinter_sym : dualBoundary ((insert a s : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∩ dualRayPos =
          (dualBoundary {a} ∩ dualRayPos) ∆ (dualBoundary (s : Set (ℤ × ℤ)) ∩ dualRayPos) := by
        rw [Finset.coe_insert, Set.insert_eq,
          ← (Set.disjoint_singleton_left.mpr ha).symmDiff_eq_sup, dualBoundary_symmDiff,
          Set.inter_symmDiff_distrib_right]
      have hfin_a : (dualBoundary {a} ∩ dualRayPos).Finite :=
        (isEvenDegreeEdgeSet_dualBoundary (Set.finite_singleton a)).2.1.inter_of_left _
      have hfin_s : (dualBoundary (s : Set (ℤ × ℤ)) ∩ dualRayPos).Finite :=
        (isEvenDegreeEdgeSet_dualBoundary s.finite_toSet).2.1.inter_of_left _
      rw [hinter_sym, ncard_symmDiff_mod_two hfin_a hfin_s, Nat.add_mod,
        ncard_dualBoundary_singleton_inter_dualRayPos_mod_two a, ih]
      by_cases ha0 : a = (0, 0)
      · subst ha0; simp [ha]
      · by_cases h0s : ((0 : ℤ), (0 : ℤ)) ∈ s <;> simp [ha0, Ne.symm ha0, h0s]
  simpa [hS.coe_toFinset] using hfin hS.toFinset

/-- For any finite subset $S \subseteq \mathbb{Z}^2$, $|\partial^* S \cap R_0|$ is odd if and only
if $(0, 0) \in S$. -/
theorem odd_ncard_dualBoundary_inter_dualRayPos_iff {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    Odd (dualBoundary S ∩ dualRayPos).ncard ↔ ((0 : ℤ), (0 : ℤ)) ∈ S := by
  rw [Nat.odd_iff, ncard_dualBoundary_inter_dualRayPos_mod_two hS]
  by_cases h0 : ((0 : ℤ), (0 : ℤ)) ∈ S <;> simp [h0]

/-- **Combinatorial Peierls contour separation**: for every finite vertex set $S \subseteq
\mathbb{Z}^2$ containing the origin $(0, 0)$, the dual boundary $\partial^* S$ contains a simple
cycle $c$ of even length $L \ge 4$ crossing $R_0$ an odd number of times. -/
theorem exists_peierls_dual_cycle_of_finite_mem_origin {S : Set (ℤ × ℤ)} (hS : S.Finite)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ S) :
    ∃ (u : ℤ × ℤ) (c : gridGraphZ2.Walk u u),
      c.IsCycle ∧ Even c.length ∧ 4 ≤ c.length ∧
      c.edgeSet ⊆ dualBoundary S ∧ Odd (c.edgeSet ∩ dualRayPos).ncard :=
  exists_odd_inter_isCycle_of_isEvenDegreeEdgeSet_of_isBipartite isBipartite_gridGraphZ2
    (isEvenDegreeEdgeSet_dualBoundary hS)
    ((odd_ncard_dualBoundary_inter_dualRayPos_iff hS).mpr h0)

/-- Unoriented odd-winding dual simple cycles $\mathcal{C}_L^*$ of length $L \in \mathbb{N}$,
represented by their edge sets $E(c) \subseteq E(\mathbb{Z}^2)$ with $|E(c) \cap R_0|$ odd. -/
def oddWindingDualCycles (L : ℕ) : Set (Set (Sym2 (ℤ × ℤ))) :=
  {E | (∃ (u : ℤ × ℤ) (c : gridGraphZ2.Walk u u), c.IsCycle ∧ c.length = L ∧ c.edgeSet = E) ∧
    Odd (E ∩ dualRayPos).ncard}

/-- Definitional expansion of `oddWindingDualCycles`. -/
theorem oddWindingDualCycles_def (L : ℕ) :
    oddWindingDualCycles L =
      {E | (∃ (u : ℤ × ℤ) (c : gridGraphZ2.Walk u u), c.IsCycle ∧ c.length = L ∧ c.edgeSet = E) ∧
        Odd (E ∩ dualRayPos).ncard} := rfl

/-- Membership characterization of the odd-winding dual cycles `oddWindingDualCycles L`. -/
@[simp, grind =] theorem mem_oddWindingDualCycles {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))} :
    E ∈ oddWindingDualCycles L ↔
      (∃ (u : ℤ × ℤ) (c : gridGraphZ2.Walk u u), c.IsCycle ∧ c.length = L ∧ c.edgeSet = E) ∧
        Odd (E ∩ dualRayPos).ncard := Iff.rfl

/-- Every $E \in \mathcal{C}_L^*$ is a finite subset of `gridGraphZ2.edgeSet` of cardinality $L$. -/
theorem subset_and_ncard_of_mem_oddWindingDualCycles {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) :
    E ⊆ gridGraphZ2.edgeSet ∧ E.Finite ∧ E.ncard = L := by
  obtain ⟨⟨u, c, hc, rfl, rfl⟩, _⟩ := hE
  exact ⟨c.edges_subset_edgeSet, c.edges.finite_toSet, hc.edgeSet_ncard⟩

private lemma mem_dualRayPos_or_dualRayNeg_iff {u v : ℤ × ℤ} (hadj : gridGraphZ2.Adj u v) :
    s(u, v) ∈ dualRayPos ∪ dualRayNeg ↔ (decide (0 ≤ u.2) ≠ decide (0 ≤ v.2)) := by
  rw [gridGraphZ2_adj_iff] at hadj
  refine ⟨fun h ↦ ?_, fun hdec ↦ ?_⟩
  · rcases h with ⟨k, hk⟩ | ⟨k, _, hk⟩ <;>
    · rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have hray : ∀ x : ℤ, s((x, -1), (x, 0)) ∈ dualRayPos ∪ dualRayNeg := fun x ↦
      if hx0 : 0 ≤ x then Or.inl ⟨x.toNat, by simp [Int.toNat_of_nonneg hx0]⟩
      else Or.inr ⟨x, by omega, rfl⟩
    rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, _⟩
    · have hv2 : v.2 = -1 := by
        by_cases h1 : 0 ≤ u.2 <;> by_cases h2 : 0 ≤ v.2 <;> simp [h1, h2] at hdec <;> omega
      rw [show u = (v.1, 0) from Prod.ext hx (by omega),
        show v = (v.1, -1) from Prod.ext rfl hv2, Sym2.eq_swap]; exact hray v.1
    · have hu2 : u.2 = -1 := by
        by_cases h1 : 0 ≤ u.2 <;> by_cases h2 : 0 ≤ v.2 <;> simp [h1, h2] at hdec <;> omega
      rw [show u = (u.1, -1) from Prod.ext rfl hu2,
        show v = (u.1, 0) from Prod.ext hx.symm (by omega)]; exact hray u.1
    · simp [hy] at hdec

private lemma walk_countP_dualRayUnion_mod_two (pred : Sym2 (ℤ × ℤ) → Bool)
    (hpred : ∀ e, pred e = true ↔ e ∈ dualRayPos ∪ dualRayNeg) :
    ∀ {u v : ℤ × ℤ} (p : gridGraphZ2.Walk u v),
      (p.edges.countP pred) % 2 = if decide (0 ≤ u.2) = decide (0 ≤ v.2) then 0 else 1 := by
  intro u v p; induction p with
  | nil => simp
  | @cons u w v hadj p ih =>
    rw [Walk.edges_cons, List.countP_cons]
    have hstep := (hpred s(u, w)).trans (mem_dualRayPos_or_dualRayNeg_iff hadj)
    cases hp : pred s(u, w)
    · have heq : decide (0 ≤ u.2) = decide (0 ≤ w.2) := by
        by_contra hne; exact Bool.false_ne_true (hp ▸ hstep.mpr hne)
      cases h1 : decide (0 ≤ u.2) <;> cases h2 : decide (0 ≤ w.2) <;>
        cases h3 : decide (0 ≤ v.2) <;> simp_all
    · have h12 : decide (0 ≤ u.2) ≠ decide (0 ≤ w.2) := hstep.mp hp
      cases h1 : decide (0 ≤ u.2) <;> cases h2 : decide (0 ≤ w.2) <;>
        cases h3 : decide (0 ≤ v.2) <;> simp_all <;> omega

/-- **Horizontal cut parity**: every simple cycle $c$ in `gridGraphZ2` crosses the full horizontal
line $R_0 \cup R_-$ an even number of times. -/
theorem even_ncard_inter_dualRay_of_isCycle {u : ℤ × ℤ} {c : gridGraphZ2.Walk u u}
    (hc : c.IsCycle) :
    Even (c.edgeSet ∩ (dualRayPos ∪ dualRayNeg)).ncard := by
  classical
  let pred : Sym2 (ℤ × ℤ) → Bool := fun e ↦ decide (e ∈ dualRayPos ∪ dualRayNeg)
  have hnodup : (c.edges.filter pred).Nodup := hc.edges_nodup.filter _
  have hset : c.edgeSet ∩ (dualRayPos ∪ dualRayNeg) =
      ((c.edges.filter pred).toFinset : Set (Sym2 (ℤ × ℤ))) := by ext e; simp [Walk.edgeSet, pred]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup,
    ← List.countP_eq_length_filter, Nat.even_iff]
  simpa using walk_countP_dualRayUnion_mod_two pred (fun e ↦ by simp [pred]) c

/-- There are no odd-winding dual simple cycles of length $L < 4$. -/
theorem oddWindingDualCycles_eq_empty_of_lt_four {L : ℕ} (hL : L < 4) :
    oddWindingDualCycles L = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun E ⟨⟨_, _, hc, hlen, _⟩, _⟩ ↦ ?_
  have h4 := (hc.even_length_and_four_le_of_isBipartite isBipartite_gridGraphZ2).2; omega

/-- There are no odd-winding dual simple cycles of odd length $L$. -/
theorem oddWindingDualCycles_eq_empty_of_odd {L : ℕ} (hL : Odd L) : oddWindingDualCycles L = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨⟨_, _, hc, hlen, _⟩, _⟩ ↦ Nat.not_even_iff_odd.mpr
    (hlen ▸ hL) (hc.even_length_and_four_le_of_isBipartite isBipartite_gridGraphZ2).1

/-- Every odd-winding dual simple cycle $E \in \mathcal{C}_L^*$ also intersects the negative
horizontal dual ray $R_-$ in an odd (hence nonempty) set of edges. -/
theorem nonempty_inter_dualRayNeg_of_mem_oddWindingDualCycles {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) :
    (E ∩ dualRayNeg).Nonempty := by
  obtain ⟨⟨u, c, hc, _, rfl⟩, hoddPos⟩ := hE
  have hevenAll := even_ncard_inter_dualRay_of_isCycle hc
  have hdisj : Disjoint (c.edgeSet ∩ dualRayPos) (c.edgeSet ∩ dualRayNeg) :=
    disjoint_dualRayPos_dualRayNeg.mono Set.inter_subset_right Set.inter_subset_right
  have hfin : c.edgeSet.Finite := c.edges.finite_toSet
  rw [Set.inter_union_distrib_left,
    Set.ncard_union_eq hdisj (hfin.inter_of_left _) (hfin.inter_of_left _)] at hevenAll
  by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  rw [hEmpty, Set.ncard_empty, add_zero] at hevenAll
  exact Nat.not_even_iff_odd.mpr hoddPos hevenAll

private lemma x_dist_le_length_walk {u v : ℤ × ℤ} (p : gridGraphZ2.Walk u v) :
    (u.1 - v.1).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v hadj p ih => rw [gridGraphZ2_adj] at hadj; rw [Walk.length_cons]; omega

private lemma walk_split_at_mem_edges {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ (a b : V) (p₁ : G.Walk u a) (hadj : G.Adj a b) (p₂ : G.Walk b v),
      s(a, b) = e ∧ p = p₁.append (Walk.cons hadj p₂) := by
  induction p with
  | nil => simp at he
  | @cons x y z hxy tail ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact ⟨x, y, .nil, hxy, tail, rfl, rfl⟩
    · obtain ⟨a, b, p₁, hadj, p₂, hab, rfl⟩ := ih hmem
      exact ⟨a, b, Walk.cons hxy p₁, hadj, p₂, hab, rfl⟩

private lemma loop_split_first_step {V : Type*} {G : SimpleGraph V}
    {u x y : V} {c : G.Walk u u} (hxy : s(x, y) ∈ c.edgeSet) :
    ∃ (hadj : G.Adj x y) (t : G.Walk y x),
      t.length + 1 = c.length ∧ (Walk.cons hadj t).edgeSet = c.edgeSet := by
  obtain ⟨a, b, p₁, hadj, p₂, hab, rfl⟩ := walk_split_at_mem_edges c hxy
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨hadj, p₂.append p₁, by simp [Walk.length_append, Walk.length_cons]; omega, ?_⟩
    ext e; simp [Walk.edgeSet, or_comm, or_left_comm]
  · refine ⟨hadj.symm, (p₂.append p₁).reverse,
      by simp [Walk.length_append, Walk.length_cons]; omega, ?_⟩
    ext e; simp [Walk.edgeSet, Sym2.eq_swap, or_left_comm]

private lemma two_mul_add_four_le_length_of_two_ray_edges {u : ℤ × ℤ} {c : gridGraphZ2.Walk u u}
    {k : ℕ} {m : ℤ} (hm : m ≤ -1)
    (hk_mem : s(((k : ℤ), -1), ((k : ℤ), 0)) ∈ c.edgeSet)
    (hm_mem : s((m, -1), (m, 0)) ∈ c.edgeSet) :
    2 * k + 4 ≤ c.length := by
  obtain ⟨hadj_pos, t, hlen, hedge⟩ := loop_split_first_step hk_mem
  have hm_t : s((m, -1), (m, 0)) ∈ t.edges := by
    have hm_c : s((m, -1), (m, 0)) ∈ (Walk.cons hadj_pos t).edgeSet := by rwa [hedge]
    simp only [Walk.edgeSet, Walk.edges_cons, List.mem_cons, Set.mem_ofPred_eq] at hm_c
    refine hm_c.elim (fun heq ↦ ?_) id
    exfalso; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      simp only [Prod.ext_iff] at h1 <;> omega
  obtain ⟨a, b, p₁, _, p₂, hab, rfl⟩ := walk_split_at_mem_edges t hm_t
  have hab_x : a.1 = m ∧ b.1 = m := by
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have hd1 := x_dist_le_length_walk p₁; have hd2 := x_dist_le_length_walk p₂
  rw [hab_x.1] at hd1; rw [hab_x.2] at hd2
  rw [Walk.length_append, Walk.length_cons] at hlen; omega

/-- Every odd-winding dual cycle $E \in \mathcal{C}_L^*$ crosses $R_0$ at some coordinate
$k \in \mathbb{N}$ satisfying $2 k + 4 \le L$. -/
theorem exists_rayPos_index_le_of_mem_oddWindingDualCycles {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) :
    ∃ k : ℕ, 2 * k + 4 ≤ L ∧ s(((k : ℤ), -1), ((k : ℤ), 0)) ∈ E ∩ dualRayPos := by
  obtain ⟨e_neg, he_neg_E, m, hm, rfl⟩ := nonempty_inter_dualRayNeg_of_mem_oddWindingDualCycles hE
  obtain ⟨⟨u, c, _, rfl, rfl⟩, hoddPos⟩ := hE
  have hnePos : (c.edgeSet ∩ dualRayPos).Nonempty := by
    by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty] at hoddPos; simp at hoddPos
  obtain ⟨_, ⟨he_pos_E, k, rfl⟩⟩ := hnePos
  exact ⟨k, two_mul_add_four_le_length_of_two_ray_edges hm he_pos_E he_neg_E, he_pos_E, ⟨k, rfl⟩⟩

/-- Integer-coordinate formulation of the $R_0$-crossing bound: every $E \in \mathcal{C}_L^*$
contains $\{(k, -1), (k, 0)\} \in R_0$ with $0 \le k \le \lfloor (L - 4) / 2 \rfloor$. -/
theorem exists_int_rayPos_index_le_of_mem_oddWindingDualCycles {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ ((L : ℤ) - 4) / 2 ∧ s((k, -1), (k, 0)) ∈ E ∩ dualRayPos := by
  obtain ⟨k, hkL, hmem⟩ := exists_rayPos_index_le_of_mem_oddWindingDualCycles hE
  exact ⟨(k : ℤ), Int.natCast_nonneg k, by omega, hmem⟩

private def candidateWalkEdgeSets (L : ℕ) : Finset (Finset (Sym2 (ℤ × ℤ))) :=
  (Finset.range L).biUnion fun k : ℕ ↦
    (gridGraphZ2.finsetRootedWalkLength (L - 1) ((k : ℤ), 0)).image fun p ↦
      insert s(((k : ℤ), -1), ((k : ℤ), 0)) p.2.edges.toFinset

private lemma subset_candidateWalkEdgeSets (L : ℕ) :
    oddWindingDualCycles L ⊆
      ((candidateWalkEdgeSets L).image (fun s : Finset (Sym2 (ℤ × ℤ)) ↦ (s : Set (Sym2 (ℤ × ℤ)))) :
        Finset (Set (Sym2 (ℤ × ℤ)))) := by
  intro E hE
  obtain ⟨k, hk2L, hk_mem, _⟩ := exists_rayPos_index_le_of_mem_oddWindingDualCycles hE
  obtain ⟨⟨u, c, _, rfl, rfl⟩, _⟩ := hE
  obtain ⟨hadj_pos, t, hlen, hedge⟩ := loop_split_first_step hk_mem
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨insert s(((k : ℤ), -1), ((k : ℤ), 0)) t.edges.toFinset, ?_, ?_⟩
  · rw [candidateWalkEdgeSets, Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr
      ⟨⟨((k : ℤ), -1), t⟩, mem_finsetRootedWalkLength.mpr (by dsimp only; omega), rfl⟩⟩
  · ext e; rw [← hedge]; simp [Walk.edgeSet]

/-- For every $L \in \mathbb{N}$, the set $\mathcal{C}_L^*$ of odd-winding dual simple cycles of
length $L$ is finite. -/
theorem finite_oddWindingDualCycles (L : ℕ) : (oddWindingDualCycles L).Finite :=
  (Finset.finite_toSet _).subset (subset_candidateWalkEdgeSets L)

/-- **Peierls odd-winding dual cycle bound**: for every $L \in \mathbb{N}$ (and in particular for
every integer $L \ge 4$), $|\mathcal{C}_L^*| \le L \cdot 4^{L - 1}$. -/
theorem ncard_oddWindingDualCycles_le (L : ℕ) :
    (oddWindingDualCycles L).ncard ≤ L * 4 ^ (L - 1) := by
  have hdeg : ∀ v : ℤ × ℤ, (gridGraphZ2.neighborFinset v).card ≤ 4 := fun _ ↦ by simp
  calc (oddWindingDualCycles L).ncard
    _ ≤ ((candidateWalkEdgeSets L).image
          fun s : Finset (Sym2 (ℤ × ℤ)) ↦ (s : Set (Sym2 (ℤ × ℤ)))).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (subset_candidateWalkEdgeSets L) (Finset.finite_toSet _)
    _ ≤ (candidateWalkEdgeSets L).card := Finset.card_image_le
    _ ≤ ∑ k ∈ Finset.range L, 4 ^ (L - 1) := Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun k _ ↦ Finset.card_image_le.trans
          (card_finsetRootedWalkLength_le gridGraphZ2 hdeg (L - 1) ((k : ℤ), 0)))
    _ = L * 4 ^ (L - 1) := by simp

/-- Rational-free exact-power Peierls bound $4 |\mathcal{C}_L^*| \le L \cdot 4^L$ for $L \ge 4$. -/
theorem four_mul_ncard_oddWindingDualCycles_le {L : ℕ} (hL : 4 ≤ L) :
    4 * (oddWindingDualCycles L).ncard ≤ L * 4 ^ L := by
  refine (Nat.mul_le_mul_left 4 (ncard_oddWindingDualCycles_le L)).trans_eq ?_
  rw [show 4 * (L * 4 ^ (L - 1)) = L * (4 ^ (L - 1) * 4) by ring, ← pow_succ,
    show L - 1 + 1 = L by omega]

end PeierlsContours
section NonVacuityWitnesses

/-- Positive non-vacuity witness: the dual boundary $\partial^* \{(0, 0)\}$ of the origin singleton
belongs to `oddWindingDualCycles 4`, showing `(oddWindingDualCycles 4).Nonempty`. -/
theorem dualBoundary_singleton_origin_mem_oddWindingDualCycles_four :
    dualBoundary {(0, 0)} ∈ oddWindingDualCycles 4 :=
  ⟨⟨((0 : ℤ) - 1, (0 : ℤ) - 1), dualPlaquetteWalk (0, 0), isCycle_dualPlaquetteWalk (0, 0),
    rfl, edgeSet_dualPlaquetteWalk_eq_dualBoundary_singleton (0, 0)⟩,
    (odd_ncard_dualBoundary_inter_dualRayPos_iff (Set.finite_singleton _)).mpr rfl⟩

/-- `oddWindingDualCycles 4` is nonempty. -/
theorem nonempty_oddWindingDualCycles_four : (oddWindingDualCycles 4).Nonempty :=
  ⟨dualBoundary {(0, 0)}, dualBoundary_singleton_origin_mem_oddWindingDualCycles_four⟩

/-- Negative sharpness witness: $\partial^* \{(1, 0)\}$ intersects $R_0$ in an even number of edges
(hence $\partial^* \{(1, 0)\} \notin \mathcal{C}_4^*$). -/
theorem even_ncard_dualBoundary_singleton_one_zero_inter_dualRayPos :
    Even (dualBoundary {(1, 0)} ∩ dualRayPos).ncard ∧
      dualBoundary {(1, 0)} ∉ oddWindingDualCycles 4 := by
  have heven : Even (dualBoundary {(1, 0)} ∩ dualRayPos).ncard := by
    rw [Nat.even_iff, ncard_dualBoundary_inter_dualRayPos_mod_two (Set.finite_singleton _),
      Set.indicator_of_notMem (by simp)]
  exact ⟨heven, fun hmem ↦ Nat.not_even_iff_odd.mpr hmem.2 heven⟩

end NonVacuityWitnesses
end Combinatorics.Grid
