/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.Branches
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# A choice of rungs forming a line graph is symmetric

For each edge `uv` of `J`, a choice of rungs picks a `uv`-rung `R u v`. This file shows that if the
choice forms a line graph, then `R v u` is the reverse of `R u v`. The two rungs come from branches
of `H` with the same ends, so they have the same vertices and the same path.

## Main results

* `rung_reverse_of_formsLineGraph`: the rungs are symmetric

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a bipartite graph, an edge adjacent in the line graph to two distinct edges incident to `u₀`
is itself incident to `u₀`. -/
private theorem mem_edge_of_lineGraph_adj_two_incident {W : Type*} {H : SimpleGraph W}
    (hbip : H.IsBipartite) {u₀ : W} {e₁ e₂ ez : H.edgeSet}
    (hne : e₁.1 ≠ e₂.1) (hu₁ : u₀ ∈ e₁.1) (hu₂ : u₀ ∈ e₂.1)
    (hadj₁ : H.lineGraph.Adj ez e₁) (hadj₂ : H.lineGraph.Adj ez e₂) :
    u₀ ∈ ez.1 := by
  obtain ⟨-, α₁, hα₁1, hα₁2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj₁
  obtain ⟨-, α₂, hα₂1, hα₂2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj₂
  by_contra hnot
  have hα₁ne : α₁ ≠ u₀ := by rintro rfl; exact hnot hα₁1
  have hα₂ne : α₂ ≠ u₀ := by rintro rfl; exact hnot hα₂1
  have heq₁ : e₁.1 = s(u₀, α₁) := eq_sym2_of_mem_mem (Ne.symm hα₁ne) hu₁ hα₁2
  have heq₂ : e₂.1 = s(u₀, α₂) := eq_sym2_of_mem_mem (Ne.symm hα₂ne) hu₂ hα₂2
  have hαne : α₁ ≠ α₂ := by rintro rfl; exact hne (heq₁.trans heq₂.symm)
  have hezeq : ez.1 = s(α₁, α₂) := eq_sym2_of_mem_mem hαne hα₁1 hα₂1
  have hA₁ : H.Adj u₀ α₁ := (SimpleGraph.mem_edgeSet _).mp (heq₁ ▸ e₁.2)
  have hA₂ : H.Adj u₀ α₂ := (SimpleGraph.mem_edgeSet _).mp (heq₂ ▸ e₂.2)
  have hA₁₂ : H.Adj α₁ α₂ := (SimpleGraph.mem_edgeSet _).mp (hezeq ▸ ez.2)
  exact no_triangle_of_bipartite hbip hA₁ hA₁₂ hA₂

omit [DecidableEq V] [Fintype V] in
/-- **The only vertex of `L(H)` lying in `N_u ∩ S_{uv}` is the `u`-end of the rung `R u v`.**

This is the mathematical core of the module; see the module doc-comment for the argument. -/
private theorem rung_end_unique [Finite V] {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H)
    (u v : U) (huv : J.Adj u v) (z : V)
    (hzK : z ∈ ⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b})
    (hzN : z ∈ N u) (hzS : z ∈ S u v) :
    ∀ s t : V, IsPathFrom G (R u v) s t → z = s := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  intro send tend hpend
  obtain ⟨φ, ι, E, hιInj, hRange, hEedge, hIncident, hEInj, hEnd⟩ :=
    exists_iso_rung_end_dictionary G J hJ S N hSN H R hForms
  have hsubBip := hForms.2.1
  obtain ⟨-, hbip⟩ := hsubBip
  -- two `J`-neighbours `w ≠ x` of `u`, both different from `v`
  have hdeg : 3 ≤ (J.neighborSet u).ncard :=
    three_le_degree_of_three_connected J hJ u
  obtain ⟨w, x, hw, hx, hwx⟩ := exists_two_mem (two_le_ncard_diff (a := v) hdeg)
  have huw : J.Adj u w := hw.1
  have hux : J.Adj u x := hx.1
  have hwv : w ≠ v := fun h => hw.2 (by rw [h]; rfl)
  have hxv : x ≠ v := fun h => hx.2 (by rw [h]; rfl)
  -- the `u`-ends of `R u w` and `R u x`
  obtain ⟨-, sw, tw, hpw, hSw, hNw, -⟩ := hForms.1 u w huw
  obtain ⟨-, sx, tx, hpx, hSx, hNx, -⟩ := hForms.1 u x hux
  have hswMem : sw ∈ R u w := List.mem_of_mem_head? hpw.2.1
  have hsxMem : sx ∈ R u x := List.mem_of_mem_head? hpx.2.1
  have hswN : sw ∈ N u := (hNw sw hswMem).mpr rfl
  have hsxN : sx ∈ N u := (hNx sx hsxMem).mpr rfl
  have hswS : sw ∈ S u w := hSw sw hswMem
  have hsxS : sx ∈ S u x := hSx sx hsxMem
  -- `z` is adjacent to both, by the sixth axiom of a strip system
  have hzw : G.Adj z sw :=
    stripSystemNuv_complete hSN huv huw (Ne.symm hwv) ⟨hzN, hzS⟩ ⟨hswN, hswS⟩
  have hzx : G.Adj z sx :=
    stripSystemNuv_complete hSN huv hux (Ne.symm hxv) ⟨hzN, hzS⟩ ⟨hsxN, hsxS⟩
  -- the three vertices lie in `K`
  have hswK : sw ∈ ⋃ (a : U) (b : U) (_ : J.Adj a b), {q : V | q ∈ R a b} := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨u, w, huw, hswMem⟩
  have hsxK : sx ∈ ⋃ (a : U) (b : U) (_ : J.Adj a b), {q : V | q ∈ R a b} := by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨u, x, hux, hsxMem⟩
  -- `φ` sends `E u w` to `sw` and `E u x` to `sx`
  have hEw : (↑(φ ⟨E u w, hEedge u w huw⟩) : V) = sw := hEnd u w huw _ sw tw hpw
  have hEx : (↑(φ ⟨E u x, hEedge u x hux⟩) : V) = sx := hEnd u x hux _ sx tx hpx
  -- the edge of `H` corresponding to `z`
  set ez : H.edgeSet := φ.symm ⟨z, hzK⟩ with hez
  have hφez : (↑(φ ez) : V) = z := by rw [hez, RelIso.apply_symm_apply]
  -- `ez` is adjacent in `L(H)` to `E u w` and to `E u x`
  have hAdjL : ∀ (c : U) (hc : J.Adj u c) (sc : V),
      (↑(φ ⟨E u c, hEedge u c hc⟩) : V) = sc → G.Adj z sc →
      H.lineGraph.Adj ez ⟨E u c, hEedge u c hc⟩ := by
    intro c hc sc hsc hadj
    refine φ.map_rel_iff.mp ?_
    rw [SimpleGraph.induce_adj, hφez, hsc]
    exact hadj
  have hEwx : E u w ≠ E u x := fun h => hwx (hEInj u w x huw hux h)
  have hιw : ι u ∈ E u w := ((hIncident u).symm ▸ ⟨w, huw, rfl⟩ : E u w ∈ incidentEdges H (ι u)).2
  have hιx : ι u ∈ E u x := ((hIncident u).symm ▸ ⟨x, hux, rfl⟩ : E u x ∈ incidentEdges H (ι u)).2
  -- therefore `ι u ∈ ez`: otherwise `ez` joins the far ends of `E u w` and `E u x`, a triangle
  have hιez : ι u ∈ (ez : Sym2 W) :=
    mem_edge_of_lineGraph_adj_two_incident hbip hEwx hιw hιx
      (hAdjL w huw sw hEw hzw) (hAdjL x hux sx hEx hzx)
  -- so `ez` is one of the edges indexed by the `J`-neighbours of `u`
  have hezδ : (ez : Sym2 W) ∈ incidentEdges H (ι u) := ⟨ez.2, hιez⟩
  rw [hIncident u] at hezδ
  obtain ⟨v', hv', hezv'⟩ := hezδ
  -- `z` is the `u`-end of `R u v'`, hence lies in `S_{u v'}`, hence `v' = v`
  obtain ⟨-, s', t', hp', hS', -, -⟩ := hForms.1 u v' hv'
  have hzs' : z = s' := by
    have : (⟨E u v', hEedge u v' hv'⟩ : H.edgeSet) = ez := Subtype.ext hezv'.symm
    rw [← hEnd u v' hv' (hEedge u v' hv') s' t' hp', this, hφez]
  have hzS' : z ∈ S u v' := by
    rw [hzs']
    exact hS' s' (List.mem_of_mem_head? hp'.2.1)
  have hvv' : v = v' := by
    have hsym2 := edge_eq_of_mem_strips hSN huv hv' hzS hzS'
    rcases Sym2.eq_iff.mp hsym2 with ⟨-, h⟩ | ⟨-, h2⟩
    · exact h
    · exact absurd huv (by rw [h2]; exact fun hc => J.irrefl hc)
  have hhead1 : (R u v).head? = some send := hpend.2.1
  have hhead2 : (R u v').head? = some s' := hp'.2.1
  rw [hvv'] at hhead1
  exact hzs'.trans (Option.some_injective _ (hhead2.symm.trans hhead1))

omit [DecidableEq V] [Fintype V] in
/-- **The two orientations of a rung have interchanged ends.**

The `u`-end of `R v u` is the `u`-end of `R u v`, and the `v`-end of `R u v` is the `v`-end of
`R v u`.  Immediate from `rung_end_unique`. -/
private theorem rung_ends_swap [Finite V] {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H)
    (u v : U) (huv : J.Adj u v) :
    ∀ s t s' t' : V, IsPathFrom G (R u v) s t → IsPathFrom G (R v u) s' t' →
      t' = s ∧ s' = t := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  intro s t s' t' hst hst'
  obtain ⟨-, s₀, t₀, hp, hSsub, hNu, hNv⟩ := hForms.1 u v huv
  obtain ⟨-, s₁, t₁, hq, hSsub', hNv', hNu'⟩ := hForms.1 v u huv.symm
  -- name the ends coherently
  have ht₀ : t₀ = t := Option.some_injective _ (hp.2.2.symm.trans hst.2.2)
  have ht₁ : t₁ = t' := Option.some_injective _ (hq.2.2.symm.trans hst'.2.2)
  have htMem : t ∈ R u v := mem_of_getLast?_eq_some hst.2.2
  have ht'Mem : t' ∈ R v u := mem_of_getLast?_eq_some hst'.2.2
  have hSvu : S v u = S u v := hSN.symm v u huv.symm
  constructor
  · -- `t'`, the `u`-end of `R v u`, lies in `K ∩ N_u ∩ S_{uv}`
    refine rung_end_unique G J hJ S N hSN H R hForms u v huv t' ?_ ?_ ?_ s t hst
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨v, u, huv.symm, ht'Mem⟩
    · exact (hNu' t' ht'Mem).mpr ht₁.symm
    · rw [← hSvu]; exact hSsub' t' ht'Mem
  · -- `t`, the `v`-end of `R u v`, lies in `K ∩ N_v ∩ S_{vu}`
    exact (rung_end_unique G J hJ S N hSN H R hForms v u huv.symm t
      (by simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨u, v, huv, htMem⟩)
      ((hNv t htMem).mpr ht₀.symm)
      (by rw [hSvu]; exact hSsub t htMem) s' t' hst').symm

omit [Fintype V] [DecidableEq V] in
/-- **`K ∩ S_{uv}` is exactly the union of the vertex sets of the two orientations.**

The strips are pairwise disjoint and every vertex of `K` lies on some rung, so the whole
edge-indexing statement reduces to the inclusion `V(R v u) ⊆ V(R u v)`. -/
private theorem strip_inter_eq_union {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H)
    (u v : U) (huv : J.Adj u v) :
    (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}) ∩ S u v
      = {x : V | x ∈ R u v} ∪ {x : V | x ∈ R v u} := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  have hSvu : S v u = S u v := hSN.symm v u huv.symm
  ext z
  constructor
  · rintro ⟨hzK, hzS⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hzK
    obtain ⟨a, b, hab, hzab⟩ := hzK
    obtain ⟨-, -, -, hp, hSsub, -, -⟩ := hForms.1 a b hab
    have hzSab : z ∈ S a b := hSsub z hzab
    have := edge_eq_of_mem_strips hSN huv hab hzS hzSab
    rcases Sym2.eq_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (by rw [h1, h2]; exact hzab)
    · exact Or.inr (by rw [h1, h2]; exact hzab)
  · rintro (hz | hz)
    · obtain ⟨-, -, -, -, hSsub, -, -⟩ := hForms.1 u v huv
      exact ⟨by simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨u, v, huv, hz⟩,
        hSsub z hz⟩
    · obtain ⟨-, -, -, -, hSsub, -, -⟩ := hForms.1 v u huv.symm
      exact ⟨by simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨v, u, huv.symm, hz⟩,
        by rw [← hSvu]; exact hSsub z hz⟩

omit [DecidableEq V] [Fintype V] in
/-- Two induced paths with the same ordered ends and the same vertex set have the same order. -/
private theorem path_eq_of_same_vertices {G : SimpleGraph V} {p q : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hq : IsPathFrom G q a b)
    (hmem : ∀ x : V, x ∈ p ↔ x ∈ q) : p = q := by
  classical
  have hfin : p.toFinset = q.toFinset := by
    ext x
    simpa using hmem x
  have hlen : p.length = q.length := by
    rw [← List.toFinset_card_of_nodup hp.nodup, hfin,
      List.toFinset_card_of_nodup hq.nodup]
  apply List.ext_getElem hlen
  intro i hip hiq
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      rcases i with _ | i
      · have hp0 := getElem_zero_of_head? hp.head?_eq (by omega : 0 < p.length)
        have hq0 := getElem_zero_of_head? hq.head?_eq (by omega : 0 < q.length)
        rw [hp0, hq0]
      · have hiprev : i < p.length := by omega
        have hiqprev : i < q.length := by omega
        have heqprev : p[i]'hiprev = q[i]'hiqprev :=
          ih i (by omega) hiprev hiqprev
        have hadjq : G.Adj (q[i]'hiqprev) (q[i + 1]'hiq) :=
          path_adj_succ hq.isPathList (i := i) hiq
        have hqp : q[i + 1]'hiq ∈ p :=
          (hmem _).mpr (List.getElem_mem hiq)
        obtain ⟨j, hjp, hj⟩ := List.getElem_of_mem hqp
        have hadjp : G.Adj (p[i]'hiprev) (p[j]'hjp) := by
          rw [heqprev, hj]
          exact hadjq
        rcases (path_adj_iff hp.isPathList hiprev hjp).mp hadjp with hij | hji
        · have hjidx : j = i + 1 := hij.symm
          subst j
          exact hj
        · have hjlt : j < i + 1 := by omega
          have hjq : j < q.length := by omega
          have heqj : p[j]'hjp = q[j]'hjq := ih j hjlt hjp hjq
          have hdup : q[j]'hjq = q[i + 1]'hiq := by rw [← heqj, hj]
          have := hq.nodup.getElem_inj_iff.mp hdup
          omega

omit [DecidableEq V] [Fintype V] in
/-- Let `S` be a `J`-strip system with `J` 3-connected, and let the rungs `R` form `L(H)`. Then for
every edge `uv` of `J`, the rung `R v u` is the reverse of `R u v`. -/
theorem rung_reverse_of_formsLineGraph [Finite V] {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H) :
    ∀ u v : U, J.Adj u v → R v u = (R u v).reverse := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  have hsubBip := hForms.2.1
  obtain ⟨hsubdiv, -⟩ := hsubBip
  obtain ⟨φ⟩ := hForms.2.2
  obtain ⟨ι, B, hι, hrange, hB, hBverts, -⟩ :=
    exists_branch_dictionary_of_iso
      G J hJ S N hSN H R hForms φ
  obtain ⟨ι₀, T, hι₀, htrack, hlen, hrev, hdisj, hnew, hcover, hedges⟩ := hsubdiv
  have hdeg : ∀ x : U, 3 ≤ (J.neighborSet x).ncard :=
    three_le_degree_of_three_connected J hJ
  intro u v huv
  obtain ⟨hBuv, hBuvFrom⟩ := hB u v huv
  obtain ⟨hBvu, hBvuFrom⟩ := hB v u huv.symm
  have hiuv : ι u ≠ ι v := fun h => huv.ne (hι h)
  have two_le_of_ends_ne : ∀ {q : List W} {c d : W},
      IsTrackFrom H q c d → c ≠ d → 2 ≤ q.length := by
    intro q c d hq hcd
    have hpos : 0 < q.length := List.length_pos_iff.mpr hq.1.1
    by_contra hlt
    have hlen1 : q.length = 1 := by omega
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hlen1
    have hwc : w = c := by simpa using hq.2.1
    have hwd : w = d := by simpa using hq.2.2
    exact hcd (hwc.symm.trans hwd)
  have hBuv2 : 2 ≤ (B u v).length := two_le_of_ends_ne hBuvFrom hiuv
  have hBvu2 : 2 ≤ (B v u).length := two_le_of_ends_ne hBvuFrom hiuv.symm
  have hiu : ι u ∈ branchVertices H := by
    rw [← hrange]
    exact ⟨u, rfl⟩
  have hiv : ι v ∈ branchVertices H := by
    rw [← hrange]
    exact ⟨v, rfl⟩
  have hBE : trackEdges (B u v) = trackEdges (B v u) :=
    trackEdges_eq_of_same_ends
      hι₀ htrack hlen hrev hdisj hnew hcover hedges hdeg
      hBuv hBuv2 hBuvFrom hBvu hBvu2 hBvuFrom hiu hiv (Or.inr ⟨rfl, rfl⟩)
  have hsets : {x : V | x ∈ R u v} = {x : V | x ∈ R v u} := by
    rw [← hBverts u v huv, ← hBverts v u huv.symm, hBE]
  obtain ⟨-, s, t, hp, -, -, -⟩ := hForms.1 u v huv
  obtain ⟨-, s', t', hq, -, -, -⟩ := hForms.1 v u huv.symm
  obtain ⟨ht', hs'⟩ := rung_ends_swap G J hJ S N hSN H R hForms u v huv
    s t s' t' hp hq
  have hqrev : IsPathFrom G (R v u).reverse s t := by
    have := isPathFrom_reverse hq
    simpa [ht', hs'] using this
  have hsame : R u v = (R v u).reverse := by
    apply path_eq_of_same_vertices hp hqrev
    intro x
    simpa only [List.mem_reverse, Set.mem_ofPred_eq] using (Set.ext_iff.mp hsets x)
  simpa using (congrArg List.reverse hsame).symm

omit [DecidableEq V] [Fintype V] in
/-- The membership form of the same fact, as carried by the four statements of
`LineGraph/Degree.lean`. -/
private theorem formsLineGraph_mem_symm [Finite V] {U W : Type*} [Finite U] [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H) :
    ∀ a b : U, J.Adj a b → ∀ y : V, y ∈ R b a → y ∈ R a b := by
  have := Fintype.ofFinite U
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  intro a b hab y hy
  rw [rung_reverse_of_formsLineGraph G J hJ S N hSN H R hForms a b hab] at hy
  exact List.mem_reverse.mp hy

end PaperLib.PerfectGraph
