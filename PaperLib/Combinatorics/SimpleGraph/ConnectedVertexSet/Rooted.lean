module

public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic

import PaperLib.Combinatorics.SimpleGraph.SpacingCoarsening
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Rooted Connected Vertex Set Averages and Second-Moment Bounds

Local and size-biased extremal theory of connected vertex sets of finite connected simple graphs:
the linear lower bound `N(G, i) ≥ |V|` on rooted connected vertex set counts via outward walk
growth, Vince's sharp edge-contraction lower bound `A(G, i) ≥ (|V| + 1) / 2` on rooted average
connected vertex set sizes, its global second-moment consequence
`∑_{U ∈ 𝒞(G)} |U|² ≥ ((|V| + 1) / 2) * S(G)`, the size-biased average decomposition, and exact
attainability at every vertex (and in the global second moment) on both path graphs `pathGraph n`
and complete graphs `⊤`.

## Main declarations

- **Linear rooted count bound**: `PaperLib.SimpleGraph.card_le_rootedConnectedSetCount`.
- **Vince's rooted average size lower bound**:
  `PaperLib.SimpleGraph.card_add_one_mul_rootedConnectedSetCount_le`,
  `PaperLib.SimpleGraph.card_add_one_div_two_le_rootedAverageConnectedSetSize`.
- **Global second-moment lower bound**:
  `PaperLib.SimpleGraph.card_add_one_mul_connectedSetSizeSum_le`,
  `PaperLib.SimpleGraph.card_add_one_div_two_mul_connectedSetSizeSum_le`.
- **Size-biased average and equality on `pathGraph n` and `⊤`**:
  `PaperLib.SimpleGraph.sum_card_sq_div_connectedSetSizeSum_eq_sum_rooted`,
  `PaperLib.SimpleGraph.card_add_one_div_two_le_sum_card_sq_div_connectedSetSizeSum`,
  `PaperLib.SimpleGraph.rootedAverageConnectedSetSize_pathGraph_last`,
  `PaperLib.SimpleGraph.card_add_one_mul_rootedConnectedSetCount_top`,
  `PaperLib.SimpleGraph.card_add_one_mul_rootedConnectedSetCount_pathGraph`,
  `PaperLib.SimpleGraph.two_mul_sum_card_sq_top`,
  `PaperLib.SimpleGraph.sum_card_sq_div_connectedSetSizeSum_top`,
  `PaperLib.SimpleGraph.two_mul_sum_card_sq_pathGraph`,
  `PaperLib.SimpleGraph.sum_card_sq_div_connectedSetSizeSum_pathGraph`.

## References

- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics 173, Springer, 2025,
  DOI `10.1007/978-3-662-70107-2`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI `10.1007/978-1-4612-0619-4`.
- R. E. Jamison, *On the average number of nodes in a subtree of a tree*, J. Combin. Theory Ser. B
  35 (1983), 207–223, DOI `10.1016/0095-8956(83)90049-7`.
- J. Haslegrave, *Extremal results on average subtree density of series-reduced trees*, J. Combin.
  Theory Ser. B 107 (2014), 26–41, DOI `10.1016/j.jctb.2014.02.003`.
* Andrew Vince, *The Average Size of a Connected Vertex Set of a $k$-connected Graph*,
  arXiv:2105.12565 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Linear Lower Bound on Rooted Connected Set Count -/

section LinearRootedCount
variable {V : Type*} [Fintype V]

private lemma exists_mem_rootedConnectedSets_card {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V → ∃ U ∈ rootedConnectedSets G i, U.card = k
  | 0, hk, _ => absurd hk (by omega)
  | k + 1, _, hkn => by
      classical
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ⟨{i}, singleton_mem_rootedConnectedSets_self G i, Finset.card_singleton i⟩
      · obtain ⟨U, hU, hUcard⟩ :=
          exists_mem_rootedConnectedSets_card hG i k hkpos (Nat.le_of_succ_le hkn)
        obtain ⟨hUconn, hiU⟩ := mem_rootedConnectedSets.mp hU
        have hw : ∃ w : V, w ∉ U := by
          by_contra hall
          push Not at hall
          have hle : Fintype.card V ≤ U.card := by
            rw [← Finset.card_univ]
            exact Finset.card_le_card fun x _ ↦ hall x
          omega
        obtain ⟨w, hwU⟩ := hw
        obtain ⟨p⟩ := hG.preconnected i w
        obtain ⟨d, -, huU, hvU⟩ :=
          p.exists_boundary_dart (U : Set V) (Finset.mem_coe.mpr hiU) (Finset.mem_coe.not.mpr hwU)
        refine ⟨insert d.snd U, mem_rootedConnectedSets.mpr ⟨?_, Finset.mem_insert_of_mem hiU⟩, ?_⟩
        · have hcoe : ((insert d.snd U : Finset V) : Set V) = (U : Set V) ∪ {d.snd} := by
            rw [Finset.coe_insert, Set.union_singleton]
          rw [hcoe]
          exact connected_induce_union hUconn.preconnected
            (isConnectedSet_iff.mp (isConnectedSet_singleton G d.snd)).preconnected huU rfl d.adj
        · rw [Finset.card_insert_of_notMem (Finset.mem_coe.not.mp hvU), hUcard]

/-- Every vertex `i` of a finite connected simple graph `G` belongs to at least `|V|` connected
vertex sets (`N(G, i) ≥ |V|`). -/
theorem card_le_rootedConnectedSetCount {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    Fintype.card V ≤ rootedConnectedSetCount G i := by
  classical
  have hsub : Finset.Icc 1 (Fintype.card V) ⊆ (rootedConnectedSets G i).image Finset.card := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    obtain ⟨U, hU, rfl⟩ := exists_mem_rootedConnectedSets_card hG i k hk1 hkn
    exact Finset.mem_image_of_mem Finset.card hU
  have hIcc : (Finset.Icc 1 (Fintype.card V)).card = Fintype.card V := by
    rw [Nat.card_Icc]; omega
  calc
    Fintype.card V = (Finset.Icc 1 (Fintype.card V)).card := hIcc.symm
    _ ≤ ((rootedConnectedSets G i).image Finset.card).card := Finset.card_le_card hsub
    _ ≤ (rootedConnectedSets G i).card := Finset.card_image_le
    _ = rootedConnectedSetCount G i := (rootedConnectedSetCount_def G i).symm

end LinearRootedCount

/-! ### 2. Vince's Rooted Average Size Lower Bound -/

section RootedAverageLowerBound

private lemma induce_contractInto_connected_iff {V : Type*} {G : SimpleGraph V} {i j : V}
    (hadj : G.Adj i j) {U : Finset V} (hi : i ∈ U) (hj : j ∈ U) :
    (((G.contractInto i j).induce {u : V | u ≠ j}).induce
      {w : {u : V | u ≠ j} | w.val ∈ U}).Connected ↔
      (G.induce (U : Set V)).Connected := by
  let W : Set V := {u : V | u ≠ j}
  let H : SimpleGraph (U : Set V) := G.induce (U : Set V)
  have hadjU : H.Adj ⟨i, hi⟩ ⟨j, hj⟩ := hadj
  let e : {w : W // w.val ∈ U} ≃ {u : (U : Set V) // u ≠ ⟨j, hj⟩} :=
    { toFun := fun w ↦ ⟨⟨w.val.val, w.property⟩, fun h ↦ w.val.property (congrArg Subtype.val h)⟩
      invFun := fun u ↦ ⟨⟨u.val.val, fun h ↦ u.property (Subtype.ext h)⟩, u.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ : (((G.contractInto i j).induce W).induce {w : W | w.val ∈ U}) ≃g
      (H.contractInto ⟨i, hi⟩ ⟨j, hj⟩).induce {u : (U : Set V) | u ≠ ⟨j, hj⟩} :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [e, H, Equiv.coe_fn_mk, induce_adj, contractInto_adj_iff, ne_eq,
          Subtype.mk.injEq] }
  exact φ.connected_iff.trans
    (((H.contractIntoInduceIsoContractEdge hadjU.ne).connected_iff).trans
      hadjU.connected_contractEdge_iff)

private noncomputable def rootedConnectedSetsAvoidEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {i j : V} (hij : i ≠ j) (V₁ : Set V) [Fintype V₁]
    (hV₁ : V₁ = Subtype.val '' ((G.induce {u : V | u ≠ j}).connectedComponentMk ⟨i, hij⟩).supp)
    (hiV₁ : i ∈ V₁) :
    (rootedConnectedSets (G.induce V₁) ⟨i, hiV₁⟩) ≃
      ((rootedConnectedSets G i).filter (j ∉ ·)) :=
  (rootedConnectedSetsInduceEquiv G V₁ ⟨i, hiV₁⟩).trans
    { toFun := fun U ↦ ⟨U.val, Finset.mem_filter.mpr ⟨U.property.1, fun hjU ↦ by
        have hjV₁ : j ∈ V₁ := U.property.2 hjU
        rw [hV₁] at hjV₁
        obtain ⟨⟨_, hne⟩, -, heq⟩ := hjV₁
        exact hne heq⟩⟩
      invFun := fun U ↦ ⟨U.val, (Finset.mem_filter.mp U.property).1, fun x hxU ↦ by
        obtain ⟨hroot, hjnot⟩ := Finset.mem_filter.mp U.property
        obtain ⟨hUconn, hiU⟩ := mem_rootedConnectedSets.mp hroot
        have hUW : (U.val : Set V) ⊆ {u : V | u ≠ j} := fun z hz hzj ↦ hjnot (hzj ▸ hz)
        let f : G.induce (U.val : Set V) →g G.induce {u : V | u ≠ j} :=
          { toFun := fun z ↦ ⟨z.val, hUW z.property⟩, map_rel' := id }
        have hreach : (G.induce {u : V | u ≠ j}).Reachable ⟨i, hij⟩ ⟨x, hUW hxU⟩ :=
          (hUconn.preconnected ⟨i, hiU⟩ ⟨x, hxU⟩).map f
        rw [hV₁]
        exact ⟨⟨x, hUW hxU⟩, ConnectedComponent.eq.mpr hreach.symm, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private noncomputable def rootedConnectedSetsContractEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {i j : V} [Fintype {u : V | u ≠ j}] (hadj : G.Adj i j) :
    (rootedConnectedSets ((G.contractInto i j).induce {u : V | u ≠ j}) ⟨i, hadj.ne⟩) ≃
      ((rootedConnectedSets G i).filter (j ∈ ·)) where
  toFun U' := ⟨insert j (U'.val.map (Function.Embedding.subtype _)), by
    obtain ⟨hU'conn, hiU'⟩ := mem_rootedConnectedSets.mp U'.property
    have hi_ins : i ∈ insert j (U'.val.map (Function.Embedding.subtype _)) :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨i, hadj.ne⟩, hiU', rfl⟩)
    have hj_ins : j ∈ insert j (U'.val.map (Function.Embedding.subtype _)) :=
      Finset.mem_insert_self j _
    have hset : (U'.val : Set {u : V | u ≠ j}) =
        {w : {u : V | u ≠ j} | w.val ∈ insert j (U'.val.map (Function.Embedding.subtype _))} := by
      ext w
      simp only [Finset.mem_coe, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coe_subtype]
      exact ⟨fun hw ↦ Or.inr ⟨w, hw, rfl⟩,
        fun h ↦ h.elim (fun hwj ↦ (w.property hwj).elim) fun ⟨z, hz, hzw⟩ ↦ Subtype.ext hzw ▸ hz⟩
    have hconn : (G.induce ((insert j (U'.val.map (Function.Embedding.subtype _)) : Finset V) :
        Set V)).Connected := by
      refine (induce_contractInto_connected_iff hadj hi_ins hj_ins).mp ?_
      rwa [← hset]
    exact Finset.mem_filter.mpr ⟨mem_rootedConnectedSets.mpr ⟨hconn, hi_ins⟩, hj_ins⟩⟩
  invFun U := ⟨Finset.univ.filter fun w : {u : V | u ≠ j} ↦ w.val ∈ U.val, by
    obtain ⟨hroot, hjU⟩ := Finset.mem_filter.mp U.property
    obtain ⟨hUconn, hiU⟩ := mem_rootedConnectedSets.mp hroot
    have hcoe : ((Finset.univ.filter fun w : {u : V | u ≠ j} ↦ w.val ∈ U.val :
        Finset {u : V | u ≠ j}) : Set {u : V | u ≠ j}) =
        {w : {u : V | u ≠ j} | w.val ∈ U.val} := by ext w; simp
    refine mem_rootedConnectedSets.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiU⟩⟩
    rw [hcoe]
    exact (induce_contractInto_connected_iff hadj hiU hjU).mpr hUconn⟩
  left_inv U' := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coe_subtype]
    exact ⟨fun h ↦ h.elim (fun hwj ↦ (w.property hwj).elim) fun ⟨z, hz, hzw⟩ ↦ Subtype.ext hzw ▸ hz,
      fun hw ↦ Or.inr ⟨w, hw, rfl⟩⟩
  right_inv U := by
    obtain ⟨_, hjU⟩ := Finset.mem_filter.mp U.property
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    by_cases hxj : x = j
    · subst hxj; exact ⟨fun _ ↦ hjU, fun _ ↦ Or.inl rfl⟩
    · exact ⟨fun h ↦ h.elim (fun h ↦ (hxj h).elim) fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz,
        fun hxU ↦ Or.inr ⟨⟨x, hxj⟩, hxU, rfl⟩⟩

private lemma connected_induce_compl_component {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {i j : V} (hij : i ≠ j) :
    (G.induce (Subtype.val ''
      ((G.induce {u : V | u ≠ j}).connectedComponentMk ⟨i, hij⟩).supp)ᶜ).Connected := by
  let W : Set V := {u : V | u ≠ j}
  let C₁ : (G.induce W).ConnectedComponent := (G.induce W).connectedComponentMk ⟨i, hij⟩
  let V₁ : Set V := Subtype.val '' C₁.supp
  have hjV₂ : j ∈ V₁ᶜ := fun ⟨w, _, hwj⟩ ↦ w.property hwj
  have hno_edge : ∀ {a b : V}, a ∈ V₁ → b ∈ V₁ᶜ → b ≠ j → ¬ G.Adj a b := by
    rintro a b ⟨a', ha', rfl⟩ hbV₂ hbj hab
    have hb' : (⟨b, hbj⟩ : W) ∈ C₁.supp := C₁.mem_supp_of_adj_mem_supp ha' hab
    exact hbV₂ ⟨⟨b, hbj⟩, hb', rfl⟩
  have hreach_j : ∀ {w z : V} (p : G.Walk w z) (_ : z = j) (hw : w ∈ V₁ᶜ),
      (G.induce V₁ᶜ).Reachable ⟨w, hw⟩ ⟨j, hjV₂⟩ := by
    intro w z p
    induction p with
    | nil => rintro rfl _; exact Reachable.rfl
    | @cons u x _ hux p' ih =>
        intro hzj hu
        by_cases huj : u = j
        · subst huj; exact Reachable.rfl
        · have hx : x ∈ V₁ᶜ := fun hxV₁ ↦ hno_edge hxV₁ hu huj hux.symm
          exact (Adj.reachable (show (G.induce V₁ᶜ).Adj ⟨u, hu⟩ ⟨x, hx⟩ from hux)).trans
            (ih hzj hx)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨j, hjV₂⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨p⟩ := hG.preconnected w j
  exact (hreach_j p rfl hw).symm

private lemma mul_rootedConnectedSetCount_le_contract {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) (V₁ : Set V) [Fintype V₁]
    [Fintype (V₁ᶜ : Set V)] (hiV₁ : i ∈ V₁) (hjV₂ : j ∈ V₁ᶜ) :
    rootedConnectedSetCount (G.induce V₁) ⟨i, hiV₁⟩ *
        rootedConnectedSetCount (G.induce V₁ᶜ) ⟨j, hjV₂⟩ ≤
      ((rootedConnectedSets G i).filter (j ∈ ·)).card := by
  let e₁ := rootedConnectedSetsInduceEquiv G V₁ ⟨i, hiV₁⟩
  let e₂ := rootedConnectedSetsInduceEquiv G V₁ᶜ ⟨j, hjV₂⟩
  let θ : rootedConnectedSets (G.induce V₁) ⟨i, hiV₁⟩ ×
      rootedConnectedSets (G.induce V₁ᶜ) ⟨j, hjV₂⟩ →
      (rootedConnectedSets G i).filter (j ∈ ·) := fun ⟨U₁, U₂⟩ ↦
    ⟨(e₁ U₁).val ∪ (e₂ U₂).val, by
      obtain ⟨h1root, _⟩ := (e₁ U₁).property
      obtain ⟨h2root, _⟩ := (e₂ U₂).property
      obtain ⟨h1conn, hi1⟩ := mem_rootedConnectedSets.mp h1root
      obtain ⟨h2conn, hj2⟩ := mem_rootedConnectedSets.mp h2root
      have hconn : (G.induce (((e₁ U₁).val ∪ (e₂ U₂).val : Finset V) : Set V)).Connected := by
        rw [Finset.coe_union]
        exact connected_induce_union h1conn.preconnected h2conn.preconnected hi1 hj2 hadj
      exact Finset.mem_filter.mpr
        ⟨mem_rootedConnectedSets.mpr ⟨hconn, Finset.mem_union_left _ hi1⟩,
          Finset.mem_union_right _ hj2⟩⟩
  have hθ_inj : Function.Injective θ := by
    rintro ⟨U₁, U₂⟩ ⟨U₁', U₂'⟩ h
    have hunion : (e₁ U₁).val ∪ (e₂ U₂).val = (e₁ U₁').val ∪ (e₂ U₂').val := Subtype.ext_iff.mp h
    have hsub₁ := (e₁ U₁).property.2
    have hsub₁' := (e₁ U₁').property.2
    have hsub₂ := (e₂ U₂).property.2
    have hsub₂' := (e₂ U₂').property.2
    have heq₁ : (e₁ U₁).val = (e₁ U₁').val := by
      ext x
      have hx₁ : x ∈ (e₁ U₁).val ↔ x ∈ (e₁ U₁).val ∪ (e₂ U₂).val ∧ x ∈ V₁ :=
        ⟨fun hx ↦ ⟨Finset.mem_union_left _ hx, hsub₁ hx⟩, fun ⟨hxu, hxV⟩ ↦
          (Finset.mem_union.mp hxu).elim id fun hx2 ↦ (hsub₂ hx2 hxV).elim⟩
      have hx₁' : x ∈ (e₁ U₁').val ↔ x ∈ (e₁ U₁').val ∪ (e₂ U₂').val ∧ x ∈ V₁ :=
        ⟨fun hx ↦ ⟨Finset.mem_union_left _ hx, hsub₁' hx⟩, fun ⟨hxu, hxV⟩ ↦
          (Finset.mem_union.mp hxu).elim id fun hx2 ↦ (hsub₂' hx2 hxV).elim⟩
      rw [hx₁, hunion, ← hx₁']
    have heq₂ : (e₂ U₂).val = (e₂ U₂').val := by
      ext x
      have hx₂ : x ∈ (e₂ U₂).val ↔ x ∈ (e₁ U₁).val ∪ (e₂ U₂).val ∧ x ∈ V₁ᶜ :=
        ⟨fun hx ↦ ⟨Finset.mem_union_right _ hx, hsub₂ hx⟩, fun ⟨hxu, hxV⟩ ↦
          (Finset.mem_union.mp hxu).elim (fun hx1 ↦ (hxV (hsub₁ hx1)).elim) id⟩
      have hx₂' : x ∈ (e₂ U₂').val ↔ x ∈ (e₁ U₁').val ∪ (e₂ U₂').val ∧ x ∈ V₁ᶜ :=
        ⟨fun hx ↦ ⟨Finset.mem_union_right _ hx, hsub₂' hx⟩, fun ⟨hxu, hxV⟩ ↦
          (Finset.mem_union.mp hxu).elim (fun hx1 ↦ (hxV (hsub₁' hx1)).elim) id⟩
      rw [hx₂, hunion, ← hx₂']
    exact Prod.ext (e₁.injective (Subtype.ext heq₁)) (e₂.injective (Subtype.ext heq₂))
  have hle := Fintype.card_le_of_injective θ hθ_inj
  simpa [Fintype.card_prod, rootedConnectedSetCount_def] using hle

private lemma vince_arith {n₁ n₂ N₁ Nc S₁ Sc : ℕ}
    (h1 : (n₁ + 1) * N₁ ≤ 2 * S₁) (hc : (n₁ + n₂) * Nc ≤ 2 * Sc) (hp : N₁ * n₂ ≤ Nc) :
    (n₁ + n₂ + 1) * (N₁ + Nc) ≤ 2 * (S₁ + (Sc + Nc)) := by
  have hring : (n₁ + n₂ + 1) * (N₁ + Nc) = (n₁ + 1) * N₁ + (n₁ + n₂) * Nc + Nc + N₁ * n₂ := by
    ring
  linarith

private lemma card_add_one_mul_rootedConnectedSetCount_le_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      G.Connected → ∀ i : V, Fintype.card V = n →
      (Fintype.card V + 1) * rootedConnectedSetCount G i ≤
        2 * rootedConnectedSetSizeSum G i := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro V _ G hG i hn
      classical
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
      rcases le_or_gt (Fintype.card V) 1 with hle1 | hgt1
      · have hcard1 : Fintype.card V = 1 := by omega
        have hcount_le_sum : rootedConnectedSetCount G i ≤ rootedConnectedSetSizeSum G i := by
          rw [rootedConnectedSetCount_def, rootedConnectedSetSizeSum_def, Finset.card_eq_sum_ones]
          exact Finset.sum_le_sum fun U hU ↦
            card_pos_of_mem_connectedSets (mem_rootedConnectedSets_iff_mem_connectedSets.mp hU).1
        rw [hcard1]; omega
      · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hgt1
        obtain ⟨w, hwi⟩ := exists_ne i
        obtain ⟨p⟩ := hG.preconnected i w
        cases p with
        | nil => exact (hwi rfl).elim
        | @cons _ j _ hadj _ =>
            let W : Set V := {u : V | u ≠ j}
            let G_c : SimpleGraph W := (G.contractInto i j).induce W
            let C₁ : (G.induce W).ConnectedComponent :=
              (G.induce W).connectedComponentMk ⟨i, hadj.ne⟩
            let V₁ : Set V := Subtype.val '' C₁.supp
            have hiV₁ : i ∈ V₁ := ⟨⟨i, hadj.ne⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
            have hjV₂ : j ∈ V₁ᶜ := fun ⟨z, _, hzj⟩ ↦ z.property hzj
            have hG₁_conn : (G.induce V₁).Connected :=
              induce_induce_connected_iff.mp C₁.connected_toSimpleGraph
            have hGc_conn : G_c.Connected :=
              (G.contractIntoInduceIsoContractEdge hadj.ne).connected_iff.mpr
                (hadj.connected_contractEdge_iff.mpr hG)
            have hH₂_conn : (G.induce V₁ᶜ).Connected :=
              connected_induce_compl_component hG hadj.ne
            have hW_card : Fintype.card W + 1 = Fintype.card V := by
              have hc : Fintype.card W = Fintype.card V - Fintype.card {u : V // u = j} :=
                Fintype.card_subtype_compl (· = j)
              have hj1 : Fintype.card {u : V // u = j} = 1 := Fintype.card_unique
              omega
            have hV₁_part : Fintype.card V₁ + Fintype.card (V₁ᶜ : Set V) = Fintype.card V := by
              have hc : Fintype.card (V₁ᶜ : Set V) = Fintype.card V - Fintype.card V₁ :=
                Fintype.card_subtype_compl (· ∈ V₁)
              have hle : Fintype.card V₁ ≤ Fintype.card V := Fintype.card_subtype_le (· ∈ V₁)
              omega
            have hV₂_pos : 1 ≤ Fintype.card (V₁ᶜ : Set V) :=
              Fintype.card_pos_iff.mpr ⟨⟨j, hjV₂⟩⟩
            have hV₁_lt : Fintype.card V₁ < n := by omega
            have hW_lt : Fintype.card W < n := by omega
            have ih₁ := ih (Fintype.card V₁) hV₁_lt hG₁_conn ⟨i, hiV₁⟩ rfl
            have ih_c := ih (Fintype.card W) hW_lt hGc_conn ⟨i, hadj.ne⟩ rfl
            let eAvoid := rootedConnectedSetsAvoidEquiv (G := G) hadj.ne V₁ rfl hiV₁
            let eContract := rootedConnectedSetsContractEquiv hadj
            have hN_split : rootedConnectedSetCount G i =
                ((rootedConnectedSets G i).filter (j ∉ ·)).card +
                  ((rootedConnectedSets G i).filter (j ∈ ·)).card := by
              rw [rootedConnectedSetCount_def, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
                Finset.card_eq_sum_ones, add_comm]
              exact (Finset.sum_filter_add_sum_filter_not (rootedConnectedSets G i) (j ∈ ·)
                (fun _ ↦ 1)).symm
            have hS_split : rootedConnectedSetSizeSum G i =
                (∑ U ∈ (rootedConnectedSets G i).filter (j ∉ ·), U.card) +
                  (∑ U ∈ (rootedConnectedSets G i).filter (j ∈ ·), U.card) := by
              rw [rootedConnectedSetSizeSum_def, add_comm]
              exact (Finset.sum_filter_add_sum_filter_not (rootedConnectedSets G i) (j ∈ ·)
                Finset.card).symm
            have hN_minus : ((rootedConnectedSets G i).filter (j ∉ ·)).card =
                rootedConnectedSetCount (G.induce V₁) ⟨i, hiV₁⟩ := by
              rw [rootedConnectedSetCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
              exact Fintype.card_congr eAvoid.symm
            have hS_minus : (∑ U ∈ (rootedConnectedSets G i).filter (j ∉ ·), U.card) =
                rootedConnectedSetSizeSum (G.induce V₁) ⟨i, hiV₁⟩ := by
              rw [rootedConnectedSetSizeSum_def,
                ← Finset.sum_coe_sort ((rootedConnectedSets G i).filter (j ∉ ·)),
                ← Finset.sum_coe_sort (rootedConnectedSets (G.induce V₁) ⟨i, hiV₁⟩),
                ← eAvoid.sum_comp (fun U ↦ U.val.card)]
              exact Fintype.sum_congr _ _ fun U ↦
                card_rootedConnectedSetsInduceEquiv G V₁ ⟨i, hiV₁⟩ U
            have hN_plus : ((rootedConnectedSets G i).filter (j ∈ ·)).card =
                rootedConnectedSetCount G_c ⟨i, hadj.ne⟩ := by
              rw [rootedConnectedSetCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
              exact Fintype.card_congr eContract.symm
            have hS_plus : (∑ U ∈ (rootedConnectedSets G i).filter (j ∈ ·), U.card) =
                rootedConnectedSetSizeSum G_c ⟨i, hadj.ne⟩ +
                  rootedConnectedSetCount G_c ⟨i, hadj.ne⟩ := by
              rw [rootedConnectedSetSizeSum_def, rootedConnectedSetCount_def,
                ← Finset.sum_coe_sort ((rootedConnectedSets G i).filter (j ∈ ·)),
                ← Finset.sum_coe_sort (rootedConnectedSets G_c ⟨i, hadj.ne⟩),
                ← eContract.sum_comp (fun U ↦ U.val.card)]
              have hcard_shift : ∀ U' : rootedConnectedSets G_c ⟨i, hadj.ne⟩,
                  (eContract U').val.card = U'.val.card + 1 := fun U' ↦ by
                have hjnot : j ∉ U'.val.map (Function.Embedding.subtype _) := by
                  intro hjmap
                  obtain ⟨z, -, hzj⟩ := Finset.mem_map.mp hjmap
                  exact z.property hzj
                change (insert j (U'.val.map (Function.Embedding.subtype _))).card = U'.val.card + 1
                rw [Finset.card_insert_of_notMem hjnot, Finset.card_map]
              simp_rw [hcard_shift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_coe, smul_eq_mul, mul_one]
              rfl
            have hH₂_ge : Fintype.card (V₁ᶜ : Set V) ≤
                rootedConnectedSetCount (G.induce V₁ᶜ) ⟨j, hjV₂⟩ :=
              card_le_rootedConnectedSetCount hH₂_conn ⟨j, hjV₂⟩
            have hprod : rootedConnectedSetCount (G.induce V₁) ⟨i, hiV₁⟩ *
                Fintype.card (V₁ᶜ : Set V) ≤ rootedConnectedSetCount G_c ⟨i, hadj.ne⟩ := by
              rw [← hN_plus]
              exact (Nat.mul_le_mul_left _ hH₂_ge).trans
                (mul_rootedConnectedSetCount_le_contract hadj V₁ hiV₁ hjV₂)
            rw [hW_card, ← hV₁_part] at ih_c
            rw [hN_split, hN_minus, hN_plus, hS_split, hS_minus, hS_plus, ← hV₁_part]
            exact vince_arith ih₁ ih_c hprod

/-- Vince's rooted total size lower bound: for every finite connected simple graph `G` and every
vertex `i`, `(|V| + 1) * N(G, i) ≤ 2 * S(G, i)`. -/
theorem card_add_one_mul_rootedConnectedSetCount_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (i : V) :
    (Fintype.card V + 1) * rootedConnectedSetCount G i ≤ 2 * rootedConnectedSetSizeSum G i :=
  card_add_one_mul_rootedConnectedSetCount_le_aux (Fintype.card V) hG i rfl

/-- Vince's rooted average size lower bound: for every finite connected simple graph `G` and every
vertex `i`, `A(G, i) ≥ (|V| + 1) / 2`. -/
theorem card_add_one_div_two_le_rootedAverageConnectedSetSize {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (i : V) :
    (Fintype.card V + 1 : ℝ) / 2 ≤ rootedAverageConnectedSetSize G i := by
  rw [le_rootedAverageConnectedSetSize_iff]
  have h : (((Fintype.card V + 1) * rootedConnectedSetCount G i : ℕ) : ℝ) ≤
      ((2 * rootedConnectedSetSizeSum G i : ℕ) : ℝ) := by
    exact_mod_cast card_add_one_mul_rootedConnectedSetCount_le hG i
  push_cast at h
  linarith

end RootedAverageLowerBound

/-! ### 3. Global Second-Moment Lower Bound -/

section SecondMoment
variable {V : Type*} [Fintype V]

/-- Integer second-moment lower bound: for every finite connected simple graph `G`,
`(|V| + 1) * S(G) ≤ 2 * ∑_{U ∈ 𝒞(G)} |U|²`. -/
theorem card_add_one_mul_connectedSetSizeSum_le {G : SimpleGraph V} (hG : G.Connected) :
    (Fintype.card V + 1) * connectedSetSizeSum G ≤ 2 * ∑ U ∈ connectedSets G, U.card ^ 2 := by
  rw [← sum_rootedConnectedSetCount_eq_connectedSetSizeSum,
    ← sum_rootedConnectedSetSizeSum_eq_sum_card_sq, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ card_add_one_mul_rootedConnectedSetCount_le hG i

/-- Real second-moment lower bound: for every finite connected simple graph `G`,
`((|V| + 1) / 2) * S(G) ≤ ∑_{U ∈ 𝒞(G)} |U|²`. -/
theorem card_add_one_div_two_mul_connectedSetSizeSum_le {G : SimpleGraph V} (hG : G.Connected) :
    ((Fintype.card V + 1 : ℝ) / 2) * (connectedSetSizeSum G : ℝ) ≤
      ∑ U ∈ connectedSets G, (U.card : ℝ) ^ 2 := by
  have h : (((Fintype.card V + 1) * connectedSetSizeSum G : ℕ) : ℝ) ≤
      ((2 * ∑ U ∈ connectedSets G, U.card ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast card_add_one_mul_connectedSetSizeSum_le hG
  push_cast at h
  linarith

end SecondMoment

/-! ### 4. Size-Biased Average Decomposition and Equality on `pathGraph n` and `⊤` -/

section SizeBiasedAndEquality

section GeneralSizeBiased
variable {V : Type*} [Fintype V]

/-- Size-biased average decomposition: the ratio `(∑_{U ∈ 𝒞(G)} |U|²) / S(G)` equals the
size-weighted sum `∑_{i ∈ V} (N(G, i) / S(G)) * A(G, i)` of the rooted averages. -/
theorem sum_card_sq_div_connectedSetSizeSum_eq_sum_rooted (G : SimpleGraph V) :
    (∑ U ∈ connectedSets G, (U.card : ℝ) ^ 2) / (connectedSetSizeSum G : ℝ) =
      ∑ i : V, (rootedConnectedSetCount G i : ℝ) / (connectedSetSizeSum G : ℝ) *
        rootedAverageConnectedSetSize G i := by
  rcases isEmpty_or_nonempty V with hemp | hne
  · simp
  · have hsum_sq : (∑ U ∈ connectedSets G, (U.card : ℝ) ^ 2) =
        ∑ i : V, (rootedConnectedSetSizeSum G i : ℝ) := by
      exact_mod_cast (sum_rootedConnectedSetSizeSum_eq_sum_card_sq G).symm
    rw [hsum_sq, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hNi : (rootedConnectedSetCount G i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (rootedConnectedSetCount_pos G i).ne'
    rw [← div_eq_mul_inv, rootedAverageConnectedSetSize_def]
    field_simp [hNi]

/-- For every finite connected simple graph `G`, the size-biased average connected vertex set size
`(∑_{U ∈ 𝒞(G)} |U|²) / S(G)` is at least `(|V| + 1) / 2`. -/
theorem card_add_one_div_two_le_sum_card_sq_div_connectedSetSizeSum {G : SimpleGraph V}
    (hG : G.Connected) :
    (Fintype.card V + 1 : ℝ) / 2 ≤
      (∑ U ∈ connectedSets G, (U.card : ℝ) ^ 2) / (connectedSetSizeSum G : ℝ) := by
  have hne : Nonempty V := hG.nonempty
  have hpos : (0 : ℝ) < (connectedSetSizeSum G : ℝ) :=
    Nat.cast_pos.mpr (connectedSetSizeSum_pos G)
  rw [le_div_iff₀ hpos]
  exact card_add_one_div_two_mul_connectedSetSizeSum_le hG

end GeneralSizeBiased

section CompleteAndPathEquality
variable {V : Type*} [Fintype V]

/-- At the right endpoint `Fin.last n` of `pathGraph (n + 1)`, the rooted average connected vertex
set size attains `A(P_{n + 1}, n) = (n + 2) / 2`, matching `0` via path reversal. -/
theorem rootedAverageConnectedSetSize_pathGraph_last (n : ℕ) :
    rootedAverageConnectedSetSize (pathGraph (n + 1)) (Fin.last n) = (n + 2 : ℝ) / 2 := by
  have hrev : TauCeti.pathGraphRevIso (n + 1) 0 = Fin.last n := by
    rw [TauCeti.pathGraphRevIso_apply, Fin.rev_zero]
  rw [← hrev, ← Iso.rootedAverageConnectedSetSize_eq (TauCeti.pathGraphRevIso (n + 1)) 0,
    rootedAverageConnectedSetSize_pathGraph_zero]

/-- On the complete graph `⊤`, every vertex `i` achieves exact integer equality
`(|V| + 1) * N(⊤, i) = 2 * S(⊤, i)` in Vince's rooted bound. -/
theorem card_add_one_mul_rootedConnectedSetCount_top (i : V) :
    (Fintype.card V + 1) * rootedConnectedSetCount (⊤ : SimpleGraph V) i =
      2 * rootedConnectedSetSizeSum (⊤ : SimpleGraph V) i := by
  rw [rootedConnectedSetCount_top, two_mul_rootedConnectedSetSizeSum_top]

/-- On `pathGraph n`, every vertex `i : Fin n` achieves exact integer equality
`(n + 1) * N(P_n, i) = 2 * S(P_n, i)` in Vince's rooted bound. -/
theorem card_add_one_mul_rootedConnectedSetCount_pathGraph {n : ℕ} (i : Fin n) :
    (n + 1) * rootedConnectedSetCount (pathGraph n) i =
      2 * rootedConnectedSetSizeSum (pathGraph n) i := by
  rw [rootedConnectedSetCount_pathGraph, two_mul_rootedConnectedSetSizeSum_pathGraph, mul_assoc]

/-- Exact integer second-moment identity on the complete graph `⊤`:
`2 * ∑_{U ∈ 𝒞(⊤)} |U|² = (|V| + 1) * S(⊤)`. -/
theorem two_mul_sum_card_sq_top :
    2 * ∑ U ∈ connectedSets (⊤ : SimpleGraph V), U.card ^ 2 =
      (Fintype.card V + 1) * connectedSetSizeSum (⊤ : SimpleGraph V) := by
  rw [← sum_rootedConnectedSetSizeSum_eq_sum_card_sq, Finset.mul_sum]
  simp_rw [← card_add_one_mul_rootedConnectedSetCount_top]
  rw [← Finset.mul_sum, sum_rootedConnectedSetCount_eq_connectedSetSizeSum]

/-- On a nonempty complete graph `⊤`, the size-biased average connected vertex set size equals
`(|V| + 1) / 2`. -/
theorem sum_card_sq_div_connectedSetSizeSum_top [Nonempty V] :
    (∑ U ∈ connectedSets (⊤ : SimpleGraph V), (U.card : ℝ) ^ 2) /
        (connectedSetSizeSum (⊤ : SimpleGraph V) : ℝ) =
      (Fintype.card V + 1 : ℝ) / 2 := by
  have hS : (connectedSetSizeSum (⊤ : SimpleGraph V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (connectedSetSizeSum_pos (⊤ : SimpleGraph V)).ne'
  have h2 : (2 : ℝ) * (∑ U ∈ connectedSets (⊤ : SimpleGraph V), (U.card : ℝ) ^ 2) =
      ((Fintype.card V : ℝ) + 1) * (connectedSetSizeSum (⊤ : SimpleGraph V) : ℝ) := by
    exact_mod_cast two_mul_sum_card_sq_top (V := V)
  rw [div_eq_iff hS]
  linarith

/-- Exact integer second-moment identity on the path graph `pathGraph n`:
`2 * ∑_{U ∈ 𝒞(P_n)} |U|² = (n + 1) * S(P_n)`. -/
theorem two_mul_sum_card_sq_pathGraph (n : ℕ) :
    2 * ∑ U ∈ connectedSets (pathGraph n), U.card ^ 2 =
      (n + 1) * connectedSetSizeSum (pathGraph n) := by
  rw [← sum_rootedConnectedSetSizeSum_eq_sum_card_sq, Finset.mul_sum]
  simp_rw [← card_add_one_mul_rootedConnectedSetCount_pathGraph]
  rw [← Finset.mul_sum, sum_rootedConnectedSetCount_eq_connectedSetSizeSum]

/-- For `n ≥ 1`, the size-biased average connected vertex set size of `pathGraph n` equals
`(n + 1) / 2`. -/
theorem sum_card_sq_div_connectedSetSizeSum_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (∑ U ∈ connectedSets (pathGraph n), (U.card : ℝ) ^ 2) /
        (connectedSetSizeSum (pathGraph n) : ℝ) =
      (n + 1 : ℝ) / 2 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hS : (connectedSetSizeSum (pathGraph n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (connectedSetSizeSum_pos (pathGraph n)).ne'
  have h2 : (2 : ℝ) * (∑ U ∈ connectedSets (pathGraph n), (U.card : ℝ) ^ 2) =
      ((n : ℝ) + 1) * (connectedSetSizeSum (pathGraph n) : ℝ) := by
    exact_mod_cast two_mul_sum_card_sq_pathGraph n
  rw [div_eq_iff hS]
  linarith

end CompleteAndPathEquality

end SizeBiasedAndEquality

end PaperLib.SimpleGraph
