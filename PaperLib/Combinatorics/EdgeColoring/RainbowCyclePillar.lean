module

public import PaperLib.Combinatorics.EdgeColoring.RainbowCycle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Combinatorics.SimpleGraph.ExpanderRainbowCycle
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Alon–Bucić–Sauermann–Zakharov–Zamir Rainbow Cycle Theorem and Corollaries

This module proves the Alon–Bucić–Sauermann–Zakharov–Zamir theorem (*Proc. London Math. Soc.* (3)
130 (2025), e70010, Theorem 1.1) on rainbow cycles in properly edge-colored graphs
(`SimpleGraph.exists_abszz_rainbowCycle_constant`) unconditionally from standard Lean axioms, and
establishes its universe-polymorphic simple-graph, loopless-multigraph, and indexed $2$-uniform
matching (rainbow even-cover) corollaries, all sharing the same absolute threshold constant
$c_0 \ge 1$:

1. **Monomorphic canonical theorem (`SimpleGraph.exists_abszz_rainbowCycle_constant`)**: there
   exists an absolute constant $c_0 \ge 1$ such that for every integer $n \ge 3$, every simple
   graph `G : SimpleGraph (Fin n)` with at least $c_0 n \log n \log \log n$ edges and every proper
   edge coloring `c : G.EdgeLabeling (Fin (n * n))` satisfy `G.HasRainbowCycle c`.
2. **Universe-polymorphic simple-graph form (`SimpleGraph.exists_abszz_hasRainbowCycle`)**: lifts
   the monomorphic `Fin n` / `Fin (n * n)` theorem across `Fintype.equivFin V` and injective
   compression of `Set.range c` into `Fin (n * n)` to arbitrary `V : Type u` (`[Fintype V]`,
   `3 ≤ Fintype.card V`) and arbitrary color palettes `α : Type w`.
3. **Loopless multigraph form (`Graph.exists_abszz_hasRainbowCycle`)**: extends the threshold to
   loopless multigraphs `G : Graph V E` with `[G.Loopless] [Finite V(G)]` and `3 ≤ V(G).ncard`
   under any proper multigraph edge coloring `c : G.EdgeColoring α`, splitting into parallel-edge
   rainbow $2$-cycles (`Graph.hasRainbowCycle_of_not_simple`) when `¬ G.Simple` and the
   simple-multigraph bridge (`Graph.hasRainbowCycle_iff_toSimpleGraph`) when `G.Simple`.
4. **Indexed $2$-uniform matching rainbow even-cover corollary
   (`SimpleGraph.exists_abszz_rainbow_even_cover`)**: given a finite family
   `M : κ → Finset (Finset V)` of pairwise vertex-disjoint $2$-element subsets ($2$-uniform
   matchings) on a finite vertex type `V` (`3 ≤ Fintype.card V`) with total size
   `∑ t, (M t).card ≥ c₀ n log n log log n`, extracts a nonempty color subset `S : Finset κ` with
   `2 ≤ S.card` and representatives `e t ∈ M t` (`t ∈ S`) whose iterated symmetric difference
   vanishes (`S.fold symmDiff ∅ e = ∅`), covering every vertex of `V` an even number of times.

Base cases (`K_3`), non-nil closed walk shortcutting, symmetric-difference cancellation, and
hypothesis-sharpness counterexamples ($n \le 2$, monochromatic complete graphs, and the
$\Omega(n \log n)$ Boolean hypercube direction coloring) are proved in
`PaperLib.Combinatorics.EdgeColoring.RainbowCycle`.

## Main declarations

- `SimpleGraph.exists_abszz_rainbowCycle_constant`: monomorphic Alon–Bucić–Sauermann–Zakharov–Zamir
  rainbow cycle theorem.
- `SimpleGraph.exists_abszz_hasRainbowCycle`: universe-polymorphic theorem for finite simple graphs
  and arbitrary color palettes.
- `Graph.exists_abszz_hasRainbowCycle`: universe-polymorphic theorem for finite loopless
  multigraphs.
- `SimpleGraph.exists_abszz_rainbow_even_cover`: rainbow even-cover theorem for indexed $2$-uniform
  matchings producing a rainbow subset of size at least $2$ with empty symmetric difference.

## Source correspondence

- Literature reference: N. Alon, M. Bucić, L. Sauermann, D. Zakharov, and O. Zamir, *Essentially
  tight bounds for rainbow cycles in proper edge-colourings*, Proc. London Math. Soc. (3) 130
  (2025), e70010, Theorem 1.1.

## References

* Omar Alrabiah, Venkatesan Guruswami, *Near-Tight Bounds for 3-Query Locally Correctable Binary
  Linear Codes via Rainbow Cycles*, arXiv:2404.05864 (2024) (source licensed under CC BY 4.0).
-/

open scoped Finset Graph

universe u v w

/-! ### Transport and Reduction Helpers -/

section Helpers

private def ABSZZFinBound (c₀ : ℝ) : Prop :=
  ∀ ⦃n : ℕ⦄, 3 ≤ n →
    ∀ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling (Fin (n * n))),
      G.IsProperEdgeColoring c →
      c₀ * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (G.edgeSet.ncard : ℝ) →
      PaperLib.SimpleGraph.HasRainbowCycle G c

private lemma card_edgeSet_le_mul_fin {n : ℕ} (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] :
    Fintype.card G.edgeSet ≤ n * n := by
  let f : G.edgeSet → Fin n × Fin n := fun e ↦ e.val.out
  have hf : Function.Injective f := fun e₁ e₂ h ↦ by
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    rw [← Sym2.mk_fst_out_snd_out e₁.val, ← Sym2.mk_fst_out_snd_out e₂.val, h1, h2]
  simpa using Fintype.card_le_of_injective f hf

private lemma simpleGraph_hasRainbowCycle_of_fin_bound {c₀ : ℝ} (hb : ABSZZFinBound c₀)
    {V : Type u} {α : Type w} [Fintype V] (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (c : G.EdgeLabeling α) (hproper : G.IsProperEdgeColoring c)
    (hcard : c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) *
      Real.log (Real.log (Fintype.card V : ℝ)) ≤ (G.edgeSet.ncard : ℝ)) :
    PaperLib.SimpleGraph.HasRainbowCycle G c := by
  classical
  set n : ℕ := Fintype.card V
  let φ : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap φ.symm
  let iso : G ≃g G' :=
    { toEquiv := φ
      map_rel_iff' := by
        intro x y
        simp [G'] }
  have hncard_eq : G'.edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr iso.mapEdgeSet.symm
  let c₁ : G'.EdgeLabeling α := c.pullback iso.symm.toHom
  have hproper₁ : G'.IsProperEdgeColoring c₁ :=
    hproper.pullback_of_injective iso.symm.toHom iso.symm.injective
  let _ : Fintype G'.edgeSet := Fintype.ofFinite G'.edgeSet
  let _ : Fintype (Set.range (c₁ ·)) := (Set.finite_range (c₁ ·)).fintype
  let cRange : G'.EdgeLabeling (Set.range (c₁ ·)) := fun e ↦ ⟨c₁ e, ⟨e, rfl⟩⟩
  have hc₁_eq : c₁ = cRange.compRight Subtype.val := rfl
  have hproperRange : G'.IsProperEdgeColoring cRange := fun e₁ e₂ hadj heq ↦
    hproper₁ hadj (congrArg Subtype.val heq)
  have hrange_le : Fintype.card (Set.range (c₁ ·)) ≤ n * n :=
    (Fintype.card_range_le (c₁ ·)).trans (card_edgeSet_le_mul_fin G')
  let ψ : Set.range (c₁ ·) → Fin (n * n) :=
    Fin.castLE hrange_le ∘ Fintype.equivFin (Set.range (c₁ ·))
  have hψ : Function.Injective ψ :=
    (Fin.castLE_injective hrange_le).comp (Fintype.equivFin (Set.range (c₁ ·))).injective
  let c₂ : G'.EdgeLabeling (Fin (n * n)) := cRange.compRight ψ
  have hproper₂ : G'.IsProperEdgeColoring c₂ := hproperRange.compRight_of_injective hψ
  have hcard' : c₀ * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      (G'.edgeSet.ncard : ℝ) := by
    rwa [hncard_eq]
  have hrc₂ : PaperLib.SimpleGraph.HasRainbowCycle G' c₂ := hb hn G' c₂ hproper₂ hcard'
  have hrcRange : PaperLib.SimpleGraph.HasRainbowCycle G' cRange :=
    (PaperLib.SimpleGraph.hasRainbowCycle_compRight_iff_of_injective hψ).mp hrc₂
  have hrc₁ : PaperLib.SimpleGraph.HasRainbowCycle G' c₁ := by
    rw [hc₁_eq]
    exact hrcRange.compRight_of_injective Subtype.val_injective
  have hpb : c₁.pullback iso.toHom = c := by
    funext ⟨x, hx⟩
    change c (iso.symm.mapEdgeSet (iso.mapEdgeSet ⟨x, hx⟩)) = c ⟨x, hx⟩
    have hfn : (iso.symm ∘ iso : V → V) = id := funext iso.symm_apply_apply
    have hval : (iso.symm.mapEdgeSet (iso.mapEdgeSet ⟨x, hx⟩) : Sym2 V) = x := by
      change Sym2.map iso.symm (Sym2.map iso x) = x
      rw [Sym2.map_map, hfn]
      exact congrFun Sym2.map_id x
    exact congrArg c (Subtype.ext hval)
  exact hpb ▸ (PaperLib.SimpleGraph.Iso.hasRainbowCycle_pullback_iff iso c₁).mpr hrc₁

private lemma graph_hasRainbowCycle_of_fin_bound {c₀ : ℝ} (hb : ABSZZFinBound c₀)
    {V : Type u} {E : Type v} {α : Type w} (G : Graph V E)
    [G.Loopless] [Finite V(G)] (hn : 3 ≤ V(G).ncard) (c : G.EdgeColoring α)
    (hcard : c₀ * (V(G).ncard : ℝ) * Real.log (V(G).ncard : ℝ) *
      Real.log (Real.log (V(G).ncard : ℝ)) ≤ (E(G).ncard : ℝ)) :
    PaperLib.Graph.HasRainbowCycle G c := by
  by_cases hS : G.Simple
  · let _ : G.Simple := hS
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    have hVcard : Fintype.card V(G) = V(G).ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hEcard : G.toSimpleGraph.edgeSet.ncard = E(G).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr G.edgeEndsEquiv.symm
    let c' : G.toSimpleGraph.EdgeLabeling α := fun e ↦ c (G.edgeEndsEquiv.symm e)
    have hproper' : G.toSimpleGraph.IsProperEdgeColoring c' := by
      rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ hcol
      let e₁ : E(G) := G.edgeEndsEquiv.symm ⟨s(v, w₁), h₁⟩
      let e₂ : E(G) := G.edgeEndsEquiv.symm ⟨s(v, w₂), h₂⟩
      have hends₁ : G.edgeEnds e₁ = s(v, w₁) := G.edgeEnds_edgeEndsEquiv_symm_apply ⟨s(v, w₁), h₁⟩
      have hends₂ : G.edgeEnds e₂ = s(v, w₂) := G.edgeEnds_edgeEndsEquiv_symm_apply ⟨s(v, w₂), h₂⟩
      have hlink₁ : G.IsLink e₁.val v.val w₁.val := (G.edgeEnds_eq_iff_isLink e₁ v w₁).mp hends₁
      have hlink₂ : G.IsLink e₂.val v.val w₂.val := (G.edgeEnds_eq_iff_isLink e₂ v w₂).mp hends₂
      have he_eq : e₁ = e₂ := by
        by_contra hne
        exact c.ne_of_inc hne hlink₁.inc_left hlink₂.inc_left hcol
      have hsym : s(v, w₁) = s(v, w₂) := hends₁.symm.trans (he_eq ▸ hends₂)
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, hw⟩ | ⟨_, hw⟩
      · exact hw
      · exact (G.toSimpleGraph.ne_of_adj h₁ hw.symm).elim
    have hn' : 3 ≤ Fintype.card V(G) := hVcard.symm ▸ hn
    have hcard' : c₀ * (Fintype.card V(G) : ℝ) * Real.log (Fintype.card V(G) : ℝ) *
        Real.log (Real.log (Fintype.card V(G) : ℝ)) ≤ (G.toSimpleGraph.edgeSet.ncard : ℝ) := by
      rwa [hVcard, hEcard]
    exact (PaperLib.Graph.hasRainbowCycle_iff_toSimpleGraph c).mpr
      (simpleGraph_hasRainbowCycle_of_fin_bound hb hn' G.toSimpleGraph c' hproper' hcard')
  · exact PaperLib.Graph.hasRainbowCycle_of_not_simple hS c

private lemma fold_toFinset_of_nodup {α β : Type*} [DecidableEq α]
    (op : β → β → β) [Std.Commutative op] [Std.Associative op] (b : β) (f : α → β) :
    ∀ {l : List α}, l.Nodup → l.toFinset.fold op b f = (l.map f).foldr op b
  | [], _ => Finset.fold_empty
  | a :: l, hl => by
    obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hl
    have ha' : a ∉ l.toFinset := mt List.mem_toFinset.mp ha
    rw [List.toFinset_cons, Finset.fold_insert ha', fold_toFinset_of_nodup op b f hnd,
      List.map_cons, List.foldr_cons]

private lemma eq_of_nodup_map {α β : Type*} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, hnd, a, b, ha, hb, hfab => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hx (hfab ▸ List.mem_map_of_mem hb')).elim
    · exact (hx (hfab.symm ▸ List.mem_map_of_mem ha')).elim
    · exact eq_of_nodup_map hnd' ha' hb' hfab

private def matchingMultigraph {V : Type u} {κ : Type w} [DecidableEq V]
    (M : κ → Finset (Finset V)) (hcard2 : ∀ t, ∀ e ∈ M t, e.card = 2) :
    Graph V (κ × Finset V) where
  vertexSet := Set.univ
  edgeSet := {p | p.2 ∈ M p.1}
  IsLink p x y := p.2 ∈ M p.1 ∧ x ≠ y ∧ p.2 = {x, y}
  isLink_symm := fun _ _ ↦
    ⟨fun _ _ ⟨hm, hne, heq⟩ ↦ ⟨hm, hne.symm, heq.trans (Finset.pair_comm _ _)⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun _ x _ _ _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ by
    have hx : x ∈ ({_, _} : Finset V) := h2 ▸ h1 ▸ Finset.mem_insert_self x _
    simpa using hx
  edge_mem_iff_exists_isLink p := by
    refine ⟨fun hp ↦ ?_, fun ⟨_, _, hm, _, _⟩ ↦ hm⟩
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp (hcard2 p.1 p.2 hp)
    exact ⟨x, y, hp, hxy, heq⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _

private lemma rainbow_even_cover_of_fin_bound {c₀ : ℝ} (hb : ABSZZFinBound c₀)
    {V : Type u} {κ : Type w} [Fintype V] [DecidableEq V] [Fintype κ]
    (hn : 3 ≤ Fintype.card V) (M : κ → Finset (Finset V))
    (hcard2 : ∀ t, ∀ e ∈ M t, e.card = 2)
    (hdisj : ∀ t, (M t : Set (Finset V)).PairwiseDisjoint id)
    (hsum : c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) *
      Real.log (Real.log (Fintype.card V : ℝ)) ≤ ∑ t : κ, ((M t).card : ℝ)) :
    ∃ (S : Finset κ) (e : κ → Finset V),
      2 ≤ S.card ∧ (∀ t ∈ S, e t ∈ M t) ∧ S.fold symmDiff ∅ e = ∅ := by
  classical
  let G : Graph V (κ × Finset V) := matchingMultigraph M hcard2
  have hloop : G.Loopless := by
    rw [Graph.loopless_iff_forall_ne_of_adj]
    rintro x y ⟨p, _, hne, _⟩
    exact hne
  let _ : G.Loopless := hloop
  have hVcard : V(G).ncard = Fintype.card V := by
    change (Set.univ : Set V).ncard = Fintype.card V
    simp
  let edgeFin : Finset (κ × Finset V) :=
    (Finset.univ.sigma M).map
      ⟨fun x ↦ (x.1, x.2), fun a b h ↦ by cases a; cases b; cases h; rfl⟩
  have hedgeSet_eq : (edgeFin : Set (κ × Finset V)) = E(G) := by
    ext ⟨t, s⟩
    simp only [edgeFin, G, matchingMultigraph, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨a, b⟩, hb, heq⟩ ↦ by cases heq; exact hb, fun hs ↦ ⟨⟨t, s⟩, hs, rfl⟩⟩
  have hEcard : (E(G).ncard : ℝ) = ∑ t : κ, ((M t).card : ℝ) := by
    rw [← hedgeSet_eq, Set.ncard_coe_finset]
    simp [edgeFin, Finset.card_sigma, Nat.cast_sum]
  let col : G.EdgeColoring κ :=
    Graph.EdgeColoring.mk (fun p ↦ p.val.1) fun p q x hpq hpx hqx hcol ↦ by
      obtain ⟨y, hp_mem, _, hp_pair⟩ := hpx
      obtain ⟨z, hq_mem, _, hq_pair⟩ := hqx
      have hx_p : x ∈ p.val.2 := hp_pair ▸ Finset.mem_insert_self x {y}
      have hx_q : x ∈ q.val.2 := hq_pair ▸ Finset.mem_insert_self x {z}
      have hq_mem' : q.val.2 ∈ M p.val.1 := hcol ▸ hq_mem
      have hs_eq : p.val.2 = q.val.2 := by
        by_contra hne_s
        have hdis := hdisj p.val.1 hp_mem hq_mem' hne_s
        exact Finset.disjoint_left.mp hdis hx_p hx_q
      exact hpq (Subtype.ext (Prod.ext hcol hs_eq))
  have hcol_apply : ∀ p : E(G), col p = p.val.1 :=
    fun p ↦ congrFun (Graph.EdgeColoring.coe_mk _ _) p
  have hnG : 3 ≤ V(G).ncard := hVcard.symm ▸ hn
  have hcardG : c₀ * (V(G).ncard : ℝ) * Real.log (V(G).ncard : ℝ) *
      Real.log (Real.log (V(G).ncard : ℝ)) ≤ (E(G).ncard : ℝ) := by
    rwa [hVcard, hEcard]
  obtain ⟨u, wlk, hwlkC, hwlkR⟩ :=
    PaperLib.Graph.hasRainbowCycle_iff.mp (graph_hasRainbowCycle_of_fin_bound hb G hnG col hcardG)
  let L : List E(G) := wlk.edgesAttach
  have hlen2 : 2 ≤ L.length := by
    have hwlen : 2 ≤ wlk.length := by
      cases wlk with
      | nil => exact (hwlkC.not_nil Graph.Walk.Nil.nil).elim
      | cons p₁ h₁ rest =>
        cases rest with
        | nil => exact (h₁.ne rfl).elim
        | cons p₂ h₂ tail => simp
    have hLlen : L.length = wlk.length := by
      have hun := congrArg List.length wlk.edgesAttach_unattach
      rw [List.length_unattach, Graph.Walk.length_edges] at hun
      exact hun
    omega
  let C : List κ := L.map col
  have hC_nodup : C.Nodup := PaperLib.Graph.Walk.isRainbow_iff.mp hwlkR
  let S : Finset κ := C.toFinset
  have hScard : 2 ≤ S.card := by
    rw [List.toFinset_card_of_nodup hC_nodup]
    simpa [C] using hlen2
  let e : κ → Finset V := fun t ↦
    if ht : ∃ p ∈ L, col p = t then (Classical.choose ht).val.2 else ∅
  have he_mem : ∀ t ∈ S, e t ∈ M t := by
    intro t htS
    have htC : t ∈ C := List.mem_toFinset.mp htS
    obtain ⟨p, hpL, hpt⟩ := List.mem_map.mp htC
    have hex : ∃ q ∈ L, col q = t := ⟨p, hpL, hpt⟩
    have hspec := Classical.choose_spec hex
    have hmemE : (Classical.choose hex).val ∈ E(G) := (Classical.choose hex).property
    have hmemM : (Classical.choose hex).val.2 ∈ M (Classical.choose hex).val.1 := hmemE
    rw [← hcol_apply (Classical.choose hex), hspec.2] at hmemM
    have he_eq : e t = (Classical.choose hex).val.2 := dite_eq_left_of_eq_true (eq_true hex)
    rwa [he_eq]
  have he_on_L : ∀ p ∈ L, e (col p) = ((G.edgeEnds p).map Subtype.val).toFinset := by
    intro p hpL
    have hex : ∃ q ∈ L, col q = col p := ⟨p, hpL, rfl⟩
    have hspec := Classical.choose_spec hex
    have hqp : Classical.choose hex = p := eq_of_nodup_map hC_nodup hspec.1 hpL hspec.2
    have he_val : e (col p) = p.val.2 :=
      (dite_eq_left_of_eq_true (eq_true hex)).trans (congrArg (fun q : E(G) ↦ q.val.2) hqp)
    obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet p.property
    have hends : G.edgeEnds p = s(⟨x, hlink.left_mem⟩, ⟨y, hlink.right_mem⟩) :=
      (G.edgeEnds_eq_iff_isLink p ⟨x, hlink.left_mem⟩ ⟨y, hlink.right_mem⟩).mpr hlink
    have hpair : p.val.2 = {x, y} := hlink.2.2
    rw [he_val, hpair, hends]
    ext z
    simp [Sym2.mem_toFinset]
  have hmap_eq : C.map e = L.map (fun p ↦ ((G.edgeEnds p).map Subtype.val).toFinset) := by
    simp only [C, List.map_map]
    exact List.map_congr_left he_on_L
  have hfold : S.fold symmDiff ∅ e = ∅ := by
    rw [fold_toFinset_of_nodup symmDiff ∅ e hC_nodup, hmap_eq]
    exact PaperLib.Graph.Walk.foldr_symmDiff_edgeEnds_closed wlk
  exact ⟨S, e, hScard, he_mem, hfold⟩

end Helpers

/-! ### Alon–Bucić–Sauermann–Zakharov–Zamir Rainbow Cycle Theorem and Corollaries -/

namespace SimpleGraph

/-- **Alon–Bucić–Sauermann–Zakharov–Zamir rainbow cycle theorem** (monomorphic form; Alon, Bucić,
Sauermann, Zakharov, and Zamir, *Proc. London Math. Soc.* (3) 130 (2025), e70010, Theorem 1.1):
there exists an absolute constant $c_0 \ge 1$ such that for every integer $n \ge 3$, every simple
graph `G : SimpleGraph (Fin n)` with at least $c_0 n \log n \log \log n$ edges and every proper
edge coloring `c : G.EdgeLabeling (Fin (n * n))` contain a rainbow cycle. -/
public theorem exists_abszz_rainbowCycle_constant :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧
      ∀ ⦃n : ℕ⦄, 3 ≤ n →
        ∀ (G : SimpleGraph (Fin n)) (c : G.EdgeLabeling (Fin (n * n))),
          G.IsProperEdgeColoring c →
          c₀ * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
            (G.edgeSet.ncard : ℝ) →
          PaperLib.SimpleGraph.HasRainbowCycle G c := by
  classical
  let M₀ : ℝ := Real.exp (Real.exp 10)
  let N₀ : ℝ := Real.exp (Real.exp M₀)
  let c₀ : ℝ := max (2 * 10 ^ 7) (N₀ ^ 2 / (3 * Real.log 3 * Real.log (Real.log 3)) + 1)
  refine ⟨c₀, le_trans (by norm_num : (1 : ℝ) ≤ 2 * 10 ^ 7) (le_max_left _ _), ?_⟩
  intro n hn3 G c hc hedge
  have hexp1_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have h1_lt_log3 : 1 < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp1_lt3
    rwa [Real.log_exp] at h
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos h1_lt_log3
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog3_le : Real.log 3 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge3
  have hll3_le : Real.log (Real.log 3) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by linarith) hlog3_le
  have hncard_eq_finset : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have hncard_le_sq : G.edgeSet.ncard ≤ n * n := by
    have heq_f : G.edgeSet.ncard = Fintype.card G.edgeSet := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [heq_f]
    exact card_edgeSet_le_mul_fin G
  rcases lt_or_ge (n : ℝ) N₀ with hn_lt | hn_ge
  · exfalso
    have hedge_lt : (G.edgeSet.ncard : ℝ) < N₀ ^ 2 := by
      have h1 : (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hncard_le_sq
      have h2 : (n : ℝ) * (n : ℝ) < N₀ * N₀ :=
        mul_lt_mul'' hn_lt hn_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith
    have hden3_pos : 0 < 3 * Real.log 3 * Real.log (Real.log 3) := by positivity
    have hc₀_r : N₀ ^ 2 / (3 * Real.log 3 * Real.log (Real.log 3)) + 1 ≤ c₀ := le_max_right _ _
    have hc₀_pos : 0 ≤ c₀ := le_trans (by norm_num) (le_max_left _ _)
    have hprod3_le : 3 * Real.log 3 * Real.log (Real.log 3) ≤
        (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      have hm1 : 3 * Real.log 3 ≤ (n : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul hn_ge3 hlog3_le (by linarith) (by positivity)
      exact mul_le_mul hm1 hll3_le hll3_pos.le (by positivity)
    have hlhs_gt : N₀ ^ 2 < c₀ * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      calc N₀ ^ 2
          < N₀ ^ 2 + 3 * Real.log 3 * Real.log (Real.log 3) := by linarith
        _ = (N₀ ^ 2 / (3 * Real.log 3 * Real.log (Real.log 3)) + 1) *
              (3 * Real.log 3 * Real.log (Real.log 3)) := by
            field_simp [hden3_pos.ne']
        _ ≤ c₀ * (3 * Real.log 3 * Real.log (Real.log 3)) :=
            mul_le_mul_of_nonneg_right hc₀_r hden3_pos.le
        _ ≤ c₀ * ((n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod3_le hc₀_pos
        _ = c₀ * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by ring
    linarith
  · have hc₀_l : (2 * 10 ^ 7 : ℝ) ≤ c₀ := le_max_left _ _
    have hlhs_pos : 0 < c₀ * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      have : 0 < c₀ := lt_of_lt_of_le (by norm_num) hc₀_l
      have : 0 < Real.log (n : ℝ) := by linarith
      have : 0 < Real.log (Real.log (n : ℝ)) := by linarith
      positivity
    have hed_ne : G.edgeFinset.Nonempty := by
      apply Finset.card_pos.mp
      have hpos_r : (0 : ℝ) < (#G.edgeFinset : ℝ) := by
        rw [← hncard_eq_finset]
        exact lt_of_lt_of_le hlhs_pos hedge
      exact_mod_cast hpos_r
    have hdG_ge : (4 * 10 ^ 7 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        G.avgDegree := by
      have hc_mul := G.card_mul_avgDegree
      rw [Fintype.card_fin] at hc_mul
      have hhand : (∑ v : Fin n, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      rw [hhand, ← hncard_eq_finset] at hc_mul
      have hprod_ge : (n : ℝ) *
            ((4 * 10 ^ 7 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
          (n : ℝ) * G.avgDegree := by
        have h1 : (2 * 10 ^ 7 : ℝ) * ((n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
            c₀ * ((n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hc₀_l (by
            have : 0 < Real.log (n : ℝ) := by linarith
            have : 0 < Real.log (Real.log (n : ℝ)) := by linarith
            positivity)
        linarith
      exact le_of_mul_le_mul_left hprod_ge (by positivity)
    obtain ⟨S, hS2, hH_exp, -, hH_deg⟩ := exists_isRobustSublinearExpander_induce G hed_ne
    rw [Fintype.card_fin] at hH_deg
    let H := G.induce (S : Set (Fin n))
    let m : ℕ := #S
    have hm_card : Fintype.card (S : Set (Fin n)) = m := Fintype.card_coe S
    have hm_le_n : m ≤ n := by
      have := Finset.card_le_univ S
      rwa [Fintype.card_fin] at this
    have hdH_le_m : H.avgDegree ≤ (m : ℝ) := by
      have hc_H := H.card_mul_avgDegree
      rw [hm_card] at hc_H
      have hsum_ub : (∑ v : (S : Set (Fin n)), (H.degree v : ℝ)) ≤ (m : ℝ) * (m : ℝ) := by
        calc (∑ v : (S : Set (Fin n)), (H.degree v : ℝ))
            ≤ ∑ _v : (S : Set (Fin n)), (m : ℝ) := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hdeg : H.degree v ≤ m := by
                rw [← hm_card]
                exact Finset.card_le_univ _
              exact_mod_cast hdeg
          _ = (m : ℝ) * (m : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, hm_card, nsmul_eq_mul]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      exact le_of_mul_le_mul_left (hc_H.trans_le hsum_ub) hm_pos
    have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
        by_contra hge
        push Not at hge
        have hsq : (4 : ℝ) ≤ Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        rw [← Real.exp_add, (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)] at hsq
        linarith
      have h := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_half
      rwa [Real.log_exp] at h
    have hlogm_ge : (1 / 2 : ℝ) < Real.log (m : ℝ) :=
      lt_of_lt_of_le hlog2_gt_half (Real.log_le_log two_pos (by exact_mod_cast hS2))
    have hdH_lb : ((4 / 3 : ℝ) * 10 ^ 7) * Real.log (m : ℝ) * Real.log (Real.log (n : ℝ)) ≤
        H.avgDegree := by
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      calc ((4 / 3 : ℝ) * 10 ^ 7) * Real.log (m : ℝ) * Real.log (Real.log (n : ℝ))
          = (1 / 3) * (Real.log (m : ℝ) / Real.log (n : ℝ)) *
              ((4 * 10 ^ 7 : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
            field_simp [hlogn_pos.ne']
        _ ≤ (1 / 3) * (Real.log (m : ℝ) / Real.log (n : ℝ)) * G.avgDegree :=
            mul_le_mul_of_nonneg_left hdG_ge (by positivity)
        _ ≤ H.avgDegree := hH_deg
    have hlln_ge_M₀ : M₀ ≤ Real.log (Real.log (n : ℝ)) := by
      have h1 : Real.exp M₀ ≤ Real.log (n : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hn_ge
        rwa [Real.log_exp] at h
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hm_ge_M₀ : M₀ ≤ (m : ℝ) := by
      have hM₀_pos : 0 < M₀ := Real.exp_pos _
      have h1 : M₀ ≤ ((4 / 3 : ℝ) * 10 ^ 7 * Real.log (m : ℝ)) * Real.log (Real.log (n : ℝ)) := by
        have hcoef : 1 ≤ (4 / 3 : ℝ) * 10 ^ 7 * Real.log (m : ℝ) := by linarith
        calc M₀ = 1 * M₀ := (one_mul _).symm
          _ ≤ ((4 / 3 : ℝ) * 10 ^ 7 * Real.log (m : ℝ)) * Real.log (Real.log (n : ℝ)) :=
            mul_le_mul hcoef hlln_ge_M₀ hM₀_pos.le (by linarith)
      linarith
    have hllm_ge10 : 10 ≤ Real.log (Real.log (Fintype.card (S : Set (Fin n)) : ℝ)) := by
      rw [hm_card]
      have h1 : Real.exp 10 ≤ Real.log (m : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hm_ge_M₀
        rwa [Real.log_exp] at h
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hdH_target : (10 ^ 7 : ℝ) * Real.log (Fintype.card (S : Set (Fin n)) : ℝ) *
        Real.log (Real.log (Fintype.card (S : Set (Fin n)) : ℝ)) ≤ H.avgDegree := by
      rw [hm_card]
      have hlogm_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm_le_n)
      have hllm_le : Real.log (Real.log (m : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log (by linarith) hlogm_le
      have hllm_pos : 0 ≤ Real.log (Real.log (m : ℝ)) := by
        rw [hm_card] at hllm_ge10
        linarith
      calc (10 ^ 7 : ℝ) * Real.log (m : ℝ) * Real.log (Real.log (m : ℝ))
          ≤ ((4 / 3 : ℝ) * 10 ^ 7) * Real.log (m : ℝ) * Real.log (Real.log (n : ℝ)) := by
            have hm1 : (10 ^ 7 : ℝ) * Real.log (m : ℝ) ≤
                ((4 / 3 : ℝ) * 10 ^ 7) * Real.log (m : ℝ) := by linarith
            exact mul_le_mul hm1 hllm_le hllm_pos (by positivity)
        _ ≤ H.avgDegree := hdH_lb
    let emb : H →g G := { toFun := Subtype.val, map_rel' := id }
    have hcH : H.IsProperEdgeColoring (c.pullback emb) :=
      hc.pullback_of_injective emb Subtype.val_injective
    exact (hH_exp.hasRainbowCycle_of_avgDegree_ge hllm_ge10 hdH_target hcH).map_of_injective
      Subtype.val_injective

/-- **Universe-polymorphic Alon–Bucić–Sauermann–Zakharov–Zamir theorem for simple graphs**: there
exists an absolute constant $c_0 \ge 1$ such that for every finite vertex type `V` with
`3 ≤ Fintype.card V`, every simple graph `G : SimpleGraph V`, and every proper edge coloring
`c : G.EdgeLabeling α` into an arbitrary color type `α`, if `G` has at least
$c_0 |V| \log |V| \log \log |V|$ edges, then `G` contains a rainbow cycle. -/
public theorem exists_abszz_hasRainbowCycle :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧
      ∀ {V : Type u} {α : Type w} [Fintype V],
        3 ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) (c : G.EdgeLabeling α),
          G.IsProperEdgeColoring c →
          c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) *
            Real.log (Real.log (Fintype.card V : ℝ)) ≤ (G.edgeSet.ncard : ℝ) →
          PaperLib.SimpleGraph.HasRainbowCycle G c := by
  obtain ⟨c₀, hc₀, hb⟩ := exists_abszz_rainbowCycle_constant
  exact ⟨c₀, hc₀, fun hn G c hproper hcard ↦
    simpleGraph_hasRainbowCycle_of_fin_bound hb hn G c hproper hcard⟩

end SimpleGraph

namespace Graph

/-- **Alon–Bucić–Sauermann–Zakharov–Zamir theorem for loopless multigraphs**: there exists an
absolute constant $c_0 \ge 1$ such that for every loopless multigraph `G : Graph V E` with finite
vertex set satisfying `3 ≤ V(G).ncard` and every proper multigraph edge coloring
`c : G.EdgeColoring α`, if `E(G)` has at least $c_0 |V(G)| \log |V(G)| \log \log |V(G)|$ edges,
then `G` contains a rainbow cycle (of length $2$ when parallel edges are present, or of length at
least $3$ when `G` is simple). -/
public theorem exists_abszz_hasRainbowCycle :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧
      ∀ {V : Type u} {E : Type v} {α : Type w} (G : Graph V E)
        [G.Loopless] [Finite V(G)],
        3 ≤ V(G).ncard →
        ∀ (c : G.EdgeColoring α),
          c₀ * (V(G).ncard : ℝ) * Real.log (V(G).ncard : ℝ) *
            Real.log (Real.log (V(G).ncard : ℝ)) ≤ (E(G).ncard : ℝ) →
          PaperLib.Graph.HasRainbowCycle G c := by
  obtain ⟨c₀, hc₀, hb⟩ := SimpleGraph.exists_abszz_rainbowCycle_constant
  exact ⟨c₀, hc₀, fun G _ _ hn c hcard ↦
    graph_hasRainbowCycle_of_fin_bound hb G hn c hcard⟩

end Graph

namespace SimpleGraph

/-- **Rainbow even-cover corollary for indexed $2$-uniform matchings**: there exists an absolute
constant $c_0 \ge 1$ such that for every finite vertex set `V` with `3 ≤ Fintype.card V` and every
finite family `M : κ → Finset (Finset V)` of pairwise disjoint $2$-element subsets of `V` whose
sizes satisfy `c₀ |V| log |V| log log |V| ≤ ∑ t, (M t).card`, there exist a subset `S : Finset κ`
of size at least $2$ and a choice `e : κ → Finset V` with `e t ∈ M t` for all `t ∈ S` whose
symmetric difference `S.fold symmDiff ∅ e` is empty. -/
public theorem exists_abszz_rainbow_even_cover :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧
      ∀ {V : Type u} {κ : Type w} [Fintype V] [DecidableEq V] [Fintype κ],
        3 ≤ Fintype.card V →
        ∀ (M : κ → Finset (Finset V)),
          (∀ t, ∀ e ∈ M t, e.card = 2) →
          (∀ t, (M t : Set (Finset V)).PairwiseDisjoint id) →
          c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) *
            Real.log (Real.log (Fintype.card V : ℝ)) ≤ ∑ t : κ, ((M t).card : ℝ) →
          ∃ (S : Finset κ) (e : κ → Finset V),
            2 ≤ S.card ∧ (∀ t ∈ S, e t ∈ M t) ∧ S.fold symmDiff ∅ e = ∅ := by
  obtain ⟨c₀, hc₀, hb⟩ := exists_abszz_rainbowCycle_constant
  exact ⟨c₀, hc₀, fun hn M hcard2 hdisj hsum ↦
    rainbow_even_cover_of_fin_bound hb hn M hcard2 hdisj hsum⟩

end SimpleGraph
