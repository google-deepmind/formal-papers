/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.InfiniteEulerian.Basic

/-!
# Trail-Chain Limits, Bi-Infinite Splicing, and Absorption for Infinite Multigraphs

This module establishes the foundational combinatorial lemmas used to construct infinite Eulerian
trails on connected multigraphs `Graph α β`:

1. **Trail-chain limits and bi-infinite splicing**:
   `Graph.chainWalk`, `Graph.chainWalk_edges_mono`, `Graph.exists_oneWay_of_chain`, and
   `Graph.hasTwoWayEulerianTrail_of_splice`.
2. **Finite-component absorption and one-ended parity pairing**:
   `Graph.exists_connected_edgeInduce_superset`, `Graph.absorbFiniteSet`,
   `Graph.absorbFiniteSet_props`, `Graph.edgeCompl_absorbFiniteSet_of_oneEnded`,
   `Graph.prepare_oneEnded_cut`, and `Graph.exists_even_eulerianCircuit_step`, together with
   graph-complement incidence and parity helpers (`Graph.mem_vertexSet_of_odd_degree`,
   `Graph.inc_of_inc_super`, `Graph.disjoint_edgeSet_of_disjoint_vertexSet`,
   `Graph.le_edgeCompl_of_edgeSet_subset`, `Graph.sdiff_union_eq_sdiff_edgeCompl`,
   `Graph.edgeInduce_mono_of_subset`, `Graph.finite_setOf_mem_edges`,
   `Graph.degree_edgeCompl_add_degree_edgeInduce`, `Graph.finite_incidenceSet_edgeCompl_iff`,
   `Graph.degree_edgeInduce_eq_of_notMem_edgeCompl`, `Graph.odd_degree_set_of_isPath`,
   `Graph.degree_eq_of_incidenceSet_eq`, and `Graph.infinite_edgeSet_of_edgeEndCount_eq_one`).

## Main declarations

* `Graph.chainWalk`, `Graph.chainWalk_zero`, `Graph.chainWalk_succ`,
  `Graph.chainWalk_edges_mono`, `Graph.exists_oneWay_of_chain`: passing from an unbounded chain
  of edge-disjoint finite trail extensions to an `ℕ`-indexed injective edge-covering trail.
* `Graph.hasTwoWayEulerianTrail_of_splice`: splicing two one-way tails and a finite middle trail
  into a `ℤ`-indexed two-way infinite Eulerian trail.
* `Graph.absorbFiniteSet`, `Graph.absorbFiniteSet_props`,
  `Graph.edgeCompl_absorbFiniteSet_of_oneEnded`, `Graph.prepare_oneEnded_cut`,
  `Graph.exists_even_eulerianCircuit_step`: absorbing finite components of `G - F₀`, pairing
  boundary odd-degree vertices along paths in one-ended complements, and extracting closed Eulerian
  circuits capturing prescribed edges.

## References

* Nicanor Carrasco-Vargas, Valentino Delle Rose, Cristóbal Rojas, *Paths, Ends and The
  Separation Problem for Infinite Graphs*, arXiv:2409.03113 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set Function
open scoped Graph SimpleGraph Sym2

universe u v

namespace Graph

/-! ### 1. Growing Trail Chains and Bi-Infinite Splicing -/

variable {α : Type u} {β : Type v}

private theorem getElem_zero_support {G : Graph α β} {x y : α} (p : G.Walk x y) :
    p.support[0]'(by rw [p.length_support]; omega) = x := by
  cases p <;> simp [Walk.support_nil, Walk.support_cons]

private theorem getElem_length_support {G : Graph α β} {x y : α} (p : G.Walk x y) :
    p.support[p.length]'(by rw [p.length_support]; omega) = y := by
  induction p with
  | nil => simp [Walk.length_nil, Walk.support_nil]
  | cons _ _ _ ih =>
    simp only [Walk.length_cons, Walk.support_cons, List.getElem_cons_succ]
    exact ih

private theorem isLink_edges_getElem_support {G : Graph α β} {x y : α} (p : G.Walk x y)
    {n : ℕ} (hn : n < p.length) :
    G.IsLink (p.edges[n]'(p.length_edges ▸ hn)) (p.support[n]'(by rw [p.length_support]; omega))
      (p.support[n + 1]'(by rw [p.length_support]; omega)) := by
  induction p generalizing n with
  | nil => simp [Walk.length_nil] at hn
  | cons _ h _ ih =>
    cases n with
    | zero =>
      simpa only [Walk.edges_cons, Walk.support_cons, List.getElem_cons_zero,
        List.getElem_cons_succ, getElem_zero_support] using h
    | succ n =>
      simp only [Walk.length_cons] at hn
      simpa only [Walk.edges_cons, Walk.support_cons, List.getElem_cons_succ] using ih (by omega)

/-- Concatenation of the first `k` step walks `step 0, ..., step (k - 1)` from `z 0` to `z k`. -/
@[expose] def chainWalk {G : Graph α β} {z : ℕ → α}
    (step : ∀ k : ℕ, G.Walk (z k) (z (k + 1))) : (k : ℕ) → G.Walk (z 0) (z k)
  | 0 => .nil
  | k + 1 => (chainWalk step k).append (step k)

@[simp] theorem chainWalk_zero {G : Graph α β} {z : ℕ → α}
    (step : ∀ k : ℕ, G.Walk (z k) (z (k + 1))) : chainWalk step 0 = .nil := (rfl)

@[simp] theorem chainWalk_succ {G : Graph α β} {z : ℕ → α}
    (step : ∀ k : ℕ, G.Walk (z k) (z (k + 1))) (k : ℕ) :
    chainWalk step (k + 1) = (chainWalk step k).append (step k) := (rfl)

private theorem chainWalk_mono_and_prefix {G : Graph α β} {z : ℕ → α}
    (step : ∀ k : ℕ, G.Walk (z k) (z (k + 1))) {k m : ℕ} (hkm : k ≤ m) :
    (chainWalk step k).length ≤ (chainWalk step m).length ∧
      (∀ (n : ℕ) (hn : n < (chainWalk step k).length) (hm : n < (chainWalk step m).length),
        (chainWalk step m).edges[n]'((chainWalk step m).length_edges ▸ hm) =
          (chainWalk step k).edges[n]'((chainWalk step k).length_edges ▸ hn)) ∧
      (∀ (n : ℕ) (hn : n ≤ (chainWalk step k).length) (hm : n ≤ (chainWalk step m).length),
        (chainWalk step m).support[n]'(by rw [(chainWalk step m).length_support]; omega) =
          (chainWalk step k).support[n]'(by rw [(chainWalk step k).length_support]; omega)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => exact ⟨le_rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | succ d ih =>
    obtain ⟨hle, hed, hsup⟩ := ih (Nat.le_add_right k d)
    rw [show k + (d + 1) = (k + d) + 1 by omega]
    have hle' : (chainWalk step (k + d)).length ≤ (chainWalk step ((k + d) + 1)).length := by
      rw [chainWalk_succ, Walk.length_append]; omega
    refine ⟨hle.trans hle', fun n hn hm ↦ ?_, fun n hn hm ↦ ?_⟩
    · have h1 : (chainWalk step ((k + d) + 1)).edges[n]'(
          (chainWalk step ((k + d) + 1)).length_edges ▸ hm) =
          (chainWalk step (k + d)).edges[n]'(
            (chainWalk step (k + d)).length_edges ▸ lt_of_lt_of_le hn hle) := by
        simp only [chainWalk_succ, Walk.edges_append]; exact List.getElem_append_left _
      exact h1.trans (hed n hn (lt_of_lt_of_le hn hle))
    · have h1 : (chainWalk step ((k + d) + 1)).support[n]'(
          by rw [(chainWalk step ((k + d) + 1)).length_support]; omega) =
          (chainWalk step (k + d)).support[n]'(
            by rw [(chainWalk step (k + d)).length_support]; omega) := by
        simp only [chainWalk_succ, Walk.support_append]; exact List.getElem_append_left _
      exact h1.trans (hsup n hn (hn.trans hle))

/-- Monotonicity of traversed edge sets along `chainWalk step`. -/
theorem chainWalk_edges_mono {G : Graph α β} {z : ℕ → α}
    (step : ∀ k : ℕ, G.Walk (z k) (z (k + 1))) {k m : ℕ} (hkm : k ≤ m) :
    {e | e ∈ (chainWalk step k).edges} ⊆ {e | e ∈ (chainWalk step m).edges} := fun _ hx ↦ by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hp := chainWalk_mono_and_prefix step hkm
  have hi' : i < (chainWalk step k).length := (chainWalk step k).length_edges ▸ hi
  rw [← hp.2.1 i hi' (lt_of_lt_of_le hi' hp.1)]; exact List.getElem_mem _

/-- Passing from an unbounded chain of finite trails `chainWalk step k` to an `ℕ`-indexed
edge-injective trail starting at `z 0` whose edge range is the union of all `chainWalk step k`
edge lists. -/
theorem exists_oneWay_of_chain {G : Graph α β} {z : ℕ → α}
    (step : ∀ k : ℕ, G.Walk (z k) (z (k + 1))) (htrail : ∀ k : ℕ, (chainWalk step k).IsTrail)
    (hunb : ∀ N : ℕ, ∃ K : ℕ, N < (chainWalk step K).length) :
    ∃ (v : ℕ → α) (e : ℕ → β), v 0 = z 0 ∧ (∀ n : ℕ, G.IsLink (e n) (v n) (v (n + 1))) ∧
      Function.Injective e ∧ Set.range e = ⋃ k : ℕ, {f | f ∈ (chainWalk step k).edges} := by
  classical
  let K : ℕ → ℕ := fun n ↦ (hunb n).choose
  have hK (n : ℕ) : n < (chainWalk step (K n)).length := (hunb n).choose_spec
  let v (n : ℕ) : α := (chainWalk step (K n)).support[n]'(
    by rw [(chainWalk step (K n)).length_support]; have := hK n; omega)
  let e (n : ℕ) : β := (chainWalk step (K n)).edges[n]'((chainWalk step (K n)).length_edges ▸ hK n)
  have hv_eq (n m : ℕ) (hm : n ≤ (chainWalk step m).length) :
      v n = (chainWalk step m).support[n]'(by rw [(chainWalk step m).length_support]; omega) := by
    have h1 := chainWalk_mono_and_prefix step (le_max_left (K n) m)
    have h2 := chainWalk_mono_and_prefix step (le_max_right (K n) m)
    exact (h1.2.2 n (le_of_lt (hK n)) ((le_of_lt (hK n)).trans h1.1)).symm.trans
      (h2.2.2 n hm (hm.trans h2.1))
  have he_eq (n m : ℕ) (hm : n < (chainWalk step m).length) :
      e n = (chainWalk step m).edges[n]'((chainWalk step m).length_edges ▸ hm) := by
    have h1 := chainWalk_mono_and_prefix step (le_max_left (K n) m)
    have h2 := chainWalk_mono_and_prefix step (le_max_right (K n) m)
    exact (h1.2.1 n (hK n) (lt_of_lt_of_le (hK n) h1.1)).symm.trans
      (h2.2.1 n hm (lt_of_lt_of_le hm h2.1))
  refine ⟨v, e, getElem_zero_support (chainWalk step (K 0)), fun n ↦ ?_, fun n₁ n₂ heq ↦ ?_, ?_⟩
  · let m := K (n + 1); have hm := hK (n + 1)
    rw [he_eq n m (Nat.lt_of_succ_lt hm), hv_eq n m (le_of_lt (Nat.lt_of_succ_lt hm)),
      hv_eq (n + 1) m (le_of_lt hm)]
    exact isLink_edges_getElem_support (chainWalk step m) (Nat.lt_of_succ_lt hm)
  · let m := max (K n₁) (K n₂)
    have hm₁ := lt_of_lt_of_le (hK n₁)
      (chainWalk_mono_and_prefix step (le_max_left (K n₁) (K n₂))).1
    have hm₂ := lt_of_lt_of_le (hK n₂)
      (chainWalk_mono_and_prefix step (le_max_right (K n₁) (K n₂))).1
    rw [he_eq n₁ m hm₁, he_eq n₂ m hm₂] at heq
    exact (((Walk.isTrail_def (chainWalk step m)).mp (htrail m)).getElem_inj_iff).mp heq
  · ext f; simp only [mem_range, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ ⟨K n, List.getElem_mem _⟩, fun ⟨m, hf⟩ ↦ ?_⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hf
    exact ⟨n, he_eq n m ((chainWalk step m).length_edges ▸ hn)⟩

/-- Splicing two edge-disjoint `ℕ`-indexed injective trails `(vL, eL)` from `x₀` and `(vR, eR)`
from `y₀` together with a finite trail `wMid` from `x₀` to `y₀` covering `E(G)` produces a
two-way (`ℤ`-indexed) infinite Eulerian trail of `G`. -/
theorem hasTwoWayEulerianTrail_of_splice {G : Graph α β} {x₀ y₀ : α}
    (wMid : G.Walk x₀ y₀) (hwMid : wMid.IsTrail) {vL vR : ℕ → α} {eL eR : ℕ → β}
    (hvL0 : vL 0 = x₀) (hlL : ∀ n : ℕ, G.IsLink (eL n) (vL n) (vL (n + 1)))
    (hinjL : Function.Injective eL) (hvR0 : vR 0 = y₀)
    (hlR : ∀ n : ℕ, G.IsLink (eR n) (vR n) (vR (n + 1))) (hinjR : Function.Injective eR)
    (hdLM : Disjoint (Set.range eL) {f | f ∈ wMid.edges})
    (hdMR : Disjoint {f | f ∈ wMid.edges} (Set.range eR))
    (hdLR : Disjoint (Set.range eL) (Set.range eR))
    (hcov : Set.range eL ∪ {f | f ∈ wMid.edges} ∪ Set.range eR = E(G)) :
    G.HasTwoWayEulerianTrail := by
  let L : ℕ := wMid.length
  let v : ℤ → α := fun n ↦
    if hneg : n < 0 then vL (-n).toNat
    else if hmid : n ≤ (L : ℤ) then wMid.support[n.toNat]'(by rw [wMid.length_support]; omega)
    else vR (n - (L : ℤ)).toNat
  let e : ℤ → β := fun n ↦
    if hneg : n < 0 then eL (-n - 1).toNat
    else if hmid : n < (L : ℤ) then wMid.edges[n.toNat]'(by rw [wMid.length_edges]; omega)
    else eR (n - (L : ℤ)).toNat
  have he_neg {n : ℤ} (hn : n < 0) : e n = eL (-n - 1).toNat := by simp [e, hn]
  have he_mid {n : ℤ} (h0 : ¬ n < 0) (hL : n < (L : ℤ)) :
      e n = wMid.edges[n.toNat]'(by rw [wMid.length_edges]; omega) := by simp [e, h0, hL]
  have he_ge {n : ℤ} (h0 : ¬ n < 0) (hL : ¬ n < (L : ℤ)) : e n = eR (n - (L : ℤ)).toNat := by
    simp [e, h0, hL]
  have hv_neg {n : ℤ} (hn : n < 0) : v n = vL (-n).toNat := by simp [v, hn]
  have hv_mid {n : ℤ} (h0 : ¬ n < 0) (hL : n ≤ (L : ℤ)) :
      v n = wMid.support[n.toNat]'(by rw [wMid.length_support]; omega) := by simp [v, h0, hL]
  have hv_gt {n : ℤ} (h0 : ¬ n < 0) (hL : ¬ n ≤ (L : ℤ)) : v n = vR (n - (L : ℤ)).toNat := by
    simp [v, h0, hL]
  have hlink (n : ℤ) : G.IsLink (e n) (v n) (v (n + 1)) := by
    by_cases hn1 : n + 1 < 0
    · rw [he_neg (by omega), hv_neg (by omega), hv_neg hn1,
        show (-n).toNat = (-(n + 1)).toNat + 1 by omega,
        show (-n - 1).toNat = (-(n + 1)).toNat by omega]
      exact (hlL _).symm
    · by_cases hn0 : n < 0
      · obtain rfl : n = -1 := by omega
        rw [he_neg (by omega), hv_neg (by omega), show (-1 + 1 : ℤ) = 0 by omega,
          hv_mid (by omega) (by omega)]
        simpa only [Int.reduceNeg, sub_self, Int.toNat_zero, Int.toNat_one, getElem_zero_support,
          ← hvL0] using (hlL 0).symm
      · by_cases hnL : n < (L : ℤ)
        · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn0)
          rw [he_mid hn0 hnL, hv_mid hn0 (le_of_lt hnL), hv_mid (by omega) (by omega)]
          exact isLink_edges_getElem_support wMid (by omega)
        · by_cases hnEqL : n = (L : ℤ)
          · subst hnEqL
            rw [he_ge (by omega) (lt_irrefl _), hv_mid (by omega) le_rfl,
              hv_gt (by omega) (by omega)]
            have h0 : wMid.support[(L : ℤ).toNat]'(by rw [wMid.length_support]; omega) = vR 0 := by
              simp only [Int.toNat_natCast, hvR0]; exact getElem_length_support wMid
            rw [h0, show ((L : ℤ) + 1 - (L : ℤ)).toNat = 1 by omega,
              show ((L : ℤ) - (L : ℤ)).toNat = 0 by omega]
            exact hlR 0
          · rw [he_ge hn0 hnL, hv_gt hn0 (by omega), hv_gt (by omega) (by omega),
              show (n + 1 - (L : ℤ)).toNat = (n - (L : ℤ)).toNat + 1 by omega]
            exact hlR _
  have hne_lt {a b : ℤ} (hab : a < b) (heq : e a = e b) : False := by
    by_cases ha0 : a < 0
    · by_cases hb0 : b < 0
      · rw [he_neg ha0, he_neg hb0] at heq; have := hinjL heq; omega
      · by_cases hbL : b < (L : ℤ)
        · rw [he_neg ha0, he_mid hb0 hbL] at heq
          exact Set.disjoint_left.mp hdLM ⟨_, rfl⟩ (heq ▸ List.getElem_mem _)
        · rw [he_neg ha0, he_ge hb0 hbL] at heq
          exact Set.disjoint_left.mp hdLR ⟨_, rfl⟩ ⟨_, heq.symm⟩
    · by_cases haL : a < (L : ℤ)
      · by_cases hbL : b < (L : ℤ)
        · rw [he_mid ha0 haL, he_mid (by omega) hbL] at heq
          have := (((Walk.isTrail_def wMid).mp hwMid).getElem_inj_iff).mp heq; omega
        · rw [he_mid ha0 haL, he_ge (by omega) hbL] at heq
          exact Set.disjoint_left.mp hdMR (List.getElem_mem _) ⟨_, heq.symm⟩
      · rw [he_ge ha0 haL, he_ge (by omega) (by omega)] at heq; have := hinjR heq; omega
  have hinj : Function.Injective e := fun n₁ n₂ heq ↦
    (lt_trichotomy n₁ n₂).elim (fun h ↦ (hne_lt h heq).elim)
      (·.elim id fun h ↦ (hne_lt h heq.symm).elim)
  have hrange : Set.range e = E(G) := by
    refine Subset.antisymm (fun _ ⟨n, hn⟩ ↦ hn ▸ (hlink n).edge_mem) (hcov ▸ ?_)
    rintro f ((⟨k, rfl⟩ | hfM) | ⟨k, rfl⟩)
    · exact ⟨-(k : ℤ) - 1, (he_neg (by omega)).trans (congrArg eL (by omega))⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfM
      have hiL : (i : ℤ) < (L : ℤ) := by rw [wMid.length_edges] at hi; exact_mod_cast hi
      exact ⟨(i : ℤ), (he_mid (by omega) hiL).trans (by simp)⟩
    · exact ⟨(L : ℤ) + k, (he_ge (by omega) (by omega)).trans (congrArg eR (by omega))⟩
  exact G.hasTwoWayEulerianTrail_def.mpr
    ⟨v, e, (G.isTwoWayEulerianTrail_def v e).mpr ⟨hlink, hinj, hrange⟩⟩

/-! ### 2. Finite-Component Absorption and One-Ended Parity Pairing -/

/-- Every vertex of odd degree in a multigraph `H` belongs to `V(H)`. -/
theorem mem_vertexSet_of_odd_degree {H : Graph α β} {x : α} (h : Odd (H.degree x)) :
    x ∈ V(H) := by
  by_contra hx; rw [H.degree_eq_zero_of_notMem hx] at h; exact Nat.not_odd_zero h

/-- Incidence of an edge `e ∈ E(H)` in a supergraph `G ≥ H` implies incidence in `H`. -/
theorem inc_of_inc_super {H G : Graph α β} (hle : H ≤ G) {e : β} {z : α}
    (heH : e ∈ E(H)) (hinc : G.Inc e z) : H.Inc e z := by
  obtain ⟨_, _, huw⟩ := H.exists_isLink_of_mem_edgeSet heH
  rcases hinc.eq_or_eq_of_isLink (huw.mono hle) with rfl | rfl <;>
    [exact huw.inc_left; exact huw.inc_right]

/-- Subgraphs `H₁, H₂ ≤ G` with disjoint vertex sets have disjoint edge sets. -/
theorem disjoint_edgeSet_of_disjoint_vertexSet {H₁ H₂ G : Graph α β}
    (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) (hd : Disjoint V(H₁) V(H₂)) : Disjoint E(H₁) E(H₂) :=
  Set.disjoint_left.mpr fun _ he₁ he₂ ↦
    let ⟨_, _, hl⟩ := H₁.exists_isLink_of_mem_edgeSet he₁
    Set.disjoint_left.mp hd hl.left_mem (inc_of_inc_super h₂ he₂ (hl.mono h₁).inc_left).vertex_mem

/-- Any active subgraph `K ≤ G` whose edge set avoids `F` satisfies `K ≤ G.edgeCompl F`. -/
theorem le_edgeCompl_of_edgeSet_subset {G K : Graph α β} (hKG : K ≤ G) {F : Set β}
    (hE : E(K) ⊆ E(G) \ F) (hAct : ∀ v ∈ V(K), ∃ e, K.Inc e v) : K ≤ G.edgeCompl F :=
  (Compatible.of_le_le hKG (G.edgeCompl_le F)).le_iff.mpr
    ⟨fun v hv ↦ let ⟨e, hi⟩ := hAct v hv
      (G.vertexSet_edgeCompl F).symm ▸
        ⟨hKG.vertexSet_mono hv, e, hi.mono hKG, (hE hi.edge_mem).2⟩,
     fun _ he ↦ (G.edgeSet_edgeCompl F).symm ▸ hE he⟩

/-- Edge-complement identity `(E(G) \ E(C)) ∪ F = E(G) \ E(C.edgeCompl F)` for `C ≤ G` and
`F ⊆ E(C)`. -/
theorem sdiff_union_eq_sdiff_edgeCompl {G C : Graph α β} (hle : C ≤ G) {F : Set β}
    (hFE : F ⊆ E(C)) : (E(G) \ E(C)) ∪ F = E(G) \ E(C.edgeCompl F) := by
  rw [edgeSet_edgeCompl]; ext f; simp only [mem_union, mem_sdiff]
  refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨h3, _⟩ ↦ h2 h3⟩)
    (fun hf ↦ ⟨hle.edgeSet_mono (hFE hf), fun ⟨_, h4⟩ ↦ h4 hf⟩), fun ⟨hfG, hfN⟩ ↦ ?_⟩
  by_cases hc : f ∈ E(C)
  · exact .inr (by by_contra hnf; exact hfN ⟨hc, hnf⟩)
  · exact .inl ⟨hfG, hc⟩

/-- Monotonicity of `C.edgeInduce` in the inducing edge set. -/
theorem edgeInduce_mono_of_subset {C : Graph α β} {F₁ F₂ : Set β} (h : F₁ ⊆ F₂) :
    C.edgeInduce F₁ ≤ C.edgeInduce F₂ :=
  (Compatible.of_le_le (C.edgeInduce_le F₁) (C.edgeInduce_le F₂)).le_iff.mpr
    ⟨fun _ hx ↦ let ⟨e, he, hi⟩ := (C.mem_vertexSet_edgeInduce_iff F₁).mp hx
      (C.mem_vertexSet_edgeInduce_iff F₂).mpr ⟨e, h he, hi⟩,
      by rw [edgeSet_edgeInduce, edgeSet_edgeInduce]; exact inter_subset_inter_right _ h⟩

/-- The set of edges traversed by a finite walk is finite. -/
theorem finite_setOf_mem_edges {G : Graph α β} {x y : α} (p : G.Walk x y) :
    {e | e ∈ p.edges}.Finite := by
  classical
  exact p.edges.toFinset.finite_toSet.subset fun _ hf ↦ List.mem_toFinset.mpr hf

private theorem even_of_add_eq_even {a b c : ℕ} (h : a + b = c) (hc : Even c) (hb : Even b) :
    Even a := by rcases hc with ⟨k₁, _⟩; rcases hb with ⟨k₂, _⟩; exact ⟨k₁ - k₂, by omega⟩

private theorem odd_of_add_eq_even {a b c : ℕ} (h : a + b = c) (hc : Even c) (hb : Odd b) :
    Odd a := by rcases hc with ⟨k₁, _⟩; rcases hb with ⟨k₂, _⟩; exact ⟨k₁ - k₂ - 1, by omega⟩

private theorem Connected.edgeCompl_empty {U : Graph α β} (hU : U.Connected)
    (hne : E(U).Nonempty) : U.edgeCompl ∅ = U := by
  refine (Compatible.of_le_le (U.edgeCompl_le ∅) le_rfl).ext ?_ (by simp)
  rw [vertexSet_edgeCompl_eq_activeVertexSet, deleteEdges_empty,
    hU.activeVertexSet_eq_vertexSet_of_nonempty_edgeSet hne]

private theorem reachable_edgeInduce_of_walk {C : Graph α β} {F : Set β} {a b : α}
    (p : C.Walk a b) (ha : a ∈ V(C.edgeInduce F)) (hp : ∀ e ∈ p.edges, e ∈ F) :
    ∀ z ∈ p.support, (C.edgeInduce F).Reachable a z := by
  induction p with
  | nil => intro z hz; rw [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact .refl ha
  | cons e he _ ih =>
    have hl := (C.edgeInduce_isLink F).mpr ⟨hp e (by simp), he⟩
    intro z hz; rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact .refl ha
    · exact hl.reachable.trans (ih hl.right_mem (fun f hf ↦ hp f (by simp [hf])) z hz)

/-- In a connected multigraph `C`, every finite nonempty edge set `F₀ ⊆ E(C)` extends to a finite
superset `F₁ ⊆ E(C)` whose induced subgraph `C.edgeInduce F₁` is connected. -/
theorem exists_connected_edgeInduce_superset {C : Graph α β} (hC : C.Connected)
    {F₀ : Set β} (hF₀E : F₀ ⊆ E(C)) (hF₀ : F₀.Finite) (hne : F₀.Nonempty) :
    ∃ F₁ : Set β, F₀ ⊆ F₁ ∧ F₁ ⊆ E(C) ∧ F₁.Finite ∧ (C.edgeInduce F₁).Connected := by
  classical
  obtain ⟨e₀, he₀F⟩ := hne
  obtain ⟨u₀, _, hu₀⟩ := C.exists_isLink_of_mem_edgeSet (hF₀E he₀F)
  have hex (e : F₀) : ∃ (x y : α) (_ : C.IsLink e.val x y) (_ : C.Walk u₀ x), True := by
    obtain ⟨x, y, hl⟩ := C.exists_isLink_of_mem_edgeSet (hF₀E e.property)
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp (hC.reachable hu₀.left_mem hl.left_mem)
    exact ⟨x, y, hl, p, trivial⟩
  let xOf (e : F₀) := (hex e).choose
  let hlOf (e : F₀) := (hex e).choose_spec.choose_spec.choose
  let pOf (e : F₀) := (hex e).choose_spec.choose_spec.choose_spec.choose
  let F₁ : Set β := F₀ ∪ ⋃ e : F₀, {f | f ∈ (pOf e).edges}
  have _ : Finite F₀ := hF₀.to_subtype
  have hF₁_fin : F₁.Finite := hF₀.union (finite_iUnion fun e ↦ finite_setOf_mem_edges (pOf e))
  have hF₁_sub : F₁ ⊆ E(C) :=
    union_subset hF₀E (iUnion_subset fun e _ hf ↦ (pOf e).edges_subset_edgeSet hf)
  have hu₀H : u₀ ∈ V(C.edgeInduce F₁) :=
    (C.mem_vertexSet_edgeInduce_iff F₁).mpr ⟨e₀, subset_union_left he₀F, hu₀.inc_left⟩
  have hreach (v : α) (hv : v ∈ V(C.edgeInduce F₁)) : (C.edgeInduce F₁).Reachable u₀ v := by
    obtain ⟨f, hfF₁, hinc⟩ := (C.mem_vertexSet_edgeInduce_iff F₁).mp hv
    rcases hfF₁ with hf₀ | hfP
    · let e : F₀ := ⟨f, hf₀⟩
      have hrx := reachable_edgeInduce_of_walk (pOf e) hu₀H
        (fun g hg ↦ mem_union_right _ (mem_iUnion.mpr ⟨e, hg⟩)) (xOf e) (pOf e).end_mem_support
      rcases hinc.eq_or_eq_of_isLink (hlOf e) with rfl | rfl
      · exact hrx
      · exact hrx.trans ((C.edgeInduce_isLink F₁).mpr ⟨subset_union_left hf₀, hlOf e⟩).reachable
    · obtain ⟨e, hfe⟩ := mem_iUnion.mp hfP; obtain ⟨w, hfw⟩ := hinc
      exact reachable_edgeInduce_of_walk (pOf e) hu₀H
        (fun g hg ↦ mem_union_right _ (mem_iUnion.mpr ⟨e, hg⟩)) v
        ((pOf e).mem_support_of_isLink_of_mem_edges hfw hfe)
  exact ⟨F₁, subset_union_left, hF₁_sub, hF₁_fin, connected_iff_forall_reachable.mpr
    ⟨⟨u₀, hu₀H⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩⟩

/-- Adjoining to `F₀` the edge sets of all finite-edge connected components of
`C.deleteEdges F₀`. -/
def absorbFiniteSet (C : Graph α β) (F₀ : Set β) : Set β :=
  F₀ ∪ ⋃ (D : (C.deleteEdges F₀).ConnectedComponent) (_ : E(D.val).Finite), E(D.val)

/-- Structural properties of `C.absorbFiniteSet F₀` on a connected multigraph `C` when `F₀ ⊆ E(C)`
is finite with connected induced subgraph `C.edgeInduce F₀`. -/
theorem absorbFiniteSet_props {C : Graph α β} (hC : C.Connected) {F₀ : Set β}
    (hF₀E : F₀ ⊆ E(C)) (hF₀ : F₀.Finite) (hConn₀ : (C.edgeInduce F₀).Connected) :
    let F₁ := absorbFiniteSet C F₀
    F₀ ⊆ F₁ ∧ F₁ ⊆ E(C) ∧ F₁.Finite ∧ (C.edgeInduce F₁).Connected ∧
      (∀ U : (C.deleteEdges F₀).ConnectedComponent, E(U.val).Infinite →
        ∀ z ∈ V(U.val), ∀ e ∈ F₁, C.Inc e z → e ∈ F₀) ∧
      E(C) \ F₁ =
        ⋃ U : {U : (C.deleteEdges F₀).ConnectedComponent // E(U.val).Infinite}, E(U.val.val) ∧
      V(C.edgeCompl F₁) =
        ⋃ U : {U : (C.deleteEdges F₀).ConnectedComponent // E(U.val).Infinite}, V(U.val.val) := by
  classical
  let F₁ := absorbFiniteSet C F₀
  have _ : Finite (C.deleteEdges F₀).ConnectedComponent :=
    hC.finite_connectedComponent_deleteEdges hF₀
  have hF₁_fin : F₁.Finite :=
    hF₀.union <| finite_iUnion fun D ↦ by by_cases hD : E(D.val).Finite <;> simp [hD]
  have hF₁_sub : F₁ ⊆ E(C) :=
    union_subset hF₀E <| iUnion₂_subset fun D _ ↦ D.property.le.edgeSet_mono.trans sdiff_subset
  have hConn₁ : (C.edgeInduce F₁).Connected := by
    obtain ⟨u₀, hu₀⟩ := hConn₀.nonempty
    have hle₀₁ : C.edgeInduce F₀ ≤ C.edgeInduce F₁ := edgeInduce_mono_of_subset subset_union_left
    have hu₀₁ : u₀ ∈ V(C.edgeInduce F₁) := hle₀₁.vertexSet_mono hu₀
    have htoF₀ {v b : α} (q : C.Walk v b) : v ∈ V(C.edgeInduce F₁) → b ∈ V(C.edgeInduce F₀) →
        ∃ z ∈ V(C.edgeInduce F₀), (C.edgeInduce F₁).Reachable v z := by
      induction q with
      | nil => exact fun hv hb ↦ ⟨_, hb, .refl hv⟩
      | @cons v _ _ e he _ ih =>
        intro hv hb
        by_cases hv₀ : v ∈ V(C.edgeInduce F₀)
        · exact ⟨v, hv₀, .refl hv⟩
        · obtain ⟨f, hfF₁, hfv⟩ := (C.mem_vertexSet_edgeInduce_iff F₁).mp hv
          have he_not₀ : e ∉ F₀ :=
            fun he₀ ↦ hv₀ ((C.mem_vertexSet_edgeInduce_iff F₀).mpr ⟨e, he₀, he.inc_left⟩)
          rcases hfF₁ with hf₀ | hfU
          · exact (hv₀ ((C.mem_vertexSet_edgeInduce_iff F₀).mpr ⟨f, hf₀, hfv⟩)).elim
          · obtain ⟨D, hDfin, hfD⟩ := mem_iUnion₂.mp hfU
            have hvD := (inc_of_inc_super (D.property.le.trans deleteEdges_le) hfD hfv).vertex_mem
            have heD := D.property.isClosedSubgraph.closed
              ((deleteEdges_inc ..).mpr ⟨he.inc_left, he_not₀⟩) hvD
            have hl₁ :=
              (C.edgeInduce_isLink F₁).mpr
                ⟨mem_union_right _ (mem_iUnion₂.mpr ⟨D, hDfin, heD⟩), he⟩
            obtain ⟨z, hz₀, hrz⟩ := ih hl₁.right_mem hb
            exact ⟨z, hz₀, hl₁.reachable.trans hrz⟩
    have hreach (v : α) (hv : v ∈ V(C.edgeInduce F₁)) : (C.edgeInduce F₁).Reachable u₀ v := by
      obtain ⟨_, ⟨q⟩⟩ := reachable_def.mp (hC.reachable ((C.edgeInduce_le F₁).vertexSet_mono hv)
        ((C.edgeInduce_le F₁).vertexSet_mono hu₀₁))
      obtain ⟨z, hz₀, hrz⟩ := htoF₀ q hv hu₀
      exact (hConn₀.reachable hu₀ hz₀ |>.mono hle₀₁).trans hrz.symm
    exact connected_iff_forall_reachable.mpr
      ⟨⟨u₀, hu₀₁⟩, fun x y hx hy ↦ (hreach x hx).symm.trans (hreach y hy)⟩
  have hincU (U : (C.deleteEdges F₀).ConnectedComponent) (hUinf : E(U.val).Infinite)
      (z : α) (hzU : z ∈ V(U.val)) (e : β) (heF₁ : e ∈ F₁) (hinc : C.Inc e z) : e ∈ F₀ := by
    rcases heF₁ with he₀ | heU
    · exact he₀
    · obtain ⟨D, hDfin, heD⟩ := mem_iUnion₂.mp heU
      have hzD := (inc_of_inc_super (D.property.le.trans deleteEdges_le) heD hinc).vertex_mem
      exact (hUinf ((ConnectedComponent.eq_of_mem_of_mem hzD hzU) ▸ hDfin)).elim
  have hEdges : E(C) \ F₁ =
      ⋃ U : {U : (C.deleteEdges F₀).ConnectedComponent // E(U.val).Infinite}, E(U.val.val) := by
    ext e; simp only [mem_sdiff, mem_iUnion]
    refine ⟨fun ⟨heC, heNot⟩ ↦ ?_, fun ⟨⟨U, hUinf⟩, heU⟩ ↦ ?_⟩
    · have heDel : e ∈ E(C.deleteEdges F₀) :=
        (edgeSet_deleteEdges C F₀).symm ▸ ⟨heC, fun h ↦ heNot (subset_union_left h)⟩
      obtain ⟨x, _, hxy⟩ := (C.deleteEdges F₀).exists_isLink_of_mem_edgeSet heDel
      let D := (C.deleteEdges F₀).connectedComponentOf x hxy.left_mem
      have heD := D.property.isClosedSubgraph.closed hxy.inc_left
        ((C.deleteEdges F₀).mem_vertexSet_connectedComponentOf_self hxy.left_mem)
      exact ⟨⟨D, fun hfin ↦ heNot (mem_union_right _ (mem_iUnion₂.mpr ⟨D, hfin, heD⟩))⟩, heD⟩
    · have heDel := (edgeSet_deleteEdges C F₀) ▸ U.property.le.edgeSet_mono heU
      obtain ⟨x, _, hxyU⟩ := U.val.exists_isLink_of_mem_edgeSet heU
      exact ⟨heDel.1, fun heF₁ ↦ heDel.2 (hincU U hUinf x hxyU.left_mem e heF₁
        ((hxyU.mono (U.property.le.trans deleteEdges_le)).inc_left))⟩
  have hVerts : V(C.edgeCompl F₁) =
      ⋃ U : {U : (C.deleteEdges F₀).ConnectedComponent // E(U.val).Infinite}, V(U.val.val) := by
    ext v; simp only [vertexSet_edgeCompl, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨_, e, hinc, heNot⟩ ↦ ?_, fun ⟨⟨U, hUinf⟩, hvU⟩ ↦ ?_⟩
    · obtain ⟨⟨U, hUinf⟩, heU⟩ :=
        mem_iUnion.mp ((Set.ext_iff.mp hEdges e).mp ⟨hinc.edge_mem, heNot⟩)
      exact ⟨⟨U, hUinf⟩, (inc_of_inc_super
          (U.property.le.trans deleteEdges_le) heU hinc).vertex_mem⟩
    · obtain ⟨e, heInc⟩ := mem_activeVertexSet_iff.mp
        ((U.property.connected.activeVertexSet_eq_vertexSet_of_nonempty_edgeSet hUinf.nonempty) ▸
            hvU)
      have heSdiff : e ∈ E(C) \ F₁ := hEdges.symm ▸ mem_iUnion.mpr ⟨⟨U, hUinf⟩, heInc.edge_mem⟩
      exact ⟨(U.property.le.trans deleteEdges_le).vertexSet_mono hvU, e,
        heInc.mono (U.property.le.trans deleteEdges_le), heSdiff.2⟩
  exact ⟨subset_union_left, hF₁_sub, hF₁_fin, hConn₁, hincU, hEdges, hVerts⟩

/-- When `C` is one-ended, `C.edgeCompl (absorbFiniteSet C F₀)` equals the unique infinite-edge
connected component of `C.deleteEdges F₀`, and remains connected, edge-infinite, and one-ended. -/
theorem edgeCompl_absorbFiniteSet_of_oneEnded {C : Graph α β} (hC : C.Connected)
    (hE : E(C).Infinite) (hend : C.edgeEndCount = 1) {F₀ : Set β}
    (hF₀E : F₀ ⊆ E(C)) (hF₀ : F₀.Finite) (hConn₀ : (C.edgeInduce F₀).Connected) :
    let F₁ := absorbFiniteSet C F₀
    ∃ U : (C.deleteEdges F₀).ConnectedComponent, E(U.val).Infinite ∧ C.edgeCompl F₁ = U.val ∧
      (C.edgeCompl F₁).Connected ∧ E(C.edgeCompl F₁).Infinite ∧
      (C.edgeCompl F₁).edgeEndCount = 1 := by
  obtain ⟨_, _, hF₁_fin, _, _, hEdges, hVerts⟩ := absorbFiniteSet_props hC hF₀E hF₀ hConn₀
  let F₁ := absorbFiniteSet C F₀
  have _ : Finite (C.deleteEdges F₀).ConnectedComponent :=
    hC.finite_connectedComponent_deleteEdges hF₀
  have hcard1 : ENat.card {D : (C.deleteEdges F₀).ConnectedComponent // E(D.val).Infinite} = 1 := by
    rw [← infCompCount_def]
    exact le_antisymm (hend ▸ C.infCompCount_le_edgeEndCount hF₀) (hC.one_le_infCompCount hE hF₀)
  obtain ⟨⟨U, hUinf⟩⟩ := (ENat.one_le_card_iff_nonempty _).mp (by rw [hcard1])
  have hnat1 : Nat.card {D : (C.deleteEdges F₀).ConnectedComponent // E(D.val).Infinite} = 1 := by
    rw [ENat.card_eq_coe_natCard] at hcard1; exact_mod_cast hcard1
  have _ : Subsingleton {D : (C.deleteEdges F₀).ConnectedComponent // E(D.val).Infinite} :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  have hEqU : C.edgeCompl F₁ = U.val := by
    refine (Compatible.of_le_le (C.edgeCompl_le F₁) (U.property.le.trans deleteEdges_le)).ext ?_ ?_
    · rw [hVerts]; ext v; simp only [mem_iUnion]
      exact ⟨fun ⟨D, hv⟩ ↦ (congrArg (fun X ↦ v ∈ V(X.val.val))
          (Subsingleton.elim D ⟨U, hUinf⟩)) ▸ hv,
        fun hv ↦ ⟨⟨U, hUinf⟩, hv⟩⟩
    · rw [edgeSet_edgeCompl, hEdges]; ext e; simp only [mem_iUnion]
      exact ⟨fun ⟨D, he⟩ ↦ (congrArg (fun X ↦ e ∈ E(X.val.val))
          (Subsingleton.elim D ⟨U, hUinf⟩)) ▸ he,
        fun he ↦ ⟨⟨U, hUinf⟩, he⟩⟩
  exact ⟨U, hUinf, hEqU, hEqU ▸ U.property.connected, hEqU ▸ hUinf,
    (C.edgeEndCount_edgeCompl hF₁_fin).trans hend⟩

/-- Additivity `(C.edgeCompl F).degree x + (C.edgeInduce F).degree x = C.degree x` for finite
`F` at every finite-incidence vertex `x`. -/
theorem degree_edgeCompl_add_degree_edgeInduce {C : Graph α β} {F : Set β}
    (hF : F.Finite) {x : α} (hx : (C.incidenceSet x).Finite) :
    (C.edgeCompl F).degree x + (C.edgeInduce F).degree x = C.degree x := by
  have hincH : ((C.edgeInduce F).incidenceSet x).Finite :=
    incidenceSet_edgeInduce_eq_inter C F x ▸ hF.subset inter_subset_right
  rw [degree_edgeCompl, (C.edgeInduce F).degree_eq_ncard_add_ncard hincH,
    incidenceSet_edgeInduce_eq_inter, loopSet_edgeInduce_eq_inter, ← Nat.add_assoc,
    C.degree_deleteEdges_add_ncard_inter F hx]

/-- A vertex `x` has finite incidence in `C.edgeCompl F` if and only if it has finite incidence
in `C`, provided `F` is finite. -/
theorem finite_incidenceSet_edgeCompl_iff {C : Graph α β} {F : Set β} (hF : F.Finite)
    (x : α) : ((C.edgeCompl F).incidenceSet x).Finite ↔ (C.incidenceSet x).Finite := by
  have hsdiff : (C.edgeCompl F).incidenceSet x = C.incidenceSet x \ F := by
    rw [incidenceSet_edgeCompl]; ext e; simp [mem_incidenceSet]
  rw [hsdiff]
  exact ⟨fun h ↦ (h.union (hF.subset inter_subset_right)).subset fun e he ↦ by
    by_cases heF : e ∈ F <;> [exact .inr ⟨he, heF⟩; exact .inl ⟨he, heF⟩], fun h ↦ h.sdiff⟩

/-- If `F` is finite and `x ∉ V(C.edgeCompl F)`, then `x` has finite incidence in `C` and
`(C.edgeInduce F).degree x = C.degree x`. -/
theorem degree_edgeInduce_eq_of_notMem_edgeCompl {C : Graph α β} {F : Set β}
    (hF : F.Finite) {x : α} (hxNot : x ∉ V(C.edgeCompl F)) :
    (C.incidenceSet x).Finite ∧ (C.edgeInduce F).degree x = C.degree x := by
  have hfin : (C.incidenceSet x).Finite := hF.subset fun e he ↦ by
    by_contra heF; have hinc := (C.mem_incidenceSet x e).mp he
    exact hxNot ((C.vertexSet_edgeCompl F).symm ▸ ⟨hinc.vertex_mem, e, hinc, heF⟩)
  have hadd := degree_edgeCompl_add_degree_edgeInduce (C := C) hF hfin
  rw [(C.edgeCompl F).degree_eq_zero_of_notMem hxNot, zero_add] at hadd; exact ⟨hfin, hadd⟩

private theorem odd_degree_set_of_isPath {G : Graph α β} {z₁ z₂ : α} (hz : z₁ ≠ z₂)
    {P : G.Walk z₁ z₂} (hP : P.IsPath) :
    {x : α | Odd ((G.edgeInduce {e | e ∈ P.edges}).degree x)} = {z₁, z₂} := by
  classical
  let EP : Set β := {e | e ∈ P.edges}
  have hEP_fin : EP.Finite := finite_setOf_mem_edges P
  let HP := G.edgeInduce EP
  let _ : Finite V(HP) := (G.finite_vertexSet_edgeInduce hEP_fin).to_subtype
  let _ : Finite E(HP) := (G.finite_edgeSet_edgeInduce hEP_fin).to_subtype
  have hmem (e : β) (he : e ∈ P.edges) : e ∈ E(HP) :=
    (G.edgeSet_edgeInduce EP).symm ▸ ⟨P.edges_subset_edgeSet he, he⟩
  let pHP : HP.Walk z₁ z₂ := P.transfer (G.edgeInduce_le EP) hmem
  have heul : pHP.IsEulerianTrail := pHP.isEulerianTrail_def.mpr
    ⟨(Walk.isTrail_transfer _ P hmem).mpr hP.isTrail, fun e he ↦ by
      rw [Walk.edges_transfer]; exact ((G.edgeSet_edgeInduce EP) ▸ he).2⟩
  ext x; rw [← ((HP.exists_isEulerianTrail_iff_of_ne hz).mp ⟨pHP, heul⟩).2]
  exact ⟨fun hodd ↦ ⟨mem_vertexSet_of_odd_degree hodd, hodd⟩, And.right⟩

/-- Subgraphs `H₁, H₂ ≤ G` with equal incidence sets at `z` have equal degrees at `z`. -/
theorem degree_eq_of_incidenceSet_eq {H₁ H₂ G : Graph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G)
    {z : α} (hinc : H₁.incidenceSet z = H₂.incidenceSet z) : H₁.degree z = H₂.degree z := by
  have hloop {H : Graph α β} (hle : H ≤ G) : H.loopSet z = G.loopSet z ∩ H.incidenceSet z := by
    ext e; simp only [mem_loopSet, mem_inter_iff, mem_incidenceSet, ← isLink_self_iff]
    refine ⟨fun h ↦ ⟨h.mono hle, h.inc_left⟩, fun ⟨hlG, _, hzw⟩ ↦ ?_⟩
    rcases (hzw.mono hle).right_eq_or_eq hlG with rfl | rfl <;> exact hzw
  rw [degree_def, degree_def, eDegree_def, eDegree_def, hloop h₁, hloop h₂, hinc]

/-- A multigraph with `G.edgeEndCount = 1` has infinite edge set. -/
theorem infinite_edgeSet_of_edgeEndCount_eq_one {G : Graph α β} (h : G.edgeEndCount = 1) :
    E(G).Infinite :=
  fun hf ↦ one_ne_zero (h.symm.trans (G.edgeEndCount_eq_zero_of_finite_edgeSet hf))

private theorem pair_step_in_oneEnded {G : Graph α β} {F : Set β} (hF : F.Finite)
    (hConnF : (G.edgeInduce F).Connected) {U : Graph α β} (hUle : U ≤ G.edgeCompl F)
    (hUconn : U.Connected) (hUinf : E(U).Infinite) (hUend : U.edgeEndCount = 1)
    (hge2 : 2 ≤ {z ∈ V(U) | Odd ((G.edgeInduce F).degree z)}.ncard) :
    ∃ A : Set β, A ⊆ E(U) ∧ A.Finite ∧ Disjoint F A ∧
      (G.edgeInduce (F ∪ A)).Connected ∧ U.edgeCompl A ≤ G.edgeCompl (F ∪ A) ∧
      (U.edgeCompl A).Connected ∧ E(U.edgeCompl A).Infinite ∧ (U.edgeCompl A).edgeEndCount = 1 ∧
      {z ∈ V(U.edgeCompl A) | Odd ((G.edgeInduce (F ∪ A)).degree z)}.ncard <
        {z ∈ V(U) | Odd ((G.edgeInduce F).degree z)}.ncard := by
  classical
  let OddU : Set α := {z ∈ V(U) | Odd ((G.edgeInduce F).degree z)}
  have hOddU_sub : OddU ⊆ V(G.edgeInduce F) := fun _ ⟨_, ho⟩ ↦ mem_vertexSet_of_odd_degree ho
  have hOddU_fin : OddU.Finite := (G.finite_vertexSet_edgeInduce hF).subset hOddU_sub
  obtain ⟨z₁, z₂, hz₁, hz₂, hne⟩ := (Set.one_lt_ncard_iff hOddU_fin).mp (show 1 < _ from hge2)
  obtain ⟨P, hP⟩ := (hUconn.reachable hz₁.1 hz₂.1).exists_isPath
  let EP : Set β := {e | e ∈ P.edges}
  have hEP_sub : EP ⊆ E(U) := fun _ he ↦ P.edges_subset_edgeSet he
  have hEP_fin : EP.Finite := finite_setOf_mem_edges P
  have hP_pos : 0 < P.length := by by_contra h0; exact hne (P.eq_of_length_eq_zero (by omega))
  have hz₁EP : z₁ ∈ V(U.edgeInduce EP) := by
    cases P with
    | nil => simp [Walk.length_nil] at hP_pos
    | cons e he _ => exact (U.mem_vertexSet_edgeInduce_iff EP).mpr ⟨e, by simp [EP], he.inc_left⟩
  have hEP_conn : (U.edgeInduce EP).Connected := by
    have hr (v : α) (hv : v ∈ V(U.edgeInduce EP)) : (U.edgeInduce EP).Reachable z₁ v := by
      obtain ⟨e, heEP, w, hew⟩ := (U.mem_vertexSet_edgeInduce_iff EP).mp hv
      exact reachable_edgeInduce_of_walk P hz₁EP (fun _ h ↦ h) v
        (P.mem_support_of_isLink_of_mem_edges hew heEP)
    exact connected_iff_forall_reachable.mpr
      ⟨⟨z₁, hz₁EP⟩, fun x y hx hy ↦ (hr x hx).symm.trans (hr y hy)⟩
  let A := absorbFiniteSet U EP
  obtain ⟨hEPA, hAU, hA_fin, hConnUA, hincU', _, _⟩ :=
    absorbFiniteSet_props hUconn hEP_sub hEP_fin hEP_conn
  obtain ⟨W, hWinf, hEqW, hU'conn, hU'inf, hU'end⟩ :=
    edgeCompl_absorbFiniteSet_of_oneEnded hUconn hUinf hUend hEP_sub hEP_fin hEP_conn
  have hDisjFA : Disjoint F A := Set.disjoint_left.mpr fun _ heF heA ↦
    ((edgeSet_edgeCompl G F) ▸ hUle.edgeSet_mono (hAU heA)).2 heF
  have hUG : U ≤ G := hUle.trans (G.edgeCompl_le F)
  have hConnFA : (G.edgeInduce (F ∪ A)).Connected := by
    have hleF : G.edgeInduce F ≤ G.edgeInduce (F ∪ A) := edgeInduce_mono_of_subset subset_union_left
    have hleA : U.edgeInduce A ≤ G.edgeInduce (F ∪ A) :=
      (Compatible.of_le_le ((U.edgeInduce_le A).trans hUG) (G.edgeInduce_le (F ∪ A))).le_iff.mpr
        ⟨fun _ hx ↦ let ⟨e, he, hi⟩ := (U.mem_vertexSet_edgeInduce_iff A).mp hx
          (G.mem_vertexSet_edgeInduce_iff _).mpr ⟨e, mem_union_right _ he, hi.mono hUG⟩,
          fun e he ↦ let ⟨heU, heA⟩ := (U.edgeSet_edgeInduce A) ▸ he
            (G.edgeSet_edgeInduce _).symm ▸ ⟨hUG.edgeSet_mono heU, mem_union_right _ heA⟩⟩
    have hz₁F : z₁ ∈ V(G.edgeInduce F) := hOddU_sub hz₁
    have hz₁A : z₁ ∈ V(U.edgeInduce A) := (edgeInduce_mono_of_subset hEPA).vertexSet_mono hz₁EP
    have hr (v : α) (hv : v ∈ V(G.edgeInduce (F ∪ A))) :
        (G.edgeInduce (F ∪ A)).Reachable z₁ v := by
      obtain ⟨e, heFA, hinc⟩ := (G.mem_vertexSet_edgeInduce_iff _).mp hv
      rcases heFA with heF | heA
      · exact (hConnF.reachable hz₁F
          ((G.mem_vertexSet_edgeInduce_iff F).mpr ⟨e, heF, hinc⟩)).mono hleF
      · exact (hConnUA.reachable hz₁A
          ((U.mem_vertexSet_edgeInduce_iff A).mpr ⟨e, heA, inc_of_inc_super hUG (hAU heA) hinc⟩)
          ).mono hleA
    exact connected_iff_forall_reachable.mpr
      ⟨⟨z₁, hleF.vertexSet_mono hz₁F⟩, fun x y hx hy ↦ (hr x hx).symm.trans (hr y hy)⟩
  have hU'le : U.edgeCompl A ≤ G.edgeCompl (F ∪ A) :=
    le_edgeCompl_of_edgeSet_subset ((U.edgeCompl_le A).trans hUG)
      (fun _ he ↦ let ⟨heU, hnA⟩ := (U.edgeSet_edgeCompl A) ▸ he
        let ⟨heG, hnF⟩ := (edgeSet_edgeCompl G F) ▸ hUle.edgeSet_mono heU
        ⟨heG, fun h ↦ h.elim hnF hnA⟩)
      fun _ hv ↦ let ⟨_, e, hi, hnA⟩ := (U.vertexSet_edgeCompl A) ▸ hv
        ⟨e, (U.edgeCompl_inc A).mpr ⟨hi, hnA⟩⟩
  have hOddSub : {z ∈ V(U.edgeCompl A) | Odd ((G.edgeInduce (F ∪ A)).degree z)} ⊆
      OddU \ {z₁, z₂} := fun z ⟨hzU', hoddFA⟩ ↦ by
    have hzW : z ∈ V(W.val) := hEqW ▸ hzU'
    have hzU : z ∈ V(U) := (U.edgeCompl_le A).vertexSet_mono hzU'
    have hdegA_eq_EP : (G.edgeInduce A).degree z = (G.edgeInduce EP).degree z := by
      refine degree_eq_of_incidenceSet_eq (G.edgeInduce_le A) (G.edgeInduce_le EP) ?_
      ext e; simp only [incidenceSet_edgeInduce_eq_inter, mem_inter_iff, mem_incidenceSet]
      exact ⟨fun ⟨hiG, heA⟩ ↦ ⟨hiG, hincU' W hWinf z hzW e heA
        (inc_of_inc_super hUG (hAU heA) hiG)⟩, fun ⟨hiG, heEP⟩ ↦ ⟨hiG, hEPA heEP⟩⟩
    rw [G.degree_edgeInduce_union hF hA_fin hDisjFA z, hdegA_eq_EP] at hoddFA
    have hoddEP_iff : Odd ((G.edgeInduce EP).degree z) ↔ z ∈ ({z₁, z₂} : Set α) := by
      have hset := odd_degree_set_of_isPath hne ((Walk.isPath_mapLe hUG P).mpr hP)
      rw [Walk.edges_mapLe_eq_edges] at hset; exact Set.ext_iff.mp hset z
    by_cases hz12 : z ∈ ({z₁, z₂} : Set α)
    · have hoddF : Odd ((G.edgeInduce F).degree z) := by
        rcases hz12 with rfl | rfl <;> [exact hz₁.2; exact hz₂.2]
      exact ((Nat.not_odd_iff_even.mpr (hoddF.add_odd (hoddEP_iff.mpr hz12))) hoddFA).elim
    · have hevenEP := Nat.not_odd_iff_even.mp (mt hoddEP_iff.mp hz12)
      refine ⟨⟨hzU, ?_⟩, hz12⟩; by_contra hnotOdd
      exact (Nat.not_odd_iff_even.mpr ((Nat.not_odd_iff_even.mp hnotOdd).add hevenEP)) hoddFA
  have hSub12 : OddU \ {z₁, z₂} ⊆ OddU \ {z₁} := fun _ hx ↦ ⟨hx.1, fun h ↦ hx.2 (.inl h)⟩
  have hlt : {z ∈ V(U.edgeCompl A) | Odd ((G.edgeInduce (F ∪ A)).degree z)}.ncard < OddU.ncard :=
    (Set.ncard_le_ncard hOddSub hOddU_fin.sdiff).trans_lt <|
      (Set.ncard_le_ncard hSub12 hOddU_fin.sdiff).trans_lt
        (Set.ncard_sdiff_singleton_lt_of_mem hz₁ hOddU_fin)
  exact ⟨A, hAU, hA_fin, hDisjFA, hConnFA, hU'le, hU'conn, hU'inf, hU'end, hlt⟩

/-- Iterated boundary-odd pairing in a one-ended complement `U ≤ G.edgeCompl F`, reducing the
number of boundary vertices of odd degree in `G.edgeInduce (F ∪ A)` to at most `1`. -/
theorem reduce_odd_in_oneEnded {G : Graph α β} {n : ℕ} {F : Set β} (hF : F.Finite)
    (hConnF : (G.edgeInduce F).Connected) {U : Graph α β} (hUle : U ≤ G.edgeCompl F)
    (hUconn : U.Connected) (hUinf : E(U).Infinite) (hUend : U.edgeEndCount = 1)
    (hlen : {z ∈ V(U) | Odd ((G.edgeInduce F).degree z)}.ncard ≤ n) :
    ∃ A : Set β, A ⊆ E(U) ∧ A.Finite ∧ Disjoint F A ∧
      (G.edgeInduce (F ∪ A)).Connected ∧ U.edgeCompl A ≤ G.edgeCompl (F ∪ A) ∧
      (U.edgeCompl A).Connected ∧ E(U.edgeCompl A).Infinite ∧ (U.edgeCompl A).edgeEndCount = 1 ∧
      {z ∈ V(U.edgeCompl A) | Odd ((G.edgeInduce (F ∪ A)).degree z)}.ncard ≤ 1 := by
  by_cases hle1 : {z ∈ V(U) | Odd ((G.edgeInduce F).degree z)}.ncard ≤ 1
  · have hEq := hUconn.edgeCompl_empty hUinf.nonempty
    exact ⟨∅, empty_subset _, finite_empty, disjoint_empty F, by simpa using hConnF,
      by rw [hEq, union_empty]; exact hUle, by rwa [hEq], by rwa [hEq], by rwa [hEq],
      by rwa [hEq, union_empty]⟩
  · match n with
    | 0 => exact absurd hlen (by omega)
    | k + 1 =>
      obtain ⟨A₁, hA₁U, hA₁fin, hDisj₁, hConn₁, hU₁le, hU₁conn, hU₁inf, hU₁end, hlt⟩ :=
        pair_step_in_oneEnded hF hConnF hUle hUconn hUinf hUend (by omega)
      obtain ⟨A₂, hA₂U, hA₂fin, hDisj₂, hConn₂, hU₂le, hU₂conn, hU₂inf, hU₂end, hle1'⟩ :=
        reduce_odd_in_oneEnded (n := k) (hF.union hA₁fin) hConn₁ hU₁le hU₁conn hU₁inf hU₁end
          (by omega)
      rw [edgeCompl_edgeCompl] at hU₂le hU₂conn hU₂inf hU₂end hle1'
      rw [union_assoc] at hConn₂ hU₂le hle1'
      exact ⟨A₁ ∪ A₂, union_subset hA₁U (hA₂U.trans (edgeSet_edgeCompl U A₁ ▸ sdiff_subset)),
        hA₁fin.union hA₂fin, hDisj₁.union_right (hDisj₂.mono_left subset_union_left),
        hConn₂, hU₂le, hU₂conn, hU₂inf, hU₂end, hle1'⟩
termination_by n

/-- Finite-component absorption and boundary odd-degree reduction on a one-ended connected
multigraph `C`, extending a finite nonempty edge set `S ⊆ E(C)`. -/
theorem prepare_oneEnded_cut {C : Graph α β} (hC : C.Connected) (hEinf : E(C).Infinite)
    (hend : C.edgeEndCount = 1) {S : Set β} (hSE : S ⊆ E(C)) (hSfin : S.Finite)
    (hSne : S.Nonempty) :
    ∃ F : Set β, S ⊆ F ∧ F ⊆ E(C) ∧ F.Finite ∧ (C.edgeInduce F).Connected ∧
      (C.edgeCompl F).Connected ∧ E(C.edgeCompl F).Infinite ∧ (C.edgeCompl F).edgeEndCount = 1 ∧
      {z ∈ V(C.edgeCompl F) | Odd ((C.edgeInduce F).degree z)}.ncard ≤ 1 := by
  obtain ⟨F₀, hSF₀, hF₀E, hF₀fin, hConn₀⟩ :=
    exists_connected_edgeInduce_superset hC hSE hSfin hSne
  let F₁ := absorbFiniteSet C F₀
  obtain ⟨hF₀F₁, hF₁E, hF₁fin, hConn₁, _, _, _⟩ := absorbFiniteSet_props hC hF₀E hF₀fin hConn₀
  obtain ⟨_, _, _, hC₁conn, hC₁inf, hC₁end⟩ :=
    edgeCompl_absorbFiniteSet_of_oneEnded hC hEinf hend hF₀E hF₀fin hConn₀
  obtain ⟨A, hAC₁, hAfin, _, hConnF, _, hC'conn, hC'inf, hC'end, hle1⟩ :=
    reduce_odd_in_oneEnded hF₁fin hConn₁ le_rfl hC₁conn hC₁inf hC₁end le_rfl
  rw [edgeCompl_edgeCompl] at hC'conn hC'inf hC'end hle1
  exact ⟨F₁ ∪ A, hSF₀.trans (hF₀F₁.trans subset_union_left),
    union_subset hF₁E (hAC₁.trans (edgeSet_edgeCompl C F₁ ▸ sdiff_subset)),
    hF₁fin.union hAfin, hConnF, hC'conn, hC'inf, hC'end, hle1⟩

/-- Given a connected one-ended multigraph `C` whose finite-incidence vertices all have even
degree, any `u ∈ V(C)` and `e₀ ∈ E(C)` can be captured in a finite edge set `F ⊆ E(C)` inducing
a closed Eulerian trail `Q` based at `u` of positive length whose edge complement `C.edgeCompl F`
preserves connectedness, edge infinitude, one-endedness, and even degrees at finite-incidence
vertices. -/
theorem exists_even_eulerianCircuit_step {C : Graph α β} (hC : C.Connected)
    (hEinf : E(C).Infinite) (hend : C.edgeEndCount = 1)
    (hEvenAll : ∀ x ∈ V(C), (C.incidenceSet x).Finite → Even (C.degree x))
    {u : α} (huV : u ∈ V(C)) {e₀ : β} (he₀ : e₀ ∈ E(C)) :
    ∃ (F : Set β) (Q : (C.edgeInduce F).Walk u u),
      e₀ ∈ F ∧ F ⊆ E(C) ∧ F.Finite ∧ Q.IsEulerianTrail ∧ 0 < Q.length ∧
      {e | e ∈ Q.edges} = F ∧ (C.edgeCompl F).Connected ∧ E(C.edgeCompl F).Infinite ∧
      (C.edgeCompl F).edgeEndCount = 1 ∧
      (∀ x ∈ V(C.edgeCompl F), ((C.edgeCompl F).incidenceSet x).Finite →
        Even ((C.edgeCompl F).degree x)) := by
  classical
  obtain ⟨eu, heu⟩ := mem_activeVertexSet_iff.mp
    ((hC.activeVertexSet_eq_vertexSet_of_nonempty_edgeSet hEinf.nonempty) ▸ huV)
  have hSeedSub : ({e₀, eu} : Set β) ⊆ E(C) :=
    insert_subset he₀ (singleton_subset_iff.mpr (C.incidenceSet_subset_edgeSet u heu))
  obtain ⟨F, hSeedF, hFE, hFfin, hConnF, hC'conn, hC'inf, hC'end, hle1⟩ :=
    prepare_oneEnded_cut hC hEinf hend hSeedSub ((finite_singleton eu).insert e₀)
      ⟨e₀, mem_insert _ _⟩
  let H := C.edgeInduce F
  let _ : Finite V(H) := (C.finite_vertexSet_edgeInduce hFfin).to_subtype
  let _ : Finite E(H) := (C.finite_edgeSet_edgeInduce hFfin).to_subtype
  have hOddEq : {x ∈ V(H) | Odd (H.degree x)} = {z ∈ V(C.edgeCompl F) | Odd (H.degree z)} := by
    ext x; simp only [mem_ofPred_eq]
    refine ⟨fun ⟨hxH, hodd⟩ ↦ ⟨?_, hodd⟩, fun ⟨_, hodd⟩ ↦ ⟨mem_vertexSet_of_odd_degree hodd, hodd⟩⟩
    by_contra hxNot
    have ⟨hfinX, hdegEq⟩ := degree_edgeInduce_eq_of_notMem_edgeCompl (C := C) hFfin hxNot
    exact (Nat.not_even_iff_odd.mpr hodd)
      (hdegEq ▸ hEvenAll x ((C.edgeInduce_le F).vertexSet_mono hxH) hfinX)
  have hEvenTot : Even {z ∈ V(C.edgeCompl F) | Odd (H.degree z)}.ncard :=
    hOddEq ▸ H.even_ncard_odd_degree
  have hCard0 : {z ∈ V(C.edgeCompl F) | Odd (H.degree z)}.ncard = 0 := by
    change {z ∈ V(C.edgeCompl F) | Odd (H.degree z)}.ncard ≤ 1 at hle1
    rcases hEvenTot with ⟨m, hm⟩; omega
  have hEmpty := (Set.ncard_eq_zero (hs := hOddEq ▸ (C.finite_vertexSet_edgeInduce hFfin).sep _)).mp
    hCard0
  have hHeven : H.IsEven := H.isEven_def.mpr fun x hxH ↦
    ⟨incidenceSet_edgeInduce_eq_inter C F x ▸ hFfin.subset inter_subset_right, by
      by_contra hnotE
      exact notMem_empty x (hEmpty ▸ hOddEq ▸ ⟨hxH, Nat.not_even_iff_odd.mp hnotE⟩)⟩
  have huH : u ∈ V(H) := (C.mem_vertexSet_edgeInduce_iff F).mpr
    ⟨eu, hSeedF (mem_insert_of_mem _ (mem_singleton eu)), (C.mem_incidenceSet u eu).mp heu⟩
  obtain ⟨Q, hQeul⟩ := (hConnF.exists_isEulerianTrail_self_iff huH).mpr hHeven
  have hQedges : {e | e ∈ Q.edges} = F := by
    rw [(Q.isEulerianTrail_iff_setOf_mem_edges_eq.mp hQeul).2, edgeSet_edgeInduce,
      inter_eq_right.mpr hFE]
  have he₀F : e₀ ∈ F := hSeedF (mem_insert _ _)
  have hQpos : 0 < Q.length := by
    rw [← Walk.length_edges]
    exact List.length_pos_iff_exists_mem.mpr ⟨e₀, (Set.ext_iff.mp hQedges e₀).mpr he₀F⟩
  refine ⟨F, Q, he₀F, hFE, hFfin, hQeul, hQpos, hQedges, hC'conn, hC'inf, hC'end,
    fun x hxC' hxFin' ↦ ?_⟩
  have hxFin := (finite_incidenceSet_edgeCompl_iff hFfin x).mp hxFin'
  have hEvenH : Even (H.degree x) := by
    by_cases hxH : x ∈ V(H)
    · exact (H.isEven_def.mp hHeven x hxH).2
    · rw [H.degree_eq_zero_of_notMem hxH]; exact Even.zero
  exact even_of_add_eq_even (degree_edgeCompl_add_degree_edgeInduce (C := C) hFfin hxFin)
    (hEvenAll x ((C.edgeCompl_le F).vertexSet_mono hxC') hxFin) hEvenH

end Graph
