module

public import PaperLib.Combinatorics.ElectricalNetwork.ConductanceBridge
public import PaperLib.Probability.CoveringHittingTimes.WalkCover
public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Spanning Walk Cover Bounds, Regular Cover Times, and $\gamma_2(\sqrt{R_{\mathrm{eff}}})$

This module develops deterministic spanning-walk bounds for random-walk cover times and generic
chaining complexity under the effective-resistance square-root metric on connected finite simple
graphs `G : SimpleGraph V`:

1. **Short spanning closed walks**: every connected finite graph on `n` vertices admits a closed
   walk based at any `v₀ : V` visiting every vertex of `V` with length at most `2 * (n - 1)`
   (`SimpleGraph.exists_closed_walk_covering_univ`).
2. **Graph and regular-degree cover-time upper bounds**: combining the spanning closed walk with the
   sequential walk commute bound (`meanCoverAfter_le_sum_commuteTime`), the electrical commute-time
   identity (`commuteTime_randomWalkKernel_toReal`), and unit-flow resistance estimates along single
   edges (`G.effectiveResistance 1 u v ≤ 1`) yields
   `SimpleGraph.meanCoverTime_randomWalkKernel_le`:
   `(G.randomWalkKernel.meanCoverTime x).toReal ≤ 4 * |E| * (n - 1)`,
   and for `d`-regular connected graphs (`2 * |E| = d * n`),
   `SimpleGraph.meanCoverTime_randomWalkKernel_le_of_isRegularOfDegree`:
   `(G.randomWalkKernel.meanCoverTime x).toReal ≤ 2 * d * n ^ 2`.
3. **$\gamma_2(\sqrt{R_{\mathrm{eff}}})$ bound**: ordering vertices along a spanning closed walk
   of length `L ≤ 2 * (n - 1)` embeds `V` into the walk index set `{0, …, L}` with
   `R_eff(1; u, v) ≤ |τ(u) - τ(v)|`. Quantizing `[0, L]` into `N_k = admissibleCard k` dyadic
   intervals constructs an admissible nested partition sequence whose level-`k` cells have
   `√R_eff`-diameter at most `√(2 * n) / 2 ^ k`, yielding
   `SimpleGraph.gamma2_sqrt_effectiveResistance_le`:
   `ProbabilityTheory.gamma2 Set.univ (fun u v ↦ Real.sqrt (G.effectiveResistance 1 u v)) ≤
     12 * Real.sqrt n`.

## Main declarations

- `SimpleGraph.exists_closed_walk_covering_univ`: spanning closed walk of length at most
  `2 * (Fintype.card V - 1)`.
- `SimpleGraph.meanCoverTime_randomWalkKernel_ne_top`: finiteness of
  `G.randomWalkKernel.meanCoverTime` on connected finite simple graphs.
- `SimpleGraph.meanCoverTime_randomWalkKernel_le`: `4 * |E| * (n - 1)` expected cover-time upper
  bound on connected finite simple graphs.
- `SimpleGraph.meanCoverTime_randomWalkKernel_le_of_isRegularOfDegree`: `2 * d * n ^ 2` expected
  cover-time upper bound for connected `d`-regular finite simple graphs.
- `SimpleGraph.gamma2_sqrt_effectiveResistance_le`: `12 * √n` upper bound on
  `ProbabilityTheory.gamma2 Set.univ (fun u v ↦ Real.sqrt (G.effectiveResistance 1 u v))`.

## References

* Dean Kraizberg, *Dynamic Averaging on Regular Graphs*, arXiv:2607.00966 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory ElectricalNetwork
open scoped ENNReal

namespace SimpleGraph

/-! ### Spanning closed walks on connected finite simple graphs -/

section SpanningWalk

private lemma exists_closed_walk_covering_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (v₀ : V) :
    ∀ (k : ℕ) (S : Finset V), (Finset.univ \ S).card = k → v₀ ∈ S →
      (∃ w : G.Walk v₀ v₀, (∀ v ∈ S, v ∈ w.support) ∧ w.length ≤ 2 * (S.card - 1)) →
      ∃ w : G.Walk v₀ v₀, (∀ v : V, v ∈ w.support) ∧ w.length ≤ 2 * (Fintype.card V - 1)
  | 0, S, hk, _, ⟨w, hcov, hlen⟩ => by
    have hsdiff : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hk
    have hSuniv : S = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v ↦ by
        by_contra hv
        have hmem : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hsdiff] at hmem
        exact Finset.notMem_empty v hmem
    refine ⟨w, fun v ↦ hcov v (hSuniv ▸ Finset.mem_univ v), ?_⟩
    simpa [hSuniv, Finset.card_univ] using hlen
  | k + 1, S, hk, hv₀, ⟨w, hcov, hlen⟩ => by
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    obtain ⟨p⟩ := hG.preconnected v₀ x
    obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart (S : Set V) hv₀ hxS
    let y : V := d.fst
    let z : V := d.snd
    have hyS : y ∈ S := hd₁
    have hzS : z ∉ S := hd₂
    have hyz : G.Adj y z := d.adj
    have hyw : y ∈ w.support := hcov y hyS
    let detour : G.Walk y y := Walk.cons hyz (Walk.cons hyz.symm Walk.nil)
    let w₁ : G.Walk v₀ y := w.takeUntil y hyw
    let w₂ : G.Walk y v₀ := w.dropUntil y hyw
    let w' : G.Walk v₀ v₀ := (w₁.append detour).append w₂
    have hcov' : ∀ v ∈ insert z S, v ∈ w'.support := by
      intro v hv
      rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact Or.inl (Or.inr (by simp [detour]))
      · have hvw : v ∈ (w₁.append w₂).support := by
          rw [Walk.take_spec]; exact hcov v hvS
        rw [Walk.mem_support_append_iff] at hvw
        rcases hvw with hv1 | hv2
        · exact Or.inl (Or.inl hv1)
        · exact Or.inr hv2
    have hspec : w₁.length + w₂.length = w.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hcard1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
    have hlen' : w'.length ≤ 2 * ((insert z S).card - 1) := by
      rw [Walk.length_append, Walk.length_append, show detour.length = 2 from rfl,
        Finset.card_insert_of_notMem hzS]
      omega
    have hsdiff : (Finset.univ \ insert z S).card = k := by
      have heq : Finset.univ \ insert z S = (Finset.univ \ S).erase z := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and,
          Finset.mem_erase, not_or]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩), hk]
      omega
    exact exists_closed_walk_covering_finset G hG v₀ k (insert z S) hsdiff
      (Finset.mem_insert_of_mem hv₀) ⟨w', hcov', hlen'⟩

/-- Every connected finite simple graph `G : SimpleGraph V` admits a closed walk based at any
`v₀ : V` whose support contains every vertex of `V` and whose length is at most
`2 * (Fintype.card V - 1)`. -/
theorem exists_closed_walk_covering_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (v₀ : V) :
    ∃ w : G.Walk v₀ v₀, (∀ v : V, v ∈ w.support) ∧ w.length ≤ 2 * (Fintype.card V - 1) := by
  classical
  exact exists_closed_walk_covering_finset G hG v₀ (Finset.univ \ {v₀}).card {v₀} rfl
    (Finset.mem_singleton_self v₀)
    ⟨Walk.nil, fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; simp, by simp⟩

end SpanningWalk

/-! ### Path unit-flow upper bound on effective resistance -/

section PathResistance

private lemma exists_unitFlow_of_nodup {V : Type*} [Fintype V] {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.support.Nodup →
      ∃ θ : V → V → ℝ,
        (G.resistorNetwork 1).IsUnitFlow u v θ ∧
        (∀ x y, (x ∉ p.support ∨ y ∉ p.support) → θ x y = 0) ∧
        (G.resistorNetwork 1).flowEnergy θ = (p.length : ℝ)
  | u, _, .nil, _ =>
    ⟨fun _ _ ↦ 0,
      ⟨⟨fun _ _ ↦ by ring, fun _ _ _ ↦ rfl⟩, fun x ↦ by
        rw [flowDivergence_apply, Finset.sum_const_zero, unitDemand_self]⟩,
      fun _ _ _ ↦ rfl, by simp [ResistorNetwork.flowEnergy_def]⟩
  | u, v, .cons (v := w) hadj q, hp => by
    classical
    simp only [Walk.support_cons, List.nodup_cons] at hp
    obtain ⟨huq, hq⟩ := hp
    obtain ⟨θ', hθ'flow, hθ'supp, hθ'en⟩ := exists_unitFlow_of_nodup q hq
    let θ : V → V → ℝ := fun x y ↦
      θ' x y + (if x = u ∧ y = w then 1 else 0) - (if x = w ∧ y = u then 1 else 0)
    have hskew : ∀ x y, θ x y = -θ y x := fun x y ↦ by
      dsimp only [θ]
      have h1 : θ' x y = -θ' y x := hθ'flow.1.1 x y
      have h2 : (y = u ∧ x = w) ↔ (x = w ∧ y = u) := and_comm
      have h3 : (y = w ∧ x = u) ↔ (x = u ∧ y = w) := and_comm
      simp only [h1, h2, h3]
      ring
    have hzero : ∀ x y, (G.resistorNetwork 1).conductance x y = 0 → θ x y = 0 := fun x y hc0 ↦ by
      have hnot : ¬ G.Adj x y := fun hadjxy ↦ by
        rw [resistorNetwork_conductance_of_adj one_pos hadjxy] at hc0
        norm_num at hc0
      have h1 : ¬ (x = u ∧ y = w) := fun ⟨hx, hy⟩ ↦ hnot (hx ▸ hy ▸ hadj)
      have h2 : ¬ (x = w ∧ y = u) := fun ⟨hx, hy⟩ ↦ hnot (hx ▸ hy ▸ hadj.symm)
      dsimp only [θ]
      rw [hθ'flow.1.2 x y hc0, ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false h2)]
      ring
    have hdiv : ∀ x, flowDivergence θ x = unitDemand u v x := fun x ↦ by
      dsimp only [flowDivergence_apply, θ]
      have hsum1 : (∑ y : V, if x = u ∧ y = w then (1 : ℝ) else 0) = if x = u then 1 else 0 := by
        by_cases h : x = u <;> simp [h]
      have hsum2 : (∑ y : V, if x = w ∧ y = u then (1 : ℝ) else 0) = if x = w then 1 else 0 := by
        by_cases h : x = w <;> simp [h]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← flowDivergence_apply, hθ'flow.2 x,
        hsum1, hsum2, unitDemand_def, unitDemand_def]
      ring
    have hsupp : ∀ x y, (x ∉ (Walk.cons hadj q).support ∨ y ∉ (Walk.cons hadj q).support) →
        θ x y = 0 := fun x y hxy ↦ by
      dsimp only [θ]
      have hwq : w ∈ q.support := q.start_mem_support
      rcases hxy with hx | hy
      · rw [Walk.support_cons, List.mem_cons, not_or] at hx
        have hxw : x ≠ w := fun h ↦ hx.2 (h ▸ hwq)
        rw [hθ'supp x y (Or.inl hx.2),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hx.1 h.1)),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hxw h.1))]
        ring
      · rw [Walk.support_cons, List.mem_cons, not_or] at hy
        have hyw : y ≠ w := fun h ↦ hy.2 (h ▸ hwq)
        rw [hθ'supp x y (Or.inr hy.2),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hyw h.2)),
          ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hy.1 h.2))]
        ring
    have hne_uw : u ≠ w := hadj.ne
    have hres_uw : (G.resistorNetwork 1).resistance u w = 1 := by
      rw [ResistorNetwork.resistance_def, resistorNetwork_conductance_of_adj one_pos hadj]
      norm_num
    have hres_wu : (G.resistorNetwork 1).resistance w u = 1 := by
      rw [ResistorNetwork.resistance_def, resistorNetwork_conductance_of_adj one_pos hadj.symm]
      norm_num
    have hterm : ∀ x y : V,
        (G.resistorNetwork 1).resistance x y * (θ x y) ^ 2 =
          (G.resistorNetwork 1).resistance x y * (θ' x y) ^ 2 +
            (if x = u ∧ y = w then (1 : ℝ) else 0) +
            (if x = w ∧ y = u then (1 : ℝ) else 0) := fun x y ↦ by
      by_cases h1 : x = u ∧ y = w
      · rw [h1.1, h1.2]
        have hθ'0 : θ' u w = 0 := hθ'supp u w (Or.inl huq)
        have hθ1 : θ u w = 1 := by simp [θ, hθ'0, hne_uw]
        rw [hθ'0, hθ1, hres_uw]
        simp [hne_uw]
      · by_cases h2 : x = w ∧ y = u
        · rw [h2.1, h2.2]
          have hθ'0 : θ' w u = 0 := hθ'supp w u (Or.inr huq)
          have hθ1 : θ w u = -1 := by simp [θ, hθ'0, hne_uw.symm]
          rw [hθ'0, hθ1, hres_wu]
          simp [hne_uw.symm]
        · have hθeq : θ x y = θ' x y := by simp [θ, h1, h2]
          rw [hθeq]
          simp [h1, h2]
    have henergy : (G.resistorNetwork 1).flowEnergy θ = ((Walk.cons hadj q).length : ℝ) := by
      rw [ResistorNetwork.flowEnergy_def]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsum1 : (∑ x : V, ∑ y : V, if x = u ∧ y = w then (1 : ℝ) else 0) = 1 := by
        have hrow : ∀ x : V,
            (∑ y : V, if x = u ∧ y = w then (1 : ℝ) else 0) = if x = u then 1 else 0 :=
          fun x ↦ by by_cases h : x = u <;> simp [h]
        simp [hrow]
      have hsum2 : (∑ x : V, ∑ y : V, if x = w ∧ y = u then (1 : ℝ) else 0) = 1 := by
        have hrow : ∀ x : V,
            (∑ y : V, if x = w ∧ y = u then (1 : ℝ) else 0) = if x = w then 1 else 0 :=
          fun x ↦ by by_cases h : x = w <;> simp [h]
        simp [hrow]
      rw [hsum1, hsum2]
      have hen' : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
          (G.resistorNetwork 1).resistance x y * (θ' x y) ^ 2 = (q.length : ℝ) := by
        simpa [ResistorNetwork.flowEnergy_def] using hθ'en
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    exact ⟨θ, ⟨⟨hskew, hzero⟩, hdiv⟩, hsupp, henergy⟩

private lemma effectiveResistance_le_walk_length {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    G.effectiveResistance 1 u v ≤ (p.length : ℝ) := by
  classical
  obtain ⟨θ, hθflow, -, hθen⟩ :=
    exists_unitFlow_of_nodup (p.toPath : G.Walk u v) p.bypass_isPath.support_nodup
  have h1 : G.effectiveResistance 1 u v ≤ ((p.toPath : G.Walk u v).length : ℝ) := by
    rw [effectiveResistance_def, ← hθen]
    exact ResistorNetwork.effectiveResistance_le_flowEnergy hθflow
  exact h1.trans (by exact_mod_cast p.length_bypass_le_length)

end PathResistance

/-! ### Graph and regular-degree cover-time upper bounds -/

section CoverTimeBounds

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- On every connected finite simple graph `G`, the mean global cover time of `G.randomWalkKernel`
is finite from every starting vertex. -/
theorem meanCoverTime_randomWalkKernel_ne_top {G : SimpleGraph V} (hG : G.Connected) (x : V) :
    G.randomWalkKernel.meanCoverTime x ≠ ⊤ := by
  obtain ⟨w, hw_cov, -⟩ := exists_closed_walk_covering_univ G hG x
  let seq : ℕ → V := fun i ↦ w.getVert i
  have hcov_img : (Set.univ : Set V) ⊆ (fun i ↦ seq i) '' Set.Iic w.length := fun v _ ↦ by
    obtain ⟨n, hn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp (hw_cov v)
    exact ⟨n, hnle, hn⟩
  have hle : G.randomWalkKernel.meanCoverTime x ≤
      ∑ i ∈ Finset.range w.length, G.randomWalkKernel.commuteTime (seq i) (seq (i + 1)) := by
    have hcov_seq : G.randomWalkKernel.meanCoverAfter Set.univ (seq 0) ≤
        ∑ i ∈ Finset.range w.length, G.randomWalkKernel.commuteTime (seq i) (seq (i + 1)) :=
      G.randomWalkKernel.meanCoverAfter_le_sum_commuteTime w.length seq hcov_img
    rw [Kernel.meanCoverTime_eq_meanCoverAfter_univ]
    simpa [seq] using hcov_seq
  have hsum_ne_top :
      (∑ i ∈ Finset.range w.length, G.randomWalkKernel.commuteTime (seq i) (seq (i + 1))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ ↦ commuteTime_randomWalkKernel_ne_top hG _ _
  exact ne_top_of_le_ne_top hsum_ne_top hle

/-- **Spanning-walk cover-time bound for connected finite simple graphs.** For any connected finite
simple graph `G : SimpleGraph V` on `n` vertices and any starting vertex `x : V`,
`(G.randomWalkKernel.meanCoverTime x).toReal ≤ 4 * |E(G)| * (n - 1)`. -/
theorem meanCoverTime_randomWalkKernel_le {G : SimpleGraph V} (hG : G.Connected) (x : V) :
    (G.randomWalkKernel.meanCoverTime x).toReal ≤
      4 * (G.edgeSet.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨w, hw_cov, hw_len⟩ := exists_closed_walk_covering_univ G hG x
  let L : ℕ := w.length
  let seq : ℕ → V := fun i ↦ w.getVert i
  have hcov_img : (Set.univ : Set V) ⊆ (fun i ↦ seq i) '' Set.Iic L := fun v _ ↦ by
    obtain ⟨n, hn, hnle⟩ := Walk.mem_support_iff_exists_getVert.mp (hw_cov v)
    exact ⟨n, hnle, hn⟩
  have hle : G.randomWalkKernel.meanCoverTime x ≤
      ∑ i ∈ Finset.range L, G.randomWalkKernel.commuteTime (seq i) (seq (i + 1)) := by
    have hcov_seq : G.randomWalkKernel.meanCoverAfter Set.univ (seq 0) ≤
        ∑ i ∈ Finset.range L, G.randomWalkKernel.commuteTime (seq i) (seq (i + 1)) :=
      G.randomWalkKernel.meanCoverAfter_le_sum_commuteTime L seq hcov_img
    rw [Kernel.meanCoverTime_eq_meanCoverAfter_univ]
    simpa [seq] using hcov_seq
  have hterm_ne : ∀ i ∈ Finset.range L,
      G.randomWalkKernel.commuteTime (seq i) (seq (i + 1)) ≠ ⊤ := fun i _ ↦
    commuteTime_randomWalkKernel_ne_top hG _ _
  have hsum_ne :
      (∑ i ∈ Finset.range L, G.randomWalkKernel.commuteTime (seq i) (seq (i + 1))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hterm_ne
  have hreal_le : (G.randomWalkKernel.meanCoverTime x).toReal ≤
      ∑ i ∈ Finset.range L, (G.randomWalkKernel.commuteTime (seq i) (seq (i + 1))).toReal := by
    rw [← ENNReal.toReal_sum hterm_ne]
    exact ENNReal.toReal_mono hsum_ne hle
  have hstep : ∀ i ∈ Finset.range L,
      (G.randomWalkKernel.commuteTime (seq i) (seq (i + 1))).toReal ≤
        2 * (G.edgeSet.ncard : ℝ) := fun i hi ↦ by
    have hiL : i < w.length := Finset.mem_range.mp hi
    have hadj : G.Adj (seq i) (seq (i + 1)) := w.adj_getVert_succ hiL
    have hne : seq i ≠ seq (i + 1) := hadj.ne
    rw [commuteTime_randomWalkKernel_toReal hG hne (hterm_ne i hi),
      G.effectiveResistance_unitConductance hne hadj.reachable]
    have hres : G.effectiveResistance 1 (seq i) (seq (i + 1)) ≤ 1 := by
      simpa using effectiveResistance_le_walk_length hadj.toWalk
    have hnn : (0 : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) := by positivity
    nlinarith
  have hsum_bd :
      (∑ i ∈ Finset.range L, (G.randomWalkKernel.commuteTime (seq i) (seq (i + 1))).toReal) ≤
        (L : ℝ) * (2 * (G.edgeSet.ncard : ℝ)) := by
    calc
      (∑ i ∈ Finset.range L, (G.randomWalkKernel.commuteTime (seq i) (seq (i + 1))).toReal)
          ≤ ∑ _i ∈ Finset.range L, (2 * (G.edgeSet.ncard : ℝ)) := Finset.sum_le_sum hstep
      _ = (L : ℝ) * (2 * (G.edgeSet.ncard : ℝ)) := by simp
  have hposV : 1 ≤ Fintype.card V := @Fintype.card_pos V _ hG.nonempty
  have hL_real : (L : ℝ) ≤ 2 * ((Fintype.card V : ℝ) - 1) := by
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub hposV, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hw_len
  have hnnE : (0 : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) := by positivity
  calc
    (G.randomWalkKernel.meanCoverTime x).toReal
        ≤ (L : ℝ) * (2 * (G.edgeSet.ncard : ℝ)) := hreal_le.trans hsum_bd
    _ ≤ (2 * ((Fintype.card V : ℝ) - 1)) * (2 * (G.edgeSet.ncard : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_real hnnE
    _ = 4 * (G.edgeSet.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) := by ring

/-- **Cover-time upper bound for regular connected graphs.** If `G : SimpleGraph V` is connected
and `d`-regular on `n` vertices, then `(G.randomWalkKernel.meanCoverTime x).toReal ≤ 2 * d * n ^ 2`
for every `x : V`. -/
theorem meanCoverTime_randomWalkKernel_le_of_isRegularOfDegree {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) (x : V) :
    (G.randomWalkKernel.meanCoverTime x).toReal ≤ 2 * (d : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hsum_deg := G.sum_degrees_eq_twice_card_edges
  simp_rw [← SimpleGraph.ncard_neighborSet] at hsum_deg
  have hncard : ∀ v : V, (G.neighborSet v).ncard = d := fun v ↦
    (G.ncard_neighborSet v).trans (hreg.degree_eq v)
  have hsum_val : (∑ v : V, (G.neighborSet v).ncard) = Fintype.card V * d := by simp [hncard]
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]
  rw [hsum_val, hcard] at hsum_deg
  have hhand : 2 * (G.edgeSet.ncard : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    exact_mod_cast hsum_deg.symm
  have hbd := meanCoverTime_randomWalkKernel_le hG x
  have hn_ge : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast @Fintype.card_pos V _ hG.nonempty
  calc
    (G.randomWalkKernel.meanCoverTime x).toReal
        ≤ 4 * (G.edgeSet.ncard : ℝ) * ((Fintype.card V : ℝ) - 1) := hbd
    _ = 2 * (2 * (G.edgeSet.ncard : ℝ)) * ((Fintype.card V : ℝ) - 1) := by ring
    _ = 2 * ((Fintype.card V : ℝ) * (d : ℝ)) * ((Fintype.card V : ℝ) - 1) := by rw [hhand]
    _ ≤ 2 * ((Fintype.card V : ℝ) * (d : ℝ)) * (Fintype.card V : ℝ) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (d : ℝ) * (Fintype.card V : ℝ) ^ 2 := by ring

end CoverTimeBounds

/-! ### Generic chaining bound for the $\sqrt{R_{\mathrm{eff}}}$ metric -/

section Gamma2Bound

private lemma walk_between_getVert {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (i : ℕ) :
    ∀ k : ℕ, i + k ≤ w.length →
      ∃ p : G.Walk (w.getVert i) (w.getVert (i + k)), p.length = k
  | 0, _ => ⟨Walk.nil, rfl⟩
  | k + 1, hik => by
    obtain ⟨p, hp⟩ := walk_between_getVert w i k (by omega)
    have hadj : G.Adj (w.getVert (i + k)) (w.getVert (i + k + 1)) :=
      w.adj_getVert_succ (by omega)
    exact ⟨p.concat hadj, by rw [Walk.length_concat, hp]⟩

private lemma effectiveResistance_getVert_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} (w : G.Walk u v) {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    G.effectiveResistance 1 (w.getVert i) (w.getVert j) ≤
      ((max i j - min i j : ℕ) : ℝ) := by
  rcases le_total i j with hij | hji
  · obtain ⟨p, hp⟩ := walk_between_getVert w i (j - i) (by omega)
    let hp' := p.copy rfl (congrArg w.getVert (by omega : i + (j - i) = j))
    exact (effectiveResistance_le_walk_length hp').trans_eq (by
      rw [Walk.length_copy, hp, Nat.max_eq_right hij, Nat.min_eq_left hij])
  · obtain ⟨p, hp⟩ := walk_between_getVert w j (i - j) (by omega)
    let hp' := p.copy rfl (congrArg w.getVert (by omega : j + (i - j) = i))
    have hsym : G.effectiveResistance 1 (w.getVert i) (w.getVert j) =
        G.effectiveResistance 1 (w.getVert j) (w.getVert i) := by
      rw [effectiveResistance_def, ResistorNetwork.effectiveResistance_symm,
        ← effectiveResistance_def]
    rw [hsym, Nat.max_eq_left hji, Nat.min_eq_right hji]
    exact (effectiveResistance_le_walk_length hp').trans_eq (by rw [Walk.length_copy, hp])

private def admissibleBranch : ℕ → ℕ
  | 0 => 4
  | m + 1 => admissibleCard (m + 1)

private lemma admissibleBranch_pos : ∀ k : ℕ, 0 < admissibleBranch k
  | 0 => by decide
  | m + 1 => admissibleCard_pos (m + 1)

private lemma admissibleCard_succ_eq_mul :
    ∀ k : ℕ, admissibleCard (k + 1) = admissibleCard k * admissibleBranch k
  | 0 => by decide
  | m + 1 => by
    simp only [admissibleCard_succ, admissibleBranch, ← pow_add]
    congr 1
    ring

private lemma two_mul_le_two_pow : ∀ m : ℕ, 2 * (m + 1) ≤ 2 ^ (m + 1)
  | 0 => by decide
  | m + 1 => by
    have ih := two_mul_le_two_pow m
    have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
    rw [pow_succ, mul_two]
    omega

private lemma two_pow_two_mul_le_admissibleCard :
    ∀ k : ℕ, 2 ^ (2 * k) ≤ admissibleCard k
  | 0 => by decide
  | m + 1 => by
    rw [admissibleCard_succ]
    exact Nat.pow_le_pow_right (by decide) (two_mul_le_two_pow m)

private lemma abs_sub_mul_le_of_div_eq {a b M D q : ℕ} (hD : 1 ≤ D)
    (ha : a * M / D = q) (hb : b * M / D = q) :
    (max a b - min a b) * M ≤ D - 1 := by
  have hlo_le_hi : min a b ≤ max a b := min_le_max
  have hlo_div : min a b * M / D = q := by
    rcases le_total a b with hab | hba
    · rwa [min_eq_left hab]
    · rwa [min_eq_right hba]
  have hhi_div : max a b * M / D = q := by
    rcases le_total a b with hab | hba
    · rwa [max_eq_right hab]
    · rwa [max_eq_left hba]
  have h1 : D * q ≤ min a b * M := by
    rw [← hlo_div]
    exact Nat.mul_div_le (min a b * M) D
  have hmod : (max a b * M) % D ≤ D - 1 :=
    Nat.le_sub_one_of_lt (Nat.mod_lt _ hD)
  have h2 : max a b * M ≤ D * q + (D - 1) := by
    have hdm := Nat.div_add_mod (max a b * M) D
    rw [hhi_div] at hdm
    omega
  have hdiff : (max a b - min a b) * M + min a b * M = max a b * M := by
    rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right M hlo_le_hi)]
  omega

private lemma sqrt_two_mul_geom_sum_inv_sqrt_two_le (N : ℕ) :
    Real.sqrt 2 * (∑ k ∈ Finset.range N, ((Real.sqrt 2)⁻¹) ^ k) ≤ 12 := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr hs2_pos.le
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ hs2_gt1
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hgeom : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hsum_le : ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
    calc
      ∑ k ∈ Finset.range N, r ^ k
          = ((1 - r) * ∑ k ∈ Finset.range N, r ^ k) * (1 - r)⁻¹ := by
            field_simp [h1mr_pos.ne']
      _ = (1 - r ^ N) * (1 - r)⁻¹ := by rw [hgeom]
      _ ≤ 1 * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hr_nonneg N])
            (inv_nonneg.mpr h1mr_pos.le)
      _ = (1 - r)⁻¹ := one_mul _
  have hmul_le : Real.sqrt 2 * ∑ k ∈ Finset.range N, r ^ k ≤ Real.sqrt 2 * (1 - r)⁻¹ :=
    mul_le_mul_of_nonneg_left hsum_le hs2_pos.le
  have hinv2 : 2 * r = Real.sqrt 2 := by
    calc
      2 * r = Real.sqrt 2 ^ 2 * (Real.sqrt 2)⁻¹ := by rw [Real.sq_sqrt zero_le_two]
      _ = Real.sqrt 2 := by rw [sq, mul_assoc, mul_inv_cancel₀ hs2_pos.ne', mul_one]
  have hs2_le : Real.sqrt 2 ≤ 12 / 7 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h12 : Real.sqrt 2 * (1 - r)⁻¹ ≤ 12 := by
    rw [mul_inv_le_iff₀ h1mr_pos]
    nlinarith [hinv2, hs2_le]
  exact hmul_le.trans h12

private lemma rpow_half_mul_sqrt_div_two_pow {n k : ℕ} :
    (2 : ℝ) ^ ((k : ℝ) / 2) * (Real.sqrt 2 * Real.sqrt (n : ℝ) / (2 : ℝ) ^ k) =
      Real.sqrt 2 * (((Real.sqrt 2)⁻¹) ^ k * Real.sqrt (n : ℝ)) := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpow_ne : (Real.sqrt 2) ^ k ≠ 0 := pow_ne_zero k hs2_pos.ne'
  have hrpow : (2 : ℝ) ^ ((k : ℝ) / 2) = (Real.sqrt 2) ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]
  have htwo_pow : (2 : ℝ) ^ k = ((Real.sqrt 2) ^ k) ^ 2 := by
    calc
      (2 : ℝ) ^ k = (Real.sqrt 2 ^ 2) ^ k := by rw [Real.sq_sqrt zero_le_two]
      _ = (Real.sqrt 2 ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hrpow, htwo_pow, inv_pow]
  field_simp [hpow_ne]

/-- **Generic chaining $\gamma_2$ bound for the effective-resistance square-root metric.** For any
connected finite simple graph `G : SimpleGraph V` on `n` vertices,
`ProbabilityTheory.gamma2 Set.univ (fun u v ↦ Real.sqrt (G.effectiveResistance 1 u v)) ≤
12 * Real.sqrt n`. -/
theorem gamma2_sqrt_effectiveResistance_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ProbabilityTheory.gamma2 Set.univ (fun u v ↦ Real.sqrt (G.effectiveResistance 1 u v)) ≤
      12 * Real.sqrt (Fintype.card V) := by
  classical
  let d : V → V → ℝ := fun u v ↦ Real.sqrt (G.effectiveResistance 1 u v)
  by_cases hn : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
    obtain ⟨v₀⟩ := hG.nonempty
    have huniv : (Set.univ : Set V) = {v₀} := by
      ext v
      simp [Subsingleton.elim v v₀]
    have hdiag : d v₀ v₀ ≤ 0 := by simp [d, effectiveResistance_def]
    rw [huniv, gamma2_singleton hdiag]
    positivity
  · obtain ⟨v₀⟩ := hG.nonempty
    obtain ⟨w, hw_cov, hw_len⟩ := exists_closed_walk_covering_univ G hG v₀
    let L : ℕ := w.length
    let k₀ : ℕ := L + 1
    have hcard_le : Fintype.card V ≤ L + 1 := by
      have hsub : (Finset.univ : Finset V) ⊆ w.support.toFinset := fun v _ ↦
        List.mem_toFinset.mpr (hw_cov v)
      have h1 := (Finset.card_le_card hsub).trans w.support.toFinset_card_le
      simpa [L, Walk.length_support] using h1
    have hk₀_card : L + 1 ≤ admissibleCard k₀ := le_admissibleCard k₀
    have hk₀_pos : 1 ≤ k₀ := Nat.le_add_left 1 L
    let τ : V → ℕ := fun v ↦ w.support.idxOf v
    have hτ_get : ∀ v : V, w.getVert (τ v) = v := fun v ↦
      w.getVert_support_idxOf (hw_cov v)
    have hτ_le : ∀ v : V, τ v ≤ L := fun v ↦ by
      have hlt : w.support.idxOf v < w.support.length := List.idxOf_lt_length_of_mem (hw_cov v)
      rw [Walk.length_support] at hlt
      dsimp only [τ, L]
      omega
    let cell : ℕ → ℕ → Set V := fun k q ↦ {v : V | (τ v * admissibleCard k) / (L + 1) = q}
    let A : ℕ → Finset (Set V) := fun k ↦
      if k < k₀ then (Finset.range (admissibleCard k)).image (cell k)
      else Finset.univ.image (fun v : V ↦ ({v} : Set V))
    have hcell_lt : ∀ k (v : V), (τ v * admissibleCard k) / (L + 1) < admissibleCard k :=
      fun k v ↦ by
        refine Nat.div_lt_of_lt_mul ?_
        have hlt : τ v < L + 1 := Nat.lt_succ_of_le (hτ_le v)
        simpa [mul_comm] using Nat.mul_lt_mul_of_pos_left hlt (admissibleCard_pos k)
    have hA_card : ∀ k, (A k).card ≤ admissibleCard k := fun k ↦ by
      dsimp only [A]
      split_ifs with hk
      · exact Finset.card_image_le.trans (by rw [Finset.card_range])
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_univ]
        exact hcard_le.trans (hk₀_card.trans (admissibleCard_mono (Nat.le_of_not_lt hk)))
    have hA_sub : ∀ k, ∀ S ∈ A k, S ⊆ Set.univ := fun _ _ _ ↦ Set.subset_univ _
    have hA_union : ∀ k, (⋃ S ∈ A k, S) = Set.univ := fun k ↦ by
      ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
      dsimp only [A]
      split_ifs with hk
      · exact ⟨cell k ((τ v * admissibleCard k) / (L + 1)),
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hcell_lt k v)), rfl⟩
      · exact ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Set.mem_singleton v⟩
    have hA_disj : ∀ k, (A k : Set (Set V)).PairwiseDisjoint id := fun k S₁ hS₁ S₂ hS₂ hne ↦ by
      dsimp only [A] at hS₁ hS₂
      split_ifs at hS₁ hS₂ with hk
      · obtain ⟨q₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
        obtain ⟨q₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
        exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne (by
          rw [← hv₁, ← hv₂])
      · obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₁)
        obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hS₂)
        exact Set.disjoint_singleton.mpr fun h ↦ hne (by rw [h])
    have hA_nest : ∀ k, ∀ S ∈ A (k + 1), ∃ P ∈ A k, S ⊆ P := fun k S hS ↦ by
      by_cases hk1 : k + 1 < k₀
      · have hk : k < k₀ := Nat.lt_of_succ_lt hk1
        have hS' : S ∈ (Finset.range (admissibleCard (k + 1))).image (cell (k + 1)) := by
          simpa [A, hk1] using hS
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hS'
        let q : ℕ := q' / admissibleBranch k
        have hq_lt : q < admissibleCard k := by
          rw [Nat.div_lt_iff_lt_mul (admissibleBranch_pos k), ← admissibleCard_succ_eq_mul k]
          exact Finset.mem_range.mp hq'
        refine ⟨cell k q, ?_, fun v hv ↦ ?_⟩
        · simpa [A, hk] using Finset.mem_image_of_mem (cell k) (Finset.mem_range.mpr hq_lt)
        · have hv' : (τ v * admissibleCard (k + 1)) / (L + 1) = q' := hv
          change (τ v * admissibleCard k) / (L + 1) = q
          rw [← Nat.mul_div_mul_right (τ v * admissibleCard k) (L + 1) (admissibleBranch_pos k),
            mul_assoc, ← admissibleCard_succ_eq_mul k, ← Nat.div_div_eq_div_mul, hv']
      · by_cases hk : k < k₀
        · have hS' : S ∈ Finset.univ.image (fun v : V ↦ ({v} : Set V)) := by
            simpa [A, hk1] using hS
          obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hS'
          refine ⟨cell k ((τ v * admissibleCard k) / (L + 1)), ?_,
            Set.singleton_subset_iff.mpr rfl⟩
          simpa [A, hk] using
            Finset.mem_image_of_mem (cell k) (Finset.mem_range.mpr (hcell_lt k v))
        · have hAk : A (k + 1) = A k := by simp only [A, hk1, hk, ↓reduceIte]
          exact ⟨S, hAk ▸ hS, subset_rfl⟩
    have hA : IsAdmissiblePartitionSeq Set.univ A :=
      ⟨hA_card, hA_sub, hA_union, hA_disj, hA_nest⟩
    have hdiam_tail : ∀ k, k₀ ≤ k → ∀ x : V, quasiEDiam d (cellOf A k x) = 0 := by
      intro k hk x
      have hmem : ({x} : Set V) ∈ A k := by
        simp [A, Nat.not_lt.mpr hk]
      rw [hA.cellOf_eq_of_mem hmem (Set.mem_singleton x)]
      exact quasiEDiam_singleton (by simp [d, effectiveResistance_def])
    have hdiam_head : ∀ k, k < k₀ → ∀ x : V,
        quasiEDiam d (cellOf A k x) ≤
          ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) / (2 : ℝ) ^ k) := by
      intro k hk x
      let qx : ℕ := (τ x * admissibleCard k) / (L + 1)
      have hmem : cell k qx ∈ A k := by
        simpa [A, hk] using Finset.mem_image_of_mem (cell k) (Finset.mem_range.mpr (hcell_lt k x))
      rw [hA.cellOf_eq_of_mem hmem rfl]
      refine quasiEDiam_le_iff.mpr fun u hu v hv ↦ ENNReal.ofReal_le_ofReal ?_
      have hdiff_nat : (max (τ u) (τ v) - min (τ u) (τ v)) * admissibleCard k ≤ L := by
        simpa using abs_sub_mul_le_of_div_eq (Nat.succ_pos L) hu hv
      have hL_le : (L : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
        have hnat : L ≤ 2 * Fintype.card V := hw_len.trans (by omega)
        exact_mod_cast hnat
      have hdiff_real : ((max (τ u) (τ v) - min (τ u) (τ v) : ℕ) : ℝ) * (admissibleCard k : ℝ) ≤
          2 * (Fintype.card V : ℝ) := by
        exact (by exact_mod_cast hdiff_nat :
          ((max (τ u) (τ v) - min (τ u) (τ v) : ℕ) : ℝ) * (admissibleCard k : ℝ) ≤ (L : ℝ)).trans
          hL_le
      have hadm_pow : ((2 : ℝ) ^ k) ^ 2 ≤ (admissibleCard k : ℝ) := by
        have hnat : 2 ^ (2 * k) ≤ admissibleCard k := two_pow_two_mul_le_admissibleCard k
        rw [← pow_mul, mul_comm k 2]
        exact_mod_cast hnat
      have hres_le : G.effectiveResistance 1 u v ≤
          ((max (τ u) (τ v) - min (τ u) (τ v) : ℕ) : ℝ) := by
        have h1 := effectiveResistance_getVert_le w (hτ_le u) (hτ_le v)
        rwa [hτ_get u, hτ_get v] at h1
      have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 2 := by positivity
      have hadm_pos : (0 : ℝ) < (admissibleCard k : ℝ) := by
        exact_mod_cast admissibleCard_pos k
      have hres_div : G.effectiveResistance 1 u v ≤
          2 * (Fintype.card V : ℝ) / ((2 : ℝ) ^ k) ^ 2 := by
        calc
          G.effectiveResistance 1 u v
              ≤ ((max (τ u) (τ v) - min (τ u) (τ v) : ℕ) : ℝ) := hres_le
          _ ≤ 2 * (Fintype.card V : ℝ) / (admissibleCard k : ℝ) :=
              (le_div_iff₀ hadm_pos).mpr hdiff_real
          _ ≤ 2 * (Fintype.card V : ℝ) / ((2 : ℝ) ^ k) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) hpow_pos hadm_pow
      have hsqrt : Real.sqrt (G.effectiveResistance 1 u v) ≤
          Real.sqrt (2 * (Fintype.card V : ℝ) / ((2 : ℝ) ^ k) ^ 2) :=
        Real.sqrt_le_sqrt hres_div
      have hsimp : Real.sqrt (2 * (Fintype.card V : ℝ) / ((2 : ℝ) ^ k) ^ 2) =
          Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) / (2 : ℝ) ^ k := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
      exact hsqrt.trans_eq hsimp
    have henn : ennrealGamma2 Set.univ d ≤ ENNReal.ofReal (12 * Real.sqrt (Fintype.card V)) := by
      refine ennrealGamma2_le_of_forall hA fun x _ ↦ ?_
      rw [ennrealCellCost_def, tsum_eq_sum (s := Finset.range k₀)]
      · have hterm_le : ∀ k ∈ Finset.range k₀,
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * quasiEDiam d (cellOf A k x) ≤
              ENNReal.ofReal (Real.sqrt 2 * (((Real.sqrt 2)⁻¹) ^ k *
                Real.sqrt (Fintype.card V))) := fun k hk ↦ by
          have hk' : k < k₀ := Finset.mem_range.mp hk
          have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := (Real.rpow_pos_of_pos zero_lt_two _).le
          calc
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) * quasiEDiam d (cellOf A k x)
                ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
                    ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) / (2 : ℝ) ^ k) :=
                  mul_le_mul_right (hdiam_head k hk' x) _
            _ = ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2) *
                    (Real.sqrt 2 * Real.sqrt (Fintype.card V : ℝ) / (2 : ℝ) ^ k)) := by
                  rw [← ENNReal.ofReal_mul h2pos]
            _ = ENNReal.ofReal (Real.sqrt 2 * (((Real.sqrt 2)⁻¹) ^ k *
                    Real.sqrt (Fintype.card V))) := by
                  rw [rpow_half_mul_sqrt_div_two_pow]
        refine (Finset.sum_le_sum hterm_le).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (sqrt_two_mul_geom_sum_inv_sqrt_two_le k₀) (by positivity)
      · intro k hk
        rw [hdiam_tail k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)) x, mul_zero]
    rw [gamma2_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) henn

end Gamma2Bound

end SimpleGraph

end
