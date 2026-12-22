module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.SimpleGraph.ParitySigned
public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Int.GCD

/-!
# Cycle Distance Powers, Circulant Regularity, and Step-Cycle Cut Structure

This module develops structural, metric, degree, and edge-cut theory for distance powers
`(SimpleGraph.cycleGraph n).graphPower d` of cycle graphs and for single-jump circulant
step-graphs `SimpleGraph.stepGraph n j` on `Fin n`:

1. **Cyclic distance metric properties**: complements `SimpleGraph.cycleDist`,
   `SimpleGraph.edist_cycleGraph`, and `SimpleGraph.dist_cycleGraph` (from
   `PaperLib.Combinatorics.VertexSpan.Metric`) with definiteness (`cycleDist_eq_zero_iff`),
   translation invariance (`cycleDist_add_right`, `cycleDist_sub_right`), and the triangle
   inequality (`cycleDist_triangle`).
2. **Powers of cycles and circulant graphs**: characterizes adjacency in
   `(cycleGraph n).graphPower d` via `cycleDist`, identifies `(cycleGraph n).graphPower d` with
   `SimpleGraph.circulantGraph`, proves completeness for `n / 2 ≤ d`, vertex-transitivity,
   connectedness, the exact degree formula for finite circulant graphs
   (`degree_circulantGraph_fin`), and `2 * d`-regularity of `(cycleGraph n).graphPower d` for
   `2 * d < n`.
3. **Step-graphs, edge-disjoint decomposition, and step-cycle cuts**: defines the single-jump
   graph `SimpleGraph.stepGraph n j`, establishes the edge-disjoint decomposition of
   `(cycleGraph n).graphPower d` into `stepGraph n 1, ..., stepGraph n d` (yielding exact
   additivity of `SimpleGraph.edgeBoundaryFinset` sizes across jump lengths), defines step cosets
   `SimpleGraph.stepCoset`, exit/entry sets `SimpleGraph.stepExitFinset` and
   `SimpleGraph.stepEntryFinset`, forward shifts `SimpleGraph.stepAdvance`, and arithmetic-step
   arcs `SimpleGraph.stepArc`, and proves cut evenness, coset decomposition, split-coset lower
   bounds, and the exact characterization of `2`-edge cuts in coprime step-cycles as contiguous
   step arcs.
4. **Concrete `[Nontrivial]` witnesses**: completeness of `C₅²`, non-completeness and
   `4`-regularity of `C₆²`, and explicit step-graph and power-of-cycle cut evaluations on `Fin 6`.

## Main declarations

* **Cyclic distance properties**: `SimpleGraph.cycleDist_eq_zero_iff`,
  `SimpleGraph.cycleDist_add_right`, `SimpleGraph.cycleDist_sub_right`,
  `SimpleGraph.cycleDist_triangle`.
* **Cycle powers and circulants**: `SimpleGraph.cycleGraph_graphPower_adj_iff`,
  `SimpleGraph.cycleGraph_graphPower_adj_iff_modEq`,
  `SimpleGraph.instDecidableRelCycleGraphPowerAdj`,
  `SimpleGraph.cycleGraph_graphPower_eq_circulantGraph`,
  `SimpleGraph.cycleGraph_graphPower_eq_top_of_half_le`,
  `SimpleGraph.cycleGraphPowerAddRightIso`,
  `SimpleGraph.card_edgeBoundaryFinset_cycleGraph_graphPower_map_addRight`,
  `SimpleGraph.isVertexTransitive_cycleGraph_graphPower`,
  `SimpleGraph.connected_cycleGraph_graphPower`, `SimpleGraph.degree_circulantGraph_fin`,
  `SimpleGraph.degree_cycleGraph_graphPower`.
* **Step-graphs and edge-disjoint decomposition**: `SimpleGraph.stepGraph`,
  `SimpleGraph.stepGraph_def`, `SimpleGraph.stepGraph_adj_iff`,
  `SimpleGraph.instDecidableRelStepGraphAdj`, `SimpleGraph.stepGraph_eq_circulantGraph`,
  `SimpleGraph.stepGraphAddRightIso`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_map_addRight`,
  `SimpleGraph.isVertexTransitive_stepGraph`, `SimpleGraph.stepGraph_one_eq_cycleGraph`,
  `SimpleGraph.stepGraph_adj_iff_cycleDist_eq`, `SimpleGraph.disjoint_edgeFinset_stepGraph`,
  `SimpleGraph.edgeFinset_cycleGraph_graphPower_eq_biUnion`,
  `SimpleGraph.card_edgeBoundaryFinset_cycleGraph_graphPower_eq_sum`.
* **Step-cycle cosets, arcs, and cut structure**: `SimpleGraph.stepCoset`,
  `SimpleGraph.stepExitFinset`, `SimpleGraph.stepEntryFinset`, `SimpleGraph.stepAdvance`,
  `SimpleGraph.stepArc`, `SimpleGraph.stepArc_zero_map_addRight`,
  `SimpleGraph.card_filter_step_exit_eq_entry`,
  `SimpleGraph.card_stepExitFinset_eq_card_stepEntryFinset`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_eq_card_transitions`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits`,
  `SimpleGraph.even_card_edgeBoundaryFinset_stepGraph`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_eq_sum_cosets`,
  `SimpleGraph.one_le_card_filter_step_exit_of_split_coset`,
  `SimpleGraph.two_mul_card_split_cosets_le_card_edgeBoundaryFinset_stepGraph`,
  `SimpleGraph.two_mul_gcd_le_card_edgeBoundaryFinset_stepGraph`,
  `SimpleGraph.two_le_card_edgeBoundaryFinset_stepGraph_of_coprime`,
  `SimpleGraph.four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two`,
  `SimpleGraph.exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_stepArc`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_eq_two_iff`.
* **Baseline *rna* numbers and open conjecture**: `SimpleGraph.rnaNumber_cycleGraph`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_of_half_le`,
  `SimpleGraph.CyclePowerRnaConjecture`, `SimpleGraph.cyclePowerRnaConjecture_def`,
  `SimpleGraph.cyclePowerRnaConjecture_iff`.
* **Concrete `[Nontrivial]` witnesses**: `SimpleGraph.cycleGraph_graphPower_five_two_eq_top`,
  `SimpleGraph.not_cycleGraph_graphPower_six_two_eq_top`,
  `SimpleGraph.degree_cycleGraph_graphPower_six_two`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_six_one_arc`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_six_two_arc`,
  `SimpleGraph.card_edgeBoundaryFinset_cycleGraph_graphPower_six_two_arc`.
-/

public section

namespace SimpleGraph

/-! ### 1. Cyclic Distance Metric Properties -/

section CycleDist

private lemma fin_sub_val_add_symm {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    (u - v).val + (v - u).val = n := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := Fin.coe_sub_iff_lt.mpr hlt
    have h2 := Fin.coe_sub_iff_le.mpr hlt.le
    omega
  · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
    have h2 := Fin.coe_sub_iff_lt.mpr hgt
    omega

private lemma fin_sub_val_pos_of_ne {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    1 ≤ (u - v).val := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := Fin.coe_sub_iff_lt.mpr hlt
    have hv := v.isLt
    omega
  · have h1 := Fin.coe_sub_iff_le.mpr hgt.le
    have hlt' : v.val < u.val := hgt
    omega

/-- Circular distance `cycleDist n u v` vanishes if and only if `u = v`. -/
@[simp, grind =]
theorem cycleDist_eq_zero_iff {n : ℕ} {u v : Fin n} : cycleDist n u v = 0 ↔ u = v := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), ← edist_cycleGraph, edist_eq_zero_iff]

/-- Circular distance on `Fin n` is invariant under right translation. -/
@[simp, grind =]
theorem cycleDist_add_right {n : ℕ} (u v c : Fin n) :
    cycleDist n (u + c) (v + c) = cycleDist n u v := by
  have : NeZero n := u.neZero
  rw [cycleDist_def, cycleDist_def, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Circular distance on `Fin n` is invariant under right subtraction. -/
@[simp, grind =]
theorem cycleDist_sub_right {n : ℕ} (u v c : Fin n) :
    cycleDist n (u - c) (v - c) = cycleDist n u v := by
  have : NeZero n := u.neZero
  rw [cycleDist_def, cycleDist_def, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

/-- Triangle inequality for circular distance `SimpleGraph.cycleDist` on `Fin n`. -/
theorem cycleDist_triangle {n : ℕ} (u v w : Fin n) :
    cycleDist n u w ≤ cycleDist n u v + cycleDist n v w := by
  have h := (cycleGraph n).edist_triangle (u := u) (v := v) (w := w)
  rw [edist_cycleGraph, edist_cycleGraph, edist_cycleGraph] at h
  exact_mod_cast h

end CycleDist

/-! ### 2. Powers of Cycles and Circulant Graphs -/

section CyclePowerCirculant

/-- Adjacency in the `d`-th distance power of `cycleGraph n` holds if and only if `u ≠ v` and
`cycleDist n u v ≤ d`. -/
theorem cycleGraph_graphPower_adj_iff {n d : ℕ} {u v : Fin n} :
    ((cycleGraph n).graphPower d).Adj u v ↔ u ≠ v ∧ cycleDist n u v ≤ d := by
  simp [graphPower_adj, edist_cycleGraph]

/-- Modular-arithmetic adjacency characterization for `(cycleGraph n).graphPower d`: distinct
vertices `u ≠ v` in `Fin n` are adjacent iff `v.val ≡ u.val + s [MOD n]` or
`u.val ≡ v.val + s [MOD n]` for some `1 ≤ s ≤ d`. -/
theorem cycleGraph_graphPower_adj_iff_modEq {n d : ℕ} {u v : Fin n} :
    ((cycleGraph n).graphPower d).Adj u v ↔
      u ≠ v ∧ ∃ s ∈ Finset.Icc 1 d,
        v.val ≡ u.val + s [MOD n] ∨ u.val ≡ v.val + s [MOD n] := by
  have : NeZero n := u.neZero
  rw [cycleGraph_graphPower_adj_iff, cycleDist_def]
  refine and_congr_right fun hne ↦ ⟨fun hle ↦ ?_, ?_⟩
  · have h1 : 1 ≤ (v - u).val := fin_sub_val_pos_of_ne hne.symm
    have h2 : 1 ≤ (u - v).val := fin_sub_val_pos_of_ne hne
    rcases min_le_iff.mp hle with hv | hu
    · refine ⟨(v - u).val, Finset.mem_Icc.mpr ⟨h1, hv⟩, Or.inl ?_⟩
      have hadd := congrArg Fin.val (add_sub_cancel u v)
      rw [Fin.val_add] at hadd
      change v.val % n = (u.val + (v - u).val) % n
      rw [Nat.mod_eq_of_lt v.isLt, hadd]
    · refine ⟨(u - v).val, Finset.mem_Icc.mpr ⟨h2, hu⟩, Or.inr ?_⟩
      have hadd := congrArg Fin.val (add_sub_cancel v u)
      rw [Fin.val_add] at hadd
      change u.val % n = (v.val + (u - v).val) % n
      rw [Nat.mod_eq_of_lt u.isLt, hadd]
  · rintro ⟨s, hs, hmod | hmod⟩
    · have hs_le : s ≤ d := (Finset.mem_Icc.mp hs).2
      change v.val % n = (u.val + s) % n at hmod
      have hfin : u + Fin.ofNat n s = v := Fin.ext (by
        simpa [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt v.isLt]
          using hmod.symm)
      have hsub : v - u = Fin.ofNat n s := sub_eq_iff_eq_add'.mpr hfin.symm
      have hval : (v - u).val ≤ s := by
        rw [hsub, Fin.val_ofNat]
        exact Nat.mod_le s n
      exact min_le_of_left_le (hval.trans hs_le)
    · have hs_le : s ≤ d := (Finset.mem_Icc.mp hs).2
      change u.val % n = (v.val + s) % n at hmod
      have hfin : v + Fin.ofNat n s = u := Fin.ext (by
        simpa [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt u.isLt]
          using hmod.symm)
      have hsub : u - v = Fin.ofNat n s := sub_eq_iff_eq_add'.mpr hfin.symm
      have hval : (u - v).val ≤ s := by
        rw [hsub, Fin.val_ofNat]
        exact Nat.mod_le s n
      exact min_le_of_right_le (hval.trans hs_le)

/-- Adjacency in `(cycleGraph n).graphPower d` is decidable via `SimpleGraph.cycleDist`. -/
instance instDecidableRelCycleGraphPowerAdj (n d : ℕ) :
    DecidableRel ((cycleGraph n).graphPower d).Adj :=
  fun _ _ ↦ decidable_of_iff' _ cycleGraph_graphPower_adj_iff

/-- For `NeZero n`, the `d`-th distance power of `cycleGraph n` coincides with the circulant graph
with jump set `{x : Fin n | 1 ≤ x.val ∧ x.val ≤ d}`. -/
theorem cycleGraph_graphPower_eq_circulantGraph {n : ℕ} [NeZero n] (d : ℕ) :
    (cycleGraph n).graphPower d = circulantGraph {x : Fin n | 1 ≤ x.val ∧ x.val ≤ d} := by
  ext u v
  rw [cycleGraph_graphPower_adj_iff, circulantGraph_adj, cycleDist_def]
  simp only [Set.mem_ofPred_eq, min_le_iff]
  refine and_congr_right fun hne ↦ ?_
  have h1 : 1 ≤ (u - v).val := fin_sub_val_pos_of_ne hne
  have h2 : 1 ≤ (v - u).val := fin_sub_val_pos_of_ne hne.symm
  omega

/-- Whenever `n / 2 ≤ d`, the `d`-th distance power of `cycleGraph n` is the complete graph `⊤`. -/
theorem cycleGraph_graphPower_eq_top_of_half_le {n d : ℕ} (hd : n / 2 ≤ d) :
    (cycleGraph n).graphPower d = ⊤ := by
  ext u v
  rw [cycleGraph_graphPower_adj_iff, top_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (cycleDist_le_half u v).trans hd⟩⟩

private lemma card_edgeBoundaryFinset_map_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) (S : Finset V) :
    (H.edgeBoundaryFinset (S.map f.toEquiv.toEmbedding)).card =
      (G.edgeBoundaryFinset S).card := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.map f) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective f.injective h) ?_
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, hcr⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
      rw [Sym2.map_mk, sym2_mem_edgeBoundaryFinset_iff]
      refine ⟨f.map_adj_iff.mpr huv, ?_⟩
      simp only [Finset.mem_map_equiv]
      change (f.symm (f u) ∈ S ∧ f.symm (f v) ∉ S) ∨ (f.symm (f v) ∈ S ∧ f.symm (f u) ∉ S)
      simpa only [RelIso.symm_apply_apply] using hcr
  · intro e' he'
    induction e' using Sym2.inductionOn with
    | _ u' v' =>
      obtain ⟨huv', hcr'⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he'
      refine ⟨s(f.symm u', f.symm v'), ?_, by simp⟩
      rw [sym2_mem_edgeBoundaryFinset_iff]
      simp only [Finset.mem_map_equiv] at hcr'
      exact ⟨f.symm.map_adj_iff.mpr huv', hcr'⟩

/-- Right translation `v ↦ v + c` as a graph automorphism of `(cycleGraph n).graphPower d`. -/
@[expose] def cycleGraphPowerAddRightIso (n d : ℕ) [NeZero n] (c : Fin n) :
    (cycleGraph n).graphPower d ≃g (cycleGraph n).graphPower d :=
  { Equiv.addRight c with
    map_rel_iff' := fun {u v} ↦ by
      simp only [Equiv.coe_addRight, cycleGraph_graphPower_adj_iff, ne_eq, add_left_inj,
        cycleDist_add_right] }

@[simp, grind =]
theorem cycleGraphPowerAddRightIso_apply (n d : ℕ) [NeZero n] (c v : Fin n) :
    cycleGraphPowerAddRightIso n d c v = v + c := rfl

@[simp, grind =]
theorem cycleGraphPowerAddRightIso_symm_apply (n d : ℕ) [NeZero n] (c v : Fin n) :
    (cycleGraphPowerAddRightIso n d c).symm v = v - c := by
  change v + -c = v - c
  rw [sub_eq_add_neg]

/-- Right translation `v ↦ v + c` preserves edge-boundary cardinalities in
`(cycleGraph n).graphPower d`. -/
@[simp, grind =]
theorem card_edgeBoundaryFinset_cycleGraph_graphPower_map_addRight {n d : ℕ} [NeZero n]
    (c : Fin n) (X : Finset (Fin n)) :
    (((cycleGraph n).graphPower d).edgeBoundaryFinset
      (X.map (Equiv.addRight c).toEmbedding)).card =
      (((cycleGraph n).graphPower d).edgeBoundaryFinset X).card :=
  card_edgeBoundaryFinset_map_iso (cycleGraphPowerAddRightIso n d c) X

/-- Every distance power of `cycleGraph n` is vertex-transitive. -/
theorem isVertexTransitive_cycleGraph_graphPower (n d : ℕ) :
    ((cycleGraph n).graphPower d).IsVertexTransitive := isVertexTransitive_iff.mpr fun u v ↦ by
  have : NeZero n := u.neZero
  exact ⟨cycleGraphPowerAddRightIso n d (v - u), add_sub_cancel u v⟩

/-- For `1 ≤ n` and `1 ≤ d`, the `d`-th distance power of `cycleGraph n` is connected. -/
theorem connected_cycleGraph_graphPower {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ((cycleGraph n).graphPower d).Connected := by
  have : NeZero n := ⟨by omega⟩
  exact connected_cycleGraph.mono
    (by simpa only [graphPower_one] using graphPower_mono (G := cycleGraph n) le_rfl hd)

/-- Exact vertex degree of a finite circulant graph on `Fin n` whose jump set `S ⊆ {1, ..., ⌊n/2⌋}`
is specified by natural-number residues: every vertex has degree `2 * S.card - 1` if `n / 2 ∈ S`
with `n` even (`∃ a ∈ S, 2 * a = n`), and `2 * S.card` otherwise. -/
theorem degree_circulantGraph_fin {n : ℕ} [NeZero n] (S : Finset ℕ)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ 2 * a ≤ n) (v : Fin n)
    [DecidableRel (circulantGraph {x : Fin n | x.val ∈ S}).Adj] :
    (circulantGraph {x : Fin n | x.val ∈ S}).degree v =
      if ∃ a ∈ S, 2 * a = n then 2 * S.card - 1 else 2 * S.card := by
  let G := circulantGraph {x : Fin n | x.val ∈ S}
  let posFin : ∀ a ∈ S, Fin n := fun a ha ↦ ⟨a, by have := hS a ha; omega⟩
  let P : Finset (Fin n) := S.attach.image fun x ↦ posFin x.val x.property
  let N : Finset (Fin n) := S.attach.image fun x ↦ -posFin x.val x.property
  have hP_card : P.card = S.card := by
    rw [Finset.card_image_of_injective _ fun x y hxy ↦ Subtype.ext (congrArg Fin.val hxy),
      Finset.card_attach]
  have hN_card : N.card = S.card := by
    rw [Finset.card_image_of_injective _ fun x y hxy ↦
      Subtype.ext (congrArg Fin.val (neg_injective hxy)), Finset.card_attach]
  have hmem_P : ∀ x : Fin n, x ∈ P ↔ x.val ∈ S := fun x ↦ by
    simp only [P, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x.val, hx, Fin.ext rfl⟩⟩
  have hmem_N : ∀ x : Fin n, x ∈ N ↔ (-x).val ∈ S := fun x ↦ by
    simp only [N, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨(-x).val, hx, by simp [posFin]⟩⟩
    have hneg : -x = posFin a ha := by rw [← hax, neg_neg]
    simpa [posFin] using hneg.symm ▸ ha
  have hdeg_eq : G.degree v = (P ∪ N).card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w - v) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset, circulantGraph_adj] at hw
      simp only [Finset.mem_union, hmem_P, hmem_N, neg_sub]
      exact hw.2.symm
    · intro w₁ _ w₂ _ h
      exact sub_left_inj.mp h
    · intro x hx
      refine ⟨v + x, ?_, add_sub_cancel_left v x⟩
      rw [mem_neighborFinset, circulantGraph_adj]
      simp only [Finset.mem_union, hmem_P, hmem_N] at hx
      have hxne : x ≠ 0 := by
        intro h0
        subst h0
        simp only [Fin.val_zero, neg_zero, or_self] at hx
        exact absurd (hS 0 hx).1 (by omega)
      refine ⟨fun h ↦ hxne (by simpa using h.symm), ?_⟩
      simp only [Set.mem_ofPred_eq, sub_add_cancel_left, add_sub_cancel_left]
      exact hx.symm
  have hneg_val : ∀ (a : ℕ) (ha : a ∈ S), (-posFin a ha).val = n - a := fun a ha ↦ by
    have h1 := hS a ha
    rw [Fin.val_neg]
    have hne : posFin a ha ≠ 0 := fun h ↦ by
      have : a = 0 := congrArg Fin.val h
      omega
    simp [hne, posFin]
  rw [hdeg_eq]
  split_ifs with hex
  · obtain ⟨a₀, ha₀, h2a₀⟩ := hex
    have hinter : P ∩ N = {posFin a₀ ha₀} := by
      ext x
      simp only [Finset.mem_inter, hmem_P, hmem_N, Finset.mem_singleton]
      constructor
      · rintro ⟨hxP, hxN⟩
        have h1 := hS x.val hxP
        have h2 := hS (-x).val hxN
        have hne : x ≠ 0 := fun h ↦ by subst h; simp at h1
        have hval_neg : (-x).val = n - x.val := by simp [Fin.val_neg, hne]
        exact Fin.ext (by simp [posFin]; omega)
      · rintro rfl
        refine ⟨ha₀, ?_⟩
        rw [hneg_val a₀ ha₀]
        simpa [show n - a₀ = a₀ by omega] using ha₀
    have hcard_u := Finset.card_union_add_card_inter P N
    rw [hP_card, hN_card, hinter, Finset.card_singleton] at hcard_u
    omega
  · have hdisj : Disjoint P N := by
      rw [Finset.disjoint_left]
      intro x hxP hxN
      rw [hmem_P] at hxP
      rw [hmem_N] at hxN
      have h1 := hS x.val hxP
      have h2 := hS (-x).val hxN
      have hne : x ≠ 0 := fun h ↦ by subst h; simp at h1
      have hval_neg : (-x).val = n - x.val := by simp [Fin.val_neg, hne]
      exact hex ⟨x.val, hxP, by omega⟩
    rw [Finset.card_union_of_disjoint hdisj, hP_card, hN_card]
    omega

/-- For `2 * d < n`, the `d`-th distance power `(cycleGraph n).graphPower d` is `2 * d`-regular. -/
theorem degree_cycleGraph_graphPower {n d : ℕ} (hd : 2 * d < n) (v : Fin n) :
    ((cycleGraph n).graphPower d).degree v = 2 * d := by
  have : NeZero n := ⟨by omega⟩
  let S : Finset ℕ := Finset.Icc 1 d
  have hS : ∀ a ∈ S, 1 ≤ a ∧ 2 * a ≤ n := fun a ha ↦ by
    simp only [S, Finset.mem_Icc] at ha
    omega
  have heq : (cycleGraph n).graphPower d = circulantGraph {x : Fin n | x.val ∈ S} := by
    rw [cycleGraph_graphPower_eq_circulantGraph]
    congr 1
    ext x
    simp [S]
  have hdeg : ((cycleGraph n).graphPower d).degree v =
      (circulantGraph {x : Fin n | x.val ∈ S}).degree v := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1; ext w; simp [heq]
  rw [hdeg, degree_circulantGraph_fin S hS v]
  split_ifs with hex
  · obtain ⟨a, ha, h2a⟩ := hex
    simp only [S, Finset.mem_Icc] at ha
    omega
  · simp [S]

end CyclePowerCirculant

/-! ### 3. Step-Graphs, Edge-Disjoint Decomposition, and Step-Cycle Cuts -/

section StepGraph

/-- The single-jump circulant graph on `Fin n` joining `u` and `v` whenever `u ≠ v` and
`(u - v).val = j` or `(v - u).val = j`. -/
@[expose] def stepGraph (n j : ℕ) : SimpleGraph (Fin n) :=
  fromRel fun u v : Fin n ↦ (u - v).val = j

/-- Definitional unfolding of `SimpleGraph.stepGraph`. -/
theorem stepGraph_def (n j : ℕ) :
    stepGraph n j = fromRel fun u v : Fin n ↦ (u - v).val = j := rfl

/-- Adjacency characterization for `SimpleGraph.stepGraph`. -/
@[simp, grind =]
theorem stepGraph_adj_iff {n j : ℕ} {u v : Fin n} :
    (stepGraph n j).Adj u v ↔ u ≠ v ∧ ((u - v).val = j ∨ (v - u).val = j) :=
  Iff.rfl

/-- Adjacency in `SimpleGraph.stepGraph` is decidable. -/
instance instDecidableRelStepGraphAdj (n j : ℕ) : DecidableRel (stepGraph n j).Adj :=
  fun _ _ ↦ decidable_of_iff' _ stepGraph_adj_iff

/-- For `NeZero n`, `stepGraph n j` equals `circulantGraph {x : Fin n | x.val = j}`. -/
theorem stepGraph_eq_circulantGraph {n : ℕ} [NeZero n] (j : ℕ) :
    stepGraph n j = circulantGraph {x : Fin n | x.val = j} := by
  ext u v
  simp [stepGraph_adj_iff, circulantGraph_adj]

/-- Right translation `v ↦ v + c` as a graph automorphism of `stepGraph n j`. -/
@[expose] def stepGraphAddRightIso (n j : ℕ) [NeZero n] (c : Fin n) :
    stepGraph n j ≃g stepGraph n j :=
  { Equiv.addRight c with
    map_rel_iff' := fun {u v} ↦ by
      simp only [Equiv.coe_addRight, stepGraph_adj_iff, ne_eq, add_left_inj,
        add_sub_add_right_eq_sub] }

@[simp, grind =]
theorem stepGraphAddRightIso_apply (n j : ℕ) [NeZero n] (c v : Fin n) :
    stepGraphAddRightIso n j c v = v + c := rfl

@[simp, grind =]
theorem stepGraphAddRightIso_symm_apply (n j : ℕ) [NeZero n] (c v : Fin n) :
    (stepGraphAddRightIso n j c).symm v = v - c := by
  change v + -c = v - c
  rw [sub_eq_add_neg]

/-- Right translation `v ↦ v + c` preserves edge-boundary cardinalities in `stepGraph n j`. -/
@[simp, grind =]
theorem card_edgeBoundaryFinset_stepGraph_map_addRight {n j : ℕ} [NeZero n]
    (c : Fin n) (X : Finset (Fin n)) :
    ((stepGraph n j).edgeBoundaryFinset (X.map (Equiv.addRight c).toEmbedding)).card =
      ((stepGraph n j).edgeBoundaryFinset X).card :=
  card_edgeBoundaryFinset_map_iso (stepGraphAddRightIso n j c) X

/-- Every step-graph `SimpleGraph.stepGraph n j` is vertex-transitive. -/
theorem isVertexTransitive_stepGraph (n j : ℕ) : (stepGraph n j).IsVertexTransitive :=
  isVertexTransitive_iff.mpr fun u v ↦ by
    have : NeZero n := u.neZero
    exact ⟨stepGraphAddRightIso n j (v - u), add_sub_cancel u v⟩

/-- For `2 ≤ n`, the unit step-graph `stepGraph n 1` equals `cycleGraph n`. -/
theorem stepGraph_one_eq_cycleGraph {n : ℕ} (hn : 2 ≤ n) : stepGraph n 1 = cycleGraph n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ext u v
  rw [stepGraph_adj_iff, cycleGraph_adj]
  simp only [Fin.ext_iff, Fin.val_one' (m + 2), Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  simp at h

/-- When `1 ≤ j` and `2 * j < n`, adjacency in `stepGraph n j` is equivalent to
`cycleDist n u v = j`. -/
theorem stepGraph_adj_iff_cycleDist_eq {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j < n) {u v : Fin n} :
    (stepGraph n j).Adj u v ↔ cycleDist n u v = j := by
  rw [stepGraph_adj_iff, cycleDist_def]
  constructor
  · rintro ⟨hne, h | h⟩
    · have hsum := fin_sub_val_add_symm hne
      omega
    · have hsum := fin_sub_val_add_symm hne
      omega
  · intro hmin
    have hne : u ≠ v := by
      rintro rfl
      have h0 : cycleDist n u u = 0 := cycleDist_self u
      rw [cycleDist_def] at h0
      omega
    exact ⟨hne, by omega⟩

/-- Step-graphs with distinct jump lengths `1 ≤ i, j` satisfying `2 * i < n` and `2 * j < n` have
disjoint edge finsets. -/
theorem disjoint_edgeFinset_stepGraph {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hi2 : 2 * i < n) (hj2 : 2 * j < n) (hne : i ≠ j) :
    Disjoint (stepGraph n i).edgeFinset (stepGraph n j).edgeFinset := by
  rw [Finset.disjoint_left]
  intro e hei hej
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, stepGraph_adj_iff_cycleDist_eq hi hi2] at hei
    rw [mem_edgeFinset, mem_edgeSet, stepGraph_adj_iff_cycleDist_eq hj hj2] at hej
    exact hne (hei.symm.trans hej)

/-- For `2 * d < n`, the edge finset of `(cycleGraph n).graphPower d` decomposes as the union of
the edge finsets of `stepGraph n j` for `j ∈ Finset.Icc 1 d`. -/
theorem edgeFinset_cycleGraph_graphPower_eq_biUnion {n d : ℕ} (hd : 2 * d < n) :
    ((cycleGraph n).graphPower d).edgeFinset =
      (Finset.Icc 1 d).biUnion fun j ↦ (stepGraph n j).edgeFinset := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [mem_edgeFinset, mem_edgeSet, cycleGraph_graphPower_adj_iff, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hne, hle⟩
      have hpos : 1 ≤ cycleDist n u v := by
        have hne0 : cycleDist n u v ≠ 0 := mt cycleDist_eq_zero_iff.mp hne
        omega
      refine ⟨cycleDist n u v, ⟨hpos, hle⟩, ?_⟩
      exact (stepGraph_adj_iff_cycleDist_eq hpos (by omega)).mpr rfl
    · rintro ⟨j, ⟨hj1, hjd⟩, hadj⟩
      have hdist := (stepGraph_adj_iff_cycleDist_eq hj1 (by omega)).mp hadj
      exact ⟨hadj.ne, hdist.le.trans hjd⟩

/-- For `2 * d < n` and any vertex subset `X ⊆ Fin n`, the edge-boundary cardinality of `X` in
`(cycleGraph n).graphPower d` equals the sum of its edge-boundary cardinalities in `stepGraph n j`
over `j ∈ Finset.Icc 1 d`. -/
theorem card_edgeBoundaryFinset_cycleGraph_graphPower_eq_sum {n d : ℕ} (hd : 2 * d < n)
    (X : Finset (Fin n)) :
    (((cycleGraph n).graphPower d).edgeBoundaryFinset X).card =
      ∑ j ∈ Finset.Icc 1 d, ((stepGraph n j).edgeBoundaryFinset X).card := by
  have hbi : ((cycleGraph n).graphPower d).edgeBoundaryFinset X =
      (Finset.Icc 1 d).biUnion fun j ↦ (stepGraph n j).edgeBoundaryFinset X := by
    ext e
    simp only [mem_edgeBoundaryFinset_iff, Finset.mem_biUnion, ← mem_edgeFinset,
      edgeFinset_cycleGraph_graphPower_eq_biUnion hd]
    constructor
    · rintro ⟨⟨j, hj, hej⟩, hcr⟩
      exact ⟨j, hj, hej, hcr⟩
    · rintro ⟨j, hj, hej, hcr⟩
      exact ⟨⟨j, hj, hej⟩, hcr⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 d : Set ℕ)
      fun j ↦ (stepGraph n j).edgeBoundaryFinset X := by
    intro i hi j hj hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
    refine (disjoint_edgeFinset_stepGraph hi.1 hj.1 (by omega) (by omega) hne).mono ?_ ?_
    · intro e he
      exact mem_edgeFinset.mpr (mem_edgeBoundaryFinset_iff.mp he).1
    · intro e he
      exact mem_edgeFinset.mpr (mem_edgeBoundaryFinset_iff.mp he).1
  rw [hbi, Finset.card_biUnion hdisj]

/-- The `r`-th residue class modulo `Nat.gcd n j` inside `Fin n` (one orbit of the step
`v ↦ v + j`). -/
@[expose] def stepCoset (n j r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v.val % Nat.gcd n j = r

/-- Definitional unfolding of `SimpleGraph.stepCoset`. -/
theorem stepCoset_def (n j r : ℕ) :
    stepCoset n j r = Finset.univ.filter fun v : Fin n ↦ v.val % Nat.gcd n j = r := rfl

/-- Membership characterization for `SimpleGraph.stepCoset`. -/
@[simp, grind =]
theorem mem_stepCoset_iff {n j r : ℕ} {v : Fin n} :
    v ∈ stepCoset n j r ↔ v.val % Nat.gcd n j = r := by
  simp [stepCoset_def]

/-- Adding a step `⟨j, hj⟩` preserves residue classes modulo `Nat.gcd n j`. -/
theorem mem_stepCoset_add_step_iff {n j r : ℕ} (hj : j < n) (v : Fin n) :
    v + ⟨j, hj⟩ ∈ stepCoset n j r ↔ v ∈ stepCoset n j r := by
  simp only [mem_stepCoset_iff, Fin.val_add]
  have hmod : ((v.val + j) % n) % Nat.gcd n j = v.val % Nat.gcd n j := by
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left n j), Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp (Nat.gcd_dvd_right n j), add_zero, Nat.mod_mod]
  rw [hmod]

/-- The set of vertices `v ∈ X` whose forward `j`-step `v + ⟨j, hj⟩` exits `X`. -/
@[expose] def stepExitFinset (n j : ℕ) (hj : j < n) (X : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v ∈ X ∧ v + ⟨j, hj⟩ ∉ X

/-- Definitional unfolding of `SimpleGraph.stepExitFinset`. -/
theorem stepExitFinset_def (n j : ℕ) (hj : j < n) (X : Finset (Fin n)) :
    stepExitFinset n j hj X = Finset.univ.filter fun v : Fin n ↦ v ∈ X ∧ v + ⟨j, hj⟩ ∉ X := rfl

/-- Membership characterization for `SimpleGraph.stepExitFinset`. -/
@[simp, grind =]
theorem mem_stepExitFinset_iff {n j : ℕ} {hj : j < n} {X : Finset (Fin n)} {v : Fin n} :
    v ∈ stepExitFinset n j hj X ↔ v ∈ X ∧ v + ⟨j, hj⟩ ∉ X := by
  simp [stepExitFinset_def]

/-- The set of vertices `v ∉ X` whose forward `j`-step `v + ⟨j, hj⟩` enters `X`. -/
@[expose] def stepEntryFinset (n j : ℕ) (hj : j < n) (X : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v ∉ X ∧ v + ⟨j, hj⟩ ∈ X

/-- Definitional unfolding of `SimpleGraph.stepEntryFinset`. -/
theorem stepEntryFinset_def (n j : ℕ) (hj : j < n) (X : Finset (Fin n)) :
    stepEntryFinset n j hj X = Finset.univ.filter fun v : Fin n ↦ v ∉ X ∧ v + ⟨j, hj⟩ ∈ X := rfl

/-- Membership characterization for `SimpleGraph.stepEntryFinset`. -/
@[simp, grind =]
theorem mem_stepEntryFinset_iff {n j : ℕ} {hj : j < n} {X : Finset (Fin n)} {v : Fin n} :
    v ∈ stepEntryFinset n j hj X ↔ v ∉ X ∧ v + ⟨j, hj⟩ ∈ X := by
  simp [stepEntryFinset_def]

/-- The vertex reached from `a : Fin n` after `t` forward steps of length `j` modulo `n`. -/
@[expose] def stepAdvance {n : ℕ} (j : ℕ) (a : Fin n) (t : ℕ) : Fin n :=
  ⟨(a.val + t * j) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- Definitional unfolding of `SimpleGraph.stepAdvance`. -/
theorem stepAdvance_def {n : ℕ} (j : ℕ) (a : Fin n) (t : ℕ) :
    stepAdvance j a t = ⟨(a.val + t * j) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := rfl

/-- Taking zero steps leaves a vertex fixed. -/
@[simp, grind =]
theorem stepAdvance_zero {n : ℕ} (j : ℕ) (a : Fin n) : stepAdvance j a 0 = a := by
  apply Fin.ext
  simp [stepAdvance_def, Nat.mod_eq_of_lt a.isLt]

/-- One additional forward step adds `⟨j, hj⟩` in `Fin n`. -/
theorem stepAdvance_succ {n j : ℕ} (hj : j < n) (a : Fin n) (t : ℕ) :
    stepAdvance j a (t + 1) = stepAdvance j a t + ⟨j, hj⟩ := by
  apply Fin.ext
  simp only [stepAdvance_def, Fin.val_add, Nat.mod_add_mod]
  congr 1
  ring

/-- Stepping by `s` and then by `t` equals stepping by `s + t`. -/
theorem stepAdvance_add {n : ℕ} (j : ℕ) (a : Fin n) (s t : ℕ) :
    stepAdvance j (stepAdvance j a s) t = stepAdvance j a (s + t) := by
  apply Fin.ext
  simp only [stepAdvance_def, Nat.mod_add_mod]
  congr 1
  ring

/-- Forward stepping preserves residue classes modulo `Nat.gcd n j`. -/
theorem stepAdvance_mod_gcd {n : ℕ} (j : ℕ) (a : Fin n) (t : ℕ) :
    (stepAdvance j a t).val % Nat.gcd n j = a.val % Nat.gcd n j := by
  simp only [stepAdvance_def]
  rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left n j), Nat.add_mod,
    Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_right n j) t), add_zero,
    Nat.mod_mod]

/-- Advancing by `n / Nat.gcd n j` steps returns to the starting vertex `a`. -/
theorem stepAdvance_div_gcd {n : ℕ} (j : ℕ) (a : Fin n) :
    stepAdvance j a (n / Nat.gcd n j) = a := by
  apply Fin.ext
  simp only [stepAdvance_def]
  have hdvd : n ∣ (n / Nat.gcd n j) * j := by
    have hmul : (n / Nat.gcd n j) * j = n * (j / Nat.gcd n j) := by
      have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
      have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right n j)
      have hgpos : 0 < Nat.gcd n j := Nat.gcd_pos_of_pos_left j (Nat.zero_lt_of_lt a.isLt)
      apply Nat.eq_of_mul_eq_mul_right hgpos
      calc
        (n / Nat.gcd n j) * j * Nat.gcd n j
            = (n / Nat.gcd n j * Nat.gcd n j) * j := by ring
        _ = n * j := by rw [h1]
        _ = n * (j / Nat.gcd n j * Nat.gcd n j) := by rw [h2]
        _ = n * (j / Nat.gcd n j) * Nat.gcd n j := by ring
    exact ⟨j / Nat.gcd n j, hmul⟩
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt a.isLt]

/-- For `NeZero n` and `j < n`, `stepAdvance j a t` equals `a + Fin.ofNat n t * ⟨j, hj⟩`. -/
theorem stepAdvance_eq_add_mul {n j : ℕ} [NeZero n] (hj : j < n) (a : Fin n) (t : ℕ) :
    stepAdvance j a t = a + Fin.ofNat n t * ⟨j, hj⟩ := by
  apply Fin.ext
  simp only [stepAdvance_def, Fin.val_add, Fin.val_mul, Fin.val_ofNat, Nat.mod_mul_mod,
    Nat.add_mod_mod]

/-- The map `t ↦ stepAdvance j a t` is injective on `{0, ..., n / Nat.gcd n j - 1}`. -/
theorem stepAdvance_injOn_range_div_gcd {n : ℕ} (j : ℕ) (a : Fin n) :
    Set.InjOn (stepAdvance j a) (Finset.range (n / Nat.gcd n j) : Set ℕ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  have hn : 0 < n := Nat.zero_lt_of_lt a.isLt
  have hg : 0 < Nat.gcd n j := Nat.gcd_pos_of_pos_left j hn
  have hval : (a.val + t₁ * j) % n = (a.val + t₂ * j) % n := congrArg Fin.val heq
  suffices hle : ∀ s₁ s₂ : ℕ, s₁ ≤ s₂ → s₂ < n / Nat.gcd n j →
      (a.val + s₁ * j) % n = (a.val + s₂ * j) % n → s₁ = s₂ by
    rcases le_total t₁ t₂ with h | h
    · exact hle t₁ t₂ h ht₂ hval
    · exact (hle t₂ t₁ h ht₁ hval.symm).symm
  intro s₁ s₂ hle hs₂ hmod
  have hdvd_n : n ∣ (s₂ - s₁) * j := by
    have hdiff : (n : ℤ) ∣ ((a.val + s₂ * j : ℕ) : ℤ) - ((a.val + s₁ * j : ℕ) : ℤ) :=
      Int.dvd_of_emod_eq_zero (by
        rw [Int.sub_emod, show ((a.val + s₂ * j : ℕ) : ℤ) % n = ((a.val + s₁ * j : ℕ) : ℤ) % n
          from by exact_mod_cast hmod.symm, sub_self, Int.zero_emod])
    have heq_sub : ((a.val + s₂ * j : ℕ) : ℤ) - ((a.val + s₁ * j : ℕ) : ℤ) =
        (((s₂ - s₁) * j : ℕ) : ℤ) := by
      have hmul_le : s₁ * j ≤ s₂ * j := Nat.mul_le_mul_right j hle
      have hnat : (a.val + s₂ * j) - (a.val + s₁ * j) = (s₂ - s₁) * j := by
        rw [Nat.add_sub_add_left, ← Nat.sub_mul]
      zify [Nat.add_le_add_left hmul_le a.val] at hnat
      exact hnat
    rw [heq_sub] at hdiff
    exact Int.ofNat_dvd.mp hdiff
  have hdvd_div : n / Nat.gcd n j ∣ (s₂ - s₁) * (j / Nat.gcd n j) := by
    rcases hdvd_n with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hg
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right n j)
    calc
      (s₂ - s₁) * (j / Nat.gcd n j) * Nat.gcd n j
          = (s₂ - s₁) * (j / Nat.gcd n j * Nat.gcd n j) := by ring
      _ = (s₂ - s₁) * j := by rw [h2]
      _ = n * q := hq
      _ = (n / Nat.gcd n j * Nat.gcd n j) * q := by rw [h1]
      _ = n / Nat.gcd n j * q * Nat.gcd n j := by ring
  have hcop : Nat.Coprime (n / Nat.gcd n j) (j / Nat.gcd n j) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hdvd_diff : n / Nat.gcd n j ∣ s₂ - s₁ := hcop.dvd_of_dvd_mul_right hdvd_div
  have hzero : s₂ - s₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff (by omega)
  omega

/-- Two vertices of `Fin n` in the same residue class modulo `Nat.gcd n j` lie in the same forward
`j`-step orbit: `stepAdvance j x t = y` for some `t < n / Nat.gcd n j`. -/
theorem exists_stepAdvance_eq_of_mod_gcd_eq {n j : ℕ} {x y : Fin n}
    (hxy : x.val % Nat.gcd n j = y.val % Nat.gcd n j) :
    ∃ t : ℕ, t < n / Nat.gcd n j ∧ stepAdvance j x t = y := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  have hg : 0 < Nat.gcd n j := Nat.gcd_pos_of_pos_left j hn
  have hm_pos : 0 < n / Nat.gcd n j :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n j)) hg
  have hgdvd : (Nat.gcd n j : ℤ) ∣ (y.val : ℤ) - (x.val : ℤ) := by
    have hmod_z : (x.val : ℤ) % (Nat.gcd n j : ℤ) = (y.val : ℤ) % (Nat.gcd n j : ℤ) := by
      exact_mod_cast hxy
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_z, sub_self, Int.zero_emod])
  rcases hgdvd with ⟨q, hq⟩
  set m : ℕ := n / Nat.gcd n j
  have hbez := Nat.gcd_eq_gcd_ab n j
  let r : ℤ := (Nat.gcdB n j * q) % (m : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (by positivity)
  have hr_lt : r < (m : ℤ) := Int.emod_lt_of_pos _ (by positivity)
  refine ⟨r.toNat, by omega, ?_⟩
  apply Fin.ext
  simp only [stepAdvance_def]
  have hrt : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hmdvd : (m : ℤ) ∣ (r.toNat : ℤ) - Nat.gcdB n j * q := by
    rw [hrt]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod])
  rcases hmdvd with ⟨k, hk⟩
  have hnj : (n : ℤ) ∣ (m : ℤ) * (j : ℤ) := by
    refine ⟨(j / Nat.gcd n j : ℕ), ?_⟩
    have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left n j)
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_right n j)
    have hnat : m * j = n * (j / Nat.gcd n j) := by
      apply Nat.eq_of_mul_eq_mul_right hg
      calc
        m * j * Nat.gcd n j = (m * Nat.gcd n j) * j := by ring
        _ = n * j := by rw [h1]
        _ = n * (j / Nat.gcd n j * Nat.gcd n j) := by rw [h2]
        _ = n * (j / Nat.gcd n j) * Nat.gcd n j := by ring
    exact_mod_cast hnat
  rcases hnj with ⟨c, hc⟩
  have hndvd : (n : ℤ) ∣ ((x.val + r.toNat * j : ℕ) : ℤ) - (y.val : ℤ) := by
    refine ⟨c * k - Nat.gcdA n j * q, ?_⟩
    have hstep1 : ((r.toNat : ℤ) - Nat.gcdB n j * q) * (j : ℤ) = (n : ℤ) * (c * k) := by
      calc
        ((r.toNat : ℤ) - Nat.gcdB n j * q) * (j : ℤ)
            = (m : ℤ) * k * (j : ℤ) := by rw [hk]
        _ = (m : ℤ) * (j : ℤ) * k := by ring
        _ = (n : ℤ) * c * k := by rw [hc]
        _ = (n : ℤ) * (c * k) := by ring
    have hstep2 : (y.val : ℤ) - (x.val : ℤ) =
        (n : ℤ) * (Nat.gcdA n j * q) + (j : ℤ) * (Nat.gcdB n j * q) := by
      calc
        (y.val : ℤ) - (x.val : ℤ) = (Nat.gcd n j : ℤ) * q := hq
        _ = ((n : ℤ) * Nat.gcdA n j + (j : ℤ) * Nat.gcdB n j) * q := by rw [hbez]
        _ = (n : ℤ) * (Nat.gcdA n j * q) + (j : ℤ) * (Nat.gcdB n j * q) := by ring
    push_cast
    linarith
  rcases hndvd with ⟨z, hz⟩
  have hmod_z : ((x.val + r.toNat * j : ℕ) : ℤ) % (n : ℤ) = (y.val : ℤ) % (n : ℤ) := by
    have hsum : ((x.val + r.toNat * j : ℕ) : ℤ) = (y.val : ℤ) + (n : ℤ) * z := by linarith
    rw [hsum, Int.add_mul_emod_self_left]
  have hmod_n : (x.val + r.toNat * j) % n = y.val % n := by exact_mod_cast hmod_z
  rw [hmod_n, Nat.mod_eq_of_lt y.isLt]

/-- The `m`-vertex arithmetic-step arc `{a, a + j, ..., a + (m - 1) j}` in `Fin n`. -/
@[expose] def stepArc {n : ℕ} (j : ℕ) (a : Fin n) (m : ℕ) : Finset (Fin n) :=
  (Finset.range m).image (stepAdvance j a)

/-- Definitional unfolding of `SimpleGraph.stepArc`. -/
theorem stepArc_def {n : ℕ} (j : ℕ) (a : Fin n) (m : ℕ) :
    stepArc j a m = (Finset.range m).image (stepAdvance j a) := rfl

/-- Membership characterization for `SimpleGraph.stepArc`. -/
@[simp, grind =]
theorem mem_stepArc_iff {n : ℕ} {j : ℕ} {a v : Fin n} {m : ℕ} :
    v ∈ stepArc j a m ↔ ∃ t < m, stepAdvance j a t = v := by
  simp [stepArc_def]

/-- The length-`0` step arc is empty. -/
@[simp]
theorem stepArc_zero {n : ℕ} (j : ℕ) (a : Fin n) : stepArc j a 0 = ∅ := by
  simp [stepArc_def]

/-- Translating `stepArc j 0 m` on the right by `a` yields `stepArc j a m`. -/
@[simp, grind =]
theorem stepArc_zero_map_addRight {n : ℕ} [NeZero n] (j : ℕ) (a : Fin n) (m : ℕ) :
    (stepArc j (0 : Fin n) m).map (Equiv.addRight a).toEmbedding = stepArc j a m := by
  have hshift : ∀ t : ℕ, stepAdvance j (0 : Fin n) t + a = stepAdvance j a t := fun t ↦ by
    apply Fin.ext
    simp only [stepAdvance_def, Fin.val_zero, zero_add, Fin.val_add, Nat.mod_add_mod]
    congr 1; ring
  ext v
  simp only [Finset.mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight, mem_stepArc_iff]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  rw [← hshift t]
  exact ⟨fun h ↦ by rw [h, neg_add_cancel_right], fun h ↦ by rw [← h, add_neg_cancel_right]⟩

/-- Explicit `Fin n` arithmetic form of `stepArc j a m` when `NeZero n` and `j < n`. -/
theorem stepArc_eq_image_add_mul {n j : ℕ} [NeZero n] (hj : j < n) (a : Fin n) (m : ℕ) :
    stepArc j a m = (Finset.range m).image fun t : ℕ ↦ a + Fin.ofNat n t * ⟨j, hj⟩ := by
  rw [stepArc_def]
  refine Finset.image_congr fun t _ ↦ stepAdvance_eq_add_mul hj a t

/-- Unit-step arcs in `Fin n` are cyclic intervals `{a, a + 1, ..., a + (m - 1)}`. -/
theorem stepArc_one_eq_image_add {n : ℕ} [NeZero n] (a : Fin n) (m : ℕ) :
    stepArc 1 a m = (Finset.range m).image fun t : ℕ ↦ a + Fin.ofNat n t := by
  rw [stepArc_def]
  refine Finset.image_congr fun t _ ↦ ?_
  apply Fin.ext
  simp only [stepAdvance_def, mul_one, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]

/-- Any step arc of length `m ≤ n / Nat.gcd n j` has cardinality `m`. -/
theorem card_stepArc_of_le_div_gcd {n j m : ℕ} (a : Fin n) (hm : m ≤ n / Nat.gcd n j) :
    (stepArc j a m).card = m := by
  rw [stepArc_def, Finset.card_image_of_injOn, Finset.card_range]
  exact (stepAdvance_injOn_range_div_gcd j a).mono fun t ht ↦ by
    simp only [Finset.mem_coe, Finset.mem_range] at ht ⊢
    omega

/-- When `Nat.gcd n j = 1` and `m ≤ n`, `stepArc j a m` has cardinality `m`. -/
theorem card_stepArc_of_coprime {n j m : ℕ} (hcop : Nat.gcd n j = 1) (a : Fin n) (hm : m ≤ n) :
    (stepArc j a m).card = m :=
  card_stepArc_of_le_div_gcd a (by simpa [hcop] using hm)

/-- On any subset `C ⊆ Fin n` invariant under `v ↦ v + ⟨j, hj⟩`, the number of forward exits from
`X` inside `C` equals the number of forward entries into `X` inside `C`. -/
theorem card_filter_step_exit_eq_entry {n j : ℕ} (hj : j < n) {C : Finset (Fin n)}
    (hC : ∀ v : Fin n, v ∈ C ↔ v + ⟨j, hj⟩ ∈ C) (X : Finset (Fin n)) :
    (C.filter fun v ↦ v ∈ X ∧ v + ⟨j, hj⟩ ∉ X).card =
      (C.filter fun v ↦ v ∉ X ∧ v + ⟨j, hj⟩ ∈ X).card := by
  have : NeZero n := ⟨by omega⟩
  have hshift :
      (C.filter fun v ↦ v + ⟨j, hj⟩ ∈ X).card = (C.filter fun v ↦ v ∈ X).card := by
    refine Finset.card_bij (fun v _ ↦ v + ⟨j, hj⟩) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨(hC v).mp hv.1, hv.2⟩
    · intro v₁ _ v₂ _ h
      exact add_right_cancel h
    · intro w hw
      simp only [Finset.mem_filter] at hw
      refine ⟨w - ⟨j, hj⟩, ?_, sub_add_cancel w ⟨j, hj⟩⟩
      simp only [Finset.mem_filter, sub_add_cancel]
      exact ⟨(hC (w - ⟨j, hj⟩)).mpr (by simpa [sub_add_cancel] using hw.1), hw.2⟩
  have hsplit1 : (C.filter fun v ↦ v ∈ X).card =
      (C.filter fun v ↦ v ∈ X ∧ v + ⟨j, hj⟩ ∈ X).card +
        (C.filter fun v ↦ v ∈ X ∧ v + ⟨j, hj⟩ ∉ X).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hv : v + ⟨j, hj⟩ ∈ X <;> simp [hv]
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2
      exact hv2.2.2 hv1.2.2
  have hsplit2 : (C.filter fun v ↦ v + ⟨j, hj⟩ ∈ X).card =
      (C.filter fun v ↦ v ∈ X ∧ v + ⟨j, hj⟩ ∈ X).card +
        (C.filter fun v ↦ v ∉ X ∧ v + ⟨j, hj⟩ ∈ X).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases hv : v ∈ X <;> simp [hv]
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2
      exact hv2.2.1 hv1.2.1
  omega

/-- Globally on `Fin n`, the number of forward exits from `X` equals the number of forward entries
into `X`. -/
theorem card_stepExitFinset_eq_card_stepEntryFinset {n j : ℕ} (hj : j < n) (X : Finset (Fin n)) :
    (stepExitFinset n j hj X).card = (stepEntryFinset n j hj X).card :=
  card_filter_step_exit_eq_entry hj (fun _ ↦ by simp) X

/-- For `1 ≤ j` and `2 * j < n`, the edge-boundary cardinality of `X` in `stepGraph n j` equals the
number of vertices `v : Fin n` where `v` and `v + ⟨j, _⟩` lie on opposite sides of `X`. -/
theorem card_edgeBoundaryFinset_stepGraph_eq_card_transitions {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (X : Finset (Fin n)) :
    ((stepGraph n j).edgeBoundaryFinset X).card =
      (Finset.univ.filter fun v : Fin n ↦
        (v ∈ X ∧ v + ⟨j, by omega⟩ ∉ X) ∨ (v ∉ X ∧ v + ⟨j, by omega⟩ ∈ X)).card := by
  have : NeZero n := ⟨by omega⟩
  let s : Fin n := ⟨j, by omega⟩
  symm
  refine Finset.card_bij (fun v _ ↦ s(v, v + s)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [sym2_mem_edgeBoundaryFinset_iff, stepGraph_adj_iff]
    have hne : v ≠ v + s := fun h ↦ by
      have hs0 : s = 0 := by simpa using h.symm
      have : j = 0 := congrArg Fin.val hs0
      omega
    have hsub : (v + s - v).val = j := by simp [s]
    refine ⟨⟨hne, Or.inr hsub⟩, ?_⟩
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
  · intro u _ v _ hsym
    rcases Sym2.eq_iff.mp hsym with ⟨huv, _⟩ | ⟨h1, h2⟩
    · exact huv
    · exfalso
      have h2s : s + s = 0 := by
        have hsum : u + (s + s) = u := by
          rw [← add_assoc, h2, ← h1]
        simpa using hsum
      have hval : (s + s).val = 2 * j := by
        simp only [Fin.val_add, s]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have h0 : (s + s).val = 0 := congrArg Fin.val h2s
      omega
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u w =>
      obtain ⟨hadj, hcr⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
      obtain ⟨_, huw | hwu⟩ := stepGraph_adj_iff.mp hadj
      · have hs_eq : u - w = s := Fin.ext huw
        have hu_eq : u = w + s := eq_add_of_sub_eq' hs_eq
        subst hu_eq
        refine ⟨w, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hcr with ⟨hu, hw⟩ | ⟨hw, hu⟩
        · exact Or.inr ⟨hw, hu⟩
        · exact Or.inl ⟨hw, hu⟩
      · have hs_eq : w - u = s := Fin.ext hwu
        have hw_eq : w = u + s := eq_add_of_sub_eq' hs_eq
        subst hw_eq
        refine ⟨u, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hcr with ⟨hu, hw⟩ | ⟨hw, hu⟩
        · exact Or.inl ⟨hu, hw⟩
        · exact Or.inr ⟨hu, hw⟩

/-- For `1 ≤ j` and `2 * j < n`, the edge-boundary cardinality of `X` in `stepGraph n j` equals
twice the number of forward exits from `X`. -/
theorem card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (X : Finset (Fin n)) :
    ((stepGraph n j).edgeBoundaryFinset X).card =
      2 * (stepExitFinset n j (by omega) X).card := by
  rw [card_edgeBoundaryFinset_stepGraph_eq_card_transitions hj1 hj2 X]
  have hunion :
      (Finset.univ.filter fun v : Fin n ↦
        (v ∈ X ∧ v + ⟨j, by omega⟩ ∉ X) ∨ (v ∉ X ∧ v + ⟨j, by omega⟩ ∈ X)) =
      stepExitFinset n j (by omega) X ∪ stepEntryFinset n j (by omega) X := by
    ext v
    simp [stepExitFinset_def, stepEntryFinset_def]
  have hdisj : Disjoint (stepExitFinset n j (by omega) X) (stepEntryFinset n j (by omega) X) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (mem_stepEntryFinset_iff.mp hv2).1 (mem_stepExitFinset_iff.mp hv1).1
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_stepExitFinset_eq_card_stepEntryFinset (by omega) X, two_mul]

/-- Every edge-cut cardinality in `stepGraph n j` (for `1 ≤ j` and `2 * j < n`) is even. -/
theorem even_card_edgeBoundaryFinset_stepGraph {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (X : Finset (Fin n)) :
    Even ((stepGraph n j).edgeBoundaryFinset X).card := by
  rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits hj1 hj2 X]
  exact even_two_mul _

/-- Coset decomposition of the edge boundary in `stepGraph n j`: for `1 ≤ j` and `2 * j < n`, the
edge-boundary cardinality of `X` equals the sum over `r < Nat.gcd n j` of twice the number of
forward exits from `X` in `stepCoset n j r`. -/
theorem card_edgeBoundaryFinset_stepGraph_eq_sum_cosets {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (X : Finset (Fin n)) :
    ((stepGraph n j).edgeBoundaryFinset X).card =
      ∑ r ∈ Finset.range (Nat.gcd n j),
        2 * ((stepCoset n j r).filter fun v ↦ v ∈ X ∧ v + ⟨j, by omega⟩ ∉ X).card := by
  rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits hj1 hj2 X, ← Finset.mul_sum]
  congr 1
  have hbi : stepExitFinset n j (by omega) X =
      (Finset.range (Nat.gcd n j)).biUnion fun r ↦
        (stepCoset n j r).filter fun v ↦ v ∈ X ∧ v + ⟨j, by omega⟩ ∉ X := by
    ext v
    simp only [mem_stepExitFinset_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      mem_stepCoset_iff]
    constructor
    · intro hv
      have hgpos : 0 < Nat.gcd n j := Nat.gcd_pos_of_pos_left j (by omega)
      exact ⟨v.val % Nat.gcd n j, Nat.mod_lt _ hgpos, rfl, hv⟩
    · rintro ⟨_, _, _, hv⟩
      exact hv
  have hdisj : Set.PairwiseDisjoint (Finset.range (Nat.gcd n j) : Set ℕ) fun r ↦
      (stepCoset n j r).filter fun v ↦ v ∈ X ∧ v + ⟨j, by omega⟩ ∉ X := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, mem_stepCoset_iff] at hv1 hv2
    exact hne (hv1.1.symm.trans hv2.1)
  rw [hbi, Finset.card_biUnion hdisj]

/-- Any residue class `stepCoset n j r` meeting both `X` and `Xᶜ` contains at least one forward
exit from `X`. -/
theorem one_le_card_filter_step_exit_of_split_coset {n j r : ℕ} (hj : j < n) {X : Finset (Fin n)}
    (hX : (X ∩ stepCoset n j r).Nonempty) (hXc : (Xᶜ ∩ stepCoset n j r).Nonempty) :
    1 ≤ ((stepCoset n j r).filter fun v ↦ v ∈ X ∧ v + ⟨j, hj⟩ ∉ X).card := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hXc
  simp only [Finset.mem_inter, mem_stepCoset_iff, Finset.mem_compl] at hx hy
  obtain ⟨t, -, ht⟩ := exists_stepAdvance_eq_of_mod_gcd_eq (hx.2.trans hy.2.symm)
  have hex : ∃ m : ℕ, stepAdvance j x m ∉ X := ⟨t, ht.symm ▸ hy.1⟩
  let k := Nat.find hex
  have hk_not : stepAdvance j x k ∉ X := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    rw [h0, stepAdvance_zero] at hk_not
    exact hk_not hx.1
  have hk_prev : stepAdvance j x (k - 1) ∈ X := by
    by_contra hnot
    exact Nat.find_min hex (show k - 1 < k by omega) hnot
  have hsucc : stepAdvance j x (k - 1) + ⟨j, hj⟩ = stepAdvance j x k := by
    rw [← stepAdvance_succ hj x (k - 1), Nat.sub_add_cancel hk_pos]
  refine Finset.one_le_card.mpr ⟨stepAdvance j x (k - 1), ?_⟩
  simp only [Finset.mem_filter, mem_stepCoset_iff, stepAdvance_mod_gcd, hsucc]
  exact ⟨hx.2, hk_prev, hk_not⟩

/-- Each residue class modulo `Nat.gcd n j` split by `X` contributes at least `2` edges to
`(stepGraph n j).edgeBoundaryFinset X`. -/
theorem two_mul_card_split_cosets_le_card_edgeBoundaryFinset_stepGraph {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (X : Finset (Fin n)) :
    2 * ((Finset.range (Nat.gcd n j)).filter fun r ↦
      (X ∩ stepCoset n j r).Nonempty ∧ (Xᶜ ∩ stepCoset n j r).Nonempty).card ≤
      ((stepGraph n j).edgeBoundaryFinset X).card := by
  have hj : j < n := by omega
  let f : ℕ → ℕ := fun r ↦
    2 * ((stepCoset n j r).filter fun v ↦ v ∈ X ∧ v + ⟨j, hj⟩ ∉ X).card
  have hsum : ((stepGraph n j).edgeBoundaryFinset X).card =
      ∑ r ∈ Finset.range (Nat.gcd n j), f r :=
    card_edgeBoundaryFinset_stepGraph_eq_sum_cosets hj1 hj2 X
  rw [hsum]
  let S := (Finset.range (Nat.gcd n j)).filter fun r ↦
    (X ∩ stepCoset n j r).Nonempty ∧ (Xᶜ ∩ stepCoset n j r).Nonempty
  calc
    2 * S.card = ∑ _r ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ r ∈ S, f r := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr' := (Finset.mem_filter.mp hr).2
        have h1 := one_le_card_filter_step_exit_of_split_coset hj hr'.1 hr'.2
        dsimp only [f]
        omega
    _ ≤ ∑ r ∈ Finset.range (Nat.gcd n j), f r :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- If `X` splits every residue class modulo `Nat.gcd n j`, then
`2 * Nat.gcd n j ≤ ((stepGraph n j).edgeBoundaryFinset X).card`. -/
theorem two_mul_gcd_le_card_edgeBoundaryFinset_stepGraph {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) {X : Finset (Fin n)}
    (hsplit : ∀ r < Nat.gcd n j,
      (X ∩ stepCoset n j r).Nonempty ∧ (Xᶜ ∩ stepCoset n j r).Nonempty) :
    2 * Nat.gcd n j ≤ ((stepGraph n j).edgeBoundaryFinset X).card := by
  have hfilter : ((Finset.range (Nat.gcd n j)).filter fun r ↦
      (X ∩ stepCoset n j r).Nonempty ∧ (Xᶜ ∩ stepCoset n j r).Nonempty) =
      Finset.range (Nat.gcd n j) := by
    rw [Finset.filter_eq_self]
    intro r hr
    exact hsplit r (Finset.mem_range.mp hr)
  have h := two_mul_card_split_cosets_le_card_edgeBoundaryFinset_stepGraph hj1 hj2 X
  rwa [hfilter, Finset.card_range] at h

/-- In a coprime step-cycle (`Nat.gcd n j = 1`, `1 ≤ j`, `2 * j < n`), every proper nonempty subset
`X` has edge boundary of cardinality at least `2`. -/
theorem two_le_card_edgeBoundaryFinset_stepGraph_of_coprime {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (hcop : Nat.gcd n j = 1)
    {X : Finset (Fin n)} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    2 ≤ ((stepGraph n j).edgeBoundaryFinset X).card := by
  have hcoset : stepCoset n j 0 = Finset.univ := by
    ext v
    simp [mem_stepCoset_iff, hcop, Nat.mod_one]
  have h := two_mul_gcd_le_card_edgeBoundaryFinset_stepGraph hj1 hj2 (X := X) fun r hr ↦ by
    have hr0 : r = 0 := by omega
    subst hr0
    simpa [hcoset] using And.intro hX hXc
  simpa [hcop] using h

/-- In a coprime step-cycle (`Nat.gcd n j = 1`, `1 ≤ j`, `2 * j < n`), every proper nonempty subset
`X` whose edge-boundary cardinality is not `2` has edge-boundary cardinality at least `4`. -/
theorem four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (hcop : Nat.gcd n j = 1)
    {X : Finset (Fin n)} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty)
    (hne : ((stepGraph n j).edgeBoundaryFinset X).card ≠ 2) :
    4 ≤ ((stepGraph n j).edgeBoundaryFinset X).card := by
  have hge := two_le_card_edgeBoundaryFinset_stepGraph_of_coprime hj1 hj2 hcop hX hXc
  obtain ⟨k, hk⟩ := even_card_edgeBoundaryFinset_stepGraph hj1 hj2 X
  omega

/-- **Exact characterization of `2`-edge cuts in a coprime step-cycle (necessity)**: if `1 ≤ j`,
`2 * j < n`, `Nat.gcd n j = 1`, and `|∂ X| = 2` in `stepGraph n j`, then `X` is a contiguous step
arc `stepArc j a X.card` for some `a : Fin n`. -/
theorem exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (hcop : Nat.gcd n j = 1)
    {X : Finset (Fin n)}
    (hcut : ((stepGraph n j).edgeBoundaryFinset X).card = 2) :
    ∃ a : Fin n, X = stepArc j a X.card := by
  have : NeZero n := ⟨by omega⟩
  have hj : j < n := by omega
  have hexit_card : (stepExitFinset n j hj X).card = 1 := by
    have h2 := card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits hj1 hj2 X
    omega
  have hentry_card : (stepEntryFinset n j hj X).card = 1 := by
    rw [← card_stepExitFinset_eq_card_stepEntryFinset hj X, hexit_card]
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hexit_card
  obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hentry_card
  have hb : b ∈ X ∧ b + ⟨j, hj⟩ ∉ X :=
    mem_stepExitFinset_iff.mp (hb_eq ▸ Finset.mem_singleton_self b)
  have hu₀ : u₀ ∉ X ∧ u₀ + ⟨j, hj⟩ ∈ X :=
    mem_stepEntryFinset_iff.mp (hu₀_eq ▸ Finset.mem_singleton_self u₀)
  let a : Fin n := u₀ + ⟨j, hj⟩
  have hinj : Set.InjOn (stepAdvance j a) (Finset.range n : Set ℕ) := by
    simpa [hcop] using stepAdvance_injOn_range_div_gcd j a
  have hsurj : ∀ v : Fin n, ∃ t < n, stepAdvance j a t = v := fun v ↦ by
    have hmod : a.val % Nat.gcd n j = v.val % Nat.gcd n j := by simp [hcop, Nat.mod_one]
    simpa [hcop] using exists_stepAdvance_eq_of_mod_gcd_eq hmod
  obtain ⟨k, hkn, hkb⟩ := hsurj b
  have hlast : stepAdvance j a (n - 1) = u₀ := by
    have hadd : stepAdvance j a (n - 1) + ⟨j, hj⟩ = u₀ + ⟨j, hj⟩ := by
      rw [← stepAdvance_succ hj a (n - 1), Nat.sub_add_cancel (by omega)]
      simpa [hcop] using stepAdvance_div_gcd j a
    exact add_right_cancel hadd
  have hin_le : ∀ t, t ≤ k → stepAdvance j a t ∈ X := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [stepAdvance_zero]
      exact hu₀.2
    | succ t ih =>
      intro htk
      have ht_in : stepAdvance j a t ∈ X := ih (by omega)
      by_contra hnot
      have hexit : stepAdvance j a t ∈ stepExitFinset n j hj X := by
        rw [mem_stepExitFinset_iff, ← stepAdvance_succ hj a t]
        exact ⟨ht_in, hnot⟩
      rw [hb_eq, Finset.mem_singleton] at hexit
      have heq : t = k := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hkn)) (hexit.trans hkb.symm)
      omega
  have hk1_not : stepAdvance j a (k + 1) ∉ X := by
    rw [stepAdvance_succ hj a k, hkb]
    exact hb.2
  have hk1_lt : k + 1 < n := by
    by_contra hge
    have hk_eq : k + 1 = n := by omega
    rw [hk_eq] at hk1_not
    have hwrap : stepAdvance j a n = a := by simpa [hcop] using stepAdvance_div_gcd j a
    rw [hwrap] at hk1_not
    exact hk1_not hu₀.2
  have hout_gt : ∀ t, k < t → t < n → stepAdvance j a t ∉ X := by
    intro t
    induction t with
    | zero =>
      intro hlt _
      omega
    | succ t ih =>
      intro hgt hlt
      by_cases htk : t = k
      · subst htk
        exact hk1_not
      · have ht_not : stepAdvance j a t ∉ X := ih (by omega) (by omega)
        intro hin
        have hentry : stepAdvance j a t ∈ stepEntryFinset n j hj X := by
          rw [mem_stepEntryFinset_iff, ← stepAdvance_succ hj a t]
          exact ⟨ht_not, hin⟩
        rw [hu₀_eq, Finset.mem_singleton] at hentry
        have heq : t = n - 1 := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (hentry.trans hlast.symm)
        omega
  have hX_eq : X = stepArc j a (k + 1) := by
    ext v
    rw [mem_stepArc_iff]
    constructor
    · intro hv
      obtain ⟨t, htn, rfl⟩ := hsurj v
      refine ⟨t, ?_, rfl⟩
      by_contra hge
      exact hout_gt t (by omega) htn hv
    · rintro ⟨t, htk, rfl⟩
      exact hin_le t (by omega)
  have hcard : X.card = k + 1 := by
    rw [hX_eq, card_stepArc_of_coprime hcop a (by omega)]
  exact ⟨a, hcard ▸ hX_eq⟩

/-- **Exact characterization of `2`-edge cuts in a coprime step-cycle (sufficiency)**: every proper
nonempty step arc `stepArc j a m` (`1 ≤ m < n`) in a coprime step-cycle has edge-boundary
cardinality `2`. -/
theorem card_edgeBoundaryFinset_stepGraph_stepArc {n j m : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (hcop : Nat.gcd n j = 1)
    (hm1 : 1 ≤ m) (hmn : m < n) (a : Fin n) :
    ((stepGraph n j).edgeBoundaryFinset (stepArc j a m)).card = 2 := by
  have hj : j < n := by omega
  have hinj : Set.InjOn (stepAdvance j a) (Finset.range n : Set ℕ) := by
    simpa [hcop] using stepAdvance_injOn_range_div_gcd j a
  have hsurj : ∀ v : Fin n, ∃ t < n, stepAdvance j a t = v := fun v ↦ by
    have hmod : a.val % Nat.gcd n j = v.val % Nat.gcd n j := by simp [hcop, Nat.mod_one]
    simpa [hcop] using exists_stepAdvance_eq_of_mod_gcd_eq hmod
  have hmem_lt : ∀ t < n, stepAdvance j a t ∈ stepArc j a m ↔ t < m := fun t htn ↦ by
    rw [mem_stepArc_iff]
    constructor
    · rintro ⟨s, hsm, hs⟩
      have hst : s = t := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr htn)) hs
      omega
    · intro htm
      exact ⟨t, htm, rfl⟩
  have hexit_eq : stepExitFinset n j hj (stepArc j a m) = {stepAdvance j a (m - 1)} := by
    ext v
    simp only [mem_stepExitFinset_iff, Finset.mem_singleton]
    obtain ⟨t, htn, rfl⟩ := hsurj v
    rw [← stepAdvance_succ hj a t, hmem_lt t htn]
    constructor
    · rintro ⟨htm, hnot⟩
      have ht1_lt : t + 1 < n := by omega
      rw [hmem_lt (t + 1) ht1_lt] at hnot
      have heq : t = m - 1 := by omega
      rw [heq]
    · intro heq
      have hteq : t = m - 1 := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr htn))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) heq
      subst hteq
      rw [Nat.sub_add_cancel hm1, hmem_lt m hmn]
      exact ⟨by omega, by omega⟩
  rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits hj1 hj2, hexit_eq,
    Finset.card_singleton]

/-- In a coprime step-cycle (`Nat.gcd n j = 1`, `1 ≤ j`, `2 * j < n`), a proper nonempty vertex
subset `X ⊆ Fin n` has `|∂ X| = 2` if and only if `X` is a contiguous step arc
`stepArc j a X.card`. -/
theorem card_edgeBoundaryFinset_stepGraph_eq_two_iff {n j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : 2 * j < n) (hcop : Nat.gcd n j = 1)
    {X : Finset (Fin n)} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    ((stepGraph n j).edgeBoundaryFinset X).card = 2 ↔ ∃ a : Fin n, X = stepArc j a X.card := by
  refine ⟨exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two hj1 hj2 hcop, ?_⟩
  rintro ⟨a, hXa⟩
  have h1 : 1 ≤ X.card := Finset.one_le_card.mpr hX
  have hlt : X.card < n := by
    have hcc := Finset.card_add_card_compl X
    have hpos : 0 < Xᶜ.card := Finset.card_pos.mpr hXc
    simp only [Fintype.card_fin] at hcc; omega
  exact hXa ▸ card_edgeBoundaryFinset_stepGraph_stepArc hj1 hj2 hcop h1 hlt a

end StepGraph

/-! ### 4. Baseline *rna* Numbers for Cycles and Complete Powers, and Open Conjecture -/

section CyclePowerRna

private lemma rnaNumber_congr {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) : G.rnaNumber = H.rnaNumber := by
  subst h
  congr 1

/-- **Complete cycle powers** (Acharya–Kureethara 2021): whenever `n / 2 ≤ d`,
`(cycleGraph n).graphPower d` is complete and has *rna* number `⌊n / 2⌋ * ⌈n / 2⌉`. -/
theorem rnaNumber_cycleGraph_graphPower_of_half_le {n d : ℕ} (hd : n / 2 ≤ d) :
    ((cycleGraph n).graphPower d).rnaNumber = (n / 2) * ((n + 1) / 2) := by
  rw [rnaNumber_congr (cycleGraph_graphPower_eq_top_of_half_le hd), rnaNumber_top,
    Fintype.card_fin]

/-- **Cycle *rna* number** (Acharya–Kureethara–Zaslavsky 2021): every cycle `Cₙ` of order `n ≥ 3`
has *rna* number `2`. -/
theorem rnaNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).rnaNumber = 2 := by
  by_cases hn3 : n = 3
  · subst hn3
    rw [rnaNumber_congr cycleGraph_three_eq_top, rnaNumber_top]
    simp
  · have hn4 : 4 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    rw [rnaNumber_congr (stepGraph_one_eq_cycleGraph (by omega)).symm]
    refine le_antisymm ?_ ?_
    · have hcard : (stepArc 1 (0 : Fin n) (n / 2)).card = Fintype.card (Fin n) / 2 := by
        rw [Fintype.card_fin]
        exact card_stepArc_of_coprime (Nat.gcd_one_right n) 0 (by omega)
      exact (rnaNumber_le_card_edgeBoundaryFinset (stepGraph n 1) hcard).trans_eq
        (card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega) (Nat.gcd_one_right n)
          (by omega) (by omega) 0)
    · rw [le_rnaNumber_iff]
      intro S hS
      rw [Fintype.card_fin] at hS
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hSc_ne : Sᶜ.Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
      exact two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
        (Nat.gcd_one_right n) hS_ne hSc_ne

/-- **Cycle-power *rna* conjecture** (Sehrawat, Kumar, and Ahlawat, *On the rna number of powers of
cycles*, *Indian J. Discret. Math.* 10(2), 93–103, 2024; `arXiv:2309.08514v1`): for all `n, d ∈ ℕ`
with `4 ≤ d < ⌊n / 2⌋`, the *rna* number of `Cₙᵈ` equals `d * (d + 1)`. -/
@[expose] def CyclePowerRnaConjecture : Prop :=
  ∀ ⦃n d : ℕ⦄, 4 ≤ d → d < n / 2 → ((cycleGraph n).graphPower d).rnaNumber = d * (d + 1)

/-- Definitional expansion of `SimpleGraph.CyclePowerRnaConjecture`. -/
theorem cyclePowerRnaConjecture_def :
    CyclePowerRnaConjecture =
      ∀ ⦃n d : ℕ⦄, 4 ≤ d → d < n / 2 →
        ((cycleGraph n).graphPower d).rnaNumber = d * (d + 1) := rfl

/-- Logical characterization of `SimpleGraph.CyclePowerRnaConjecture`. -/
@[simp, grind =]
theorem cyclePowerRnaConjecture_iff :
    CyclePowerRnaConjecture ↔
      ∀ ⦃n d : ℕ⦄, 4 ≤ d → d < n / 2 →
        ((cycleGraph n).graphPower d).rnaNumber = d * (d + 1) := Iff.rfl

end CyclePowerRna

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The square of the `5`-cycle is the complete graph `K₅`. -/
theorem cycleGraph_graphPower_five_two_eq_top : (cycleGraph 5).graphPower 2 = ⊤ :=
  cycleGraph_graphPower_eq_top_of_half_le (by omega)

/-- The square of the `6`-cycle is strictly smaller than `K₆` (antipodal vertices `0` and `3`
have cyclic distance `3 > 2`). -/
theorem not_cycleGraph_graphPower_six_two_eq_top : (cycleGraph 6).graphPower 2 ≠ ⊤ := fun h ↦ by
  have hadj : ((cycleGraph 6).graphPower 2).Adj (0 : Fin 6) 3 := by rw [h, top_adj]; decide
  have hle : cycleDist 6 (0 : Fin 6) 3 ≤ 2 := (cycleGraph_graphPower_adj_iff.mp hadj).2
  have h3 : cycleDist 6 (0 : Fin 6) 3 = 3 := by rw [cycleDist_def]; decide
  omega

/-- Every vertex of `C₆²` has degree `4`. -/
theorem degree_cycleGraph_graphPower_six_two : ((cycleGraph 6).graphPower 2).degree 0 = 4 :=
  degree_cycleGraph_graphPower (by omega) 0

/-- The `2`-vertex arc `{0, 1}` in `Fin 6` has edge-boundary size `2` in `stepGraph 6 1`. -/
theorem card_edgeBoundaryFinset_stepGraph_six_one_arc :
    ((stepGraph 6 1).edgeBoundaryFinset (stepArc 1 (0 : Fin 6) 2)).card = 2 :=
  card_edgeBoundaryFinset_stepGraph_stepArc (by omega) (by omega) (by decide) (by omega)
    (by omega) 0

/-- The `2`-vertex arc `{0, 1}` in `Fin 6` splits both modulo-`2` cosets and has edge-boundary
size `4` in `stepGraph 6 2`. -/
theorem card_edgeBoundaryFinset_stepGraph_six_two_arc :
    ((stepGraph 6 2).edgeBoundaryFinset (stepArc 1 (0 : Fin 6) 2)).card = 4 := by
  rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) (by omega)]
  decide

/-- Summing step-`1` and step-`2` cuts gives `|∂({0, 1})| = 6` in `C₆²`. -/
theorem card_edgeBoundaryFinset_cycleGraph_graphPower_six_two_arc :
    (((cycleGraph 6).graphPower 2).edgeBoundaryFinset (stepArc 1 (0 : Fin 6) 2)).card = 6 := by
  rw [card_edgeBoundaryFinset_cycleGraph_graphPower_eq_sum (by omega)]
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  rw [card_edgeBoundaryFinset_stepGraph_six_one_arc,
    card_edgeBoundaryFinset_stepGraph_six_two_arc]

end Witnesses

end SimpleGraph
