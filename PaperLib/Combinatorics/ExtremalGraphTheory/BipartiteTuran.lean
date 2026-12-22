/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.Combinatorics.Configuration.AffinePlane
import PaperLib.Combinatorics.Configuration.LeviGraph
import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteCycleLayer
import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Turán Numbers and the Exact Asymptotic for Bipartite `C_4`-Free Graphs

This module develops the bipartite Turán extremal number `SimpleGraph.bipartiteExtremalNumber`
(`ex_bip(n, H)`), its basic API and comparison with the ordinary Turán number `ex(n, H)`, the
max-cut half-edge bipartite subgraph lemma, and the sharp asymptotic theorem
$$\lim_{n \to \infty} \frac{\mathrm{ex}_{\mathrm{bip}}(n, C_4)}{n^{3/2}} = \frac{1}{2\sqrt{2}}$$
under standard Lean axioms on canonical Mathlib and PaperLib carriers.

## Main declarations

* `SimpleGraph.bipartiteExtremalNumber`, `SimpleGraph.bipartiteExtremalNumber_def`,
  `SimpleGraph.card_edgeFinset_le_bipartiteExtremalNumber`,
  `SimpleGraph.bipartiteExtremalNumber_le_extremalNumber`,
  `SimpleGraph.bipartiteExtremalNumber_le_iff`,
  `SimpleGraph.bipartiteExtremalNumber_le_iff_of_card_eq`,
  `SimpleGraph.exists_isBipartite_free_card_edgeFinset_eq_bipartiteExtremalNumber`,
  `SimpleGraph.exists_isBipartite_free_card_edgeFinset_eq_bipartiteExtremalNumber_of_ne_bot`,
  `SimpleGraph.bipartiteExtremalNumber_zero`, `SimpleGraph.bipartiteExtremalNumber_congr_right`,
  `SimpleGraph.IsContained.bipartiteExtremalNumber_le`:
  definition and basic extremal API for `ex_bip(n, H)`.
* `SimpleGraph.exists_isBipartite_subgraph_card_edgeFinset_ge_half`,
  `SimpleGraph.extremalNumber_le_two_mul_bipartiteExtremalNumber`:
  max-cut bipartite subgraph extraction with `|E(G)| ≤ 2 |E(G')|` and `ex(n, H) ≤ 2 ex_bip(n, H)`.
* `SimpleGraph.card_edgeFinset_le_of_isBipartite_free_cycleGraph_four`,
  `SimpleGraph.bipartiteExtremalNumber_cycleGraph_four_le`:
  Kővári–Sós–Turán upper bound `ex_bip(n, C_4) ≤ n^(3/2) / (2√2) + n`.
* `SimpleGraph.exists_balanced_free_cycleGraph_four_of_prime`,
  `SimpleGraph.bipartiteExtremalNumber_cycleGraph_four_ge_of_prime`,
  `SimpleGraph.exists_balanced_free_cycleGraph_four_eventually`,
  `SimpleGraph.tendsto_bipartiteExtremalNumber_cycleGraph_four_div_rpow`:
  balanced `C_4`-free bipartite graphs from Levi incidence graphs of finite projective planes
  `PG(2, F_p)` and the exact asymptotic `ex_bip(n, C_4) / n^(3/2) → 1 / (2√2)`.
* `SimpleGraph.bipartiteExtremalNumber_four_cycleGraph_four`,
  `SimpleGraph.twentyOne_le_bipartiteExtremalNumber_fourteen_cycleGraph_four`:
  concrete witnesses `ex_bip(4, C_4) = 3` (attained by `K_{1,3}`) and `21 ≤ ex_bip(14, C_4)`
  (from the Fano plane / Heawood graph).

## References

* Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin Győri, Casey Tompkins, et al., *The Turán number of
  the Cartesian product of a star and an edge*, arXiv:2604.11366 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology

namespace SimpleGraph

/-! ### Bipartite Turán Number and Basic API -/

section Basic

/-- The bipartite Turán extremal number `ex_bip(n, H)`: the maximum number of edges in an
`H`-free bipartite simple graph on `n` vertices (`0` if no such graph exists). -/
@[expose] noncomputable def bipartiteExtremalNumber (n : ℕ) {W : Type*}
    (H : SimpleGraph W) : ℕ :=
  bipartiteGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) H

/-- Definitional unfolding of `SimpleGraph.bipartiteExtremalNumber`. -/
theorem bipartiteExtremalNumber_def (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    bipartiteExtremalNumber n H =
      bipartiteGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) H :=
  rfl

/-- Every `H`-free bipartite simple graph on `n` vertices has at most
`bipartiteExtremalNumber n H` edges. -/
theorem card_edgeFinset_le_bipartiteExtremalNumber {n : ℕ} {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    (hc : Fintype.card V = n) (hbip : G.IsBipartite) (hH : H.Free G) :
    #G.edgeFinset ≤ bipartiteExtremalNumber n H := by
  rw [bipartiteExtremalNumber_def, ← copyCount_top_fin_two G]
  exact copyCount_le_bipartiteGeneralizedExtremalNumber hc hbip hH

/-- The bipartite Turán number is at most the unrestricted Turán number:
`bipartiteExtremalNumber n H ≤ extremalNumber n H`. -/
theorem bipartiteExtremalNumber_le_extremalNumber (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    bipartiteExtremalNumber n H ≤ extremalNumber n H := by
  rw [bipartiteExtremalNumber_def, ← generalizedExtremalNumber_top_fin_two_eq_extremalNumber]
  exact bipartiteGeneralizedExtremalNumber_le_generalizedExtremalNumber n _ H

/-- Upper-bound characterization of `bipartiteExtremalNumber n H` over `Fin n`. -/
theorem bipartiteExtremalNumber_le_iff {n m : ℕ} {W : Type*} {H : SimpleGraph W} :
    bipartiteExtremalNumber n H ≤ m ↔
      ∀ ⦃G : SimpleGraph (Fin n)⦄ [DecidableRel G.Adj],
        G.IsBipartite → H.Free G → #G.edgeFinset ≤ m := by
  rw [bipartiteExtremalNumber_def, bipartiteGeneralizedExtremalNumber_le_iff]
  constructor
  · intro h G _ hbip hH
    rw [← copyCount_top_fin_two G]
    exact h G hbip hH
  · intro h G hbip hH
    classical
    rw [copyCount_top_fin_two G]
    exact h hbip hH

/-- Upper-bound characterization of `bipartiteExtremalNumber n H` over an arbitrary vertex type
`V` of cardinality `n`. -/
theorem bipartiteExtremalNumber_le_iff_of_card_eq {n m : ℕ} {V W : Type*} [Fintype V]
    (hc : Fintype.card V = n) {H : SimpleGraph W} :
    bipartiteExtremalNumber n H ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj],
        G.IsBipartite → H.Free G → #G.edgeFinset ≤ m := by
  rw [bipartiteExtremalNumber_def, bipartiteGeneralizedExtremalNumber_le_iff_of_card_eq hc]
  constructor
  · intro h G _ hbip hH
    rw [← copyCount_top_fin_two G]
    exact h G hbip hH
  · intro h G hbip hH
    classical
    rw [copyCount_top_fin_two G]
    exact h hbip hH

/-- Whenever at least one bipartite `H`-free graph on `Fin n` exists, the maximum
`bipartiteExtremalNumber n H` is attained by a bipartite `H`-free graph on `Fin n`. -/
theorem exists_isBipartite_free_card_edgeFinset_eq_bipartiteExtremalNumber {n : ℕ} {W : Type*}
    {H : SimpleGraph W} (hex : ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ H.Free G) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ H.Free G ∧ #G.edgeFinset = bipartiteExtremalNumber n H := by
  classical
  obtain ⟨G, hbip, hH, hcnt⟩ :=
    exists_isBipartite_free_copyCount_eq_bipartiteGeneralizedExtremalNumber
      (H := (⊤ : SimpleGraph (Fin 2))) hex
  refine ⟨G, inferInstance, hbip, hH, ?_⟩
  rwa [bipartiteExtremalNumber_def, ← copyCount_top_fin_two G]

/-- Whenever `H ≠ ⊥`, the edgeless graph on `Fin n` is bipartite and `H`-free, so
`bipartiteExtremalNumber n H` is attained by a bipartite `H`-free graph on `Fin n`. -/
theorem exists_isBipartite_free_card_edgeFinset_eq_bipartiteExtremalNumber_of_ne_bot
    {n : ℕ} {W : Type*} {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsBipartite ∧ H.Free G ∧ #G.edgeFinset = bipartiteExtremalNumber n H :=
  exists_isBipartite_free_card_edgeFinset_eq_bipartiteExtremalNumber
    ⟨⊥, IsBipartite.bot (Fin n), free_bot hH⟩

/-- On `0` vertices, `bipartiteExtremalNumber 0 H = 0`. -/
theorem bipartiteExtremalNumber_zero {W : Type*} (H : SimpleGraph W) :
    bipartiteExtremalNumber 0 H = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [bipartiteExtremalNumber_le_iff]
  intro G _ _ _
  have hle := G.card_edgeFinset_le_card_choose_two
  simp only [Fintype.card_fin, Nat.choose_zero_succ] at hle
  exact hle

/-- `bipartiteExtremalNumber` is invariant under graph isomorphisms of the forbidden graph. -/
theorem bipartiteExtremalNumber_congr_right {n : ℕ} {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    bipartiteExtremalNumber n H₁ = bipartiteExtremalNumber n H₂ := by
  rw [bipartiteExtremalNumber_def, bipartiteExtremalNumber_def]
  exact bipartiteGeneralizedExtremalNumber_iso_congr Iso.refl e

/-- Monotonicity in the forbidden graph: if `H₁ ⊑ H₂`, then
`bipartiteExtremalNumber n H₁ ≤ bipartiteExtremalNumber n H₂`. -/
theorem IsContained.bipartiteExtremalNumber_le {n : ℕ} {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (h : H₁ ⊑ H₂) :
    bipartiteExtremalNumber n H₁ ≤ bipartiteExtremalNumber n H₂ := by
  rw [bipartiteExtremalNumber_def, bipartiteExtremalNumber_def]
  exact h.bipartiteGeneralizedExtremalNumber_le

end Basic

/-! ### Max-Cut Bipartite Subgraph and Turán Comparison -/

section MaxCut

/-- Every finite simple graph `G` admits a spanning bipartite subgraph `G' ≤ G` containing at
least half of the edges of `G` (`G.edgeFinset.card ≤ 2 * G'.edgeFinset.card`). -/
theorem exists_isBipartite_subgraph_card_edgeFinset_ge_half {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.IsBipartite ∧
      ∀ [DecidableRel G'.Adj], G.edgeFinset.card ≤ 2 * G'.edgeFinset.card := by
  classical
  obtain ⟨X, Y, hXY⟩ := G.exists_isMaxCut
  refine ⟨G.between (X : Set V) (Y : Set V), between_le,
    between_isBipartite (Finset.disjoint_coe.mpr hXY.1.1), fun [DecidableRel _] ↦ ?_⟩
  have hpart := G.cutEdgeCount_add_induce_eq_card_edgeFinset hXY.1
  have hX : 2 * (G.induce (X : Set V)).edgeFinset.card ≤ G.cutEdgeCount X Y := by
    rw [← G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce X, cutEdgeCount_eq_sum_degreeIn_left]
    exact Finset.sum_le_sum fun v hv ↦ hXY.degreeIn_le_degreeIn_other hv
  have hY : 2 * (G.induce (Y : Set V)).edgeFinset.card ≤ G.cutEdgeCount X Y := by
    rw [← G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce Y, cutEdgeCount_eq_sum_degreeIn_right]
    exact Finset.sum_le_sum fun v hv ↦ hXY.degreeIn_le_degreeIn_other_right hv
  have hcut : G.edgeFinset.card ≤ 2 * G.cutEdgeCount X Y := by omega
  have hcut_eq : G.cutEdgeCount X Y =
      (G.between (X : Set V) (Y : Set V)).edgeFinset.card := by
    convert G.cutEdgeCount_eq_card_edgeFinset_between hXY.1.1
  omega

/-- For every `n : ℕ` and every graph `H`,
`extremalNumber n H ≤ 2 * bipartiteExtremalNumber n H`. -/
theorem extremalNumber_le_two_mul_bipartiteExtremalNumber (n : ℕ) {W : Type*}
    (H : SimpleGraph W) :
    extremalNumber n H ≤ 2 * bipartiteExtremalNumber n H := by
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff]
  intro G _ hH
  obtain ⟨G', hle, hbip, hedges⟩ := exists_isBipartite_subgraph_card_edgeFinset_ge_half G
  classical
  have hH' : H.Free G' := fun h ↦ hH (h.mono_right hle)
  have hle' := card_edgeFinset_le_bipartiteExtremalNumber (Fintype.card_fin n) hbip hH'
  have hedges' := hedges
  omega

end MaxCut

/-! ### Kővári–Sós–Turán Upper Bound for Bipartite `C_4`-Free Graphs -/

section CycleFourUpper

/-- Every finite `C_4`-free bipartite simple graph `G` on `V` satisfies
`|E(G)| ≤ |V|^(3/2) / (2√2) + |V|`. -/
theorem card_edgeFinset_le_of_isBipartite_free_cycleGraph_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite)
    (hfree : (cycleGraph 4).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2) + (Fintype.card V : ℝ) := by
  classical
  obtain ⟨s, t, hst⟩ := isBipartite_iff_exists_isBipartiteWith.mp hbip
  let U₀ : Finset V := s.toFinset
  let W₀ : Finset V := t.toFinset
  have hU₀W₀ : G.IsBipartiteWith (U₀ : Set V) (W₀ : Set V) := by simpa [U₀, W₀] using hst
  have hdisj₀ : Disjoint U₀ W₀ := Finset.disjoint_coe.mp hU₀W₀.disjoint
  have hsum₀ : U₀.card + W₀.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj₀]
    exact Finset.card_le_univ _
  have hordered : ∃ U W : Finset V,
      G.IsBipartiteWith (U : Set V) (W : Set V) ∧ U.card ≤ W.card ∧
        U.card + W.card ≤ Fintype.card V := by
    by_cases hle : U₀.card ≤ W₀.card
    · exact ⟨U₀, W₀, hU₀W₀, hle, hsum₀⟩
    · exact ⟨W₀, U₀, hU₀W₀.symm, Nat.le_of_not_ge hle, by omega⟩
  obtain ⟨U, W, hUW, hUW_card, hsum_card⟩ := hordered
  have hkst := card_edgeFinset_le_of_free_cycleGraph_four hUW hfree
  set u : ℝ := (U.card : ℝ)
  set w : ℝ := (W.card : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  have hw0 : 0 ≤ w := Nat.cast_nonneg _
  have huw : u ≤ w := Nat.cast_le.mpr hUW_card
  have hsumR : u + w ≤ n := by
    dsimp only [u, w, n]
    exact_mod_cast hsum_card
  have hmain_sq : (u * w ^ (1 / 2 : ℝ)) ^ 2 ≤
      ((u + w) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2)) ^ 2 := by
    have hw_sq : (w ^ (1 / 2 : ℝ)) ^ 2 = w := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw0]
      norm_num
    have huw_sq : ((u + w) ^ ((3 : ℝ) / 2)) ^ 2 = (u + w) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((3 : ℝ) / 2) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsqrt2_sq : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlhs : (u * w ^ (1 / 2 : ℝ)) ^ 2 = u ^ 2 * w := by
      rw [mul_pow, hw_sq]
    have hrhs : ((u + w) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2)) ^ 2 = (u + w) ^ 3 / 8 := by
      rw [div_pow, huw_sq, hsqrt2_sq]
    rw [hlhs, hrhs, le_div_iff₀ (by norm_num)]
    have hid : (u + w) ^ 3 - 8 * u ^ 2 * w = (w - u) * (w ^ 2 + 4 * u * w - u ^ 2) := by ring
    have hwu : 0 ≤ w - u := by linarith
    have hpoly : 0 ≤ w ^ 2 + 4 * u * w - u ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (u + w) ^ 3 - 8 * u ^ 2 * w := by
      rw [hid]
      exact mul_nonneg hwu hpoly
    linarith
  have hmain : u * w ^ (1 / 2 : ℝ) ≤ (u + w) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2) :=
    le_of_pow_le_pow_left₀ (by decide) (by positivity) hmain_sq
  have hrpow_le : (u + w) ^ ((3 : ℝ) / 2) ≤ n ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hsumR (by norm_num)
  have hdiv_le : (u + w) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2) ≤
      n ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2) :=
    div_le_div_of_nonneg_right hrpow_le (by positivity)
  linarith

/-- Upper bound for `bipartiteExtremalNumber n (cycleGraph 4)`:
`ex_bip(n, C_4) ≤ n^(3/2) / (2√2) + n`. -/
theorem bipartiteExtremalNumber_cycleGraph_four_le (n : ℕ) :
    (bipartiteExtremalNumber n (cycleGraph 4) : ℝ) ≤
      (n : ℝ) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2) + (n : ℝ) := by
  have hne : (cycleGraph 4) ≠ ⊥ := fun h ↦ by
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  obtain ⟨G, _, hbip, hfree, heq⟩ :=
    exists_isBipartite_free_card_edgeFinset_eq_bipartiteExtremalNumber_of_ne_bot (n := n) hne
  rw [← heq]
  simpa only [Fintype.card_fin] using
    card_edgeFinset_le_of_isBipartite_free_cycleGraph_four hbip hfree

end CycleFourUpper

/-! ### Balanced `C_4`-Free Bipartite Graphs and Exact Asymptotic -/

section CycleFourAsymptotic

open scoped LinearAlgebra.Projectivization

private lemma free_map_of_forall_exists_adj {V W U : Type*} {F : SimpleGraph U}
    {H : SimpleGraph V} (hF_deg : ∀ u : U, ∃ u' : U, F.Adj u u')
    {φ : V ↪ W} (hfree : F.Free H) : F.Free (H.map φ) := by
  rintro ⟨c⟩
  have himg : ∀ u : U, ∃ v : V, φ v = c u := fun u ↦ by
    obtain ⟨u', hu'⟩ := hF_deg u
    obtain ⟨v, _, _, hv, _⟩ := (SimpleGraph.map_adj φ H _ _).mp (c.toHom.map_adj hu')
    exact ⟨v, hv⟩
  choose g hg using himg
  refine hfree ⟨{
    toHom := {
      toFun := g
      map_rel' := fun {a b} hab ↦ by
        obtain ⟨v, v', hvv', hv, hv'⟩ := (SimpleGraph.map_adj φ H _ _).mp (c.toHom.map_adj hab)
        rw [← φ.injective (hv.trans (hg a).symm), ← φ.injective (hv'.trans (hg b).symm)]
        exact hvv' }
    injective' := fun a b (hab : g a = g b) ↦ c.injective (by
      change c a = c b
      rw [← hg a, ← hg b, hab]) }⟩

private lemma cycleGraph_four_forall_exists_adj (i : Fin 4) :
    ∃ j : Fin 4, (cycleGraph 4).Adj i j := by
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩

private lemma bipartiteExtremalNumber_cycleGraph_four_ge_of_balanced {m n : ℕ} (hmn : 2 * m ≤ n)
    {G : SimpleGraph (Fin m ⊕ Fin m)} [DecidableRel G.Adj]
    (hle : G ≤ completeBipartiteGraph (Fin m) (Fin m)) (hfree : (cycleGraph 4).Free G) :
    G.edgeFinset.card ≤ bipartiteExtremalNumber n (cycleGraph 4) := by
  classical
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  let ψ : Fin m ⊕ Fin m ↪ Fin n :=
    (Fintype.equivFinOfCardEq hcard).toEmbedding.trans (Fin.castLEEmb hmn)
  let G' : SimpleGraph (Fin n) := G.map ψ
  have hbip' : G'.IsBipartite := by
    refine IsBipartiteWith.isBipartite (s := Set.range (ψ ∘ Sum.inl))
      (t := Set.range (ψ ∘ Sum.inr)) ⟨?_, fun {u v} huv ↦ ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
      exact Sum.inl_ne_inr (ψ.injective hab.symm)
    · rw [SimpleGraph.map_adj] at huv
      obtain ⟨a, b, hab, rfl, rfl⟩ := huv
      have hcb := hle hab
      rcases a with a | a <;> rcases b with b | b <;> simp at hcb
      · exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact Or.inr ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  have hfree' : (cycleGraph 4).Free G' :=
    free_map_of_forall_exists_adj cycleGraph_four_forall_exists_adj hfree
  have hedges : G.edgeFinset.card ≤ G'.edgeFinset.card := by
    rw [← G.card_edgeSet, ← G'.card_edgeSet]
    exact Fintype.card_le_of_injective _ (Embedding.map ψ G).mapEdgeSet.injective
  have hex : G'.edgeFinset.card ≤ bipartiteExtremalNumber n (cycleGraph 4) := by
    simpa only [Fintype.card_fin] using
      card_edgeFinset_le_bipartiteExtremalNumber (Fintype.card_fin n) hbip' hfree'
  exact hedges.trans hex

/-- **Balanced `C_4`-free bipartite graph from `PG(2, F_p)`**: for every prime `p` and
`m ≥ p ^ 2 + p + 1`, there exists a `C_4`-free spanning subgraph `G` of `K_{m, m}` with at least
`(p + 1) * (p ^ 2 + p + 1)` edges. -/
theorem exists_balanced_free_cycleGraph_four_of_prime (p m : ℕ) [Fact p.Prime]
    (hpm : p ^ 2 + p + 1 ≤ m) :
    ∃ (G : SimpleGraph (Fin m ⊕ Fin m)) (_ : DecidableRel G.Adj),
      G ≤ completeBipartiteGraph (Fin m) (Fin m) ∧ (cycleGraph 4).Free G ∧
        (p + 1) * (p ^ 2 + p + 1) ≤ G.edgeFinset.card := by
  classical
  let P := ℙ (ZMod p) (Fin 3 → ZMod p)
  cases nonempty_fintype P
  let _ := Configuration.ofField.projectivePlane (ZMod p)
  have hcard : Fintype.card P = p ^ 2 + p + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank (ZMod p) (Fin 3 → ZMod p) (n := 3) (by simp)]
    simp [Finset.sum_range_succ]
    ring
  have hpp := Configuration.ProjectivePlane.card_points P P
  rw [hcard] at hpp
  have hord : Configuration.ProjectivePlane.order P P = p := by
    nlinarith [Configuration.ProjectivePlane.one_lt_order P P]
  let H : SimpleGraph (P ⊕ P) := Configuration.leviGraph P P
  have hreg : H.IsRegularOfDegree (p + 1) := by
    have hreg₀ := Configuration.ProjectivePlane.isRegularOfDegree_leviGraph (P := P) (L := P)
    rw [hord] at hreg₀
    convert hreg₀
  have hgirth : (6 : ℕ∞) ≤ H.egirth :=
    (Configuration.ProjectivePlane.egirth_leviGraph (P := P) (L := P)).symm.le
  have hHfree : (cycleGraph 4).Free H :=
    le_egirth_iff_forall_free_cycleGraph.mp hgirth 4 (by decide) (by decide)
  let L : Finset (P ⊕ P) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let R : Finset (P ⊕ P) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hL : (L : Set (P ⊕ P)) = Set.range Sum.inl := by
    ext x
    cases x <;> simp [L]
  have hR : (R : Set (P ⊕ P)) = Set.range Sum.inr := by
    ext x
    cases x <;> simp [R]
  have hHbip : H.IsBipartiteWith (L : Set (P ⊕ P)) (R : Set (P ⊕ P)) := by
    rw [hL, hR]
    refine ⟨Set.disjoint_left.mpr ?_, fun {u v} huv ↦ ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
      exact Sum.inl_ne_inr hab.symm
    · cases u <;> cases v <;>
        simp [H, Configuration.not_leviGraph_adj_inl_inl,
          Configuration.not_leviGraph_adj_inr_inr] at huv ⊢
  have hHedges : H.edgeFinset.card = (p + 1) * (p ^ 2 + p + 1) := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hHbip]
    have hdeg : ∀ v ∈ L, H.degree v = p + 1 := fun v _ ↦ hreg v
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.card_map, Finset.card_univ, hcard]
  let ι : P ↪ Fin m := (Fintype.equivFinOfCardEq hcard).toEmbedding.trans (Fin.castLEEmb hpm)
  let φ : P ⊕ P ↪ Fin m ⊕ Fin m :=
    ⟨Sum.map ι ι, Sum.map_injective.mpr ⟨ι.injective, ι.injective⟩⟩
  let G : SimpleGraph (Fin m ⊕ Fin m) := H.map φ
  have hGle : G ≤ completeBipartiteGraph (Fin m) (Fin m) := by
    intro u v huv
    rw [SimpleGraph.map_adj] at huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := huv
    cases a <;> cases b <;> simp [H, φ] at hab ⊢
  have hGfree : (cycleGraph 4).Free G :=
    free_map_of_forall_exists_adj cycleGraph_four_forall_exists_adj hHfree
  have hGedges : (p + 1) * (p ^ 2 + p + 1) ≤ G.edgeFinset.card := by
    rw [← hHedges, ← H.card_edgeSet, ← G.card_edgeSet]
    exact Fintype.card_le_of_injective _ (Embedding.map φ H).mapEdgeSet.injective
  exact ⟨G, inferInstance, hGle, hGfree, hGedges⟩

/-- Lower bound on `bipartiteExtremalNumber n (cycleGraph 4)` from any prime `p` with
`2 * (p ^ 2 + p + 1) ≤ n`: `(p + 1) * (p ^ 2 + p + 1) ≤ ex_bip(n, C_4)`. -/
theorem bipartiteExtremalNumber_cycleGraph_four_ge_of_prime {p n : ℕ} [Fact p.Prime]
    (hpn : 2 * (p ^ 2 + p + 1) ≤ n) :
    (p + 1) * (p ^ 2 + p + 1) ≤ bipartiteExtremalNumber n (cycleGraph 4) := by
  obtain ⟨G, _, hle, hfree, hedges⟩ :=
    exists_balanced_free_cycleGraph_four_of_prime p (p ^ 2 + p + 1) le_rfl
  exact hedges.trans (bipartiteExtremalNumber_cycleGraph_four_ge_of_balanced hpn hle hfree)

private lemma exists_prime_in_ratio_interval {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ c * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNTc :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / ((c * x) / Real.log (c * x)))
        atTop (𝓝 1) :=
    hPNT.comp (tendsto_id.const_mul_atTop hc0)
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ Real.log c * (Real.log x)⁻¹ + 1)
        atTop (𝓝 (Real.log c * 0 + 1)) :=
      ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
        tendsto_const_nhds
    rw [mul_zero, zero_add] at hinv
    have hinv2 := hinv.inv₀ one_ne_zero
    rw [inv_one] at hinv2
    refine hinv2.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hcx2 : 2 ≤ c * x := by
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at hmul
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_mul hc0.ne' (by linarith)]
    field_simp [hlogx]
  have hc_term :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 c) := by
    have hprod := (hPNTc.mul hlog_ratio).const_mul c
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hcx2 : 2 ≤ c * x := by
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at hmul
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hc0.ne', hx0, hlogx, hlogcx]
  have hdiff : Tendsto
      (fun x : ℝ ↦ ((Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊c * x⌋₊ : ℝ)) /
        (x / Real.log x)) atTop (𝓝 (1 - c)) :=
    (hPNT.sub hc_term).congr fun x ↦ (sub_div _ _ _).symm
  filter_upwards [eventually_ge_atTop (max 2 (2 / c)),
    hdiff.eventually (lt_mem_nhds (sub_pos.mpr hc1))] with x hx hdiff_pos
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hquot_pos : 0 < x / Real.log x := _root_.div_pos (by linarith) (Real.log_pos (by linarith))
  have hnum_pos : (0 : ℝ) < (Nat.primeCounting ⌊x⌋₊ : ℝ) - (Nat.primeCounting ⌊c * x⌋₊ : ℝ) := by
    have := mul_pos hdiff_pos hquot_pos
    rwa [div_mul_cancel₀ _ hquot_pos.ne'] at this
  have hlt_nat : Nat.primeCounting ⌊c * x⌋₊ < Nat.primeCounting ⌊x⌋₊ := by
    exact_mod_cast sub_pos.mp hnum_pos
  have hsub_pos : 0 < ((Ioc ⌊c * x⌋₊ ⌊x⌋₊).filter Nat.Prime).card := by
    have hle : ⌊c * x⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor (by nlinarith)
    rw [Nat.card_primes_Ioc_eq_primeCounting_sub hle]
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hsub_pos
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact ⟨p, hp.2, (Nat.floor_lt (by positivity)).mp hp.1.1,
    (Nat.le_floor_iff (by linarith)).mp hp.1.2⟩

/-- For every `ε > 0`, for all sufficiently large `m : ℕ` there exists a `C_4`-free spanning
subgraph `G` of `K_{m, m}` with at least `(1 - ε) * m ^ (3 / 2)` edges. -/
theorem exists_balanced_free_cycleGraph_four_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ (G : SimpleGraph (Fin m ⊕ Fin m)) (_ : DecidableRel G.Adj),
        G ≤ completeBipartiteGraph (Fin m) (Fin m) ∧ (cycleGraph 4).Free G ∧
          (1 - ε) * (m : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ) := by
  set δ : ℝ := min (ε / 6) (1 / 8)
  have hδ0 : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set c : ℝ := 1 - δ
  have hsqrt_atTop : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hx_atTop : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using hsqrt_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hprimes := hx_atTop.eventually
    (exists_prime_in_ratio_interval (by linarith : 0 < c) (by linarith : c < 1))
  filter_upwards [eventually_ge_atTop 16, hprimes, hsqrt_atTop.eventually_ge_atTop (2 / δ)]
    with m hm16 ⟨p, hp_prime, hp_lo, hp_hi⟩ hsq_big
  have : Fact p.Prime := ⟨hp_prime⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_ge4 : (4 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hm_pos.le]
    exact_mod_cast (show 4 ^ 2 ≤ m by omega)
  have hpm : p ^ 2 + p + 1 ≤ m := by
    have hsq2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    exact_mod_cast (show (p : ℝ) ^ 2 + (p : ℝ) + 1 ≤ (m : ℝ) by
      nlinarith [sq_nonneg ((Real.sqrt (m : ℝ) - 1) - (p : ℝ)), Nat.cast_nonneg (α := ℝ) p])
  obtain ⟨G, hdec, hle, hfree, hedges⟩ := exists_balanced_free_cycleGraph_four_of_prime p m hpm
  refine ⟨G, hdec, hle, hfree, ?_⟩
  have h2 : (2 : ℝ) ≤ δ * Real.sqrt (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsq_big hδ0.le
    rwa [mul_div_cancel₀ _ hδ0.ne'] at this
  have hp_ge_sq : (1 - 2 * δ) * Real.sqrt (m : ℝ) ≤ (p : ℝ) := by
    dsimp only [c] at hp_lo
    nlinarith
  have hrpow_eq : (m : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt (m : ℝ) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
  have hp3_ge : (1 - 2 * δ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) ≤ (p : ℝ) ^ 3 := by
    rw [hrpow_eq, ← mul_pow]
    exact pow_le_pow_left₀ (by nlinarith) hp_ge_sq 3
  have hbin : 1 - 6 * δ ≤ (1 - 2 * δ) ^ 3 := by nlinarith [sq_nonneg δ]
  have hhrpow_nn : 0 ≤ (m : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hδ_le : 6 * δ ≤ ε := by linarith [min_le_left (ε / 6) (1 / 8)]
  have hedgesR : ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) ≤ (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hedges
  have hp_cube_le : (p : ℝ) ^ 3 ≤ ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  calc (1 - ε) * (m : ℝ) ^ ((3 : ℝ) / 2)
      ≤ (1 - 6 * δ) * (m : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hhrpow_nn
    _ ≤ (1 - 2 * δ) ^ 3 * (m : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hbin hhrpow_nn
    _ ≤ (p : ℝ) ^ 3 := hp3_ge
    _ ≤ ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) := hp_cube_le
    _ ≤ (G.edgeFinset.card : ℝ) := hedgesR

/-- **Exact Bipartite $C_4$ Turán Asymptotic Theorem**:
$$\lim_{n \to \infty} \frac{\mathrm{ex}_{\mathrm{bip}}(n, C_4)}{n^{3/2}} = \frac{1}{2\sqrt{2}}.$$ -/
theorem tendsto_bipartiteExtremalNumber_cycleGraph_four_div_rpow :
    Filter.Tendsto
      (fun n : ℕ ↦ (bipartiteExtremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2))
      Filter.atTop (nhds (1 / (2 * Real.sqrt 2))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hup : ∀ᶠ n : ℕ in atTop,
      (bipartiteExtremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) <
        1 / (2 * Real.sqrt 2) + ε := by
    filter_upwards [eventually_ge_atTop 1,
      hsqrt_atTop.eventually_gt_atTop (1 / ε)] with n hn hsq
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hdiv : (bipartiteExtremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) ≤
        1 / (2 * Real.sqrt 2) + 1 / Real.sqrt (n : ℝ) := by
      have h1 : ((n : ℝ) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 2) + (n : ℝ)) /
          (n : ℝ) ^ ((3 : ℝ) / 2) = 1 / (2 * Real.sqrt 2) + 1 / Real.sqrt (n : ℝ) := by
        have hr : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
            Real.rpow_add hn_pos, Real.rpow_one]
        rw [hr]
        have hsq_ne := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp [hn_pos.ne', hsq_ne]
      exact (div_le_div_of_nonneg_right (bipartiteExtremalNumber_cycleGraph_four_le n)
        hrpow_pos.le).trans_eq h1
    have hinv : 1 / Real.sqrt (n : ℝ) < ε := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      have hmul := mul_lt_mul_of_pos_left hsq hε
      rwa [mul_div_cancel₀ _ hε.ne'] at hmul
    linarith
  have hlo : ∀ᶠ n : ℕ in atTop,
      1 / (2 * Real.sqrt 2) - ε <
        (bipartiteExtremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    set η : ℝ := min (ε * Real.sqrt 2) (1 / 2)
    have hη_pos : 0 < η := by positivity
    have hdiv2_atTop : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun _ hn ↦ by omega⟩
    have hev_bal := hdiv2_atTop.eventually (exists_balanced_free_cycleGraph_four_eventually hη_pos)
    have hr_tendsto : Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      have hlo_t : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
        have hzero : Tendsto (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
        simpa using tendsto_const_nhds.sub hzero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hnat' : n ≤ 2 * (n / 2) + 1 := by omega
        have hcast : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat'
        have hrew : (1 / 2 : ℝ) - 1 / (2 * (n : ℝ)) = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
          field_simp [hn_pos.ne']
        rw [hrew, div_le_div_iff₀ (by positivity) hn_pos]
        nlinarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hreal : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : 2 * (n / 2) ≤ n)
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        linarith
    have hpow_const : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = 1 / (2 * Real.sqrt 2) := by
      have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_one]
      rw [one_div, Real.inv_rpow (by norm_num), h32, one_div]
    have hrpow_tendsto :
        Tendsto (fun n : ℕ ↦ (1 - η) * (((n / 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2))
          atTop (𝓝 ((1 - η) * (1 / (2 * Real.sqrt 2)))) := by
      rw [← hpow_const]
      exact tendsto_const_nhds.mul (hr_tendsto.rpow_const (by right; norm_num))
    have hlim_gt : 1 / (2 * Real.sqrt 2) - ε < (1 - η) * (1 / (2 * Real.sqrt 2)) := by
      have hη_le : η ≤ ε * Real.sqrt 2 := min_le_left _ _
      have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
      have hbound : η / (2 * Real.sqrt 2) ≤ ε / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have heq : (1 - η) * (1 / (2 * Real.sqrt 2)) =
          1 / (2 * Real.sqrt 2) - η / (2 * Real.sqrt 2) := by ring
      linarith
    filter_upwards [eventually_ge_atTop 2, hev_bal,
      hrpow_tendsto.eventually (lt_mem_nhds hlim_gt)] with n hn2 ⟨G, _, hle, hfree, hedges⟩ hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    have hmn : 2 * (n / 2) ≤ n := by omega
    have hge_nat := bipartiteExtremalNumber_cycleGraph_four_ge_of_balanced hmn hle hfree
    have hge_real : (G.edgeFinset.card : ℝ) ≤ (bipartiteExtremalNumber n (cycleGraph 4) : ℝ) := by
      exact_mod_cast hge_nat
    have hdiv_rpow : (((n / 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) =
        ((n / 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.div_rpow (Nat.cast_nonneg _) hn_pos.le _
    have hfrac : (1 - η) * (((n / 2 : ℕ) : ℝ) / (n : ℝ)) ^ ((3 : ℝ) / 2) ≤
        (bipartiteExtremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [hdiv_rpow, mul_div_assoc']
      exact div_le_div_of_nonneg_right (hedges.trans hge_real) hrpow_pos.le
    linarith
  filter_upwards [hup, hlo] with n hn_up hn_lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end CycleFourAsymptotic

/-! ### Concrete Witnesses -/

section Witnesses

private lemma free_cycleGraph_four_completeBipartite_one_three :
    (cycleGraph 4).Free (completeBipartiteGraph (Fin 1) (Fin 3)) := by
  rintro ⟨f⟩
  have hstep : ∀ {a b : Fin 1 ⊕ Fin 3},
      (completeBipartiteGraph (Fin 1) (Fin 3)).Adj a b → a.isLeft ≠ b.isLeft := by
    rintro (a | a) (b | b) h <;> simp at h ⊢
  have h01 := hstep (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
  have h12 := hstep (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2))
  have h23 := hstep (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))
  have hleft : ∀ {i j : Fin 4}, (f i).isLeft → (f j).isLeft → i = j := fun {i j} hi hj ↦ by
    apply f.injective
    rcases hfi : f i with a | a <;> rcases hfj : f j with b | b
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    all_goals simp_all
  by_cases h0 : (f 0).isLeft
  · have h2 : (f 2).isLeft := by cases (f 1).isLeft <;> cases h2 : (f 2).isLeft <;> simp_all
    exact absurd (hleft h0 h2) (by decide)
  · have h1 : (f 1).isLeft := by cases hb : (f 1).isLeft <;> simp_all
    have h3 : (f 3).isLeft := by cases (f 2).isLeft <;> cases hb : (f 3).isLeft <;> simp_all
    exact absurd (hleft h1 h3) (by decide)

private def cycleFourIsoK22 : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun := fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
      invFun := fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun | .inl 0 => rfl | .inl 1 => rfl | .inr 0 => rfl | .inr 1 => rfl }
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;> rw [completeBipartiteGraph_adj, cycleGraph_adj] <;> decide

/-- Exact value on `4` vertices: `bipartiteExtremalNumber 4 (cycleGraph 4) = 3`, attained by the
star `K_{1, 3}` (whereas the balanced bipartite graph `K_{2, 2} ≃_g C_4` is not `C_4`-free). -/
theorem bipartiteExtremalNumber_four_cycleGraph_four :
    bipartiteExtremalNumber 4 (cycleGraph 4) = 3 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [bipartiteExtremalNumber_le_iff]
    intro G _ hbip hfree
    obtain ⟨s, t, hst⟩ := isBipartite_iff_exists_isBipartiteWith.mp hbip
    let U : Finset (Fin 4) := s.toFinset
    let W : Finset (Fin 4) := t.toFinset
    have hUW : G.IsBipartiteWith (U : Set (Fin 4)) (W : Set (Fin 4)) := by
      simpa [U, W] using hst
    have hdisj : Disjoint U W := Finset.disjoint_coe.mp hUW.disjoint
    have hsum_card : U.card + W.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa using Finset.card_le_univ (U ∪ W)
    have hedges_eq : G.edgeFinset.card = ∑ u ∈ U, G.degree u :=
      (isBipartiteWith_sum_degrees_eq_card_edges hUW).symm
    have hdeg_le : ∀ u ∈ U, G.degree u ≤ W.card := fun u hu ↦ isBipartiteWith_degree_le hUW hu
    have hedges_le_mul : G.edgeFinset.card ≤ U.card * W.card := by
      calc G.edgeFinset.card
          = ∑ u ∈ U, G.degree u := hedges_eq
        _ ≤ ∑ _u ∈ U, W.card := Finset.sum_le_sum hdeg_le
        _ = U.card * W.card := by rw [Finset.sum_const, smul_eq_mul]
    by_cases hlt4 : G.edgeFinset.card ≤ 3
    · exact hlt4
    · exfalso
      have hge4 : 4 ≤ G.edgeFinset.card := by omega
      have hmul4 : 4 ≤ U.card * W.card := hge4.trans hedges_le_mul
      have hU2 : U.card = 2 := by nlinarith
      have hW2 : W.card = 2 := by nlinarith
      have hedges4 : G.edgeFinset.card = 4 := by nlinarith
      have hall_deg2 : ∀ u ∈ U, G.degree u = 2 := by
        intro u hu
        by_contra hne
        have hlt2 : G.degree u < 2 := Nat.lt_of_le_of_ne (hW2 ▸ hdeg_le u hu) hne
        have hsum_lt : ∑ x ∈ U, G.degree x < ∑ _x ∈ U, 2 :=
          Finset.sum_lt_sum (fun x hx ↦ hW2 ▸ hdeg_le x hx) ⟨u, hu, hlt2⟩
        rw [← hedges_eq, hedges4, Finset.sum_const, hU2, smul_eq_mul] at hsum_lt
        omega
      have hcomp : G.IsCompleteBetween U W := by
        intro u hu w hw
        have hsub : G.neighborFinset u ⊆ W := isBipartiteWith_neighborFinset_subset hUW hu
        have hcard_eq : (G.neighborFinset u).card = W.card := by
          rw [card_neighborFinset_eq_degree, hall_deg2 u hu, hW2]
        have hfull : G.neighborFinset u = W := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        exact (mem_neighborFinset G u w).mp (hfull ▸ hw)
      have hk22 : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ G :=
        completeBipartiteGraph_isContained_iff.mpr
          ⟨U, W, by simp [hU2], by simp [hW2], hcomp⟩
      exact hfree (cycleFourIsoK22.isContained.trans hk22)
  · have hcard4 : Fintype.card (Fin 1 ⊕ Fin 3) = 4 := by simp
    have hbip : (completeBipartiteGraph (Fin 1) (Fin 3)).IsBipartite :=
      IsBipartite.completeBipartiteGraph (Fin 1) (Fin 3)
    have hfree := free_cycleGraph_four_completeBipartite_one_three
    have hle := card_edgeFinset_le_bipartiteExtremalNumber hcard4 hbip hfree
    have hU_eq : ({Sum.inl 0} : Set (Fin 1 ⊕ Fin 3)) = Set.range Sum.inl := by
      ext x
      cases x with
      | inl a => simp [Fin.eq_zero a]
      | inr _ => simp
    have hW_eq : ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 1 ⊕ Fin 3)) :
        Set (Fin 1 ⊕ Fin 3)) = Set.range Sum.inr := by
      ext x
      cases x <;> simp
    have hbw : (completeBipartiteGraph (Fin 1) (Fin 3)).IsBipartiteWith
        (({Sum.inl 0} : Finset (Fin 1 ⊕ Fin 3)) : Set (Fin 1 ⊕ Fin 3))
        ((Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (Fin 1 ⊕ Fin 3)) :
          Set (Fin 1 ⊕ Fin 3)) := by
      rw [Finset.coe_singleton, hU_eq, hW_eq]
      exact IsBipartiteWith.completeBipartiteGraph (Fin 1) (Fin 3)
    have hdeg3 : (completeBipartiteGraph (Fin 1) (Fin 3)).degree (Sum.inl 0) = 3 := by
      rw [← card_neighborFinset_eq_degree]
      have hn : (completeBipartiteGraph (Fin 1) (Fin 3)).neighborFinset (Sum.inl 0) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        cases x <;> simp
      rw [hn, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hedges3 : #(completeBipartiteGraph (Fin 1) (Fin 3)).edgeFinset = 3 := by
      rw [← isBipartiteWith_sum_degrees_eq_card_edges hbw, Finset.sum_singleton, hdeg3]
    rwa [hedges3] at hle

/-- Concrete Fano-plane witness on `14` vertices: `21 ≤ bipartiteExtremalNumber 14 (cycleGraph 4)`
(attained by the 3-regular 14-vertex Heawood graph, the Levi graph of `PG(2, F_2)`). -/
theorem twentyOne_le_bipartiteExtremalNumber_fourteen_cycleGraph_four :
    21 ≤ bipartiteExtremalNumber 14 (cycleGraph 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using bipartiteExtremalNumber_cycleGraph_four_ge_of_prime (p := 2) (n := 14) (by norm_num)

end Witnesses

end SimpleGraph
