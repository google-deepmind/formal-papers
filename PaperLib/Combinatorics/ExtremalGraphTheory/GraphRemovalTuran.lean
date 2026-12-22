/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import PaperLib.Combinatorics.HypergraphRegularity.HypergraphRemoval
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graph Removal Applications in Generalized Turán Theory

This module develops generalized Turán upper bounds derived from the graph removal lemma,
hypergraph Turán bounds, book decompositions, and the Bondy–Simonovits even-cycle theorem on
canonical `Mathlib` `SimpleGraph` carriers:

1. **Gerbner–Palmer copy-count reduction**: for every finite graph `F` with `χ(F) = k ≥ 2` and
   any finite pattern `H`, `ex(n, H, F) ≤ ex(n, H, K_k) + o(n ^ |V(H)|)`, proved via
   `SimpleGraph.graph_removal` and `TauCeti.UniformHypergraph` Turán bounds.
2. **Alon–Shikhelman book-free triangle bound**: for every `t ≥ 1`, every sufficiently large
   `B_t`-free graph on `n` vertices has at most `ε * n ^ 2` triangles, giving
   `ex(n, K_3, B_t) = o(n ^ 2)`.
3. **Győri–Li odd-cycle triangle bound**: for every `ℓ ≥ 1`, every `C_{2ℓ+1}`-free graph on `n`
   vertices has at most `486 * ℓ ^ 2 * n ^ (1 + 1 / ℓ)` triangles, giving
   `ex(n, K_3, C_{2ℓ+1}) = O(n ^ (1 + 1 / ℓ))` and `ex(n, K_3, C_{2ℓ+1}) = o(n ^ 2)`.
4. **Concrete witnesses**: small finite witnesses on `C_5`, `T(6, 3)`, and `K_4`.

## Main declarations

* `SimpleGraph.exists_cliqueFree_sub_of_free_card_edgeFinset`
* `SimpleGraph.copyCount_le_copyCount_sub_add_card_edgeFinset_sdiff`
* `SimpleGraph.eventually_generalizedExtremalNumber_le_top_add`
* `SimpleGraph.exists_isLittleO_generalizedExtremalNumber_le_top`
* `SimpleGraph.eventually_card_cliqueFinset_three_le_of_free_bookGraph`
* `SimpleGraph.isLittleO_generalizedExtremalNumber_top_fin_three_bookGraph`
* `SimpleGraph.card_cliqueFinset_three_le_of_free_cycleGraph_odd`
* `SimpleGraph.isBigO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd`
* `SimpleGraph.isLittleO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd`

## References

* Dániel Gerbner, *On Turán-good graphs*, arXiv:2012.12646 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology Asymptotics

namespace SimpleGraph

/-! ### 1. Gerbner–Palmer Copy-Count Reduction -/

section GerbnerPalmer

private def cliqueHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : TauCeti.UniformHypergraph r V where
  edges := G.cliqueFinset r
  edge_card _ he := (mem_cliqueFinset_iff.mp he).card_eq

private lemma not_embeds_completeMultipartite_cliqueHypergraph
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r m : ℕ} (hm : 1 ≤ m) (hfree : ¬ completeEquipartiteGraph r m ⊑ G) :
    ¬ (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin r ↦ m)).Embeds
        (cliqueHypergraph G r) := by
  rw [TauCeti.UniformHypergraph.embeds_completeMultipartite_iff]
  rintro ⟨f, hf_inj, hf_edges⟩
  let φ : Fin r × Fin m → V := fun p ↦ f ⟨p.1, p.2⟩
  have hφ_inj : Function.Injective φ := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ by
    have hp := hf_inj h; injection hp with hi hj; subst hi; exact Prod.ext rfl hj
  refine hfree ⟨⟨⟨φ, fun {p₁ p₂} hp ↦ ?_⟩, hφ_inj⟩⟩
  rw [completeEquipartiteGraph_adj] at hp
  let g : Fin r → Fin m := fun i ↦ if i = p₁.1 then p₁.2 else if i = p₂.1 then p₂.2 else ⟨0, hm⟩
  exact (mem_cliqueFinset_iff.mp (hf_edges g)).isClique
    (mem_image.mpr ⟨p₁.1, mem_univ _, by simp [φ, g]⟩)
    (mem_image.mpr ⟨p₂.1, mem_univ _, by simp [φ, g, hp.symm]⟩)
    (hφ_inj.ne (fun h ↦ hp (congrArg Prod.fst h)))

private lemma rpow_inv_le_of_pow_le {M m n : ℕ} (hm : 1 ≤ m) (hM_le : M ^ m ≤ n) :
    (M : ℝ) ≤ (n : ℝ) ^ (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM_le : ((M ^ m : ℕ) : ℝ) ≤ n)
    (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  have h3 : (((M ^ m : ℕ) : ℝ)) ^ (1 / (m : ℝ)) = (M : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) m, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  rwa [h3] at h2

/-- **Clique-removal reduction for `k`-chromatic forbidden graphs.** For every finite graph `F`
with `F.chromaticNumber = k` (`2 ≤ k`) and every `ε > 0`, there exists `N₀ : ℕ` such that every
`F`-free finite graph `G` on `|V| ≥ N₀` vertices admits a `K_k`-free spanning subgraph `G' ≤ G`
obtained by deleting at most `ε * |V| ^ 2` edges. -/
theorem exists_cliqueFree_sub_of_free_card_edgeFinset.{u, w}
    {U : Type w} [Finite U] (F : SimpleGraph U) {k : ℕ} (hk : 2 ≤ k)
    (hχ : F.chromaticNumber = (k : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V →
      F.Free G →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G ∧ G'.CliqueFree k ∧
        (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have := Fintype.ofFinite U
  obtain ⟨CF⟩ := chromaticNumber_le_iff_colorable.mp hχ.le
  let m : ℕ := max 1 (Fintype.card U)
  have hm : 1 ≤ m := le_max_left 1 _
  have hF_in_K : F ⊑ completeEquipartiteGraph k m :=
    isContained_completeEquipartiteGraph_of_colorable CF m
      fun _ ↦ (Fintype.card_subtype_le _).trans (le_max_right 1 _)
  obtain ⟨C, hC_nonneg, hHT⟩ :=
    TauCeti.UniformHypergraph.exists_card_edges_le_of_not_embeds_completeMultipartite
      k hk (fun _ ↦ m) (fun _ ↦ hm)
  obtain ⟨δ_rem, hδ_rem_pos, hrem⟩ :=
    graph_removal.{u, 0} (⊤ : SimpleGraph (Fin k))
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ hε
  obtain ⟨M, hM⟩ := exists_nat_ge ((k.factorial : ℝ) * C / δ_rem)
  let N₀ : ℕ := max 1 (M ^ (m ^ (k - 1)))
  refine ⟨N₀, fun {V} _ _ G _ hn hfree ↦ ?_⟩
  set n := Fintype.card V
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_left 1 _).trans hn
  have hM_le_n : M ^ (m ^ (k - 1)) ≤ n := (le_max_right 1 _).trans hn
  have hH_free := not_embeds_completeMultipartite_cliqueHypergraph G hm
    (fun h ↦ hfree (hF_in_K.trans h))
  have hclique_bound : (#(G.cliqueFinset k) : ℝ) ≤
      C * (n : ℝ) ^ ((k : ℝ) - 1 / ((m : ℝ) ^ (k - 1))) := by
    have h := hHT (cliqueHypergraph G k) hH_free
    have hprod : (∏ _i : Fin (k - 1), (m : ℝ)) = (m : ℝ) ^ (k - 1) := by
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simpa [cliqueHypergraph, hprod] using h
  have hrpow_M : (M : ℝ) ≤ (n : ℝ) ^ (1 / (m : ℝ) ^ (k - 1)) := by
    have h := rpow_inv_le_of_pow_le (Nat.one_le_pow (k - 1) m hm) hM_le_n
    rwa [Nat.cast_pow] at h
  have hcopy_bound : (G.labelledCopyCount (⊤ : SimpleGraph (Fin k)) : ℝ) ≤
      δ_rem * (n : ℝ) ^ Fintype.card (Fin k) := by
    rw [labelledCopyCount_top, Fintype.card_fin, Nat.cast_mul]
    have hfac_C : (k.factorial : ℝ) * C ≤ δ_rem * (n : ℝ) ^ (1 / (m : ℝ) ^ (k - 1)) := by
      have hdiv := (div_le_iff₀ hδ_rem_pos).mp (hM.trans hrpow_M)
      linarith
    calc (k.factorial : ℝ) * (#(G.cliqueFinset k) : ℝ)
        ≤ ((k.factorial : ℝ) * C) * (n : ℝ) ^ ((k : ℝ) - 1 / (m : ℝ) ^ (k - 1)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hclique_bound (by positivity)
      _ ≤ (δ_rem * (n : ℝ) ^ (1 / (m : ℝ) ^ (k - 1))) *
            (n : ℝ) ^ ((k : ℝ) - 1 / (m : ℝ) ^ (k - 1)) := by gcongr
      _ = δ_rem * (n : ℝ) ^ k := by
          rw [mul_assoc, ← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_natCast]
  obtain ⟨G', hdec, hG'_le, hG'_del, hG'_free⟩ := hrem G hcopy_bound
  exact ⟨G', hdec, hG'_le, cliqueFree_iff_free_top_fin.mpr hG'_free, hG'_del⟩

private lemma exists_mk_eq_sym2 {α : Type*} (e : Sym2 α) : ∃ a b : α, s(a, b) = e :=
  Sym2.ind (fun a b ↦ ⟨a, b, rfl⟩) e

private lemma copyCount_eq_natCard {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {G₁ : G.Subgraph // Nonempty (H ≃g G₁.coe)} := by
  classical
  rw [copyCount, Fintype.card_eq_nat_card]

private lemma sigma_fun_apply_eq {α W V : Type*} {p : α → W → Prop} {a₁ a₂ : α}
    {F₁ : {w : W // p a₁ w} → V} {F₂ : {w : W // p a₂ w} → V}
    (ha : a₁ = a₂) (hF : HEq F₁ F₂) (w : W) (hw₁ : p a₁ w) :
    F₁ ⟨w, hw₁⟩ = F₂ ⟨w, ha ▸ hw₁⟩ := by
  subst ha; cases hF; rfl

/-- Every copy of `H` in `G` that is not contained in `G' ≤ G` uses at least one edge from
`G.edgeFinset \ G'.edgeFinset`, yielding the Gerbner–Palmer copy-count difference bound. -/
theorem copyCount_le_copyCount_sub_add_card_edgeFinset_sdiff
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    {G G' : SimpleGraph V} [Fintype G.edgeSet] [Fintype G'.edgeSet]
    (hle : G' ≤ G) (H : SimpleGraph W) [Fintype H.edgeSet] :
    G.copyCount H ≤ G'.copyCount H +
      (#H.edgeFinset * 2 * #(G.edgeFinset \ G'.edgeFinset)) *
        (Fintype.card V) ^ (Fintype.card W - 2) := by
  classical
  have hG : G.copyCount H = Fintype.card {G₁ : G.Subgraph // Nonempty (H ≃g G₁.coe)} := by
    rw [copyCount_eq_natCard, Fintype.card_eq_nat_card]
  have hG' : G'.copyCount H = Fintype.card {G₂ : G'.Subgraph // Nonempty (H ≃g G₂.coe)} := by
    rw [copyCount_eq_natCard, Fintype.card_eq_nat_card]
  rw [hG, hG']
  let T := {G₁ : G.Subgraph // Nonempty (H ≃g G₁.coe)}
  let P : T → Prop := fun G₁ ↦ G₁.val ≤ G.toSubgraph G' hle
  rw [← Fintype.card_congr (Equiv.sumCompl P), Fintype.card_sum]
  have hle1 : Fintype.card {G₁ : T // P G₁} ≤
      Fintype.card {G₂ : G'.Subgraph // Nonempty (H ≃g G₂.coe)} := by
    refine Fintype.card_le_of_injective
      (fun x ↦ ⟨⟨x.val.val.verts, x.val.val.Adj, fun huv ↦ x.property.2 huv,
        fun huv ↦ x.val.val.edge_vert huv, x.val.val.symm⟩, x.val.property⟩) ?_
    rintro ⟨⟨G₁, h₁⟩, hp₁⟩ ⟨⟨G₂, h₂⟩, hp₂⟩ hEq
    have hverts : G₁.verts = G₂.verts := congrArg (fun z ↦ z.val.verts) hEq
    have hadj : ∀ u v, G₁.Adj u v = G₂.Adj u v := fun u v ↦
      congrArg (fun z ↦ z.val.Adj u v) hEq
    exact Subtype.ext (Subtype.ext (Subgraph.ext hverts (funext₂ hadj)))
  let Target := Σ eH : H.edgeFinset,
    {eG : Sym2 V // eG ∈ G.edgeFinset \ G'.edgeFinset} × Bool × ({w : W // w ∉ eH.val} → V)
  have hTarget_card : Fintype.card Target =
      (#H.edgeFinset * 2 * #(G.edgeFinset \ G'.edgeFinset)) *
        (Fintype.card V) ^ (Fintype.card W - 2) := by
    have hrest : ∀ eH : H.edgeFinset,
        Fintype.card ({w : W // w ∉ eH.val} → V) = (Fintype.card V) ^ (Fintype.card W - 2) := by
      intro eH
      rw [Fintype.card_fun]
      congr 1
      have hsub : ({w : W // w ∉ eH.val} : Type _) ≃ {w : W // w ∉ eH.val.toFinset} :=
        Equiv.subtypeEquivRight (fun w ↦ by simp [Sym2.mem_toFinset])
      rw [Fintype.card_congr hsub, Fintype.card_subtype_compl, Fintype.card_coe,
        H.card_toFinset_mem_edgeFinset eH]
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_prod, Fintype.card_bool, hrest, Fintype.card_coe]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    ring
  have hle2 : Fintype.card {G₁ : T // ¬ P G₁} ≤ Fintype.card Target := by
    let repH (eH : H.edgeFinset) : W × W :=
      let a := (exists_mk_eq_sym2 eH.val).choose
      let b := (exists_mk_eq_sym2 eH.val).choose_spec.choose
      (a, b)
    have hrepH (eH : H.edgeFinset) : s((repH eH).1, (repH eH).2) = eH.val :=
      (exists_mk_eq_sym2 eH.val).choose_spec.choose_spec
    let repG (eG : {eG : Sym2 V // eG ∈ G.edgeFinset \ G'.edgeFinset}) : V × V :=
      let u := (exists_mk_eq_sym2 eG.val).choose
      let v := (exists_mk_eq_sym2 eG.val).choose_spec.choose
      (u, v)
    have hrepG (eG : {eG : Sym2 V // eG ∈ G.edgeFinset \ G'.edgeFinset}) :
        s((repG eG).1, (repG eG).2) = eG.val :=
      (exists_mk_eq_sym2 eG.val).choose_spec.choose_spec
    have hneG (eG : {eG : Sym2 V // eG ∈ G.edgeFinset \ G'.edgeFinset}) :
        (repG eG).1 ≠ (repG eG).2 := by
      have hnd := G.not_isDiag_of_mem_edgeFinset (mem_sdiff.mp eG.property).1
      rw [← hrepG eG, Sym2.mk_isDiag_iff] at hnd
      exact hnd
    have not_P_exists (x : {G₁ : T // ¬ P G₁}) :
        ∃ u v : V, x.val.val.Adj u v ∧ ¬ G'.Adj u v := by
      by_contra hnone
      push Not at hnone
      exact x.property ⟨Set.subset_univ _, fun {u v} huv ↦ hnone u v huv⟩
    let copyOf (x : {G₁ : T // ¬ P G₁}) : Copy H G :=
        x.val.val.coeCopy.comp x.val.property.some.toCopy
    let eHOf (x : {G₁ : T // ¬ P G₁}) : H.edgeFinset :=
      let G₁ := x.val.val
      let φ : H ≃g G₁.coe := x.val.property.some
      let hex := not_P_exists x
      let u := hex.choose
      let v := hex.choose_spec.choose
      have huv₁ : G₁.Adj u v := hex.choose_spec.choose_spec.1
      let x₀ : W := φ.symm ⟨u, G₁.edge_vert huv₁⟩
      let y₀ : W := φ.symm ⟨v, G₁.edge_vert huv₁.symm⟩
      have hx₀y₀ : H.Adj x₀ y₀ := φ.symm.map_rel_iff.mpr huv₁
      ⟨s(x₀, y₀), H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hx₀y₀)⟩
    let eGOf (x : {G₁ : T // ¬ P G₁}) : {eG : Sym2 V // eG ∈ G.edgeFinset \ G'.edgeFinset} :=
      let G₁ := x.val.val
      let hex := not_P_exists x
      let u := hex.choose
      let v := hex.choose_spec.choose
      have huv₁ : G₁.Adj u v := hex.choose_spec.choose_spec.1
      have hnuv' : ¬ G'.Adj u v := hex.choose_spec.choose_spec.2
      ⟨s(u, v), mem_sdiff.mpr
        ⟨G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (G₁.adj_sub huv₁)),
         fun hmem ↦ hnuv' (G'.mem_edgeSet.mp (G'.mem_edgeFinset.mp hmem))⟩⟩
    let bitOf (x : {G₁ : T // ¬ P G₁}) : Bool :=
      decide (copyOf x (repH (eHOf x)).1 = (repG (eGOf x)).1)
    let mapFn (x : {G₁ : T // ¬ P G₁}) : Target :=
      ⟨eHOf x, eGOf x, bitOf x, fun w ↦ copyOf x w.val⟩
    refine Fintype.card_le_of_injective mapFn ?_
    intro x₁ x₂ hEq
    have hf₁_sub (x : {G₁ : T // ¬ P G₁}) : (copyOf x).toSubgraph = x.val.val := by
      change Subgraph.map (x.val.val.hom.comp x.val.property.some.toHom) ⊤ = x.val.val
      rw [Subgraph.map_comp, Subgraph.map_iso_top, Subgraph.map_hom_top]
    have hmap_pair (x : {G₁ : T // ¬ P G₁}) :
        s(copyOf x (repH (eHOf x)).1, copyOf x (repH (eHOf x)).2) = (eGOf x).val := by
      let G₁ := x.val.val
      let φ : H ≃g G₁.coe := x.val.property.some
      let hex := not_P_exists x
      let u := hex.choose
      let v := hex.choose_spec.choose
      have huv₁ : G₁.Adj u v := hex.choose_spec.choose_spec.1
      let x₀ : W := φ.symm ⟨u, G₁.edge_vert huv₁⟩
      let y₀ : W := φ.symm ⟨v, G₁.edge_vert huv₁.symm⟩
      have hfx₀ : copyOf x x₀ = u := congrArg Subtype.val (φ.apply_symm_apply ⟨u, _⟩)
      have hfy₀ : copyOf x y₀ = v := congrArg Subtype.val (φ.apply_symm_apply ⟨v, _⟩)
      have hpair : s((repH (eHOf x)).1, (repH (eHOf x)).2) = s(x₀, y₀) := hrepH (eHOf x)
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, hfx₀, hfy₀]
      · rw [ha, hb, hfx₀, hfy₀, Sym2.eq_swap]
    have heH : eHOf x₁ = eHOf x₂ := congrArg Sigma.fst hEq
    have heG : eGOf x₁ = eGOf x₂ := congrArg (fun z : Target ↦ z.2.1) hEq
    have hbit : bitOf x₁ = bitOf x₂ := congrArg (fun z : Target ↦ z.2.2.1) hEq
    have hrest_heq : HEq (fun w : {w : W // w ∉ (eHOf x₁).val} ↦ copyOf x₁ w.val)
        (fun w : {w : W // w ∉ (eHOf x₂).val} ↦ copyOf x₂ w.val) := by
      have hsub_eq :
          (⟨eHOf x₁, fun w ↦ copyOf x₁ w.val⟩ :
            Σ eH : H.edgeFinset, {w : W // w ∉ eH.val} → V) =
          ⟨eHOf x₂, fun w ↦ copyOf x₂ w.val⟩ :=
        congrArg
          (fun z : Target ↦ (⟨z.1, z.2.2.2⟩ : Σ eH : H.edgeFinset, {w : W // w ∉ eH.val} → V))
          hEq
      exact (Sigma.ext_iff.mp hsub_eq).2
    have hs₁ : s(copyOf x₁ (repH (eHOf x₁)).1, copyOf x₁ (repH (eHOf x₁)).2) =
        s((repG (eGOf x₁)).1, (repG (eGOf x₁)).2) :=
      (hmap_pair x₁).trans (hrepG (eGOf x₁)).symm
    have hs₂ : s(copyOf x₂ (repH (eHOf x₁)).1, copyOf x₂ (repH (eHOf x₁)).2) =
        s((repG (eGOf x₁)).1, (repG (eGOf x₁)).2) := by
      rw [heH, heG]; exact (hmap_pair x₂).trans (hrepG (eGOf x₂)).symm
    have hbit₂ : decide (copyOf x₂ (repH (eHOf x₁)).1 = (repG (eGOf x₁)).1) = bitOf x₁ := by
      rw [heH, heG]; exact hbit.symm
    have hfa : copyOf x₁ (repH (eHOf x₁)).1 = copyOf x₂ (repH (eHOf x₁)).1 ∧
        copyOf x₁ (repH (eHOf x₁)).2 = copyOf x₂ (repH (eHOf x₁)).2 := by
      rw [Sym2.eq_iff] at hs₁ hs₂
      by_cases hb : bitOf x₁ = true
      · have h1 : copyOf x₁ (repH (eHOf x₁)).1 = (repG (eGOf x₁)).1 := by
          dsimp only [bitOf] at hb
          exact decide_eq_true_eq.mp hb
        have h2 : copyOf x₂ (repH (eHOf x₁)).1 = (repG (eGOf x₁)).1 := by
          rw [hb] at hbit₂
          exact decide_eq_true_eq.mp hbit₂
        have hb₁ : copyOf x₁ (repH (eHOf x₁)).2 = (repG (eGOf x₁)).2 := by
          rcases hs₁ with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd (h1.symm.trans h) (hneG (eGOf x₁))
        have hb₂ : copyOf x₂ (repH (eHOf x₁)).2 = (repG (eGOf x₁)).2 := by
          rcases hs₂ with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd (h2.symm.trans h) (hneG (eGOf x₁))
        exact ⟨h1.trans h2.symm, hb₁.trans hb₂.symm⟩
      · have hbf : bitOf x₁ = false := Bool.eq_false_iff.mpr hb
        have h1 : copyOf x₁ (repH (eHOf x₁)).1 ≠ (repG (eGOf x₁)).1 := by
          dsimp only [bitOf] at hbf
          exact decide_eq_false_iff_not.mp hbf
        have h2 : copyOf x₂ (repH (eHOf x₁)).1 ≠ (repG (eGOf x₁)).1 := by
          rw [hbf] at hbit₂
          exact decide_eq_false_iff_not.mp hbit₂
        rcases hs₁ with ⟨h, _⟩ | ⟨ha₁, hb₁⟩
        · exact absurd h h1
        · rcases hs₂ with ⟨h, _⟩ | ⟨ha₂, hb₂⟩
          · exact absurd h h2
          · exact ⟨ha₁.trans ha₂.symm, hb₁.trans hb₂.symm⟩
    have hf_eq : copyOf x₁ = copyOf x₂ := by
      ext w
      by_cases hw : w ∈ (eHOf x₁).val
      · have hw' : w ∈ s((repH (eHOf x₁)).1, (repH (eHOf x₁)).2) := (hrepH (eHOf x₁)).symm ▸ hw
        rw [Sym2.mem_iff] at hw'
        rcases hw' with rfl | rfl
        · exact hfa.1
        · exact hfa.2
      · exact sigma_fun_apply_eq (p := fun (eH : H.edgeFinset) (w : W) ↦ w ∉ eH.val)
          heH hrest_heq w hw
    have hsub_eq : x₁.val.val = x₂.val.val := by
      rw [← hf₁_sub x₁, ← hf₁_sub x₂]
      exact congrArg Copy.toSubgraph hf_eq
    exact Subtype.ext (Subtype.ext hsub_eq)
  exact Nat.add_le_add hle1 (hle2.trans_eq hTarget_card)

/-- **Gerbner–Palmer copy-count reduction (eventual `ε`-form).** For every finite pattern `H`,
every finite forbidden graph `F` with `F.chromaticNumber = k` (`2 ≤ k`), and every `ε > 0`,
`ex(n, H, F) ≤ ex(n, H, K_k) + ε * n ^ |W|` for all sufficiently large `n`. -/
theorem eventually_generalizedExtremalNumber_le_top_add
    {W U : Type*} [Fintype W] [Finite U] (H : SimpleGraph W) (F : SimpleGraph U)
    {k : ℕ} (hk : 2 ≤ k) (hχ : F.chromaticNumber = (k : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (generalizedExtremalNumber n H F : ℝ) ≤
        (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ) +
          ε * (n : ℝ) ^ Fintype.card W := by
  classical
  let m : ℕ := max 1 (#H.edgeFinset * 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (le_max_left 1 (#H.edgeFinset * 2))
  let ε' : ℝ := ε / (m : ℝ)
  have hε' : 0 < ε' := div_pos hε hm_pos
  obtain ⟨N₀, hN₀⟩ := exists_cliqueFree_sub_of_free_card_edgeFinset.{0, _} F hk hχ hε'
  have hF_ne_bot : F ≠ ⊥ := by
    intro hbot
    subst hbot
    have hcol : (⊥ : SimpleGraph U).Colorable 1 :=
      ⟨Coloring.mk (fun _ ↦ 0) (fun h ↦ False.elim h)⟩
    have hle := hcol.chromaticNumber_le
    rw [hχ] at hle
    have h1 : k ≤ 1 := by exact_mod_cast hle
    omega
  filter_upwards [eventually_ge_atTop N₀] with n hn
  obtain ⟨G, hG_free, hG_count⟩ :=
    exists_free_copyCount_eq_generalizedExtremalNumber (n := n) (H := H)
      ⟨⊥, free_bot hF_ne_bot⟩
  obtain ⟨G', _, hG'_le, hG'_cf, hdel⟩ :=
    hN₀ G (by simpa only [Fintype.card_fin] using hn) hG_free
  have hG'_top_free : (⊤ : SimpleGraph (Fin k)).Free G' :=
    cliqueFree_iff_free_top_fin.mp hG'_cf
  have hG'_bound : G'.copyCount H ≤ generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) :=
    copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hG'_top_free
  have hdiff := copyCount_le_copyCount_sub_add_card_edgeFinset_sdiff hG'_le H
  rw [hG_count, Fintype.card_fin] at hdiff
  have hdiffR : (generalizedExtremalNumber n H F : ℝ) ≤
      (G'.copyCount H : ℝ) +
        (#H.edgeFinset * 2 : ℝ) * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) *
          (n : ℝ) ^ (Fintype.card W - 2) := by
    exact_mod_cast hdiff
  have hG'_boundR : (G'.copyCount H : ℝ) ≤
      (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ) := by
    exact_mod_cast hG'_bound
  have hdelR : (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε' * (n : ℝ) ^ 2 := by
    simpa only [Fintype.card_fin] using hdel
  have hcoef : (#H.edgeFinset * 2 : ℝ) * ε' ≤ ε := by
    have hm_ge : (#H.edgeFinset * 2 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_max_right 1 (#H.edgeFinset * 2)
    calc (#H.edgeFinset * 2 : ℝ) * ε'
        ≤ (m : ℝ) * (ε / (m : ℝ)) := by gcongr
      _ = ε := mul_div_cancel₀ ε hm_pos.ne'
  have herr : (#H.edgeFinset * 2 : ℝ) * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) *
      (n : ℝ) ^ (Fintype.card W - 2) ≤ ε * (n : ℝ) ^ Fintype.card W := by
    by_cases hw : 2 ≤ Fintype.card W
    · calc (#H.edgeFinset * 2 : ℝ) * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) *
            (n : ℝ) ^ (Fintype.card W - 2)
          ≤ (#H.edgeFinset * 2 : ℝ) * (ε' * (n : ℝ) ^ 2) *
              (n : ℝ) ^ (Fintype.card W - 2) := by gcongr
        _ = ((#H.edgeFinset * 2 : ℝ) * ε') * ((n : ℝ) ^ 2 * (n : ℝ) ^ (Fintype.card W - 2)) := by
            ring
        _ ≤ ε * ((n : ℝ) ^ 2 * (n : ℝ) ^ (Fintype.card W - 2)) := by gcongr
        _ = ε * (n : ℝ) ^ Fintype.card W := by
            rw [← pow_add, show 2 + (Fintype.card W - 2) = Fintype.card W by omega]
    · have hH_empty : H.edgeFinset = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        have he_card : e.toFinset.card = 2 := H.card_toFinset_mem_edgeFinset ⟨e, he⟩
        have hle_W : e.toFinset.card ≤ Fintype.card W := card_le_univ _
        omega
      simp only [hH_empty, card_empty, Nat.cast_zero, zero_mul]
      positivity
  linarith

/-- **Gerbner–Palmer copy-count reduction (little-`o` form).** For every finite pattern `H` and
every finite forbidden graph `F` with `F.chromaticNumber = k` (`2 ≤ k`), there exists a function
`f : ℕ → ℝ` with `f =o[atTop] (fun n ↦ (n : ℝ) ^ |W|)` such that
`ex(n, H, F) ≤ ex(n, H, K_k) + f n` for all `n : ℕ`. -/
theorem exists_isLittleO_generalizedExtremalNumber_le_top
    {W U : Type*} [Fintype W] [Finite U] (H : SimpleGraph W) (F : SimpleGraph U)
    {k : ℕ} (hk : 2 ≤ k) (hχ : F.chromaticNumber = (k : ℕ)) :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ Fintype.card W) ∧
      ∀ n : ℕ, (generalizedExtremalNumber n H F : ℝ) ≤
        (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ) + f n := by
  let f : ℕ → ℝ := fun n ↦
    max ((generalizedExtremalNumber n H F : ℝ) -
      (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ)) 0
  refine ⟨f, ?_, fun n ↦ ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [eventually_generalizedExtremalNumber_le_top_add H F hk hχ hε] with n hn
    have hf_nonneg : 0 ≤ f n := le_max_right _ _
    have hf_le : f n ≤ ε * (n : ℝ) ^ Fintype.card W :=
      max_le (by linarith) (by positivity)
    rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg (by positivity)]
    exact hf_le
  · have hle := le_max_left ((generalizedExtremalNumber n H F : ℝ) -
      (generalizedExtremalNumber n H (⊤ : SimpleGraph (Fin k)) : ℝ)) 0
    linarith

end GerbnerPalmer

/-! ### 2. Alon–Shikhelman Book-Free Triangle Bound -/

section AlonShikhelman

private lemma card_cliqueFinset_three_le_of_maximal_disjoint
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : G.bookSize < t)
    (M : Finset (Finset V)) (hMsub : M ⊆ G.cliqueFinset 3)
    (hcover : ∀ T ∈ G.cliqueFinset 3, ∃ S ∈ M, 2 ≤ #(T ∩ S)) :
    #(G.cliqueFinset 3) ≤ 3 * t * #M := by
  have hjoint_le : G.jointSize 3 ≤ t := by
    rw [jointSize_three_eq_bookSize]; omega
  let pairs : Finset (Finset V) := M.biUnion fun S ↦ S.powersetCard 2
  have hsub_union : G.cliqueFinset 3 ⊆ pairs.biUnion fun e ↦ (G.cliqueFinset 3).filter (e ⊆ ·) :=
    fun T hT ↦ by
      obtain ⟨S, hSM, hTS⟩ := hcover T hT
      obtain ⟨e, he_sub, he_card⟩ := exists_subset_card_eq hTS
      refine mem_biUnion.mpr ⟨e, mem_biUnion.mpr ⟨S, hSM, ?_⟩, mem_filter.mpr ⟨hT, ?_⟩⟩
      · exact mem_powersetCard.mpr ⟨he_sub.trans inter_subset_right, he_card⟩
      · exact he_sub.trans inter_subset_left
  have hfib_le : ∀ e ∈ pairs, #((G.cliqueFinset 3).filter (e ⊆ ·)) ≤ t := by
    intro e he
    obtain ⟨S, hSM, heS⟩ := mem_biUnion.mp he
    obtain ⟨he_sub_S, he_card⟩ := mem_powersetCard.mp heS
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he_card
    have hScl := mem_cliqueFinset_iff.mp (hMsub hSM)
    have hadj : G.Adj u v :=
      hScl.isClique (he_sub_S (by simp)) (he_sub_S (by simp)) huv
    have hsub_pair : (G.cliqueFinset 3).filter ({u, v} ⊆ ·) ⊆ G.pairCliqueFinset 3 u v := by
      intro T hT
      obtain ⟨hTcl, heT⟩ := mem_filter.mp hT
      exact mem_pairCliqueFinset.mpr
        ⟨mem_cliqueFinset_iff.mp hTcl, heT (by simp), heT (by simp)⟩
    exact (card_le_card hsub_pair).trans ((card_pairCliqueFinset_le_jointSize hadj).trans hjoint_le)
  have hpairs_le : #pairs ≤ 3 * #M := by
    calc #pairs
        ≤ ∑ S ∈ M, #(S.powersetCard 2) := card_biUnion_le
      _ = ∑ S ∈ M, 3 := Finset.sum_congr rfl fun S hS ↦ by
          rw [card_powersetCard, (mem_cliqueFinset_iff.mp (hMsub hS)).card_eq]; decide
      _ = 3 * #M := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc #(G.cliqueFinset 3)
      ≤ #(pairs.biUnion fun e ↦ (G.cliqueFinset 3).filter (e ⊆ ·)) := card_le_card hsub_union
    _ ≤ ∑ e ∈ pairs, #((G.cliqueFinset 3).filter (e ⊆ ·)) := card_biUnion_le
    _ ≤ ∑ _ ∈ pairs, t := Finset.sum_le_sum hfib_le
    _ = #pairs * t := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (3 * #M) * t := Nat.mul_le_mul_right t hpairs_le
    _ = 3 * t * #M := by ring

/-- **Alon–Shikhelman book-free triangle bound**: for every `t ≥ 1` and `ε > 0`, every
sufficiently large `B_t`-free finite graph `G` on `V` contains at most `ε * |V| ^ 2` triangles. -/
theorem eventually_card_cliqueFinset_three_le_of_free_bookGraph.{u}
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      N₀ ≤ Fintype.card V → (bookGraph t).Free G →
      (#(G.cliqueFinset 3) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  classical
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨δ, hδ_pos, htri⟩ :=
    triangle_removal_of_hypergraph_removal.{u} (show (0 : ℝ) < ε / (3 * (t : ℝ)) by positivity)
  let N₀ : ℕ := max 1 (⌈3 * (t : ℝ) / δ⌉₊)
  refine ⟨N₀, fun {V} _ _ G _ hn hfree ↦ ?_⟩
  set n : ℕ := Fintype.card V
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have : Nonempty V := Fintype.card_pos_iff.mp hn1
  have hbook_lt : G.bookSize < t := (free_bookGraph_iff ht).mp hfree
  let P : Finset (Finset (Finset V)) :=
    (G.cliqueFinset 3).powerset.filter fun M ↦
      ∀ S ∈ M, ∀ T ∈ M, S ≠ T → #(S ∩ T) ≤ 1
  have hPne : P.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨M, hMP, hMmax⟩ := exists_max_image P Finset.card hPne
  obtain ⟨hMpow, hMdisj⟩ := mem_filter.mp hMP
  have hMsub : M ⊆ G.cliqueFinset 3 := mem_powerset.mp hMpow
  have hcover : ∀ T ∈ G.cliqueFinset 3, ∃ S ∈ M, 2 ≤ #(T ∩ S) := fun T hT ↦ by
    by_cases hTM : T ∈ M
    · exact ⟨T, hTM, by rw [inter_self, (mem_cliqueFinset_iff.mp hT).card_eq]; omega⟩
    · have hnotP : insert T M ∉ P := fun hmem ↦ by
        have hle := hMmax (insert T M) hmem
        rw [card_insert_of_notMem hTM] at hle; omega
      have hpow : insert T M ∈ (G.cliqueFinset 3).powerset :=
        mem_powerset.mpr (insert_subset hT hMsub)
      have hnot : ¬ (∀ S₁ ∈ insert T M, ∀ S₂ ∈ insert T M, S₁ ≠ S₂ → #(S₁ ∩ S₂) ≤ 1) :=
        fun h ↦ hnotP (mem_filter.mpr ⟨hpow, h⟩)
      push Not at hnot
      rcases hnot with ⟨S₁, hS₁, S₂, hS₂, hne, hcard⟩
      rcases mem_insert.mp hS₁ with rfl | hS₁M <;> rcases mem_insert.mp hS₂ with rfl | hS₂M
      · exact (hne rfl).elim
      · exact ⟨S₂, hS₂M, hcard⟩
      · exact ⟨S₁, hS₁M, by rwa [inter_comm]⟩
      · exact absurd (hMdisj S₁ hS₁M S₂ hS₂M hne) (by omega)
  have htri_M : #(G.cliqueFinset 3) ≤ 3 * t * #M :=
    card_cliqueFinset_three_le_of_maximal_disjoint G hbook_lt M hMsub hcover
  have hex_pair : ∀ S ∈ M, ∃ u ∈ S, ∃ v ∈ S, u ≠ v := fun S hS ↦
    one_lt_card.mp (by rw [(mem_cliqueFinset_iff.mp (hMsub hS)).card_eq]; omega)
  let pairOf (S : Finset V) (hS : S ∈ M) : Sym2 V :=
    s((hex_pair S hS).choose, (hex_pair S hS).choose_spec.2.choose)
  have hM_le_edges : #M ≤ #G.edgeFinset := by
    let φ : Finset V → Sym2 V := fun S ↦
      if hS : S ∈ M then pairOf S hS else s(Classical.arbitrary V, Classical.arbitrary V)
    refine card_le_card_of_injOn φ (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_)
    · have hS' : S ∈ M := mem_coe.mp hS
      have hp := (hex_pair S hS').choose_spec
      have hvp := hp.2.choose_spec
      have hadj : G.Adj (hex_pair S hS').choose hp.2.choose :=
        (mem_cliqueFinset_iff.mp (hMsub hS')).isClique hp.1 hvp.1 hvp.2
      change φ S ∈ G.edgeFinset
      simp only [φ, hS', ↓reduceDIte, pairOf, mem_edgeFinset, mem_edgeSet]
      exact hadj
    · by_contra hne
      have hS₁' : S₁ ∈ M := mem_coe.mp hS₁
      have hS₂' : S₂ ∈ M := mem_coe.mp hS₂
      have hp₁ := (hex_pair S₁ hS₁').choose_spec
      have hvp₁ := hp₁.2.choose_spec
      have hp₂ := (hex_pair S₂ hS₂').choose_spec
      have hEq' : s((hex_pair S₁ hS₁').choose, hp₁.2.choose) =
          s((hex_pair S₂ hS₂').choose, hp₂.2.choose) := by
        simpa only [φ, hS₁', hS₂', ↓reduceDIte, pairOf] using hEq
      have hu₁ : (hex_pair S₁ hS₁').choose ∈ S₂ := by
        rcases Sym2.eq_iff.mp hEq' with ⟨h, _⟩ | ⟨h, _⟩
        · exact h ▸ hp₂.1
        · exact h ▸ hp₂.2.choose_spec.1
      have hv₁ : hp₁.2.choose ∈ S₂ := by
        rcases Sym2.eq_iff.mp hEq' with ⟨_, h⟩ | ⟨_, h⟩
        · exact h ▸ hp₂.2.choose_spec.1
        · exact h ▸ hp₂.1
      have hsub : ({(hex_pair S₁ hS₁').choose, hp₁.2.choose} : Finset V) ⊆ S₁ ∩ S₂ :=
        insert_subset (mem_inter.mpr ⟨hp₁.1, hu₁⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvp₁.1, hv₁⟩))
      have hcard : 2 ≤ #(S₁ ∩ S₂) := by
        simpa [card_pair hvp₁.2] using card_le_card hsub
      exact absurd (hMdisj S₁ hS₁' S₂ hS₂' hne) (by omega)
  have hM_le_sq : #M ≤ n ^ 2 := by
    have h1 := hM_le_edges.trans G.card_edgeFinset_le_card_choose_two
    have h2 : n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    exact h1.trans h2
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ S ∈ M, u ∈ S ∧ v ∈ S
      symm := ⟨fun _ _ ⟨hne, S, hS, hu, hv⟩ ↦ ⟨hne.symm, S, hS, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hG'_le : G' ≤ G := fun {u v} ⟨hne, S, hSM, hu, hv⟩ ↦
    (mem_cliqueFinset_iff.mp (hMsub hSM)).isClique hu hv hne
  have hG'_tri : (#(G'.cliqueFinset 3) : ℝ) ≤ δ * (n : ℝ) ^ 3 := by
    have hsub_tri : #(G'.cliqueFinset 3) ≤ #(G.cliqueFinset 3) :=
      card_le_card fun T hT ↦ mem_cliqueFinset_iff.mpr ((mem_cliqueFinset_iff.mp hT).mono hG'_le)
    have hle_nat : #(G'.cliqueFinset 3) ≤ 3 * t * n ^ 2 :=
      hsub_tri.trans (htri_M.trans (Nat.mul_le_mul_left (3 * t) hM_le_sq))
    have hle_real : (#(G'.cliqueFinset 3) : ℝ) ≤ 3 * (t : ℝ) * (n : ℝ) ^ 2 := by
      exact_mod_cast hle_nat
    have hceil_le : 3 * (t : ℝ) / δ ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
    have h3t_le : 3 * (t : ℝ) ≤ δ * (n : ℝ) := by
      rw [mul_comm δ]; exact (div_le_iff₀ hδ_pos).mp hceil_le
    calc (#(G'.cliqueFinset 3) : ℝ)
        ≤ 3 * (t : ℝ) * (n : ℝ) ^ 2 := hle_real
      _ ≤ (δ * (n : ℝ)) * (n : ℝ) ^ 2 := by gcongr
      _ = δ * (n : ℝ) ^ 3 := by ring
  obtain ⟨G'', _, hG''_le, hG''_del, hG''_cf⟩ := htri G' hG'_tri
  have hex_del : ∀ S ∈ M, ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬ G''.Adj u v := fun S hSM ↦ by
    have hSG' : G'.IsNClique 3 S :=
      ⟨fun u hu v hv huv ↦ ⟨huv, S, hSM, hu, hv⟩, (mem_cliqueFinset_iff.mp (hMsub hSM)).card_eq⟩
    have hnot : ¬ G''.IsNClique 3 S := hG''_cf S
    rw [isNClique_iff, hSG'.card_eq] at hnot
    have hnot_cl : ¬ G''.IsClique (S : Set V) := fun hcl ↦ hnot ⟨hcl, rfl⟩
    dsimp only [IsClique, Set.Pairwise] at hnot_cl
    push Not at hnot_cl
    rcases hnot_cl with ⟨u, hu, v, hv, huv, hnuv⟩
    exact ⟨u, hu, v, hv, huv, hnuv⟩
  have hM_le_del : #M ≤ #(G'.edgeFinset \ G''.edgeFinset) := by
    let ψ : Finset V → Sym2 V := fun S ↦
      if hS : S ∈ M then s((hex_del S hS).choose, (hex_del S hS).choose_spec.2.choose)
      else s(Classical.arbitrary V, Classical.arbitrary V)
    refine card_le_card_of_injOn ψ (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_)
    · have hS' : S ∈ M := mem_coe.mp hS
      have hp := (hex_del S hS').choose_spec
      have hvp := hp.2.choose_spec
      have hadj' : G'.Adj (hex_del S hS').choose hp.2.choose :=
        ⟨hvp.2.1, S, hS', hp.1, hvp.1⟩
      change ψ S ∈ G'.edgeFinset \ G''.edgeFinset
      simp only [ψ, hS', ↓reduceDIte]
      rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet]
      exact ⟨hadj', hvp.2.2⟩
    · by_contra hne
      have hS₁' : S₁ ∈ M := mem_coe.mp hS₁
      have hS₂' : S₂ ∈ M := mem_coe.mp hS₂
      have hp₁ := (hex_del S₁ hS₁').choose_spec
      have hvp₁ := hp₁.2.choose_spec
      have hp₂ := (hex_del S₂ hS₂').choose_spec
      have hEq' : s((hex_del S₁ hS₁').choose, hp₁.2.choose) =
          s((hex_del S₂ hS₂').choose, hp₂.2.choose) := by
        simpa only [ψ, hS₁', hS₂', ↓reduceDIte] using hEq
      have hu₁ : (hex_del S₁ hS₁').choose ∈ S₂ := by
        rcases Sym2.eq_iff.mp hEq' with ⟨h, _⟩ | ⟨h, _⟩
        · exact h ▸ hp₂.1
        · exact h ▸ hp₂.2.choose_spec.1
      have hv₁ : hp₁.2.choose ∈ S₂ := by
        rcases Sym2.eq_iff.mp hEq' with ⟨_, h⟩ | ⟨_, h⟩
        · exact h ▸ hp₂.2.choose_spec.1
        · exact h ▸ hp₂.1
      have hsub : ({(hex_del S₁ hS₁').choose, hp₁.2.choose} : Finset V) ⊆ S₁ ∩ S₂ :=
        insert_subset (mem_inter.mpr ⟨hp₁.1, hu₁⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvp₁.1, hv₁⟩))
      have hcard : 2 ≤ #(S₁ ∩ S₂) := by
        simpa [card_pair hvp₁.2.1] using card_le_card hsub
      exact absurd (hMdisj S₁ hS₁' S₂ hS₂' hne) (by omega)
  have hM_real : (#M : ℝ) ≤ (ε / (3 * (t : ℝ))) * (n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr hM_le_del).trans hG''_del
  have htri_real : (#(G.cliqueFinset 3) : ℝ) ≤ 3 * (t : ℝ) * (#M : ℝ) := by
    exact_mod_cast htri_M
  calc (#(G.cliqueFinset 3) : ℝ)
      ≤ 3 * (t : ℝ) * (#M : ℝ) := htri_real
    _ ≤ 3 * (t : ℝ) * ((ε / (3 * (t : ℝ))) * (n : ℝ) ^ 2) := by gcongr
    _ = ε * (n : ℝ) ^ 2 := by field_simp

/-- **Alon–Shikhelman asymptotic book-free triangle bound**: for every `t ≥ 1`,
`ex(n, K_3, B_t) = o(n ^ 2)`. -/
theorem isLittleO_generalizedExtremalNumber_top_fin_three_bookGraph
    {t : ℕ} (ht : 1 ≤ t) :
    (fun n : ℕ ↦
      (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3)) (bookGraph t) : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  classical
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_card_cliqueFinset_three_le_of_free_bookGraph.{0} ht hε
  have hbook_ne_bot : bookGraph t ≠ ⊥ := by
    intro hbot
    have hadj : (bookGraph t).Adj (.inl 0) (.inl 1) := by simp
    rw [hbot] at hadj
    exact hadj
  filter_upwards [eventually_ge_atTop N₀] with n hn
  obtain ⟨G, hG_free, hG_count⟩ :=
    exists_free_copyCount_eq_generalizedExtremalNumber (n := n)
      (H := (⊤ : SimpleGraph (Fin 3))) ⟨⊥, free_bot hbook_ne_bot⟩
  rw [copyCount_top_eq_card_cliqueFinset] at hG_count
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← hG_count]
  simpa only [Fintype.card_fin] using hN₀ G (by simpa only [Fintype.card_fin] using hn) hG_free

end AlonShikhelman

/-! ### 3. Győri–Li Odd-Cycle Triangle Bound -/

section GyoriLi

private lemma isContained_cycleGraph_of_succ {V : Type*} {G : SimpleGraph V}
    {m : ℕ} [NeZero m] (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, G.Adj (f i) (f (i + 1))) :
    cycleGraph m ⊑ G := by
  refine ⟨⟨⟨f, fun {u v} huv ↦ ?_⟩, hinj⟩⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
  · exact hadj u
  · exact (hadj v).symm

private lemma cycle_succ_extend {V : Type*} {R : V → V → Prop}
    {m : ℕ} (hm : 2 ≤ m) (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin m, R (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (w : V) (hw : ∀ i : Fin m, f i ≠ w)
    (hlast : R (f ⟨m - 1, by omega⟩) w) (hfirst : R w (f ⟨0, by omega⟩)) :
    ∃ g : Fin (m + 1) → V, Function.Injective g ∧
      ∀ i : Fin (m + 1), R (g i) (g ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
  let g : Fin (m + 1) → V := fun i ↦ if hi : i.val < m then f ⟨i.val, hi⟩ else w
  refine ⟨g, ?_, ?_⟩
  · intro i j hEq
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [g, hi, hj, ↓reduceDIte] at hEq
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hinj hEq))
    · simp only [g, hi, hj, ↓reduceDIte] at hEq; exact absurd hEq (hw _)
    · simp only [g, hi, hj, ↓reduceDIte] at hEq; exact absurd hEq.symm (hw _)
    · exact Fin.ext (by omega)
  · intro i
    have hi_le : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
    rcases (by omega : i.val + 1 < m ∨ i.val + 1 = m ∨ i.val = m) with h1 | h2 | h3
    · have hi : i.val < m := by omega
      have hnext : (i.val + 1) % (m + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hi1 : (i.val + 1) % (m + 1) < m := by omega
      have heq1 : (⟨(i.val + 1) % (m + 1), hi1⟩ : Fin m) =
          ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp only; rw [hnext, Nat.mod_eq_of_lt h1]
      simpa only [g, hi, hi1, ↓reduceDIte, heq1] using hadj ⟨i.val, hi⟩
    · have hi : i.val < m := by omega
      have hnext : (i.val + 1) % (m + 1) = m := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
      have hi1 : ¬ (i.val + 1) % (m + 1) < m := by omega
      have heq0 : (⟨i.val, hi⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa only [g, hi, hi1, ↓reduceDIte, heq0] using hlast
    · have hi : ¬ i.val < m := by omega
      have hnext : (i.val + 1) % (m + 1) = 0 := by rw [h3, Nat.mod_self]
      have hi1 : (i.val + 1) % (m + 1) < m := by omega
      have heq0 : (⟨(i.val + 1) % (m + 1), hi1⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext hnext
      simpa only [g, hi, hi1, ↓reduceDIte, heq0] using hfirst

private lemma exists_tripartite_sub_card_cliqueFinset
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (c : V → Fin 3) (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G' ≤ G ∧ (∀ u v, G'.Adj u v → c u ≠ c v) ∧
      2 * #(G.cliqueFinset 3) ≤ 9 * #(G'.cliqueFinset 3) := by
  classical
  by_cases hne : (G.cliqueFinset 3).Nonempty
  · obtain ⟨T₀, hT₀⟩ := hne
    have h3le : 3 ≤ Fintype.card V := by
      rw [← (mem_cliqueFinset_iff.mp hT₀).card_eq]; exact card_le_univ T₀
    let subG (c : V → Fin 3) : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ c u ≠ c v
        symm := ⟨fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩ }
    have hfib_card : ∀ T ∈ G.cliqueFinset 3,
        #(Finset.univ.filter fun c : V → Fin 3 ↦ Set.InjOn c (T : Set V)) =
          6 * 3 ^ (Fintype.card V - 3) := fun T hT ↦ by
      rw [← Fintype.card_subtype]
      let e : {c : V → Fin 3 // Set.InjOn c (T : Set V)} ≃
          (T ↪ Fin 3) × ({v : V // v ∉ T} → Fin 3) :=
        { toFun := fun ⟨c, hc⟩ ↦
            (⟨fun x ↦ c x.val, fun x₁ x₂ h ↦ Subtype.ext
                (hc x₁.property x₂.property h)⟩, fun v ↦ c v.val)
          invFun := fun ⟨f, g⟩ ↦
            ⟨fun v ↦ if hv : v ∈ T then f ⟨v, hv⟩ else g ⟨v, hv⟩, fun x hx y hy h ↦ by
              simp only [mem_coe] at hx hy
              simp only [hx, hy, ↓reduceDIte] at h
              exact congrArg Subtype.val (f.injective h)⟩
          left_inv := fun ⟨c, hc⟩ ↦ by ext v; dsimp; split_ifs <;> rfl
          right_inv := fun ⟨f, g⟩ ↦ by
            refine Prod.ext (Function.Embedding.ext fun ⟨x, hx⟩ ↦ ?_) (funext fun ⟨v, hv⟩ ↦ ?_)
            · simp
            · simp [hv] }
      rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fun,
        Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin,
        (mem_cliqueFinset_iff.mp hT).card_eq, Nat.descFactorial_self]
      rfl
    have hsum : ∑ c : V → Fin 3, #((subG c).cliqueFinset 3) =
        6 * 3 ^ (Fintype.card V - 3) * #(G.cliqueFinset 3) := by
      calc ∑ c : V → Fin 3, #((subG c).cliqueFinset 3)
          = ∑ c : V → Fin 3, ∑ T ∈ G.cliqueFinset 3,
              if Set.InjOn c (T : Set V) then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext T; simp only [mem_filter, mem_cliqueFinset_iff]
            exact ⟨fun h ↦ ⟨h.mono (fun _ _ h' ↦ And.left h'), fun x hx y hy hEq ↦
                by_contra fun hne ↦ (h.isClique hx hy hne).2 hEq⟩,
              fun ⟨hT, hc⟩ ↦ ⟨fun x hx y hy hne ↦
                ⟨hT.isClique hx hy hne, fun hEq ↦ hne (hc hx hy hEq)⟩, hT.card_eq⟩⟩
        _ = ∑ T ∈ G.cliqueFinset 3,
              #(Finset.univ.filter fun c : V → Fin 3 ↦ Set.InjOn c (T : Set V)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ _ ∈ G.cliqueFinset 3, 6 * 3 ^ (Fintype.card V - 3) :=
            Finset.sum_congr rfl hfib_card
        _ = 6 * 3 ^ (Fintype.card V - 3) * #(G.cliqueFinset 3) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hpow : 3 ^ Fintype.card V = 27 * 3 ^ (Fintype.card V - 3) := by
      calc 3 ^ Fintype.card V
          = 3 ^ (3 + (Fintype.card V - 3)) := by
            conv_lhs => rw [show Fintype.card V = 3 + (Fintype.card V - 3) by omega]
        _ = 27 * 3 ^ (Fintype.card V - 3) := by rw [pow_add]; norm_num
    have hex_c : ∃ c : V → Fin 3, 2 * #(G.cliqueFinset 3) ≤ 9 * #((subG c).cliqueFinset 3) := by
      by_contra hbad
      push Not at hbad
      have hlt : ∑ c : V → Fin 3, 9 * #((subG c).cliqueFinset 3) <
          ∑ _ : V → Fin 3, 2 * #(G.cliqueFinset 3) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦ hbad c
      have hlhs : ∑ c : V → Fin 3, 9 * #((subG c).cliqueFinset 3) =
          9 * (6 * 3 ^ (Fintype.card V - 3) * #(G.cliqueFinset 3)) := by
        rw [← Finset.mul_sum, hsum]
      have hrhs : ∑ _ : V → Fin 3, 2 * #(G.cliqueFinset 3) =
          3 ^ Fintype.card V * (2 * #(G.cliqueFinset 3)) := by
        rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
      rw [hlhs, hrhs, hpow] at hlt
      have heq_sum : 9 * (6 * 3 ^ (Fintype.card V - 3) * #(G.cliqueFinset 3)) =
          27 * 3 ^ (Fintype.card V - 3) * (2 * #(G.cliqueFinset 3)) := by ring
      omega
    obtain ⟨c, hc⟩ := hex_c
    exact ⟨c, subG c, inferInstance, fun _ _ h ↦ h.1, fun _ _ h ↦ h.2, hc⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ ↦ 0, ⊥, inferInstance, bot_le, fun _ _ h ↦ False.elim h, ?_⟩
    rw [hne, card_empty]; simp

private def colorSub {V : Type*} (G' : SimpleGraph V) (c : V → Fin 3) (i j : Fin 3) :
    SimpleGraph V where
  Adj u v := G'.Adj u v ∧ ((c u = i ∧ c v = j) ∨ (c u = j ∧ c v = i)) ∧
    ∃ S : Finset V, G'.IsNClique 3 S ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ ⟨hadj, hcol, S, hS, hu, hv⟩ ↦
    ⟨hadj.symm, hcol.imp And.symm And.symm |>.symm, S, hS, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ G'.loopless.irrefl _ hadj⟩

private lemma colorSub_free_cycleGraph_two_mul
    {V : Type*} {G' : SimpleGraph V} {c : V → Fin 3}
    (hc : ∀ u v, G'.Adj u v → c u ≠ c v)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hfree : (cycleGraph (2 * ℓ + 1)).Free G') (i j : Fin 3) :
    (cycleGraph (2 * ℓ)).Free (colorSub G' c i j) := by
  classical
  rintro ⟨f⟩
  let m : ℕ := 2 * ℓ
  have : NeZero m := ⟨by omega⟩
  have h1m : ((1 : Fin m) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hadj : ∀ r : Fin m, (colorSub G' c i j).Adj (f r)
      (f ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := fun r ↦ by
    have hr1 : r + 1 = ⟨(r.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      ext; rw [Fin.val_add, h1m]
    rw [← hr1]
    exact f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by omega) r)
  have hcol_f : ∀ r : Fin m, c (f r) = i ∨ c (f r) = j := fun r ↦ by
    rcases (hadj r).2.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  let r₀ : Fin m := ⟨m - 1, by omega⟩
  have hr₀_succ : (⟨(r₀.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
    ext; simp [r₀, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hadj_end := hadj r₀
  rw [hr₀_succ] at hadj_end
  obtain ⟨hadj0, hcol_end, S, hScl, hr₀S, h0S⟩ := hadj_end
  have hne_0 : f r₀ ≠ f ⟨0, by omega⟩ := G'.ne_of_adj hadj0
  have hcard_er : 1 ≤ #((S.erase (f r₀)).erase (f ⟨0, by omega⟩)) := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_0.symm, h0S⟩),
      Finset.card_erase_of_mem hr₀S, hScl.card_eq]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_er
  have hw0 : w ≠ f ⟨0, by omega⟩ := ne_of_mem_erase hw
  have hw_er : w ∈ S.erase (f r₀) := mem_of_mem_erase hw
  have hwr₀ : w ≠ f r₀ := ne_of_mem_erase hw_er
  have hwS : w ∈ S := mem_of_mem_erase hw_er
  have hG_r₀w : G'.Adj (f r₀) w := hScl.isClique hr₀S hwS hwr₀.symm
  have hG_w0 : G'.Adj w (f ⟨0, by omega⟩) := hScl.isClique hwS h0S hw0
  have hcw_ne_i : c w ≠ i := by
    rcases hcol_end with ⟨hr₀, h0⟩ | ⟨hr₀, h0⟩
    · exact hr₀ ▸ (hc _ _ hG_r₀w).symm
    · exact h0 ▸ (hc _ _ hG_w0)
  have hcw_ne_j : c w ≠ j := by
    rcases hcol_end with ⟨hr₀, h0⟩ | ⟨hr₀, h0⟩
    · exact h0 ▸ (hc _ _ hG_w0)
    · exact hr₀ ▸ (hc _ _ hG_r₀w).symm
  have hfw : ∀ r : Fin m, f r ≠ w := fun r hEq ↦ by
    rcases hcol_f r with h | h
    · exact hcw_ne_i (hEq ▸ h)
    · exact hcw_ne_j (hEq ▸ h)
  obtain ⟨g, hg_inj, hg_adj⟩ := @cycle_succ_extend V G'.Adj m (by omega) f f.injective
    (fun r ↦ (hadj r).1) w hfw hG_r₀w hG_w0
  have hg_succ : ∀ r : Fin (2 * ℓ + 1), G'.Adj (g r) (g (r + 1)) := fun r ↦ by
    have h1s : ((1 : Fin (2 * ℓ + 1)) : ℕ) = 1 :=
      by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ + 1)]
    have hr1 : r + 1 = ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ := by
      ext; rw [Fin.val_add, h1s]
    simpa only [hr1] using hg_adj r
  exact hfree (isContained_cycleGraph_of_succ g hg_inj hg_succ)

private lemma card_triEdges_le_of_free_cycleGraph_odd
    {V : Type*} [Fintype V] [DecidableEq V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {c : V → Fin 3} (hc : ∀ u v, G'.Adj u v → c u ≠ c v)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hfree : (cycleGraph (2 * ℓ + 1)).Free G') :
    (#(G'.edgeFinset.filter fun e ↦ ∃ S ∈ G'.cliqueFinset 3, ∀ x ∈ e, x ∈ S) : ℝ) ≤
      54 * (ℓ : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
  classical
  let E₀ := G'.edgeFinset.filter fun e ↦ ∃ S ∈ G'.cliqueFinset 3, ∀ x ∈ e, x ∈ S
  have hsub : E₀ ⊆
      (colorSub G' c 0 1).edgeFinset ∪ (colorSub G' c 1 2).edgeFinset ∪
        (colorSub G' c 2 0).edgeFinset := fun e he ↦ by
    obtain ⟨heG, S, hS, heS⟩ := mem_filter.mp he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : G'.Adj u v := mem_edgeFinset.mp heG
      have hne := hc u v hadj
      have hScl := mem_cliqueFinset_iff.mp hS
      have huS : u ∈ S := heS u (Sym2.mem_mk_left u v)
      have hvS : v ∈ S := heS v (Sym2.mem_mk_right u v)
      simp only [mem_union, mem_edgeFinset, mem_edgeSet]
      match hcu : c u, hcv : c v with
      | 0, 0 | 1, 1 | 2, 2 => exfalso; exact hne (hcu.trans hcv.symm)
      | 0, 1 => exact Or.inl (Or.inl ⟨hadj, Or.inl ⟨hcu, hcv⟩, S, hScl, huS, hvS⟩)
      | 0, 2 => exact Or.inr ⟨hadj, Or.inr ⟨hcu, hcv⟩, S, hScl, huS, hvS⟩
      | 1, 0 => exact Or.inl (Or.inl ⟨hadj, Or.inr ⟨hcu, hcv⟩, S, hScl, huS, hvS⟩)
      | 1, 2 => exact Or.inl (Or.inr ⟨hadj, Or.inl ⟨hcu, hcv⟩, S, hScl, huS, hvS⟩)
      | 2, 0 => exact Or.inr ⟨hadj, Or.inl ⟨hcu, hcv⟩, S, hScl, huS, hvS⟩
      | 2, 1 => exact Or.inl (Or.inr ⟨hadj, Or.inr ⟨hcu, hcv⟩, S, hScl, huS, hvS⟩)
  have h01 := card_edgeFinset_le_of_free_cycleGraph_two_mul hℓ
    (colorSub_free_cycleGraph_two_mul hc hℓ hfree 0 1)
  have h12 := card_edgeFinset_le_of_free_cycleGraph_two_mul hℓ
    (colorSub_free_cycleGraph_two_mul hc hℓ hfree 1 2)
  have h20 := card_edgeFinset_le_of_free_cycleGraph_two_mul hℓ
    (colorSub_free_cycleGraph_two_mul hc hℓ hfree 2 0)
  have hcard_le : #E₀ ≤
      #(colorSub G' c 0 1).edgeFinset + #(colorSub G' c 1 2).edgeFinset +
        #(colorSub G' c 2 0).edgeFinset :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hcard_real : (#E₀ : ℝ) ≤
      (#(colorSub G' c 0 1).edgeFinset : ℝ) + (#(colorSub G' c 1 2).edgeFinset : ℝ) +
        (#(colorSub G' c 2 0).edgeFinset : ℝ) := by
    exact_mod_cast hcard_le
  linarith

private lemma cycle_succ_of_dense_triangles
    {V : Type*} [Fintype V] [DecidableEq V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (T : Finset (Finset V)) (hT_sub : T ⊆ G'.cliqueFinset 3) (hT_ne : T.Nonempty)
    (E_T : Finset (Sym2 V))
    (hTE : ∀ S ∈ T, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ E_T)
    (hdense : ∀ e ∈ E_T, 2 * ℓ - 1 ≤ #(T.filter fun S ↦ ∀ x ∈ e, x ∈ S)) :
    ∀ (m : ℕ) (hm : 3 ≤ m), m ≤ 2 * ℓ + 1 →
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i : Fin m, s(f i, f ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) ∈ E_T := by
  intro m hm3 hm_le
  induction m, hm3 using Nat.le_induction with
  | base =>
    obtain ⟨S₀, hS₀⟩ := hT_ne
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
      card_eq_three.mp (mem_cliqueFinset_iff.mp (hT_sub hS₀)).card_eq
    let f : Fin 3 → V := ![x, y, z]
    refine ⟨f, ?_, ?_⟩
    · intro i j hEq
      fin_cases i <;> fin_cases j <;> simp_all [f]
    · intro i
      fin_cases i
      · simpa [f] using hTE _ hS₀ x (by simp) y (by simp) hxy
      · simpa [f] using hTE _ hS₀ y (by simp) z (by simp) hyz
      · simpa [f] using hTE _ hS₀ z (by simp) x (by simp) hxz.symm
  | succ m hm3 ih =>
    obtain ⟨f, hf_inj, hf_adj⟩ := ih (by omega)
    let a : V := f ⟨m - 1, by omega⟩
    let b : V := f ⟨0, by omega⟩
    have ha_succ : (⟨((m - 1) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
      ext; simp [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hab_ne : a ≠ b := hf_inj.ne (by simp [Fin.ext_iff]; omega)
    have hab_E : s(a, b) ∈ E_T := by
      simpa only [a, b, ha_succ] using hf_adj ⟨m - 1, by omega⟩
    let T_e := T.filter fun S ↦ ∀ x ∈ s(a, b), x ∈ S
    have hT_e_card : 2 * ℓ - 1 ≤ #T_e := hdense s(a, b) hab_E
    let W := Finset.univ.filter fun w : V ↦ w ≠ a ∧ w ≠ b ∧ ∃ S ∈ T_e, w ∈ S
    have hex_w : ∀ S ∈ T_e, ∃ w : V, w ∈ W ∧ S = {a, b, w} := fun S hS ↦ by
      obtain ⟨hST, habS⟩ := mem_filter.mp hS
      have haS : a ∈ S := habS a (Sym2.mem_mk_left a b)
      have hbS : b ∈ S := habS b (Sym2.mem_mk_right a b)
      have hcard1 : #((S.erase a).erase b) = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab_ne.symm, hbS⟩), card_erase_of_mem haS,
          (mem_cliqueFinset_iff.mp (hT_sub hST)).card_eq]
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp hcard1
      have hw_mem : w ∈ (S.erase a).erase b := hw_eq.symm ▸ mem_singleton_self w
      have hwb : w ≠ b := ne_of_mem_erase hw_mem
      have hwa : w ≠ a := ne_of_mem_erase (mem_of_mem_erase hw_mem)
      have hwS : w ∈ S := mem_of_mem_erase (mem_of_mem_erase hw_mem)
      refine ⟨w, mem_filter.mpr ⟨mem_univ _, hwa, hwb, S, hS, hwS⟩, ?_⟩
      ext u
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hu
        by_cases hua : u = a
        · exact Or.inl hua
        · by_cases hub : u = b
          · exact Or.inr (Or.inl hub)
          · have hu_er : u ∈ (S.erase a).erase b :=
              mem_erase.mpr ⟨hub, mem_erase.mpr ⟨hua, hu⟩⟩
            rw [hw_eq, mem_singleton] at hu_er
            exact Or.inr (Or.inr hu_er)
      · rintro (rfl | rfl | rfl) <;> assumption
    have hT_e_le_W : #T_e ≤ #W := by
      let φ : Finset V → V := fun S ↦ if hS : S ∈ T_e then (hex_w S hS).choose else a
      refine card_le_card_of_injOn φ (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_)
      · have hS' : S ∈ T_e := mem_coe.mp hS
        simp only [φ, hS', ↓reduceDIte]
        exact (hex_w S hS').choose_spec.1
      · have hS₁' : S₁ ∈ T_e := mem_coe.mp hS₁
        have hS₂' : S₂ ∈ T_e := mem_coe.mp hS₂
        have hEq' : (hex_w S₁ hS₁').choose = (hex_w S₂ hS₂').choose := by
          simpa only [φ, hS₁', hS₂', ↓reduceDIte] using hEq
        exact ((hex_w S₁ hS₁').choose_spec.2).trans
          (hEq' ▸ ((hex_w S₂ hS₂').choose_spec.2).symm)
    have hW_sdiff_ne : (W \ Finset.univ.image f).Nonempty := by
      have hinter_sub : W ∩ Finset.univ.image f ⊆
          ((Finset.univ.erase (⟨0, by omega⟩ : Fin m)).erase ⟨m - 1, by omega⟩).image f := by
        intro v hv
        obtain ⟨hvW, hvim⟩ := mem_inter.mp hv
        obtain ⟨_, hva, hvb, _⟩ := mem_filter.mp hvW
        obtain ⟨i, _, rfl⟩ := mem_image.mp hvim
        refine mem_image.mpr ⟨i, mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_univ i⟩⟩, rfl⟩
        · intro hi; exact hva (congrArg f hi)
        · intro hi; exact hvb (congrArg f hi)
      have hinter_le : #(W ∩ Finset.univ.image f) ≤ m - 2 := by
        have hne_idx : (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hcard_er :
            #((Finset.univ.erase (⟨0, by omega⟩ : Fin m)).erase ⟨m - 1, by omega⟩) =
              m - 1 - 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne_idx, mem_univ _⟩),
            card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        exact (card_le_card hinter_sub).trans (card_image_le.trans (by omega))
      have hcard_lt : #(W ∩ Finset.univ.image f) < #W := by
        have hm_sub : m - 2 < 2 * ℓ - 1 := by omega
        exact hinter_le.trans_lt (hm_sub.trans_le (hT_e_card.trans hT_e_le_W))
      exact Finset.card_pos.mp (by
        have hadd := card_sdiff_add_card_inter W (Finset.univ.image f)
        omega)
    obtain ⟨w, hw⟩ := hW_sdiff_ne
    obtain ⟨hwW, hw_not_im⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨_, hwa, hwb, S, hSTe, hwS⟩ := mem_filter.mp hwW
    obtain ⟨hST, habS⟩ := mem_filter.mp hSTe
    have haS : a ∈ S := habS a (Sym2.mem_mk_left a b)
    have hbS : b ∈ S := habS b (Sym2.mem_mk_right a b)
    have hfw : ∀ i : Fin m, f i ≠ w := fun i hi ↦
      hw_not_im (mem_image.mpr ⟨i, mem_univ i, hi⟩)
    exact @cycle_succ_extend V (fun u v ↦ s(u, v) ∈ E_T) m (by omega) f hf_inj hf_adj w hfw
      (hTE S hST a haS w hwS hwa.symm) (hTE S hST w hwS b hbS hwb)

private lemma card_le_two_mul_sub_two_mul_card_of_free_cycleGraph_odd
    {V : Type*} [Fintype V] [DecidableEq V] (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hfree : (cycleGraph (2 * ℓ + 1)).Free G')
    (E : Finset (Sym2 V)) (hE_sub : E ⊆ G'.edgeFinset)
    (T : Finset (Finset V)) (hT_sub : T ⊆ G'.cliqueFinset 3)
    (hTE : ∀ S ∈ T, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ E) :
    #T ≤ (2 * ℓ - 2) * #E := by
  induction hcard : #T using Nat.strong_induction_on generalizing T E with
  | ind k ih =>
    by_cases hT_ne : T.Nonempty
    · let E_T : Finset (Sym2 V) := E.filter fun e ↦ ∃ S ∈ T, ∀ x ∈ e, x ∈ S
      have hTE_T : ∀ S ∈ T, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ E_T :=
        fun S hS u hu v hv huv ↦ mem_filter.mpr
          ⟨hTE S hS u hu v hv huv, S, hS, fun x hx ↦ by
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
      by_cases hsparse : ∃ e ∈ E_T, #(T.filter fun S ↦ ∀ x ∈ e, x ∈ S) ≤ 2 * ℓ - 2
      · obtain ⟨e, he_ET, he_deg⟩ := hsparse
        obtain ⟨heE, S₀, hS₀T, hS₀e⟩ := mem_filter.mp he_ET
        let T₁ := T.filter fun S ↦ ∀ x ∈ e, x ∈ S
        let T' := T.filter fun S ↦ ¬ (∀ x ∈ e, x ∈ S)
        have hS₀_in_T₁ : S₀ ∈ T₁ := mem_filter.mpr ⟨hS₀T, hS₀e⟩
        have hT₁_pos : 1 ≤ #T₁ := card_pos.mpr ⟨S₀, hS₀_in_T₁⟩
        have hT_split : #T₁ + #T' = #T := Finset.card_filter_add_card_filter_not _
        have hT'_lt : #T' < k := by omega
        have hT'_sub : T' ⊆ G'.cliqueFinset 3 := (filter_subset _ _).trans hT_sub
        have hT'E' : ∀ S ∈ T', ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ E.erase e :=
          fun S hS u hu v hv huv ↦ by
            obtain ⟨hST, hne_e⟩ := mem_filter.mp hS
            refine mem_erase.mpr ⟨fun heq ↦ hne_e fun x hx ↦ ?_, hTE S hST u hu v hv huv⟩
            rw [← heq] at hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
        have hIH := ih #T' hT'_lt (E.erase e) ((erase_subset _ _).trans hE_sub) T' hT'_sub
          hT'E' rfl
        have hE_card : #(E.erase e) + 1 = #E := card_erase_add_one heE
        calc k = #T' + #T₁ := by omega
          _ ≤ (2 * ℓ - 2) * #(E.erase e) + (2 * ℓ - 2) := Nat.add_le_add hIH he_deg
          _ = (2 * ℓ - 2) * (#(E.erase e) + 1) := by ring
          _ = (2 * ℓ - 2) * #E := by rw [hE_card]
      · exfalso
        push Not at hsparse
        have hdense : ∀ e ∈ E_T, 2 * ℓ - 1 ≤ #(T.filter fun S ↦ ∀ x ∈ e, x ∈ S) :=
          fun e he ↦ by have := hsparse e he; omega
        obtain ⟨f, hf_inj, hf_adj⟩ :=
          cycle_succ_of_dense_triangles G' hℓ T hT_sub hT_ne E_T hTE_T hdense
            (2 * ℓ + 1) (by omega) le_rfl
        have h1s : ((1 : Fin (2 * ℓ + 1)) : ℕ) = 1 :=
          by simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * ℓ + 1)]
        have hf_G' : ∀ i : Fin (2 * ℓ + 1), G'.Adj (f i) (f (i + 1)) := fun i ↦ by
          have hi1 : i + 1 = ⟨(i.val + 1) % (2 * ℓ + 1), Nat.mod_lt _ (by omega)⟩ := by
            ext; rw [Fin.val_add, h1s]
          rw [hi1]
          exact mem_edgeFinset.mp (hE_sub (mem_filter.mp (hf_adj i)).1)
        exact hfree (isContained_cycleGraph_of_succ f hf_inj hf_G')
    · rw [not_nonempty_iff_eq_empty] at hT_ne
      rw [← hcard, hT_ne, card_empty]
      exact Nat.zero_le _

/-- **Győri–Li odd-cycle triangle bound**: for every `ℓ ≥ 1`, every finite `C_{2ℓ+1}`-free simple
graph `G` on `V` has at most `486 * ℓ ^ 2 * |V| ^ (1 + 1 / ℓ)` triangles. -/
theorem card_cliqueFinset_three_le_of_free_cycleGraph_odd
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : (cycleGraph (2 * ℓ + 1)).Free G) :
    (#(G.cliqueFinset 3) : ℝ) ≤ 486 * (ℓ : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
  classical
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · have hcf : G.CliqueFree 3 := by
      rw [cliqueFree_iff_free_top_fin]
      change (⊤ : SimpleGraph (Fin 3)).Free G
      rw [← cycleGraph_three_eq_top]
      exact hfree
    have hempty : G.cliqueFinset 3 = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro S hS
      exact hcf S (mem_cliqueFinset_iff.mp hS)
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨c, G', hdec', hG'_le, hG'_col, havg⟩ := exists_tripartite_sub_card_cliqueFinset G
    have hG'_free : (cycleGraph (2 * ℓ + 1)).Free G' :=
      fun h ↦ hfree (h.trans (IsContained.of_le hG'_le))
    let E₀ : Finset (Sym2 V) :=
      G'.edgeFinset.filter fun e ↦ ∃ S ∈ G'.cliqueFinset 3, ∀ x ∈ e, x ∈ S
    have hE₀_sub : E₀ ⊆ G'.edgeFinset := filter_subset _ _
    have hTE₀ : ∀ S ∈ G'.cliqueFinset 3, ∀ u ∈ S, ∀ v ∈ S, u ≠ v → s(u, v) ∈ E₀ :=
      fun S hS u hu v hv huv ↦ mem_filter.mpr
        ⟨mem_edgeFinset.mpr ((mem_cliqueFinset_iff.mp hS).isClique hu hv huv),
         S, hS, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
    have hpeel : #(G'.cliqueFinset 3) ≤ (2 * ℓ - 2) * #E₀ :=
      card_le_two_mul_sub_two_mul_card_of_free_cycleGraph_odd G' hℓ2 hG'_free E₀ hE₀_sub
        (G'.cliqueFinset 3) Subset.rfl hTE₀
    have hE₀_bound : (#E₀ : ℝ) ≤ 54 * (ℓ : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) :=
      card_triEdges_le_of_free_cycleGraph_odd G' hG'_col hℓ2 hG'_free
    have hnat_comb : 2 * #(G.cliqueFinset 3) ≤ 9 * ((2 * ℓ - 2) * #E₀) :=
      havg.trans (Nat.mul_le_mul_left 9 hpeel)
    have hreal_comb : 2 * (#(G.cliqueFinset 3) : ℝ) ≤ 9 * (2 * (ℓ : ℝ)) * (#E₀ : ℝ) := by
      have hle_two_ell : 2 * ℓ - 2 ≤ 2 * ℓ := Nat.sub_le _ _
      have h1 : 2 * #(G.cliqueFinset 3) ≤ 9 * (2 * ℓ) * #E₀ := by
        calc 2 * #(G.cliqueFinset 3)
            ≤ 9 * ((2 * ℓ - 2) * #E₀) := hnat_comb
          _ ≤ 9 * ((2 * ℓ) * #E₀) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ hle_two_ell)
          _ = 9 * (2 * ℓ) * #E₀ := by ring
      exact_mod_cast h1
    calc (#(G.cliqueFinset 3) : ℝ)
        ≤ (9 / 2 : ℝ) * (2 * (ℓ : ℝ)) * (#E₀ : ℝ) := by linarith
      _ ≤ (9 / 2 : ℝ) * (2 * (ℓ : ℝ)) *
            (54 * (ℓ : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ))) := by gcongr
      _ = 486 * (ℓ : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by ring

/-- **Győri–Li asymptotic odd-cycle triangle bound (`O`-form)**: for every `ℓ ≥ 1`,
`ex(n, K_3, C_{2ℓ+1}) = O(n ^ (1 + 1 / ℓ))`. -/
theorem isBigO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n
      (⊤ : SimpleGraph (Fin 3)) (cycleGraph (2 * ℓ + 1)) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
  classical
  have hcyc_ne_bot : cycleGraph (2 * ℓ + 1) ≠ ⊥ := by
    intro hbot
    have hadj : (cycleGraph (2 * ℓ + 1)).Adj 0 1 := by
      simpa using TauCeti.cycleGraph_adj_add_one (m := 2 * ℓ + 1) (by omega) 0
    rw [hbot] at hadj
    exact hadj
  refine Asymptotics.IsBigO.of_bound (486 * (ℓ : ℝ) ^ 2) (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨G, hG_free, hG_count⟩ :=
    exists_free_copyCount_eq_generalizedExtremalNumber (n := n)
      (H := (⊤ : SimpleGraph (Fin 3))) ⟨⊥, free_bot hcyc_ne_bot⟩
  rw [copyCount_top_eq_card_cliqueFinset] at hG_count
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← hG_count]
  simpa only [Fintype.card_fin] using card_cliqueFinset_three_le_of_free_cycleGraph_odd hℓ G hG_free

/-- **Győri–Li asymptotic odd-cycle triangle bound (`o`-form)**: for every `ℓ ≥ 1`,
`ex(n, K_3, C_{2ℓ+1}) = o(n ^ 2)`. -/
theorem isLittleO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n
      (⊤ : SimpleGraph (Fin 3)) (cycleGraph (2 * ℓ + 1)) : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · have hzero : ∀ n : ℕ, (generalizedExtremalNumber n
        (⊤ : SimpleGraph (Fin 3)) (cycleGraph (2 * 1 + 1)) : ℝ) = 0 := by
      intro n
      have h0 : generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 3)) (cycleGraph 3) = 0 := by
        rw [← Nat.le_zero, generalizedExtremalNumber_le_iff]
        intro G hG
        rw [cycleGraph_three_eq_top] at hG
        rw [Nat.le_zero, copyCount_eq_zero]
        exact hG
      simp [h0]
    simp_rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  · have hy : 0 < 1 - 1 / (ℓ : ℝ) := by
      have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ2
      have hinv : 1 / (ℓ : ℝ) < 1 := (div_lt_one (by positivity)).mpr hℓ_gt
      linarith
    have hpow_o : (fun n : ℕ ↦ (n : ℝ) ^ (1 + 1 / (ℓ : ℝ))) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
      have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - 1 / (ℓ : ℝ)))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards
        [htend.eventually (Metric.ball_mem_nhds 0 hc), eventually_ge_atTop 1] with n hn h1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      simp only [Real.dist_eq, sub_zero] at hn
      have hn' : (n : ℝ) ^ (-(1 - 1 / (ℓ : ℝ))) < c :=
        (abs_lt.mp hn).2
      calc (n : ℝ) ^ (1 + 1 / (ℓ : ℝ))
          = (n : ℝ) ^ (-(1 - 1 / (ℓ : ℝ))) * (n : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
            congr 1; push_cast; ring
        _ ≤ c * (n : ℝ) ^ 2 := by gcongr
    exact (isBigO_generalizedExtremalNumber_top_fin_three_cycleGraph_odd hℓ).trans_isLittleO hpow_o

end GyoriLi

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Positive witness: `C_5` (`cycleGraph 5`) is nontrivial (`≠ ⊥`), `C_3`-free, and has
`copyCount K_3 = 0`. -/
private theorem cycleGraph_five_copyCount_top_fin_three_witness :
    cycleGraph 5 ≠ ⊥ ∧ (cycleGraph 3).Free (cycleGraph 5) ∧
      (cycleGraph 5).copyCount (⊤ : SimpleGraph (Fin 3)) = 0 := by
  have hadj : (cycleGraph 5).Adj 0 1 := TauCeti.cycleGraph_adj_add_one (by omega) 0
  have hne : cycleGraph 5 ≠ ⊥ := fun hbot ↦ by rw [hbot] at hadj; exact hadj
  have hfree : (cycleGraph 3).Free (cycleGraph 5) := by
    rw [cycleGraph_three_eq_top]
    rintro ⟨f⟩
    have h01 : (cycleGraph 5).Adj (f 0) (f 1) := f.toHom.map_adj (by decide)
    have h12 : (cycleGraph 5).Adj (f 1) (f 2) := f.toHom.map_adj (by decide)
    have h02 : (cycleGraph 5).Adj (f 0) (f 2) := f.toHom.map_adj (by decide)
    have hnot : ∀ a b c : Fin 5,
        (cycleGraph 5).Adj a b → (cycleGraph 5).Adj b c → (cycleGraph 5).Adj a c → False := by
      decide
    exact hnot (f 0) (f 1) (f 2) h01 h12 h02
  refine ⟨hne, hfree, ?_⟩
  rw [copyCount_eq_zero, ← cycleGraph_three_eq_top]
  exact hfree

/-- Positive book-free witness: the Turán graph `T(6, 3)` (`K_{2,2,2}`) is `B_3`-free and
contains `8` triangles (`copyCount K_3 = 8`). -/
private theorem turanGraph_six_three_bookGraph_witness :
    (bookGraph 3).Free (turanGraph 6 3) ∧
      (turanGraph 6 3).copyCount (⊤ : SimpleGraph (Fin 3)) = 8 := by
  have hfree : (bookGraph 3).Free (turanGraph 6 3) := by
    rw [free_bookGraph_iff (by omega : 1 ≤ 3)]
    decide
  have htri : (turanGraph 6 3).copyCount (⊤ : SimpleGraph (Fin 3)) = 8 := by
    rw [copyCount_top_eq_card_cliqueFinset]
    decide
  exact ⟨hfree, htri⟩

/-- Positive odd-cycle-free witness: `K_4` is `C_5`-free (`4 < 5`) and has `4` triangles,
satisfying the Győri–Li bound for `ℓ = 2`. -/
private theorem completeGraph_fin_four_cycleGraph_five_witness :
    (cycleGraph 5).Free (⊤ : SimpleGraph (Fin 4)) ∧
      (⊤ : SimpleGraph (Fin 4)).copyCount (⊤ : SimpleGraph (Fin 3)) = 4 := by
  have hfree : (cycleGraph 5).Free (⊤ : SimpleGraph (Fin 4)) := by
    rintro ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp at hle
  have htri : (⊤ : SimpleGraph (Fin 4)).copyCount (⊤ : SimpleGraph (Fin 3)) = 4 := by
    rw [copyCount_top_eq_card_cliqueFinset]
    decide
  exact ⟨hfree, htri⟩

end Witnesses

end SimpleGraph
