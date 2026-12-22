/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Large Colorable Subgraphs and Monochromatic Edge Deletion

This module develops monochromatic edge deletion along vertex labelings and the extremal existence
and sharpness theory of dense `r`-colorable spanning subgraphs on finite simple graphs, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Monochromatic edge deletion (`PaperLib.SimpleGraph.monochromaticDelete`)**:
   `monochromaticDelete G c = G ⊓ (⊤ : SimpleGraph α).comap c` deletes edges of `G` whose
   endpoints share a color under `c`, equipping the subgraph with the canonical proper coloring
   `PaperLib.SimpleGraph.coloringMonochromaticDelete` and characterizing fixed points
   `monochromaticDelete G c = G` as proper colorings.
2. **Exact double-counting over `r`-color assignments**: summing
   `(monochromaticDelete G c).edgeSet.ncard` over `c : V → Fin r` equals
   `r ^ (Fintype.card V - 2) * (r * (r - 1)) * G.edgeSet.ncard` in `ℕ` and
   `(1 - 1 / (r : ℝ)) * (r : ℝ) ^ Fintype.card V * (G.edgeSet.ncard : ℝ)` in `ℝ` for `1 ≤ r`.
3. **Erdős–Edwards-type `r`-colorable subgraph bound**: every `G : SimpleGraph V` on `[Finite V]`
   and `r ≥ 1` admits `G' ≤ G` with `G'.Colorable r` and
   `(1 - 1 / (r : ℝ)) * (G.edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ)` (alongside `edgeFinset`,
   `ℕ`, and `r = 2` bipartite cut specializations).
4. **Turán upper bounds and asymptotic sharpness**: realization of `SimpleGraph.turanGraph n r` via
   `monochromaticDelete`, upper bounds `G.edgeSet.ncard ≤ turanNumber (Nat.card V) r` and
   `2 * r * G.edgeSet.ncard ≤ (r - 1) * (Nat.card V) ^ 2`, and asymptotic sharpness on `Fin n`.

## Main definitions

- `PaperLib.SimpleGraph.monochromaticDelete`: spanning subgraph retaining edges with distinct
  endpoint labels.
- `PaperLib.SimpleGraph.coloringMonochromaticDelete`: canonical proper `α`-coloring of
  `monochromaticDelete G c`.

## Main results

- `PaperLib.SimpleGraph.monochromaticDelete_eq_self_iff`,
  `PaperLib.SimpleGraph.monochromaticDelete_eq_self_of_coloring`: fixed-point characterization for
  proper colorings.
- `PaperLib.SimpleGraph.sum_ncard_edgeSet_monochromaticDelete`,
  `PaperLib.SimpleGraph.sum_real_ncard_edgeSet_monochromaticDelete`: exact double-counting
  identities over `c : V → Fin r`.
- `PaperLib.SimpleGraph.exists_monochromaticDelete_ncard_edgeSet_ge`,
  `PaperLib.SimpleGraph.exists_colorable_le_and_ncard_edgeSet_ge`,
  `PaperLib.SimpleGraph.exists_colorable_le_and_card_edgeFinset_ge`,
  `PaperLib.SimpleGraph.exists_colorable_le_and_mul_ncard_edgeSet_ge`,
  `PaperLib.SimpleGraph.exists_colorable_two_le_and_ncard_edgeSet_ge`: Erdős-type dense
  `r`-colorable subgraph lower bounds.
- `PaperLib.SimpleGraph.turanGraph_eq_monochromaticDelete_top`,
  `PaperLib.SimpleGraph.colorable_turanGraph`,
  `PaperLib.SimpleGraph.Colorable.card_edgeFinset_le_turanNumber`,
  `PaperLib.SimpleGraph.Colorable.ncard_edgeSet_le_turanNumber`,
  `PaperLib.SimpleGraph.Colorable.two_mul_mul_ncard_edgeSet_le`,
  `PaperLib.SimpleGraph.Colorable.ncard_edgeSet_le_real`,
  `PaperLib.SimpleGraph.not_forall_exists_colorable_ncard_edgeSet_ge_of_pos`: Turán upper bounds
  and asymptotic sharpness on complete graphs.

## References

- P. Erdős, *On some extremal problems in graph theory*, Israel Journal of Mathematics **3**
  (1965), 113–116, `doi:10.1007/bf02760037`.
- C. S. Edwards, *Some Extremal Properties of Bipartite Subgraphs*, Canadian Journal of
  Mathematics **25** (1973), no. 3, 475–485, `doi:10.4153/cjm-1973-048-x`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, `doi:10.1007/978-1-4612-0619-4`.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, 3rd ed., John Wiley & Sons, Hoboken, NJ,
  2008, `doi:10.1002/9780470277331`.
- S. Jukna, *Extremal Combinatorics*, Texts in Theoretical Computer Science, Springer-Verlag,
  Berlin, 2011, `doi:10.1007/978-3-642-17364-6`.
* Noga Alon, Michael Krivelevich, Wojciech Samotij, *Largest subgraph from a hereditary property
  in a random graph*, arXiv:2210.12754 (2022) (source licensed under CC BY 4.0).

## Tags

simple graph, monochromatic edge deletion, vertex coloring, colorable subgraph, Turán bound
-/

public section

open scoped Finset

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Monochromatic Edge Deletion and Canonical Colorings -/

/-- The **monochromatic edge deletion** of a simple graph `G` along a vertex map `c : V → α`,
retaining precisely those edges of `G` whose endpoints receive distinct labels under `c`. -/
@[expose] def monochromaticDelete {V α : Type*} (G : SimpleGraph V) (c : V → α) : SimpleGraph V :=
  G ⊓ (⊤ : SimpleGraph α).comap c

/-- Definitional unfolding of `PaperLib.SimpleGraph.monochromaticDelete`. -/
theorem monochromaticDelete_def {V α : Type*} (G : SimpleGraph V) (c : V → α) :
    monochromaticDelete G c = G ⊓ (⊤ : SimpleGraph α).comap c := rfl

/-- Adjacency characterization for `PaperLib.SimpleGraph.monochromaticDelete`. -/
@[simp, grind =]
theorem monochromaticDelete_adj {V α : Type*} (G : SimpleGraph V) (c : V → α) (u v : V) :
    (monochromaticDelete G c).Adj u v ↔ G.Adj u v ∧ c u ≠ c v := by
  simp [monochromaticDelete]

/-- Computable decidability of adjacency in `monochromaticDelete G c`. -/
instance instDecidableRelMonochromaticDeleteAdj {V α : Type*} (G : SimpleGraph V)
    (c : V → α) [DecidableRel G.Adj] [DecidableEq α] :
    DecidableRel (monochromaticDelete G c).Adj :=
  inferInstanceAs (DecidableRel (G ⊓ (⊤ : SimpleGraph α).comap c).Adj)

/-- Monochromatic edge deletion yields a spanning subgraph of `G`. -/
theorem monochromaticDelete_le {V α : Type*} (G : SimpleGraph V) (c : V → α) :
    monochromaticDelete G c ≤ G :=
  inf_le_left

/-- Monochromatic edge deletion is monotone in the underlying graph. -/
@[gcongr]
theorem monochromaticDelete_mono {V α : Type*} {G H : SimpleGraph V} (h : G ≤ H) (c : V → α) :
    monochromaticDelete G c ≤ monochromaticDelete H c :=
  inf_le_inf_right _ h

/-- Monochromatic edge deletion on the edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem monochromaticDelete_bot {V α : Type*} (c : V → α) :
    monochromaticDelete (⊥ : SimpleGraph V) c = ⊥ :=
  bot_inf_eq _

/-- Deleting monochromatic edges along a subsingleton-valued map removes every edge. -/
theorem monochromaticDelete_of_subsingleton {V α : Type*} [Subsingleton α] (G : SimpleGraph V)
    (c : V → α) : monochromaticDelete G c = ⊥ := by
  ext u v
  simp [Subsingleton.elim (c u) (c v)]

/-- Deleting monochromatic edges along a constant map yields the edgeless graph `⊥`. -/
@[simp]
theorem monochromaticDelete_const {V α : Type*} (G : SimpleGraph V) (a : α) :
    monochromaticDelete G (Function.const V a) = ⊥ := by
  ext u v
  simp

/-- Post-composing a vertex labeling with an injective map leaves `monochromaticDelete`
unchanged. -/
theorem monochromaticDelete_comp_injective {V α β : Type*} (G : SimpleGraph V) (c : V → α)
    {f : α → β} (hf : Function.Injective f) :
    monochromaticDelete G (f ∘ c) = monochromaticDelete G c := by
  ext u v
  simp [hf.ne_iff]

/-- Edge-set characterization of `monochromaticDelete G c`: an edge `e ∈ G.edgeSet` survives iff
its image `e.map c` in `Sym2 α` is non-diagonal. -/
theorem edgeSet_monochromaticDelete {V α : Type*} (G : SimpleGraph V) (c : V → α) :
    (monochromaticDelete G c).edgeSet = {e ∈ G.edgeSet | ¬ (e.map c).IsDiag} := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [monochromaticDelete_adj]

/-- Finite edge-set characterization of `monochromaticDelete G c` via `Finset.filter`. -/
theorem edgeFinset_monochromaticDelete {V α : Type*} (G : SimpleGraph V) (c : V → α)
    [Fintype G.edgeSet] [DecidableEq α] [Fintype (monochromaticDelete G c).edgeSet] :
    (monochromaticDelete G c).edgeFinset =
      G.edgeFinset.filter (fun e ↦ ¬ (e.map c).IsDiag) := by
  ext e
  simp [mem_edgeFinset, edgeSet_monochromaticDelete]

/-- The vertex map `c : V → α` defines a canonical proper `α`-coloring of
`monochromaticDelete G c`. -/
@[expose] def coloringMonochromaticDelete {V α : Type*} (G : SimpleGraph V) (c : V → α) :
    (monochromaticDelete G c).Coloring α :=
  Coloring.mk c fun h ↦ ((monochromaticDelete_adj G c _ _).mp h).2

/-- Pointwise evaluation of `PaperLib.SimpleGraph.coloringMonochromaticDelete`. -/
@[simp]
theorem coloringMonochromaticDelete_apply {V α : Type*} (G : SimpleGraph V) (c : V → α) (v : V) :
    coloringMonochromaticDelete G c v = c v := rfl

/-- Coercion to functions of `PaperLib.SimpleGraph.coloringMonochromaticDelete`. -/
@[simp]
theorem coe_coloringMonochromaticDelete {V α : Type*} (G : SimpleGraph V) (c : V → α) :
    ⇑(coloringMonochromaticDelete G c) = c := rfl

/-- For any map `c : V → Fin r`, the spanning subgraph `monochromaticDelete G c` is
`r`-colorable. -/
theorem colorable_monochromaticDelete {V : Type*} (G : SimpleGraph V) {r : ℕ} (c : V → Fin r) :
    (monochromaticDelete G c).Colorable r :=
  ⟨coloringMonochromaticDelete G c⟩

/-- Characterization of fixed points of `monochromaticDelete`: no edges are deleted iff `c`
assigns distinct colors to adjacent vertices of `G`. -/
theorem monochromaticDelete_eq_self_iff {V α : Type*} {G : SimpleGraph V} {c : V → α} :
    monochromaticDelete G c = G ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  constructor
  · intro h u v huv
    rw [← h, monochromaticDelete_adj] at huv
    exact huv.2
  · intro h
    ext u v
    exact ⟨fun huv ↦ ((monochromaticDelete_adj G c u v).mp huv).1,
      fun huv ↦ (monochromaticDelete_adj G c u v).mpr ⟨huv, h huv⟩⟩

/-- Every proper coloring `C : G.Coloring α` fixes `G` under `monochromaticDelete`. -/
@[simp]
theorem monochromaticDelete_eq_self_of_coloring {V α : Type*} {G : SimpleGraph V}
    (C : G.Coloring α) : monochromaticDelete G C = G :=
  monochromaticDelete_eq_self_iff.mpr fun _ _ huv ↦ C.valid huv

/-! ### 2. Exact Double-Counting Over `r`-Color Assignments -/

/-- Number of maps `c : V → Fin r` assigning distinct values to two distinct vertices `u ≠ v`. -/
private lemma card_filter_ne_apply_eq {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) (r : ℕ) :
    #(Finset.univ.filter (fun c : V → Fin r ↦ c u ≠ c v)) =
      r ^ (Fintype.card V - 2) * (r * (r - 1)) := by
  let S : Finset V := ({u, v} : Finset V)ᶜ
  let e : (V → Fin r) ≃ (Fin r × Fin r) × (S → Fin r) :=
    { toFun := fun c ↦ ((c u, c v), fun x ↦ c x.val)
      invFun := fun p x ↦
        if hxu : x = u then p.1.1 else if hxv : x = v then p.1.2 else
          p.2 ⟨x, Finset.mem_compl.mpr (by simp [hxu, hxv])⟩
      left_inv := fun c ↦ by
        funext x; dsimp only
        split_ifs with hxu hxv
        · exact congrArg c hxu.symm
        · exact congrArg c hxv.symm
        · rfl
      right_inv := fun ⟨⟨a, b⟩, g⟩ ↦ by
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun x ↦ ?_)
        · simp
        · simp [huv.symm]
        · have hx : x.val ≠ u ∧ x.val ≠ v := by simpa [S] using x.property
          simp [hx.1, hx.2] }
  have hcardS : Fintype.card S = Fintype.card V - 2 := by
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_pair huv]
  have hbij : #(Finset.univ.filter (fun c : V → Fin r ↦ c u ≠ c v)) =
      #((Finset.univ : Finset (Fin r)).offDiag ×ˢ (Finset.univ : Finset (S → Fin r))) := by
    refine Finset.card_bij (fun c _ ↦ e c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp [e, Finset.mem_offDiag, hc]
    · intro c₁ _ c₂ _ h
      exact e.injective h
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, true_and,
        and_true] at hp
      simp [e, huv.symm, hp]
  rw [hbij, Finset.card_product, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcardS, ← Nat.mul_sub_one, mul_comm]

/-- Exact double-counting identity over all vertex labelings `c : V → Fin r`: the sum of the edge
counts of `monochromaticDelete G c` equals `r ^ (Fintype.card V - 2) * (r * (r - 1)) * |E(G)|`. -/
theorem sum_ncard_edgeSet_monochromaticDelete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) :
    ∑ c : V → Fin r, (monochromaticDelete G c).edgeSet.ncard =
      r ^ (Fintype.card V - 2) * (r * (r - 1)) * G.edgeSet.ncard := by
  classical
  have hncard_G : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hncard_del : ∀ c : V → Fin r,
      (monochromaticDelete G c).edgeSet.ncard =
        #(G.edgeFinset.filter (fun e ↦ ¬ (e.map c).IsDiag)) := fun c ↦ by
    rw [← (monochromaticDelete G c).coe_edgeFinset, Set.ncard_coe_finset,
      edgeFinset_monochromaticDelete G c]
  simp_rw [hncard_del, hncard_G, Finset.card_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ G.edgeFinset,
      (∑ c : V → Fin r, if ¬ (e.map c).IsDiag then 1 else 0) =
        r ^ (Fintype.card V - 2) * (r * (r - 1)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have huv : u ≠ v := G.ne_of_adj hadj
      simp_rw [Sym2.map_mk, Sym2.mk_isDiag_iff, ← Finset.card_filter]
      exact card_filter_ne_apply_eq huv r
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Real-valued double-counting identity over all vertex labelings `c : V → Fin r` for `1 ≤ r`:
the average monochromatic deletion retains a `(1 - 1 / r)`-fraction of the edges of `G`. -/
theorem sum_real_ncard_edgeSet_monochromaticDelete {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    (∑ c : V → Fin r, ((monochromaticDelete G c).edgeSet.ncard : ℝ)) =
      (1 - 1 / (r : ℝ)) * (r : ℝ) ^ Fintype.card V * (G.edgeSet.ncard : ℝ) := by
  rw [← Nat.cast_sum, sum_ncard_edgeSet_monochromaticDelete G r]
  by_cases hE : G.edgeSet.ncard = 0
  · simp [hE]
  · have hne : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero hE
    obtain ⟨e, he⟩ := hne
    have hV : 2 ≤ Fintype.card V := by
      induction e using Sym2.ind with
      | _ u v =>
        exact Fintype.one_lt_card_iff.mpr ⟨u, v, G.ne_of_adj he⟩
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast [hr]
    have hpow : (r : ℝ) ^ Fintype.card V = (r : ℝ) ^ (Fintype.card V - 2) * (r : ℝ) ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hV]
    rw [hpow]
    field_simp [hr0]

/-! ### 3. Erdős–Edwards-Type Dense `r`-Colorable Subgraph Bounds -/

/-- Every finite simple graph `G` and every `r ≥ 1` admits a vertex map `c : V → Fin r` whose
monochromatic edge deletion retains at least `(1 - 1 / r) * |E(G)|` edges. -/
theorem exists_monochromaticDelete_ncard_edgeSet_ge {V : Type*} [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ c : V → Fin r,
      (1 - 1 / (r : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
        ((monochromaticDelete G c).edgeSet.ncard : ℝ) := by
  cases nonempty_fintype V
  classical
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_max_image Finset.univ
    (fun c : V → Fin r ↦ ((monochromaticDelete G c).edgeSet.ncard : ℝ)) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  have hsum := sum_real_ncard_edgeSet_monochromaticDelete G hr
  have hle : (∑ c : V → Fin r, ((monochromaticDelete G c).edgeSet.ncard : ℝ)) ≤
      ((monochromaticDelete G c₀).edgeSet.ncard : ℝ) * (r : ℝ) ^ Fintype.card V := by
    calc
      (∑ c : V → Fin r, ((monochromaticDelete G c).edgeSet.ncard : ℝ))
          ≤ ∑ _c : V → Fin r, ((monochromaticDelete G c₀).edgeSet.ncard : ℝ) :=
        Finset.sum_le_sum fun c hc ↦ hc₀ c hc
      _ = ((monochromaticDelete G c₀).edgeSet.ncard : ℝ) * (r : ℝ) ^ Fintype.card V := by
        simp [mul_comm]
  rw [hsum, mul_right_comm] at hle
  exact le_of_mul_le_mul_right hle (pow_pos (Nat.cast_pos.mpr hr) _)

/-- **Erdős–Edwards-type `r`-colorable subgraph bound** (`Set.ncard` formulation): every simple
graph `G` on a finite vertex type `V` and every `r ≥ 1` admits an `r`-colorable spanning subgraph
`G' ≤ G` retaining at least `(1 - 1 / r) * |E(G)|` edges. -/
theorem exists_colorable_le_and_ncard_edgeSet_ge {V : Type*} [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.Colorable r ∧
      (1 - 1 / (r : ℝ)) * (G.edgeSet.ncard : ℝ) ≤ (G'.edgeSet.ncard : ℝ) := by
  obtain ⟨c, hc⟩ := exists_monochromaticDelete_ncard_edgeSet_ge G hr
  exact ⟨monochromaticDelete G c, monochromaticDelete_le G c,
    colorable_monochromaticDelete G c, hc⟩

/-- **Erdős–Edwards-type `r`-colorable subgraph bound** (`edgeFinset` formulation with decidable
adjacency witness). -/
theorem exists_colorable_le_and_card_edgeFinset_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), G' ≤ G ∧ G'.Colorable r ∧
      (1 - 1 / (r : ℝ)) * (#G.edgeFinset : ℝ) ≤ (#G'.edgeFinset : ℝ) := by
  obtain ⟨c, hc⟩ := exists_monochromaticDelete_ncard_edgeSet_ge G hr
  refine ⟨monochromaticDelete G c, inferInstance, monochromaticDelete_le G c,
    colorable_monochromaticDelete G c, ?_⟩
  have hG : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hG' : (monochromaticDelete G c).edgeSet.ncard = #(monochromaticDelete G c).edgeFinset := by
    rw [← (monochromaticDelete G c).coe_edgeFinset, Set.ncard_coe_finset]
  rwa [← hG, ← hG']

/-- Natural-number form of the `r`-colorable subgraph bound: for `r ≥ 1`, every finite simple
graph `G` has an `r`-colorable subgraph `G' ≤ G` with `(r - 1) * |E(G)| ≤ r * |E(G')|`. -/
theorem exists_colorable_le_and_mul_ncard_edgeSet_ge {V : Type*} [Finite V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.Colorable r ∧
      (r - 1) * G.edgeSet.ncard ≤ r * G'.edgeSet.ncard := by
  obtain ⟨G', hle, hcol, hcard⟩ := exists_colorable_le_and_ncard_edgeSet_ge G hr
  refine ⟨G', hle, hcol, ?_⟩
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hmul : (r : ℝ) * ((1 - 1 / (r : ℝ)) * (G.edgeSet.ncard : ℝ)) ≤
      (r : ℝ) * (G'.edgeSet.ncard : ℝ) :=
    mul_le_mul_of_nonneg_left hcard hr0.le
  have hsub : (r : ℝ) * ((1 - 1 / (r : ℝ)) * (G.edgeSet.ncard : ℝ)) =
      ((r - 1 : ℕ) : ℝ) * (G.edgeSet.ncard : ℝ) := by
    push_cast [hr]
    field_simp [hr0.ne']
  rw [hsub] at hmul
  exact_mod_cast hmul

/-- Classical bipartite cut specialization (`r = 2`): every finite simple graph `G` contains a
`2`-colorable spanning subgraph `G' ≤ G` with `|E(G)| ≤ 2 * |E(G')|`. -/
theorem exists_colorable_two_le_and_ncard_edgeSet_ge {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.Colorable 2 ∧
      G.edgeSet.ncard ≤ 2 * G'.edgeSet.ncard := by
  simpa using exists_colorable_le_and_mul_ncard_edgeSet_ge G (r := 2) (by omega)

/-! ### 4. Turán Upper Bounds and Asymptotic Sharpness -/

/-- For `1 ≤ r`, the Turán graph `turanGraph n r` coincides with the monochromatic edge deletion
of the complete graph `⊤ : SimpleGraph (Fin n)` along the residue coloring `v ↦ v mod r`. -/
theorem turanGraph_eq_monochromaticDelete_top {n r : ℕ} (hr : 1 ≤ r) :
    turanGraph n r =
      monochromaticDelete (⊤ : SimpleGraph (Fin n))
        (fun v : Fin n ↦ (⟨v.val % r, Nat.mod_lt v.val hr⟩ : Fin r)) := by
  ext u v
  simp only [turanGraph_adj, monochromaticDelete_adj, top_adj, ne_eq, Fin.ext_iff]
  exact ⟨fun h ↦ ⟨fun huv ↦ h (by rw [huv]), h⟩, fun h ↦ h.2⟩

/-- For `1 ≤ r`, the Turán graph `turanGraph n r` is `r`-colorable. -/
theorem colorable_turanGraph {n r : ℕ} (hr : 1 ≤ r) : (turanGraph n r).Colorable r := by
  rw [turanGraph_eq_monochromaticDelete_top hr]
  exact colorable_monochromaticDelete _ _

/-- Every `r`-colorable finite simple graph `G` has at most `turanNumber (Fintype.card V) r`
edges (`edgeFinset` form). -/
theorem Colorable.card_edgeFinset_le_turanNumber {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.Colorable r) :
    #G.edgeFinset ≤ turanNumber (Fintype.card V) r :=
  (hG.cliqueFree (Nat.lt_succ_self r)).card_edgeFinset_le

/-- Every `r`-colorable simple graph `G` on a finite vertex type `V` has at most
`turanNumber (Nat.card V) r` edges (`Set.ncard` form). -/
theorem Colorable.ncard_edgeSet_le_turanNumber {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hG : G.Colorable r) :
    G.edgeSet.ncard ≤ turanNumber (Nat.card V) r := by
  cases nonempty_fintype V
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card]
  exact Colorable.card_edgeFinset_le_turanNumber hG

/-- Quadratic Turán upper bound for `r`-colorable graphs: `2 * r * |E(G)| ≤ (r - 1) * |V| ^ 2`. -/
theorem Colorable.two_mul_mul_ncard_edgeSet_le {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hG : G.Colorable r) :
    2 * r * G.edgeSet.ncard ≤ (r - 1) * (Nat.card V) ^ 2 :=
  (Nat.mul_le_mul_left (2 * r) (Colorable.ncard_edgeSet_le_turanNumber hG)).trans mul_turanNumber_le

/-- Real-valued quadratic Turán upper bound for `r`-colorable graphs (`1 ≤ r`):
`|E(G)| ≤ (1 - 1 / r) * |V| ^ 2 / 2`. -/
theorem Colorable.ncard_edgeSet_le_real {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hr : 1 ≤ r) (hG : G.Colorable r) :
    (G.edgeSet.ncard : ℝ) ≤ (1 - 1 / (r : ℝ)) * (Nat.card V : ℝ) ^ 2 / 2 := by
  have hnat : ((2 * r * G.edgeSet.ncard : ℕ) : ℝ) ≤ (((r - 1) * (Nat.card V) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast Colorable.two_mul_mul_ncard_edgeSet_le hG
  push_cast [hr] at hnat
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [le_div_iff₀ two_pos]
  have hdiv : ((r : ℝ) - 1) * (Nat.card V : ℝ) ^ 2 / (r : ℝ) =
      (1 - 1 / (r : ℝ)) * (Nat.card V : ℝ) ^ 2 := by
    field_simp [hr0.ne']
  rw [← hdiv, le_div_iff₀ hr0]
  linarith

/-- **Asymptotic sharpness on complete graphs**: for every `r ≥ 1` and every `ε > 0`, there exists
`n : ℕ` such that the complete graph `⊤ : SimpleGraph (Fin n)` admits no `r`-colorable graph `G'`
on `Fin n` with at least `(1 - 1 / r + ε) * |E(K_n)|` edges. -/
theorem not_forall_exists_colorable_ncard_edgeSet_ge_of_pos {r : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ n : ℕ, ¬ ∃ G' : SimpleGraph (Fin n), G'.Colorable r ∧
      (1 - 1 / (r : ℝ) + ε) * ((⊤ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ) ≤
        (G'.edgeSet.ncard : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((1 + ε) / ε))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn_eps : (1 + ε) / ε < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn_ge_one : 1 ≤ n := by exact_mod_cast hn1.le
  refine ⟨n, ?_⟩
  rintro ⟨G', hcol, hge⟩
  have hub := Colorable.ncard_edgeSet_le_real hr hcol
  rw [Nat.card_fin] at hub
  have htop : ((⊤ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hcard : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
      rw [← (⊤ : SimpleGraph (Fin n)).coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    have hchoose : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hchoose_real : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast hchoose
      simpa [hn_ge_one] using hcast
    rw [hcard]
    linarith
  rw [htop] at hge
  set α : ℝ := 1 - 1 / (r : ℝ)
  have hα_le : α ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    linarith
  have h1 : 1 + ε < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_eps
  have h2 : α + ε < ε * (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have h3 : (α + ε) * (n : ℝ) < ε * (n : ℝ) ^ 2 := by
    have := mul_lt_mul_of_pos_right h2 hn_pos
    simpa [sq, mul_assoc] using this
  linarith

end PaperLib.SimpleGraph
