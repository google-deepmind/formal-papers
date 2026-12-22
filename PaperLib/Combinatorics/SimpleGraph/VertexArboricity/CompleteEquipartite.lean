/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexArboricity.TreeColoring

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Complete Equipartite Graphs and Modulo-$\ell$ Threshold Reduction

This module develops equitable $(t, k)$-tree-colorings and strong equitable vertex $k$-arboricity
on complete equipartite graphs `SimpleGraph.completeEquipartiteGraph ℓ n` ($K_\ell(n)$ on
`Fin ℓ × Fin n`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Canonical colorings at multiples of $\ell$**:
   splitting each independent part equitably into `h` subparts (`1 ≤ h`) yields a proper equitable
   `(ℓ * h)`-coloring (`SimpleGraph.equitablyColorable_completeEquipartiteGraph_mul`) and hence an
   equitable `(ℓ * h, k)`-tree-coloring
   (`SimpleGraph.equitablyTreeColorable_completeEquipartiteGraph_mul`).
2. **Modulo-$\ell$ downward threshold stepping and tripartite ($\ell = 3$) specializations**:
   `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_le_mul_of_step` and the
   global non-multiple characterization
   `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_le_mul_iff`, together with
   explicit $\ell = 3$ stepping rules on $K_{n, n, n} = K_3(n)$.
3. **Exact arboricity profiles of $K_{3, 3}$ and $K_{2, 2, 2}$**:
   complete evaluation of `SimpleGraph.equitableVertexArboricity` and
   `SimpleGraph.strongEquitableVertexArboricity` across all $k \in \mathbb{N}$ for
   `completeEquipartiteGraph 2 3` ($K_{3, 3}$) and `completeEquipartiteGraph 3 2` ($K_{2, 2, 2}$).

## Main results

* **Multiples of $\ell$**:
  `SimpleGraph.equitablyColorable_completeEquipartiteGraph_mul`,
  `SimpleGraph.equitablyTreeColorable_completeEquipartiteGraph_mul`,
  `SimpleGraph.equitableChromaticNumber_completeEquipartiteGraph_le`,
  `SimpleGraph.equitableVertexArboricity_completeEquipartiteGraph_le`.
* **Modulo-$\ell$ and tripartite threshold stepping**:
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_le_mul_of_step`,
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_le_mul_iff`,
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_add_two`,
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul`,
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul_iff`.
* **Exact profiles of $K_{3, 3}$ and $K_{2, 2, 2}$**:
  `SimpleGraph.equitableVertexArboricity_completeEquipartiteGraph_two_three_zero`,
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_two_three_zero`,
  `SimpleGraph.equitableVertexArboricity_completeEquipartiteGraph_two_three_of_one_le`,
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_two_three_of_one_le`,
  `SimpleGraph.equitableVertexArboricity_completeEquipartiteGraph_three_two_zero`,
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_zero`,
  `SimpleGraph.equitableVertexArboricity_completeEquipartiteGraph_three_two_one`,
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_one`,
  `SimpleGraph.equitableVertexArboricity_completeEquipartiteGraph_three_two_of_two_le`,
  `SimpleGraph.strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_of_two_le`.

## Implementation notes

At multiples `ℓ * h` (`1 ≤ h`), equitable colorings are assembled via
`Function.isEquitableMap_sigmaMap` from a canonical modular coloring on each part. Small-graph
threshold certificates on $K_{3, 3}$ and $K_{2, 2, 2}$ combine explicit finite witnesses with
`SimpleGraph.pathGraph` induced-subgraph isomorphisms and clique/degree obstructions.

## References

* J.-L. Wu, X. Zhang, and H.-L. Li, *Equitable vertex arboricity of graphs*, Discrete Math. 313
  (2013), 2696–2701, `doi:10.1016/j.disc.2013.08.006`.
* W. Meyer, *Equitable coloring*, Amer. Math. Monthly 80 (1973), 920–922,
  `doi:10.1080/00029890.1973.11993408`.
* B.-L. Chen, K.-W. Lih, and P.-L. Wu, *Equitable coloring and the maximum degree*, European J.
  Combin. 15 (1994), 443–447, `doi:10.1006/eujc.1994.1047`.
* G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC, 2008,
  `doi:10.1201/9780429438868`.
* B. Bollobás, *Modern Graph Theory*, Grad. Texts in Math. 184, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* Zhiwei Guo, Haixing Zhao, Yaping Mao, *On the equitable vertex arboricity of complete
  tripartite graphs*, arXiv:1506.03530 (2015) (source licensed under CC BY 3.0).

## Tags

simple graph, complete equipartite graph, equitable vertex arboricity, equitable coloring
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Canonical Equitable $(\ell h, k)$-Tree-Colorings at Multiples of $\ell$ -/

section Multiples

/-- For all `ℓ n : ℕ` and `1 ≤ h`, the complete equipartite graph `completeEquipartiteGraph ℓ n`
($K_\ell(n)$) is properly equitably `(ℓ * h)`-colorable. -/
theorem equitablyColorable_completeEquipartiteGraph_mul (ℓ n : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    (completeEquipartiteGraph ℓ n).EquitablyColorable (ℓ * h) := by
  obtain ⟨g, hg⟩ := Function.exists_isEquitableMap_fin n hh
  let fam : ∀ _ : Fin ℓ, Fin n → Fin h := fun _ ↦ g
  let gMap := Sigma.map (β₁ := fun _ : Fin ℓ ↦ Fin n) (β₂ := fun _ : Fin ℓ ↦ Fin h) id fam
  have hfam : Function.IsEquitableMap gMap := by
    refine Function.isEquitableMap_sigmaMap_of_card_filter
      (V := fun _ : Fin ℓ ↦ Fin n) (C := fun _ : Fin ℓ ↦ Fin h) (s := n / h) fun _ i ↦ ?_
    simpa [fam] using Function.card_filter_eq_or_eq_add_one_of_isEquitableMap hg i
  let eV : Fin ℓ × Fin n ≃ Σ _ : Fin ℓ, Fin n := (Equiv.sigmaEquivProd (Fin ℓ) (Fin n)).symm
  let eC : (Σ _ : Fin ℓ, Fin h) ≃ Fin (ℓ * h) :=
    (Equiv.sigmaEquivProd (Fin ℓ) (Fin h)).trans finProdFinEquiv
  rw [equitablyColorable_iff_exists_isEquitableMap]
  refine ⟨eC ∘ gMap ∘ eV,
    fun u v hadj heq ↦ (completeEquipartiteGraph_adj.mp hadj) ?_,
    (Function.isEquitableMap_comp_equiv_iff eV eC).mpr hfam⟩
  exact congrArg Sigma.fst (eC.injective heq)

/-- For all `ℓ n k : ℕ` and `1 ≤ h`, `completeEquipartiteGraph ℓ n` admits an equitable
`(ℓ * h, k)`-tree-coloring. -/
theorem equitablyTreeColorable_completeEquipartiteGraph_mul (ℓ n k : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    (completeEquipartiteGraph ℓ n).EquitablyTreeColorable (ℓ * h) k :=
  (equitablyTreeColorable_zero_iff.mpr
    (equitablyColorable_completeEquipartiteGraph_mul ℓ n hh)).mono_degree (Nat.zero_le k)

/-- The equitable chromatic number of `completeEquipartiteGraph ℓ n` is at most `ℓ`. -/
theorem equitableChromaticNumber_completeEquipartiteGraph_le (ℓ n : ℕ) :
    (completeEquipartiteGraph ℓ n).equitableChromaticNumber ≤ ℓ := by
  simpa using (equitablyColorable_completeEquipartiteGraph_mul ℓ n
    (le_rfl : 1 ≤ 1)).equitableChromaticNumber_le

/-- For every `k : ℕ`, `(completeEquipartiteGraph ℓ n).equitableVertexArboricity k ≤ ℓ`. -/
theorem equitableVertexArboricity_completeEquipartiteGraph_le (ℓ n k : ℕ) :
    (completeEquipartiteGraph ℓ n).equitableVertexArboricity k ≤ ℓ := by
  exact_mod_cast
    ((completeEquipartiteGraph ℓ n).equitableVertexArboricity_le_equitableChromaticNumber k).trans
      (equitableChromaticNumber_completeEquipartiteGraph_le ℓ n)

end Multiples

/-! ### 2. Modulo-$\ell$ Downward Threshold-Stepping Criteria and Tripartite Specializations -/

section Stepping

/-- Modulo-`ℓ` downward threshold step: if `1 ≤ h`,
`(completeEquipartiteGraph ℓ n).strongEquitableVertexArboricity k ≤ ℓ * (h + 1)`, and
`completeEquipartiteGraph ℓ n` is equitably `(ℓ * h + r, k)`-tree-colorable for every
`1 ≤ r < ℓ`, then `(completeEquipartiteGraph ℓ n).strongEquitableVertexArboricity k ≤ ℓ * h`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_le_mul_of_step
    {ℓ n k h : ℕ} (hh : 1 ≤ h)
    (htop : (completeEquipartiteGraph ℓ n).strongEquitableVertexArboricity k ≤ ℓ * (h + 1))
    (hstep : ∀ r : ℕ, 1 ≤ r → r < ℓ →
      (completeEquipartiteGraph ℓ n).EquitablyTreeColorable (ℓ * h + r) k) :
    (completeEquipartiteGraph ℓ n).strongEquitableVertexArboricity k ≤ ℓ * h := by
  rw [strongEquitableVertexArboricity_le_iff]
  intro t' ht'
  rcases eq_or_lt_of_le ht' with rfl | hgt
  · exact equitablyTreeColorable_completeEquipartiteGraph_mul ℓ n k hh
  · by_cases hbig : ℓ * (h + 1) ≤ t'
    · exact strongEquitableVertexArboricity_le_iff.mp htop t' hbig
    · have hr_eq : t' = ℓ * h + (t' - ℓ * h) := by omega
      rw [hr_eq]
      exact hstep (t' - ℓ * h) (by omega) (by nlinarith)

/-- Global modulo-`ℓ` threshold characterization: for `1 ≤ h`,
`(completeEquipartiteGraph ℓ n).strongEquitableVertexArboricity k ≤ ℓ * h` holds if and only if
`completeEquipartiteGraph ℓ n` is equitably `(t', k)`-tree-colorable for every `t'` satisfying
`ℓ * h < t' < ℓ * n` and `¬ (ℓ ∣ t')`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_le_mul_iff
    {ℓ n k h : ℕ} (hh : 1 ≤ h) :
    (completeEquipartiteGraph ℓ n).strongEquitableVertexArboricity k ≤ ℓ * h ↔
      ∀ t' : ℕ, ℓ * h < t' → t' < ℓ * n → ¬ (ℓ ∣ t') →
        (completeEquipartiteGraph ℓ n).EquitablyTreeColorable t' k := by
  refine ⟨fun hle t' hgt _ _ ↦ strongEquitableVertexArboricity_le_iff.mp hle t' hgt.le,
    fun hrest ↦ ?_⟩
  rw [strongEquitableVertexArboricity_le_iff]
  intro t' ht'
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact equitablyTreeColorable_of_natCard_le k (by simp)
  · by_cases hcard : ℓ * n ≤ t'
    · exact equitablyTreeColorable_of_natCard_le k (by simpa using hcard)
    · by_cases hdvd : ℓ ∣ t'
      · obtain ⟨h', rfl⟩ := hdvd
        have hh' : 1 ≤ h' := hh.trans (Nat.le_of_mul_le_mul_left ht' hℓ)
        exact equitablyTreeColorable_completeEquipartiteGraph_mul ℓ n k hh'
      · have hne : t' ≠ ℓ * h := fun heq ↦ hdvd ⟨h, heq⟩
        exact hrest t' (lt_of_le_of_ne ht' hne.symm) (Nat.lt_of_not_ge hcard) hdvd

/-- Tripartite (`ℓ = 3`) single-step threshold bound: if
`(completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * (h + 1)` and
`completeEquipartiteGraph 3 n` is equitably `(3 * h + 2, k)`-tree-colorable, then
`(completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * h + 2`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_add_two
    {n k h : ℕ}
    (htop : (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * (h + 1))
    (hstep : (completeEquipartiteGraph 3 n).EquitablyTreeColorable (3 * h + 2) k) :
    (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * h + 2 := by
  rw [strongEquitableVertexArboricity_le_iff]
  intro t' ht'
  rcases eq_or_lt_of_le ht' with rfl | hgt
  · exact hstep
  · exact strongEquitableVertexArboricity_le_iff.mp htop t' (by omega)

/-- Tripartite (`ℓ = 3`) downward multiple step: if `1 ≤ h`,
`(completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * (h + 1)`, and
`completeEquipartiteGraph 3 n` admits both `(3 * h + 1, k)`- and `(3 * h + 2, k)`-equitable
tree-colorings, then `(completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * h`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul
    {n k h : ℕ} (hh : 1 ≤ h)
    (htop : (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * (h + 1))
    (h1 : (completeEquipartiteGraph 3 n).EquitablyTreeColorable (3 * h + 1) k)
    (h2 : (completeEquipartiteGraph 3 n).EquitablyTreeColorable (3 * h + 2) k) :
    (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * h :=
  strongEquitableVertexArboricity_completeEquipartiteGraph_le_mul_of_step hh htop fun r hr1 hr3 ↦ by
    have : r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl
    · exact h1
    · exact h2

/-- Tripartite (`ℓ = 3`) global non-multiple characterization: for `1 ≤ h`,
`(completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * h` holds if and only if
`completeEquipartiteGraph 3 n` is equitably `(t', k)`-tree-colorable for every `t'` with
`3 * h < t' < 3 * n` and `¬ (3 ∣ t')`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul_iff
    {n k h : ℕ} (hh : 1 ≤ h) :
    (completeEquipartiteGraph 3 n).strongEquitableVertexArboricity k ≤ 3 * h ↔
      ∀ t' : ℕ, 3 * h < t' → t' < 3 * n → ¬ (3 ∣ t') →
        (completeEquipartiteGraph 3 n).EquitablyTreeColorable t' k :=
  strongEquitableVertexArboricity_completeEquipartiteGraph_le_mul_iff hh

end Stepping

/-! ### 3. Exact Arboricity Profiles of $K_{3, 3}$ (`completeEquipartiteGraph 2 3`) and
$K_{2, 2, 2}$ (`completeEquipartiteGraph 3 2`) -/

section SmallWitnesses

/-- On $K_{3, 3} = K_2(3)$, `(completeEquipartiteGraph 2 3).equitableVertexArboricity 0 = 2`. -/
theorem equitableVertexArboricity_completeEquipartiteGraph_two_three_zero :
    (completeEquipartiteGraph 2 3).equitableVertexArboricity 0 = 2 := by
  rw [equitableVertexArboricity_zero]
  have h := equitableChromaticNumber_completeEquipartiteGraph_two_odd 1
  simpa using congrArg ENat.toNat h

/-- On $K_{3, 3} = K_2(3)$,
`(completeEquipartiteGraph 2 3).strongEquitableVertexArboricity 0 = 4`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_two_three_zero :
    (completeEquipartiteGraph 2 3).strongEquitableVertexArboricity 0 = 4 := by
  rw [strongEquitableVertexArboricity_zero]
  simpa using equitableChromaticThreshold_completeEquipartiteGraph_two_odd 1

private lemma not_isAcyclic_completeEquipartiteGraph_two_three :
    ¬ (completeEquipartiteGraph 2 3).IsAcyclic := by
  intro hacyc
  let G := completeEquipartiteGraph 2 3
  let p : G.Walk (0, 0) (0, 0) :=
    Walk.cons (v := (1, 0)) (by decide)
      (Walk.cons (v := (0, 1)) (by decide)
        (Walk.cons (v := (1, 1)) (by decide)
          (Walk.cons (v := (0, 0)) (by decide) Walk.nil)))
  have hp : p.IsCycle :=
    { edges_nodup := by decide
      ne_nil := by decide
      support_nodup := by decide }
  exact hacyc p hp

private lemma isTreeColoring_one_of_card_filter_le_two {V C : Type*} [Fintype V] [DecidableEq C]
    (G : SimpleGraph V) {f : V → C} (hf : ∀ i : C, #{v : V | f v = i} ≤ 2) :
    G.IsTreeColoring 1 f := by
  refine isTreeColoring_one_of_forall_encard_preimage_le_two G fun i ↦ ?_
  rw [show (f ⁻¹' {i}).encard = (#{v : V | f v = i} : ℕ∞) from by
    rw [← Set.encard_coe_eq_coe_finsetCard]; congr 1; ext; simp]
  exact_mod_cast hf i

private lemma strongEquitableVertexArboricity_completeEquipartiteGraph_two_three_one_le_two :
    (completeEquipartiteGraph 2 3).strongEquitableVertexArboricity 1 ≤ 2 := by
  have htop : (completeEquipartiteGraph 2 3).strongEquitableVertexArboricity 1 ≤ 2 * (1 + 1) :=
    ((completeEquipartiteGraph 2 3).strongEquitableVertexArboricity_anti (Nat.zero_le 1)).trans
      strongEquitableVertexArboricity_completeEquipartiteGraph_two_three_zero.le
  refine strongEquitableVertexArboricity_completeEquipartiteGraph_le_mul_of_step (le_rfl : 1 ≤ 1)
    htop fun r hr1 hr2 ↦ ?_
  have hr : r = 1 := by omega
  subst hr
  let f : Fin 2 × Fin 3 → Fin 3 := fun v ↦
    match v with
    | (0, 0) => 0 | (0, 1) => 0 | (0, 2) => 2
    | (1, 0) => 1 | (1, 1) => 1 | (1, 2) => 2
  exact ⟨f, Function.isEquitableMap_iff_card_filter.mpr (by decide),
    isTreeColoring_one_of_card_filter_le_two _ fun i ↦ by fin_cases i <;> decide⟩

/-- For every `1 ≤ k`, `(completeEquipartiteGraph 2 3).equitableVertexArboricity k = 2`. -/
theorem equitableVertexArboricity_completeEquipartiteGraph_two_three_of_one_le {k : ℕ}
    (hk : 1 ≤ k) :
    (completeEquipartiteGraph 2 3).equitableVertexArboricity k = 2 :=
  le_antisymm
    ((equitableVertexArboricity_le_strongEquitableVertexArboricity _ k).trans
      ((strongEquitableVertexArboricity_anti hk).trans
        strongEquitableVertexArboricity_completeEquipartiteGraph_two_three_one_le_two))
    (two_le_equitableVertexArboricity_of_not_isAcyclic
      not_isAcyclic_completeEquipartiteGraph_two_three k)

/-- For every `1 ≤ k`,
`(completeEquipartiteGraph 2 3).strongEquitableVertexArboricity k = 2`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_two_three_of_one_le {k : ℕ}
    (hk : 1 ≤ k) :
    (completeEquipartiteGraph 2 3).strongEquitableVertexArboricity k = 2 :=
  le_antisymm
    ((strongEquitableVertexArboricity_anti hk).trans
      strongEquitableVertexArboricity_completeEquipartiteGraph_two_three_one_le_two)
    ((equitableVertexArboricity_completeEquipartiteGraph_two_three_of_one_le hk).symm.trans_le
      (equitableVertexArboricity_le_strongEquitableVertexArboricity _ k))

private lemma not_isAcyclic_completeEquipartiteGraph_three_two :
    ¬ (completeEquipartiteGraph 3 2).IsAcyclic := fun h ↦
  h.cliqueFree_three ({(0, 0), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 2))
    ⟨by decide, by decide⟩

private lemma not_equitablyTreeColorable_completeEquipartiteGraph_three_two_two_one :
    ¬ (completeEquipartiteGraph 3 2).EquitablyTreeColorable 2 1 := by
  rintro ⟨f, heq, htree⟩
  set G := completeEquipartiteGraph 3 2
  rw [isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring, isImproperColoring_iff_ncard_le]
    at htree
  obtain ⟨hacyc, hdeg⟩ := htree
  have hdvd : Fintype.card (Fin 2) ∣ Fintype.card (Fin 3 × Fin 2) := ⟨3, by decide⟩
  have hS_card : #{v : Fin 3 × Fin 2 | f v = 0} = 3 := by
    simpa using Function.card_filter_eq_div_of_isEquitableMap_of_dvd heq hdvd 0
  let S : Finset (Fin 3 × Fin 2) := {v : Fin 3 × Fin 2 | f v = 0}
  by_cases hpair : ∃ p : Fin 3, (p, 0) ∈ S ∧ (p, 1) ∈ S
  · -- Step 1: A monochromatic pair in one part yields degree >= 2 against the third vertex.
    obtain ⟨p, hp0, hp1⟩ := hpair
    have hnot_sub : ¬ S ⊆ ({p} : Finset (Fin 3)) ×ˢ Finset.univ := fun hsub ↦ by
      have hle := Finset.card_le_card hsub
      rw [hS_card, Finset.card_product, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
        at hle
      omega
    obtain ⟨u, huS, hu_not⟩ := Finset.not_subset.mp hnot_sub
    have hup : u.1 ≠ p := fun h ↦ hu_not (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h,
      Finset.mem_univ _⟩)
    let P : Finset (Fin 3 × Fin 2) := {(p, 0), (p, 1)}
    have hpair_sub : (P : Set (Fin 3 × Fin 2)) ⊆ G.monoNeighborSet f u := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw1
      · exact ⟨completeEquipartiteGraph_adj.mpr hup,
          ((Finset.mem_filter.mp hp0).2).trans ((Finset.mem_filter.mp huS).2).symm⟩
      · rw [Finset.mem_singleton] at hw1; subst hw1
        exact ⟨completeEquipartiteGraph_adj.mpr hup,
          ((Finset.mem_filter.mp hp1).2).trans ((Finset.mem_filter.mp huS).2).symm⟩
    have hc : (P : Set (Fin 3 × Fin 2)).ncard = 2 := by
      rw [Set.ncard_coe_finset,
        Finset.card_pair (by intro h; exact Fin.zero_ne_one (Prod.mk.inj h).2)]
    have h2 := hc.symm.trans_le (Set.ncard_le_ncard hpair_sub (Set.toFinite _))
    have h1 := hdeg u; omega
  · -- Step 2: Distinct parts on all three vertices of S force a monochromatic K_3.
    push Not at hpair
    have hinj : Set.InjOn Prod.fst (S : Set (Fin 3 × Fin 2)) := by
      intro ⟨p₁, a₁⟩ h₁ ⟨p₂, a₂⟩ h₂ hp
      dsimp only at hp; subst hp
      by_cases ha : a₁ = a₂
      · subst ha; rfl
      · fin_cases a₁ <;> fin_cases a₂
        · exact (ha rfl).elim
        · exact (hpair p₁ h₁ h₂).elim
        · exact (hpair p₁ h₂ h₁).elim
        · exact (ha rfl).elim
    let T : Finset (f ⁻¹' {0}) := Finset.univ.subtype (fun v ↦ f v = 0)
    have hclq : (G.induce (f ⁻¹' {0})).IsClique (T : Set (f ⁻¹' {0})) := fun x _ y _ hxy ↦
      completeEquipartiteGraph_adj.mpr <|
        hinj.ne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩) (Subtype.coe_ne_coe.mpr hxy)
    have hcard3 : #T = 3 := (Finset.card_subtype _ _).trans hS_card
    exact (hacyc 0).cliqueFree_three T ⟨hclq, hcard3⟩

private lemma strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_zero_le_three :
    (completeEquipartiteGraph 3 2).strongEquitableVertexArboricity 0 ≤ 3 := by
  refine (strongEquitableVertexArboricity_completeEquipartiteGraph_three_le_mul_iff
    (n := 2) (k := 0) (le_rfl : 1 ≤ 1)).mpr fun t' hgt hlt _ ↦ ?_
  rw [equitablyTreeColorable_zero_iff]
  have ht' : t' = 4 ∨ t' = 5 := by omega
  rcases ht' with rfl | rfl
  · let f₄ : Fin 3 × Fin 2 → Fin 4 := fun v ↦
      match v with
      | (0, 0) => 0 | (0, 1) => 0
      | (1, 0) => 1 | (1, 1) => 1
      | (2, 0) => 2 | (2, 1) => 3
    exact ⟨Coloring.mk f₄ (by decide),
      Coloring.isEquitable_iff_isEquitableMap.mpr
        (Function.isEquitableMap_iff_card_filter.mpr (by decide))⟩
  · let f₅ : Fin 3 × Fin 2 → Fin 5 := fun v ↦
      match v with
      | (0, 0) => 0 | (0, 1) => 0
      | (1, 0) => 1 | (1, 1) => 2
      | (2, 0) => 3 | (2, 1) => 4
    exact ⟨Coloring.mk f₅ (by decide),
      Coloring.isEquitable_iff_isEquitableMap.mpr
        (Function.isEquitableMap_iff_card_filter.mpr (by decide))⟩

private lemma three_le_equitableVertexArboricity_completeEquipartiteGraph_three_two_one :
    3 ≤ (completeEquipartiteGraph 3 2).equitableVertexArboricity 1 := by
  have h2 := two_le_equitableVertexArboricity_of_not_isAcyclic
    not_isAcyclic_completeEquipartiteGraph_three_two 1
  have hne2 : (completeEquipartiteGraph 3 2).equitableVertexArboricity 1 ≠ 2 := fun heq ↦ by
    have hcol := (completeEquipartiteGraph 3 2).equitablyTreeColorable_equitableVertexArboricity 1
    rw [heq] at hcol
    exact not_equitablyTreeColorable_completeEquipartiteGraph_three_two_two_one hcol
  omega

/-- On $K_{2, 2, 2} = K_3(2)$, `(completeEquipartiteGraph 3 2).equitableVertexArboricity 0 = 3`. -/
theorem equitableVertexArboricity_completeEquipartiteGraph_three_two_zero :
    (completeEquipartiteGraph 3 2).equitableVertexArboricity 0 = 3 :=
  le_antisymm
    ((equitableVertexArboricity_le_strongEquitableVertexArboricity _ 0).trans
      strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_zero_le_three)
    (three_le_equitableVertexArboricity_completeEquipartiteGraph_three_two_one.trans
      (equitableVertexArboricity_anti (Nat.zero_le 1)))

/-- On $K_{2, 2, 2} = K_3(2)$,
`(completeEquipartiteGraph 3 2).strongEquitableVertexArboricity 0 = 3`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_zero :
    (completeEquipartiteGraph 3 2).strongEquitableVertexArboricity 0 = 3 :=
  le_antisymm
    strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_zero_le_three
    (equitableVertexArboricity_completeEquipartiteGraph_three_two_zero.symm.trans_le
      (equitableVertexArboricity_le_strongEquitableVertexArboricity _ 0))

/-- On $K_{2, 2, 2} = K_3(2)$, `(completeEquipartiteGraph 3 2).equitableVertexArboricity 1 = 3`. -/
theorem equitableVertexArboricity_completeEquipartiteGraph_three_two_one :
    (completeEquipartiteGraph 3 2).equitableVertexArboricity 1 = 3 :=
  le_antisymm
    ((equitableVertexArboricity_anti (Nat.zero_le 1)).trans
      equitableVertexArboricity_completeEquipartiteGraph_three_two_zero.le)
    three_le_equitableVertexArboricity_completeEquipartiteGraph_three_two_one

/-- On $K_{2, 2, 2} = K_3(2)$,
`(completeEquipartiteGraph 3 2).strongEquitableVertexArboricity 1 = 3`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_one :
    (completeEquipartiteGraph 3 2).strongEquitableVertexArboricity 1 = 3 :=
  le_antisymm
    ((strongEquitableVertexArboricity_anti (Nat.zero_le 1)).trans
      strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_zero.le)
    (equitableVertexArboricity_completeEquipartiteGraph_three_two_one.symm.trans_le
      (equitableVertexArboricity_le_strongEquitableVertexArboricity _ 1))

private def k222TwoTreeCol (v : Fin 3 × Fin 2) : Fin 2 :=
  match v with
  | (0, 0) => 0 | (0, 1) => 0 | (1, 0) => 0
  | (1, 1) => 1 | (2, 0) => 1 | (2, 1) => 1

private lemma equitablyTreeColorable_completeEquipartiteGraph_three_two_two_two :
    (completeEquipartiteGraph 3 2).EquitablyTreeColorable 2 2 := by
  let G := completeEquipartiteGraph 3 2
  refine ⟨k222TwoTreeCol, Function.isEquitableMap_iff_card_filter.mpr (by decide), ?_⟩
  rw [isTreeColoring_iff_induce_isAcyclic_and_isImproperColoring, isImproperColoring_iff_ncard_le]
  refine ⟨fun i ↦ ?_, fun v ↦ ?_⟩
  · fin_cases i
    · let e₀ : G.induce {v : Fin 3 × Fin 2 | k222TwoTreeCol v = 0} ≃g pathGraph 3 :=
        { toFun := fun u ↦
            match u.val with
            | (0, 0) => 0 | (1, 0) => 1 | (0, 1) => 2 | (1, 1) => 0 | (2, _) => 0
          invFun := fun j ↦
            match j with
            | 0 => ⟨(0, 0), rfl⟩ | 1 => ⟨(1, 0), rfl⟩ | 2 => ⟨(0, 1), rfl⟩
          left_inv := fun u ↦ by fin_cases u <;> rfl
          right_inv := fun j ↦ by fin_cases j <;> rfl
          map_rel_iff' := fun {x y} ↦ by fin_cases x <;> fin_cases y <;> decide }
      exact e₀.isAcyclic_iff.mpr (isAcyclic_pathGraph 3)
    · let e₁ : G.induce {v : Fin 3 × Fin 2 | k222TwoTreeCol v = 1} ≃g pathGraph 3 :=
        { toFun := fun u ↦
            match u.val with
            | (2, 0) => 0 | (1, 1) => 1 | (2, 1) => 2 | (0, _) => 0 | (1, 0) => 0
          invFun := fun j ↦
            match j with
            | 0 => ⟨(2, 0), rfl⟩ | 1 => ⟨(1, 1), rfl⟩ | 2 => ⟨(2, 1), rfl⟩
          left_inv := fun u ↦ by fin_cases u <;> rfl
          right_inv := fun j ↦ by fin_cases j <;> rfl
          map_rel_iff' := fun {x y} ↦ by fin_cases x <;> fin_cases y <;> decide }
      exact e₁.isAcyclic_iff.mpr (isAcyclic_pathGraph 3)
  · rw [show (G.monoNeighborSet k222TwoTreeCol v).ncard =
        #{w : Fin 3 × Fin 2 | G.Adj v w ∧ k222TwoTreeCol w = k222TwoTreeCol v} from by
      rw [← Set.ncard_coe_finset]; congr 1; ext; simp]
    fin_cases v <;> decide

private lemma strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_two_le_two :
    (completeEquipartiteGraph 3 2).strongEquitableVertexArboricity 2 ≤ 2 := by
  rw [strongEquitableVertexArboricity_le_iff]
  intro t' ht'
  rcases eq_or_lt_of_le ht' with rfl | hgt
  · exact equitablyTreeColorable_completeEquipartiteGraph_three_two_two_two
  · have hle : (completeEquipartiteGraph 3 2).strongEquitableVertexArboricity 2 ≤ 3 :=
      ((completeEquipartiteGraph 3 2).strongEquitableVertexArboricity_anti (Nat.zero_le 2)).trans
        strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_zero.le
    exact strongEquitableVertexArboricity_le_iff.mp hle t' hgt

/-- For every `2 ≤ k`, `(completeEquipartiteGraph 3 2).equitableVertexArboricity k = 2`. -/
theorem equitableVertexArboricity_completeEquipartiteGraph_three_two_of_two_le {k : ℕ}
    (hk : 2 ≤ k) :
    (completeEquipartiteGraph 3 2).equitableVertexArboricity k = 2 :=
  le_antisymm
    ((equitableVertexArboricity_le_strongEquitableVertexArboricity _ k).trans
      ((strongEquitableVertexArboricity_anti hk).trans
        strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_two_le_two))
    (two_le_equitableVertexArboricity_of_not_isAcyclic
      not_isAcyclic_completeEquipartiteGraph_three_two k)

/-- For every `2 ≤ k`,
`(completeEquipartiteGraph 3 2).strongEquitableVertexArboricity k = 2`. -/
theorem strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_of_two_le {k : ℕ}
    (hk : 2 ≤ k) :
    (completeEquipartiteGraph 3 2).strongEquitableVertexArboricity k = 2 :=
  le_antisymm
    ((strongEquitableVertexArboricity_anti hk).trans
      strongEquitableVertexArboricity_completeEquipartiteGraph_three_two_two_le_two)
    ((equitableVertexArboricity_completeEquipartiteGraph_three_two_of_two_le hk).symm.trans_le
      (equitableVertexArboricity_le_strongEquitableVertexArboricity _ k))

end SmallWitnesses

end SimpleGraph
