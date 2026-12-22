module

public import PaperLib.Combinatorics.ExtremalGraphTheory.KomlosFractional
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Combinatorics.Regularity.CliqueRemoval
import PaperLib.Combinatorics.Regularity.PartiteCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Komlós's Graph Tiling Theorem

This module proves **Komlós's graph tiling theorem** (`SimpleGraph.komlos_tiling`) together with
its almost-perfect tiling corollary (`SimpleGraph.komlos_almost_perfect_tiling`) and the edgeless
pattern case (`SimpleGraph.komlos_tiling_of_eq_bot`) under standard Lean axioms.

Given a finite graph `H` on `Fin h` (`1 ≤ h`) with `2 ≤ H.chromaticNumber.toNat`, a target
coverage fraction `x ∈ (0, 1)`, and a tolerance `η > 0`, every sufficiently large graph `G` on
`Fin n` with minimum degree at least `H.komlosThreshold x * n` contains a family `ℳ` of
pairwise-disjoint vertex sets, each spanning a copy `H.Copy G`, that together cover at least
`(x - η) * n` vertices of `G`.

The proof combines:
1. **Regularity and reduced graph construction**: Szemerédi's regularity lemma
   (`SimpleGraph.szemeredi_regularity`), deletion of clusters incident to too many non-uniform
   pairs, trimming each surviving cluster to equal size `m = n / M`, and passing to the reduced
   graph `R` on surviving clusters whose edges are `(2 * ε₁)`-uniform `d`-dense pairs, inheriting
   minimum degree at least `H.komlosThreshold x' * |V(R)|`.
2. **Fractional Komlós theorem**: `SimpleGraph.exists_fractional_clique_tiling_of_minDegree_ge`
   produces a fractional packing of rooted `r`-cliques `(Q, u)` of `R` (`r = χ(H)`) with aspect
   ratio `t = (h - σ(H)) / ((r - 1) * σ(H)) ≥ 1`.
3. **Greedy cyclic extraction via the multipartite counting lemma**: using uniform-subset transfer
   (`SimpleGraph.IsUniform.subset`, `SimpleGraph.edgeDensity_sub_le_of_isUniform`) and the
   unequal-part dense counting lemma (`SimpleGraph.abs_partiteCopyCount_sub_le_of_isUniform`),
   every remaining tuple of clusters of size at least `α * m` along an `r`-clique of `R` contains
   an injective copy `H.Copy G`. Iterating cyclic `(r - 1)`-copy blocks per rooted clique `(Q, u)`
   extracts pairwise-disjoint copies covering at least `(x - η) * n` vertices.

## Main declarations

* `SimpleGraph.komlos_tiling`: Komlós's tiling theorem for any finite pattern `H` on `Fin h`
  (`1 ≤ h`, `2 ≤ χ(H)`), coverage `x ∈ (0, 1)`, and tolerance `η > 0`.
* `SimpleGraph.komlos_almost_perfect_tiling`: almost-perfect `H`-tiling corollary when
  `δ(G) ≥ (1 - 1 / χ_cr(H)) * n`.
* `SimpleGraph.komlos_tiling_of_eq_bot`: elementary tiling theorem for edgeless patterns `H = ⊥`.

## Source correspondence

* J. Komlós, *Tiling Turán theorems*, Combinatorica **20** (2000), 203–218.
* A. Freschi and A. Treglown, *Dirac-type results for tilings and coverings in ordered graphs*,
  Forum of Mathematics, Sigma (2022), Theorem 1.8 (cited statement of Komlós's theorem).
-/

public section
open Finset Function
namespace SimpleGraph

/-! ### Section 1: Injective Copy Extraction from Uniform Dense Clusters -/
section CopyExtraction
variable {V : Type*} [DecidableEq V]

/-- Upper bound on the number of non-injective tuples in `Fintype.piFinset P` when all parts
`P u` have size at least `s`. -/
private lemma card_noninjective_piFinset_le {h : ℕ} (P : Fin h → Finset V) {s : ℕ}
    (hP : ∀ u : Fin h, s ≤ #(P u)) :
    (#((Fintype.piFinset P).filter fun f ↦ ¬ Injective f) : ℝ) * (s : ℝ) ≤
      ((h * h : ℕ) : ℝ) * ∏ u : Fin h, (#(P u) : ℝ) := by
  classical
  have hsub : (Fintype.piFinset P).filter (fun f ↦ ¬ Injective f) ⊆
      ((Finset.univ : Finset (Fin h)).offDiag).biUnion fun p ↦
        (Fintype.piFinset P).filter fun f ↦ f p.1 = f p.2 := by
    intro f hf
    rw [mem_filter] at hf
    have hnot : ∃ a b : Fin h, f a = f b ∧ a ≠ b := by
      have := hf.2; unfold Injective at this; push Not at this; exact this
    obtain ⟨a, b, hab, hne⟩ := hnot
    exact mem_biUnion.mpr
      ⟨(a, b), mem_offDiag.mpr ⟨mem_univ a, mem_univ b, hne⟩, mem_filter.mpr ⟨hf.1, hab⟩⟩
  have hpair : ∀ p : Fin h × Fin h, p.1 ≠ p.2 →
      (#((Fintype.piFinset P).filter fun f ↦ f p.1 = f p.2) : ℝ) * (s : ℝ) ≤
        ∏ u : Fin h, (#(P u) : ℝ) := by
    intro ⟨a, b⟩ hab
    dsimp only at hab
    let Q : {u : Fin h // u ≠ b} → Finset V := fun u ↦ P u.val
    have hcard_le : #((Fintype.piFinset P).filter fun f ↦ f a = f b) ≤ #(Fintype.piFinset Q) := by
      refine card_le_card_of_injOn (fun f (u : {u : Fin h // u ≠ b}) ↦ f u.val) ?_ ?_
      · intro f hf
        rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hf
        exact mem_coe.mpr (Fintype.mem_piFinset.mpr fun u ↦ hf.1 u.val)
      · intro f₁ hf₁ f₂ hf₂ heq
        rw [mem_coe, mem_filter] at hf₁ hf₂; funext u
        by_cases hu : u = b
        · subst hu; rw [← hf₁.2, ← hf₂.2]; exact congrFun heq ⟨a, hab⟩
        · exact congrFun heq ⟨u, hu⟩
    have hprod_split : (∏ u : Fin h, #(P u)) = #(P b) * #(Fintype.piFinset Q) := by
      rw [Fintype.card_piFinset, ← mul_prod_erase Finset.univ (fun u ↦ #(P u)) (mem_univ b)]
      congr 1
      exact prod_bij (fun u hu ↦ ⟨u, (mem_erase.mp hu).1⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨u, hu⟩ _ ↦ ⟨u, mem_erase.mpr ⟨hu, mem_univ u⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hnat : #((Fintype.piFinset P).filter fun f ↦ f a = f b) * s ≤ ∏ u : Fin h, #(P u) := by
      rw [hprod_split, mul_comm #(P b)]; exact Nat.mul_le_mul hcard_le (hP b)
    simpa [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hbi : (#((Fintype.piFinset P).filter fun f ↦ ¬ Injective f) : ℝ) * (s : ℝ) ≤
      ∑ p ∈ (Finset.univ : Finset (Fin h)).offDiag,
        (#((Fintype.piFinset P).filter fun f ↦ f p.1 = f p.2) : ℝ) * (s : ℝ) := by
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg s)
    have hnat : #((Fintype.piFinset P).filter fun f ↦ ¬ Injective f) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin h)).offDiag,
          #((Fintype.piFinset P).filter fun f ↦ f p.1 = f p.2) :=
      (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast hnat
  calc (#((Fintype.piFinset P).filter fun f ↦ ¬ Injective f) : ℝ) * (s : ℝ)
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin h)).offDiag,
          (#((Fintype.piFinset P).filter fun f ↦ f p.1 = f p.2) : ℝ) * (s : ℝ) := hbi
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin h)).offDiag, ∏ u : Fin h, (#(P u) : ℝ) :=
        sum_le_sum fun p hp ↦ hpair p (mem_offDiag.mp hp).2.2
    _ = (#((Finset.univ : Finset (Fin h)).offDiag) : ℝ) * ∏ u : Fin h, (#(P u) : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((h * h : ℕ) : ℝ) * ∏ u : Fin h, (#(P u) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        have hcard : #((Finset.univ : Finset (Fin h)).offDiag) ≤ h * h := by
          rw [offDiag_card, card_univ, Fintype.card_fin]; exact Nat.sub_le _ _
        exact_mod_cast hcard

omit [DecidableEq V] in
/-- Existence of an injective copy `f : H.Copy G` mapping each vertex `u : Fin h` into the
cluster `U (c u)`, given pairwise `(ε₂, d / 2)`-regularity along edges of `H` and sufficiently
large remaining cluster sizes `U i`. -/
private lemma exists_copy_in_clusters {h r : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : H.Coloring (Fin r))
    (U : Fin r → Finset V) {ε₂ d : ℝ} (hd : 0 < d) {s : ℕ} (hs : 1 ≤ s)
    (hU_size : ∀ i : Fin r, s ≤ #(U i))
    (hU_unif : ∀ i j : Fin r, i ≠ j → G.IsUniform ε₂ (U i) (U j))
    (hU_dens : ∀ i j : Fin r, i ≠ j → d / 2 ≤ (G.edgeDensity (U i) (U j) : ℝ))
    (hε₂ : (#H.edgeFinset : ℝ) * ε₂ ≤ (1 / 4) * (d / 2) ^ (#H.edgeFinset))
    (hs_large : ((h * h : ℕ) : ℝ) < (1 / 4) * (d / 2) ^ (#H.edgeFinset) * (s : ℝ)) :
    ∃ f : H.Copy G, ∀ u : Fin h, f u ∈ U (c u) := by
  classical
  let P : Fin h → Finset V := fun u ↦ U (c u)
  have hP_reg : ∀ u w : Fin h, H.Adj u w → G.IsUniform ε₂ (P u) (P w) := fun u w hadj ↦
    hU_unif (c u) (c w) (c.valid hadj)
  have hcount := (abs_le.mp (H.abs_partiteCopyCount_sub_le_of_isUniform G P hP_reg)).1
  have hdens_prod : (d / 2) ^ (#H.edgeFinset) ≤ ∏ e ∈ H.edgeFinset, G.pairEdgeDensity P e := by
    have hrec : ∀ E : Finset (Sym2 (Fin h)), (∀ e ∈ E, d / 2 ≤ G.pairEdgeDensity P e) →
        (d / 2) ^ (#E) ≤ ∏ e ∈ E, G.pairEdgeDensity P e := fun E ↦ by
      induction E using Finset.induction_on with
      | empty => intro _; simp
      | @insert e E he ih =>
        intro hE; rw [card_insert_of_notMem he, pow_succ', prod_insert he]
        exact mul_le_mul (hE e (mem_insert_self e E))
          (ih fun e' he' ↦ hE e' (mem_insert_of_mem he'))
          (pow_nonneg (by linarith) _) (G.pairEdgeDensity_nonneg P e)
    refine hrec H.edgeFinset fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u w =>
      rw [mem_edgeFinset, mem_edgeSet] at he; rw [pairEdgeDensity_mk]
      exact hU_dens (c u) (c w) (c.valid he)
  set prodCard : ℝ := ∏ u : Fin h, (#(P u) : ℝ)
  have hProd_pos : 0 < prodCard :=
    prod_pos fun u _ ↦ Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hs (hU_size (c u)))
  have hcopies_lb : (3 / 4) * (d / 2) ^ (#H.edgeFinset) * prodCard ≤
      (H.partiteCopyCount G P : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hdens_prod hProd_pos.le,
      mul_le_mul_of_nonneg_right hε₂ hProd_pos.le]
  have hnoninj_lt : (#((Fintype.piFinset P).filter fun f ↦ ¬ Injective f) : ℝ) <
      (1 / 4) * (d / 2) ^ (#H.edgeFinset) * prodCard := by
    have hmul : (#((Fintype.piFinset P).filter fun f ↦ ¬ Injective f) : ℝ) * (s : ℝ) <
        ((1 / 4) * (d / 2) ^ (#H.edgeFinset) * prodCard) * (s : ℝ) :=
      calc (#((Fintype.piFinset P).filter fun f ↦ ¬ Injective f) : ℝ) * (s : ℝ)
          ≤ ((h * h : ℕ) : ℝ) * prodCard := card_noninjective_piFinset_le P (fun u ↦ hU_size (c u))
        _ < ((1 / 4) * (d / 2) ^ (#H.edgeFinset) * (s : ℝ)) * prodCard :=
            mul_lt_mul_of_pos_right hs_large hProd_pos
        _ = ((1 / 4) * (d / 2) ^ (#H.edgeFinset) * prodCard) * (s : ℝ) := by ring
    exact lt_of_mul_lt_mul_right hmul (Nat.cast_nonneg s)
  have hstrict : #((Fintype.piFinset P).filter fun f ↦ ¬ Injective f) <
      #(H.partiteCopies G P) := by
    have hreal : (#((Fintype.piFinset P).filter fun f ↦ ¬ Injective f) : ℝ) <
        (#(H.partiteCopies G P) : ℝ) := by
      rw [← partiteCopyCount_def]
      have hhalf : (0 : ℝ) < (1 / 2) * (d / 2) ^ (#H.edgeFinset) * prodCard :=
        mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) _)) hProd_pos
      linarith
    exact Nat.cast_lt.mp hreal
  have hex : ∃ f ∈ H.partiteCopies G P, Injective f := by
    by_contra hall; push Not at hall
    refine hstrict.not_ge (card_le_card fun f hf ↦ ?_)
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ((H.mem_partiteCopies G).mp hf).1, hall f hf⟩
  obtain ⟨f, hf, hfinj⟩ := hex
  rw [mem_partiteCopies] at hf
  exact ⟨⟨⟨f, fun hadj ↦ hf.2 _ _ hadj⟩, hfinj⟩, hf.1⟩

/-- Inductive greedy extraction of `N` pairwise-disjoint copies of `H` inside clusters
`U₀ : Fin r → Finset V` (subsets of the pairwise-disjoint clusters `C`), provided the clusters stay
above relative size `α` throughout the extraction. -/
private lemma extract_disjoint_copies_in_clique {h r : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : H.Coloring (Fin r))
    (C : Fin r → Finset V) (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {m : ℕ} (hC_card : ∀ i : Fin r, #(C i) = m)
    {ε₁ d α : ℝ} (hα : 0 < α) (hd : 0 < d) (hε₁_le_α : 2 * ε₁ ≤ α)
    (hε₁_le_d : 2 * ε₁ ≤ d / 2)
    (hC_unif : ∀ i j : Fin r, i ≠ j → G.IsUniform (2 * ε₁) (C i) (C j))
    (hC_dens : ∀ i j : Fin r, i ≠ j → d ≤ (G.edgeDensity (C i) (C j) : ℝ))
    (hε_count : (#H.edgeFinset : ℝ) * (2 * (2 * ε₁) / α) ≤ (1 / 4) * (d / 2) ^ (#H.edgeFinset))
    (s : ℕ) (hs : 1 ≤ s) (hs_ge : α * (m : ℝ) ≤ (s : ℝ))
    (hs_large : ((h * h : ℕ) : ℝ) < (1 / 4) * (d / 2) ^ (#H.edgeFinset) * (s : ℝ))
    (U₀ : Fin r → Finset V) (hU₀_sub : ∀ i : Fin r, U₀ i ⊆ C i)
    (σ : Fin r → ℕ) (hσ : ∀ i : Fin r, #(Finset.univ.filter fun u : Fin h ↦ c u = i) = σ i)
    (N : ℕ) (hroom : ∀ i : Fin r, s + N * σ i ≤ #(U₀ i)) :
    ∃ (ℳ : Finset (Finset V)) (U₁ : Fin r → Finset V),
      (ℳ : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ S ∈ ℳ, ∃ f : H.Copy G, Set.range f = (S : Set V)) ∧
      (∀ S ∈ ℳ, S ⊆ Finset.univ.biUnion U₀) ∧
      (∀ i : Fin r, U₁ i ⊆ U₀ i) ∧
      (∀ i : Fin r, Disjoint (U₁ i) (ℳ.biUnion id)) ∧
      (∀ i : Fin r, #(U₁ i) = #(U₀ i) - N * σ i) ∧
      #(ℳ.biUnion id) = N * h := by
  classical
  induction N generalizing U₀ with
  | zero =>
    refine ⟨∅, U₀, by simp, by simp, by simp, fun _ ↦ Subset.rfl, by simp, fun _ ↦ by simp,
      by simp⟩
  | succ N ih =>
    have hU₀_ge : ∀ i : Fin r, s ≤ #(U₀ i) := fun i ↦ by have := hroom i; omega
    have hU₀_unif : ∀ i j : Fin r, i ≠ j → G.IsUniform (2 * (2 * ε₁) / α) (U₀ i) (U₀ j) :=
      fun i j hij ↦ (hC_unif i j hij).subset (hU₀_sub i) (hU₀_sub j) hα hε₁_le_α
        (by rw [hC_card i]; exact hs_ge.trans (Nat.cast_le.mpr (hU₀_ge i)))
        (by rw [hC_card j]; exact hs_ge.trans (Nat.cast_le.mpr (hU₀_ge j)))
    have hU₀_dens : ∀ i j : Fin r, i ≠ j → d / 2 ≤ (G.edgeDensity (U₀ i) (U₀ j) : ℝ) :=
      fun i j hij ↦ by
        linarith [hC_dens i j hij, edgeDensity_sub_le_of_isUniform (hC_unif i j hij)
          (hU₀_sub i) (hU₀_sub j) hε₁_le_α
          (by rw [hC_card i]; exact hs_ge.trans (Nat.cast_le.mpr (hU₀_ge i)))
          (by rw [hC_card j]; exact hs_ge.trans (Nat.cast_le.mpr (hU₀_ge j)))]
    obtain ⟨f, hf_mem⟩ := exists_copy_in_clusters H G c U₀ hd hs hU₀_ge hU₀_unif hU₀_dens
      hε_count hs_large
    let S₀ : Finset V := Finset.univ.image f
    have hfinj : Injective (⇑f) := f.injective
    have hS₀_card : #S₀ = h := by
      rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
    have hS₀_sub : S₀ ⊆ Finset.univ.biUnion U₀ := fun v hv ↦ by
      obtain ⟨u, -, rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨c u, mem_univ _, hf_mem u⟩
    have hS₀_inter : ∀ i : Fin r,
        S₀ ∩ U₀ i = (Finset.univ.filter fun u : Fin h ↦ c u = i).image f := fun i ↦ by
      ext v
      simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter, S₀]
      refine ⟨fun ⟨⟨u, hu⟩, hv⟩ ↦ ⟨u, ?_, hu⟩, fun ⟨u, hu, hv⟩ ↦ ⟨⟨u, hv⟩, hu ▸ hv ▸ hf_mem u⟩⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hC_disj hne) (hU₀_sub (c u) (hf_mem u))
        (hU₀_sub i (hu ▸ hv))
    let U' : Fin r → Finset V := fun i ↦ U₀ i \ S₀
    have hU'_card : ∀ i : Fin r, #(U' i) = #(U₀ i) - σ i := fun i ↦ by
      have hadd := card_sdiff_add_card_inter (U₀ i) S₀
      rw [inter_comm, hS₀_inter i, card_image_of_injective _ hfinj, hσ i] at hadd
      dsimp only [U']; omega
    have hU'_room : ∀ i : Fin r, s + N * σ i ≤ #(U' i) := fun i ↦ by
      rw [hU'_card i]; have := hroom i; rw [Nat.succ_mul] at this; omega
    obtain ⟨ℳ', U₁, hℳ'_disj, hℳ'_copy, hℳ'_sub, hU₁_sub, hU₁_disj, hU₁_card, hℳ'_card⟩ :=
      ih U' (fun i ↦ sdiff_subset.trans (hU₀_sub i)) hU'_room
    have hS₀_disj_bi : Disjoint S₀ (ℳ'.biUnion id) := by
      rw [Finset.disjoint_left]
      intro v hvS hvM
      obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hvM
      obtain ⟨i, -, hvi⟩ := mem_biUnion.mp (hℳ'_sub T hT hvT)
      exact (mem_sdiff.mp hvi).2 hvS
    have hS₀_notMem : S₀ ∉ ℳ' := fun hmem ↦ by
      obtain ⟨v, hv⟩ := card_pos.mp (hS₀_card.symm ▸ hh)
      exact Finset.disjoint_left.mp hS₀_disj_bi hv (mem_biUnion.mpr ⟨S₀, hmem, hv⟩)
    refine ⟨insert S₀ ℳ', U₁, ?_, ?_, ?_, fun i ↦ (hU₁_sub i).trans sdiff_subset, ?_, ?_, ?_⟩
    · rw [coe_insert]
      exact (Set.pairwiseDisjoint_insert_of_notMem hS₀_notMem).mpr
        ⟨hℳ'_disj, fun T hT ↦ hS₀_disj_bi.mono_right (subset_biUnion_of_mem id hT)⟩
    · intro S hS
      rcases mem_insert.mp hS with rfl | hS
      · exact ⟨f, by ext v; simp [S₀]⟩
      · exact hℳ'_copy S hS
    · intro S hS
      rcases mem_insert.mp hS with rfl | hS
      · exact hS₀_sub
      · refine (hℳ'_sub S hS).trans (biUnion_subset.mpr fun i hi ↦ ?_)
        exact sdiff_subset.trans (subset_biUnion_of_mem U₀ hi)
    · intro i
      rw [biUnion_insert, id_eq, disjoint_union_right]
      exact ⟨disjoint_sdiff_self_left.mono_left (hU₁_sub i), hU₁_disj i⟩
    · intro i
      rw [hU₁_card i, hU'_card i, Nat.sub_sub, Nat.succ_mul]
      ring_nf
    · rw [biUnion_insert, id_eq, card_union_of_disjoint hS₀_disj_bi, hS₀_card, hℳ'_card,
        Nat.succ_mul]
      ring
end CopyExtraction

/-! ### Section 2: Cyclic `(r - 1)`-Block Extraction on Rooted Cliques -/
section CyclicBlock
variable {V : Type*} [DecidableEq V]

/-- Cyclic permutation of `Fin r` fixing `0` and shifting nonzero indices by `a` modulo `r - 1`. -/
private def cyclicShiftEquiv {r : ℕ} (hr : 2 ≤ r) (a : Fin (r - 1)) : Fin r ≃ Fin r where
  toFun j := if hj : j.val = 0 then ⟨0, by omega⟩
    else ⟨1 + (j.val - 1 + a.val) % (r - 1),
      by have := Nat.mod_lt (j.val - 1 + a.val) (by omega : 0 < r - 1); omega⟩
  invFun j := if hj : j.val = 0 then ⟨0, by omega⟩
    else ⟨1 + (j.val - 1 + (r - 1 - a.val)) % (r - 1),
      by have := Nat.mod_lt (j.val - 1 + (r - 1 - a.val)) (by omega : 0 < r - 1); omega⟩
  left_inv j := by
    ext; by_cases hj : j.val = 0
    · simp [hj]
    · have hnz : 1 + (j.val - 1 + a.val) % (r - 1) ≠ 0 := by omega
      simp only [dite_eq_right hj, dite_eq_right hnz]
      have hsub : 1 + (j.val - 1 + a.val) % (r - 1) - 1 = (j.val - 1 + a.val) % (r - 1) := by omega
      have hadd : j.val - 1 + a.val + (r - 1 - a.val) = (j.val - 1) + (r - 1) := by omega
      rw [hsub, Nat.mod_add_mod, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv j := by
    ext; by_cases hj : j.val = 0
    · simp [hj]
    · have hnz : 1 + (j.val - 1 + (r - 1 - a.val)) % (r - 1) ≠ 0 := by omega
      simp only [dite_eq_right hj, dite_eq_right hnz]
      have hsub : 1 + (j.val - 1 + (r - 1 - a.val)) % (r - 1) - 1 =
          (j.val - 1 + (r - 1 - a.val)) % (r - 1) := by omega
      have hadd : j.val - 1 + (r - 1 - a.val) + a.val = (j.val - 1) + (r - 1) := by omega
      rw [hsub, Nat.mod_add_mod, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

private lemma cyclicShiftEquiv_zero {r : ℕ} (hr : 2 ≤ r) (a : Fin (r - 1)) :
    cyclicShiftEquiv hr a ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [cyclicShiftEquiv]

private lemma sum_cyclicShiftEquiv_symm {r : ℕ} (hr : 2 ≤ r) (f : Fin r → ℕ)
    {i : Fin r} (hi : i ≠ ⟨0, by omega⟩) :
    ∑ a : Fin (r - 1), f ((cyclicShiftEquiv hr a).symm i) =
      ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, f j := by
  set k : ℕ := r - 1
  have hi0 : i.val ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
  refine sum_bij (fun a _ ↦ (cyclicShiftEquiv hr a).symm i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _
    refine mem_erase.mpr ⟨fun h0 ↦ hi ?_, mem_univ _⟩
    have := congrArg (cyclicShiftEquiv hr a) h0
    rwa [Equiv.apply_symm_apply, cyclicShiftEquiv_zero] at this
  · intro a₁ _ a₂ _ heq
    have hval := congrArg Fin.val heq
    simp only [cyclicShiftEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hi0] at hval
    have hmod : (i.val - 1 + (k - a₁.val)) % k = (i.val - 1 + (k - a₂.val)) % k := by
        dsimp only [k]; omega
    have hrew : ∀ a : Fin k, (i.val - 1 + (k - a.val)) % k =
        if i.val - 1 < a.val then i.val - 1 + k - a.val else i.val - 1 - a.val := fun a ↦ by
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have : i.val - 1 + (k - a.val) = (i.val - 1 - a.val) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hrew a₁, hrew a₂] at hmod
    ext; split_ifs at hmod <;> omega
  · intro j hj
    have hj0 : j.val ≠ 0 := fun h0 ↦ (mem_erase.mp hj).1 (Fin.ext h0)
    let aVal : ℕ := (i.val - 1 + (k - (j.val - 1))) % k
    refine ⟨⟨aVal, Nat.mod_lt _ (by omega)⟩, mem_univ _, ?_⟩
    apply (cyclicShiftEquiv hr ⟨aVal, Nat.mod_lt _ (by omega)⟩).injective
    rw [Equiv.apply_symm_apply]
    ext
    simp only [cyclicShiftEquiv, Equiv.coe_fn_mk, dite_eq_right hj0]
    have hadd : j.val - 1 + (i.val - 1 + (k - (j.val - 1))) = (i.val - 1) + k := by omega
    have hmod : (j.val - 1 + aVal) % k = i.val - 1 := by
      dsimp only [aVal]; rw [Nat.add_mod_mod, hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega

/-- Extracting `N` cyclic `(r - 1)`-copy blocks of `H` inside an `r`-clique of clusters
`C : Fin r → Finset V` (root `0` loses `N * (r - 1) * σ`, each other cluster loses `N * (h - σ)`).
-/
private lemma extract_cyclic_blocks_in_clique {h r : ℕ} (hh : 1 ≤ h) (hr : 2 ≤ r)
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c₀ : H.Coloring (Fin r)) {σ : ℕ}
    (hσ₀ : #(Finset.univ.filter fun u : Fin h ↦ c₀ u = ⟨0, by omega⟩) = σ)
    (C : Fin r → Finset V) (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {m : ℕ} (hC_card : ∀ i : Fin r, #(C i) = m)
    {ε₁ d α : ℝ} (hα : 0 < α) (hd : 0 < d) (hε₁_le_α : 2 * ε₁ ≤ α)
    (hε₁_le_d : 2 * ε₁ ≤ d / 2)
    (hC_unif : ∀ i j : Fin r, i ≠ j → G.IsUniform (2 * ε₁) (C i) (C j))
    (hC_dens : ∀ i j : Fin r, i ≠ j → d ≤ (G.edgeDensity (C i) (C j) : ℝ))
    (hε_count : (#H.edgeFinset : ℝ) * (2 * (2 * ε₁) / α) ≤ (1 / 4) * (d / 2) ^ (#H.edgeFinset))
    (s : ℕ) (hs : 1 ≤ s) (hs_ge : α * (m : ℝ) ≤ (s : ℝ))
    (hs_large : ((h * h : ℕ) : ℝ) < (1 / 4) * (d / 2) ^ (#H.edgeFinset) * (s : ℝ))
    (U₀ : Fin r → Finset V) (hU₀_sub : ∀ i : Fin r, U₀ i ⊆ C i)
    (N : ℕ)
    (hroom_root : s + N * ((r - 1) * σ) ≤ #(U₀ ⟨0, by omega⟩))
    (hroom_rest : ∀ i : Fin r, i ≠ ⟨0, by omega⟩ → s + N * (h - σ) ≤ #(U₀ i)) :
    ∃ (ℳ : Finset (Finset V)) (U₁ : Fin r → Finset V),
      (ℳ : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ S ∈ ℳ, ∃ f : H.Copy G, Set.range f = (S : Set V)) ∧
      (∀ S ∈ ℳ, S ⊆ Finset.univ.biUnion U₀) ∧
      (∀ i : Fin r, U₁ i ⊆ U₀ i) ∧
      (∀ i : Fin r, Disjoint (U₁ i) (ℳ.biUnion id)) ∧
      #(U₁ ⟨0, by omega⟩) = #(U₀ ⟨0, by omega⟩) - N * ((r - 1) * σ) ∧
      (∀ i : Fin r, i ≠ ⟨0, by omega⟩ → #(U₁ i) = #(U₀ i) - N * (h - σ)) ∧
      #(ℳ.biUnion id) = N * ((r - 1) * h) := by
  classical
  set k : ℕ := r - 1
  let i0 : Fin r := ⟨0, by omega⟩
  let π : Fin k → Fin r ≃ Fin r := cyclicShiftEquiv hr
  let cSize : Fin r → ℕ := fun j ↦ #(Finset.univ.filter fun u : Fin h ↦ c₀ u = j)
  have hcSize0 : cSize i0 = σ := hσ₀
  have hcSize_rest : ∑ j ∈ Finset.univ.erase i0, cSize j = h - σ := by
    have hsum : ∑ j : Fin r, cSize j = h := by
      simpa [cSize] using (card_eq_sum_card_fiberwise (f := c₀) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ mem_univ _)).symm
    have hsplit := add_sum_erase Finset.univ cSize (mem_univ i0)
    rw [hcSize0, hsum] at hsplit; omega
  have hshift_size : ∀ (a : Fin k) (i : Fin r),
      #(Finset.univ.filter fun u : Fin h ↦ (H.recolorOfEquiv (π a) c₀) u = i) =
        cSize ((π a).symm i) := fun a i ↦ by
    dsimp only [cSize]; congr 1; ext u
    simp only [mem_filter, mem_univ, true_and]
    exact (Equiv.eq_symm_apply (π a)).symm
  have hsum0 : ∑ a : Fin k, cSize ((π a).symm i0) = k * σ := by
    have hcongr : ∀ a : Fin k, cSize ((π a).symm i0) = σ := fun a ↦ by
      have : (π a).symm i0 = i0 := (Equiv.symm_apply_eq (π a)).mpr (cyclicShiftEquiv_zero hr a).symm
      rw [this, hcSize0]
    simp_rw [hcongr]; rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_shift : ∀ i : Fin r, i ≠ i0 → ∑ a : Fin k, cSize ((π a).symm i) = h - σ :=
    fun i hi ↦ (sum_cyclicShiftEquiv_symm hr cSize hi).trans hcSize_rest
  suffices hstep : ∀ t : ℕ, t ≤ k →
      ∃ (ℳ : Finset (Finset V)) (U₁ : Fin r → Finset V),
        (ℳ : Set (Finset V)).PairwiseDisjoint id ∧
        (∀ S ∈ ℳ, ∃ f : H.Copy G, Set.range f = (S : Set V)) ∧
        (∀ S ∈ ℳ, S ⊆ Finset.univ.biUnion U₀) ∧
        (∀ i : Fin r, U₁ i ⊆ U₀ i) ∧
        (∀ i : Fin r, Disjoint (U₁ i) (ℳ.biUnion id)) ∧
        (∀ i : Fin r, #(U₁ i) = #(U₀ i) -
          N * ∑ a ∈ (Finset.univ : Finset (Fin k)).filter (fun a ↦ a.val < t),
            cSize ((π a).symm i)) ∧
        #(ℳ.biUnion id) = t * (N * h) by
    obtain ⟨ℳ, U₁, hdisj, hcopy, hsub, hU₁_sub, hU₁_disj, hU₁_card, hMcard⟩ := hstep k le_rfl
    have hfilt : (Finset.univ : Finset (Fin k)).filter (fun a ↦ a.val < k) = Finset.univ :=
      filter_true_of_mem fun a _ ↦ a.isLt
    refine ⟨ℳ, U₁, hdisj, hcopy, hsub, hU₁_sub, hU₁_disj,
      by rw [hU₁_card i0, hfilt, hsum0], fun i hi ↦ by rw [hU₁_card i, hfilt, hsum_shift i hi],
      by rw [hMcard]; ring⟩
  intro t ht
  induction t with
  | zero =>
    refine ⟨∅, U₀, by simp, by simp, by simp, fun _ ↦ Subset.rfl, by simp,
      fun _ ↦ by simp, by simp⟩
  | succ t iht =>
    obtain ⟨ℳ₁, U₁, hℳ₁_disj, hℳ₁_copy, hℳ₁_sub, hU₁_sub, hU₁_disj, hU₁_card, hℳ₁_card⟩ :=
      iht (by omega)
    let a : Fin k := ⟨t, ht⟩
    have ha_notMem : a ∉ (Finset.univ : Finset (Fin k)).filter (fun b ↦ b.val < t) := by simp [a]
    have hroom_a : ∀ i : Fin r, s + N * cSize ((π a).symm i) ≤ #(U₁ i) := fun i ↦ by
      rw [hU₁_card i]
      have hsum_le :
          (∑ b ∈ (Finset.univ : Finset (Fin k)).filter (fun b ↦ b.val < t), cSize ((π b).symm i)) +
            cSize ((π a).symm i) ≤ ∑ b : Fin k, cSize ((π b).symm i) := by
        have hins := sum_insert (f := fun b : Fin k ↦ cSize ((π b).symm i)) ha_notMem
        rw [add_comm, ← hins]
        exact sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      by_cases hi : i = i0
      · subst hi
        have htot := Nat.mul_le_mul_left N (hsum0 ▸ hsum_le)
        rw [Nat.mul_add] at htot
        have hrr : s + N * (k * σ) ≤ #(U₀ i0) := hroom_root
        omega
      · have htot := Nat.mul_le_mul_left N ((hsum_shift i hi) ▸ hsum_le)
        rw [Nat.mul_add] at htot; have := hroom_rest i hi; omega
    obtain ⟨ℳ₂, U₂, hℳ₂_disj, hℳ₂_copy, hℳ₂_sub, hU₂_sub, hU₂_disj, hU₂_card, hℳ₂_card⟩ :=
      extract_disjoint_copies_in_clique hh H G (H.recolorOfEquiv (π a) c₀) C hC_disj hC_card
        hα hd hε₁_le_α hε₁_le_d hC_unif hC_dens hε_count s hs hs_ge hs_large U₁
        (fun i ↦ (hU₁_sub i).trans (hU₀_sub i)) (fun i ↦ cSize ((π a).symm i))
        (fun i ↦ hshift_size a i) N hroom_a
    have hbi_disj : Disjoint (ℳ₁.biUnion id) (ℳ₂.biUnion id) := by
      rw [Finset.disjoint_right]
      intro v hv2 hv1
      obtain ⟨T, hT, hvT⟩ := mem_biUnion.mp hv2
      obtain ⟨i, -, hvi⟩ := mem_biUnion.mp (hℳ₂_sub T hT hvT)
      exact Finset.disjoint_left.mp (hU₁_disj i) hvi hv1
    have hfilt_succ : (Finset.univ : Finset (Fin k)).filter (fun b ↦ b.val < t + 1) =
        insert a ((Finset.univ : Finset (Fin k)).filter (fun b ↦ b.val < t)) := by
      ext b; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, a]; omega
    refine ⟨ℳ₁ ∪ ℳ₂, U₂, ?_, ?_, ?_, fun i ↦ (hU₂_sub i).trans (hU₁_sub i), ?_, ?_, ?_⟩
    · rw [coe_union]
      exact hℳ₁_disj.union hℳ₂_disj fun S hS T hT _ ↦
        hbi_disj.mono (subset_biUnion_of_mem id hS) (subset_biUnion_of_mem id hT)
    · intro S hS
      rcases mem_union.mp hS with hS | hS
      · exact hℳ₁_copy S hS
      · exact hℳ₂_copy S hS
    · intro S hS
      rcases mem_union.mp hS with hS | hS
      · exact hℳ₁_sub S hS
      · refine (hℳ₂_sub S hS).trans (biUnion_subset.mpr fun i hi ↦ ?_)
        exact (hU₁_sub i).trans (subset_biUnion_of_mem U₀ hi)
    · intro i
      rw [union_biUnion, disjoint_union_right]
      exact ⟨(hU₁_disj i).mono_left (hU₂_sub i), hU₂_disj i⟩
    · intro i
      rw [hU₂_card i, hU₁_card i, Nat.sub_sub, hfilt_succ, sum_insert ha_notMem, Nat.mul_add,
        add_comm]
    · rw [union_biUnion, card_union_of_disjoint hbi_disj, hℳ₁_card, hℳ₂_card]; ring
end CyclicBlock

/-! ### Section 3: Reduced Graph Extraction from Szemerédi's Regularity Lemma -/
section ReducedGraphExtraction

/-- Trimming at most `1` vertex from each side of an `ε₁`-uniform pair `(A, B)` of sizes
in `[m, m + 1]` (with `2 / ε₁ ≤ m` and `ε₁ ≤ 1 / 4`) yields a `(2 * ε₁)`-uniform pair whose density
drops by at most `ε₁`. -/
private lemma isUniform_and_density_of_trim {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B A' B' : Finset V} {m : ℕ} {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hε₁_le : ε₁ ≤ 1 / 4) (hm : (2 : ℝ) / ε₁ ≤ (m : ℝ))
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hAc : #A' = m) (hBc : #B' = m)
    (hA_le : #A ≤ m + 1) (hB_le : #B ≤ m + 1)
    (hunif : G.IsUniform ε₁ A B) :
    G.IsUniform (2 * ε₁) A' B' ∧
      (G.edgeDensity A B : ℝ) - ε₁ ≤ (G.edgeDensity A' B' : ℝ) := by
  have h2m : (2 : ℝ) ≤ ε₁ * (m : ℝ) := by
    rw [div_le_iff₀ hε₁] at hm; linarith
  have hm8 : (8 : ℝ) ≤ (m : ℝ) := by
    have : (8 : ℝ) ≤ (2 : ℝ) / ε₁ := by rw [le_div_iff₀ hε₁]; linarith
    linarith
  have hratio : ∀ X X' : Finset V, #X' = m → #X ≤ m + 1 →
      (1 - ε₁ / 2) * (#X : ℝ) ≤ (#X' : ℝ) ∧ (#X : ℝ) ≤ 2 * (#X' : ℝ) := fun X X' hXc hXl ↦ by
    have hXr : (#X : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hXl
    rw [hXc]
    refine ⟨?_, by linarith⟩
    have hmul : (1 - ε₁ / 2) * ((m : ℝ) + 1) ≤ (m : ℝ) := by
      have : (ε₁ / 2) * (m : ℝ) ≥ 1 := by linarith
      have : (ε₁ / 2) * 1 ≥ 0 := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left hXr (by linarith)).trans hmul
  have ⟨hrA, h2A⟩ := hratio A A' hAc hA_le
  have ⟨hrB, h2B⟩ := hratio B B' hBc hB_le
  have hdens := edgeDensity_sub_le_of_isUniform hunif hA' hB' (by linarith) hrA hrB
  refine ⟨fun s' hs' t' ht' hs'_card ht'_card ↦ ?_, hdens⟩
  have hs'_A : (#A : ℝ) * ε₁ ≤ (#s' : ℝ) :=
    (mul_le_mul_of_nonneg_right h2A hε₁.le).trans (by linarith)
  have ht'_B : (#B : ℝ) * ε₁ ≤ (#t' : ℝ) :=
    (mul_le_mul_of_nonneg_right h2B hε₁.le).trans (by linarith)
  have hA'_A : (#A : ℝ) * ε₁ ≤ (#A' : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : ε₁ ≤ 1 - ε₁ / 2) (Nat.cast_nonneg #A)
    linarith
  have hB'_B : (#B : ℝ) * ε₁ ≤ (#B' : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : ε₁ ≤ 1 - ε₁ / 2) (Nat.cast_nonneg #B)
    linarith
  have h1 := hunif (hs'.trans hA') (ht'.trans hB') hs'_A ht'_B
  have h2 := hunif hA' hB' hA'_A hB'_B
  calc |(G.edgeDensity s' t' : ℝ) - (G.edgeDensity A' B' : ℝ)|
      ≤ |(G.edgeDensity s' t' : ℝ) - (G.edgeDensity A B : ℝ)| +
          |(G.edgeDensity A B : ℝ) - (G.edgeDensity A' B' : ℝ)| := abs_sub_le _ _ _
    _ = |(G.edgeDensity s' t' : ℝ) - (G.edgeDensity A B : ℝ)| +
          |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| := by
        rw [abs_sub_comm (G.edgeDensity A B : ℝ)]
    _ < ε₁ + ε₁ := add_lt_add h1 h2
    _ = 2 * ε₁ := by ring

/-- Partition-based degree sum identity: for any part `A` and any `Finpartition (univ : Finset V)`,
`∑ v ∈ A, G.degree v = ∑ B ∈ P.parts, #(G.interedges A B)`. -/
private lemma sum_degree_eq_sum_interedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (Finset.univ : Finset V))
    (A : Finset V) :
    ∑ v ∈ A, G.degree v = ∑ B ∈ P.parts, #(G.interedges A B) := by
  have hpart_v : ∀ v : V, G.degree v = ∑ B ∈ P.parts, #(B.filter fun w ↦ G.Adj v w) := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]
    have hbi : G.neighborFinset v = P.parts.biUnion fun B ↦ B.filter fun w ↦ G.Adj v w := by
      ext w; simp only [mem_neighborFinset, mem_biUnion, mem_filter]
      refine ⟨fun hadj ↦ ?_, fun ⟨_, _, _, hadj⟩ ↦ hadj⟩
      obtain ⟨B, hB, hwB⟩ := P.exists_mem (mem_univ w); exact ⟨B, hB, hwB, hadj⟩
    rw [hbi, card_biUnion]
    exact fun _ hB₁ _ hB₂ hne ↦
      (P.disjoint hB₁ hB₂ hne).mono (filter_subset _ _) (filter_subset _ _)
  simp_rw [hpart_v]; rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ ?_
  have hinter : G.interedges A B =
      A.biUnion fun v ↦ (B.filter fun w ↦ G.Adj v w).image fun w ↦ (v, w) := by
    ext ⟨v, w⟩; simp only [mem_interedges_iff, mem_biUnion, mem_image, mem_filter, Prod.mk.injEq]
    exact ⟨fun ⟨hv, hw, hadj⟩ ↦ ⟨v, hv, w, ⟨hw, hadj⟩, rfl, rfl⟩,
      fun ⟨_, hv, _, ⟨hw, hadj⟩, h1, h2⟩ ↦ ⟨h1 ▸ hv, h2 ▸ hw, h1 ▸ h2 ▸ hadj⟩⟩
  rw [hinter, card_biUnion]
  · exact sum_congr rfl fun _ _ ↦ (card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
  · intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨_, _, rfl⟩ := mem_image.mp hp1; obtain ⟨_, _, h2⟩ := mem_image.mp hp2
    exact hne (Prod.mk.inj h2).1.symm

/-- Constructing a clean reduced graph `R` on a surviving family of equal-sized pairwise-disjoint
clusters `C : Fin M' → Finset (Fin n)` from an `ε₁`-uniform equipartition of `G` with minimum
degree `δ(G) ≥ γ * n`. -/
private lemma exists_clean_reduced_graph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {γ d ε₁ : ℝ} (hd : 0 < d) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1 / 16)
    (hsqrt_le : 4 * Real.sqrt ε₁ ≤ d) (hdeg : γ * (n : ℝ) ≤ (G.minDegree : ℝ))
    (l₀ : ℕ) (hl₀_ge : (4 : ℝ) / d ≤ (l₀ : ℝ))
    (hn : max (SzemerediRegularity.bound ε₁ l₀ * (⌈(2 : ℝ) / ε₁⌉₊ + 1)) l₀ ≤ n) :
    ∃ (M' m : ℕ) (C : Fin M' → Finset (Fin n)) (R : SimpleGraph (Fin M')),
      0 < M' ∧ M' ≤ SzemerediRegularity.bound ε₁ l₀ ∧
      (1 - 2 * Real.sqrt ε₁) * (n : ℝ) ≤ ((M' * m : ℕ) : ℝ) ∧
      ((2 : ℝ) / ε₁ ≤ (m : ℝ)) ∧
      (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧
      (∀ i : Fin M', #(C i) = m) ∧
      (∀ i j : Fin M', R.Adj i j →
        G.IsUniform (2 * ε₁) (C i) (C j) ∧ d ≤ (G.edgeDensity (C i) (C j) : ℝ)) ∧
      ∀ [DecidableRel R.Adj],
        (γ - 4 * d) * (M' : ℝ) ≤ (R.minDegree : ℝ) := by
  classical
  obtain ⟨P, hP_eq, hP_lb, hP_ub, hP_unif⟩ :=
    szemeredi_regularity G hε₁ (by simpa using (le_max_right _ _).trans hn)
  set M : ℕ := #P.parts
  have hl₀_pos : 0 < l₀ := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl₀_ge)
  have hM_pos : 0 < M := lt_of_lt_of_le hl₀_pos hP_lb
  set m : ℕ := n / M
  have hm_ge : (2 : ℝ) / ε₁ ≤ (m : ℝ) := by
    have hmul : M * (⌈(2 : ℝ) / ε₁⌉₊ + 1) ≤ n :=
      (Nat.mul_le_mul_right _ hP_ub).trans ((le_max_left _ _).trans hn)
    have hceil : ⌈(2 : ℝ) / ε₁⌉₊ + 1 ≤ m :=
      (Nat.le_div_iff_mul_le hM_pos).mpr (by simpa [mul_comm] using hmul)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hm_pos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm_ge)
  have hsqrt_le_quarter : Real.sqrt ε₁ ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hε₁_le_sqrt : ε₁ ≤ Real.sqrt ε₁ := by
    have hsq : Real.sqrt ε₁ * Real.sqrt ε₁ = ε₁ := Real.mul_self_sqrt hε₁.le
    calc ε₁ = Real.sqrt ε₁ * Real.sqrt ε₁ := hsq.symm
      _ ≤ 1 * Real.sqrt ε₁ :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg ε₁)
      _ = Real.sqrt ε₁ := one_mul _
  -- Count irregular incident pairs for each part `A ∈ P.parts` and drop bad parts.
  let badDeg : Finset (Fin n) → ℕ := fun A ↦
    #(P.parts.filter fun B ↦ A ≠ B ∧ ¬ G.IsUniform ε₁ A B)
  let goodParts : Finset (Finset (Fin n)) :=
    P.parts.filter fun A ↦ (badDeg A : ℝ) ≤ Real.sqrt ε₁ * (M : ℝ)
  set badParts : Finset (Finset (Fin n)) :=
    P.parts.filter fun A ↦ ¬ ((badDeg A : ℝ) ≤ Real.sqrt ε₁ * (M : ℝ))
  have hsum_bad : ∑ A ∈ P.parts, badDeg A = #(P.nonUniforms G ε₁) := by
    have hbi : P.nonUniforms G ε₁ =
        P.parts.biUnion fun A ↦
          (P.parts.filter fun B ↦ A ≠ B ∧ ¬ G.IsUniform ε₁ A B).image fun B ↦ (A, B) := by
      ext ⟨A, B⟩
      simp only [Finpartition.mk_mem_nonUniforms, mem_biUnion, mem_image, mem_filter, Prod.mk.injEq]
      exact ⟨fun ⟨hA, hB, hne, hnu⟩ ↦ ⟨A, hA, B, ⟨hB, hne, hnu⟩, rfl, rfl⟩,
        fun ⟨_, hA, _, ⟨hB, hne, hnu⟩, h1, h2⟩ ↦ ⟨h1 ▸ hA, h2 ▸ hB, h1 ▸ h2 ▸ hne, h1 ▸ h2 ▸ hnu⟩⟩
    rw [hbi, card_biUnion]
    · exact sum_congr rfl fun _ _ ↦ (card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).symm
    · intro _ _ _ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp1; obtain ⟨_, _, h2⟩ := mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
  have hbad_card : (#badParts : ℝ) ≤ Real.sqrt ε₁ * (M : ℝ) := by
    have hmarkov : (#badParts : ℝ) * (Real.sqrt ε₁ * (M : ℝ)) ≤ ∑ A ∈ P.parts, (badDeg A : ℝ) :=
      calc (#badParts : ℝ) * (Real.sqrt ε₁ * (M : ℝ))
          = ∑ _A ∈ badParts, Real.sqrt ε₁ * (M : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ badParts, (badDeg A : ℝ) :=
            sum_le_sum fun A hA ↦ (not_le.mp (mem_filter.mp hA).2).le
        _ ≤ ∑ A ∈ P.parts, (badDeg A : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
    have hnonu : (∑ A ∈ P.parts, (badDeg A : ℝ)) ≤ (M : ℝ) * (M : ℝ) * ε₁ := by
      rw [← Nat.cast_sum, hsum_bad]
      have h2 : ((M * (M - 1) : ℕ) : ℝ) ≤ (M : ℝ) * (M : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left M (Nat.sub_le M 1)
      exact hP_unif.trans (mul_le_mul_of_nonneg_right h2 hε₁.le)
    have hbound : (#badParts : ℝ) * (Real.sqrt ε₁ * (M : ℝ)) ≤
        (Real.sqrt ε₁ * (M : ℝ)) * (Real.sqrt ε₁ * (M : ℝ)) := by
      have hsq : Real.sqrt ε₁ * Real.sqrt ε₁ = ε₁ := Real.mul_self_sqrt hε₁.le
      calc (#badParts : ℝ) * (Real.sqrt ε₁ * (M : ℝ))
          ≤ (M : ℝ) * (M : ℝ) * ε₁ := hmarkov.trans hnonu
        _ = (M : ℝ) * (M : ℝ) * (Real.sqrt ε₁ * Real.sqrt ε₁) := by rw [hsq]
        _ = (Real.sqrt ε₁ * (M : ℝ)) * (Real.sqrt ε₁ * (M : ℝ)) := by ring
    exact le_of_mul_le_mul_right hbound
      (mul_pos (Real.sqrt_pos.mpr hε₁) (Nat.cast_pos.mpr hM_pos))
  set M' : ℕ := #goodParts
  have hgood_card : (1 - Real.sqrt ε₁) * (M : ℝ) ≤ (M' : ℝ) := by
    have hadd : (#goodParts : ℝ) + (#badParts : ℝ) = (M : ℝ) := by
      exact_mod_cast card_filter_add_card_filter_not _
    linarith
  have hM'_pos : 0 < M' := Nat.cast_pos.mp
    (lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr hM_pos)) hgood_card)
  have hM'_le_M : M' ≤ M := card_le_card (filter_subset _ _)
  let eGood : Fin M' ≃ {A // A ∈ goodParts} := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let orig : Fin M' → Finset (Fin n) := fun i ↦ (eGood i).val
  have horig_mem_good : ∀ i : Fin M', orig i ∈ goodParts := fun i ↦ (eGood i).property
  have horig_mem_P : ∀ i : Fin M', orig i ∈ P.parts := fun i ↦
    (mem_filter.mp (horig_mem_good i)).1
  have horig_inj : Injective orig := fun i j h ↦ eGood.injective (Subtype.ext h)
  have horig_ge : ∀ i : Fin M', m ≤ #(orig i) := fun i ↦ by
    simpa [m, M] using hP_eq.average_le_card_part (horig_mem_P i)
  have horig_le : ∀ i : Fin M', #(orig i) ≤ m + 1 := fun i ↦ by
    simpa [m, M] using hP_eq.card_part_le_average_add_one (horig_mem_P i)
  let C : Fin M' → Finset (Fin n) := fun i ↦ (exists_subset_card_eq (horig_ge i)).choose
  have hC_sub : ∀ i : Fin M', C i ⊆ orig i := fun i ↦
    (exists_subset_card_eq (horig_ge i)).choose_spec.1
  have hC_card : ∀ i : Fin M', #(C i) = m := fun i ↦
    (exists_subset_card_eq (horig_ge i)).choose_spec.2
  have hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j) := fun i j hij ↦
    (P.disjoint (horig_mem_P i) (horig_mem_P j) (horig_inj.ne hij)).mono (hC_sub i) (hC_sub j)
  let R : SimpleGraph (Fin M') :=
    { Adj := fun i j ↦ i ≠ j ∧ G.IsUniform ε₁ (orig i) (orig j) ∧
        d + ε₁ ≤ (G.edgeDensity (orig i) (orig j) : ℝ)
      symm := ⟨fun i j ⟨hne, hu, hd'⟩ ↦ ⟨hne.symm, hu.symm, by rwa [G.edgeDensity_comm]⟩⟩
      loopless := ⟨fun i h ↦ h.1 rfl⟩ }
  have hcov : (1 - 2 * Real.sqrt ε₁) * (n : ℝ) ≤ ((M' * m : ℕ) : ℝ) := by
    have hn_le : (n : ℝ) ≤ (M : ℝ) * ((m : ℝ) + 1) := by
      have hdiv : n < M * (m + 1) := by
        have hlt := Nat.lt_div_mul_add hM_pos (a := n)
        dsimp only [m]
        rw [Nat.mul_add, mul_one, mul_comm M (n / M)]; exact hlt
      exact_mod_cast hdiv.le
    have h2m : (2 : ℝ) ≤ ε₁ * (m : ℝ) := by rw [div_le_iff₀ hε₁] at hm_ge; linarith
    have hm_inv : (1 : ℝ) ≤ Real.sqrt ε₁ * (m : ℝ) :=
      calc (1 : ℝ) ≤ ε₁ * (m : ℝ) := by linarith
        _ ≤ Real.sqrt ε₁ * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hε₁_le_sqrt (Nat.cast_nonneg m)
    have hstep1 : (1 - 2 * Real.sqrt ε₁) * ((m : ℝ) + 1) ≤ (1 - Real.sqrt ε₁) * (m : ℝ) := by
      have hsq : 0 ≤ 2 * Real.sqrt ε₁ := by positivity
      linarith
    rw [Nat.cast_mul]
    calc (1 - 2 * Real.sqrt ε₁) * (n : ℝ)
        ≤ (1 - 2 * Real.sqrt ε₁) * ((M : ℝ) * ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hn_le (by linarith)
      _ = (M : ℝ) * ((1 - 2 * Real.sqrt ε₁) * ((m : ℝ) + 1)) := by ring
      _ ≤ (M : ℝ) * ((1 - Real.sqrt ε₁) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep1 (Nat.cast_nonneg M)
      _ = ((1 - Real.sqrt ε₁) * (M : ℝ)) * (m : ℝ) := by ring
      _ ≤ (M' : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hgood_card (Nat.cast_nonneg m)
  refine ⟨M', m, C, R, hM'_pos, hM'_le_M.trans hP_ub, hcov, hm_ge, hC_disj, hC_card, ?_, ?_⟩
  · intro i j hRij
    have htrim := isUniform_and_density_of_trim G hε₁ (by linarith) hm_ge
      (hC_sub i) (hC_sub j) (hC_card i) (hC_card j) (horig_le i) (horig_le j) hRij.2.1
    exact ⟨htrim.1, by linarith [hRij.2.2, htrim.2]⟩
  · intro instR
    have hdeg_i : ∀ i : Fin M', (γ - 4 * d) * (M' : ℝ) ≤ (R.degree i : ℝ) := by
      intro i
      have hsum_deg_lb : γ * (n : ℝ) * (#(orig i) : ℝ) ≤ ∑ v ∈ orig i, (G.degree v : ℝ) :=
        calc γ * (n : ℝ) * (#(orig i) : ℝ)
            = ∑ _v ∈ orig i, γ * (n : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ orig i, (G.degree v : ℝ) :=
              sum_le_sum fun v _ ↦ hdeg.trans (Nat.cast_le.mpr (G.minDegree_le_degree v))
      let nbrParts : Finset (Finset (Fin n)) := (R.neighborFinset i).image orig
      let badSet : Finset (Finset (Fin n)) :=
        nbrParts ∪ ({orig i} ∪ badParts ∪
          (P.parts.filter fun B ↦ orig i ≠ B ∧ ¬ G.IsUniform ε₁ (orig i) B))
      have hterm : ∀ B ∈ P.parts, (#(G.interedges (orig i) B) : ℝ) ≤
          (if B ∈ badSet then (#(orig i) : ℝ) * ((m : ℝ) + 1) else 0) +
            (d + ε₁) * (#(orig i) : ℝ) * (#B : ℝ) := by
        intro B hB
        have hB_le : (#B : ℝ) ≤ (m : ℝ) + 1 := by
          have h1 : #B ≤ m + 1 := by simpa [m, M] using hP_eq.card_part_le_average_add_one hB
          exact_mod_cast h1
        by_cases hmem : B ∈ badSet
        · rw [ite_eq_left hmem]
          have htriv : (#(G.interedges (orig i) B) : ℝ) ≤ (#(orig i) : ℝ) * (#B : ℝ) := by
            exact_mod_cast G.card_interedges_le_mul (orig i) B
          have hmul : (#(orig i) : ℝ) * (#B : ℝ) ≤ (#(orig i) : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _)
          have h0 : 0 ≤ (d + ε₁) * (#(orig i) : ℝ) * (#B : ℝ) := by positivity
          linarith
        · rw [ite_eq_right hmem, zero_add]
          have hnot_nbr : B ∉ nbrParts := fun h ↦ hmem (mem_union_left _ h)
          have hne : B ≠ orig i := fun h ↦
            hmem (mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_singleton.mpr h))))
          have hnot_bad : B ∉ badParts := fun h ↦
            hmem (mem_union_right _ (mem_union_left _ (mem_union_right _ h)))
          have hunif : G.IsUniform ε₁ (orig i) B := by
            by_contra hnu
            exact hmem (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hB, hne.symm, hnu⟩)))
          have hBgood : B ∈ goodParts := mem_filter.mpr
            ⟨hB, by by_contra h; exact hnot_bad (mem_filter.mpr ⟨hB, h⟩)⟩
          let j : Fin M' := eGood.symm ⟨B, hBgood⟩
          have hj_orig : orig j = B := by dsimp only [orig, j]; rw [Equiv.apply_symm_apply]
          have hdens_lt : (G.edgeDensity (orig i) B : ℝ) < d + ε₁ := by
            by_contra hge; push Not at hge
            have hij : i ≠ j := fun h ↦ hne (hj_orig ▸ congrArg orig h.symm)
            have hRadj : R.Adj i j := ⟨hij, hj_orig.symm ▸ hunif, hj_orig.symm ▸ hge⟩
            exact hnot_nbr (mem_image.mpr ⟨j, (mem_neighborFinset R i j).mpr hRadj, hj_orig⟩)
          have hB_pos : (0 : ℝ) < (#B : ℝ) := by
            have hBge : m ≤ #B := by simpa [m, M] using hP_eq.average_le_card_part hB
            exact Nat.cast_pos.mpr (lt_of_lt_of_le hm_pos hBge)
          have hA_pos : (0 : ℝ) < (#(orig i) : ℝ) :=
            Nat.cast_pos.mpr (lt_of_lt_of_le hm_pos (horig_ge i))
          have hcard_eq : (#(G.interedges (orig i) B) : ℝ) =
              (G.edgeDensity (orig i) B : ℝ) * ((#(orig i) : ℝ) * (#B : ℝ)) := by
            rw [G.edgeDensity_def]; push_cast
            exact (div_mul_cancel₀ _ (mul_ne_zero hA_pos.ne' hB_pos.ne')).symm
          rw [hcard_eq, mul_assoc]
          exact mul_le_mul_of_nonneg_right hdens_lt.le (by positivity)
      have hbadSet_card : #(P.parts.filter (· ∈ badSet)) ≤
          R.degree i + 1 + #badParts + badDeg (orig i) := by
        have h1 : #(P.parts.filter (· ∈ badSet)) ≤ #badSet :=
          card_le_card fun _ h ↦ (mem_filter.mp h).2
        have hnbr_card : #nbrParts = R.degree i := by
          rw [card_image_of_injective _ horig_inj, card_neighborFinset_eq_degree]
        have h2 := card_union_le nbrParts
          ({orig i} ∪ badParts ∪
            (P.parts.filter fun B ↦ orig i ≠ B ∧ ¬ G.IsUniform ε₁ (orig i) B))
        have h3 := card_union_le ({orig i} ∪ badParts)
          (P.parts.filter fun B ↦ orig i ≠ B ∧ ¬ G.IsUniform ε₁ (orig i) B)
        have h4 := card_union_le {orig i} badParts
        rw [card_singleton] at h4
        dsimp only [badSet, badDeg] at h1 h2 ⊢
        omega
      have hnon_nbr_bound :
          ∑ B ∈ P.parts, (#(G.interedges (orig i) B) : ℝ) ≤
            (#(orig i) : ℝ) * ((m : ℝ) + 1) *
              ((R.degree i : ℝ) + 1 + (#badParts : ℝ) + (badDeg (orig i) : ℝ)) +
            (d + ε₁) * (#(orig i) : ℝ) * (n : ℝ) := by
        calc ∑ B ∈ P.parts, (#(G.interedges (orig i) B) : ℝ)
            ≤ (∑ B ∈ P.parts, if B ∈ badSet then (#(orig i) : ℝ) * ((m : ℝ) + 1) else 0) +
                ∑ B ∈ P.parts, (d + ε₁) * (#(orig i) : ℝ) * (#B : ℝ) := by
              rw [← sum_add_distrib]; exact sum_le_sum hterm
          _ ≤ (#(orig i) : ℝ) * ((m : ℝ) + 1) *
                ((R.degree i : ℝ) + 1 + (#badParts : ℝ) + (badDeg (orig i) : ℝ)) +
              (d + ε₁) * (#(orig i) : ℝ) * (n : ℝ) := by
              refine add_le_add ?_ ?_
              · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact_mod_cast hbadSet_card
              · rw [← mul_sum]
                have hsumB : ∑ B ∈ P.parts, (#B : ℝ) = (n : ℝ) := by
                  rw [← Nat.cast_sum, P.sum_card_parts, card_univ, Fintype.card_fin]
                rw [hsumB]
      have horig_pos : (0 : ℝ) < (#(orig i) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le hm_pos (horig_ge i))
      have hsum_cast : ∑ v ∈ orig i, (G.degree v : ℝ) =
          ∑ B ∈ P.parts, (#(G.interedges (orig i) B) : ℝ) := by
        rw [← Nat.cast_sum, ← Nat.cast_sum, sum_degree_eq_sum_interedges]
      have hdiv_orig : (γ - (d + ε₁)) * (n : ℝ) ≤
          ((m : ℝ) + 1) * ((R.degree i : ℝ) + 1 + (#badParts : ℝ) + (badDeg (orig i) : ℝ)) := by
        refine le_of_mul_le_mul_left ?_ horig_pos
        linarith
      set K : ℝ := (R.degree i : ℝ) + 1 + (#badParts : ℝ) + (badDeg (orig i) : ℝ)
      have hbad_orig : (badDeg (orig i) : ℝ) ≤ Real.sqrt ε₁ * (M : ℝ) :=
        (mem_filter.mp (horig_mem_good i)).2
      have hK_le_3M : K ≤ 3 * (M : ℝ) := by
        have hdeg_le_M : (R.degree i : ℝ) ≤ (M : ℝ) := by
          have : R.degree i ≤ M' := (R.degree_lt_card_verts i).le.trans (by simp)
          exact_mod_cast this.trans hM'_le_M
        have h1M : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
        have hbad_le_M : (#badParts : ℝ) ≤ (1 / 4) * (M : ℝ) :=
          hbad_card.trans (mul_le_mul_of_nonneg_right hsqrt_le_quarter (Nat.cast_nonneg M))
        have horig_le_M : (badDeg (orig i) : ℝ) ≤ (1 / 4) * (M : ℝ) :=
          hbad_orig.trans (mul_le_mul_of_nonneg_right hsqrt_le_quarter (Nat.cast_nonneg M))
        dsimp only [K]; linarith
      have hm1_le : (m : ℝ) + 1 ≤ (1 + ε₁ / 2) * (m : ℝ) := by
        have h2m : (2 : ℝ) ≤ ε₁ * (m : ℝ) := by rw [div_le_iff₀ hε₁] at hm_ge; linarith
        linarith
      have hK_nonneg : 0 ≤ K := by dsimp only [K]; positivity
      have hrhs_le : ((m : ℝ) + 1) * K ≤ (m : ℝ) * (K + (ε₁ / 2) * (3 * (M : ℝ))) :=
        calc ((m : ℝ) + 1) * K
            ≤ ((1 + ε₁ / 2) * (m : ℝ)) * K := mul_le_mul_of_nonneg_right hm1_le hK_nonneg
          _ = (m : ℝ) * (K + (ε₁ / 2) * K) := by ring
          _ ≤ (m : ℝ) * (K + (ε₁ / 2) * (3 * (M : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg m)
              exact mul_le_mul_of_nonneg_left hK_le_3M (by positivity)
      have hstep : (γ - (d + ε₁)) * (M : ℝ) ≤ K + (ε₁ / 2) * (3 * (M : ℝ)) := by
        by_cases hpos : 0 ≤ γ - (d + ε₁)
        · have hn_ge_Mm : (M : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.mul_div_le n M
          have hmul : (m : ℝ) * ((γ - (d + ε₁)) * (M : ℝ)) ≤
              (m : ℝ) * (K + (ε₁ / 2) * (3 * (M : ℝ))) :=
            calc (m : ℝ) * ((γ - (d + ε₁)) * (M : ℝ))
                = (γ - (d + ε₁)) * ((M : ℝ) * (m : ℝ)) := by ring
              _ ≤ (γ - (d + ε₁)) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_Mm hpos
              _ ≤ ((m : ℝ) + 1) * K := hdiv_orig
              _ ≤ (m : ℝ) * (K + (ε₁ / 2) * (3 * (M : ℝ))) := hrhs_le
          exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hm_pos)
        · push Not at hpos
          have hlhs : (γ - (d + ε₁)) * (M : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hpos.le (Nat.cast_nonneg M)
          have hrhs : 0 ≤ K + (ε₁ / 2) * (3 * (M : ℝ)) := by positivity
          linarith
      have h1_le : (1 : ℝ) ≤ (d / 4) * (M : ℝ) := by
        have h4d : (4 : ℝ) / d ≤ (M : ℝ) := hl₀_ge.trans (Nat.cast_le.mpr hP_lb)
        rw [div_le_iff₀ hd] at h4d; linarith
      have hε₁_le_d : ε₁ ≤ d / 4 := by linarith
      have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have herr : (1 : ℝ) + (#badParts : ℝ) + (badDeg (orig i) : ℝ) +
          (ε₁ / 2) * (3 * (M : ℝ)) + ε₁ * (M : ℝ) ≤ (3 * d) * (M : ℝ) := by
        have h1 : (ε₁ / 2) * (3 * (M : ℝ)) + ε₁ * (M : ℝ) = (5 / 2) * ε₁ * (M : ℝ) := by ring
        have h2 : (5 / 2) * ε₁ * (M : ℝ) ≤ (5 / 8) * d * (M : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
        have h3 : (2 * Real.sqrt ε₁) * (M : ℝ) ≤ (d / 2) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
        linarith
      have hdeg_M : (γ - 4 * d) * (M : ℝ) ≤ (R.degree i : ℝ) := by
        dsimp only [K] at hstep; linarith
      by_cases hγ4d : 0 ≤ γ - 4 * d
      · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM'_le_M) hγ4d).trans hdeg_M
      · push Not at hγ4d
        exact (mul_nonpos_of_nonpos_of_nonneg hγ4d.le (Nat.cast_nonneg M')).trans
          (Nat.cast_nonneg _)
    have : Nonempty (Fin M') := Fin.pos_iff_nonempty.mp hM'_pos
    obtain ⟨i₀, hi₀⟩ := R.exists_minimal_degree_vertex
    rw [hi₀]; exact hdeg_i i₀
end ReducedGraphExtraction

/-! ### Section 4: Sequential Extraction Across a Finset of Rooted Cliques -/
section SequentialExtraction
variable {V : Type*} [DecidableEq V]

/-- Sequential extraction of `N p` cyclic `(r - 1)`-copy blocks for each rooted `r`-clique
`p ∈ S` of a reduced graph `R`, tracking remaining cluster sizes `U : Fin M' → Finset V`. -/
private lemma extract_across_rootedCliques {h r M' m : ℕ} (hh : 1 ≤ h) (hr : 2 ≤ r)
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c₀ : H.Coloring (Fin r)) {σ : ℕ}
    (hσ₀ : #(Finset.univ.filter fun u : Fin h ↦ c₀ u = ⟨0, by omega⟩) = σ)
    (C : Fin M' → Finset V) (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hC_card : ∀ i : Fin M', #(C i) = m)
    (R : SimpleGraph (Fin M')) [DecidableRel R.Adj]
    {ε₁ d α : ℝ} (hα : 0 < α) (hd : 0 < d) (hε₁_le_α : 2 * ε₁ ≤ α)
    (hε₁_le_d : 2 * ε₁ ≤ d / 2)
    (hR_prop : ∀ i j : Fin M', R.Adj i j →
      G.IsUniform (2 * ε₁) (C i) (C j) ∧ d ≤ (G.edgeDensity (C i) (C j) : ℝ))
    (hε_count : (#H.edgeFinset : ℝ) * (2 * (2 * ε₁) / α) ≤ (1 / 4) * (d / 2) ^ (#H.edgeFinset))
    (s : ℕ) (hs : 1 ≤ s) (hs_ge : α * (m : ℝ) ≤ (s : ℝ))
    (hs_large : ((h * h : ℕ) : ℝ) < (1 / 4) * (d / 2) ^ (#H.edgeFinset) * (s : ℝ))
    (S : Finset (Finset (Fin M') × Fin M')) (hS : S ⊆ R.rootedCliqueFinset r)
    (N : Finset (Fin M') × Fin M' → ℕ)
    (hload : ∀ v : Fin M',
      s + (∑ p ∈ S.filter (·.2 = v), N p * ((r - 1) * σ)) +
        (∑ p ∈ S.filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v), N p * (h - σ)) ≤ m) :
    ∃ (ℳ : Finset (Finset V)) (U : Fin M' → Finset V),
      (ℳ : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ T ∈ ℳ, ∃ f : H.Copy G, Set.range f = (T : Set V)) ∧
      (∀ v : Fin M', U v ⊆ C v) ∧
      (∀ v : Fin M', Disjoint (U v) (ℳ.biUnion id)) ∧
      (∀ v : Fin M', #(U v) = m -
        ((∑ p ∈ S.filter (·.2 = v), N p * ((r - 1) * σ)) +
          ∑ p ∈ S.filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v), N p * (h - σ))) ∧
      #(ℳ.biUnion id) = ∑ p ∈ S, N p * ((r - 1) * h) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, C, by simp, by simp, fun _ ↦ Subset.rfl, by simp, fun v ↦ by simp [hC_card v],
      by simp⟩
  | @insert p S hpS ih =>
    have hp_spec : R.IsNClique r p.1 ∧ p.2 ∈ p.1 :=
      (R.mem_rootedCliqueFinset r p).mp (hS (mem_insert_self p S))
    have hload_S : ∀ v : Fin M',
        s + (∑ q ∈ S.filter (·.2 = v), N q * ((r - 1) * σ)) +
          (∑ q ∈ S.filter (fun q ↦ v ∈ q.1 ∧ q.2 ≠ v), N q * (h - σ)) ≤ m := fun v ↦ by
      have h1 := sum_le_sum_of_subset_of_nonneg (f := fun q ↦ N q * ((r - 1) * σ))
        (filter_subset_filter (·.2 = v) (subset_insert p S)) fun _ _ _ ↦ Nat.zero_le _
      have h2 := sum_le_sum_of_subset_of_nonneg (f := fun q ↦ N q * (h - σ))
        (filter_subset_filter (fun q ↦ v ∈ q.1 ∧ q.2 ≠ v) (subset_insert p S))
        fun _ _ _ ↦ Nat.zero_le _
      have h3 := hload v; omega
    obtain ⟨ℳ₁, U₁, hℳ₁_disj, hℳ₁_copy, hU₁_sub, hU₁_disj, hU₁_card, hℳ₁_card⟩ :=
      ih ((subset_insert p S).trans hS) hload_S
    have hcard_erase : #(p.1.erase p.2) = r - 1 := by
      rw [card_erase_of_mem hp_spec.2, hp_spec.1.card_eq]
    let eRest : Fin (r - 1) ≃ {v // v ∈ p.1.erase p.2} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_erase])).symm
    let i0 : Fin r := ⟨0, by omega⟩
    let φ : Fin r → Fin M' := fun j ↦
      if hj : j.val = 0 then p.2 else (eRest ⟨j.val - 1, by omega⟩).val
    have hφ_zero : φ i0 = p.2 := by simp [φ, i0]
    have hφ_mem : ∀ j : Fin r, φ j ∈ p.1 := fun j ↦ by
      dsimp only [φ]; split_ifs with hj
      · exact hp_spec.2
      · exact mem_of_mem_erase (eRest ⟨j.val - 1, by omega⟩).property
    have hφ_ne_root : ∀ j : Fin r, j ≠ i0 → φ j ≠ p.2 := fun j hj ↦ by
      have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      dsimp only [φ]; rw [dite_eq_right hj0]
      exact (mem_erase.mp (eRest ⟨j.val - 1, by omega⟩).property).1
    have hφ_inj : Injective φ := fun a b hab ↦ by
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · exact Fin.ext (by omega)
      · exfalso
        have h1 : φ a = p.2 := by simp [φ, ha]
        rw [h1] at hab
        exact hφ_ne_root b (fun h ↦ hb (congrArg Fin.val h)) hab.symm
      · exfalso
        have h1 : φ b = p.2 := by simp [φ, hb]
        rw [h1] at hab
        exact hφ_ne_root a (fun h ↦ ha (congrArg Fin.val h)) hab
      · simp only [φ, dite_eq_right ha, dite_eq_right hb] at hab
        have hval := congrArg Fin.val (eRest.injective (Subtype.ext hab))
        dsimp only at hval; exact Fin.ext (by omega)
    have hφ_surj : ∀ v ∈ p.1, ∃ j : Fin r, φ j = v := fun v hv ↦ by
      by_cases hvp : v = p.2
      · exact ⟨i0, by rw [hφ_zero, hvp]⟩
      · let j' : Fin (r - 1) := eRest.symm ⟨v, mem_erase.mpr ⟨hvp, hv⟩⟩
        refine ⟨⟨j'.val + 1, by omega⟩, ?_⟩
        simp only [φ, dite_eq_right (by omega : j'.val + 1 ≠ 0)]
        have hsub : (⟨j'.val + 1 - 1, by omega⟩ : Fin (r - 1)) = j' := Fin.ext (by simp)
        rw [hsub]
        exact congrArg Subtype.val (eRest.apply_symm_apply ⟨v, mem_erase.mpr ⟨hvp, hv⟩⟩)
    have hroom_root : s + N p * ((r - 1) * σ) ≤ #(U₁ (φ i0)) := by
      rw [hφ_zero, hU₁_card p.2]
      have htot := hload p.2
      rw [filter_insert, ite_eq_left rfl, sum_insert (by simp [hpS]),
        filter_insert, ite_eq_right (by simp)] at htot
      omega
    have hroom_rest : ∀ j : Fin r, j ≠ i0 → s + N p * (h - σ) ≤ #(U₁ (φ j)) := fun j hj ↦ by
      rw [hU₁_card (φ j)]
      have htot := hload (φ j)
      have hne : p.2 ≠ φ j := (hφ_ne_root j hj).symm
      rw [filter_insert, ite_eq_right hne, filter_insert, ite_eq_left ⟨hφ_mem j, hne⟩,
        sum_insert (by simp [hpS])] at htot
      omega
    obtain ⟨ℳ₂, U_loc, hℳ₂_disj, hℳ₂_copy, hℳ₂_sub, hU_loc_sub, hU_loc_disj,
        hU_loc_root, hU_loc_rest, hℳ₂_card⟩ :=
      extract_cyclic_blocks_in_clique hh hr H G c₀ hσ₀ (fun j ↦ C (φ j))
        (fun _ _ hab ↦ hC_disj (hφ_inj.ne hab)) (fun j ↦ hC_card (φ j))
        hα hd hε₁_le_α hε₁_le_d
        (fun a b hab ↦ (hR_prop (φ a) (φ b) (hp_spec.1.isClique (hφ_mem a) (hφ_mem b)
            (hφ_inj.ne hab))).1)
        (fun a b hab ↦ (hR_prop (φ a) (φ b) (hp_spec.1.isClique (hφ_mem a) (hφ_mem b)
            (hφ_inj.ne hab))).2)
        hε_count s hs hs_ge hs_large (fun j ↦ U₁ (φ j)) (fun j ↦ hU₁_sub (φ j))
        (N p) hroom_root hroom_rest
    let U₂ : Fin M' → Finset V := fun v ↦
      if hv : v ∈ p.1 then U_loc (hφ_surj v hv).choose else U₁ v
    have hU₂_at_φ : ∀ j : Fin r, U₂ (φ j) = U_loc j := fun j ↦ by
      dsimp only [U₂]; rw [dite_eq_left (hφ_mem j), hφ_inj (hφ_surj (φ j) (hφ_mem j)).choose_spec]
    have hU₂_notMem : ∀ v : Fin M', v ∉ p.1 → U₂ v = U₁ v := fun v hv ↦ by simp [U₂, hv]
    have hU₂_sub_U₁ : ∀ v : Fin M', U₂ v ⊆ U₁ v := fun v ↦ by
      by_cases hv : v ∈ p.1
      · obtain ⟨j, rfl⟩ := hφ_surj v hv; rw [hU₂_at_φ j]; exact hU_loc_sub j
      · rw [hU₂_notMem v hv]
    have hbi_disj : Disjoint (ℳ₁.biUnion id) (ℳ₂.biUnion id) := by
      rw [Finset.disjoint_right]
      intro x hx2 hx1
      obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp hx2
      obtain ⟨j, -, hxj⟩ := mem_biUnion.mp (hℳ₂_sub T hT hxT)
      exact Finset.disjoint_left.mp (hU₁_disj (φ j)) hxj hx1
    refine ⟨ℳ₁ ∪ ℳ₂, U₂, ?_, ?_, fun v ↦ (hU₂_sub_U₁ v).trans (hU₁_sub v), ?_, ?_, ?_⟩
    · rw [coe_union]
      exact hℳ₁_disj.union hℳ₂_disj fun T₁ hT₁ T₂ hT₂ _ ↦
        hbi_disj.mono (subset_biUnion_of_mem id hT₁) (subset_biUnion_of_mem id hT₂)
    · intro T hT
      rcases mem_union.mp hT with hT | hT
      · exact hℳ₁_copy T hT
      · exact hℳ₂_copy T hT
    · intro v
      rw [union_biUnion, disjoint_union_right]
      refine ⟨(hU₁_disj v).mono_left (hU₂_sub_U₁ v), ?_⟩
      by_cases hv : v ∈ p.1
      · obtain ⟨j, rfl⟩ := hφ_surj v hv; rw [hU₂_at_φ j]; exact hU_loc_disj j
      · rw [hU₂_notMem v hv, Finset.disjoint_left]; intro x hxv hxM₂
        obtain ⟨T, hT, hxT⟩ := mem_biUnion.mp hxM₂
        obtain ⟨j, -, hxj⟩ := mem_biUnion.mp (hℳ₂_sub T hT hxT)
        have hne : v ≠ φ j := fun h ↦ hv (by rw [h]; exact hφ_mem j)
        exact Finset.disjoint_left.mp (hC_disj hne) (hU₁_sub v hxv) (hU₁_sub (φ j) hxj)
    · intro v
      by_cases hvp : v = p.2
      · subst hvp
        rw [← hφ_zero, hU₂_at_φ i0, hU_loc_root, hφ_zero, hU₁_card p.2, Nat.sub_sub,
          filter_insert, ite_eq_left rfl, sum_insert (by simp [hpS]),
          filter_insert, ite_eq_right (by simp)]
        congr 1; ring
      · by_cases hv : v ∈ p.1
        · obtain ⟨j, rfl⟩ := hφ_surj v hv
          have hj : j ≠ i0 := fun h ↦ hvp (by rw [h, hφ_zero])
          have hne : p.2 ≠ φ j := fun h ↦ hvp h.symm
          rw [hU₂_at_φ j, hU_loc_rest j hj, hU₁_card (φ j), Nat.sub_sub,
            filter_insert, ite_eq_right hne, filter_insert, ite_eq_left ⟨hv, hne⟩,
            sum_insert (by simp [hpS])]
          congr 1; ring
        · have hne : p.2 ≠ v := fun h ↦ hvp h.symm
          rw [hU₂_notMem v hv, hU₁_card v, filter_insert, ite_eq_right hne,
            filter_insert, ite_eq_right (fun h ↦ hv h.1)]
    · rw [union_biUnion, card_union_of_disjoint hbi_disj, hℳ₁_card, hℳ₂_card,
        sum_insert hpS, add_comm]
end SequentialExtraction

/-! ### Section 5: Komlós's Tiling Theorem and Corollaries -/
section KomlosTilingMain

/-- **Komlós's Tiling Theorem** (Komlós 2000). Let `H` be a finite simple graph on `Fin h`
(`1 ≤ h`) with chromatic number `2 ≤ H.chromaticNumber.toNat`, let `0 < x < 1`, and let `η > 0`.
Then there exists `n₀ : ℕ` such that every simple graph `G` on `Fin n` with `n ≥ n₀` and minimum
degree `δ(G) ≥ H.komlosThreshold x * n` contains a pairwise-disjoint collection `ℳ` of copies of
`H` covering at least `(x - η) * n` vertices. -/
theorem komlos_tiling {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h))
    (hH : 2 ≤ H.chromaticNumber.toNat) {x η : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H.komlosThreshold x * (n : ℝ) ≤ (G.minDegree : ℝ) →
      ∃ ℳ : Finset (Finset (Fin n)),
        (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ S ∈ ℳ, ∃ f : H.Copy G, Set.range f = (S : Set (Fin n))) ∧
        (x - η) * (n : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) := by
  classical
  -- Replace `η` with `η' = min η (x / 2) ∈ (0, x / 2]` so `0 < η' < x < 1`.
  set η' : ℝ := min η (x / 2)
  have hη'_pos : 0 < η' := lt_min hη (half_pos hx0)
  have hη'_le_η : η' ≤ η := min_le_left η (x / 2)
  have hη'_lt_x : η' < x := lt_of_le_of_lt (min_le_right η (x / 2)) (half_lt_self hx0)
  have : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  set r : ℕ := H.chromaticNumber.toNat
  set σ : ℕ := H.minColorClassSize
  have hσ_pos : 1 ≤ σ := H.one_le_minColorClassSize
  have hσ_lt : σ < h := by simpa [Fintype.card_fin] using H.minColorClassSize_lt_card hH
  have hσr_le : σ * r ≤ h := by
    simpa [Fintype.card_fin] using H.minColorClassSize_mul_chromaticNumber_le_card
  obtain ⟨c_raw, i_min, hi_min⟩ := exists_coloring_card_filter_eq_minColorClassSize H
  let i0 : Fin r := ⟨0, by omega⟩
  let c₀ : H.Coloring (Fin r) := H.recolorOfEquiv (Equiv.swap i_min i0) c_raw
  have hσ₀ : #(Finset.univ.filter fun u : Fin h ↦ c₀ u = i0) = σ := by
    have heq : (Finset.univ.filter fun u : Fin h ↦ c₀ u = i0) =
        Finset.univ.filter fun u : Fin h ↦ c_raw u = i_min := by
      ext u; simp only [mem_filter, mem_univ, true_and, c₀]
      change Equiv.swap i_min i0 (c_raw u) = i0 ↔ c_raw u = i_min
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    rw [heq, hi_min]
  set t : ℝ := ((h : ℝ) - (σ : ℝ)) / (((r : ℝ) - 1) * (σ : ℝ))
  have ht_ge_one : 1 ≤ t := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hH
      linarith
    have hσ1 : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ_pos
    have hden : (0 : ℝ) < ((r : ℝ) - 1) * (σ : ℝ) := mul_pos (by linarith) (by linarith)
    rw [le_div_iff₀ hden]
    have hmul : (σ : ℝ) * (r : ℝ) ≤ (h : ℝ) := by exact_mod_cast hσr_le
    linarith
  set x' : ℝ := x - η' / 4
  have hx'_pos : 0 < x' := by dsimp only [x']; linarith
  have hx'_lt : x' < x := by dsimp only [x']; linarith
  have hx'_le1 : x' ≤ 1 := by dsimp only [x']; linarith
  have hthresh_gap : 0 < H.komlosThreshold x - H.komlosThreshold x' :=
    sub_pos.mpr (H.komlosThreshold_strictMono hH hx'_lt)
  set d : ℝ := min ((H.komlosThreshold x - H.komlosThreshold x') / 4) (1 / 2)
  have hd_pos : 0 < d := lt_min (by positivity) (by norm_num)
  have hd_gap : H.komlosThreshold x' ≤ H.komlosThreshold x - 4 * d := by
    linarith [min_le_left ((H.komlosThreshold x - H.komlosThreshold x') / 4) (1 / 2)]
  set α : ℝ := η' / 8
  have hα_pos : 0 < α := by positivity
  set cPow : ℝ := (1 / 4) * (d / 2) ^ (#H.edgeFinset)
  have hcPow_pos : 0 < cPow := by positivity
  set sBound : ℝ := min (min (d / 4) (η' / 16)) (1 / 4)
  have hsBound_pos : 0 < sBound := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  set ε₁ : ℝ := min (min (sBound ^ 2) (α / 2))
    (min (d / 4) (α * cPow / (4 * ((#H.edgeFinset : ℝ) + 1))))
  have hε₁_pos : 0 < ε₁ :=
    lt_min (lt_min (pow_pos hsBound_pos 2) (by positivity)) (lt_min (by positivity) (by positivity))
  have hsqrt_le_s : Real.sqrt ε₁ ≤ sBound := by
    rw [Real.sqrt_le_left hsBound_pos.le]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₁_le_16 : ε₁ ≤ 1 / 16 := by
    have hs4 : sBound ≤ 1 / 4 := min_le_right _ _
    have hsq : sBound ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      have := mul_le_mul hs4 hs4 hsBound_pos.le (by norm_num)
      linarith [sq sBound]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
  have hsqrt_le_d : 4 * Real.sqrt ε₁ ≤ d := by
    have : sBound ≤ d / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hsqrt_le_η : 4 * Real.sqrt ε₁ ≤ η' / 4 := by
    have : sBound ≤ η' / 16 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hε₁_le_α : 2 * ε₁ ≤ α := by
    have : ε₁ ≤ α / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hε₁_le_d : 2 * ε₁ ≤ d / 2 := by
    have : ε₁ ≤ d / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hε_count : (#H.edgeFinset : ℝ) * (2 * (2 * ε₁) / α) ≤ cPow := by
    have hle : ε₁ ≤ α * cPow / (4 * ((#H.edgeFinset : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden : (0 : ℝ) < (#H.edgeFinset : ℝ) + 1 := by positivity
    calc (#H.edgeFinset : ℝ) * (2 * (2 * ε₁) / α)
        = (4 * (#H.edgeFinset : ℝ) / α) * ε₁ := by ring
      _ ≤ (4 * (#H.edgeFinset : ℝ) / α) * (α * cPow / (4 * ((#H.edgeFinset : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((#H.edgeFinset : ℝ) / ((#H.edgeFinset : ℝ) + 1)) * cPow := by
          field_simp [hα_pos.ne', hden.ne']
      _ ≤ 1 * cPow := mul_le_mul_of_nonneg_right (by rw [div_le_one hden]; linarith) hcPow_pos.le
      _ = cPow := one_mul cPow
  set l₀ : ℕ := ⌈(4 : ℝ) / d⌉₊ + 1
  have hl₀_ge : (4 : ℝ) / d ≤ (l₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  set B : ℕ := SzemerediRegularity.bound ε₁ l₀
  set mMin₁ : ℕ := ⌈(((h * h : ℕ) : ℝ) + 1) / (α * cPow)⌉₊ + 1
  set mMin₂ : ℕ := ⌈(2 : ℝ) / ε₁⌉₊ + 1
  set mMin₃ : ℕ := ⌈(1 : ℝ) / α⌉₊ + 1
  set mMin : ℕ := 2 * max (max mMin₁ mMin₂) mMin₃
  set nRound : ℕ := ⌈(((r - 1) * h * (B ^ (r + 1)) : ℕ) : ℝ) / (η' / 8)⌉₊ + 1
  set n₀ : ℕ := max (max (B * mMin) l₀) nRound
  refine ⟨n₀, fun n hn G instG hdegG ↦ ?_⟩
  have hn_reg : max (B * (⌈(2 : ℝ) / ε₁⌉₊ + 1)) l₀ ≤ n := by
    refine max_le ?_ ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    have hm₂_le : ⌈(2 : ℝ) / ε₁⌉₊ + 1 ≤ mMin := by
      have : mMin₂ ≤ max (max mMin₁ mMin₂) mMin₃ := (le_max_right _ _).trans (le_max_left _ _)
      dsimp only [mMin, mMin₂] at this ⊢; omega
    exact (Nat.mul_le_mul_left B hm₂_le).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  obtain ⟨M', m, C, R, hM'_pos, hM'_le_B, hcov, _, hC_disj, hC_card, hR_prop, hR_deg⟩ :=
    exists_clean_reduced_graph G hd_pos hε₁_pos hε₁_le_16 hsqrt_le_d hdegG l₀ hl₀_ge hn_reg
  have hm_ge_half : (1 / 2) * (mMin : ℝ) ≤ (m : ℝ) := by
    have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * Real.sqrt ε₁ := by
      have : Real.sqrt ε₁ ≤ 1 / 4 := hsqrt_le_s.trans (min_le_right _ _); linarith
    have hn_ge_Bm : (B : ℝ) * (mMin : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hBm : (B : ℝ) * ((1 / 2) * (mMin : ℝ)) ≤ (B : ℝ) * (m : ℝ) :=
      calc (B : ℝ) * ((1 / 2) * (mMin : ℝ)) = (1 / 2) * ((B : ℝ) * (mMin : ℝ)) := by ring
        _ ≤ (1 - 2 * Real.sqrt ε₁) * (n : ℝ) :=
            mul_le_mul h12 hn_ge_Bm (by positivity) (by linarith)
        _ ≤ ((M' * m : ℕ) : ℝ) := hcov
        _ = (M' : ℝ) * (m : ℝ) := Nat.cast_mul M' m
        _ ≤ (B : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM'_le_B) (Nat.cast_nonneg m)
    exact le_of_mul_le_mul_left hBm (Nat.cast_pos.mpr (lt_of_lt_of_le hM'_pos hM'_le_B))
  have hm_ge_mMin₁ : (mMin₁ : ℝ) ≤ (m : ℝ) := by
    have h1 : 2 * mMin₁ ≤ mMin := by
      have : mMin₁ ≤ max (max mMin₁ mMin₂) mMin₃ := (le_max_left _ _).trans (le_max_left _ _)
      dsimp only [mMin]; omega
    have hcast : (2 : ℝ) * (mMin₁ : ℝ) ≤ (mMin : ℝ) := by exact_mod_cast h1
    linarith
  have hm_ge_mMin₃ : (mMin₃ : ℝ) ≤ (m : ℝ) := by
    have h1 : 2 * mMin₃ ≤ mMin := by
      have : mMin₃ ≤ max (max mMin₁ mMin₂) mMin₃ := le_max_right _ _
      dsimp only [mMin]; omega
    have hcast : (2 : ℝ) * (mMin₃ : ℝ) ≤ (mMin : ℝ) := by exact_mod_cast h1
    linarith
  have hR_deg' : ((1 - 1 / ((r : ℝ) - 1)) * (1 - x') +
      (1 - 1 / ((r : ℝ) - 1 + 1 / t)) * x') * (Fintype.card (Fin M') : ℝ) ≤
        (R.minDegree : ℝ) := by
    have hcr_eq : H.criticalChromaticNumber = (r : ℝ) - 1 + 1 / t := by
      simpa [r, σ, t, Fintype.card_fin] using H.criticalChromaticNumber_eq_add_inv hH
    have hthresh_eq : H.komlosThreshold x' =
        (1 - 1 / ((r : ℝ) - 1)) * (1 - x') + (1 - 1 / ((r : ℝ) - 1 + 1 / t)) * x' := by
      rw [komlosThreshold_def, hcr_eq]
    rw [← hthresh_eq, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right hd_gap (Nat.cast_nonneg M')).trans hR_deg
  obtain ⟨w, hw0, hw_load, hw_sum⟩ :=
    exists_fractional_clique_tiling_of_minDegree_ge R (by simpa using hM'_pos) hH ht_ge_one
      hx'_pos hx'_le1 hR_deg'
  set s : ℕ := ⌈α * (m : ℝ)⌉₊
  have hs_ge : α * (m : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs_pos : 1 ≤ s := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge_mMin₁
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hα_pos hm_pos) hs_ge))
  have hs_le : (s : ℝ) ≤ 2 * α * (m : ℝ) := by
    have hlt : (s : ℝ) < α * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) / α ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr (Nat.le_succ _)).trans hm_ge_mMin₃)
    have h2 : (1 : ℝ) ≤ α * (m : ℝ) := by rwa [div_le_iff₀ hα_pos, mul_comm] at h1
    linarith
  have hs_large : ((h * h : ℕ) : ℝ) < cPow * (s : ℝ) := by
    have h1 : (((h * h : ℕ) : ℝ) + 1) / (α * cPow) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr (Nat.le_succ _)).trans hm_ge_mMin₁)
    rw [div_le_iff₀ (mul_pos hα_pos hcPow_pos)] at h1
    linarith [mul_le_mul_of_nonneg_left hs_ge hcPow_pos.le]
  set rσ : ℕ := (r - 1) * σ
  have hrσ_pos : (0 : ℝ) < (rσ : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hσ_pos)
  have hrσ_real : (rσ : ℝ) = ((r : ℝ) - 1) * (σ : ℝ) := by
    dsimp only [rσ]; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have h12α_nonneg : 0 ≤ 1 - 2 * α := by dsimp only [α]; linarith
  let N : Finset (Fin M') × Fin M' → ℕ := fun p ↦ ⌊(1 - 2 * α) * w p * (m : ℝ) / (rσ : ℝ)⌋₊
  have hload : ∀ v : Fin M',
      s + (∑ p ∈ (R.rootedCliqueFinset r).filter (·.2 = v), N p * ((r - 1) * σ)) +
        (∑ p ∈ (R.rootedCliqueFinset r).filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v), N p * (h - σ)) ≤ m := by
    intro v
    have hN_le : ∀ p, (N p : ℝ) * (rσ : ℝ) ≤ (1 - 2 * α) * w p * (m : ℝ) := fun p ↦ by
      have hf : (N p : ℝ) ≤ (1 - 2 * α) * w p * (m : ℝ) / (rσ : ℝ) :=
        Nat.floor_le (by have := hw0 p; positivity)
      calc (N p : ℝ) * (rσ : ℝ)
          ≤ ((1 - 2 * α) * w p * (m : ℝ) / (rσ : ℝ)) * (rσ : ℝ) :=
            mul_le_mul_of_nonneg_right hf hrσ_pos.le
        _ = (1 - 2 * α) * w p * (m : ℝ) := div_mul_cancel₀ _ hrσ_pos.ne'
    have hdiff_eq : ((h - σ : ℕ) : ℝ) = t * (rσ : ℝ) := by
      rw [Nat.cast_sub hσ_lt.le, hrσ_real]; dsimp only [t]
      rw [div_mul_cancel₀ _ (by rw [← hrσ_real]; exact hrσ_pos.ne')]
    have hsum1 : (∑ p ∈ (R.rootedCliqueFinset r).filter (·.2 = v),
          ((N p * ((r - 1) * σ) : ℕ) : ℝ)) ≤
        (1 - 2 * α) * (m : ℝ) * ∑ p ∈ (R.rootedCliqueFinset r).filter (·.2 = v), w p := by
      rw [mul_sum]
      refine sum_le_sum fun p _ ↦ ?_
      have h1 := hN_le p
      have hcast : ((N p * ((r - 1) * σ) : ℕ) : ℝ) = (N p : ℝ) * (rσ : ℝ) := by
        dsimp only [rσ]; push_cast; rfl
      rw [hcast]; linarith
    have hsum2 : (∑ p ∈ (R.rootedCliqueFinset r).filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v),
          ((N p * (h - σ) : ℕ) : ℝ)) ≤
        (1 - 2 * α) * (m : ℝ) *
          (t * ∑ p ∈ (R.rootedCliqueFinset r).filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v), w p) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun p _ ↦ ?_
      rw [Nat.cast_mul, hdiff_eq]
      have h1 := mul_le_mul_of_nonneg_left (hN_le p) (by linarith : 0 ≤ t)
      linarith
    have htot_w : (1 - 2 * α) * (m : ℝ) *
        (∑ p ∈ (R.rootedCliqueFinset r).filter (·.2 = v), w p +
          t * ∑ p ∈ (R.rootedCliqueFinset r).filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v), w p) ≤
        (1 - 2 * α) * (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (hw_load v) (mul_nonneg h12α_nonneg (Nat.cast_nonneg m))
    have hreal : (s : ℝ) +
        (∑ p ∈ (R.rootedCliqueFinset r).filter (·.2 = v), ((N p * ((r - 1) * σ) : ℕ) : ℝ)) +
        (∑ p ∈ (R.rootedCliqueFinset r).filter (fun p ↦ v ∈ p.1 ∧ p.2 ≠ v),
          ((N p * (h - σ) : ℕ) : ℝ)) ≤ (m : ℝ) := by linarith
    exact_mod_cast hreal
  obtain ⟨ℳ, _, hℳ_disj, hℳ_copy, _, _, _, hℳ_card⟩ :=
    extract_across_rootedCliques hh hH H G c₀ hσ₀ C hC_disj hC_card R hα_pos hd_pos
      hε₁_le_α hε₁_le_d hR_prop hε_count s hs_pos hs_ge hs_large
      (R.rootedCliqueFinset r) Subset.rfl N hload
  refine ⟨ℳ, hℳ_disj, hℳ_copy, ?_⟩
  have hcard_P : #(R.rootedCliqueFinset r) ≤ B ^ (r + 1) := by
    have hsub : R.rootedCliqueFinset r ⊆
        (R.cliqueFinset r) ×ˢ (Finset.univ : Finset (Fin M')) := fun p hp ↦ by
      rw [mem_rootedCliqueFinset] at hp
      exact mem_product.mpr ⟨(R.mem_cliqueFinset_iff).mpr hp.1, mem_univ p.2⟩
    have hcl_le : #(R.cliqueFinset r) ≤ M' ^ r := by
      let toTup : Finset (Fin M') → (Fin r → Fin M') := fun Q ↦
        if hQ : #Q = r then
          fun j ↦ ((Fintype.equivFinOfCardEq (α := {x // x ∈ Q})
            (by rw [Fintype.card_coe, hQ])).symm j).val
        else fun _ ↦ ⟨0, hM'_pos⟩
      have hcard_univ : #(Finset.univ : Finset (Fin r → Fin M')) = M' ^ r := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rw [← hcard_univ]
      refine card_le_card_of_injOn toTup (fun _ _ ↦ mem_coe.mpr (mem_univ _)) ?_
      intro Q₁ hQ₁ Q₂ hQ₂ heq
      have h1 : #Q₁ = r := (mem_cliqueFinset_iff.mp (mem_coe.mp hQ₁)).card_eq
      have h2 : #Q₂ = r := (mem_cliqueFinset_iff.mp (mem_coe.mp hQ₂)).card_eq
      simp only [toTup, dite_eq_left h1, dite_eq_left h2] at heq
      let e₁ := Fintype.equivFinOfCardEq (α := {x // x ∈ Q₁}) (by rw [Fintype.card_coe, h1])
      let e₂ := Fintype.equivFinOfCardEq (α := {x // x ∈ Q₂}) (by rw [Fintype.card_coe, h2])
      ext v; constructor
      · intro hv
        have h : v = (e₂.symm (e₁ ⟨v, hv⟩)).val := by
          have := congrFun heq (e₁ ⟨v, hv⟩); rwa [e₁.symm_apply_apply] at this
        rw [h]; exact (e₂.symm (e₁ ⟨v, hv⟩)).property
      · intro hv
        have h : (e₁.symm (e₂ ⟨v, hv⟩)).val = v := by
          have := congrFun heq (e₂ ⟨v, hv⟩); rwa [e₂.symm_apply_apply] at this
        rw [← h]; exact (e₁.symm (e₂ ⟨v, hv⟩)).property
    calc #(R.rootedCliqueFinset r)
        ≤ #((R.cliqueFinset r) ×ˢ (Finset.univ : Finset (Fin M'))) := card_le_card hsub
      _ = #(R.cliqueFinset r) * M' := by rw [card_product, card_univ, Fintype.card_fin]
      _ ≤ M' ^ r * M' := Nat.mul_le_mul_right M' hcl_le
      _ = M' ^ (r + 1) := (pow_succ M' r).symm
      _ ≤ B ^ (r + 1) := Nat.pow_le_pow_left hM'_le_B (r + 1)
  have h1rt_eq : (1 + ((r : ℝ) - 1) * t) * (σ : ℝ) = (h : ℝ) := by
    have hr1 : (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hH
      linarith
    have hσ0 : (σ : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < σ).ne'
    dsimp only [t]; field_simp [hr1, hσ0]; ring
  have hsum_lb :
      (1 - 2 * α) * (m : ℝ) * ((1 + ((r : ℝ) - 1) * t) * ∑ p ∈ R.rootedCliqueFinset r, w p) -
        ((#(R.rootedCliqueFinset r) : ℝ) * (((r - 1) * h : ℕ) : ℝ)) ≤
      (#(ℳ.biUnion id) : ℝ) := by
    rw [hℳ_card, Nat.cast_sum]
    have hr1h : (((r - 1) * h : ℕ) : ℝ) = (rσ : ℝ) * (1 + ((r : ℝ) - 1) * t) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, hrσ_real, ← h1rt_eq]; ring
    calc (1 - 2 * α) * (m : ℝ) *
            ((1 + ((r : ℝ) - 1) * t) * ∑ p ∈ R.rootedCliqueFinset r, w p) -
          (#(R.rootedCliqueFinset r) : ℝ) * (((r - 1) * h : ℕ) : ℝ)
        = ∑ p ∈ R.rootedCliqueFinset r,
            ((1 - 2 * α) * (m : ℝ) * ((1 + ((r : ℝ) - 1) * t) * w p) -
              (((r - 1) * h : ℕ) : ℝ)) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
      _ ≤ ∑ p ∈ R.rootedCliqueFinset r, ((N p * ((r - 1) * h) : ℕ) : ℝ) := by
          refine sum_le_sum fun p _ ↦ ?_
          have hfloor : (1 - 2 * α) * w p * (m : ℝ) / (rσ : ℝ) - 1 ≤ (N p : ℝ) :=
            (Nat.sub_one_lt_floor _).le
          have hmul := mul_le_mul_of_nonneg_right hfloor (Nat.cast_nonneg ((r - 1) * h))
          have hsimp : ((1 - 2 * α) * w p * (m : ℝ) / (rσ : ℝ)) * (((r - 1) * h : ℕ) : ℝ) =
              (1 - 2 * α) * (m : ℝ) * ((1 + ((r : ℝ) - 1) * t) * w p) := by
            rw [hr1h]; field_simp [hrσ_pos.ne']
          have hcast : ((N p * ((r - 1) * h) : ℕ) : ℝ) =
              (N p : ℝ) * (((r - 1) * h : ℕ) : ℝ) := Nat.cast_mul _ _
          linarith
  have hround_le : (#(R.rootedCliqueFinset r) : ℝ) * (((r - 1) * h : ℕ) : ℝ) ≤
      (η' / 8) * (n : ℝ) := by
    have h1 : (#(R.rootedCliqueFinset r) : ℝ) * (((r - 1) * h : ℕ) : ℝ) ≤
        (((r - 1) * h * B ^ (r + 1) : ℕ) : ℝ) := by
      have hnat : #(R.rootedCliqueFinset r) * ((r - 1) * h) ≤ (r - 1) * h * B ^ (r + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hcard_P
      simpa [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hceil : (((r - 1) * h * B ^ (r + 1) : ℕ) : ℝ) / (η' / 8) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr (Nat.le_succ _)).trans
        (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < η' / 8)] at hceil
    linarith
  have hmain_lb : (1 - 2 * α) * x' * (1 - 2 * Real.sqrt ε₁) * (n : ℝ) ≤
      (1 - 2 * α) * (m : ℝ) * ((1 + ((r : ℝ) - 1) * t) * ∑ p ∈ R.rootedCliqueFinset r, w p) := by
    rw [Fintype.card_fin] at hw_sum
    have hcov' : (1 - 2 * Real.sqrt ε₁) * (n : ℝ) ≤ (M' : ℝ) * (m : ℝ) := by
      simpa [Nat.cast_mul] using hcov
    calc (1 - 2 * α) * x' * (1 - 2 * Real.sqrt ε₁) * (n : ℝ)
        = (1 - 2 * α) * x' * ((1 - 2 * Real.sqrt ε₁) * (n : ℝ)) := by ring
      _ ≤ (1 - 2 * α) * x' * ((M' : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hcov' (mul_nonneg h12α_nonneg hx'_pos.le)
      _ = (1 - 2 * α) * (m : ℝ) * (x' * (M' : ℝ)) := by ring
      _ ≤ (1 - 2 * α) * (m : ℝ) * ((1 + ((r : ℝ) - 1) * t) * ∑ p ∈ R.rootedCliqueFinset r, w p) :=
          mul_le_mul_of_nonneg_left hw_sum (mul_nonneg h12α_nonneg (Nat.cast_nonneg m))
  have hcoeff : x - η ≤ (1 - 2 * α) * x' * (1 - 2 * Real.sqrt ε₁) - η' / 8 := by
    have h2 := mul_le_mul_of_nonneg_left (by linarith : 1 - η' / 8 ≤ 1 - 2 * Real.sqrt ε₁)
      (mul_nonneg h12α_nonneg hx'_pos.le)
    have hprod : 1 - 3 * η' / 8 ≤ (1 - 2 * α) * (1 - η' / 8) := by
      have : 0 ≤ (η' / 4) * (η' / 8) := by positivity
      dsimp only [α]; linarith
    have hx'prod : (1 - 3 * η' / 8) * x' ≤ (1 - 2 * α) * x' * (1 - η' / 8) := by
      linarith [mul_le_mul_of_nonneg_right hprod hx'_pos.le]
    have hlin : x' - 3 * η' / 8 ≤ (1 - 3 * η' / 8) * x' := by
      linarith [mul_le_mul_of_nonneg_left hx'_le1 (by positivity : 0 ≤ 3 * η' / 8)]
    have hstep : x' - 3 * η' / 8 ≤ (1 - 2 * α) * x' * (1 - η' / 8) := hlin.trans hx'prod
    dsimp only [x'] at h2 hstep ⊢; linarith
  have hfinal := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
  linarith

/-- **Almost-perfect Komlós tiling corollary.** If `H` is a finite graph on `Fin h` (`1 ≤ h`) with
`2 ≤ H.chromaticNumber.toNat` and `η > 0`, then every sufficiently large graph `G` on `Fin n` with
minimum degree `δ(G) ≥ (1 - 1 / H.criticalChromaticNumber) * n` contains a pairwise-disjoint family
of copies of `H` covering at least `(1 - η) * n` vertices. -/
theorem komlos_almost_perfect_tiling {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h))
    (hH : 2 ≤ H.chromaticNumber.toNat) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / H.criticalChromaticNumber) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      ∃ ℳ : Finset (Finset (Fin n)),
        (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ S ∈ ℳ, ∃ f : H.Copy G, Set.range f = (S : Set (Fin n))) ∧
        (1 - η) * (n : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) := by
  by_cases hη1 : 1 ≤ η
  · refine ⟨0, fun n _ G _ _ ↦ ⟨∅, by simp, by simp, by
      simp only [biUnion_empty, card_empty, Nat.cast_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg n)⟩⟩
  push Not at hη1
  set x : ℝ := 1 - η / 2
  have hx0 : 0 < x := by dsimp only [x]; linarith
  have hx1 : x < 1 := by dsimp only [x]; linarith
  obtain ⟨n₀, hn₀⟩ := komlos_tiling hh H hH hx0 hx1 (by positivity : 0 < η / 2)
  refine ⟨n₀, fun n hn G _ hdeg ↦ ?_⟩
  have hthresh := H.komlosThreshold_le_one_sub_inv_criticalChromaticNumber hH hx1.le
  obtain ⟨ℳ, hdisj, hcopy, hcov⟩ := hn₀ n hn G
    ((mul_le_mul_of_nonneg_right hthresh (Nat.cast_nonneg n)).trans hdeg)
  exact ⟨ℳ, hdisj, hcopy, by simpa [show x - η / 2 = 1 - η by dsimp only [x]; ring] using hcov⟩

/-- **Edgeless tiling theorem (`H = ⊥`).** For an edgeless graph `H = ⊥` on `Fin h` (`1 ≤ h`),
every graph `G` on `Fin n` contains a pairwise-disjoint family of `n / h` copies of `H`, covering
`(n / h) * h` vertices without any minimum-degree hypothesis. -/
theorem komlos_tiling_of_eq_bot {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h)) (hbot : H = ⊥)
    (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ ℳ : Finset (Finset (Fin n)),
      (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ S ∈ ℳ, ∃ f : H.Copy G, Set.range f = (S : Set (Fin n))) ∧
      (n / h) * h = #(ℳ.biUnion id) := by
  classical
  subst hbot
  let q : ℕ := n / h
  have hqh : q * h ≤ n := Nat.div_mul_le_self n h
  let emb : Fin q → Fin h ↪ Fin n := fun k ↦
    ⟨fun i ↦ ⟨k.val * h + i.val, by
        have hk : (k.val + 1) * h ≤ q * h := Nat.mul_le_mul_right h k.isLt
        have hi : i.val < h := i.isLt
        have hadd : k.val * h + h = (k.val + 1) * h := by ring
        omega⟩,
      fun i₁ i₂ heq ↦ Fin.ext (by have hval := congrArg Fin.val heq; dsimp only at hval; omega)⟩
  let blk : Fin q → Finset (Fin n) := fun k ↦ Finset.univ.image (emb k)
  have hblk_disj : Pairwise fun k₁ k₂ : Fin q ↦ Disjoint (blk k₁) (blk k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i₁, -, rfl⟩ := mem_image.mp hv1
    obtain ⟨i₂, -, heq⟩ := mem_image.mp hv2
    have hval : k₂.val * h + i₂.val = k₁.val * h + i₁.val := congrArg Fin.val heq
    have hdiv1 : (h * k₁.val + i₁.val) / h = k₁.val := by
      rw [Nat.mul_add_div hh, Nat.div_eq_of_lt i₁.isLt, add_zero]
    have hdiv2 : (h * k₂.val + i₂.val) / h = k₂.val := by
      rw [Nat.mul_add_div hh, Nat.div_eq_of_lt i₂.isLt, add_zero]
    rw [mul_comm k₂.val h, mul_comm k₁.val h] at hval
    exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2, hval]))
  refine ⟨Finset.univ.image blk, ?_, ?_, ?_⟩
  · intro S hS T hT hST
    obtain ⟨k₁, -, rfl⟩ := mem_image.mp (mem_coe.mp hS)
    obtain ⟨k₂, -, rfl⟩ := mem_image.mp (mem_coe.mp hT)
    exact hblk_disj fun h ↦ hST (congrArg blk h)
  · intro S hS; obtain ⟨k, -, rfl⟩ := mem_image.mp hS
    exact ⟨Copy.bot (emb k), by ext v; simp [blk, Copy.bot]⟩
  · have hbi : (Finset.univ.image blk).biUnion id = Finset.univ.biUnion blk := by ext v; simp
    rw [hbi, card_biUnion (fun _ _ _ _ hne ↦ hblk_disj hne)]
    have hcard : ∀ k : Fin q, #(blk k) = h := fun k ↦ by
      rw [card_image_of_injective _ (emb k).injective, card_univ, Fintype.card_fin]
    simp_rw [hcard]; rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
end KomlosTilingMain
end SimpleGraph
