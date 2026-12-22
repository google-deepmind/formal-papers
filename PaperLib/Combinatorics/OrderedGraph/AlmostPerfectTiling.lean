module

public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph

import PaperLib.Combinatorics.ExtremalGraphTheory.KomlosTiling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Perfect Tilings in Ordered Graphs

This module establishes the Balogh–Li–Treglown almost-perfect ordered tiling theorem via
simple-bottlegraph transfer, together with the ordered Shokoufandeh–Zhao conjecture and concrete
finite witnesses:

1. **Simple-bottlegraph-to-host ordered tiling transfer**
   (`SimpleGraph.exists_propOrderedTiling_of_isSimpleBottlegraph`): given a simple bottlegraph `B`
   of `H`, applying `SimpleGraph.komlos_tiling` to a uniform blow-up `B(t)` and iterating
   `SimpleGraph.exists_ordered_subsets_of_finset_family` inside each copy of `B(t)` yields a
   `(y - η)`-proportional ordered `H`-tiling whenever `δ(G) ≥ (1 - 1 / χ_cr(B)) * n`.
2. **Balogh–Li–Treglown almost-perfect ordered tiling theorem**
   (`SimpleGraph.blt_almost_perfect_ordered_tiling`,
   `SimpleGraph.blt_almost_perfect_ordered_tiling_of_eq_bot`): `δ(G) ≥ (1 - 1 / χ_cr^*(H)) * n`
   forces a `(1 - η)`-proportional ordered `H`-tiling via a uniform bottlegraph blow-up and an
   ordered apex-padding construction on `Fin (n + u)`.
3. **Ordered Shokoufandeh–Zhao conjecture** (`SimpleGraph.OrderedShokoufandehZhaoConjecture`):
   formalizes Conjecture 11.1 of Freschi–Treglown (2022) and proves that it implies
   `blt_almost_perfect_ordered_tiling` (`OrderedShokoufandehZhaoConjecture.blt_almost_perfect`).

## Main declarations

* `SimpleGraph.exists_propOrderedTiling_of_isSimpleBottlegraph`
* `SimpleGraph.blt_almost_perfect_ordered_tiling`,
  `SimpleGraph.blt_almost_perfect_ordered_tiling_of_eq_bot`
* `SimpleGraph.OrderedShokoufandehZhaoConjecture`,
  `SimpleGraph.orderedShokoufandehZhaoConjecture_def`,
  `SimpleGraph.OrderedShokoufandehZhaoConjecture.blt_almost_perfect`
* `SimpleGraph.hasPropOrderedTiling_pathGraph_two_top_fin_four`,
  `SimpleGraph.hasPropOrderedTiling_pathGraph_two_top_fin_five`,
  `SimpleGraph.not_hasPerfectOrderedTiling_pathGraph_two_top_fin_five`

## Source correspondence

* J. Balogh, L. Li, and A. Treglown, *Tilings in vertex ordered graphs*, J. Combin. Theory Ser. B
  **155** (2022), 171–201 (Theorem 4.3).
* A. Freschi and A. Treglown, *Dirac-type results for tilings and coverings in ordered graphs*,
  Forum of Mathematics, Sigma **10** (2022), e104 (Conjecture 11.1).
* A. Shokoufandeh and Y. Zhao, *Proof of a tiling conjecture of Komlós*, Random Structures &
  Algorithms **23** (2003), 180–205.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Ordered-tiling pushforward, disjoint unions, and induced-finset helpers -/

section OrderedTilingHelpers

private lemma isOrderedTiling_union {W V : Type*} [Preorder W] [Preorder V] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V} {ℳ₁ ℳ₂ : Finset (Finset V)}
    (h₁ : H.IsOrderedTiling G ℳ₁) (h₂ : H.IsOrderedTiling G ℳ₂)
    (hdisj : Disjoint (ℳ₁.biUnion id) (ℳ₂.biUnion id)) :
    H.IsOrderedTiling G (ℳ₁ ∪ ℳ₂) ∧
      #((ℳ₁ ∪ ℳ₂).biUnion id) = #(ℳ₁.biUnion id) + #(ℳ₂.biUnion id) := by
  refine ⟨isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun S hS ↦ ?_⟩, ?_⟩
  · rcases mem_union.mp hA with hA₁ | hA₂ <;> rcases mem_union.mp hB with hB₁ | hB₂
    · exact (isOrderedTiling_iff.mp h₁).1 hA₁ hB₁ hne
    · exact hdisj.mono (subset_biUnion_of_mem id hA₁) (subset_biUnion_of_mem id hB₂)
    · exact (hdisj.mono (subset_biUnion_of_mem id hB₁) (subset_biUnion_of_mem id hA₂)).symm
    · exact (isOrderedTiling_iff.mp h₂).1 hA₂ hB₂ hne
  · exact (mem_union.mp hS).elim ((isOrderedTiling_iff.mp h₁).2 S) ((isOrderedTiling_iff.mp h₂).2 S)
  · rw [Finset.union_biUnion, card_union_of_disjoint hdisj]

private lemma isOrderedTiling_biUnion {ι W V : Type*} [Preorder W] [Preorder V]
    [DecidableEq V] {H : SimpleGraph W} {G : SimpleGraph V} (I : Finset ι)
    (F : ι → Finset (Finset V)) (htil : ∀ a ∈ I, H.IsOrderedTiling G (F a))
    (hdisj : (I : Set ι).PairwiseDisjoint fun a ↦ (F a).biUnion id) :
    H.IsOrderedTiling G (I.biUnion F) ∧
      (I.biUnion F).biUnion id = I.biUnion (fun a ↦ (F a).biUnion id) ∧
      #((I.biUnion F).biUnion id) = ∑ a ∈ I, #((F a).biUnion id) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨isOrderedTiling_empty H G, by simp, by simp⟩
  | @insert a J ha ih =>
    obtain ⟨hJ_til, hJ_eq, hJ_card⟩ := ih (fun b hb ↦ htil b (mem_insert_of_mem hb))
      (hdisj.subset (coe_subset.mpr (subset_insert a J)))
    have ha_disj : Disjoint ((F a).biUnion id) ((J.biUnion F).biUnion id) := by
      rw [hJ_eq, disjoint_biUnion_right]
      exact fun b hb ↦ hdisj (mem_insert_self a J) (mem_insert_of_mem hb) fun hEq ↦ ha (hEq ▸ hb)
    obtain ⟨hU_til, hU_card⟩ :=
      isOrderedTiling_union (htil a (mem_insert_self a J)) hJ_til ha_disj
    rw [biUnion_insert]
    exact ⟨hU_til, by rw [Finset.union_biUnion, hJ_eq, biUnion_insert],
      by rw [hU_card, hJ_card, sum_insert ha]⟩

private lemma isOrderedTiling_map_orderedCopy {W V₁ V₂ : Type*} [Preorder W] [Preorder V₁]
    [Preorder V₂] [DecidableEq V₁] [DecidableEq V₂] {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (g : OrderedCopy G₁ G₂) {ℳ : Finset (Finset V₁)}
    (hℳ : H.IsOrderedTiling G₁ ℳ) :
    H.IsOrderedTiling G₂ (ℳ.image (Finset.image g)) ∧
      (ℳ.image (Finset.image g)).biUnion id = (ℳ.biUnion id).image g ∧
      #((ℳ.image (Finset.image g)).biUnion id) = #(ℳ.biUnion id) := by
  rcases isOrderedTiling_iff.mp hℳ with ⟨hdisj, hcopy⟩
  have hbi : (ℳ.image (Finset.image g)).biUnion id = (ℳ.biUnion id).image g := by
    ext v; simp only [mem_biUnion, mem_image, id_eq]
    exact ⟨fun ⟨_, ⟨S, hS, rfl⟩, hv⟩ ↦ let ⟨x, hx, hEq⟩ := mem_image.mp hv; ⟨x, ⟨S, hS, hx⟩, hEq⟩,
      fun ⟨x, ⟨S, hS, hx⟩, hEq⟩ ↦ ⟨S.image g, ⟨S, hS, rfl⟩, mem_image.mpr ⟨x, hx, hEq⟩⟩⟩
  refine ⟨isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩,
    hbi, by rw [hbi, card_image_of_injective _ g.injective]⟩
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_image.mp hv₁ with ⟨x, hx, rfl⟩; rcases mem_image.mp hv₂ with ⟨y, hy, hEq⟩
    exact Finset.disjoint_left.mp (hdisj hS hT fun hST ↦ hne (hST ▸ rfl)) hx (g.injective hEq ▸ hy)
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases spansOrderedCopy_iff.mp (hcopy S hS) with ⟨f, hf⟩
    refine spansOrderedCopy_iff.mpr ⟨g.comp f, ?_⟩
    ext v; simp only [Set.mem_range, OrderedCopy.comp_apply, coe_image, Set.mem_image, mem_coe]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨f w, mem_coe.mp (hf ▸ Set.mem_range_self w), hw⟩,
      fun ⟨x, hx, hgx⟩ ↦ let ⟨w, hw⟩ := hf.symm ▸ mem_coe.mpr hx; ⟨w, hw ▸ hgx⟩⟩

end OrderedTilingHelpers

/-! ### 2. Proportional ordered tilings from simple bottlegraphs -/

section SimpleBottlegraphTiling

private def blowupCongrIso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (e : G₁ ≃g G₂) (t : ℕ) :
    PaperLib.SimpleGraph.uniformBlowup G₁ t ≃g PaperLib.SimpleGraph.uniformBlowup G₂ t where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl (Fin t))
  map_rel_iff' := by simp [PaperLib.SimpleGraph.uniformBlowup_adj, e.map_rel_iff]

private lemma orderedCopy_orderedCompleteMultipartite_of_sets {k n : ℕ} (G : SimpleGraph (Fin n))
    (s : Fin k → ℕ) (V : Fin k → Finset (Fin n)) (hcard : ∀ j : Fin k, #(V j) = s j)
    (hord : ∀ i j : Fin k, i < j → ∀ u ∈ V i, ∀ v ∈ V j, u < v)
    (hadj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j, G.Adj u v) :
    ∃ f : OrderedCopy (orderedCompleteMultipartite s) G,
      Finset.univ.image f = Finset.univ.biUnion V := by
  let emb : Fin (∑ j : Fin k, s j) → Fin n := fun w ↦
    let p := (intervalSigmaEquiv s).symm w; (V p.1).orderEmbOfFin (hcard p.1) p.2
  have hemb_mem : ∀ w, emb w ∈ V (intervalPart s w) := fun w ↦
    Finset.orderEmbOfFin_mem (V (intervalPart s w)) (hcard _) _
  have hemb_mono : StrictMono emb := fun u v huv ↦ by
    rcases eq_or_lt_of_le (monotone_intervalPart s huv.le) with hEq | hlt
    · have hpu := (intervalPart_eq_iff s u (intervalPart s u)).mp rfl
      have hpv := (intervalPart_eq_iff s v (intervalPart s v)).mp rfl
      have hidx_lt : ((intervalSigmaEquiv s).symm u).2.val <
          ((intervalSigmaEquiv s).symm v).2.val := by
        change u.val - intervalPrefixSum s (intervalPart s u) <
          v.val - intervalPrefixSum s (intervalPart s v)
        have : u.val < v.val := huv; rw [hEq] at hpu ⊢; omega
      have hcast : ∀ {i j : Fin k} (hij : i = j) (a : Fin (s i)),
          (V i).orderEmbOfFin (hcard i) a =
            (V j).orderEmbOfFin (hcard j) ⟨a.val, hij ▸ a.isLt⟩ := by rintro i _ rfl _; rfl
      have hEq_fst : ((intervalSigmaEquiv s).symm u).1 = ((intervalSigmaEquiv s).symm v).1 := by
        simpa using hEq
      dsimp only [emb]; rw [hcast hEq_fst ((intervalSigmaEquiv s).symm u).2]
      exact ((V ((intervalSigmaEquiv s).symm v).1).orderEmbOfFin (hcard _)).strictMono
        (Fin.lt_def.mpr hidx_lt)
    · exact hord _ _ hlt (emb u) (hemb_mem u) (emb v) (hemb_mem v)
  let f : OrderedCopy (orderedCompleteMultipartite s) G :=
    OrderedCopy.ofStrictMono emb hemb_mono fun {u v} h ↦
      hadj _ _ ((orderedCompleteMultipartite_adj s).mp h) (emb u) (hemb_mem u) (emb v) (hemb_mem v)
  refine ⟨f, ?_⟩
  ext x; simp only [mem_image, mem_univ, true_and, mem_biUnion, f, OrderedCopy.ofStrictMono_apply]
  refine ⟨fun ⟨w, hwx⟩ ↦ hwx ▸ ⟨intervalPart s w, hemb_mem w⟩, fun ⟨j, hxj⟩ ↦ ?_⟩
  have hx_rng : x ∈ Set.range ((V j).orderEmbOfFin (hcard j)) := by rwa [Finset.range_orderEmbOfFin]
  rcases hx_rng with ⟨a, rfl⟩
  exact ⟨intervalSigmaEquiv s ⟨j, a⟩, by dsimp only [emb]; rw [Equiv.symm_apply_apply]⟩

private lemma extract_one_simpleBottlegraph_step {h k n : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} (hb : H.IsSimpleBottlegraph sizes) {G : SimpleGraph (Fin n)}
    (A : Fin k → Finset (Fin n))
    (hadj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v)
    (hcard : ∀ i : Fin k, k * sizes i ≤ #(A i)) :
    ∃ (S : Fin k → Finset (Fin n)) (ℳ : Finset (Finset (Fin n))),
      (∀ i : Fin k, S i ⊆ A i) ∧
      (∀ i : Fin k, #(S i) = sizes i) ∧
      H.IsOrderedTiling G ℳ ∧
      ℳ.biUnion id ⊆ Finset.univ.biUnion S ∧
      #(ℳ.biUnion id) = ∑ i : Fin k, sizes i := by
  classical
  rcases isSimpleBottlegraph_iff.mp hb with ⟨hk1, _, hbot⟩
  obtain ⟨S₀, σ, hS₀_sub, hS₀_card, hS₀_ord⟩ := exists_ordered_subsets_of_finset_family hk1 A
  have hS₀_ge : ∀ i : Fin k, sizes i ≤ #(S₀ i) := fun i ↦ by
    have hdiv : sizes i ≤ #(A i) / k :=
      (Nat.le_div_iff_mul_le hk1).mpr (by rw [mul_comm]; exact hcard i)
    exact hdiv.trans (hS₀_card i)
  let S : Fin k → Finset (Fin n) := fun i ↦ (exists_subset_card_eq (hS₀_ge i)).choose
  have hS_sub_S₀ : ∀ i, S i ⊆ S₀ i := fun i ↦ (exists_subset_card_eq (hS₀_ge i)).choose_spec.1
  have hS_card : ∀ i, #(S i) = sizes i := fun i ↦ (exists_subset_card_eq (hS₀_ge i)).choose_spec.2
  have hS_sub : ∀ i : Fin k, S i ⊆ A i := fun i ↦ (hS_sub_S₀ i).trans (hS₀_sub i)
  let V : Fin k → Finset (Fin n) := fun j ↦ S (σ.symm j)
  obtain ⟨fB, hfB_img⟩ := orderedCopy_orderedCompleteMultipartite_of_sets G
    (fun j ↦ sizes (σ.symm j)) V (fun j ↦ hS_card (σ.symm j))
    (fun i j hij u hu v hv ↦ hS₀_ord (σ.symm i) (σ.symm j) (by simpa using hij)
      u (hS_sub_S₀ _ hu) v (hS_sub_S₀ _ hv))
    (fun i j hij u hu v hv ↦ hadj (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)
      u (hS_sub _ hu) v (hS_sub _ hv))
  obtain ⟨ℳ₀, hℳ₀_til, hℳ₀_cov⟩ := hbot σ.symm
  obtain ⟨hℳ_til, hℳ_bi, hℳ_card⟩ := isOrderedTiling_map_orderedCopy fB hℳ₀_til
  refine ⟨S, ℳ₀.image (Finset.image fB), hS_sub, hS_card, hℳ_til, ?_, ?_⟩
  · have hV_eq : Finset.univ.biUnion V = Finset.univ.biUnion S := by
      ext v; simp only [mem_biUnion, mem_univ, true_and, V]
      exact ⟨fun ⟨j, hv⟩ ↦ ⟨σ.symm j, hv⟩, fun ⟨i, hv⟩ ↦ ⟨σ i, by simpa using hv⟩⟩
    exact hℳ_bi.subset.trans ((image_subset_image (subset_univ _)).trans_eq (hfB_img.trans hV_eq))
  · rw [hℳ_card, hℳ₀_cov, card_univ, Fintype.card_fin]
    exact Fintype.sum_equiv σ.symm (fun j ↦ sizes (σ.symm j)) sizes fun _ ↦ rfl

private lemma extract_many_simpleBottlegraph_steps {h k n : ℕ} {H : SimpleGraph (Fin h)}
    {sizes : Fin k → ℕ} (hb : H.IsSimpleBottlegraph sizes) {G : SimpleGraph (Fin n)} (q : ℕ)
    (A : Fin k → Finset (Fin n)) (hadj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v)
    (hcard : ∀ i : Fin k, (q + (k - 1)) * sizes i ≤ #(A i)) :
    ∃ ℳ : Finset (Finset (Fin n)), H.IsOrderedTiling G ℳ ∧
      ℳ.biUnion id ⊆ Finset.univ.biUnion A ∧
      #(ℳ.biUnion id) = q * ∑ i : Fin k, sizes i := by
  classical
  have hk1 : 1 ≤ k := (isSimpleBottlegraph_iff.mp hb).1
  induction q generalizing A with
  | zero => exact ⟨∅, isOrderedTiling_empty H G, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨S, ℳ₁, hS_sub, hS_card, hℳ₁_til, hℳ₁_sub, hℳ₁_cov⟩ :=
      extract_one_simpleBottlegraph_step hb A hadj fun i ↦
        (Nat.mul_le_mul_right _ (by omega : k ≤ q + 1 + (k - 1))).trans (hcard i)
    let A' : Fin k → Finset (Fin n) := fun i ↦ A i \ S i
    have hA'_card : ∀ i : Fin k, (q + (k - 1)) * sizes i ≤ #(A' i) := fun i ↦ by
      dsimp only [A']; rw [card_sdiff_of_subset (hS_sub i), hS_card i]
      have h1 := hcard i
      rw [show q + 1 + (k - 1) = (q + (k - 1)) + 1 by omega, Nat.add_one_mul] at h1; omega
    obtain ⟨ℳ₂, hℳ₂_til, hℳ₂_sub, hℳ₂_cov⟩ := ih A'
      (fun i j hij u hu v hv ↦ hadj i j hij u (sdiff_subset hu) v (sdiff_subset hv)) hA'_card
    have hSA'_disj : Disjoint (Finset.univ.biUnion S) (Finset.univ.biUnion A') := by
      refine Finset.disjoint_left.mpr fun v hvS hvA' ↦ ?_
      rcases mem_biUnion.mp hvS with ⟨i, -, hvi⟩; rcases mem_biUnion.mp hvA' with ⟨j, -, hvj⟩
      by_cases hij : i = j
      · subst hij; exact (mem_sdiff.mp hvj).2 hvi
      · exact G.loopless.irrefl v (hadj i j hij v (hS_sub i hvi) v (sdiff_subset hvj))
    obtain ⟨hU_til, hU_card⟩ := isOrderedTiling_union hℳ₁_til hℳ₂_til
      (hSA'_disj.mono hℳ₁_sub hℳ₂_sub)
    refine ⟨ℳ₁ ∪ ℳ₂, hU_til, Finset.union_biUnion.subset.trans (union_subset
      (hℳ₁_sub.trans (biUnion_mono fun i _ ↦ hS_sub i))
      (hℳ₂_sub.trans (biUnion_mono fun i _ ↦ sdiff_subset))), ?_⟩
    rw [hU_card, hℳ₁_cov, hℳ₂_cov, Nat.succ_mul]; ring

/-- **Proportional ordered tilings from simple bottlegraphs.** Let `H` be an ordered graph on
`Fin h` with `2 ≤ H.intervalChromaticNumber`, and let `sizes : Fin k → ℕ` be a simple bottlegraph
of `H`. For any `y ∈ (0, 1)` and `η > 0`, every sufficiently large ordered graph `G` on `Fin n` with
minimum degree at least `(1 - 1 / χ_cr(B)) * n` admits a proportional ordered `H`-tiling covering
at least `(y - η) * n` vertices. -/
theorem exists_propOrderedTiling_of_isSimpleBottlegraph {h k : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) {sizes : Fin k → ℕ} (hb : H.IsSimpleBottlegraph sizes)
    {y η : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / (completeMultipartiteGraph
        (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber) * (n : ℝ) ≤
        (G.minDegree : ℝ) →
      H.HasPropOrderedTiling G (y - η) := by
  classical
  by_cases hηy : y ≤ η
  · refine ⟨0, fun n _ G _ _ ↦ hasPropOrderedTiling_iff.mpr ⟨∅, isOrderedTiling_empty H G, ?_⟩⟩
    simp only [biUnion_empty, card_empty, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  push Not at hηy
  rcases isSimpleBottlegraph_iff.mp hb with ⟨hk1, hpos, -⟩
  have hk2 : 2 ≤ k := hχ.trans hb.isBottlegraph.intervalChromaticNumber_le
  set b : ℕ := ∑ i : Fin k, sizes i; let i₀ : Fin k := ⟨0, hk1⟩
  have hb_pos : 1 ≤ b :=
    lt_of_lt_of_le (hpos i₀) (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀))
  set t : ℕ := max k (⌈2 * (k : ℝ) / η⌉₊ + 1)
  have ht_ge_k : k ≤ t := le_max_left _ _; have ht1 : 1 ≤ t := hk1.trans ht_ge_k
  have hkt_le : (k : ℝ) / (t : ℝ) ≤ η / 2 := by
    have hceil : 2 * (k : ℝ) / η ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
    rw [div_le_iff₀ (by exact_mod_cast ht1 : (0 : ℝ) < (t : ℝ))]
    linarith [(div_le_iff₀ hη).mp hceil]
  let B := completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))
  let Bt : SimpleGraph (Fin (b * t)) := orderedBlowup (orderedCompleteMultipartite sizes) t
  let eBt : Bt ≃g PaperLib.SimpleGraph.uniformBlowup B t :=
    (orderedBlowupIsoUniformBlowup (orderedCompleteMultipartite sizes) t).trans
      (blowupCongrIso (orderedCompleteMultipartiteIso sizes) t)
  have hBt_χ : 2 ≤ Bt.chromaticNumber.toNat := by
    rw [chromaticNumber_congr eBt, PaperLib.SimpleGraph.chromaticNumber_uniformBlowup B ht1,
      chromaticNumber_toNat_completeMultipartite sizes hpos]; exact hk2
  have hBt_cr : Bt.criticalChromaticNumber = B.criticalChromaticNumber := by
    rw [criticalChromaticNumber_congr eBt, criticalChromaticNumber_uniformBlowup B ht1]
  obtain ⟨n₀, hn₀⟩ := komlos_tiling (Nat.mul_pos hb_pos ht1) Bt hBt_χ hy0 hy1 (half_pos hη)
  refine ⟨n₀, fun n hn G _ hdeg ↦ ?_⟩
  have hthresh : Bt.komlosThreshold y ≤ 1 - 1 / B.criticalChromaticNumber :=
    hBt_cr ▸ Bt.komlosThreshold_le_one_sub_inv_criticalChromaticNumber hBt_χ hy1.le
  obtain ⟨ℬ, hℬ_disj, hℬ_copy, hℬ_cov⟩ :=
    hn₀ n hn G ((mul_le_mul_of_nonneg_right hthresh (Nat.cast_nonneg n)).trans hdeg)
  have hper_T : ∀ T ∈ ℬ, ∃ ℳ_T : Finset (Finset (Fin n)),
      H.IsOrderedTiling G ℳ_T ∧ ℳ_T.biUnion id ⊆ T ∧
      (1 - (k : ℝ) / (t : ℝ)) * (#T : ℝ) ≤ (#(ℳ_T.biUnion id) : ℝ) := fun T hT ↦ by
    obtain ⟨g₀, hg₀_rng⟩ := hℬ_copy T hT
    let g : (PaperLib.SimpleGraph.uniformBlowup B t).Copy G := g₀.comp eBt.symm.toCopy
    let A : Fin k → Finset (Fin n) := fun i ↦
      (Finset.univ : Finset (Fin (sizes i) × Fin t)).image fun p ↦ g (⟨i, p.1⟩, p.2)
    have hA_sub : Finset.univ.biUnion A ⊆ T := fun v hv ↦ by
      rcases mem_biUnion.mp hv with ⟨i, -, hvi⟩; rcases mem_image.mp hvi with ⟨p, -, rfl⟩
      exact mem_coe.mp (hg₀_rng ▸ Set.mem_range_self (eBt.symm _))
    have hA_adj : ∀ i j : Fin k, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v :=
      fun i j hij u hu v hv ↦ by
        rcases mem_image.mp hu with ⟨p₁, -, rfl⟩; rcases mem_image.mp hv with ⟨p₂, -, rfl⟩
        exact g.toHom.map_adj (by simpa [PaperLib.SimpleGraph.uniformBlowup_adj, B] using hij)
    have hA_card : ∀ i : Fin k, ((t - k) + (k - 1)) * sizes i ≤ #(A i) := fun i ↦ by
      have hinj : Injective (fun p : Fin (sizes i) × Fin t ↦ g (⟨i, p.1⟩, p.2)) := fun p₁ p₂ hEq ↦
        Prod.ext (eq_of_heq (Sigma.ext_iff.mp (Prod.mk.inj (g.injective hEq)).1).2)
          (Prod.mk.inj (g.injective hEq)).2
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, mul_comm (sizes i) t]
      exact Nat.mul_le_mul_right (sizes i) (by omega)
    obtain ⟨ℳ_T, hℳ_T_til, hℳ_T_sub, hℳ_T_cov⟩ :=
      extract_many_simpleBottlegraph_steps hb (t - k) A hA_adj hA_card
    have hT_card : #T = b * t := (SpansCopy.card_eq ⟨g₀, hg₀_rng⟩).trans (Fintype.card_fin _)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hfactor : (1 - (k : ℝ) / (t : ℝ)) * (#T : ℝ) = ((t - k : ℕ) : ℝ) * (b : ℝ) := by
      rw [hT_card, Nat.cast_mul, Nat.cast_sub ht_ge_k]; field_simp [ht_pos.ne']
    refine ⟨ℳ_T, hℳ_T_til, hℳ_T_sub.trans hA_sub, ?_⟩
    rw [hfactor, hℳ_T_cov, Nat.cast_mul]
  choose F hF_til hF_sub hF_cov using fun T : {T // T ∈ ℬ} ↦ hper_T T.val T.property
  let F' : Finset (Fin n) → Finset (Finset (Fin n)) := fun T ↦ if hT : T ∈ ℬ then F ⟨T, hT⟩ else ∅
  have hF'_til : ∀ T ∈ ℬ, H.IsOrderedTiling G (F' T) := fun T hT ↦ by
    dsimp only [F']; rw [dite_eq_left hT]; exact hF_til ⟨T, hT⟩
  have hF'_sub : ∀ T ∈ ℬ, (F' T).biUnion id ⊆ T := fun T hT ↦ by
    dsimp only [F']; rw [dite_eq_left hT]; exact hF_sub ⟨T, hT⟩
  have hF'_disj : (ℬ : Set (Finset (Fin n))).PairwiseDisjoint fun T ↦ (F' T).biUnion id :=
    fun T₁ hT₁ T₂ hT₂ hne ↦ (hℬ_disj hT₁ hT₂ hne).mono (hF'_sub T₁ hT₁) (hF'_sub T₂ hT₂)
  obtain ⟨hM_til, -, hM_card⟩ := isOrderedTiling_biUnion ℬ F' hF'_til hF'_disj
  refine hasPropOrderedTiling_iff.mpr ⟨ℬ.biUnion F', hM_til, ?_⟩
  rw [Fintype.card_fin, hM_card, Nat.cast_sum]
  have hsum_ge : (1 - (k : ℝ) / (t : ℝ)) * (#(ℬ.biUnion id) : ℝ) ≤
      ∑ T ∈ ℬ, (#((F' T).biUnion id) : ℝ) := by
    rw [card_biUnion hℬ_disj, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun T hT ↦ ?_
    dsimp only [F']; rw [dite_eq_left hT]; exact hF_cov ⟨T, hT⟩
  have hstep1 : (1 - η / 2) * ((y - η / 2) * (n : ℝ)) ≤
      (1 - (k : ℝ) / (t : ℝ)) * (#(ℬ.biUnion id) : ℝ) :=
    (mul_le_mul_of_nonneg_left hℬ_cov (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hstep2 : (y - η) * (n : ℝ) ≤ (1 - η / 2) * ((y - η / 2) * (n : ℝ)) := by
    have hquad : y - η ≤ (1 - η / 2) * (y - η / 2) := by nlinarith
    exact (mul_le_mul_of_nonneg_right hquad (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _)
  exact hstep2.trans (hstep1.trans hsum_ge)

end SimpleBottlegraphTiling

/-! ### 3. Balogh–Li–Treglown almost-perfect ordered tiling theorem -/

section AlmostPerfectOrderedTiling

private lemma exists_isOrderedTiling_of_eq_bot {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h))
    (hbot : H = ⊥) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ ℳ : Finset (Finset (Fin n)), H.IsOrderedTiling G ℳ ∧ #(ℳ.biUnion id) = (n / h) * h := by
  classical
  subst hbot; let q : ℕ := n / h; have hqh : q * h ≤ n := Nat.div_mul_le_self n h
  let f : Fin q → OrderedCopy (⊥ : SimpleGraph (Fin h)) G := fun k ↦
    OrderedCopy.ofStrictMono (fun i : Fin h ↦ ⟨k.val * h + i.val, by
        have hk : (k.val + 1) * h ≤ q * h := Nat.mul_le_mul_right h k.isLt
        have hi : i.val < h := i.isLt
        have hadd : k.val * h + h = (k.val + 1) * h := by ring
        omega⟩)
      (fun i₁ i₂ hlt ↦ Fin.lt_def.mpr (by have : i₁.val < i₂.val := hlt; dsimp only; omega))
      (fun h ↦ h.elim)
  let blk : Fin q → Finset (Fin n) := fun k ↦ Finset.univ.image (f k)
  have hblk_disj : Pairwise fun k₁ k₂ : Fin q ↦ Disjoint (blk k₁) (blk k₂) := fun k₁ k₂ hne ↦ by
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases mem_image.mp hv₁ with ⟨i₁, -, rfl⟩; rcases mem_image.mp hv₂ with ⟨i₂, -, hEq⟩
    have hval : k₂.val * h + i₂.val = k₁.val * h + i₁.val := congrArg Fin.val hEq
    have hdiv₁ : (h * k₁.val + i₁.val) / h = k₁.val := by
      rw [Nat.mul_add_div hh, Nat.div_eq_of_lt i₁.isLt, add_zero]
    have hdiv₂ : (h * k₂.val + i₂.val) / h = k₂.val := by
      rw [Nat.mul_add_div hh, Nat.div_eq_of_lt i₂.isLt, add_zero]
    rw [mul_comm k₂.val h, mul_comm k₁.val h] at hval
    exact hne (Fin.ext (by rw [← hdiv₁, ← hdiv₂, hval]))
  refine ⟨Finset.univ.image blk,
    isOrderedTiling_iff.mpr ⟨fun S hS T hT hST ↦ ?_, fun S hS ↦ ?_⟩, ?_⟩
  · rcases mem_image.mp (mem_coe.mp hS) with ⟨k₁, -, rfl⟩
    rcases mem_image.mp (mem_coe.mp hT) with ⟨k₂, -, rfl⟩
    exact hblk_disj fun hEq ↦ hST (congrArg blk hEq)
  · rcases mem_image.mp hS with ⟨k, -, rfl⟩
    exact spansOrderedCopy_iff.mpr ⟨f k, by ext v; simp [blk]⟩
  · have hbi : (Finset.univ.image blk).biUnion id = Finset.univ.biUnion blk := by ext v; simp
    have hcard : ∀ k : Fin q, #(blk k) = h := fun k ↦ by
      rw [card_image_of_injective _ (f k).injective, card_univ, Fintype.card_fin]
    rw [hbi, card_biUnion (fun _ _ _ _ hne ↦ hblk_disj hne)]
    simp_rw [hcard]; rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private def apexPad {n : ℕ} (G : SimpleGraph (Fin n)) (u : ℕ) : SimpleGraph (Fin (n + u)) where
  Adj i j := if hi : i.val < n then if hj : j.val < n then G.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩ else True
    else if _ : j.val < n then True else i ≠ j
  symm.symm i j h := by
    by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp only [hi, hj, ↓reduceDIte] at h ⊢
        <;>
      exact h.symm
  loopless.irrefl i h := by
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte] at h; exact G.loopless.irrefl _ h
    · simp only [hi, ↓reduceDIte, ne_eq, not_true_eq_false] at h

private instance instDecidableRelApexPadAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : ℕ) : DecidableRel (apexPad G u).Adj :=
  fun _ _ ↦ by dsimp only [apexPad]; exact inferInstance

private lemma minDegree_apexPad_ge {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u : ℕ) : G.minDegree + u ≤ (apexPad G u).minDegree := by
  have hne : Nonempty (Fin (n + u)) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨i, hi_min⟩ := (apexPad G u).exists_minimal_degree_vertex
  rw [hi_min, ← (apexPad G u).card_neighborFinset_eq_degree]
  by_cases hi : i.val < n
  · let i₀ : Fin n := ⟨i.val, hi⟩
    let origNbrs := (G.neighborFinset i₀).image (Fin.castAdd u)
    let apexNbrs := (Finset.univ : Finset (Fin u)).image (Fin.natAdd n)
    have hdisj : Disjoint origNbrs apexNbrs := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rcases mem_image.mp hv₁ with ⟨a, -, rfl⟩; rcases mem_image.mp hv₂ with ⟨b, -, hEq⟩
      have hval : n + b.val = a.val := congrArg Fin.val hEq; have := a.isLt; omega
    have hsub : origNbrs ∪ apexNbrs ⊆ (apexPad G u).neighborFinset i := fun v hv ↦ by
      rw [mem_neighborFinset]
      rcases mem_union.mp hv with hv₁ | hv₂
      · rcases mem_image.mp hv₁ with ⟨a, ha, rfl⟩
        change (if hi' : i.val < n then if hj' : (Fin.castAdd u a).val < n then _ else True else _)
        rw [dite_eq_left hi, dite_eq_left (show (Fin.castAdd u a).val < n from a.isLt)]
        exact (G.mem_neighborFinset i₀ a).mp ha
      · rcases mem_image.mp hv₂ with ⟨b, -, rfl⟩
        change (if hi' : i.val < n then if hj' : (Fin.natAdd n b).val < n then _ else True else _)
        rw [dite_eq_left hi, dite_eq_right (show ¬ (Fin.natAdd n b).val < n by simp)]; trivial
    calc G.minDegree + u ≤ G.degree i₀ + u := Nat.add_le_add_right (G.minDegree_le_degree i₀) u
      _ = #(origNbrs ∪ apexNbrs) := by
          rw [card_union_of_disjoint hdisj, card_image_of_injective _ (Fin.castAdd_injective n u),
            card_image_of_injective _ (Fin.natAdd_injective u n), card_univ, Fintype.card_fin,
            G.card_neighborFinset_eq_degree i₀]
      _ ≤ #((apexPad G u).neighborFinset i) := card_le_card hsub
  · have hsub : Finset.univ.erase i ⊆ (apexPad G u).neighborFinset i := fun j hj ↦ by
      rw [mem_neighborFinset]
      change (if hi' : i.val < n then _ else if hj' : j.val < n then True else i ≠ j)
      rw [dite_eq_right hi]
      by_cases hj_lt : j.val < n
      · rw [dite_eq_left hj_lt]; trivial
      · rw [dite_eq_right hj_lt]; exact (mem_erase.mp hj).1.symm
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hmin_lt : G.minDegree < n :=
      (G.minDegree_le_maxDegree.trans_lt G.maxDegree_lt_card_verts).trans_eq (Fintype.card_fin n)
    have herase : #(Finset.univ.erase i) = n + u - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have := card_le_card hsub; omega

private lemma restrict_tiling_from_apexPad {h n u : ℕ} {H : SimpleGraph (Fin h)}
    {G : SimpleGraph (Fin n)} {ℳ' : Finset (Finset (Fin (n + u)))}
    (hℳ' : H.IsOrderedTiling (apexPad G u) ℳ') :
    ∃ ℳ : Finset (Finset (Fin n)), H.IsOrderedTiling G ℳ ∧
      #(ℳ'.biUnion id) ≤ #(ℳ.biUnion id) + u * h := by
  classical
  rcases isOrderedTiling_iff.mp hℳ' with ⟨hdisj', hcopy'⟩
  let good := ℳ'.filter fun S ↦ ∀ v ∈ S, v.val < n
  let bad := ℳ'.filter fun S ↦ ¬ ∀ v ∈ S, v.val < n
  have hbad_card : #bad ≤ u := by
    have hex : ∀ S : {S // S ∈ bad}, ∃ v ∈ S.val, n ≤ v.val := fun S ↦ by
      have hnot := (mem_filter.mp S.property).2; push Not at hnot; exact hnot
    choose pick hpick_mem hpick_ge using hex
    let toApex : {S // S ∈ bad} → Fin u := fun S ↦
      ⟨(pick S).val - n, by have := (pick S).isLt; have := hpick_ge S; omega⟩
    have hinj : Injective toApex := fun S₁ S₂ hEq ↦ by
      have hval : (pick S₁).val - n = (pick S₂).val - n := congrArg Fin.val hEq
      have := hpick_ge S₁; have := hpick_ge S₂
      have hpEq : pick S₁ = pick S₂ := Fin.ext (by omega)
      by_contra hne
      exact Finset.disjoint_left.mp
        (hdisj' (mem_of_mem_filter _ S₁.property) (mem_of_mem_filter _ S₂.property)
            (Subtype.ext_iff.ne.mp hne))
        (hpick_mem S₁) (hpEq ▸ hpick_mem S₂)
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective toApex hinj
  have hbad_verts : #(bad.biUnion id) ≤ u * h := by
    calc #(bad.biUnion id) ≤ ∑ S ∈ bad, #S := card_biUnion_le
      _ = ∑ _S ∈ bad, h := sum_congr rfl fun S hS ↦
          ((hcopy' S (mem_of_mem_filter S hS)).card_eq).trans (Fintype.card_fin h)
      _ = #bad * h := by rw [sum_const, smul_eq_mul]
      _ ≤ u * h := Nat.mul_le_mul_right h hbad_card
  let pre : Finset (Fin (n + u)) → Finset (Fin n) :=
    fun S ↦ Finset.univ.filter fun v : Fin n ↦ Fin.castAdd u v ∈ S
  have hpre_img : ∀ S ∈ good, (pre S).image (Fin.castAdd u) = S := fun S hS ↦ by
    ext x; simp only [mem_image, mem_filter, mem_univ, true_and, pre]
    exact ⟨fun ⟨v, hvS, hEq⟩ ↦ hEq ▸ hvS,
      fun hxS ↦ ⟨⟨x.val, (mem_filter.mp hS).2 x hxS⟩, hxS, Fin.ext rfl⟩⟩
  let ℳ : Finset (Finset (Fin n)) := good.image pre
  have hℳ_til : H.IsOrderedTiling G ℳ := by
    refine isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩
    · rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
      exact Finset.disjoint_left.mpr fun v hvS hvT ↦ Finset.disjoint_left.mp
        (hdisj' (mem_of_mem_filter S hS) (mem_of_mem_filter T hT) fun hEq ↦ hne (hEq ▸ rfl))
        (mem_filter.mp hvS).2 (mem_filter.mp hvT).2
    · rcases mem_image.mp hA with ⟨S, hS, rfl⟩
      rcases spansOrderedCopy_iff.mp (hcopy' S (mem_of_mem_filter S hS)) with ⟨f, hf⟩
      have hfw_lt : ∀ w : Fin h, (f w).val < n := fun w ↦
        (mem_filter.mp hS).2 (f w) (mem_coe.mp (hf ▸ Set.mem_range_self w))
      let f₀ : OrderedCopy H G :=
        OrderedCopy.ofStrictMono (fun w : Fin h ↦ ⟨(f w).val, hfw_lt w⟩)
          (fun _ _ hlt ↦ f.strictMono hlt)
          (fun {w₁ w₂} hadj ↦ by
            have hadj' := f.map_adj hadj
            change (if hi' : (f w₁).val < n then if hj' : (f w₂).val < n then _ else True
              else _) at hadj'
            rwa [dite_eq_left (hfw_lt w₁), dite_eq_left (hfw_lt w₂)] at hadj')
      refine spansOrderedCopy_iff.mpr ⟨f₀, ?_⟩
      ext v; simp only [Set.mem_range, mem_coe, mem_filter, mem_univ, true_and, pre]
      exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ mem_coe.mp (hf ▸ Set.mem_range_self w),
        fun hvS ↦ let ⟨w, hw⟩ := hf.symm ▸ mem_coe.mpr hvS
          ⟨w, Fin.ext (show (f₀ w).val = v.val from congrArg (@Fin.val (n + u)) hw)⟩⟩
  have hgood_card : #(good.biUnion id) = #(ℳ.biUnion id) := by
    have himg_bi : (ℳ.biUnion id).image (Fin.castAdd u) = good.biUnion id := by
      ext x; simp only [mem_image, mem_biUnion, id_eq, ℳ]
      refine ⟨fun ⟨v, ⟨_, ⟨S, hS, rfl⟩, hv⟩, hx⟩ ↦ hx ▸ ⟨S, hS, (mem_filter.mp hv).2⟩, ?_⟩
      rintro ⟨S, hS, hxS⟩
      rcases mem_image.mp ((hpre_img S hS).symm ▸ hxS) with ⟨v, hv, rfl⟩
      exact ⟨v, ⟨pre S, ⟨S, hS, rfl⟩, hv⟩, rfl⟩
    rw [← himg_bi, card_image_of_injective _ (Fin.castAdd_injective n u)]
  have hsub_gb : ℳ' ⊆ good ∪ bad := fun S hS ↦
    if h : ∀ v ∈ S, v.val < n then mem_union_left _ (mem_filter.mpr ⟨hS, h⟩)
    else mem_union_right _ (mem_filter.mpr ⟨hS, h⟩)
  refine ⟨ℳ, hℳ_til, ?_⟩
  calc #(ℳ'.biUnion id)
      ≤ #((good ∪ bad).biUnion id) :=
        card_le_card (biUnion_subset_biUnion_of_subset_left id hsub_gb)
    _ ≤ #(good.biUnion id) + #(bad.biUnion id) := by
        rw [Finset.union_biUnion]; exact card_union_le _ _
    _ ≤ #(ℳ.biUnion id) + u * h := by rw [hgood_card]; exact Nat.add_le_add_left hbad_verts _

/-- **Balogh–Li–Treglown almost-perfect ordered tiling theorem.** For every ordered graph `H` on
`Fin h` with `2 ≤ H.intervalChromaticNumber` and every `η > 0`, every sufficiently large ordered
graph `G` on `Fin n` with minimum degree at least `(1 - 1 / H.orderedCriticalChromaticNumber) * n`
contains an ordered `H`-tiling covering at least `(1 - η) * n` vertices. -/
theorem blt_almost_perfect_ordered_tiling {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H.HasPropOrderedTiling G (1 - η) := by
  classical
  by_cases hη1 : 1 ≤ η
  · refine ⟨0, fun n _ G _ _ ↦ hasPropOrderedTiling_iff.mpr ⟨∅, isOrderedTiling_empty H G, ?_⟩⟩
    simp only [biUnion_empty, card_empty, Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
  push Not at hη1
  have hh2 : 2 ≤ h := hχ.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  set cstar : ℝ := H.orderedCriticalChromaticNumber
  have hcstar_ge1 : 1 ≤ cstar := by
    have : (2 : ℝ) ≤ (H.intervalChromaticNumber : ℝ) := by exact_mod_cast hχ
    linarith [intervalChromaticNumber_sub_one_le_orderedCriticalChromaticNumber hχ]
  have hcstar_pos : 0 < cstar := by linarith
  set γ : ℝ := η / (4 * (h : ℝ)); have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < 1 / 8 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh2
    rw [show γ = η / (4 * (h : ℝ)) from rfl, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set η_ok : ℝ := γ / (2 * cstar)
  have hη_ok_pos : 0 < η_ok := by positivity
  let S_set : Set ℝ := {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), H.IsBottlegraph sizes ∧
    c = (completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))).criticalChromaticNumber}
  have hS_ne : S_set.Nonempty :=
    ⟨_, h, fun _ ↦ 1, (isSimpleBottlegraph_const_one (by omega) H).isBottlegraph, rfl⟩
  have hcstar_lt : sInf S_set < cstar + η_ok * cstar / 2 := by
    rw [← orderedCriticalChromaticNumber_def H]; linarith [mul_pos hη_ok_pos hcstar_pos]
  obtain ⟨cB, ⟨k, sizes, hb, rfl⟩, hcB_lt⟩ := exists_lt_of_csInf_lt hS_ne hcstar_lt
  obtain ⟨t₀, ht₀, htil_t₀⟩ := hb.exists_uniform_blowup
  let sizes' : Fin k → ℕ := fun i ↦ t₀ * sizes i
  have hb'_simp : H.IsSimpleBottlegraph sizes' :=
    ⟨hb.1, fun i ↦ Nat.mul_pos ht₀ (hb.2.1 i), fun σ ↦ htil_t₀ σ⟩
  let B := completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes i))
  let Bt := completeMultipartiteGraph (fun i : Fin k ↦ Fin (sizes' i))
  have hk2 : 2 ≤ k := hχ.trans hb.intervalChromaticNumber_le
  have hB_gt1 : 1 < B.criticalChromaticNumber := B.one_lt_criticalChromaticNumber (by
    rw [chromaticNumber_toNat_completeMultipartite sizes hb.2.1]; exact hk2)
  have hBt_cr : Bt.criticalChromaticNumber = B.criticalChromaticNumber := by
    let e : Bt ≃g PaperLib.SimpleGraph.uniformBlowup B t₀ :=
      { toEquiv :=
          { toFun := fun ⟨i, a⟩ ↦ (⟨i, (finProdFinEquiv.symm a).2⟩, (finProdFinEquiv.symm a).1)
            invFun := fun (⟨i, b⟩, r) ↦ ⟨i, finProdFinEquiv (r, b)⟩
            left_inv := fun ⟨i, a⟩ ↦ Sigma.ext rfl (heq_of_eq (finProdFinEquiv.apply_symm_apply a))
            right_inv := fun (⟨i, b⟩, r) ↦ by simp }
        map_rel_iff' {a b} := by
          rcases a with ⟨i, a⟩; rcases b with ⟨j, b⟩
          simp [Bt, B, PaperLib.SimpleGraph.uniformBlowup_adj, completeMultipartiteGraph] }
    rw [criticalChromaticNumber_congr e, criticalChromaticNumber_uniformBlowup B ht₀]
  have hB_thresh_le : 1 - 1 / Bt.criticalChromaticNumber ≤ 1 - 1 / cstar + η_ok := by
    rw [hBt_cr]
    have hprod_pos : 0 < cstar * B.criticalChromaticNumber := by positivity
    have hdiff_eq : (1 - 1 / B.criticalChromaticNumber) - (1 - 1 / cstar) =
        (B.criticalChromaticNumber - cstar) / (cstar * B.criticalChromaticNumber) := by
      field_simp [hcstar_pos.ne', (by linarith : B.criticalChromaticNumber ≠ 0)]; ring
    have hhalf_le : cstar / 2 ≤ cstar * B.criticalChromaticNumber := by nlinarith
    have hc_prod : B.criticalChromaticNumber - cstar < η_ok * (cstar * B.criticalChromaticNumber) :=
      calc B.criticalChromaticNumber - cstar < η_ok * cstar / 2 := by linarith
        _ = η_ok * (cstar / 2) := by ring
        _ ≤ η_ok * (cstar * B.criticalChromaticNumber) :=
          mul_le_mul_of_nonneg_left hhalf_le hη_ok_pos.le
    have hdiv_le : (B.criticalChromaticNumber - cstar) / (cstar * B.criticalChromaticNumber) ≤
        η_ok := (div_le_iff₀ hprod_pos).mpr hc_prod.le
    linarith
  set y : ℝ := 1 - η / 4
  have hy0 : 0 < y := by dsimp only [y]; linarith
  have hy1 : y < 1 := by dsimp only [y]; linarith
  obtain ⟨n₁, hn₁⟩ := exists_propOrderedTiling_of_isSimpleBottlegraph hχ hb'_simp hy0 hy1
    (by linarith : 0 < η / 4)
  set n₀ : ℕ := max (max n₁ 2) (⌈4 * (h : ℝ) / η⌉₊ + 1)
  refine ⟨n₀, fun n hn G _ hdeg ↦ ?_⟩
  have hn_ge2 : 2 ≤ n := ((le_max_right n₁ 2).trans (le_max_left _ _)).trans hn
  set u : ℕ := ⌈γ * (n : ℝ)⌉₊; have hu_lb : γ * (n : ℝ) ≤ (u : ℝ) := Nat.le_ceil _
  have hu_ub : (u : ℝ) ≤ γ * (n : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hγ_pos.le (Nat.cast_nonneg n))).le
  have hu_le_n : (u : ℝ) ≤ (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    nlinarith
  have hpad_min : (G.minDegree : ℝ) + (u : ℝ) ≤ ((apexPad G u).minDegree : ℝ) := by
    exact_mod_cast minDegree_apexPad_ge (by omega : 1 ≤ n) G u
  have hpad_deg : (1 - 1 / Bt.criticalChromaticNumber) * ((n + u : ℕ) : ℝ) ≤
      ((apexPad G u).minDegree : ℝ) := by
    rw [Nat.cast_add]
    have hid : (1 - 1 / cstar) * (n : ℝ) + (u : ℝ) =
        (1 - 1 / cstar) * ((n : ℝ) + (u : ℝ)) + (1 / cstar) * (u : ℝ) := by ring
    have hu_half : (γ / 2) * ((n : ℝ) + (u : ℝ)) ≤ (u : ℝ) := by nlinarith
    have hdiv_boost : η_ok * ((n : ℝ) + (u : ℝ)) ≤ (1 / cstar) * (u : ℝ) :=
      (show η_ok * ((n : ℝ) + (u : ℝ)) = (1 / cstar) * ((γ / 2) * ((n : ℝ) + (u : ℝ))) by
        dsimp only [η_ok]; ring) ▸ mul_le_mul_of_nonneg_left hu_half (by positivity)
    have hstep := mul_le_mul_of_nonneg_right hB_thresh_le (by positivity : 0 ≤ (n : ℝ) + (u : ℝ))
    linarith
  have hn₁_le : n₁ ≤ n + u :=
    (((le_max_left n₁ 2).trans (le_max_left _ _)).trans hn).trans (Nat.le_add_right n u)
  obtain ⟨ℳ', hℳ'_til, hℳ'_cov⟩ :=
    hasPropOrderedTiling_iff.mp (hn₁ (n + u) hn₁_le (apexPad G u) hpad_deg)
  obtain ⟨ℳ, hℳ_til, hℳ_loss⟩ := restrict_tiling_from_apexPad hℳ'_til
  refine hasPropOrderedTiling_iff.mpr ⟨ℳ, hℳ_til, ?_⟩
  rw [Fintype.card_fin] at hℳ'_cov ⊢
  have hloss_real : (#(ℳ'.biUnion id) : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) + (u : ℝ) * (h : ℝ) := by
    exact_mod_cast hℳ_loss
  have huh_ub : (u : ℝ) * (h : ℝ) ≤ (η / 4) * (n : ℝ) + (h : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hu_ub hh_pos.le
    have hsimp : γ * (n : ℝ) * (h : ℝ) = (η / 4) * (n : ℝ) := by
      dsimp only [γ]; field_simp [hh_pos.ne']
    linarith
  have hn_ceil : 4 * (h : ℝ) / η ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_right _ _).trans hn)))
  have hh_le_ηn : (h : ℝ) ≤ (η / 4) * (n : ℝ) := by linarith [(div_le_iff₀ hη).mp hn_ceil]
  rw [Nat.cast_add] at hℳ'_cov
  have hcov_nn : 0 ≤ (1 - η / 2) * (u : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg u)
  have hcov_simp : y - η / 4 = 1 - η / 2 := by dsimp only [y]; ring
  rw [hcov_simp] at hℳ'_cov
  linarith

/-- **Edgeless almost-perfect ordered tiling (`H = ⊥`).** For `1 ≤ h`, `H = ⊥`, and `η > 0`, every
sufficiently large ordered graph `G` on `Fin n` admits a `(1 - η)`-proportional ordered `H`-tiling
without any minimum-degree condition. -/
theorem blt_almost_perfect_ordered_tiling_of_eq_bot {h : ℕ} (hh : 1 ≤ h)
    (H : SimpleGraph (Fin h)) (hbot : H = ⊥) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)),
      H.HasPropOrderedTiling G (1 - η) := by
  refine ⟨⌈(h : ℝ) / η⌉₊, fun n hn G ↦ ?_⟩
  obtain ⟨ℳ, hℳ_til, hℳ_card⟩ := exists_isOrderedTiling_of_eq_bot hh H hbot n G
  refine hasPropOrderedTiling_iff.mpr ⟨ℳ, hℳ_til, ?_⟩
  rw [Fintype.card_fin, hℳ_card]
  have hh_le : (h : ℝ) ≤ η * (n : ℝ) := by
    have hceil : (h : ℝ) / η ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    linarith [(div_le_iff₀ hη).mp hceil]
  have hrem_nat : n < (n / h) * h + h := by
    have := Nat.div_add_mod n h; have := Nat.mod_lt n hh; rw [mul_comm]; omega
  have hcast : (n : ℝ) ≤ (((n / h) * h : ℕ) : ℝ) + (h : ℝ) := by exact_mod_cast hrem_nat.le
  linarith

end AlmostPerfectOrderedTiling

/-! ### 4. The Ordered Shokoufandeh–Zhao Conjecture -/

section OrderedShokoufandehZhao

/-- **Ordered Shokoufandeh–Zhao conjecture**: for every ordered graph `H` on `Fin h` with
`2 ≤ H.intervalChromaticNumber`, there exists a constant `C : ℕ` depending only on `H` such that
every ordered graph `G` on `Fin n` with minimum degree
`δ(G) ≥ (1 - 1 / H.orderedCriticalChromaticNumber) * n` contains an ordered `H`-tiling covering all
but at most `C` vertices. -/
def OrderedShokoufandehZhaoConjecture : Prop :=
  ∀ {h : ℕ} (H : SimpleGraph (Fin h)), 2 ≤ H.intervalChromaticNumber →
    ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      ∃ ℳ : Finset (Finset (Fin n)),
        H.IsOrderedTiling G ℳ ∧ (n : ℝ) - (C : ℝ) ≤ (#(ℳ.biUnion id) : ℝ)

/-- Definitional expansion of `SimpleGraph.OrderedShokoufandehZhaoConjecture`. -/
theorem orderedShokoufandehZhaoConjecture_def :
    OrderedShokoufandehZhaoConjecture =
      ∀ {h : ℕ} (H : SimpleGraph (Fin h)), 2 ≤ H.intervalChromaticNumber →
        ∃ C : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤ (G.minDegree : ℝ) →
          ∃ ℳ : Finset (Finset (Fin n)),
            H.IsOrderedTiling G ℳ ∧ (n : ℝ) - (C : ℝ) ≤ (#(ℳ.biUnion id) : ℝ) := rfl

/-- The ordered Shokoufandeh–Zhao conjecture directly implies the Balogh–Li–Treglown almost-perfect
ordered tiling theorem (`SimpleGraph.blt_almost_perfect_ordered_tiling`). -/
theorem OrderedShokoufandehZhaoConjecture.blt_almost_perfect
    (hconj : OrderedShokoufandehZhaoConjecture) {h : ℕ} (H : SimpleGraph (Fin h))
    (hχ : 2 ≤ H.intervalChromaticNumber) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (1 - 1 / H.orderedCriticalChromaticNumber) * (n : ℝ) ≤ (G.minDegree : ℝ) →
      H.HasPropOrderedTiling G (1 - η) := by
  obtain ⟨C, hC⟩ := hconj H hχ
  refine ⟨⌈(C : ℝ) / η⌉₊, fun n hn G _ hdeg ↦ ?_⟩
  obtain ⟨ℳ, hℳ_til, hℳ_cov⟩ := hC n G hdeg
  refine hasPropOrderedTiling_iff.mpr ⟨ℳ, hℳ_til, ?_⟩
  rw [Fintype.card_fin]
  have hceil : (C : ℝ) / η ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  linarith [(div_le_iff₀ hη).mp hceil]

end OrderedShokoufandehZhao

/-! ### 5. Concrete witnesses -/

section Witnesses

/-- Complete ordered graph on `Fin 4` admits a `1`-proportional ordered tiling by `pathGraph 2`. -/
theorem hasPropOrderedTiling_pathGraph_two_top_fin_four :
    (pathGraph 2).HasPropOrderedTiling (⊤ : SimpleGraph (Fin 4)) 1 :=
  hasPerfectOrderedTiling_pathGraph_two_top_fin_four.hasPropOrderedTiling_one

/-- Complete ordered graph on `Fin 5` admits a `(4 / 5)`-proportional ordered tiling by
`pathGraph 2`. -/
theorem hasPropOrderedTiling_pathGraph_two_top_fin_five :
    (pathGraph 2).HasPropOrderedTiling (⊤ : SimpleGraph (Fin 5)) (4 / 5) := by
  refine hasPropOrderedTiling_iff.mpr
    ⟨{{(0 : Fin 5), 1}, {2, 3}}, isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun S hS ↦ ?_⟩,
      ?_⟩
  · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> first | exact (hne rfl).elim | decide
  · rcases mem_insert.mp hS with rfl | hS
    · exact spansOrderedCopy_iff.mpr
        ⟨OrderedCopy.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 5) else 1)
          (by decide) (fun {u v} huv ↦ by revert u v huv; decide), by ext x; fin_cases x <;> simp⟩
    · rw [mem_singleton.mp hS]
      exact spansOrderedCopy_iff.mpr
        ⟨OrderedCopy.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then (2 : Fin 5) else 3)
          (by decide) (fun {u v} huv ↦ by revert u v huv; decide), by ext x; fin_cases x <;> simp⟩
  · rw [Fintype.card_fin, show ({{(0 : Fin 5), 1}, {2, 3}} : Finset (Finset (Fin 5))).biUnion id =
      {0, 1, 2, 3} by decide]; norm_num

/-- Non-tautology witness: `(⊤ : SimpleGraph (Fin 5))` has no perfect `pathGraph 2`-tiling. -/
theorem not_hasPerfectOrderedTiling_pathGraph_two_top_fin_five :
    ¬ (pathGraph 2).HasPerfectOrderedTiling (⊤ : SimpleGraph (Fin 5)) := fun hperf ↦ by
  have hdvd : 2 ∣ 5 := by simpa using (hasPerfectOrderedTiling_iff.mp hperf).dvd_card
  omega

end Witnesses

end SimpleGraph
