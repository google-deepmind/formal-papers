module

public import PaperLib.Combinatorics.Ramsey.SparseHostSubsampling
public import PaperLib.Combinatorics.HypergraphRegularity.KlrCounting

import Mathlib.Data.Set.Card

/-!
# Conditioned Subgraph-Star Probability Bounds for Sparse Regularity Inheritance
Discrete product-measure (`Finset.bernoulliWeight`) upper bounds on one-sided and two-sided
sparse regularity inheritance failures across spanning subgraphs `G ≤ F` on finite vertex types
`V`, conditioned on the pair-density uniformity event `IsUniformFrom`, proved under standard
Lean axioms.

## Main declarations

- `PaperLib.SimpleGraph.IsUniformFrom`, `PaperLib.SimpleGraph.isUniformFrom_def`,
  `PaperLib.SimpleGraph.isUniformFrom_iff`, `PaperLib.SimpleGraph.IsUniformFrom.mono_eta`,
  `PaperLib.SimpleGraph.IsUniformFrom.mono_s_min`, `PaperLib.SimpleGraph.isUniformFrom_top`,
  `PaperLib.SimpleGraph.not_isUniformFrom_bot`.
- `PaperLib.SimpleGraph.edgeSampleGraph_edgeSet_ncard_le`,
  `PaperLib.SimpleGraph.card_interedges_edgeSampleGraph`,
  `PaperLib.SimpleGraph.card_heavy_deg_lt_smin`.
- `PaperLib.SimpleGraph.subgraphBadCell`, `PaperLib.SimpleGraph.mem_subgraphBadCell`,
  `PaperLib.SimpleGraph.sum_bernoulliWeight_conditioned_subgraph_le`,
  `PaperLib.SimpleGraph.sum_triples_subgraphBadCell_lt`.
- `PaperLib.SimpleGraph.badOneSided_prob_lt`, `PaperLib.SimpleGraph.badTwoSided_prob_lt`.

## References

- S. Gerke, Y. Kohayakawa, V. Rödl, and A. Steger, *Small subsets inherit sparse ε-regularity*,
  J. Combin. Theory Ser. B **97** (2007), 34–56, DOI `10.1016/j.jctb.2006.03.004` (2006).
- Y. Kohayakawa, V. Rödl, M. Schacht, and E. Szemerédi, *Sparse partition universal graphs for
  graphs of bounded degree*, Adv. Math. **226** (2011), 5041–5065,
  DOI `10.1016/j.aim.2011.01.004`.
- S. Janson, T. Łuczak, and A. Rucinski, *Random Graphs*, Wiley, 2000, ISBN `9780471175414`.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, ISBN `9780199535255`.
* Yaping Mao, *The Erdős-Faudree Problems and the Isolate-Free Core*, arXiv:2604.16012 (2026)
  (CC BY 4.0). -/

public section

open Finset
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Pair-Density Uniformity Predicate and Basic Combinatorial Lemmas -/

section UniformityAndCombinatorics

/-- Two-sided `(η, p)`-edge-density uniformity across all disjoint pairs of size `≥ s_min`. -/
@[expose] def IsUniformFrom {V : Type*} (F : SimpleGraph V) [DecidableRel F.Adj]
    (η p : ℝ) (s_min : ℕ) : Prop :=
  ∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
    (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsUniformFrom`. -/
lemma isUniformFrom_def {V : Type*} (F : SimpleGraph V) [DecidableRel F.Adj]
    (η p : ℝ) (s_min : ℕ) :
    IsUniformFrom F η p s_min =
      (∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
        (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p) := rfl

/-- Equivalence characterization of `PaperLib.SimpleGraph.IsUniformFrom`. -/
lemma isUniformFrom_iff {V : Type*} {F : SimpleGraph V} [DecidableRel F.Adj]
    {η p : ℝ} {s_min : ℕ} :
    IsUniformFrom F η p s_min ↔
      ∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
        (1 - η) * p ≤ (F.edgeDensity X Y : ℝ) ∧ (F.edgeDensity X Y : ℝ) ≤ (1 + η) * p := Iff.rfl

/-- Monotonicity of `IsUniformFrom` in the tolerance parameter `η` when `0 ≤ p`. -/
lemma IsUniformFrom.mono_eta {V : Type*} {F : SimpleGraph V} [DecidableRel F.Adj]
    {η₁ η₂ p : ℝ} {s_min : ℕ} (h : IsUniformFrom F η₁ p s_min)
    (hη : η₁ ≤ η₂) (hp : 0 ≤ p) :
    IsUniformFrom F η₂ p s_min := by
  intro X Y hdisj hX hY
  rcases h X Y hdisj hX hY with ⟨hlo, hhi⟩
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hp).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hp)⟩

/-- Monotonicity of `IsUniformFrom` in the size threshold `s_min`. -/
lemma IsUniformFrom.mono_s_min {V : Type*} {F : SimpleGraph V} [DecidableRel F.Adj]
    {η p : ℝ} {s₁ s₂ : ℕ} (h : IsUniformFrom F η p s₁) (hs : s₁ ≤ s₂) :
    IsUniformFrom F η p s₂ :=
  fun X Y hdisj hX hY ↦ h X Y hdisj (hs.trans hX) (hs.trans hY)

/-- The complete graph `⊤` on `V` is `(η, 1)`-uniform from any threshold `1 ≤ s_min` when
`0 ≤ η`. -/
lemma isUniformFrom_top {V : Type*} [DecidableRel (⊤ : SimpleGraph V).Adj]
    {η : ℝ} {s_min : ℕ} (hη : 0 ≤ η) (hs_min : 1 ≤ s_min) :
    IsUniformFrom (⊤ : SimpleGraph V) η 1 s_min := by
  intro X Y hdisj hX hY
  have hint : (⊤ : SimpleGraph V).interedges X Y = X ×ˢ Y := by
    ext ⟨x, y⟩
    simp only [mem_interedges_iff, top_adj, mem_product]
    exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hx, hy, fun hEq ↦ Finset.disjoint_left.mp hdisj hx (hEq ▸ hy)⟩⟩
  have hX0 : (#X : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr (by omega)
  have hY0 : (#Y : ℝ) ≠ 0 := _root_.Nat.cast_ne_zero.mpr (by omega)
  have hed : ((⊤ : SimpleGraph V).edgeDensity X Y : ℝ) = 1 := by
    rw [edgeDensity_def, hint, card_product, Rat.cast_div, Rat.cast_natCast,
      _root_.Nat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
      div_self (mul_ne_zero hX0 hY0)]
  rw [hed]
  exact ⟨by linarith, by linarith⟩

/-- The empty graph `⊥` on a finite type `V` with `2 * s_min ≤ Fintype.card V` fails
`(η, p)`-uniformity whenever `η < 1` and `0 < p`. -/
lemma not_isUniformFrom_bot {V : Type*} [Fintype V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] {η p : ℝ} {s_min : ℕ}
    (hcard : 2 * s_min ≤ Fintype.card V) (hη : η < 1) (hp : 0 < p) :
    ¬ IsUniformFrom (⊥ : SimpleGraph V) η p s_min := by
  classical
  intro h
  obtain ⟨X, _, hX⟩ := exists_subset_card_eq (s := (univ : Finset V))
    (by rw [card_univ]; omega : s_min ≤ #(univ : Finset V))
  have hcard_sdiff : s_min ≤ #(univ \ X) := by
    rw [card_sdiff_of_subset (subset_univ X), card_univ, hX]
    omega
  obtain ⟨Y, hY_sub, hY⟩ := exists_subset_card_eq hcard_sdiff
  have hdisj : Disjoint X Y := disjoint_sdiff_self_right.mono_right hY_sub
  have hstep := (h X Y hdisj hX.ge hY.ge).1
  have hint : (⊥ : SimpleGraph V).interedges X Y = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ he ↦
      ((⊥ : SimpleGraph V).mem_interedges_iff.mp he).2.2
  rw [edgeDensity_def, hint, card_empty, _root_.Nat.cast_zero, zero_div, Rat.cast_zero] at hstep
  have hpos : 0 < (1 - η) * p := mul_pos (sub_pos.mpr hη) hp
  linarith

/-- Edge-set cardinality of `edgeSampleGraph E` is bounded by `#E`. -/
lemma edgeSampleGraph_edgeSet_ncard_le {V : Type*} (E : Finset (Sym2 V)) :
    ((edgeSampleGraph E).edgeSet.ncard : ℝ) ≤ (#E : ℝ) := by
  refine _root_.Nat.cast_le.mpr ?_
  rw [← Set.ncard_coe_finset E]
  refine Set.ncard_le_ncard (fun e he ↦ ?_) E.finite_toSet
  induction e using Sym2.ind with
  | _ x y => exact (edgeSampleGraph_adj.mp he).1

/-- For disjoint `X, Y`, `#((edgeSampleGraph E).interedges X Y) = #(pairEdges X Y ∩ E)`. -/
lemma card_interedges_edgeSampleGraph {V : Type*} [DecidableEq V]
    {X Y : Finset V} (hdisj : Disjoint X Y) (E : Finset (Sym2 V)) :
    #((edgeSampleGraph E).interedges X Y) = #(pairEdges X Y ∩ E) := by
  refine card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
    (fun e he ↦ ?_)
  · rcases (edgeSampleGraph E).mem_interedges_iff.mp hp with ⟨hx, hy, hadj⟩
    exact mem_inter.mpr ⟨mem_pairEdges.mpr ⟨p.1, hx, p.2, hy, rfl⟩,
      (edgeSampleGraph_adj.mp hadj).1⟩
  · rcases (edgeSampleGraph E).mem_interedges_iff.mp hp₁ with ⟨hx₁, hy₁, _⟩
    rcases (edgeSampleGraph E).mem_interedges_iff.mp hp₂ with ⟨hx₂, hy₂, _⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hdisj hx₁ (h1 ▸ hy₂))
  · rcases mem_inter.mp he with ⟨heP, heE⟩
    rcases mem_pairEdges.mp heP with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), (edgeSampleGraph E).mem_interedges_iff.mpr ⟨hx, hy, edgeSampleGraph_adj.mpr
      ⟨heE, (Finset.disjoint_coe.mpr hdisj).ne_of_mem hx hy⟩⟩, rfl⟩

private lemma restrict_pairEdges_props {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L R : Finset V) {U W : Finset V}
    (hUL : U ⊆ L) (hWR : W ⊆ R) (γ d₀ p : ℝ) :
    let G₀ := edgeSampleGraph (G.edgeFinset ∩ pairEdges L R)
    G.sparseDensity p U W = G₀.sparseDensity p U W ∧
      (G.IsSparseRegular γ p U W ↔ G₀.IsSparseRegular γ p U W) ∧
      (IsGoodSparsePair G γ d₀ p U W ↔ IsGoodSparsePair G₀ γ d₀ p U W) := by
  intro G₀
  have hsd : ∀ X' ⊆ L, ∀ Y' ⊆ R, G.sparseDensity p X' Y' = G₀.sparseDensity p X' Y' := by
    intro X' hX' Y' hY'
    have hint : G.interedges X' Y' = G₀.interedges X' Y' := by
      ext ⟨x, y⟩
      dsimp only [G₀]
      simp only [mem_interedges_iff, edgeSampleGraph_adj, mem_inter, mem_edgeFinset]
      exact ⟨fun ⟨hx, hy, hadj⟩ ↦ ⟨hx, hy, ⟨hadj, mem_pairEdges.mpr ⟨x, hX' hx, y, hY' hy, rfl⟩⟩,
        G.ne_of_adj hadj⟩, fun ⟨hx, hy, ⟨hadj, _⟩, _⟩ ↦ ⟨hx, hy, hadj⟩⟩
    rw [G.sparseDensity_def, G₀.sparseDensity_def, edgeDensity_def, edgeDensity_def, hint]
  have hreg : G.IsSparseRegular γ p U W ↔ G₀.IsSparseRegular γ p U W := by
    rw [isSparseRegular_iff, isSparseRegular_iff]
    exact forall₂_congr fun X' hX' ↦ forall₂_congr fun Y' hY' ↦ by
      rw [hsd X' (hX'.trans hUL) Y' (hY'.trans hWR), hsd U hUL W hWR]
  exact ⟨hsd U hUL W hWR, hreg, and_congr hreg (by rw [hsd U hUL W hWR])⟩

section HeavyDeg

attribute [local instance] Classical.propDecidable

/-- In an `(η, p)`-uniform graph from `s_min` (`1 + η ≤ c`, `0 < p`), fewer than `s_min` vertices
in `Z` can have degree `> c * p * #W` into a disjoint set `W` of size `≥ s_min`. -/
lemma card_heavy_deg_lt_smin {V : Type*} {s_min : ℕ} {F : SimpleGraph V} [DecidableRel F.Adj]
    {η p c : ℝ} (hp : 0 < p) (hc : 1 + η ≤ c) (hunif : IsUniformFrom F η p s_min)
    {Z W : Finset V} (hdisj : Disjoint Z W) (hW : s_min ≤ #W) (hs_min : 1 ≤ s_min) :
    #(Z.filter fun z ↦ c * p * (#W : ℝ) < (#(W.filter (F.Adj z ·)) : ℝ)) < s_min := by
  let Zh := Z.filter fun z ↦ c * p * (#W : ℝ) < (#(W.filter (F.Adj z ·)) : ℝ)
  by_contra! hge
  have hne : Zh.Nonempty := card_pos.mp (hs_min.trans hge)
  have hgt : (#Zh : ℝ) * (c * p * (#W : ℝ)) <
      ∑ z ∈ Zh, (#(W.filter fun w ↦ F.Adj w z) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_lt_sum_of_nonempty hne fun z hz ↦ ?_
    have hz' := (mem_filter.mp hz).2
    simpa only [F.adj_comm] using hz'
  rw [← _root_.Nat.cast_sum, sum_deg_eq_card_interedges] at hgt
  have hed := (hunif W Zh (Disjoint.mono_left (filter_subset _ Z) hdisj).symm hW hge).2
  have hWpos : (0 : ℝ) < (#W : ℝ) := _root_.Nat.cast_pos.mpr (by omega)
  have hZpos : (0 : ℝ) < (#Zh : ℝ) := _root_.Nat.cast_pos.mpr hne.card_pos
  rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, div_le_iff₀ (mul_pos hWpos hZpos)] at hed
  have hpWZ : 0 < p * (#W : ℝ) * (#Zh : ℝ) := mul_pos (mul_pos hp hWpos) hZpos
  have hc_le : (1 + η) * p * (#W : ℝ) * (#Zh : ℝ) ≤ c * p * (#W : ℝ) * (#Zh : ℝ) := by
    have := mul_le_mul_of_nonneg_right hc hpWZ.le
    linarith
  linarith

end HeavyDeg

end UniformityAndCombinatorics

/-! ### 2. Conditioned Subgraph-Star Bounds for One-Sided and Two-Sided Inheritance -/

section InheritanceEvents

attribute [local instance] Classical.propDecidable

private lemma card_powersetCard_univ_le {V : Type*} [Fintype V] (k : ℕ) :
    #((univ : Finset V).powersetCard k) ≤ (Fintype.card V) ^ k := by
  rw [card_powersetCard, card_univ]
  exact (_root_.Nat.le_mul_of_pos_left _ (_root_.Nat.factorial_pos k)).trans
    (_root_.Nat.descFactorial_eq_factorial_mul_choose _ k ▸ _root_.Nat.descFactorial_le_pow _ k)

private lemma pow_nat_eq_exp_mul_log {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ((N ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log (N : ℝ)) := by
  rw [_root_.Nat.cast_pow, Real.exp_natCast_mul, Real.exp_log (_root_.Nat.cast_pos.mpr hN)]

private lemma sum_filter_congr_dec {α : Type*} {s : Finset α} {p : α → Prop}
    {inst₁ inst₂ : DecidablePred p} {f : α → ℝ} {b : ℝ}
    (h : ∑ x ∈ @Finset.filter α p inst₁ s, f x ≤ b) :
    ∑ x ∈ @Finset.filter α p inst₂ s, f x ≤ b := by
  rwa [@Finset.filter_congr_decidable α s p inst₂ inst₁]

private lemma pow_two_floor_le_exp {x : ℝ} (hx : 0 ≤ x) : (2 : ℝ) ^ ⌊x⌋₊ ≤ Real.exp x :=
  (pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by
    linarith [Real.add_one_le_exp (1 : ℝ)]) ⌊x⌋₊).trans
    ((Real.exp_natCast_mul ⌊x⌋₊ 1).symm.trans_le
      (Real.exp_le_exp.mpr (by linarith [_root_.Nat.floor_le hx])))

private lemma stars_disjoint_and_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {Z₀ L R W : Finset V}
    (hdZL : Disjoint Z₀ L) (hdZR : Disjoint Z₀ R) (hdZW : Disjoint Z₀ W) :
    (∀ z ∈ Z₀, pairEdges {z} W ⊆ (⊤ : SimpleGraph V).edgeFinset \ pairEdges L R) ∧
      (Z₀ : Set V).PairwiseDisjoint (fun z ↦ pairEdges {z} W) := by
  refine ⟨fun z hz ↦ subset_sdiff.mpr ⟨pairEdges_subset_top_edgeFinset
    (disjoint_singleton_left.mpr (Finset.disjoint_left.mp hdZW hz)),
    Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_⟩,
    fun z₁ hz₁ z₂ _ hne ↦ Finset.disjoint_left.mpr fun e he1 he2 ↦ hne ?_⟩
  · rcases mem_pairEdges.mp he1 with ⟨u, hu, _, _, rfl⟩
    rcases mem_pairEdges.mp he2 with ⟨x, hx, y, hy, hEq⟩
    rw [mem_singleton.mp hu] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Finset.disjoint_left.mp hdZL hz hx
    · exact Finset.disjoint_left.mp hdZR hz hy
  · rcases mem_pairEdges.mp he1 with ⟨u₁, hu₁, w₁, _, rfl⟩
    rcases mem_pairEdges.mp he2 with ⟨u₂, hu₂, w₂, hw₂, hEq⟩
    rw [mem_singleton.mp hu₁, mem_singleton.mp hu₂] at *
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1.symm
    · exact False.elim (Finset.disjoint_left.mp hdZW hz₁ (h2 ▸ hw₂))

private lemma subset_filter_adj_iff_pairEdges_subset {V : Type*} [DecidableEq V]
    {z : V} {W Q : Finset V}
    (hzW : z ∉ W) (hQW : Q ⊆ W) (E : Finset (Sym2 V)) :
    Q ⊆ W.filter ((edgeSampleGraph E).Adj z ·) ↔ pairEdges {z} Q ⊆ E ∩ pairEdges {z} W := by
  refine ⟨fun hsub e he ↦ ?_, fun hsub w hw ↦ ?_⟩
  · rcases mem_pairEdges.mp he with ⟨u, hu, w, hw, rfl⟩
    rw [mem_singleton.mp hu]
    exact mem_inter.mpr ⟨(edgeSampleGraph_adj.mp (mem_filter.mp (hsub hw)).2).1,
      mem_pairEdges.mpr ⟨z, mem_singleton_self z, w, hQW hw, rfl⟩⟩
  · have he := hsub (mem_pairEdges.mpr ⟨z, mem_singleton_self z, w, hw, rfl⟩)
    exact mem_filter.mpr ⟨hQW hw,
      edgeSampleGraph_adj.mpr ⟨(mem_inter.mp he).1, fun hEq ↦ hzW (hEq ▸ hQW hw)⟩⟩

private lemma star_subset_bernoulliWeight_eq {V : Type*} [DecidableEq V]
    {z : V} {W Q : Finset V}
    (hzW : z ∉ W) (hQW : Q ⊆ W) (p : ℝ) :
    ∑ B ∈ (pairEdges {z} W).powerset.filter (pairEdges {z} Q ⊆ ·),
        _root_.Finset.bernoulliWeight p (pairEdges {z} W) B = p ^ #Q := by
  have hsub : pairEdges {z} Q ⊆ pairEdges {z} W := pairEdges_mono Subset.rfl hQW
  have hc : #(pairEdges {z} Q) = #Q := by
    rw [card_pairEdges_of_disjoint (disjoint_singleton_left.mpr fun h ↦ hzW (hQW h)),
      card_singleton, one_mul]
  rw [_root_.Finset.sum_bernoulliWeight_filter_subset p hsub, hc]

/-- Edge sets `E ∈ S_valid` admitting a conditioned subgraph `E_G0 ⊆ E ∩ pairEdges L R`
satisfying `GoodG0` such that every `z ∈ Z₀` triggers `StarBad E_G0 z (E ∩ pairEdges {z} W)`. -/
noncomputable def subgraphBadCell {V : Type*} [DecidableEq V]
    (S_valid : Finset (Finset (Sym2 V))) (L R Z₀ W : Finset V)
    (GoodG0 : Finset (Sym2 V) → Prop)
    (StarBad : Finset (Sym2 V) → V → Finset (Sym2 V) → Prop) :
    Finset (Finset (Sym2 V)) :=
  S_valid.filter fun E ↦
    ∃ E_G0 ⊆ E ∩ pairEdges L R, GoodG0 E_G0 ∧
      ∀ z ∈ Z₀, StarBad E_G0 z (E ∩ pairEdges {z} W)

/-- Membership characterization for `PaperLib.SimpleGraph.subgraphBadCell`. -/
lemma mem_subgraphBadCell {V : Type*} [DecidableEq V]
    {S_valid : Finset (Finset (Sym2 V))} {L R Z₀ W : Finset V}
    {GoodG0 : Finset (Sym2 V) → Prop}
    {StarBad : Finset (Sym2 V) → V → Finset (Sym2 V) → Prop}
    {E : Finset (Sym2 V)} :
    E ∈ subgraphBadCell S_valid L R Z₀ W GoodG0 StarBad ↔
      E ∈ S_valid ∧ ∃ E_G0 ⊆ E ∩ pairEdges L R, GoodG0 E_G0 ∧
        ∀ z ∈ Z₀, StarBad E_G0 z (E ∩ pairEdges {z} W) := mem_filter

/-- Conditional Bernoulli-weight upper bound on `subgraphBadCell S_valid L R Z₀ W GoodG0 StarBad`
assuming `≤ E_cap` ambient edges in `pairEdges L R` and star probability `≤ b` for each
`z ∈ Z₀`. -/
lemma sum_bernoulliWeight_conditioned_subgraph_le {V : Type*} [Fintype V] [DecidableEq V]
    {E_cap : ℕ} {p b : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hb : 0 ≤ b)
    {S_valid : Finset (Finset (Sym2 V))}
    (hS_sub_ground : S_valid ⊆ (⊤ : SimpleGraph V).edgeFinset.powerset)
    {L R Z₀ W : Finset V} (hdLR : Disjoint L R)
    (hdZL : Disjoint Z₀ L) (hdZR : Disjoint Z₀ R) (hdZW : Disjoint Z₀ W)
    (GoodG0 : Finset (Sym2 V) → Prop)
    (StarBad : Finset (Sym2 V) → V → Finset (Sym2 V) → Prop)
    (hWit : ∀ E_wit ∈ S_valid, #(E_wit ∩ pairEdges L R) ≤ E_cap ∧
      ∀ E_G0 ⊆ E_wit ∩ pairEdges L R, GoodG0 E_G0 →
        ∀ z ∈ Z₀, ∑ B ∈ (pairEdges {z} W).powerset.filter (StarBad E_G0 z),
          _root_.Finset.bernoulliWeight p (pairEdges {z} W) B ≤ b) :
    ∑ E ∈ subgraphBadCell S_valid L R Z₀ W GoodG0 StarBad,
        _root_.Finset.bernoulliWeight p (⊤ : SimpleGraph V).edgeFinset E ≤
      (2 : ℝ) ^ E_cap * b ^ #Z₀ := by
  let ground := (⊤ : SimpleGraph V).edgeFinset
  let S₀ := pairEdges L R
  let S : V → Finset (Sym2 V) := fun z ↦ pairEdges {z} W
  have hS₀ : S₀ ⊆ ground := pairEdges_subset_top_edgeFinset hdLR
  rcases stars_disjoint_and_sdiff hdZL hdZR hdZW with ⟨hS_sub, hS_disj⟩
  let ValidE₀ := S₀.powerset.filter fun E₀ ↦ ∃ E_wit ∈ S_valid, E_wit ∩ S₀ = E₀
  let Cell (E₀ E_G0 : Finset (Sym2 V)) :=
    ground.powerset.filter fun E ↦ E ∩ S₀ = E₀ ∧ ∀ z ∈ Z₀, StarBad E_G0 z (E ∩ S z)
  have hcover : subgraphBadCell S_valid L R Z₀ W GoodG0 StarBad ⊆
      ValidE₀.biUnion fun E₀ ↦ (E₀.powerset.filter GoodG0).biUnion (Cell E₀) := fun E hE ↦ by
    rcases mem_subgraphBadCell.mp hE with ⟨hEv, E_G0, hEG0_sub, hGood, hStar⟩
    exact mem_biUnion.mpr ⟨E ∩ S₀, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      ⟨E, hEv, rfl⟩⟩, mem_biUnion.mpr ⟨E_G0, mem_filter.mpr ⟨mem_powerset.mpr hEG0_sub, hGood⟩,
        mem_filter.mpr ⟨hS_sub_ground hEv, rfl, hStar⟩⟩⟩
  have hE₀_bound : ∀ E₀ ∈ ValidE₀,
      ∑ E ∈ (E₀.powerset.filter GoodG0).biUnion (Cell E₀),
          _root_.Finset.bernoulliWeight p ground E ≤
        (2 : ℝ) ^ E_cap * (_root_.Finset.bernoulliWeight p S₀ E₀ * b ^ #Z₀) := fun E₀ hE₀ ↦ by
    rcases mem_filter.mp hE₀ with ⟨hE₀p, E_wit, hEw_mem, hEw_eq⟩
    rcases hWit E_wit hEw_mem with ⟨hcap, hstar_prob⟩
    rw [hEw_eq] at hcap hstar_prob
    have hEG_le : ∀ E_G0 ∈ E₀.powerset.filter GoodG0,
        ∑ E ∈ Cell E₀ E_G0, _root_.Finset.bernoulliWeight p ground E ≤
          _root_.Finset.bernoulliWeight p S₀ E₀ * b ^ #Z₀ := fun E_G0 hEG0 ↦
      sum_filter_congr_dec (PaperLib.Finset.sum_bernoulliWeight_conditioned_stars hS₀
        (mem_powerset.mp hE₀p) hp₀ hp₁ Z₀ S (StarBad E_G0) hS_sub hS_disj
        (hstar_prob E_G0 (mem_powerset.mp (mem_filter.mp hEG0).1) (mem_filter.mp hEG0).2))
    have hcard_EG : (#(E₀.powerset.filter GoodG0) : ℝ) ≤ (2 : ℝ) ^ E_cap := by
      exact_mod_cast (card_filter_le _ _).trans
        (card_powerset E₀ ▸ _root_.Nat.pow_le_pow_right (by omega) hcap)
    calc ∑ E ∈ (E₀.powerset.filter GoodG0).biUnion (Cell E₀),
            _root_.Finset.bernoulliWeight p ground E
        ≤ (#(E₀.powerset.filter GoodG0) : ℝ) * (_root_.Finset.bernoulliWeight p S₀ E₀ * b ^ #Z₀) :=
          ((PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀ hp₁ ground _ _).trans
            (sum_le_sum hEG_le)).trans_eq (by rw [sum_const, nsmul_eq_mul])
      _ ≤ (2 : ℝ) ^ E_cap * (_root_.Finset.bernoulliWeight p S₀ E₀ * b ^ #Z₀) :=
          mul_le_mul_of_nonneg_right hcard_EG
            (mul_nonneg (_root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ S₀ E₀) (pow_nonneg hb _))
  calc ∑ E ∈ subgraphBadCell S_valid L R Z₀ W GoodG0 StarBad,
          _root_.Finset.bernoulliWeight p ground E
      ≤ ∑ E₀ ∈ ValidE₀, (2 : ℝ) ^ E_cap * (_root_.Finset.bernoulliWeight p S₀ E₀ * b ^ #Z₀) :=
        ((sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦
          _root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ ground _).trans
            (PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀ hp₁ ground _ _)).trans
          (sum_le_sum hE₀_bound)
    _ ≤ ∑ E₀ ∈ S₀.powerset,
          (2 : ℝ) ^ E_cap * (_root_.Finset.bernoulliWeight p S₀ E₀ * b ^ #Z₀) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E₀ _ _ ↦ mul_nonneg (by positivity)
          (mul_nonneg (_root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ S₀ E₀) (pow_nonneg hb _))
    _ = (2 : ℝ) ^ E_cap * b ^ #Z₀ := by
        simp_rw [← mul_assoc, ← sum_mul, ← mul_sum, _root_.Finset.sum_bernoulliWeight_powerset,
          mul_one]

/-- Union bound over size pairs `Idx` and vertex triples `(Z₀, A_s, B_s)` for a predicate
`BadPred` covered by `subgraphBadCell` events with parameterized edge capacity `E_cap` and cell
cap `cell_cap`. -/
lemma sum_triples_subgraphBadCell_lt {V : Type*} [Fintype V] [DecidableEq V] {z₀ : ℕ}
    {p cell_cap prob_cap : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hcell_nn : 0 ≤ cell_cap)
    {S_valid : Finset (Finset (Sym2 V))}
    (hS_sub : S_valid ⊆ (⊤ : SimpleGraph V).edgeFinset.powerset)
    (BadPred : Finset (Sym2 V) → Prop) (Idx : Finset (ℕ × ℕ)) (E_cap : ℕ → ℕ → ℕ)
    (W_of : Finset V → Finset V → Finset V)
    (hdisjW : ∀ Z₀ A_s B_s, Disjoint Z₀ A_s → Disjoint Z₀ B_s → Disjoint Z₀ (W_of A_s B_s))
    (GoodG0 : Finset V → Finset V → Finset (Sym2 V) → Prop)
    (StarBad : Finset V → Finset V → Finset (Sym2 V) → V → Finset (Sym2 V) → Prop)
    (hcover : ∀ E ∈ S_valid, BadPred E → ∃ q_ab ∈ Idx, ∃ Z₀ A_s B_s,
      #Z₀ = z₀ ∧ #A_s = q_ab.1 ∧ #B_s = q_ab.2 ∧
      Disjoint Z₀ A_s ∧ Disjoint Z₀ B_s ∧ Disjoint A_s B_s ∧
      E ∈ subgraphBadCell S_valid A_s B_s Z₀ (W_of A_s B_s) (GoodG0 A_s B_s) (StarBad A_s B_s))
    (hcell : ∀ a b, (a, b) ∈ Idx → ∃ b_prob : ℝ, 0 ≤ b_prob ∧
      (Fintype.card V : ℝ) ^ (z₀ + a + b) * ((2 : ℝ) ^ E_cap a b * b_prob ^ z₀) ≤ cell_cap ∧
      ∀ Z₀ A_s B_s, #Z₀ = z₀ → #A_s = a → #B_s = b →
        Disjoint Z₀ A_s → Disjoint Z₀ B_s → Disjoint A_s B_s →
        ∀ E_wit ∈ S_valid, #(E_wit ∩ pairEdges A_s B_s) ≤ E_cap a b ∧
          ∀ E_G0 ⊆ E_wit ∩ pairEdges A_s B_s, GoodG0 A_s B_s E_G0 → ∀ z ∈ Z₀,
            ∑ B ∈ (pairEdges {z} (W_of A_s B_s)).powerset.filter (StarBad A_s B_s E_G0 z),
              _root_.Finset.bernoulliWeight p (pairEdges {z} (W_of A_s B_s)) B ≤ b_prob)
    (hcap_lt : (#Idx : ℝ) * cell_cap < prob_cap) :
    ∑ E ∈ S_valid.filter BadPred,
        _root_.Finset.bernoulliWeight p (⊤ : SimpleGraph V).edgeFinset E < prob_cap := by
  let ground := (⊤ : SimpleGraph V).edgeFinset
  let Triples (q_ab : ℕ × ℕ) :=
    (((univ : Finset V).powersetCard z₀) ×ˢ
      (((univ : Finset V).powersetCard q_ab.1) ×ˢ ((univ : Finset V).powersetCard q_ab.2))).filter
      fun T ↦ Disjoint T.1 T.2.1 ∧ Disjoint T.1 T.2.2 ∧ Disjoint T.2.1 T.2.2
  have hcov : S_valid.filter BadPred ⊆ Idx.biUnion fun q_ab ↦ (Triples q_ab).biUnion fun T ↦
      subgraphBadCell S_valid T.2.1 T.2.2 T.1 (W_of T.2.1 T.2.2)
        (GoodG0 T.2.1 T.2.2) (StarBad T.2.1 T.2.2) := fun E hE ↦ by
    rcases mem_filter.mp hE with ⟨hEv, hbad⟩
    obtain ⟨q_ab, hq, Z₀, A_s, B_s, hZc, hAc, hBc, hdZA, hdZB, hdAB, hmem⟩ := hcover E hEv hbad
    exact mem_biUnion.mpr ⟨q_ab, hq, mem_biUnion.mpr ⟨(Z₀, A_s, B_s), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hZc⟩, mem_product.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, hAc⟩, mem_powersetCard.mpr ⟨subset_univ _, hBc⟩⟩⟩,
        hdZA, hdZB, hdAB⟩, hmem⟩⟩
  have hq_le : ∀ q_ab ∈ Idx, ∑ E ∈ (Triples q_ab).biUnion (fun T ↦
        subgraphBadCell S_valid T.2.1 T.2.2 T.1 (W_of T.2.1 T.2.2)
          (GoodG0 T.2.1 T.2.2) (StarBad T.2.1 T.2.2)),
      _root_.Finset.bernoulliWeight p ground E ≤ cell_cap := by
    rintro ⟨a, b⟩ hq
    obtain ⟨b_prob, hb_nn, hcell_le, hwit⟩ := hcell a b hq
    have hT_le : ∀ T ∈ Triples (a, b),
        ∑ E ∈ subgraphBadCell S_valid T.2.1 T.2.2 T.1 (W_of T.2.1 T.2.2)
            (GoodG0 T.2.1 T.2.2) (StarBad T.2.1 T.2.2),
          _root_.Finset.bernoulliWeight p ground E ≤ (2 : ℝ) ^ E_cap a b * b_prob ^ z₀ := by
      rintro ⟨Z₀, A_s, B_s⟩ hT
      rcases mem_filter.mp hT with ⟨hTp, hdZA, hdZB, hdAB⟩
      rcases mem_product.mp hTp with ⟨hZp, hABp⟩
      rcases mem_product.mp hABp with ⟨hAp, hBp⟩
      have hZc : #Z₀ = z₀ := (mem_powersetCard.mp hZp).2
      rw [← hZc]
      exact sum_bernoulliWeight_conditioned_subgraph_le hp₀ hp₁ hb_nn hS_sub hdAB hdZA hdZB
        (hdisjW Z₀ A_s B_s hdZA hdZB) (GoodG0 A_s B_s) (StarBad A_s B_s)
        (hwit Z₀ A_s B_s hZc (mem_powersetCard.mp hAp).2 (mem_powersetCard.mp hBp).2 hdZA hdZB hdAB)
    have hcard_T : (#(Triples (a, b)) : ℝ) ≤ (Fintype.card V : ℝ) ^ (z₀ + a + b) := by
      exact_mod_cast (card_filter_le _ _).trans (by
        rw [card_product, card_product, pow_add, pow_add, _root_.Nat.mul_assoc]
        exact _root_.Nat.mul_le_mul (card_powersetCard_univ_le z₀)
          (_root_.Nat.mul_le_mul (card_powersetCard_univ_le a) (card_powersetCard_univ_le b)))
    exact (((PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀ hp₁ ground _ _).trans
        (sum_le_sum hT_le)).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans
      ((mul_le_mul_of_nonneg_right hcard_T (by positivity)).trans hcell_le)
  exact ((((sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
    _root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ ground _).trans
      (PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀ hp₁ ground _ _)).trans
        (sum_le_sum hq_le)).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans_lt
    ((mul_le_mul_of_nonneg_right le_rfl hcell_nn).trans_lt hcap_lt)

private lemma edgeSampleGraph_mono {V : Type*} {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    edgeSampleGraph E₁ ≤ edgeSampleGraph E₂ :=
  fun _ _ hadj ↦ edgeSampleGraph_adj.mpr ⟨h (edgeSampleGraph_adj.mp hadj).1,
    (edgeSampleGraph_adj.mp hadj).2⟩

private lemma edgeFinset_inter_pairEdges_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hGF : G ≤ edgeSampleGraph E) (L R : Finset V) :
    G.edgeFinset ∩ pairEdges L R ⊆ E ∩ pairEdges L R := fun e he ↦ by
  rcases mem_inter.mp he with ⟨heG, heP⟩
  refine mem_inter.mpr ⟨?_, heP⟩
  induction e using Sym2.ind with
  | _ x y => exact (edgeSampleGraph_adj.mp (hGF (mem_edgeFinset.mp heG))).1

private lemma card_inter_pairEdges_le_floor {V : Type*} [DecidableEq V] {s_min : ℕ}
    (hs_min : 1 ≤ s_min) {η p : ℝ} (hp₀ : 0 < p) (hη : η ≤ 1) {E : Finset (Sym2 V)}
    (hunif : IsUniformFrom (edgeSampleGraph E) η p s_min)
    {L R : Finset V} (hdLR : Disjoint L R) (hL : s_min ≤ #L) (hR : s_min ≤ #R) :
    #(E ∩ pairEdges L R) ≤ ⌊2 * p * (#L : ℝ) * (#R : ℝ)⌋₊ := by
  refine _root_.Nat.le_floor ?_
  have hLpos : (0 : ℝ) < (#L : ℝ) := _root_.Nat.cast_pos.mpr (hs_min.trans hL)
  have hRpos : (0 : ℝ) < (#R : ℝ) := _root_.Nat.cast_pos.mpr (hs_min.trans hR)
  have hed := (hunif L R hdLR hL hR).2
  rw [edgeDensity_def, card_interedges_edgeSampleGraph hdLR E, inter_comm, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
    div_le_iff₀ (mul_pos hLpos hRpos)] at hed
  have hpLR : 0 ≤ p * (#L : ℝ) * (#R : ℝ) := by positivity
  nlinarith

private lemma exists_sdiff_subset_card_eq {α : Type*} [DecidableEq α] {Z Z_bad Zh : Finset α}
    {s k : ℕ} {β_z : ℝ} (hcZ : s ≤ #Z) (hβ : 0 ≤ β_z)
    (hsmin : 4 * (k : ℝ) ≤ β_z * (s : ℝ)) (hZh : #Zh ≤ 2 * k)
    (hZgt : β_z * (#Z : ℝ) < (#Z_bad : ℝ)) :
    ∃ Z₀ ⊆ Z_bad \ Zh, #Z₀ = ⌈(β_z / 2) * (s : ℝ)⌉₊ := by
  refine exists_subset_card_eq (_root_.Nat.ceil_le.mpr ?_)
  have h1 : (#Z_bad : ℝ) ≤ (#(Z_bad \ Zh) : ℝ) + (#Zh : ℝ) := by
    exact_mod_cast (card_sdiff_add_card_inter Z_bad Zh ▸
      _root_.Nat.add_le_add_left (card_le_card inter_subset_right) _)
  have h2 : (#Zh : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hZh
  have h3 : β_z * (s : ℝ) ≤ β_z * (#Z : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hcZ) hβ
  linarith

private lemma mul_log_le_div_mul (A B C : ℝ) {D E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C)
    (h : C * D ≤ E) : A * B * D ≤ (A / C) * (B * E) := by
  have h1 : A * B / C * (C * D) ≤ A * B / C * E :=
    mul_le_mul_of_nonneg_left h (div_nonneg (mul_nonneg hA hB) hC.le)
  have hl : A * B / C * (C * D) = A * B * D := by field_simp [hC.ne']
  have hr : A * B / C * E = (A / C) * (B * E) := by ring
  linarith

private lemma card_idx_prod_le {N a₁ b₁ a₂ b₂ : ℕ}
    (ha : 1 ≤ a₁) (hb : 1 ≤ a₂) (ha' : b₁ ≤ N) (hb' : b₂ ≤ N) :
    (#(Icc a₁ b₁ ×ˢ Icc a₂ b₂) : ℝ) ≤ (N : ℝ) ^ 2 := by
  exact_mod_cast (card_le_card (product_subset_product (Icc_subset_Icc ha ha')
    (Icc_subset_Icc hb hb'))).trans_eq
    (by rw [card_product, _root_.Nat.card_Icc, _root_.Nat.add_sub_cancel, sq])

private lemma card_Icc_ceil_floor_le {N s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) (hkN : k ≤ N)
    {c₁ c₂ p : ℝ} (hc₁ : 0 < c₁) (hp₀ : 0 < p) (hc₂p : c₂ * p ≤ 1) :
    #(Icc ⌈c₁ * p * (k : ℝ)⌉₊ ⌊c₂ * p * (k : ℝ)⌋₊) ≤ N := by
  refine (card_le_card fun q hq ↦ ?_).trans_eq
    (by rw [_root_.Nat.card_Icc, _root_.Nat.add_sub_cancel])
  rcases mem_Icc.mp hq with ⟨hq_lo, hq_hi⟩
  refine mem_Icc.mpr ⟨_root_.Nat.succ_le_of_lt ((_root_.Nat.ceil_pos.mpr (by
    have : (0 : ℝ) < (k : ℝ) := _root_.Nat.cast_pos.mpr (hs.trans hsk)
    positivity)).trans_le hq_lo), (hq_hi.trans (_root_.Nat.floor_le_of_le ?_)).trans hkN⟩
  exact (mul_le_mul_of_nonneg_right hc₂p (_root_.Nat.cast_nonneg k)).trans_eq (one_mul _)

private lemma choose_mul_pow_le_div {m q : ℕ} {p c d : ℝ} (hq : 1 ≤ q) (hp₀ : 0 ≤ p)
    (hc : 0 < c) (hd : 0 < d) (hdp : d / c * p * (m : ℝ) ≤ (q : ℝ)) :
    (m.choose q : ℝ) * p ^ q ≤ (c * Real.exp 1 / d) ^ q := by
  refine (PaperLib.Nat.choose_mul_pow_le hq hp₀).trans (pow_le_pow_left₀ (by positivity) ?_ q)
  rw [div_le_div_iff₀ (_root_.Nat.cast_pos.mpr hq) hd]
  calc Real.exp 1 * p * (m : ℝ) * d
      = c * Real.exp 1 * (d / c * p * (m : ℝ)) := by field_simp [hc.ne']
    _ ≤ c * Real.exp 1 * (q : ℝ) := mul_le_mul_of_nonneg_left hdp (by positivity)

private lemma rate_pow_mul_le_exp (k : ℝ) {x c_rate β_z d' P : ℝ} {q z : ℕ}
    (hx₀ : 0 ≤ x) (hc_rate : 0 ≤ c_rate) (hβ_z : 0 < β_z) (hd' : 0 < d') (hk : k ≠ 0)
    (hx : x ≤ Real.exp (-c_rate / (β_z * d')))
    (hqz : (β_z * d' / k) * P ≤ ((q * z : ℕ) : ℝ)) :
    x ^ (q * z) ≤ Real.exp (-(c_rate / k) * P) := by
  have h1 := (pow_le_pow_left₀ hx₀ hx (q * z)).trans_eq (Real.exp_natCast_mul _ _).symm
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hm := mul_le_mul_of_nonpos_right hqz
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_rate) (by positivity : 0 ≤ β_z * d'))
  calc ((q * z : ℕ) : ℝ) * (-c_rate / (β_z * d'))
      ≤ ((β_z * d' / k) * P) * (-c_rate / (β_z * d')) := hm
    _ = -(c_rate / k) * P := by field_simp [hβ_z.ne', hd'.ne', hk]

private lemma oneSided_cell_exp_le {N s_sub s_large z₀ a b_s q_min E_cap K : ℕ}
    (hN1 : 1 ≤ N) (hs_large : 1 ≤ s_large) (ha_lo : s_large ≤ a)
    (hb_hi : b_s ≤ K * s_sub) (hz₀_le : z₀ ≤ 2 * s_sub)
    {p d' β_z β_t c_rate c_tail c_log_large c_log_sub : ℝ}
    (hp₀ : 0 < p) (hd' : 0 < d') (hβ_z : 0 < β_z) (hβ_t : 0 < β_t)
    (hc_rate : 0 ≤ c_rate) (hc_tail : 0 ≤ c_tail)
    (hc_log_large : 0 < c_log_large) (hc_log_sub : 0 < c_log_sub)
    (hz₀_ge : (β_z / 2) * (s_sub : ℝ) ≤ (z₀ : ℝ))
    (hq_ge : d' * p * (a : ℝ) ≤ (q_min : ℝ))
    (hE_le : E_cap ≤ ⌊2 * p * (a : ℝ) * (b_s : ℝ)⌋₊)
    (hβ_rate : β_t * (Real.exp 1 / d') ≤ Real.exp (-c_rate / (β_z * d')))
    (hlog_large : c_log_large * Real.log (N : ℝ) ≤ p * (s_large : ℝ))
    (hlog_sub : c_log_sub * Real.log (N : ℝ) ≤ p * (s_sub : ℝ))
    (h_balance :
      (4 + (K : ℝ)) / c_log_large + (1 + c_tail) / c_log_sub ≤ c_rate / 2 - 2 * (K : ℝ)) :
    (N : ℝ) ^ (z₀ + a + b_s) *
      ((2 : ℝ) ^ E_cap * ((N : ℝ) * (β_t * (Real.exp 1 / d')) ^ q_min) ^ z₀) ≤
        Real.exp (-c_tail * Real.log (N : ℝ)) := by
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hE_cap_exp : (2 : ℝ) ^ E_cap ≤ Real.exp (2 * (K : ℝ) * p * (s_sub : ℝ) * (a : ℝ)) :=
    ((pow_le_pow_right₀ (by norm_num) hE_le).trans
      (pow_two_floor_le_exp (x := 2 * p * (a : ℝ) * (b_s : ℝ)) (by positivity))).trans
      (Real.exp_le_exp.mpr (by
        have hbs : (b_s : ℝ) ≤ (K : ℝ) * (s_sub : ℝ) := by exact_mod_cast hb_hi
        nlinarith [mul_le_mul_of_nonneg_left hbs (by positivity : 0 ≤ 2 * p * (a : ℝ))]))
  have hb_pow : ((N : ℝ) * (β_t * (Real.exp 1 / d')) ^ q_min) ^ z₀ ≤
      Real.exp ((z₀ : ℝ) * Real.log (N : ℝ)) *
        Real.exp (-(c_rate / 2) * (p * (s_sub : ℝ) * (a : ℝ))) := by
    rw [mul_pow, ← _root_.Nat.cast_pow, pow_nat_eq_exp_mul_log hN1 z₀, ← pow_mul]
    refine mul_le_mul_of_nonneg_left (rate_pow_mul_le_exp 2 (by positivity) hc_rate hβ_z hd'
      (by norm_num) hβ_rate ?_) (Real.exp_pos _).le
    rw [_root_.Nat.cast_mul]
    exact (by ring : (β_z * d' / 2) * (p * (s_sub : ℝ) * (a : ℝ)) =
      (d' * p * (a : ℝ)) * ((β_z / 2) * (s_sub : ℝ))).trans_le
        (mul_le_mul hq_ge hz₀_ge (by positivity) (_root_.Nat.cast_nonneg _))
  rw [← _root_.Nat.cast_pow, pow_nat_eq_exp_mul_log hN1 (z₀ + a + b_s)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hE_cap_exp hb_pow (by positivity)
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have hz_r : (z₀ : ℝ) ≤ 2 * (s_sub : ℝ) := by exact_mod_cast hz₀_le
  have hb_r : (b_s : ℝ) ≤ (K : ℝ) * (s_sub : ℝ) := by exact_mod_cast hb_hi
  have ha_real : (s_large : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_lo
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (hs_large.trans ha_lo)
  have h1 : (2 * (z₀ : ℝ) + (b_s : ℝ)) * Real.log (N : ℝ) ≤
      ((4 + (K : ℝ)) / c_log_large) * (p * (s_sub : ℝ) * (a : ℝ)) :=
    (mul_le_mul_of_nonneg_right (by linarith) hlog_nn).trans
      ((mul_log_le_div_mul (4 + (K : ℝ)) (s_sub : ℝ) c_log_large (by positivity)
        (_root_.Nat.cast_nonneg s_sub) hc_log_large
        (hlog_large.trans (mul_le_mul_of_nonneg_left ha_real hp₀.le))).trans_eq (by ring))
  have h2 : ((a : ℝ) + c_tail) * Real.log (N : ℝ) ≤
      ((1 + c_tail) / c_log_sub) * (p * (s_sub : ℝ) * (a : ℝ)) :=
    (mul_le_mul_of_nonneg_right (by nlinarith [hc_tail, ha1]) hlog_nn).trans
      ((mul_log_le_div_mul (1 + c_tail) (a : ℝ) c_log_sub (by linarith)
        (_root_.Nat.cast_nonneg a) hc_log_sub hlog_sub).trans_eq (by ring))
  have hbal := mul_le_mul_of_nonneg_right h_balance (by positivity : 0 ≤ p * (s_sub : ℝ) * (a : ℝ))
  linarith

private lemma twoSided_cell_exp_le {N s_large z₀ a_s b_s q_low E_cap K : ℕ}
    (hN : 2 ≤ N) (hs_large : 1 ≤ s_large)
    (ha_hi : a_s ≤ K * s_large) (hb_hi : b_s ≤ K * s_large) (hz₀_le : z₀ ≤ 2 * s_large)
    {p d' β_z R_base c_rate c_tail c_log : ℝ}
    (hp₀ : 0 < p) (hd' : 0 < d') (hβ_z : 0 < β_z) (hR₀ : 0 ≤ R_base)
    (hc_rate : 0 ≤ c_rate) (hc_tail : 0 ≤ c_tail) (hc_log : 0 < c_log)
    (hz₀_ge : (β_z / 2) * (s_large : ℝ) ≤ (z₀ : ℝ))
    (hq_ge : (d' / 2) * p * (s_large : ℝ) ≤ (q_low : ℝ))
    (hE_le : E_cap ≤ ⌊2 * p * (a_s : ℝ) * (b_s : ℝ)⌋₊)
    (hβ_rate : R_base ≤ Real.exp (-c_rate / (β_z * d')))
    (hlog_large : c_log * Real.log (N : ℝ) ≤ p * (s_large : ℝ))
    (h_balance : (8 + 2 * (K : ℝ) + c_tail) / c_log ≤ c_rate / 4 - 2 * (K : ℝ) ^ 2) :
    (N : ℝ) ^ (z₀ + a_s + b_s) *
      ((2 : ℝ) ^ E_cap * (2 * (N : ℝ) ^ 2 * R_base ^ q_low) ^ z₀) ≤
        Real.exp (-c_tail * Real.log (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hE_cap_exp : (2 : ℝ) ^ E_cap ≤ Real.exp (2 * (K : ℝ) ^ 2 * p * (s_large : ℝ) ^ 2) :=
    ((pow_le_pow_right₀ (by norm_num) hE_le).trans
      (pow_two_floor_le_exp (x := 2 * p * (a_s : ℝ) * (b_s : ℝ)) (by positivity))).trans
      (Real.exp_le_exp.mpr (by
        have has : (a_s : ℝ) ≤ (K : ℝ) * (s_large : ℝ) := by exact_mod_cast ha_hi
        have hbs : (b_s : ℝ) ≤ (K : ℝ) * (s_large : ℝ) := by exact_mod_cast hb_hi
        have hprod : (a_s : ℝ) * (b_s : ℝ) ≤ (K : ℝ) ^ 2 * (s_large : ℝ) ^ 2 := by
          linarith [mul_le_mul has hbs (_root_.Nat.cast_nonneg b_s) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hprod hp₀.le]))
  have hb_pow : (2 * (N : ℝ) ^ 2 * R_base ^ q_low) ^ z₀ ≤
      Real.exp (3 * (z₀ : ℝ) * Real.log (N : ℝ)) *
        Real.exp (-(c_rate / 4) * (p * (s_large : ℝ) ^ 2)) := by
    have h2N : 2 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have h1 : (2 * (N : ℝ) ^ 2 * R_base ^ q_low) ^ z₀ ≤
        ((N : ℝ) ^ 3) ^ z₀ * (R_base ^ q_low) ^ z₀ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2N z₀) (by positivity)
    have hN3 : ((N : ℝ) ^ 3) ^ z₀ = Real.exp (3 * (z₀ : ℝ) * Real.log (N : ℝ)) := by
      rw [← pow_mul, ← _root_.Nat.cast_pow, pow_nat_eq_exp_mul_log hN1 (3 * z₀),
        _root_.Nat.cast_mul, _root_.Nat.cast_ofNat]
    have hR_pow : (R_base ^ q_low) ^ z₀ ≤
        Real.exp (-(c_rate / 4) * (p * (s_large : ℝ) ^ 2)) := by
      rw [← pow_mul]
      refine rate_pow_mul_le_exp 4 hR₀ hc_rate hβ_z hd' (by norm_num) hβ_rate ?_
      rw [_root_.Nat.cast_mul]
      exact (by ring : (β_z * d' / 4) * (p * (s_large : ℝ) ^ 2) =
        ((d' / 2) * p * (s_large : ℝ)) * ((β_z / 2) * (s_large : ℝ))).trans_le
          (mul_le_mul hq_ge hz₀_ge (by positivity) (_root_.Nat.cast_nonneg _))
    rw [hN3] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hR_pow (Real.exp_pos _).le)
  rw [← _root_.Nat.cast_pow, pow_nat_eq_exp_mul_log hN1 (z₀ + a_s + b_s)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hE_cap_exp hb_pow (by positivity)
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  simp only [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  have hz_r : (z₀ : ℝ) ≤ 2 * (s_large : ℝ) := by exact_mod_cast hz₀_le
  have ha_r : (a_s : ℝ) ≤ (K : ℝ) * (s_large : ℝ) := by exact_mod_cast ha_hi
  have hb_r : (b_s : ℝ) ≤ (K : ℝ) * (s_large : ℝ) := by exact_mod_cast hb_hi
  have hs1 : (1 : ℝ) ≤ (s_large : ℝ) := by exact_mod_cast hs_large
  have h1 : (4 * (z₀ : ℝ) + (a_s : ℝ) + (b_s : ℝ) + c_tail) * Real.log (N : ℝ) ≤
      ((8 + 2 * (K : ℝ) + c_tail) / c_log) * (p * (s_large : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_right (by nlinarith [hc_tail, hs1]) hlog_nn).trans
      ((mul_log_le_div_mul (8 + 2 * (K : ℝ) + c_tail) (s_large : ℝ) c_log (by positivity)
        (_root_.Nat.cast_nonneg s_large) hc_log hlog_large).trans_eq (by ring))
  have hbal := mul_le_mul_of_nonneg_right h_balance (by positivity : 0 ≤ p * (s_large : ℝ) ^ 2)
  linarith

private lemma exp_wit_half_le {γ X : ℝ} (_hγ : 0 ≤ γ) (hX : 0 ≤ X) :
    Real.exp (-((γ / 128) ^ 2 / 8) * (γ * X)) ≤
      Real.exp (-(((γ / 2) / 128) ^ 2 / 8) * ((γ / 2) * X)) := by
  refine Real.exp_le_exp.mpr ?_
  have h1 : -((γ / 128) ^ 2 / 8) * (γ * X) =
      8 * (-(((γ / 2) / 128) ^ 2 / 8) * ((γ / 2) * X)) := by ring
  have h2 : 0 ≤ ((γ / 2) / 128) ^ 2 / 8 * ((γ / 2) * X) := by positivity
  linarith

private lemma sq_half_mul_le {γ Y : ℝ} (hY : 0 ≤ Y) :
    (γ / 2) ^ 2 * Y ≤ γ ^ 2 * Y := by
  have h1 : γ ^ 2 * Y - (γ / 2) ^ 2 * Y = (3 / 4 : ℝ) * (γ ^ 2 * Y) := by ring
  have h2 : 0 ≤ γ ^ 2 * Y := mul_nonneg (sq_nonneg γ) hY
  linarith

private lemma right_subsample_orc_adapter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {s_min s_target : ℕ} (hs : 1 ≤ s_target)
    {p ε_in ε_out d_in M_in : ℝ} (hp₀ : 0 ≤ p) (hε : 0 ≤ ε_in)
    {L R : Finset V}
    {inst_in : DecidablePred fun Q ↦
      ¬ (G.IsSparseRegular ε_out p Q L ∧ d_in - ε_out ≤ G.sparseDensity p Q L)}
    (hOrc : ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #R → 2 * (s_min : ℝ) ≤ ε_in * (q : ℝ) →
      M_in ≤ p * (q : ℝ) →
      (#(@filter (Finset V) _ inst_in (R.powersetCard q)) : ℝ) ≤
        (1 / 8 : ℝ) ^ q * ((#R).choose q : ℝ))
    (hsmin_t : 2 * (s_min : ℝ) ≤ ε_in * (s_target : ℝ)) (hM_t : M_in ≤ p * (s_target : ℝ))
    {q : ℕ} (hq_lo : s_target ≤ q) (h2q : 2 * q ≤ #R)
    {inst_out : DecidablePred fun Q ↦
      ¬ (G.IsSparseRegular ε_out p L Q ∧ d_in - ε_out ≤ G.sparseDensity p L Q)} :
    (#(@filter (Finset V) _ inst_out (R.powersetCard q)) : ℝ) ≤
      (1 / 8 : ℝ) * ((#R).choose q : ℝ) := by
  have hq_real : (s_target : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_lo
  have hq1 : 1 ≤ q := hs.trans hq_lo
  have hpow8 : (1 / 8 : ℝ) ^ q ≤ 1 / 8 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) hq1
  have hbnd := (hOrc hq1 h2q (hsmin_t.trans (mul_le_mul_of_nonneg_left hq_real hε))
    (hM_t.trans (mul_le_mul_of_nonneg_left hq_real hp₀))).trans
    (mul_le_mul_of_nonneg_right hpow8 (_root_.Nat.cast_nonneg _))
  have hcard_eq : (#(@filter (Finset V) _ inst_out (R.powersetCard q)) : ℝ) =
      (#(@filter (Finset V) _ inst_in (R.powersetCard q)) : ℝ) := by
    congr 2
    ext Q
    simp only [mem_filter, G.isSparseRegular_comm, G.sparseDensity_comm]
  exact hcard_eq.symm ▸ hbnd

private lemma sum_four_lt_one_of_lt_eighth {a b c d : ℝ}
    (ha : a < 1 / 8) (hb : b ≤ 1 / 8) (hc : c < 1 / 8) (hd : d < 1 / 8) :
    a + b + c + d < 1 := by linarith only [ha, hb, hc, hd]

/-- Conditioned subgraph-star probability bound `< prob_cap` on one-sided sparse regularity
inheritance failure outside the uniformity bad event. -/
lemma badOneSided_prob_lt {V : Type*} [Fintype V] [DecidableEq V] {s_min s_sub s_large K : ℕ}
    (hV : 2 ≤ Fintype.card V) (hs_min : 1 ≤ s_min) (hs_sub : 1 ≤ s_sub)
    (hs_large : 1 ≤ s_large) (hK : 5 ≤ K)
    {η_small p d₀ ε₁ d' β_z ε_4 ε_3 M_sub M_star β_t c_rate c_tail c_log_large c_log_sub
      prob_cap : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 4) (hη₁ : η_small ≤ 1)
    (hd₀ : 0 < d₀) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1)
    (hd' : 0 < d') (hβ_z : 0 < β_z) (hβ_z_le : β_z ≤ 1)
    (hε4 : 0 < ε_4) (hε3 : 0 < ε_3) (hε43 : ε_4 ≤ ε_3) (hε3_le : ε_3 ≤ 1) (hβ_t : 0 < β_t)
    (hc_rate : 0 ≤ c_rate) (hc_tail : 0 ≤ c_tail)
    (hc_log_large : 0 < c_log_large) (hc_log_sub : 0 < c_log_sub)
    {S_valid : Finset (Finset (Sym2 V))}
    (hS_sub : S_valid ⊆ (⊤ : SimpleGraph V).edgeFinset.powerset)
    (hS_unif : ∀ E ∈ S_valid, IsUniformFrom (edgeSampleGraph E) η_small p s_min)
    (BadPred : Finset (Sym2 V) → Prop)
    (hBad : ∀ E ∈ S_valid, BadPred E →
      ¬ ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G ≤ edgeSampleGraph E →
        ∀ Z A B : Finset V, Disjoint Z A → Disjoint Z B → Disjoint A B →
          s_sub ≤ #Z → s_large ≤ #A → s_sub ≤ #B →
          G.IsSparseRegular ε_4 p A B → d₀ ≤ G.sparseDensity p A B →
          (#(Z.filter fun z ↦
              d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
              ¬ (G.IsSparseRegular ε₁ p (A.filter (G.Adj z ·)) B ∧
                d₀ - ε₁ ≤ G.sparseDensity p (A.filter (G.Adj z ·)) B)) : ℝ) ≤
            β_z * (#Z : ℝ))
    (hOrc_sub : ∀ (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
      G ≤ F → IsUniformFrom F η_small p s_min →
      ∀ {U W : Finset V}, Disjoint U W →
        G.IsSparseRegular ε_4 p U W → d₀ ≤ G.sparseDensity p U W →
        2 * (s_min : ℝ) ≤ ε_4 * (#W : ℝ) →
        ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #U → 2 * (s_min : ℝ) ≤ ε_4 * (q : ℝ) → M_sub ≤ p * (q : ℝ) →
          (#((U.powersetCard q).filter fun Q ↦
              ¬ (G.IsSparseRegular ε_3 p Q W ∧ d₀ - ε_3 ≤ G.sparseDensity p Q W)) : ℝ) ≤
            (1 / 8 : ℝ) ^ q * ((#U).choose q : ℝ))
    (hOrc_star : ∀ (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
      G ≤ F → IsUniformFrom F η_small p s_min →
      ∀ {U W : Finset V}, Disjoint U W →
        G.IsSparseRegular ε_3 p U W → d₀ - ε_3 ≤ G.sparseDensity p U W →
        2 * (s_min : ℝ) ≤ ε_3 * (#W : ℝ) →
        ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #U → 2 * (s_min : ℝ) ≤ ε_3 * (q : ℝ) → M_star ≤ p * (q : ℝ) →
          (#((U.powersetCard q).filter fun Q ↦
              ¬ IsGoodSparsePair G (min ε₁ (d₀ / 2) / 2) d₀ p Q W) : ℝ) ≤
            β_t ^ q * ((#U).choose q : ℝ))
    (hsmin_Z : 4 * (s_min : ℝ) ≤ β_z * (s_sub : ℝ))
    (hsmin_sub : 2 * (s_min : ℝ) ≤ ε_4 * (s_sub : ℝ))
    (hsmin_large : 2 * (s_min : ℝ) ≤ ε_4 * (s_large : ℝ))
    (hsmin_cW : 256 * (s_min : ℝ) ≤ (min ε₁ (d₀ / 2)) ^ 2 * (2 * (s_sub : ℝ)))
    (hsmin_Az : (s_min : ℝ) ≤ min ε₁ (d₀ / 2) * (d' * p * (s_large : ℝ)))
    (hsmin_q : 2 * (s_min : ℝ) ≤ ε_3 * (d' * p * (s_large : ℝ)))
    (hM_sub : M_sub ≤ p * (s_sub : ℝ))
    (hM_star : M_star ≤ d' * p ^ 2 * (s_large : ℝ))
    (hexp_size : 2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (2 * (s_sub : ℝ))) < 1 / 8)
    (hexp_wit : (Fintype.card V : ℝ) *
      (8 * Real.exp (-((min ε₁ (d₀ / 2) / 128) ^ 2 / 8) *
        (min ε₁ (d₀ / 2) * (2 * (s_sub : ℝ))))) < 1 / 8)
    (hβ_rate : β_t * (Real.exp 1 / d') ≤ Real.exp (-c_rate / (β_z * d')))
    (hlog_large : c_log_large * Real.log (Fintype.card V : ℝ) ≤ p * (s_large : ℝ))
    (hlog_sub : c_log_sub * Real.log (Fintype.card V : ℝ) ≤ p * (s_sub : ℝ))
    (h_balance :
      (4 + (K : ℝ)) / c_log_large + (1 + c_tail) / c_log_sub ≤ c_rate / 2 - 2 * (K : ℝ))
    (hcap_lt :
      (Fintype.card V : ℝ) ^ 2 * Real.exp (-c_tail * Real.log (Fintype.card V : ℝ)) < prob_cap) :
    ∑ E ∈ S_valid.filter BadPred,
        _root_.Finset.bernoulliWeight p (⊤ : SimpleGraph V).edgeFinset E < prob_cap := by
  have hN1 : 1 ≤ Fintype.card V := by omega
  have hp1 : p ≤ 1 := by linarith
  let γ : ℝ := min ε₁ (d₀ / 2)
  have hγ₀ : 0 < γ := lt_min hε₁ (by linarith)
  have hγ₁ : γ ≤ 1 := (min_le_left _ _).trans hε₁_le
  have hε4_le1 : ε_4 ≤ 1 := hε43.trans hε3_le
  let z₀ : ℕ := ⌈(β_z / 2) * (s_sub : ℝ)⌉₊
  have hz₀_le_sub : z₀ ≤ 2 * s_sub :=
    (_root_.Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right (by linarith)
      (_root_.Nat.cast_nonneg _)).trans_eq (one_mul _))).trans (by omega)
  let GoodG0 (A B_star : Finset V) (E_G0 : Finset (Sym2 V)) : Prop :=
    (edgeSampleGraph E_G0).IsSparseRegular ε_3 p A B_star ∧
      d₀ - ε_3 ≤ (edgeSampleGraph E_G0).sparseDensity p A B_star
  let StarBad (A B_star : Finset V) (E_G0 : Finset (Sym2 V)) (z : V)
      (B_edges : Finset (Sym2 V)) : Prop :=
    ∃ q ∈ Icc ⌈d' * p * (#A : ℝ)⌉₊ ⌊2 * p * (#A : ℝ)⌋₊,
      ∃ Q ∈ (A.powersetCard q).filter (fun Q ↦
          ¬ IsGoodSparsePair (edgeSampleGraph E_G0) (γ / 2) d₀ p Q B_star),
        pairEdges {z} Q ⊆ B_edges
  let Idx := Icc s_large (Fintype.card V) ×ˢ Icc s_sub (min (Fintype.card V) (K * s_sub))
  have hcard_Idx : (#Idx : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 :=
    card_idx_prod_le hs_large hs_sub le_rfl (min_le_left _ _)
  let cell_cap : ℝ := Real.exp (-c_tail * Real.log (Fintype.card V : ℝ))
  have hcap_lt' : (#Idx : ℝ) * cell_cap < prob_cap :=
    (mul_le_mul_of_nonneg_right hcard_Idx (Real.exp_pos _).le).trans_lt hcap_lt
  refine sum_triples_subgraphBadCell_lt (z₀ := z₀) hp₀.le hp1 (Real.exp_pos _).le hS_sub
    BadPred Idx (fun a b ↦ ⌊2 * p * (a : ℝ) * (b : ℝ)⌋₊)
    (fun A _ ↦ A) (fun _ _ _ h1 _ ↦ h1) GoodG0 StarBad
    (fun E hEv hbp ↦ ?_) (fun a b_s hq_ab ↦ ?_) hcap_lt'
  · have hunif := hS_unif E hEv
    have hnot := hBad E hEv hbp
    have hF_up : ∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
        ((edgeSampleGraph E).edgeDensity X Y : ℝ) ≤ 2 * p := fun X Y hd hX hY ↦
      (hunif X Y hd hX hY).2.trans (by nlinarith)
    by_contra hno
    refine hnot fun G _ hGF Z A B hdZA hdZB hdAB hcZ hcA hcB hreg hd ↦
      le_of_not_gt fun hZgt ↦ hno ?_
    have hcA_real : (s_large : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hcA
    have hA_smin : s_min ≤ #A := by
      exact_mod_cast (show (s_min : ℝ) ≤ (#A : ℝ) by
        linarith [hsmin_large, mul_le_mul_of_nonneg_left hcA_real hε4.le,
          mul_le_of_le_one_left (_root_.Nat.cast_nonneg #A) hε4_le1])
    have hZ₀_ex : ∃ Z₀ ⊆ Z, #Z₀ = z₀ ∧ ∀ z ∈ Z₀,
        d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
        (#(A.filter ((edgeSampleGraph E).Adj z ·)) : ℝ) ≤ 2 * p * (#A : ℝ) ∧
        ¬ IsGoodSparsePair G γ d₀ p (A.filter (G.Adj z ·)) B := by
      let Zh := Z.filter fun z ↦ 2 * p * (#A : ℝ) < (#(A.filter ((edgeSampleGraph E).Adj z ·)) : ℝ)
      have hZh_lt : #Zh < s_min :=
        card_heavy_deg_lt_smin hp₀ (by linarith) hunif hdZA hA_smin hs_min
      obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ :=
        exists_sdiff_subset_card_eq hcZ hβ_z.le hsmin_Z (by omega : #Zh ≤ 2 * s_min) hZgt
      refine ⟨Z₀, hZ₀_sub.trans (sdiff_subset.trans (filter_subset _ Z)), hZ₀_card, fun z hz ↦ ?_⟩
      rcases mem_filter.mp (mem_sdiff.mp (hZ₀_sub hz)).1 with ⟨hzZ, hdeg_lo, hbad_z⟩
      exact ⟨hdeg_lo, le_of_not_gt fun hgt ↦ (mem_sdiff.mp (hZ₀_sub hz)).2
          (mem_filter.mpr ⟨hzZ, hgt⟩),
        fun hgood ↦ hbad_z (isGoodSparsePair_mono hgood (min_le_left _ _))⟩
    obtain ⟨Z₀, hZ₀_Z, hZ₀_card, hZ₀_props⟩ := hZ₀_ex
    have hZ₀_leN : (#Z₀ : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ Z₀
    obtain ⟨B_star, hBs_sub, hBs_lo, hBs_hi, hBs_good, _, hBs_bad⟩ :=
      exists_right_subsample hGF hs_min hs_sub hK
        hp₀ (by norm_num) (by norm_num) le_rfl hγ₀ hγ₁ zero_lt_one
        (by positivity : 0 < γ / 128) (by linarith only [hγ₁]) (by linarith only [hγ₀])
        hF_up hdAB hcB
        (fun Q ↦ G.IsSparseRegular ε_3 p A Q ∧ d₀ - ε_3 ≤ G.sparseDensity p A Q)
        ⟨hreg.mono_eps hε43, by linarith only [hd, hε3]⟩
        (fun {q} hq_lo h2q ↦ right_subsample_orc_adapter G hs_sub hp₀.le hε4.le
          (fun hq1 h2q' hsmin_q' hMq ↦ hOrc_sub (edgeSampleGraph E) G hGF hunif hdAB.symm
            hreg.symm (by rwa [G.sparseDensity_comm])
            (hsmin_large.trans (mul_le_mul_of_nonneg_left hcA_real hε4.le))
            hq1 h2q' hsmin_q' hMq)
          hsmin_sub hM_sub hq_lo h2q)
        (∅ : Finset V) (fun _ ↦ ∅) (fun _ h ↦ absurd h (notMem_empty _))
        Z₀ (fun z ↦ A.filter (G.Adj z ·)) (fun _ ↦ B)
        (fun z hz ↦ ⟨filter_subset _ A, hsmin_Az.trans (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hcA_real (by positivity)).trans (hZ₀_props z hz).1) hγ₀.le)⟩)
        (fun _ _ ↦ ⟨Subset.rfl, by simp⟩) (fun z hz ↦ (hZ₀_props z hz).2.2)
        (by dsimp only [γ]; linarith only [hsmin_cW,
          show 0 ≤ (min ε₁ (d₀ / 2)) ^ 2 * (s_sub : ℝ) by positivity])
        (sum_four_lt_one_of_lt_eighth hexp_size le_rfl (by simp)
          ((mul_le_mul_of_nonneg_right hZ₀_leN (by positivity)).trans_lt (by
            dsimp only [γ]; simpa only [mul_one] using hexp_wit)))
    rcases hBs_good with ⟨hBs_reg, hBs_d⟩
    have hGood : GoodG0 A B_star (G.edgeFinset ∩ pairEdges A B_star) := by
      rcases restrict_pairEdges_props G A B_star Subset.rfl Subset.rfl ε_3 d₀ p with ⟨hsd, hr, _⟩
      exact ⟨hr.mp hBs_reg, by rwa [← hsd]⟩
    refine ⟨(#A, #B_star), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hcA, card_le_univ A⟩,
        mem_Icc.mpr ⟨hBs_lo, le_min (card_le_univ B_star) hBs_hi⟩⟩,
      Z₀, A, B_star, hZ₀_card, rfl, rfl,
      Disjoint.mono_left hZ₀_Z hdZA, Disjoint.mono hZ₀_Z hBs_sub hdZB,
      Disjoint.mono_right hBs_sub hdAB, mem_subgraphBadCell.mpr
        ⟨hEv, G.edgeFinset ∩ pairEdges A B_star, edgeFinset_inter_pairEdges_subset hGF A B_star,
          hGood, fun z hz ↦ ?_⟩⟩
    let Q := A.filter (G.Adj z ·)
    have hQA_F : Q ⊆ A.filter ((edgeSampleGraph E).Adj z ·) :=
      fun x hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).1, hGF (mem_filter.mp hx).2⟩
    have hnot_G : ¬ IsGoodSparsePair G (γ / 2) d₀ p Q B_star := by
      have hb := (hBs_bad z hz).2; rwa [inter_eq_right.mpr hBs_sub] at hb
    have hnot_good_G0 : ¬ IsGoodSparsePair
        (edgeSampleGraph (G.edgeFinset ∩ pairEdges A B_star)) (γ / 2) d₀ p Q B_star :=
      fun hg0 ↦ hnot_G ((restrict_pairEdges_props G A B_star (filter_subset _ A) Subset.rfl
        (γ / 2) d₀ p).2.2.mpr hg0)
    exact ⟨#Q, mem_Icc.mpr ⟨_root_.Nat.ceil_le.mpr (hZ₀_props z hz).1, _root_.Nat.le_floor
        (((_root_.Nat.cast_le (α := ℝ)).mpr (card_le_card hQA_F)).trans (hZ₀_props z hz).2.1)⟩,
      Q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ A, rfl⟩, hnot_good_G0⟩,
      (subset_filter_adj_iff_pairEdges_subset
        (Finset.disjoint_left.mp (Disjoint.mono_left hZ₀_Z hdZA) hz) (filter_subset _ A) E).mp
        hQA_F⟩
  · rcases mem_product.mp hq_ab with ⟨haI, hbI⟩
    rcases mem_Icc.mp haI with ⟨ha_lo, ha_hi⟩
    rcases mem_Icc.mp hbI with ⟨hb_lo, hb_hi_min⟩
    have ha_real : (s_large : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_lo
    have hb_real : (s_sub : ℝ) ≤ (b_s : ℝ) := by exact_mod_cast hb_lo
    have ha_smin : s_min ≤ a := by
      exact_mod_cast (show (s_min : ℝ) ≤ (a : ℝ) by
        linarith [hsmin_large, mul_le_mul_of_nonneg_left ha_real hε4.le,
          mul_le_of_le_one_left (_root_.Nat.cast_nonneg a) hε4_le1])
    have hb_smin : s_min ≤ b_s := by
      exact_mod_cast (show (s_min : ℝ) ≤ (b_s : ℝ) by
        linarith [hsmin_sub, mul_le_mul_of_nonneg_left hb_real hε4.le,
          mul_le_of_le_one_left (_root_.Nat.cast_nonneg b_s) hε4_le1])
    let q_min := ⌈d' * p * (a : ℝ)⌉₊
    refine ⟨(Fintype.card V : ℝ) * (β_t * (Real.exp 1 / d')) ^ q_min, by positivity,
      oneSided_cell_exp_le hN1 hs_large ha_lo (hb_hi_min.trans (min_le_right _ _)) hz₀_le_sub
        hp₀ hd' hβ_z hβ_t hc_rate hc_tail hc_log_large hc_log_sub (_root_.Nat.le_ceil _)
        (_root_.Nat.le_ceil _) le_rfl hβ_rate hlog_large hlog_sub h_balance,
      fun Z₀ A B_star _ hAc hBc hdZA _ hdAB E_wit hEw ↦ ?_⟩
    · have hunif_w := hS_unif E_wit hEw
      refine ⟨?_, fun E_G0 hEG0_sub hGood z hz ↦ ?_⟩
      · simpa only [hAc, hBc] using card_inter_pairEdges_le_floor hs_min hp₀ hη₁ hunif_w hdAB
          (hAc ▸ ha_smin) (hBc ▸ hb_smin)
      · have hzA : z ∉ A := Finset.disjoint_left.mp hdZA hz
        have hG0_le : edgeSampleGraph E_G0 ≤ edgeSampleGraph E_wit :=
          edgeSampleGraph_mono (hEG0_sub.trans inter_subset_left)
        let Q_range := Icc ⌈d' * p * (a : ℝ)⌉₊ ⌊2 * p * (a : ℝ)⌋₊
        let BadQ (q : ℕ) := (A.powersetCard q).filter fun Q ↦
          ¬ IsGoodSparsePair (edgeSampleGraph E_G0) (γ / 2) d₀ p Q B_star
        have hstar_sub : (pairEdges {z} A).powerset.filter (StarBad A B_star E_G0 z) ⊆
            Q_range.biUnion fun q ↦ (BadQ q).biUnion fun Q ↦
              (pairEdges {z} A).powerset.filter (pairEdges {z} Q ⊆ ·) := fun B_ed hBed ↦ by
          rcases mem_filter.mp hBed with ⟨hBp', q, hqR, Q, hQmem, hQsub⟩
          rw [hAc] at hqR
          exact mem_biUnion.mpr ⟨q, hqR, mem_biUnion.mpr ⟨Q, hQmem, mem_filter.mpr ⟨hBp', hQsub⟩⟩⟩
        have hq_each : ∀ q ∈ Q_range,
            ∑ B_ed ∈ (BadQ q).biUnion (fun Q ↦
              (pairEdges {z} A).powerset.filter (pairEdges {z} Q ⊆ ·)),
              _root_.Finset.bernoulliWeight p (pairEdges {z} A) B_ed ≤
            (β_t * (Real.exp 1 / d')) ^ q_min := fun q hq ↦ by
          rcases mem_Icc.mp hq with ⟨hq_lo, hq_hi⟩
          have hq_pos : 1 ≤ q := _root_.Nat.succ_le_of_lt ((_root_.Nat.ceil_pos.mpr (by
            have : (0 : ℝ) < (a : ℝ) := _root_.Nat.cast_pos.mpr (hs_large.trans ha_lo)
            positivity)).trans_le hq_lo)
          have h2q : 2 * q ≤ #A := by
            rw [hAc]
            have h1 : (q : ℝ) ≤ 2 * p * (a : ℝ) :=
              (_root_.Nat.cast_le.mpr hq_hi).trans (_root_.Nat.floor_le (by positivity))
            exact_mod_cast (show 2 * (q : ℝ) ≤ (a : ℝ) by
              linarith [mul_le_mul_of_nonneg_right hp₁ (_root_.Nat.cast_nonneg a)])
          have hq_dpa : d' * p * (a : ℝ) ≤ (q : ℝ) :=
            (_root_.Nat.le_ceil _).trans (by exact_mod_cast hq_lo)
          have hdp_large : d' * p * (s_large : ℝ) ≤ (q : ℝ) :=
            (mul_le_mul_of_nonneg_left ha_real (by positivity)).trans hq_dpa
          have hB_smin : 2 * (s_min : ℝ) ≤ ε_3 * (#B_star : ℝ) := by
            rw [hBc]
            exact (hsmin_sub.trans (mul_le_mul_of_nonneg_right hε43
              (_root_.Nat.cast_nonneg _))).trans (mul_le_mul_of_nonneg_left hb_real hε3.le)
          have hM_q : M_star ≤ p * (q : ℝ) := hM_star.trans
            ((by ring : d' * p ^ 2 * (s_large : ℝ) = p * (d' * p * (s_large : ℝ))).trans_le
              (mul_le_mul_of_nonneg_left hdp_large hp₀.le))
          have hbad_cnt := hOrc_star (edgeSampleGraph E_wit) (edgeSampleGraph E_G0) hG0_le hunif_w
            hdAB hGood.1 hGood.2 hB_smin hq_pos h2q
            (hsmin_q.trans (mul_le_mul_of_nonneg_left hdp_large hε3.le)) hM_q
          have hQ_eq : ∀ Q ∈ BadQ q,
              ∑ B_ed ∈ (pairEdges {z} A).powerset.filter (pairEdges {z} Q ⊆ ·),
                _root_.Finset.bernoulliWeight p (pairEdges {z} A) B_ed = p ^ q := fun Q hQ ↦ by
            rcases mem_powersetCard.mp (mem_filter.mp hQ).1 with ⟨hQA, hQc⟩
            rw [star_subset_bernoulliWeight_eq hzA hQA p, hQc]
          have hrate_le1 : β_t * (Real.exp 1 / d') ≤ 1 :=
            hβ_rate.trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr hc_rate) (by positivity)))
          calc ∑ B_ed ∈ (BadQ q).biUnion (fun Q ↦
                (pairEdges {z} A).powerset.filter (pairEdges {z} Q ⊆ ·)),
                _root_.Finset.bernoulliWeight p (pairEdges {z} A) B_ed
              ≤ (#(BadQ q) : ℝ) * p ^ q :=
                ((PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp1 _ _ _).trans
                  (sum_le_sum fun Q hQ ↦ (hQ_eq Q hQ).le)).trans_eq
                    (by rw [sum_const, nsmul_eq_mul])
            _ ≤ β_t ^ q * (((a.choose q : ℝ)) * p ^ q) := by
                rw [← hAc, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right hbad_cnt (pow_nonneg hp₀.le q)
            _ ≤ β_t ^ q * (Real.exp 1 / d') ^ q := by
                have hch := choose_mul_pow_le_div hq_pos hp₀.le zero_lt_one hd'
                  (by simpa only [div_one] using hq_dpa)
                rw [one_mul] at hch
                exact mul_le_mul_of_nonneg_left hch (pow_nonneg hβ_t.le q)
            _ = (β_t * (Real.exp 1 / d')) ^ q := (mul_pow _ _ q).symm
            _ ≤ (β_t * (Real.exp 1 / d')) ^ q_min :=
                pow_le_pow_of_le_one (by positivity) hrate_le1 hq_lo
        have hcQ : (#Q_range : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast card_Icc_ceil_floor_le hs_large ha_lo ha_hi hd' hp₀ (by linarith)
        exact sum_filter_congr_dec (((((sum_le_sum_of_subset_of_nonneg hstar_sub fun _ _ _ ↦
          _root_.Finset.bernoulliWeight_nonneg hp₀.le hp1 _ _).trans
            (PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp1 _ _ _)).trans
              (sum_le_sum hq_each)).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans
          (mul_le_mul_of_nonneg_right hcQ (by positivity)))

/-- Conditioned subgraph-star probability bound `< prob_cap` on two-sided sparse regularity
inheritance failure outside the uniformity bad event. -/
lemma badTwoSided_prob_lt {V : Type*} [Fintype V] [DecidableEq V] {s_min s_large K : ℕ}
    (hV : 2 ≤ Fintype.card V) (hs_min : 1 ≤ s_min) (hs_large : 1 ≤ s_large) (hK : 5 ≤ K)
    {η_small p d₀ ε₁ d' β_z ε_4 ε_3 ε_2 ε_1 d₃ d₂ d₁ M_4 M_3 M_2 M_1 β_t
      c_rate c_tail c_log prob_cap : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 8) (hη₁ : η_small ≤ 1)
    (hd₀ : 0 < d₀) (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1)
    (hd' : 0 < d') (hd'_le : d' ≤ 1) (hβ_z : 0 < β_z) (hβ_z_le : β_z ≤ 1)
    (hε4 : 0 < ε_4) (hε3 : 0 < ε_3) (hε2 : 0 < ε_2) (hε1 : 0 < ε_1)
    (hε43 : ε_4 ≤ ε_3) (hε32 : ε_3 ≤ ε_2) (hε21 : ε_2 ≤ ε_1) (hε1_le : ε_1 ≤ 1)
    (hd₃ : d₃ ≤ d₀ - ε_3) (hd₂ : d₂ ≤ d₃ - ε_2) (hd₁ : d₁ ≤ d₂ - ε_1)
    (hβ_t : 0 < β_t) (hc_rate : 0 ≤ c_rate) (hc_tail : 0 ≤ c_tail) (hc_log : 0 < c_log)
    {S_valid : Finset (Finset (Sym2 V))}
    (hS_sub : S_valid ⊆ (⊤ : SimpleGraph V).edgeFinset.powerset)
    (hS_unif : ∀ E ∈ S_valid, IsUniformFrom (edgeSampleGraph E) η_small p s_min)
    (BadPred : Finset (Sym2 V) → Prop)
    (hBad : ∀ E ∈ S_valid, BadPred E →
      ¬ ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G ≤ edgeSampleGraph E →
        ∀ Z A B : Finset V, Disjoint Z A → Disjoint Z B → Disjoint A B →
          s_large ≤ #Z → s_large ≤ #A → s_large ≤ #B →
          G.IsSparseRegular ε_4 p A B → d₀ ≤ G.sparseDensity p A B →
          (#(Z.filter fun z ↦
              d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
              d' * p * (#B : ℝ) ≤ (#(B.filter (G.Adj z ·)) : ℝ) ∧
              ¬ (G.IsSparseRegular ε₁ p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)) ∧
                d₀ - ε₁ ≤ G.sparseDensity p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)))) : ℝ) ≤
            β_z * (#Z : ℝ))
    (hOrc4 : ∀ (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
      G ≤ F → IsUniformFrom F η_small p s_min →
      ∀ {U W : Finset V}, Disjoint U W →
        G.IsSparseRegular ε_4 p U W → d₀ ≤ G.sparseDensity p U W →
        2 * (s_min : ℝ) ≤ ε_4 * (#W : ℝ) →
        ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #U → 2 * (s_min : ℝ) ≤ ε_4 * (q : ℝ) → M_4 ≤ p * (q : ℝ) →
          (#((U.powersetCard q).filter fun Q ↦
              ¬ (G.IsSparseRegular ε_3 p Q W ∧ d₀ - ε_3 ≤ G.sparseDensity p Q W)) : ℝ) ≤
            (1 / 8 : ℝ) ^ q * ((#U).choose q : ℝ))
    (hOrc3 : ∀ (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
      G ≤ F → IsUniformFrom F η_small p s_min →
      ∀ {U W : Finset V}, Disjoint U W →
        G.IsSparseRegular ε_3 p U W → d₃ ≤ G.sparseDensity p U W →
        2 * (s_min : ℝ) ≤ ε_3 * (#W : ℝ) →
        ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #U → 2 * (s_min : ℝ) ≤ ε_3 * (q : ℝ) → M_3 ≤ p * (q : ℝ) →
          (#((U.powersetCard q).filter fun Q ↦
              ¬ (G.IsSparseRegular ε_2 p Q W ∧ d₃ - ε_2 ≤ G.sparseDensity p Q W)) : ℝ) ≤
            (1 / 8 : ℝ) ^ q * ((#U).choose q : ℝ))
    (hOrc2 : ∀ (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
      G ≤ F → IsUniformFrom F η_small p s_min →
      ∀ {U W : Finset V}, Disjoint U W →
        G.IsSparseRegular ε_2 p U W → d₂ ≤ G.sparseDensity p U W →
        2 * (s_min : ℝ) ≤ ε_2 * (#W : ℝ) →
        ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #U → 2 * (s_min : ℝ) ≤ ε_2 * (q : ℝ) → M_2 ≤ p * (q : ℝ) →
          (#((U.powersetCard q).filter fun Q ↦
              ¬ (G.IsSparseRegular ε_1 p Q W ∧ d₂ - ε_1 ≤ G.sparseDensity p Q W)) : ℝ) ≤
            β_t ^ q * ((#U).choose q : ℝ))
    (hOrc1 : ∀ (F G : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel G.Adj],
      G ≤ F → IsUniformFrom F η_small p s_min →
      ∀ {U W : Finset V}, Disjoint U W →
        G.IsSparseRegular ε_1 p U W → d₁ ≤ G.sparseDensity p U W →
        2 * (s_min : ℝ) ≤ ε_1 * (#W : ℝ) →
        ∀ {q : ℕ}, 1 ≤ q → 2 * q ≤ #U → 2 * (s_min : ℝ) ≤ ε_1 * (q : ℝ) → M_1 ≤ p * (q : ℝ) →
          (#((U.powersetCard q).filter fun Q ↦
              ¬ IsGoodSparsePair G (min ε₁ (d₀ / 2) / 4) d₀ p Q W) : ℝ) ≤
            β_t ^ q * ((#U).choose q : ℝ))
    (hsmin_Z : 4 * (s_min : ℝ) ≤ β_z * (s_large : ℝ))
    (hsmin_large : 2 * (s_min : ℝ) ≤ ε_4 * (s_large : ℝ))
    (hsmin_cW : 256 * (s_min : ℝ) ≤ (min ε₁ (d₀ / 2) / 2) ^ 2 * (2 * d' * p * (s_large : ℝ)))
    (hsmin_Bz : (s_min : ℝ) ≤ (min ε₁ (d₀ / 2) / 2) * ((d' / 2) * p * (s_large : ℝ)))
    (hsmin_q : 2 * (s_min : ℝ) ≤ ε_2 * ((d' / 2) * p * (s_large : ℝ)))
    (hM_sub4 : M_4 ≤ p * (s_large : ℝ))
    (hM_sub3 : M_3 ≤ p * (s_large : ℝ))
    (hM_star2 : M_2 ≤ (d' / 2) * p ^ 2 * (s_large : ℝ))
    (hM_star1 : M_1 ≤ (d' / 2) * p ^ 2 * (s_large : ℝ))
    (hexp_size : 2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (2 * (s_large : ℝ))) < 1 / 8)
    (hexp_deg : (Fintype.card V : ℝ) *
      (2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (4 * p * (s_large : ℝ)))) < 1 / 8)
    (hexp_wit : (Fintype.card V : ℝ) *
      (8 * Real.exp (-(((min ε₁ (d₀ / 2) / 2) / 128) ^ 2 / 8) *
        ((min ε₁ (d₀ / 2) / 2) * (2 * d' * p * (s_large : ℝ))))) < 1 / 8)
    (hβ_rate : β_t * (2 * Real.exp 1 / d') ^ (1 + ⌈8 * (K : ℝ) / d'⌉₊) ≤
      Real.exp (-c_rate / (β_z * d')))
    (hlog_large : c_log * Real.log (Fintype.card V : ℝ) ≤ p * (s_large : ℝ))
    (h_balance : (8 + 2 * (K : ℝ) + c_tail) / c_log ≤ c_rate / 4 - 2 * (K : ℝ) ^ 2)
    (hcap_lt :
      (Fintype.card V : ℝ) ^ 2 * Real.exp (-c_tail * Real.log (Fintype.card V : ℝ)) < prob_cap) :
    ∑ E ∈ S_valid.filter BadPred,
        _root_.Finset.bernoulliWeight p (⊤ : SimpleGraph V).edgeFinset E < prob_cap := by
  have hp1 : p ≤ 1 := by linarith
  let γ : ℝ := min ε₁ (d₀ / 2)
  have hγ₀ : 0 < γ := lt_min hε₁ (by linarith)
  have hγ₁ : γ ≤ 1 := (min_le_left _ _).trans hε₁_le
  have hε4_le1 : ε_4 ≤ 1 := (hε43.trans (hε32.trans hε21)).trans hε1_le
  have hlarge_smin : s_min ≤ s_large := by
    exact_mod_cast (show (s_min : ℝ) ≤ (s_large : ℝ) by
      linarith [hsmin_large, mul_le_of_le_one_left (_root_.Nat.cast_nonneg s_large) hε4_le1])
  let z₀ : ℕ := ⌈(β_z / 2) * (s_large : ℝ)⌉₊
  have hz₀_le : z₀ ≤ 2 * s_large :=
    (_root_.Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right (by linarith)
      (_root_.Nat.cast_nonneg _)).trans_eq (one_mul _))).trans (by omega)
  let q_low : ℕ := ⌈(d' / 2) * p * (s_large : ℝ)⌉₊
  let L_mult : ℕ := ⌈8 * (K : ℝ) / d'⌉₊
  let GoodG0 (A_s B_s : Finset V) (E_G0 : Finset (Sym2 V)) : Prop :=
    (edgeSampleGraph E_G0).IsSparseRegular ε_2 p A_s B_s ∧
      d₂ ≤ (edgeSampleGraph E_G0).sparseDensity p A_s B_s
  let StarBad (A_s B_s : Finset V) (E_G0 : Finset (Sym2 V)) (z : V)
      (B_edges : Finset (Sym2 V)) : Prop :=
    ∃ q₁ ∈ Icc ⌈(d' / 2) * p * (#A_s : ℝ)⌉₊ ⌊4 * p * (#A_s : ℝ)⌋₊,
      ∃ q₂ ∈ Icc ⌈(d' / 2) * p * (#B_s : ℝ)⌉₊ ⌊4 * p * (#B_s : ℝ)⌋₊,
        ∃ Q₁ ∈ A_s.powersetCard q₁, ∃ Q₂ ∈ B_s.powersetCard q₂,
          ¬ IsGoodSparsePair (edgeSampleGraph E_G0) (γ / 4) d₀ p Q₁ Q₂ ∧
            pairEdges {z} (Q₁ ∪ Q₂) ⊆ B_edges
  let Idx := Icc s_large (min (Fintype.card V) (K * s_large)) ×ˢ
    Icc s_large (min (Fintype.card V) (K * s_large))
  have hcard_Idx : (#Idx : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 :=
    card_idx_prod_le hs_large hs_large (min_le_left _ _) (min_le_left _ _)
  let cell_cap : ℝ := Real.exp (-c_tail * Real.log (Fintype.card V : ℝ))
  have hcap_lt' : (#Idx : ℝ) * cell_cap < prob_cap :=
    (mul_le_mul_of_nonneg_right hcard_Idx (Real.exp_pos _).le).trans_lt hcap_lt
  refine sum_triples_subgraphBadCell_lt (z₀ := z₀) hp₀.le hp1 (Real.exp_pos _).le hS_sub
    BadPred Idx (fun a b ↦ ⌊2 * p * (a : ℝ) * (b : ℝ)⌋₊)
    (fun A_s B_s ↦ A_s ∪ B_s) (fun _ _ _ h1 h2 ↦ disjoint_union_right.mpr ⟨h1, h2⟩)
    GoodG0 StarBad (fun E hEv hbp ↦ ?_) (fun a_s b_s hq_ab ↦ ?_) hcap_lt'
  · have hunif := hS_unif E hEv
    have hnot := hBad E hEv hbp
    have hF_up : ∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
        ((edgeSampleGraph E).edgeDensity X Y : ℝ) ≤ 2 * p := fun X Y hd hX hY ↦
      (hunif X Y hd hX hY).2.trans (by nlinarith)
    by_contra hno
    refine hnot fun G _ hGF Z A B hdZA hdZB hdAB hcZ hcA hcB hreg hd ↦
      le_of_not_gt fun hZgt ↦ hno ?_
    have hZ₀_ex : ∃ Z₀ ⊆ Z, #Z₀ = z₀ ∧ ∀ z ∈ Z₀,
        d' * p * (#A : ℝ) ≤ (#(A.filter (G.Adj z ·)) : ℝ) ∧
        d' * p * (#B : ℝ) ≤ (#(B.filter (G.Adj z ·)) : ℝ) ∧
        (#(A.filter ((edgeSampleGraph E).Adj z ·)) : ℝ) ≤ 2 * p * (#A : ℝ) ∧
        (#(B.filter ((edgeSampleGraph E).Adj z ·)) : ℝ) ≤ 2 * p * (#B : ℝ) ∧
        ¬ IsGoodSparsePair G γ d₀ p (A.filter (G.Adj z ·)) (B.filter (G.Adj z ·)) := by
      let ZhA := Z.filter fun z ↦
        2 * p * (#A : ℝ) < (#(A.filter ((edgeSampleGraph E).Adj z ·)) : ℝ)
      let ZhB := Z.filter fun z ↦
        2 * p * (#B : ℝ) < (#(B.filter ((edgeSampleGraph E).Adj z ·)) : ℝ)
      have hZhA : #ZhA < s_min :=
        card_heavy_deg_lt_smin hp₀ (by linarith) hunif hdZA (hlarge_smin.trans hcA) hs_min
      have hZhB : #ZhB < s_min :=
        card_heavy_deg_lt_smin hp₀ (by linarith) hunif hdZB (hlarge_smin.trans hcB) hs_min
      obtain ⟨Z₀, hZ₀_sub, hZ₀_card⟩ := exists_sdiff_subset_card_eq hcZ hβ_z.le hsmin_Z
        ((card_union_le ZhA ZhB).trans (by omega) : #(ZhA ∪ ZhB) ≤ 2 * s_min) hZgt
      refine ⟨Z₀, hZ₀_sub.trans (sdiff_subset.trans (filter_subset _ Z)), hZ₀_card, fun z hz ↦ ?_⟩
      rcases mem_filter.mp (mem_sdiff.mp (hZ₀_sub hz)).1 with ⟨hzZ, hdA_z, hdB_z, hbad_z⟩
      exact ⟨hdA_z, hdB_z,
        le_of_not_gt fun hgt ↦ (mem_sdiff.mp (hZ₀_sub hz)).2
          (mem_union_left _ (mem_filter.mpr ⟨hzZ, hgt⟩)),
        le_of_not_gt fun hgt ↦ (mem_sdiff.mp (hZ₀_sub hz)).2
          (mem_union_right _ (mem_filter.mpr ⟨hzZ, hgt⟩)),
        fun hgood ↦ hbad_z (isGoodSparsePair_mono hgood (min_le_left _ _))⟩
    obtain ⟨Z₀, hZ₀_Z, hZ₀_card, hZ₀_props⟩ := hZ₀_ex
    have hZ₀_leN : (#Z₀ : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast card_le_univ Z₀
    have hcA_real : (s_large : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hcA
    have hexp_wit1 : (#Z₀ : ℝ) *
        (8 * Real.exp (-((γ / 128) ^ 2 / 8) * (γ * (2 * (d' * p) * (s_large : ℝ))))) < 1 / 8 :=
      (mul_le_mul_of_nonneg_right hZ₀_leN (by positivity)).trans_lt
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by
          simpa only [mul_assoc] using exp_wit_half_le hγ₀.le
            (by positivity : 0 ≤ 2 * (d' * (p * (s_large : ℝ))))) (by norm_num))
          (_root_.Nat.cast_nonneg (Fintype.card V))).trans_lt
          (by simpa only [γ, mul_assoc] using hexp_wit))
    have hsmin_cW1 : 256 * (s_min : ℝ) ≤ γ ^ 2 * (2 * (d' * p) * (s_large : ℝ)) := by
      refine hsmin_cW.trans ?_; dsimp only [γ]
      simpa only [mul_assoc] using
        sq_half_mul_le (by positivity : 0 ≤ 2 * (d' * (p * (s_large : ℝ))))
    have hsmin_Az1 : ∀ z ∈ Z₀, (s_min : ℝ) ≤ γ * (#(A.filter (G.Adj z ·)) : ℝ) := fun z hz ↦
      (hsmin_Bz.trans (by linarith [show 0 ≤ γ * (d' * p * (s_large : ℝ)) by positivity])).trans
        (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hcA_real (by positivity)).trans (hZ₀_props z hz).1) hγ₀.le)
    obtain ⟨B_star, hBs_sub, hBs_lo, hBs_hi, hBs_good, hBs_deg_raw, hBs_bad⟩ :=
      exists_right_subsample hGF hs_min hs_large hK
        hp₀ (by norm_num) (by norm_num) (by positivity) hγ₀ hγ₁ (by positivity)
        (by positivity : 0 < γ / 128) (by linarith only [hγ₁]) (by linarith only [hγ₀])
        hF_up hdAB hcB
        (fun Q ↦ G.IsSparseRegular ε_3 p A Q ∧ d₀ - ε_3 ≤ G.sparseDensity p A Q)
        ⟨hreg.mono_eps hε43, by linarith only [hd, hε3]⟩
        (fun {q} hq_lo h2q ↦ right_subsample_orc_adapter G hs_large hp₀.le hε4.le
          (fun hq1 h2q' hsmin_q' hMq ↦ hOrc4 (edgeSampleGraph E) G hGF hunif hdAB.symm
            hreg.symm (by rwa [G.sparseDensity_comm])
            (hsmin_large.trans (mul_le_mul_of_nonneg_left hcA_real hε4.le))
            hq1 h2q' hsmin_q' hMq)
          hsmin_large hM_sub4 hq_lo h2q)
        Z₀ (fun z ↦ B.filter ((edgeSampleGraph E).Adj z ·))
        (fun z hz ↦ ⟨filter_subset _ B, (hZ₀_props z hz).2.2.2.1⟩)
        Z₀ (fun z ↦ A.filter (G.Adj z ·)) (fun z ↦ B.filter (G.Adj z ·))
        (fun z hz ↦ ⟨filter_subset _ A, hsmin_Az1 z hz⟩)
        (fun _ hz ↦ ⟨filter_subset _ B, (hZ₀_props _ hz).2.1⟩)
        (fun z hz ↦ (hZ₀_props z hz).2.2.2.2)
        (by linarith only [hsmin_cW1,
          show 0 ≤ γ ^ 2 * (2 * (d' * p) * (s_large : ℝ)) by positivity])
        (sum_four_lt_one_of_lt_eighth hexp_size le_rfl
          ((mul_le_mul_of_nonneg_right hZ₀_leN (by positivity)).trans_lt (by
            simpa only [show 2 * (2 * p) * (s_large : ℝ) = 4 * p * (s_large : ℝ) by ring] using
              hexp_deg)) hexp_wit1)
    rcases hBs_good with ⟨hBs_reg, hBs_d⟩
    have hBs_real : (s_large : ℝ) ≤ (#B_star : ℝ) := by exact_mod_cast hBs_lo
    have hBs_d' : d₃ ≤ G.sparseDensity p B_star A :=
      G.sparseDensity_comm p A B_star ▸ hd₃.trans hBs_d
    obtain ⟨A_star, hAs_sub, hAs_lo, hAs_hi, hAs_good_sym, hAs_deg_raw, hAs_bad⟩ :=
      exists_right_subsample hGF hs_min hs_large hK
        hp₀ (by norm_num) (by norm_num) (by positivity)
        (by positivity : 0 < γ / 2) (by linarith only [hγ₁]) (by positivity)
        (by positivity : 0 < (γ / 2) / 128) (by linarith only [hγ₁]) (by linarith only [hγ₀])
        hF_up (Disjoint.mono_right hBs_sub hdAB).symm hcA
        (fun Q ↦ G.IsSparseRegular ε_2 p B_star Q ∧ d₃ - ε_2 ≤ G.sparseDensity p B_star Q)
        ⟨hBs_reg.symm.mono_eps hε32, by linarith only [hBs_d', hε2]⟩
        (fun {q} hq_lo h2q ↦ right_subsample_orc_adapter G hs_large hp₀.le hε3.le
          (fun hq1 h2q' hsmin_q' hMq ↦ hOrc3 (edgeSampleGraph E) G hGF hunif
            (Disjoint.mono_right hBs_sub hdAB) hBs_reg (by rwa [G.sparseDensity_comm] at hBs_d')
            ((hsmin_large.trans (mul_le_mul_of_nonneg_right hε43 (_root_.Nat.cast_nonneg _))).trans
              (mul_le_mul_of_nonneg_left hBs_real hε3.le))
            hq1 h2q' hsmin_q' hMq)
          (hsmin_large.trans (mul_le_mul_of_nonneg_right hε43 (_root_.Nat.cast_nonneg _)))
          hM_sub3 hq_lo h2q)
        Z₀ (fun z ↦ A.filter ((edgeSampleGraph E).Adj z ·))
        (fun z hz ↦ ⟨filter_subset _ A, (hZ₀_props z hz).2.2.1⟩)
        Z₀ (fun z ↦ B.filter (G.Adj z ·) ∩ B_star) (fun z ↦ A.filter (G.Adj z ·))
        (fun z hz ↦ ⟨inter_subset_right, hsmin_Bz.trans (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hBs_real (by positivity)).trans (by
            have := (hBs_bad z hz).1; linarith only [this])) (by positivity))⟩)
        (fun _ hz ↦ ⟨filter_subset _ A, (hZ₀_props _ hz).1⟩)
        (fun z hz hg ↦ (hBs_bad z hz).2 ((isGoodSparsePair_comm _ _ _ _ _ _).mp hg))
        (by dsimp only [γ]; linarith only [hsmin_cW,
          show 0 ≤ (min ε₁ (d₀ / 2) / 2) ^ 2 * (2 * d' * p * (s_large : ℝ)) by positivity])
        (sum_four_lt_one_of_lt_eighth hexp_size le_rfl
          ((mul_le_mul_of_nonneg_right hZ₀_leN (by positivity)).trans_lt (by
            simpa only [show 2 * (2 * p) * (s_large : ℝ) = 4 * p * (s_large : ℝ) by ring] using
              hexp_deg))
          ((mul_le_mul_of_nonneg_right hZ₀_leN (by positivity)).trans_lt (by
            dsimp only [γ]; simpa only [mul_assoc] using hexp_wit)))
    rcases hAs_good_sym with ⟨hAs_reg_sym, hAs_d_sym⟩
    have hGood : GoodG0 A_star B_star (G.edgeFinset ∩ pairEdges A_star B_star) := by
      have hp := restrict_pairEdges_props G A_star B_star Subset.rfl Subset.rfl ε_2 d₀ p
      exact ⟨hp.2.1.mp hAs_reg_sym.symm,
        by rw [← hp.1, G.sparseDensity_comm]; exact hd₂.trans hAs_d_sym⟩
    refine ⟨(#A_star, #B_star), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hAs_lo, le_min (card_le_univ A_star) hAs_hi⟩,
        mem_Icc.mpr ⟨hBs_lo, le_min (card_le_univ B_star) hBs_hi⟩⟩, Z₀, A_star, B_star,
      hZ₀_card, rfl, rfl,
      Disjoint.mono hZ₀_Z hAs_sub hdZA, Disjoint.mono hZ₀_Z hBs_sub hdZB,
      Disjoint.mono hAs_sub hBs_sub hdAB, mem_subgraphBadCell.mpr
        ⟨hEv, G.edgeFinset ∩ pairEdges A_star B_star,
          edgeFinset_inter_pairEdges_subset hGF A_star B_star, hGood, fun z hz ↦ ?_⟩⟩
    let Q₁ := A.filter (G.Adj z ·) ∩ A_star
    let Q₂ := B.filter (G.Adj z ·) ∩ B_star
    have hQ1_F : Q₁ ⊆ A_star.filter ((edgeSampleGraph E).Adj z ·) := fun x hx ↦
      mem_filter.mpr ⟨(mem_inter.mp hx).2, hGF (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hQ2_F : Q₂ ⊆ B_star.filter ((edgeSampleGraph E).Adj z ·) := fun x hx ↦
      mem_filter.mpr ⟨(mem_inter.mp hx).2, hGF (mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hAs_deg :
        (#(A_star.filter ((edgeSampleGraph E).Adj z ·)) : ℝ) ≤ 4 * p * (#A_star : ℝ) := by
      nth_rw 1 [← inter_eq_left.mpr hAs_sub, ← inter_filter, inter_comm]
      exact (hAs_deg_raw z hz).trans_eq (by ring)
    have hBs_deg :
        (#(B_star.filter ((edgeSampleGraph E).Adj z ·)) : ℝ) ≤ 4 * p * (#B_star : ℝ) := by
      nth_rw 1 [← inter_eq_left.mpr hBs_sub, ← inter_filter, inter_comm]
      exact (hBs_deg_raw z hz).trans_eq (by ring)
    have hnot_G0 : ¬ IsGoodSparsePair
        (edgeSampleGraph (G.edgeFinset ∩ pairEdges A_star B_star)) (γ / 4) d₀ p Q₁ Q₂ :=
      fun hg0 ↦ (hAs_bad z hz).2 (by
        simpa only [div_div, (by norm_num : (2 : ℝ) * 2 = 4)] using
          (isGoodSparsePair_comm _ _ _ _ _ _).mp
            ((restrict_pairEdges_props G A_star B_star inter_subset_right inter_subset_right
              (γ / 4) d₀ p).2.2.mpr hg0))
    exact ⟨#Q₁, mem_Icc.mpr ⟨_root_.Nat.ceil_le.mpr (by have := (hAs_bad z hz).1; linarith),
        _root_.Nat.le_floor
          (((_root_.Nat.cast_le (α := ℝ)).mpr (card_le_card hQ1_F)).trans hAs_deg)⟩,
      #Q₂, mem_Icc.mpr ⟨_root_.Nat.ceil_le.mpr (by have := (hBs_bad z hz).1; linarith),
        _root_.Nat.le_floor
          (((_root_.Nat.cast_le (α := ℝ)).mpr (card_le_card hQ2_F)).trans hBs_deg)⟩,
      Q₁, mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩,
      Q₂, mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩, hnot_G0,
      (subset_filter_adj_iff_pairEdges_subset (Finset.disjoint_left.mp (disjoint_union_right.mpr
        ⟨Disjoint.mono hZ₀_Z hAs_sub hdZA, Disjoint.mono hZ₀_Z hBs_sub hdZB⟩) hz)
        (union_subset (inter_subset_right.trans subset_union_left)
          (inter_subset_right.trans subset_union_right)) E).mp
        (union_subset (hQ1_F.trans (filter_subset_filter _ subset_union_left))
          (hQ2_F.trans (filter_subset_filter _ subset_union_right)))⟩
  · rcases mem_product.mp hq_ab with ⟨haI, hbI⟩
    rcases mem_Icc.mp haI with ⟨ha_lo, ha_hi_min⟩
    rcases mem_Icc.mp hbI with ⟨hb_lo, hb_hi_min⟩
    have ha_hi : a_s ≤ K * s_large := ha_hi_min.trans (min_le_right _ _)
    have hb_hi : b_s ≤ K * s_large := hb_hi_min.trans (min_le_right _ _)
    have ha_real : (s_large : ℝ) ≤ (a_s : ℝ) := by exact_mod_cast ha_lo
    have hb_real : (s_large : ℝ) ≤ (b_s : ℝ) := by exact_mod_cast hb_lo
    let R_base : ℝ := β_t * (2 * Real.exp 1 / d') ^ (1 + L_mult)
    have hR_nn : 0 ≤ R_base := mul_nonneg hβ_t.le (pow_nonneg (by positivity) _)
    let b_prob : ℝ := 2 * (Fintype.card V : ℝ) ^ 2 * R_base ^ q_low
    refine ⟨b_prob, mul_nonneg (by positivity) (pow_nonneg hR_nn _),
      twoSided_cell_exp_le hV hs_large ha_hi hb_hi hz₀_le hp₀ hd' hβ_z hR_nn hc_rate hc_tail
        hc_log (_root_.Nat.le_ceil _) (_root_.Nat.le_ceil _) le_rfl hβ_rate hlog_large h_balance,
      fun Z₀ A_s B_s _ hAc hBc hdZA hdZB hdAB E_wit hEw ↦ ?_⟩
    · have hunif_w := hS_unif E_wit hEw
      refine ⟨?_, fun E_G0 hEG0_sub hGood z hz ↦ ?_⟩
      · simpa only [hAc, hBc] using card_inter_pairEdges_le_floor hs_min hp₀ hη₁ hunif_w hdAB
          (hAc ▸ (hlarge_smin.trans ha_lo)) (hBc ▸ (hlarge_smin.trans hb_lo))
      · have hzAB : z ∉ A_s ∪ B_s :=
          Finset.disjoint_left.mp (disjoint_union_right.mpr ⟨hdZA, hdZB⟩) hz
        have hG0_le : edgeSampleGraph E_G0 ≤ edgeSampleGraph E_wit :=
          edgeSampleGraph_mono (hEG0_sub.trans inter_subset_left)
        let Q1_range := Icc ⌈(d' / 2) * p * (a_s : ℝ)⌉₊ ⌊4 * p * (a_s : ℝ)⌋₊
        let Q2_range := Icc ⌈(d' / 2) * p * (b_s : ℝ)⌉₊ ⌊4 * p * (b_s : ℝ)⌋₊
        let BadPairs (q12 : ℕ × ℕ) := ((A_s.powersetCard q12.1) ×ˢ
          (B_s.powersetCard q12.2)).filter fun P ↦
            ¬ IsGoodSparsePair (edgeSampleGraph E_G0) (γ / 4) d₀ p P.1 P.2
        have hstar_sub : (pairEdges {z} (A_s ∪ B_s)).powerset.filter (StarBad A_s B_s E_G0 z) ⊆
            (Q1_range ×ˢ Q2_range).biUnion fun q12 ↦ (BadPairs q12).biUnion fun P ↦
              (pairEdges {z} (A_s ∪ B_s)).powerset.filter (pairEdges {z} (P.1 ∪ P.2) ⊆ ·) := by
          intro B_ed hBed
          rcases mem_filter.mp hBed with ⟨hBp', q₁, hq1, q₂, hq2, Q₁, hQ1, Q₂, hQ2, hng, hsub⟩
          rw [hAc] at hq1; rw [hBc] at hq2
          exact mem_biUnion.mpr ⟨(q₁, q₂), mem_product.mpr ⟨hq1, hq2⟩,
            mem_biUnion.mpr ⟨(Q₁, Q₂), mem_filter.mpr ⟨mem_product.mpr ⟨hQ1, hQ2⟩, hng⟩,
              mem_filter.mpr ⟨hBp', hsub⟩⟩⟩
        have hq12_each : ∀ q12 ∈ Q1_range ×ˢ Q2_range,
            ∑ B_ed ∈ (BadPairs q12).biUnion (fun P ↦
              (pairEdges {z} (A_s ∪ B_s)).powerset.filter (pairEdges {z} (P.1 ∪ P.2) ⊆ ·)),
              _root_.Finset.bernoulliWeight p (pairEdges {z} (A_s ∪ B_s)) B_ed ≤
            2 * R_base ^ q_low := by
          rintro ⟨q₁, q₂⟩ hq12
          rcases mem_product.mp hq12 with ⟨hq1, hq2⟩
          rcases mem_Icc.mp hq1 with ⟨hq1_lo, hq1_hi⟩
          rcases mem_Icc.mp hq2 with ⟨hq2_lo, hq2_hi⟩
          have hqlow_pos : 1 ≤ q_low := _root_.Nat.ceil_pos.mpr (by positivity)
          have hq1_ge_low : q_low ≤ q₁ := (_root_.Nat.ceil_mono
            (mul_le_mul_of_nonneg_left ha_real (by positivity))).trans hq1_lo
          have hq2_ge_low : q_low ≤ q₂ := (_root_.Nat.ceil_mono
            (mul_le_mul_of_nonneg_left hb_real (by positivity))).trans hq2_lo
          have hq1_hi_r : (q₁ : ℝ) ≤ 4 * p * (a_s : ℝ) :=
            (_root_.Nat.cast_le.mpr hq1_hi).trans (_root_.Nat.floor_le (by positivity))
          have hq2_hi_r : (q₂ : ℝ) ≤ 4 * p * (b_s : ℝ) :=
            (_root_.Nat.cast_le.mpr hq2_hi).trans (_root_.Nat.floor_le (by positivity))
          have h2q1 : 2 * q₁ ≤ #A_s := by
            rw [hAc]; exact_mod_cast (show 2 * (q₁ : ℝ) ≤ (a_s : ℝ) by
              linarith [mul_le_mul_of_nonneg_right hp₁ (_root_.Nat.cast_nonneg a_s)])
          have h2q2 : 2 * q₂ ≤ #B_s := by
            rw [hBc]; exact_mod_cast (show 2 * (q₂ : ℝ) ≤ (b_s : ℝ) by
              linarith [mul_le_mul_of_nonneg_right hp₁ (_root_.Nat.cast_nonneg b_s)])
          have hq1_dp : (d' / 2) * p * (a_s : ℝ) ≤ (q₁ : ℝ) :=
            (_root_.Nat.le_ceil _).trans (by exact_mod_cast hq1_lo)
          have hq2_dp : (d' / 2) * p * (b_s : ℝ) ≤ (q₂ : ℝ) :=
            (_root_.Nat.le_ceil _).trans (by exact_mod_cast hq2_lo)
          have hq1_dps : (d' / 2) * p * (s_large : ℝ) ≤ (q₁ : ℝ) :=
            (mul_le_mul_of_nonneg_left ha_real (by positivity)).trans hq1_dp
          have hq2_dps : (d' / 2) * p * (s_large : ℝ) ≤ (q₂ : ℝ) :=
            (mul_le_mul_of_nonneg_left hb_real (by positivity)).trans hq2_dp
          let BadQ1 := (A_s.powersetCard q₁).filter fun Q₁ ↦
            ¬ ((edgeSampleGraph E_G0).IsSparseRegular ε_1 p Q₁ B_s ∧
              d₂ - ε_1 ≤ (edgeSampleGraph E_G0).sparseDensity p Q₁ B_s)
          let GoodQ1 := (A_s.powersetCard q₁) \ BadQ1
          have hpair_split : BadPairs (q₁, q₂) ⊆ (BadQ1 ×ˢ B_s.powersetCard q₂) ∪
              GoodQ1.biUnion fun Q₁ ↦ ((B_s.powersetCard q₂).filter fun Q₂ ↦
                ¬ IsGoodSparsePair (edgeSampleGraph E_G0) (γ / 4) d₀ p Q₂ Q₁).image (Q₁, ·) := by
            rintro ⟨Q₁, Q₂⟩ hP
            rcases mem_filter.mp hP with ⟨hPprod, hng⟩
            rcases mem_product.mp hPprod with ⟨hQ1m, hQ2m⟩
            by_cases hbad1 : Q₁ ∈ BadQ1
            · exact mem_union_left _ (mem_product.mpr ⟨hbad1, hQ2m⟩)
            · refine mem_union_right _ (mem_biUnion.mpr ⟨Q₁, mem_sdiff.mpr ⟨hQ1m, hbad1⟩,
                mem_image.mpr ⟨Q₂, mem_filter.mpr ⟨hQ2m, fun hg ↦ hng
                  ((isGoodSparsePair_comm _ _ _ _ _ _).mp hg)⟩, rfl⟩⟩)
          have hBs_smin2 : 2 * (s_min : ℝ) ≤ ε_2 * (#B_s : ℝ) := by
            rw [hBc]
            exact (hsmin_large.trans (mul_le_mul_of_nonneg_right (hε43.trans hε32)
              (_root_.Nat.cast_nonneg _))).trans (mul_le_mul_of_nonneg_left hb_real hε2.le)
          have hc_BadQ1 : (#BadQ1 : ℝ) ≤ β_t ^ q₁ * (a_s.choose q₁ : ℝ) := by
            rw [← hAc]
            exact hOrc2 (edgeSampleGraph E_wit) (edgeSampleGraph E_G0) hG0_le hunif_w hdAB
              hGood.1 hGood.2 hBs_smin2 (hqlow_pos.trans hq1_ge_low) h2q1
              (hsmin_q.trans (mul_le_mul_of_nonneg_left hq1_dps hε2.le))
              (hM_star2.trans ((by ring : (d' / 2) * p ^ 2 * (s_large : ℝ) =
                p * ((d' / 2) * p * (s_large : ℝ))).trans_le
                  (mul_le_mul_of_nonneg_left hq1_dps hp₀.le)))
          have hc_GoodQ1_each : ∀ Q₁ ∈ GoodQ1,
              (#(((B_s.powersetCard q₂).filter fun Q₂ ↦
                ¬ IsGoodSparsePair (edgeSampleGraph E_G0)
                    (γ / 4) d₀ p Q₂ Q₁).image (Q₁, ·)) : ℝ) ≤
                β_t ^ q₂ * (b_s.choose q₂ : ℝ) := fun Q₁ hQ1g ↦ by
            have hQ1_pc := (mem_sdiff.mp hQ1g).1
            have hQ1_ok : (edgeSampleGraph E_G0).IsSparseRegular ε_1 p Q₁ B_s ∧
                d₂ - ε_1 ≤ (edgeSampleGraph E_G0).sparseDensity p Q₁ B_s :=
              Decidable.byContradiction fun hn ↦
                (mem_sdiff.mp hQ1g).2 (mem_filter.mpr ⟨hQ1_pc, hn⟩)
            have hQ1_smin1 : 2 * (s_min : ℝ) ≤ ε_1 * (#Q₁ : ℝ) := by
              rw [(mem_powersetCard.mp hQ1_pc).2]
              exact (hsmin_q.trans (mul_le_mul_of_nonneg_right hε21 (by positivity))).trans
                (mul_le_mul_of_nonneg_left hq1_dps hε1.le)
            refine (_root_.Nat.cast_le (α := ℝ).mpr card_image_le).trans ?_
            rw [← hBc]
            exact hOrc1 (edgeSampleGraph E_wit) (edgeSampleGraph E_G0) hG0_le hunif_w
              (Disjoint.mono_right (mem_powersetCard.mp hQ1_pc).1 hdAB.symm) hQ1_ok.1.symm
              ((edgeSampleGraph E_G0).sparseDensity_comm p Q₁ B_s ▸ hd₁.trans hQ1_ok.2)
              hQ1_smin1 (hqlow_pos.trans hq2_ge_low) h2q2
              ((hsmin_q.trans (mul_le_mul_of_nonneg_right hε21 (by positivity))).trans
                (mul_le_mul_of_nonneg_left hq2_dps hε1.le))
              (hM_star1.trans ((by ring : (d' / 2) * p ^ 2 * (s_large : ℝ) =
                p * ((d' / 2) * p * (s_large : ℝ))).trans_le
                  (mul_le_mul_of_nonneg_left hq2_dps hp₀.le)))
          have hc_BadPairs : (#(BadPairs (q₁, q₂)) : ℝ) ≤
              (β_t ^ q₁ + β_t ^ q₂) * (a_s.choose q₁ : ℝ) * (b_s.choose q₂ : ℝ) := by
            have h1 : (#(BadPairs (q₁, q₂)) : ℝ) ≤ (#BadQ1 : ℝ) * (b_s.choose q₂ : ℝ) +
                ∑ Q₁ ∈ GoodQ1, (#(((B_s.powersetCard q₂).filter fun Q₂ ↦
                  ¬ IsGoodSparsePair (edgeSampleGraph E_G0)
                      (γ / 4) d₀ p Q₂ Q₁).image (Q₁, ·)) : ℝ) := by
              simpa only [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_sum,
                card_powersetCard, hBc] using (_root_.Nat.cast_le (α := ℝ)).mpr
                  (((card_le_card hpair_split).trans (card_union_le _ _)).trans
                    (_root_.Nat.add_le_add (card_product _ _).le card_biUnion_le))
            have hGood_le : (#GoodQ1 : ℝ) ≤ (a_s.choose q₁ : ℝ) := by
              exact_mod_cast (card_le_card sdiff_subset).trans_eq (by rw [card_powersetCard, hAc])
            linarith [((sum_le_sum hc_GoodQ1_each).trans_eq
                (by rw [sum_const, nsmul_eq_mul])).trans
                (mul_le_mul_of_nonneg_right hGood_le (by positivity)),
              mul_le_mul_of_nonneg_right hc_BadQ1 (_root_.Nat.cast_nonneg (b_s.choose q₂))]
          have hP_eq : ∀ P ∈ BadPairs (q₁, q₂),
              ∑ B_ed ∈ (pairEdges {z} (A_s ∪ B_s)).powerset.filter
                  (pairEdges {z} (P.1 ∪ P.2) ⊆ ·),
                _root_.Finset.bernoulliWeight p (pairEdges {z} (A_s ∪ B_s)) B_ed =
                  p ^ q₁ * p ^ q₂ := by
            rintro ⟨Q₁, Q₂⟩ hP
            rcases mem_product.mp (mem_filter.mp hP).1 with ⟨hQ1m, hQ2m⟩
            rcases mem_powersetCard.mp hQ1m with ⟨hQ1s, hQ1c⟩
            rcases mem_powersetCard.mp hQ2m with ⟨hQ2s, hQ2c⟩
            rw [star_subset_bernoulliWeight_eq hzAB (union_subset
              (hQ1s.trans subset_union_left) (hQ2s.trans subset_union_right)) p,
              card_union_of_disjoint (Disjoint.mono hQ1s hQ2s hdAB), hQ1c, hQ2c, pow_add]
          let E2 : ℝ := 2 * Real.exp 1 / d'
          have hE2_ge1 : 1 ≤ E2 := by
            dsimp only [E2]; rw [one_le_div hd']; linarith [Real.add_one_le_exp (1 : ℝ)]
          have hβE2_le1 : β_t * E2 ≤ 1 := (mul_le_mul_of_nonneg_left
            (le_self_pow₀ hE2_ge1 (_root_.Nat.add_comm 1 L_mult ▸ _root_.Nat.succ_ne_zero L_mult))
            hβ_t.le).trans (hβ_rate.trans (Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_rate) (by positivity))))
          have hq_le_L : ∀ {q k : ℕ}, k ≤ K * s_large → (q : ℝ) ≤ 4 * p * (k : ℝ) →
              q ≤ L_mult * q_low := fun {q k} hk hqr ↦ by
            have hk_r : (k : ℝ) ≤ (K : ℝ) * (s_large : ℝ) := by exact_mod_cast hk
            have h1 : (q : ℝ) ≤ 4 * (K : ℝ) * p * (s_large : ℝ) :=
              hqr.trans ((mul_le_mul_of_nonneg_left hk_r (by positivity)).trans_eq (by ring))
            have h2 : 4 * (K : ℝ) * p * (s_large : ℝ) ≤ (L_mult : ℝ) * (q_low : ℝ) :=
              (by field_simp [hd'.ne']; ring : 4 * (K : ℝ) * p * (s_large : ℝ) =
                  (8 * (K : ℝ) / d') * ((d' / 2) * p * (s_large : ℝ))).trans_le
                (mul_le_mul (_root_.Nat.le_ceil _) (_root_.Nat.le_ceil _) (by positivity)
                  (_root_.Nat.cast_nonneg _))
            exact _root_.Nat.cast_le.mp ((h1.trans h2).trans_eq (_root_.Nat.cast_mul _ _).symm)
          have hterm_bound : ∀ {u v : ℕ}, q_low ≤ u → v ≤ L_mult * q_low →
              β_t ^ u * E2 ^ u * E2 ^ v ≤ R_base ^ q_low := fun {u v} hu hv ↦ by
            calc β_t ^ u * E2 ^ u * E2 ^ v = (β_t * E2) ^ u * E2 ^ v := by rw [mul_pow]
              _ ≤ (β_t * E2) ^ q_low * E2 ^ (L_mult * q_low) :=
                  mul_le_mul (pow_le_pow_of_le_one (by positivity) hβE2_le1 hu)
                    (pow_le_pow_right₀ hE2_ge1 hv) (by positivity) (by positivity)
              _ = R_base ^ q_low := by
                  dsimp only [R_base, E2]
                  rw [pow_mul, ← mul_pow, mul_assoc, ← pow_succ', _root_.Nat.add_comm]
          calc ∑ B_ed ∈ (BadPairs (q₁, q₂)).biUnion (fun P ↦
                (pairEdges {z} (A_s ∪ B_s)).powerset.filter (pairEdges {z} (P.1 ∪ P.2) ⊆ ·)),
                _root_.Finset.bernoulliWeight p (pairEdges {z} (A_s ∪ B_s)) B_ed
              ≤ (#(BadPairs (q₁, q₂)) : ℝ) * (p ^ q₁ * p ^ q₂) :=
                ((PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp1 _ _ _).trans
                  (sum_le_sum fun P hP ↦ (hP_eq P hP).le)).trans_eq
                    (by rw [sum_const, nsmul_eq_mul])
            _ ≤ ((β_t ^ q₁ + β_t ^ q₂) * (a_s.choose q₁ : ℝ) * (b_s.choose q₂ : ℝ)) *
                  (p ^ q₁ * p ^ q₂) := mul_le_mul_of_nonneg_right hc_BadPairs (by positivity)
            _ = (β_t ^ q₁ + β_t ^ q₂) * (((a_s.choose q₁ : ℝ) * p ^ q₁) *
                  ((b_s.choose q₂ : ℝ) * p ^ q₂)) := by ring
            _ ≤ (β_t ^ q₁ + β_t ^ q₂) * (E2 ^ q₁ * E2 ^ q₂) :=
                mul_le_mul_of_nonneg_left (mul_le_mul
                  (choose_mul_pow_le_div (hqlow_pos.trans hq1_ge_low) hp₀.le (by norm_num) hd'
                    (by linarith))
                  (choose_mul_pow_le_div (hqlow_pos.trans hq2_ge_low) hp₀.le (by norm_num) hd'
                    (by linarith))
                  (by positivity) (by positivity)) (by positivity)
            _ = β_t ^ q₁ * E2 ^ q₁ * E2 ^ q₂ + β_t ^ q₂ * E2 ^ q₂ * E2 ^ q₁ := by ring
            _ ≤ 2 * R_base ^ q_low :=
                (add_le_add (hterm_bound hq1_ge_low (hq_le_L hb_hi hq2_hi_r))
                  (hterm_bound hq2_ge_low (hq_le_L ha_hi hq1_hi_r))).trans_eq (two_mul _).symm
        have hcQ12 : (#(Q1_range ×ˢ Q2_range) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
          rw [card_product, sq]
          exact_mod_cast _root_.Nat.mul_le_mul
            (card_Icc_ceil_floor_le hs_large ha_lo (ha_hi_min.trans (min_le_left _ _))
              (by positivity) hp₀ (by linarith))
            (card_Icc_ceil_floor_le hs_large hb_lo (hb_hi_min.trans (min_le_left _ _))
              (by positivity) hp₀ (by linarith))
        exact sum_filter_congr_dec (calc
          ∑ B_ed ∈ (pairEdges {z} (A_s ∪ B_s)).powerset.filter (StarBad A_s B_s E_G0 z),
              _root_.Finset.bernoulliWeight p (pairEdges {z} (A_s ∪ B_s)) B_ed
            ≤ (#(Q1_range ×ˢ Q2_range) : ℝ) * (2 * R_base ^ q_low) :=
              (((sum_le_sum_of_subset_of_nonneg hstar_sub fun _ _ _ ↦
                _root_.Finset.bernoulliWeight_nonneg hp₀.le hp1 _ _).trans
                  (PaperLib.Finset.sum_biUnion_bernoulliWeight_le hp₀.le hp1 _ _ _)).trans
                    (sum_le_sum hq12_each)).trans_eq (by rw [sum_const, nsmul_eq_mul])
          _ ≤ (Fintype.card V : ℝ) ^ 2 * (2 * R_base ^ q_low) :=
              mul_le_mul_of_nonneg_right hcQ12 (mul_nonneg zero_le_two (pow_nonneg hR_nn _))
          _ = b_prob := by rw [← mul_assoc, mul_comm ((Fintype.card V : ℝ) ^ 2) 2])

end InheritanceEvents

end PaperLib.SimpleGraph

end
