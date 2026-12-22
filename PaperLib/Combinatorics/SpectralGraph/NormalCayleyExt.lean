/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.RepresentationTheory.CharacterTable.Table

import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification
import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Ordered Distinct Adjacency Eigenvalues and Spectra of Normal Cayley Graphs

This module develops two general spectral-graph-theoretic pillars and verifies them on concrete
nontrivial graph witnesses:

1. **Ordered distinct adjacency eigenvalues (`SimpleGraph.distinctEigenvalues`)**: the strictly
   decreasing duplicate-free list of distinct real adjacency eigenvalues of a finite simple graph,
   its uniqueness, isomorphism invariance, rank characterization via the count of strictly larger
   distinct eigenvalues, and agreement of its `0`-th entry with `SimpleGraph.largestEigenvalue`.
2. **Undirected normal Cayley connection sets (`SimpleGraph.IsNormalCayleySet`) and basic Cayley
   graph structure**: simplified adjacency `u⁻¹ * v ∈ S` (and `v * u⁻¹ ∈ S` under normality),
   exact neighborhoods, `|S|`-regularity, and `2`-colorability induced by a sign-type homomorphism
   `ε : G →* ℤˣ` sending `S` to `-1`.
3. **Zieschang's Normal Cayley Graph Spectrum Theorem** (Babai 1979; Diaconis–Shahshahani 1981;
   Zieschang 1988): for any finite group `G` and normal Cayley connection set `S : Set G`, the
   character ratios `SimpleGraph.normalCayleyCharEigenvalue S χ = ∑ g ∈ S.toFinset, χ g / χ 1` are
   real, the monic adjacency characteristic polynomial of `SimpleGraph.mulCayley S` over both `ℂ`
   and `ℝ` factors as `∏ i, (X - λ_i) ^ (d_i ^ 2)` across any complete irredundant family of simple
   `FDRep ℂ G` modules (and across `TauCeti.irreducibleCharacter ℂ` / `TauCeti.characterDegree ℂ`),
   each eigenvalue multiplicity `(mulCayley S).adjSpectrum.count θ` equals
   `∑_{j : λ_j = θ} d_j ^ 2`, and every adjacency eigenvalue of `SimpleGraph.mulCayley S` lies in
   `ℤ` whenever all character ratios lie in `ℤ`.
4. **Concrete `[Nontrivial]` witnesses**: `(⊤ : SimpleGraph (Fin 3)).distinctEigenvalues = [2, -1]`,
   and on the non-abelian symmetric group `Equiv.Perm (Fin 3)` with transposition set
   `{σ : Equiv.Perm (Fin 3) | σ.IsSwap}`, normality, connectedness, `3`-regularity,
   `2`-colorability, integer spectrum, eigenvalue multiplicities `1, 4, 1` at `3, 0, -3`, and
   `distinctEigenvalues = [3, 0, -3]`.

## Main declarations

- **Ordered distinct eigenvalues (`SimpleGraph`)**: `SimpleGraph.distinctEigenvalues`,
  `SimpleGraph.distinctEigenvalues_def`, `SimpleGraph.nodup_distinctEigenvalues`,
  `SimpleGraph.pairwise_gt_distinctEigenvalues`, `SimpleGraph.mem_distinctEigenvalues_iff`,
  `SimpleGraph.toFinset_distinctEigenvalues`, `SimpleGraph.distinctEigenvalues_eq_of_pairwise_gt`,
  `SimpleGraph.Iso.distinctEigenvalues_eq`, `SimpleGraph.distinctEigenvalues_ne_nil`,
  `SimpleGraph.length_distinctEigenvalues_pos`,
  `SimpleGraph.distinctEigenvalues_getElem?_eq_some_iff`,
  `SimpleGraph.distinctEigenvalues_getElem?_zero`.
- **Sign-coloring & normal Cayley sets (`SimpleGraph`)**:
  `SimpleGraph.mulCayleySignColoringBool`, `SimpleGraph.coe_mulCayleySignColoringBool`,
  `SimpleGraph.mulCayleySignColoringBool_apply`,
  `SimpleGraph.colorable_two_mulCayley_of_forall_mem_eq_neg_one`,
  `SimpleGraph.IsNormalCayleySet`, `SimpleGraph.isNormalCayleySet_def`,
  `SimpleGraph.isNormalCayleySet_iff`, `SimpleGraph.IsNormalCayleySet.notMem_one`,
  `SimpleGraph.IsNormalCayleySet.inv_eq_self`, `SimpleGraph.IsNormalCayleySet.inv_mem`,
  `SimpleGraph.IsNormalCayleySet.conj_mem`, `SimpleGraph.IsNormalCayleySet.adj_iff`,
  `SimpleGraph.IsNormalCayleySet.adj_iff_mul_inv`,
  `SimpleGraph.IsNormalCayleySet.neighborFinset_mulCayley`,
  `SimpleGraph.IsNormalCayleySet.degree_mulCayley`,
  `SimpleGraph.IsNormalCayleySet.isRegularOfDegree_mulCayley`.
- **Zieschang's Normal Cayley Graph Spectrum Theorem (`SimpleGraph`)**:
  `SimpleGraph.normalCayleyCharEigenvalue`, `SimpleGraph.normalCayleyCharEigenvalue_def`,
  `SimpleGraph.normalCayleyCharEigenvalue_eq_sum_div`,
  `SimpleGraph.IsNormalCayleySet.conj_normalCayleyCharEigenvalue_character`,
  `SimpleGraph.IsNormalCayleySet.im_normalCayleyCharEigenvalue_character`,
  `SimpleGraph.IsNormalCayleySet.coe_re_normalCayleyCharEigenvalue_character`,
  `SimpleGraph.IsNormalCayleySet.im_normalCayleyCharEigenvalue_irreducibleCharacter`,
  `SimpleGraph.IsNormalCayleySet.coe_re_normalCayleyCharEigenvalue_irreducibleCharacter`,
  `SimpleGraph.IsNormalCayleySet.charpoly_adjMatrix_complex_eq_prod`,
  `SimpleGraph.IsNormalCayleySet.charpoly_adjMatrix_real_eq_prod`,
  `SimpleGraph.IsNormalCayleySet.adjSpectrum_eq_sum`,
  `SimpleGraph.IsNormalCayleySet.mem_adjSpectrum_iff_exists`,
  `SimpleGraph.IsNormalCayleySet.count_adjSpectrum_eq_sum`,
  `SimpleGraph.IsNormalCayleySet.exists_int_of_mem_adjSpectrum_of_complete_family`,
  `SimpleGraph.IsNormalCayleySet.charpoly_adjMatrix_complex_eq_prod_irreducibleCharacter`,
  `SimpleGraph.IsNormalCayleySet.charpoly_adjMatrix_real_eq_prod_irreducibleCharacter`,
  `SimpleGraph.IsNormalCayleySet.adjSpectrum_eq_sum_irreducibleCharacter`,
  `SimpleGraph.IsNormalCayleySet.mem_adjSpectrum_iff_exists_irreducibleCharacter`,
  `SimpleGraph.IsNormalCayleySet.count_adjSpectrum_eq_sum_characterDegree_sq`,
  `SimpleGraph.IsNormalCayleySet.coe_count_adjSpectrum_eq_sum_irreducibleCharacter_one_sq`,
  `SimpleGraph.IsNormalCayleySet.exists_int_of_mem_adjSpectrum_of_forall_exists_int`.
- **Concrete `[Nontrivial]` witnesses (`SimpleGraph`)**:
  `SimpleGraph.distinctEigenvalues_top_fin_three`,
  `SimpleGraph.isNormalCayleySet_isSwap_fin_three`,
  `SimpleGraph.connected_mulCayley_isSwap_fin_three`,
  `SimpleGraph.isRegularOfDegree_mulCayley_isSwap_fin_three`,
  `SimpleGraph.colorable_two_mulCayley_isSwap_fin_three`,
  `SimpleGraph.count_adjSpectrum_mulCayley_isSwap_fin_three_three`,
  `SimpleGraph.count_adjSpectrum_mulCayley_isSwap_fin_three_zero`,
  `SimpleGraph.count_adjSpectrum_mulCayley_isSwap_fin_three_neg_three`,
  `SimpleGraph.exists_int_of_mem_adjSpectrum_mulCayley_isSwap_fin_three`,
  `SimpleGraph.distinctEigenvalues_mulCayley_isSwap_fin_three`.

## References

* Elena V. Konstantinova, Artem Kravchuk, *Spectrum of the Transposition graph*,
  arXiv:2204.03153 (2022) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped BigOperators Matrix Pointwise Polynomial

namespace SimpleGraph

/-! ### 1. Ordered Distinct Adjacency Eigenvalues -/

section DistinctEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The strictly decreasing duplicate-free list of distinct real adjacency eigenvalues of a finite
simple graph `G`, obtained by sorting `G.adjSpectrum.toFinset` under `(· ≥ ·)`. -/
noncomputable def distinctEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] : List ℝ :=
  G.adjSpectrum.toFinset.sort (· ≥ ·)

/-- Definitional expansion of `SimpleGraph.distinctEigenvalues`. -/
theorem distinctEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.distinctEigenvalues = G.adjSpectrum.toFinset.sort (· ≥ ·) := by
  rfl

/-- `G.distinctEigenvalues` contains no duplicate entries. -/
theorem nodup_distinctEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.distinctEigenvalues.Nodup :=
  G.adjSpectrum.toFinset.sort_nodup (· ≥ ·)

/-- `G.distinctEigenvalues` is strictly decreasing (`List.Pairwise (· > ·)`). -/
theorem pairwise_gt_distinctEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.distinctEigenvalues.Pairwise (· > ·) :=
  G.adjSpectrum.toFinset.sortedGT_sort.pairwise

/-- Membership in `G.distinctEigenvalues` coincides with membership in `G.adjSpectrum`. -/
@[simp, grind =]
theorem mem_distinctEigenvalues_iff (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    θ ∈ G.distinctEigenvalues ↔ θ ∈ G.adjSpectrum := by
  rw [distinctEigenvalues_def, Finset.mem_sort, Multiset.mem_toFinset]

/-- The underlying `Finset` of `G.distinctEigenvalues` is `G.adjSpectrum.toFinset`. -/
@[simp, grind =]
theorem toFinset_distinctEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.distinctEigenvalues.toFinset = G.adjSpectrum.toFinset :=
  G.adjSpectrum.toFinset.sort_toFinset (· ≥ ·)

/-- Any strictly decreasing list of real numbers whose entries have the same membership as
`G.adjSpectrum` equals `G.distinctEigenvalues`. -/
theorem distinctEigenvalues_eq_of_pairwise_gt (G : SimpleGraph V) [DecidableRel G.Adj]
    {l : List ℝ} (hl : l.Pairwise (· > ·)) (hmem : ∀ θ, θ ∈ l ↔ θ ∈ G.adjSpectrum) :
    G.distinctEigenvalues = l := by
  have hnodup : l.Nodup := hl.imp ne_of_gt
  have hge : l.Pairwise (· ≥ ·) := hl.imp le_of_lt
  have hfin : G.adjSpectrum.toFinset = l.toFinset := by
    ext θ
    simp [hmem]
  rw [distinctEigenvalues_def, hfin]
  exact (List.toFinset_sort (r := (· ≥ ·)) hnodup).mpr hge

/-- Isomorphic finite simple graphs have equal ordered lists of distinct adjacency eigenvalues. -/
theorem Iso.distinctEigenvalues_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    G.distinctEigenvalues = H.distinctEigenvalues := by
  rw [distinctEigenvalues_def, distinctEigenvalues_def, e.adjSpectrum_eq]

/-- On a nonempty finite vertex type, `G.distinctEigenvalues` has positive length. -/
theorem length_distinctEigenvalues_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.distinctEigenvalues.length := by
  have hcard : 0 < Multiset.card G.adjSpectrum := by
    rw [G.card_adjSpectrum]
    exact Fintype.card_pos
  obtain ⟨θ, hθ⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  exact List.length_pos_of_mem ((G.mem_distinctEigenvalues_iff θ).mpr hθ)

/-- On a nonempty finite vertex type, `G.distinctEigenvalues` is nonempty. -/
theorem distinctEigenvalues_ne_nil [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.distinctEigenvalues ≠ [] :=
  List.ne_nil_of_length_pos G.length_distinctEigenvalues_pos

private lemma card_filter_gt_of_pairwise_gt {l : List ℝ} (hl : l.Pairwise (· > ·))
    (i : Fin l.length) :
    (l.toFinset.filter (· > l[i.val])).card = i.val := by
  have hnodup : l.Nodup := hl.imp ne_of_gt
  have hfilter :
      l.toFinset.filter (· > l[i.val]) =
        (Finset.univ : Finset (Fin i.val)).map
          ⟨fun j ↦ l.get ⟨j.val, lt_trans j.isLt i.isLt⟩,
            fun j₁ j₂ h ↦ Fin.ext ((hnodup.getElem_inj_iff).mp (by simpa using h))⟩ := by
    ext μ
    simp only [Finset.mem_filter, List.mem_toFinset, gt_iff_lt, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, List.get_eq_getElem, true_and]
    constructor
    · rintro ⟨hμ, hlt⟩
      obtain ⟨m, hm_len, rfl⟩ := List.mem_iff_getElem.mp hμ
      have hmi : m < i.val := by
        by_contra hnot
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | him
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (List.pairwise_iff_getElem.mp hl i.val m i.isLt hm_len him)
      exact ⟨⟨m, hmi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨List.getElem_mem _,
        List.pairwise_iff_getElem.mp hl j.val i.val (lt_trans j.isLt i.isLt) i.isLt j.isLt⟩
  rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Rank characterization of `G.distinctEigenvalues`: `G.distinctEigenvalues[k]? = some θ` if and
only if `θ` lies in `G.adjSpectrum` and exactly `k` distinct eigenvalues of `G` are strictly
greater than `θ`. -/
theorem distinctEigenvalues_getElem?_eq_some_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (θ : ℝ) :
    G.distinctEigenvalues[k]? = some θ ↔
      θ ∈ G.adjSpectrum ∧ (G.adjSpectrum.toFinset.filter (· > θ)).card = k := by
  rw [List.getElem?_eq_some_iff, ← G.toFinset_distinctEigenvalues]
  constructor
  · rintro ⟨hk, rfl⟩
    exact ⟨(G.mem_distinctEigenvalues_iff _).mp (List.getElem_mem hk),
      card_filter_gt_of_pairwise_gt G.pairwise_gt_distinctEigenvalues ⟨k, hk⟩⟩
  · rintro ⟨hθ, hcard⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((G.mem_distinctEigenvalues_iff θ).mpr hθ)
    have hik : i = k :=
      (card_filter_gt_of_pairwise_gt G.pairwise_gt_distinctEigenvalues ⟨i, hi⟩).symm.trans hcard
    subst hik
    exact ⟨hi, rfl⟩

/-- On a nonempty finite vertex type, the leading (`0`-th) entry of `G.distinctEigenvalues` is the
largest adjacency eigenvalue `G.largestEigenvalue`. -/
theorem distinctEigenvalues_getElem?_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.distinctEigenvalues[0]? = some G.largestEigenvalue := by
  rw [distinctEigenvalues_getElem?_eq_some_iff]
  refine ⟨G.largestEigenvalue_mem_adjSpectrum,
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun μ hμ ↦ ?_)⟩
  rw [gt_iff_lt, not_lt]
  exact G.le_largestEigenvalue_of_mem_adjSpectrum (Multiset.mem_toFinset.mp hμ)

end DistinctEigenvalues

/-! ### 2. Normal Cayley Connection Sets and Basic Cayley Graph Structure -/

section NormalCayleyBasic

/-- Proper `Bool`-coloring of `SimpleGraph.mulCayley S` induced by a homomorphism `ε : G →* ℤˣ`
satisfying `ε s = -1` for every `s ∈ S`, sending `g` to `decide (ε g = 1)`. -/
def mulCayleySignColoringBool {G : Type*} [Group G] {S : Set G}
    (ε : G →* ℤˣ) (hε : ∀ s ∈ S, ε s = -1) :
    (mulCayley S).Coloring Bool :=
  Coloring.mk (fun g ↦ decide (ε g = 1)) fun {u v} hadj ↦ by
    have hneg : ε v = -ε u := by
      rcases (mulCayley_adj S u v).mp hadj with ⟨-, h₁ | h₂⟩
      · have hm : (ε u)⁻¹ * ε v = -1 := by rw [← map_inv, ← map_mul, hε _ h₁]
        calc ε v = ε u * ((ε u)⁻¹ * ε v) := (mul_inv_cancel_left (ε u) (ε v)).symm
          _ = -ε u := by rw [hm, mul_neg, mul_one]
      · have hm : (ε v)⁻¹ * ε u = -1 := by rw [← map_inv, ← map_mul, hε _ h₂]
        have hu : ε u = -ε v :=
          calc ε u = ε v * ((ε v)⁻¹ * ε u) := (mul_inv_cancel_left (ε v) (ε u)).symm
            _ = -ε v := by rw [hm, mul_neg, mul_one]
        rw [hu, neg_neg]
    rcases Int.units_eq_one_or (ε u) with hu | hu <;> simp [hneg, hu]

/-- Underlying function of `SimpleGraph.mulCayleySignColoringBool`. -/
theorem coe_mulCayleySignColoringBool {G : Type*} [Group G] {S : Set G}
    (ε : G →* ℤˣ) (hε : ∀ s ∈ S, ε s = -1) :
    ⇑(mulCayleySignColoringBool ε hε) = fun g ↦ decide (ε g = 1) := by
  rfl

/-- Evaluation of `SimpleGraph.mulCayleySignColoringBool` at a group element `g : G`. -/
@[simp, grind =]
theorem mulCayleySignColoringBool_apply {G : Type*} [Group G] {S : Set G}
    (ε : G →* ℤˣ) (hε : ∀ s ∈ S, ε s = -1) (g : G) :
    mulCayleySignColoringBool ε hε g = decide (ε g = 1) := by
  rfl

/-- If a homomorphism `ε : G →* ℤˣ` sends every `s ∈ S` to `-1`, then `SimpleGraph.mulCayley S` is
`2`-colorable (bipartite). -/
theorem colorable_two_mulCayley_of_forall_mem_eq_neg_one {G : Type*} [Group G] {S : Set G}
    (ε : G →* ℤˣ) (hε : ∀ s ∈ S, ε s = -1) :
    (mulCayley S).Colorable 2 := by
  simpa using (mulCayleySignColoringBool ε hε).colorable

/-- A subset `S` of a group `G` is a **normal Cayley connection set** if `1 ∉ S`, `S` is closed
under inversion (`S⁻¹ = S`), and `S` is invariant under conjugation (`g * s * g⁻¹ ∈ S` for all
`g : G` and `s ∈ S`). -/
def IsNormalCayleySet {G : Type*} [Group G] (S : Set G) : Prop :=
  (1 : G) ∉ S ∧ S⁻¹ = S ∧ ∀ (g : G) {s : G}, s ∈ S → g * s * g⁻¹ ∈ S

/-- Definitional expansion of `SimpleGraph.IsNormalCayleySet`. -/
theorem isNormalCayleySet_def {G : Type*} [Group G] (S : Set G) :
    IsNormalCayleySet S =
      ((1 : G) ∉ S ∧ S⁻¹ = S ∧ ∀ (g : G) {s : G}, s ∈ S → g * s * g⁻¹ ∈ S) := by
  rfl

/-- Equivalence characterization of `SimpleGraph.IsNormalCayleySet`. -/
@[grind =]
theorem isNormalCayleySet_iff {G : Type*} [Group G] {S : Set G} :
    IsNormalCayleySet S ↔
      (1 : G) ∉ S ∧ S⁻¹ = S ∧ ∀ (g : G) {s : G}, s ∈ S → g * s * g⁻¹ ∈ S := by
  rfl

namespace IsNormalCayleySet

variable {G : Type*} [Group G] {S : Set G}

/-- A normal Cayley connection set does not contain `1`. -/
theorem notMem_one (hS : IsNormalCayleySet S) : (1 : G) ∉ S :=
  hS.1

/-- A normal Cayley connection set satisfies `S⁻¹ = S`. -/
theorem inv_eq_self (hS : IsNormalCayleySet S) : S⁻¹ = S :=
  hS.2.1

/-- Membership in a normal Cayley connection set is closed under inversion. -/
theorem inv_mem (hS : IsNormalCayleySet S) {s : G} (hs : s ∈ S) : s⁻¹ ∈ S := by
  rw [← hS.inv_eq_self]
  exact Set.inv_mem_inv.mpr hs

/-- Membership in a normal Cayley connection set is closed under conjugation. -/
theorem conj_mem (hS : IsNormalCayleySet S) (g : G) {s : G} (hs : s ∈ S) :
    g * s * g⁻¹ ∈ S :=
  hS.2.2 g hs

/-- In `SimpleGraph.mulCayley S` for a normal Cayley connection set `S`, `u` and `v` are adjacent
if and only if `u⁻¹ * v ∈ S`. -/
theorem adj_iff (hS : IsNormalCayleySet S) (u v : G) :
    (mulCayley S).Adj u v ↔ u⁻¹ * v ∈ S := by
  rw [mulCayley_adj]
  have hsymm : v⁻¹ * u ∈ S ↔ u⁻¹ * v ∈ S := by
    conv_lhs => rw [← hS.inv_eq_self]
    rw [Set.mem_inv, mul_inv_rev, inv_inv]
  rw [hsymm, or_self]
  refine ⟨And.right, fun hmem ↦ ⟨?_, hmem⟩⟩
  rintro rfl
  exact hS.notMem_one (by simpa using hmem)

/-- In `SimpleGraph.mulCayley S` for a normal Cayley connection set `S`, `u` and `v` are adjacent
if and only if `v * u⁻¹ ∈ S`. -/
theorem adj_iff_mul_inv (hS : IsNormalCayleySet S) (u v : G) :
    (mulCayley S).Adj u v ↔ v * u⁻¹ ∈ S := by
  rw [hS.adj_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [mul_assoc] using hS.conj_mem u h
  · simpa [mul_assoc] using hS.conj_mem u⁻¹ h

/-- Neighborhood finset of `u` in `SimpleGraph.mulCayley S` for a normal Cayley connection set `S`
in a finite group `G`. -/
theorem neighborFinset_mulCayley [Fintype G] [DecidablePred (· ∈ S)]
    [DecidableRel (mulCayley S).Adj] (hS : IsNormalCayleySet S) (u : G) :
    (mulCayley S).neighborFinset u = S.toFinset.map ⟨fun s ↦ u * s, mul_right_injective u⟩ := by
  ext v
  simp only [mem_neighborFinset, hS.adj_iff, Finset.mem_map, Set.mem_toFinset,
    Function.Embedding.coeFn_mk]
  exact ⟨fun hv ↦ ⟨u⁻¹ * v, hv, mul_inv_cancel_left u v⟩,
    fun ⟨s, hs, hus⟩ ↦ hus ▸ (inv_mul_cancel_left u s).symm ▸ hs⟩

/-- Vertex degree in `SimpleGraph.mulCayley S` for a normal Cayley connection set `S` in a finite
group `G`. -/
theorem degree_mulCayley [Fintype G] [DecidablePred (· ∈ S)]
    [DecidableRel (mulCayley S).Adj] (hS : IsNormalCayleySet S) (u : G) :
    (mulCayley S).degree u = S.toFinset.card := by
  rw [← card_neighborFinset_eq_degree, hS.neighborFinset_mulCayley u, Finset.card_map]

/-- Regularity of `SimpleGraph.mulCayley S` of degree `S.toFinset.card` for a normal Cayley
connection set `S` in a finite group `G`. -/
theorem isRegularOfDegree_mulCayley [Fintype G] [DecidablePred (· ∈ S)]
    [DecidableRel (mulCayley S).Adj] (hS : IsNormalCayleySet S) :
    (mulCayley S).IsRegularOfDegree S.toFinset.card :=
  hS.degree_mulCayley

end IsNormalCayleySet

end NormalCayleyBasic

/-! ### 3. Zieschang's Normal Cayley Graph Spectrum Theorem -/

section ZieschangSpectrum

/-- The complex character eigenvalue ratio `∑ g ∈ S.toFinset, χ g / χ 1` attached to a subset
`S : Set G` of a finite group `G` and a function `χ : G → ℂ`. -/
noncomputable def normalCayleyCharEigenvalue {G : Type*} [Group G] [Fintype G]
    (S : Set G) [DecidablePred (· ∈ S)] (χ : G → ℂ) : ℂ :=
  ∑ g ∈ S.toFinset, χ g / χ 1

/-- Definitional expansion of `SimpleGraph.normalCayleyCharEigenvalue`. -/
theorem normalCayleyCharEigenvalue_def {G : Type*} [Group G] [Fintype G]
    (S : Set G) [DecidablePred (· ∈ S)] (χ : G → ℂ) :
    normalCayleyCharEigenvalue S χ = ∑ g ∈ S.toFinset, χ g / χ 1 := by
  rfl

/-- Quotient form `(∑ g ∈ S.toFinset, χ g) / χ 1` of `SimpleGraph.normalCayleyCharEigenvalue`. -/
theorem normalCayleyCharEigenvalue_eq_sum_div {G : Type*} [Group G] [Fintype G]
    (S : Set G) [DecidablePred (· ∈ S)] (χ : G → ℂ) :
    normalCayleyCharEigenvalue S χ = (∑ g ∈ S.toFinset, χ g) / χ 1 :=
  (Finset.sum_div S.toFinset χ (χ 1)).symm

private def piMatrixLinearEquivFun {R : Type*} [Semiring R] {n : ℕ} (d : Fin n → ℕ) :
    (Π k : Fin n, Matrix (Fin (d k)) (Fin (d k)) R) ≃ₗ[R]
      ((Σ k : Fin n, Fin (d k) × Fin (d k)) → R) where
  toFun x p := x p.1 p.2.1 p.2.2
  invFun f k r s := f ⟨k, (r, s)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private lemma roots_prod_X_sub_C_pow {ι : Type*} (s : Finset ι) (r : ι → ℝ) (m : ι → ℕ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i)) ^ m i).roots =
      ∑ i ∈ s, Multiset.replicate (m i) (r i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hmonic :
        ((Polynomial.X - Polynomial.C (r a)) ^ m a *
          ∏ i ∈ t, (Polynomial.X - Polynomial.C (r i)) ^ m i).Monic :=
      ((Polynomial.monic_X_sub_C (r a)).pow (m a)).mul
        (Polynomial.monic_prod_of_monic t _ fun i _ ↦ (Polynomial.monic_X_sub_C (r i)).pow (m i))
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Polynomial.roots_mul hmonic.ne_zero,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, ih]

private lemma simple_fdRep_of_isIrreducible {G : Type*} [Group G] {W : Type}
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (ρ : Representation ℂ G W) (hρ : ρ.IsIrreducible) :
    Simple (FDRep.of ρ) := by
  have : Representation.IsIrreducible (FDRep.of ρ).ρ := by
    simpa only [FDRep.of_ρ'] using hρ
  exact FDRep.simple_of_isIrreducible _

namespace IsNormalCayleySet

section Realness

variable {G : Type*} [Group G] [Fintype G] {S : Set G} [DecidablePred (· ∈ S)]

/-- For a normal Cayley connection set `S` and any finite-dimensional complex representation
`W : FDRep ℂ G`, `normalCayleyCharEigenvalue S W.character` is invariant under complex conjugation.
-/
theorem conj_normalCayleyCharEigenvalue_character (hS : IsNormalCayleySet S) (W : FDRep ℂ G) :
    starRingEnd ℂ (normalCayleyCharEigenvalue S W.character) =
      normalCayleyCharEigenvalue S W.character := by
  rw [normalCayleyCharEigenvalue_eq_sum_div, map_div₀, map_sum]
  have hsum :
      ∑ g ∈ S.toFinset, starRingEnd ℂ (W.character g) = ∑ g ∈ S.toFinset, W.character g := by
    simp_rw [FDRep.conj_char]
    refine Finset.sum_equiv (Equiv.inv G) ?_ fun _ _ ↦ rfl
    intro g
    simp only [Set.mem_toFinset, Equiv.inv_apply]
    exact ⟨hS.inv_mem, fun hg ↦ by simpa using hS.inv_mem hg⟩
  have hone : starRingEnd ℂ (W.character 1) = W.character 1 := by
    rw [FDRep.char_one, map_natCast]
  rw [hsum, hone]

/-- For a normal Cayley connection set `S` and any `W : FDRep ℂ G`,
`normalCayleyCharEigenvalue S W.character` has zero imaginary part. -/
@[simp]
theorem im_normalCayleyCharEigenvalue_character (hS : IsNormalCayleySet S) (W : FDRep ℂ G) :
    (normalCayleyCharEigenvalue S W.character).im = 0 :=
  Complex.conj_eq_iff_im.mp (hS.conj_normalCayleyCharEigenvalue_character W)

/-- For a normal Cayley connection set `S` and any `W : FDRep ℂ G`, casting the real part of
`normalCayleyCharEigenvalue S W.character` back to `ℂ` recovers the complex value. -/
@[simp]
theorem coe_re_normalCayleyCharEigenvalue_character (hS : IsNormalCayleySet S) (W : FDRep ℂ G) :
    ((normalCayleyCharEigenvalue S W.character).re : ℂ) =
      normalCayleyCharEigenvalue S W.character :=
  Complex.conj_eq_iff_re.mp (hS.conj_normalCayleyCharEigenvalue_character W)

/-- Every enumerated irreducible complex character `TauCeti.irreducibleCharacter ℂ i` of a finite
group `G` has real `normalCayleyCharEigenvalue` on a normal Cayley connection set `S`. -/
@[simp]
theorem im_normalCayleyCharEigenvalue_irreducibleCharacter (hS : IsNormalCayleySet S)
    (i : Fin (Nat.card (ConjClasses G))) :
    (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i)).im = 0 := by
  simpa only [FDRep.character_of, TauCeti.character_irreducibleRepresentation] using
    hS.im_normalCayleyCharEigenvalue_character
      (FDRep.of (TauCeti.irreducibleRepresentation ℂ (G := G) i))

/-- Casting the real part of `normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ i)` back
to `ℂ` recovers the complex value. -/
@[simp]
theorem coe_re_normalCayleyCharEigenvalue_irreducibleCharacter (hS : IsNormalCayleySet S)
    (i : Fin (Nat.card (ConjClasses G))) :
    ((normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i)).re : ℂ) =
      normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i) := by
  simpa only [FDRep.character_of, TauCeti.character_irreducibleRepresentation] using
    hS.coe_re_normalCayleyCharEigenvalue_character
      (FDRep.of (TauCeti.irreducibleRepresentation ℂ (G := G) i))

end Realness

section CompleteFamily

private noncomputable def cayleySumAlgElem {G : Type*} (T : Finset G) :
    MonoidAlgebra ℂ G :=
  ∑ s ∈ T, MonoidAlgebra.single s (1 : ℂ)

private lemma cayleySumAlgElem_mem_center {G : Type*} [Group G] {T : Finset G}
    (hconj : ∀ (g : G) {s : G}, s ∈ T → g * s * g⁻¹ ∈ T) :
    cayleySumAlgElem T ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using MonoidAlgebra.induction_on with
  | of g =>
    dsimp [cayleySumAlgElem]
    rw [MonoidAlgebra.of_apply, Finset.mul_sum, Finset.sum_mul]
    simp_rw [MonoidAlgebra.single_mul_single, one_mul]
    refine Finset.sum_equiv
      { toFun := fun s ↦ g * s * g⁻¹
        invFun := fun t ↦ g⁻¹ * t * g
        left_inv := fun s ↦ by group
        right_inv := fun t ↦ by group } ?_ ?_
    · intro s
      simp only [Equiv.coe_fn_mk]
      exact ⟨hconj g, fun h ↦ by simpa [mul_assoc] using hconj g⁻¹ h⟩
    · intro s _
      simp [mul_assoc]
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | smul r x hx => rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hx]

private lemma toMatrix_mulLeft_cayleySumAlgElem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {S : Set G} [DecidableRel (mulCayley S).Adj] (hS : IsNormalCayleySet S)
    {T : Finset G} (hT : ∀ g, g ∈ T ↔ g ∈ S) :
    LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
      (LinearMap.mulLeft ℂ (cayleySumAlgElem T)) = (mulCayley S).adjMatrix ℂ := by
  ext v u
  rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_repr]
  change (cayleySumAlgElem T * MonoidAlgebra.single u (1 : ℂ)).coeff v = _
  dsimp [cayleySumAlgElem]
  rw [Finset.sum_mul]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  have hcoeff : ∀ (t : Finset G) (f : G → MonoidAlgebra ℂ G),
      (∑ s ∈ t, f s).coeff v = ∑ s ∈ t, (f s).coeff v := by
    intro t f
    induction t using Finset.induction with
    | empty => rfl
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]
      rfl
  rw [hcoeff]
  have hsingle : ∀ a : G,
      (MonoidAlgebra.single a (1 : ℂ)).coeff v = if a = v then 1 else 0 :=
    fun a ↦ (Finsupp.single_apply (a := a) (a' := v)).trans (if_congr eq_comm rfl rfl)
  simp_rw [hsingle]
  have hiff : ∀ s : G, (s * u = v ↔ s = v * u⁻¹) := fun s ↦ eq_mul_inv_iff_mul_eq.symm
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  exact if_congr ((hT _).trans ((hS.adj_iff_mul_inv u v).symm.trans (adj_comm (mulCayley S) u v)))
    rfl rfl

private lemma centerScalar_eq_normalCayleyCharEigenvalue {G : Type*} [Group G] [Fintype G]
    {S : Set G} [DecidablePred (· ∈ S)] {n : ℕ} {d : Fin n → ℕ} [∀ k, NeZero (d k)]
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π k : Fin n, Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (hS : IsNormalCayleySet S) (k : Fin n) :
    e.centerMonoidAlgebraAlgEquivPi
        ⟨cayleySumAlgElem S.toFinset,
          cayleySumAlgElem_mem_center fun g {_s} hs ↦
            Set.mem_toFinset.mpr (hS.conj_mem g (Set.mem_toFinset.mp hs))⟩ k =
      normalCayleyCharEigenvalue S (TauCeti.blockRepresentation e k).character := by
  set z : Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
    ⟨cayleySumAlgElem S.toFinset,
      cayleySumAlgElem_mem_center fun g {_s} hs ↦
        Set.mem_toFinset.mpr (hS.conj_mem g (Set.mem_toFinset.mp hs))⟩
  set c : ℂ := e.centerMonoidAlgebraAlgEquivPi z k
  let ρ := TauCeti.blockRepresentation e k
  have hact : ρ.asAlgebraHom (cayleySumAlgElem S.toFinset) = c • LinearMap.id := by
    rw [TauCeti.asAlgebraHom_blockRepresentation, TauCeti.blockAlgHom_apply]
    have hez : e (cayleySumAlgElem S.toFinset) k =
        algebraMap ℂ (Matrix (Fin (d k)) (Fin (d k)) ℂ) c :=
      (AlgEquiv.algebraMap_centerMonoidAlgebraAlgEquivPi_apply e z k).symm
    rw [hez, Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rfl
  have htr_rhs :
      LinearMap.trace ℂ (Fin (d k) → ℂ) (ρ.asAlgebraHom (cayleySumAlgElem S.toFinset)) =
        c * (d k : ℂ) := by
    rw [hact, map_smul, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul]
  have htr_lhs :
      LinearMap.trace ℂ (Fin (d k) → ℂ) (ρ.asAlgebraHom (cayleySumAlgElem S.toFinset)) =
        ∑ g ∈ S.toFinset, ρ.character g := by
    dsimp [cayleySumAlgElem]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← MonoidAlgebra.of_apply, Representation.asAlgebraHom_of]
    rfl
  have hdk_ne : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (d k))
  have hone : ρ.character 1 = (d k : ℂ) := by
    rw [Representation.char_one, Module.finrank_fin_fun]
  rw [normalCayleyCharEigenvalue_eq_sum_div, hone]
  exact eq_div_of_mul_eq hdk_ne (htr_rhs.symm.trans htr_lhs)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {S : Set G} [DecidablePred (· ∈ S)] [DecidableRel (mulCayley S).Adj]

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (complex characteristic polynomial)**: for a
finite group `G`, a normal Cayley connection set `S : Set G`, and any complete irredundant finite
family `V : ι → FDRep ℂ G` of simple `ℂ[G]`-modules, the monic complex adjacency characteristic
polynomial of `SimpleGraph.mulCayley S` factors as
`∏ i : ι, (X - C (normalCayleyCharEigenvalue S (V i).character)) ^ (Module.finrank ℂ (V i) ^ 2)`. -/
theorem charpoly_adjMatrix_complex_eq_prod (hS : IsNormalCayleySet S)
    {ι : Type*} [Fintype ι] (V : ι → FDRep ℂ G) [∀ i, Simple (V i)]
    (hpair : Pairwise fun i j ↦ IsEmpty (V i ≅ V j))
    (hcard : Fintype.card ι = Nat.card (ConjClasses G)) :
    ((mulCayley S).adjMatrix ℂ).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (normalCayleyCharEigenvalue S (V i).character)) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  obtain ⟨n, d, hd, ⟨e⟩⟩ := TauCeti.exists_algEquiv_pi_matrix ℂ G
  set z : Subalgebra.center ℂ (MonoidAlgebra ℂ G) :=
    ⟨cayleySumAlgElem S.toFinset,
      cayleySumAlgElem_mem_center fun g {_s} hs ↦
        Set.mem_toFinset.mpr (hS.conj_mem g (Set.mem_toFinset.mp hs))⟩
  set c : Fin n → ℂ := e.centerMonoidAlgebraAlgEquivPi z
  let E : MonoidAlgebra ℂ G ≃ₗ[ℂ] ((Σ k : Fin n, Fin (d k) × Fin (d k)) → ℂ) :=
    e.toLinearEquiv.trans (piMatrixLinearEquivFun d)
  have hconj :
      E.conj (LinearMap.mulLeft ℂ (cayleySumAlgElem S.toFinset)) =
        (Matrix.diagonal fun p : Σ k : Fin n, Fin (d k) × Fin (d k) ↦ c p.1).mulVecLin := by
    refine LinearMap.ext fun f ↦ funext fun p ↦ ?_
    have hmul :
        e (cayleySumAlgElem S.toFinset * e.symm ((piMatrixLinearEquivFun d).symm f)) p.1 =
          c p.1 • (piMatrixLinearEquivFun d).symm f p.1 := by
      rw [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply,
        ← AlgEquiv.algebraMap_centerMonoidAlgebraAlgEquivPi_apply e z p.1,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have hentry := congrFun (congrFun hmul p.2.1) p.2.2
    rw [Matrix.smul_apply, smul_eq_mul] at hentry
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal]
    exact hentry
  have hmat := toMatrix_mulLeft_cayleySumAlgElem hS (fun g ↦ Set.mem_toFinset)
  have hcp_blocks :
      ((mulCayley S).adjMatrix ℂ).charpoly =
        ∏ k : Fin n, (Polynomial.X - Polynomial.C (c k)) ^ (d k ^ 2) := by
    rw [← hmat, LinearMap.charpoly_toMatrix,
      ← E.charpoly_conj (LinearMap.mulLeft ℂ (cayleySumAlgElem S.toFinset)), hconj,
      Matrix.charpoly_mulVecLin, Matrix.charpoly_diagonal, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hirr : ∀ i, Representation.IsIrreducible (V i).ρ :=
    fun i ↦ FDRep.isIrreducible_of_simple (V i)
  choose f hf using fun i : ι ↦
    TauCeti.exists_nonempty_equiv_blockRepresentation e (V i).ρ
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    obtain ⟨φ⟩ := hf i
    obtain ⟨ψ⟩ := hf j
    have hψ : Nonempty ((TauCeti.blockRepresentation e (f i)).Equiv (V j).ρ) :=
      ⟨hij ▸ ψ.symm⟩
    obtain ⟨ξ⟩ := hψ
    let η := φ.trans ξ
    exact (hpair hne).elim
      (η.toLinearEquiv.toFDRepIso fun g x ↦ LinearMap.congr_fun (η.isIntertwining' g) x)
  have hcard_n : Fintype.card ι = Fintype.card (Fin n) := by
    have hn : n = Nat.card (ConjClasses G) := by
      simpa using e.card_eq_card_conjClasses_of_pi_matrix
    rw [Fintype.card_fin, hn, hcard]
  let σ : ι ≃ Fin n := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, hcard_n⟩)
  rw [hcp_blocks, ← σ.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  obtain ⟨φ⟩ := hf i
  have hchar : (V i).character = (TauCeti.blockRepresentation e (σ i)).character := by
    ext g
    exact congrFun (Representation.char_iso φ) g
  have hdim : Module.finrank ℂ (V i) = d (σ i) := by
    simpa [σ, Module.finrank_fin_fun] using φ.toLinearEquiv.finrank_eq
  dsimp only [c, z]
  rw [centerScalar_eq_normalCayleyCharEigenvalue e hS (σ i), ← hchar, hdim]

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (real characteristic polynomial)**: for a
finite group `G`, a normal Cayley connection set `S : Set G`, and any complete irredundant finite
family `V : ι → FDRep ℂ G` of simple `ℂ[G]`-modules, the monic real adjacency characteristic
polynomial of `SimpleGraph.mulCayley S` factors as
`∏ i : ι, (X - C (normalCayleyCharEigenvalue S (V i).character).re) ^ (Module.finrank ℂ (V i) ^ 2)`.
-/
theorem charpoly_adjMatrix_real_eq_prod (hS : IsNormalCayleySet S)
    {ι : Type*} [Fintype ι] (V : ι → FDRep ℂ G) [∀ i, Simple (V i)]
    (hpair : Pairwise fun i j ↦ IsEmpty (V i ≅ V j))
    (hcard : Fintype.card ι = Nat.card (ConjClasses G)) :
    ((mulCayley S).adjMatrix ℝ).charpoly =
      ∏ i : ι,
        (Polynomial.X - Polynomial.C (normalCayleyCharEigenvalue S (V i).character).re) ^
          (Module.finrank ℂ (V i) ^ 2) := by
  refine Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective ?_
  have hmap_adj :
      ((mulCayley S).adjMatrix ℝ).map (algebraMap ℝ ℂ) = (mulCayley S).adjMatrix ℂ := by
    ext u v
    simp only [Matrix.map_apply, adjMatrix_apply]
    split_ifs <;> simp
  rw [← Matrix.charpoly_map, hmap_adj, hS.charpoly_adjMatrix_complex_eq_prod V hpair hcard,
    Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  congr 3
  exact (hS.coe_re_normalCayleyCharEigenvalue_character (V i)).symm

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (spectrum multiset)**: for any complete
irredundant finite family `V : ι → FDRep ℂ G` of simple `ℂ[G]`-modules, the adjacency spectrum
`(mulCayley S).adjSpectrum` is the sum over `i : ι` of `Module.finrank ℂ (V i) ^ 2` copies of
`(normalCayleyCharEigenvalue S (V i).character).re`. -/
theorem adjSpectrum_eq_sum (hS : IsNormalCayleySet S)
    {ι : Type*} [Fintype ι] (V : ι → FDRep ℂ G) [∀ i, Simple (V i)]
    (hpair : Pairwise fun i j ↦ IsEmpty (V i ≅ V j))
    (hcard : Fintype.card ι = Nat.card (ConjClasses G)) :
    (mulCayley S).adjSpectrum =
      ∑ i : ι,
        Multiset.replicate (Module.finrank ℂ (V i) ^ 2)
          (normalCayleyCharEigenvalue S (V i).character).re := by
  rw [adjSpectrum_eq_roots_charpoly, hS.charpoly_adjMatrix_real_eq_prod V hpair hcard,
    roots_prod_X_sub_C_pow]

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (spectral membership)**: a real number `θ`
belongs to `(mulCayley S).adjSpectrum` if and only if
`θ = (normalCayleyCharEigenvalue S (V i).character).re` for some `i : ι` in a complete irredundant
simple family `V`. -/
theorem mem_adjSpectrum_iff_exists (hS : IsNormalCayleySet S)
    {ι : Type*} [Fintype ι] (V : ι → FDRep ℂ G) [∀ i, Simple (V i)]
    (hpair : Pairwise fun i j ↦ IsEmpty (V i ≅ V j))
    (hcard : Fintype.card ι = Nat.card (ConjClasses G)) (θ : ℝ) :
    θ ∈ (mulCayley S).adjSpectrum ↔
      ∃ i : ι, (normalCayleyCharEigenvalue S (V i).character).re = θ := by
  rw [hS.adjSpectrum_eq_sum V hpair hcard, Multiset.mem_sum]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, (Multiset.mem_replicate.mp hi).2.symm⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  have hpos : 0 < Module.finrank ℂ (V i) := (FDRep.isIrreducible_of_simple (V i)).finrank_pos
  exact ⟨i, Finset.mem_univ i, Multiset.mem_replicate.mpr ⟨pow_ne_zero 2 hpos.ne', hi.symm⟩⟩

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (eigenvalue multiplicity)**: for every
`θ : ℝ`, `(mulCayley S).adjSpectrum.count θ` equals the sum of `Module.finrank ℂ (V i) ^ 2`
over those simple constituents `V i` whose character eigenvalue ratio equals `θ`. -/
theorem count_adjSpectrum_eq_sum (hS : IsNormalCayleySet S)
    {ι : Type*} [Fintype ι] (V : ι → FDRep ℂ G) [∀ i, Simple (V i)]
    (hpair : Pairwise fun i j ↦ IsEmpty (V i ≅ V j))
    (hcard : Fintype.card ι = Nat.card (ConjClasses G)) (θ : ℝ) :
    (mulCayley S).adjSpectrum.count θ =
      ∑ i ∈ Finset.univ.filter
          (fun i : ι ↦ (normalCayleyCharEigenvalue S (V i).character).re = θ),
        Module.finrank ℂ (V i) ^ 2 := by
  rw [hS.adjSpectrum_eq_sum V hpair hcard, Multiset.count_sum', Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.count_replicate]

/-- Integrality criterion for `SimpleGraph.mulCayley S` from a complete irredundant simple family
`V : ι → FDRep ℂ G`: if every character ratio `normalCayleyCharEigenvalue S (V i).character` is an
integer cast in `ℂ`, then every adjacency eigenvalue of `SimpleGraph.mulCayley S` is an integer. -/
theorem exists_int_of_mem_adjSpectrum_of_complete_family (hS : IsNormalCayleySet S)
    {ι : Type*} [Fintype ι] (V : ι → FDRep ℂ G) [∀ i, Simple (V i)]
    (hpair : Pairwise fun i j ↦ IsEmpty (V i ≅ V j))
    (hcard : Fintype.card ι = Nat.card (ConjClasses G))
    (hint : ∀ i : ι, ∃ k : ℤ, normalCayleyCharEigenvalue S (V i).character = (k : ℂ))
    {θ : ℝ} (hθ : θ ∈ (mulCayley S).adjSpectrum) :
    ∃ k : ℤ, θ = (k : ℝ) := by
  obtain ⟨i, rfl⟩ := (hS.mem_adjSpectrum_iff_exists V hpair hcard θ).mp hθ
  obtain ⟨k, hk⟩ := hint i
  exact ⟨k, by rw [hk, Complex.intCast_re]⟩

end CompleteFamily

section IrreducibleCharacter

private noncomputable def canonicalIrreducibleFDRep {G : Type*} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) : FDRep ℂ G :=
  FDRep.of (TauCeti.irreducibleRepresentation ℂ (G := G) i)

private instance instSimpleCanonicalIrreducibleFDRep {G : Type*} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) :
    Simple (canonicalIrreducibleFDRep (G := G) i) :=
  simple_fdRep_of_isIrreducible _ inferInstance

private lemma character_canonicalIrreducibleFDRep {G : Type*} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) :
    (canonicalIrreducibleFDRep (G := G) i).character =
      TauCeti.irreducibleCharacter ℂ (G := G) i := by
  rw [canonicalIrreducibleFDRep, FDRep.character_of, TauCeti.character_irreducibleRepresentation]

private lemma finrank_canonicalIrreducibleFDRep {G : Type*} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) :
    Module.finrank ℂ (canonicalIrreducibleFDRep (G := G) i) =
      TauCeti.characterDegree ℂ (G := G) i := by
  change Module.finrank ℂ (Fin (TauCeti.characterDegree ℂ (G := G) i) → ℂ) = _
  exact Module.finrank_fin_fun ℂ

private lemma pairwise_isEmpty_iso_canonicalIrreducibleFDRep {G : Type*} [Group G] [Finite G] :
    Pairwise fun i j : Fin (Nat.card (ConjClasses G)) ↦
      IsEmpty (canonicalIrreducibleFDRep (G := G) i ≅ canonicalIrreducibleFDRep (G := G) j) :=
  fun _i _j hij ↦
    ⟨fun φ ↦ (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ (G := G) hij).elim
      (FDRep.isoToEquiv φ)⟩

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {S : Set G} [DecidablePred (· ∈ S)] [DecidableRel (mulCayley S).Adj]

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (complex characteristic polynomial via
`TauCeti.irreducibleCharacter`)**: the monic complex adjacency characteristic polynomial of
`SimpleGraph.mulCayley S` factors over the enumerated irreducible complex characters of `G` with
multiplicity `TauCeti.characterDegree ℂ i ^ 2`. -/
theorem charpoly_adjMatrix_complex_eq_prod_irreducibleCharacter (hS : IsNormalCayleySet S) :
    ((mulCayley S).adjMatrix ℂ).charpoly =
      ∏ i : Fin (Nat.card (ConjClasses G)),
        (Polynomial.X -
            Polynomial.C
              (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i))) ^
          (TauCeti.characterDegree ℂ (G := G) i ^ 2) := by
  simpa only [character_canonicalIrreducibleFDRep, finrank_canonicalIrreducibleFDRep] using
    hS.charpoly_adjMatrix_complex_eq_prod (canonicalIrreducibleFDRep (G := G))
      pairwise_isEmpty_iso_canonicalIrreducibleFDRep (Fintype.card_fin _)

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (real characteristic polynomial via
`TauCeti.irreducibleCharacter`)**: the monic real adjacency characteristic polynomial of
`SimpleGraph.mulCayley S` factors over the real character ratios of `TauCeti.irreducibleCharacter ℂ`
with multiplicity `TauCeti.characterDegree ℂ i ^ 2`. -/
theorem charpoly_adjMatrix_real_eq_prod_irreducibleCharacter (hS : IsNormalCayleySet S) :
    ((mulCayley S).adjMatrix ℝ).charpoly =
      ∏ i : Fin (Nat.card (ConjClasses G)),
        (Polynomial.X -
            Polynomial.C
              (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i)).re) ^
          (TauCeti.characterDegree ℂ (G := G) i ^ 2) := by
  simpa only [character_canonicalIrreducibleFDRep, finrank_canonicalIrreducibleFDRep] using
    hS.charpoly_adjMatrix_real_eq_prod (canonicalIrreducibleFDRep (G := G))
      pairwise_isEmpty_iso_canonicalIrreducibleFDRep (Fintype.card_fin _)

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (spectrum multiset via
`TauCeti.irreducibleCharacter`)**: `(mulCayley S).adjSpectrum` is the sum over
`i : Fin (Nat.card (ConjClasses G))` of `TauCeti.characterDegree ℂ i ^ 2` copies of
`(normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ i)).re`. -/
theorem adjSpectrum_eq_sum_irreducibleCharacter (hS : IsNormalCayleySet S) :
    (mulCayley S).adjSpectrum =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        Multiset.replicate (TauCeti.characterDegree ℂ (G := G) i ^ 2)
          (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i)).re := by
  simpa only [character_canonicalIrreducibleFDRep, finrank_canonicalIrreducibleFDRep] using
    hS.adjSpectrum_eq_sum (canonicalIrreducibleFDRep (G := G))
      pairwise_isEmpty_iso_canonicalIrreducibleFDRep (Fintype.card_fin _)

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (spectral membership via
`TauCeti.irreducibleCharacter`)**: `θ ∈ (mulCayley S).adjSpectrum` if and only if
`θ = (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ i)).re` for some
`i : Fin (Nat.card (ConjClasses G))`. -/
theorem mem_adjSpectrum_iff_exists_irreducibleCharacter (hS : IsNormalCayleySet S) (θ : ℝ) :
    θ ∈ (mulCayley S).adjSpectrum ↔
      ∃ i : Fin (Nat.card (ConjClasses G)),
        (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i)).re = θ := by
  simpa only [character_canonicalIrreducibleFDRep] using
    hS.mem_adjSpectrum_iff_exists (canonicalIrreducibleFDRep (G := G))
      pairwise_isEmpty_iso_canonicalIrreducibleFDRep (Fintype.card_fin _) θ

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (natural-number multiplicity via
`TauCeti.characterDegree`)**: for every `θ : ℝ`, `(mulCayley S).adjSpectrum.count θ` equals
`∑ j ∈ {j | λ_j = θ}, TauCeti.characterDegree ℂ j ^ 2`. -/
theorem count_adjSpectrum_eq_sum_characterDegree_sq (hS : IsNormalCayleySet S) (θ : ℝ) :
    (mulCayley S).adjSpectrum.count θ =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Nat.card (ConjClasses G)) ↦
            (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) j)).re = θ),
        TauCeti.characterDegree ℂ (G := G) j ^ 2 := by
  simpa only [character_canonicalIrreducibleFDRep, finrank_canonicalIrreducibleFDRep] using
    hS.count_adjSpectrum_eq_sum (canonicalIrreducibleFDRep (G := G))
      pairwise_isEmpty_iso_canonicalIrreducibleFDRep (Fintype.card_fin _) θ

/-- **Zieschang's Normal Cayley Graph Spectrum Theorem (complex-cast multiplicity via
`(χ_j 1) ^ 2`)**: casting `(mulCayley S).adjSpectrum.count θ` to `ℂ` yields
`∑ j ∈ {j | λ_j = θ}, (TauCeti.irreducibleCharacter ℂ j 1) ^ 2`. -/
theorem coe_count_adjSpectrum_eq_sum_irreducibleCharacter_one_sq (hS : IsNormalCayleySet S)
    (θ : ℝ) :
    (((mulCayley S).adjSpectrum.count θ : ℕ) : ℂ) =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (Nat.card (ConjClasses G)) ↦
            (normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) j)).re = θ),
        (TauCeti.irreducibleCharacter ℂ (G := G) j 1) ^ 2 := by
  rw [hS.count_adjSpectrum_eq_sum_characterDegree_sq θ, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.irreducibleCharacter_one, Nat.cast_pow]

/-- **Integrality criterion for normal Cayley graphs**: if every irreducible complex character of
`G` has integer `normalCayleyCharEigenvalue` on a normal Cayley connection set `S`, then every
adjacency eigenvalue of `SimpleGraph.mulCayley S` is an integer. -/
theorem exists_int_of_mem_adjSpectrum_of_forall_exists_int (hS : IsNormalCayleySet S)
    (hint : ∀ i : Fin (Nat.card (ConjClasses G)),
      ∃ k : ℤ,
        normalCayleyCharEigenvalue S (TauCeti.irreducibleCharacter ℂ (G := G) i) = (k : ℂ))
    {θ : ℝ} (hθ : θ ∈ (mulCayley S).adjSpectrum) :
    ∃ k : ℤ, θ = (k : ℝ) := by
  refine hS.exists_int_of_mem_adjSpectrum_of_complete_family (canonicalIrreducibleFDRep (G := G))
    pairwise_isEmpty_iso_canonicalIrreducibleFDRep (Fintype.card_fin _) (fun i ↦ ?_) hθ
  simpa only [character_canonicalIrreducibleFDRep] using hint i

end IrreducibleCharacter

end IsNormalCayleySet

end ZieschangSpectrum

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Module-local decidability of `Equiv.Perm.IsSwap` on finite types with decidable equality. -/
local instance instDecidablePredIsSwapNormalCayley {α : Type*} [Fintype α] [DecidableEq α] :
    DecidablePred (Equiv.Perm.IsSwap (α := α)) :=
  fun f ↦ decidable_of_iff (∃ x : α, ∃ y : α, x ≠ y ∧ f = Equiv.swap x y) Iff.rfl

/-- Concrete witness for `SimpleGraph.distinctEigenvalues` on the complete graph `K₃`
(`⊤ : SimpleGraph (Fin 3)`): its ordered distinct adjacency eigenvalues are `[2, -1]`. -/
theorem distinctEigenvalues_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).distinctEigenvalues = [2, -1] := by
  refine distinctEigenvalues_eq_of_pairwise_gt _ (by simp; norm_num) fun θ ↦ ?_
  have h0 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues ⟨0, Fintype.card_pos⟩ = 2 := by
    rw [← largestEigenvalue_def, largestEigenvalue_top]
    norm_num
  have h1 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues ⟨1, by decide⟩ = -1 :=
    adjEigenvalues_top_of_ne_zero (by decide)
  have h2 : (⊤ : SimpleGraph (Fin 3)).adjEigenvalues ⟨2, by decide⟩ = -1 :=
    adjEigenvalues_top_of_ne_zero (by decide)
  rw [adjSpectrum_def, Multiset.mem_map]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_val, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨⟨0, Fintype.card_pos⟩, h0⟩
    · exact ⟨⟨1, by decide⟩, h1⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; simpa using h0
    · right; simpa using h1
    · right; simpa using h2

/-- The set of transpositions `{σ : Equiv.Perm (Fin 3) | σ.IsSwap}` is a normal Cayley connection
set in the non-abelian symmetric group `Equiv.Perm (Fin 3)`. -/
theorem isNormalCayleySet_isSwap_fin_three :
    IsNormalCayleySet {σ : Equiv.Perm (Fin 3) | σ.IsSwap} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, hxy, h1⟩
    exact hxy.symm (by simpa [Equiv.swap_apply_left] using Equiv.congr_fun h1.symm x)
  · ext σ
    simp only [Set.mem_inv, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, y, hxy, h⟩ ↦ ⟨x, y, hxy, ?_⟩, fun ⟨x, y, hxy, h⟩ ↦ ⟨x, y, hxy, ?_⟩⟩
    · rw [← inv_inv σ, h, Equiv.swap_inv]
    · rw [h, Equiv.swap_inv]
  · rintro g σ ⟨x, y, hxy, rfl⟩
    refine ⟨g x, g y, g.injective.ne hxy, ?_⟩
    revert g x y
    decide

/-- The transposition Cayley graph of `Equiv.Perm (Fin 3)` is connected. -/
theorem connected_mulCayley_isSwap_fin_three :
    (mulCayley {σ : Equiv.Perm (Fin 3) | σ.IsSwap}).Connected :=
  (connected_mulCayley_iff_closure_eq_top _).mpr Equiv.Perm.closure_isSwap

private lemma toFinset_isSwap_fin_three :
    ({σ : Equiv.Perm (Fin 3) | σ.IsSwap} : Set (Equiv.Perm (Fin 3))).toFinset =
      {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
  ext σ
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    revert x y
    decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨0, 2, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩

private lemma card_toFinset_isSwap_fin_three :
    ({σ : Equiv.Perm (Fin 3) | σ.IsSwap} : Set (Equiv.Perm (Fin 3))).toFinset.card = 3 := by
  rw [toFinset_isSwap_fin_three]
  decide

/-- The transposition Cayley graph of `Equiv.Perm (Fin 3)` is `3`-regular. -/
theorem isRegularOfDegree_mulCayley_isSwap_fin_three :
    (mulCayley {σ : Equiv.Perm (Fin 3) | σ.IsSwap}).IsRegularOfDegree 3 := by
  rw [← card_toFinset_isSwap_fin_three]
  exact isNormalCayleySet_isSwap_fin_three.isRegularOfDegree_mulCayley

/-- The transposition Cayley graph of `Equiv.Perm (Fin 3)` is `2`-colorable via `Equiv.Perm.sign`.
-/
theorem colorable_two_mulCayley_isSwap_fin_three :
    (mulCayley {σ : Equiv.Perm (Fin 3) | σ.IsSwap}).Colorable 2 :=
  colorable_two_mulCayley_of_forall_mem_eq_neg_one Equiv.Perm.sign
    fun _ hs ↦ hs.sign_eq

private noncomputable def permThreeSignRep : Representation ℂ (Equiv.Perm (Fin 3)) ℂ where
  toFun σ := ((Equiv.Perm.sign σ : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' σ τ := by ext; simp [mul_comm]

private instance instIsIrreduciblePermThreeSignRep : permThreeSignRep.IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one permThreeSignRep (Module.finrank_self ℂ)

private noncomputable def permThreeIrrepFamily : Fin 3 → FDRep ℂ (Equiv.Perm (Fin 3))
  | 0 => FDRep.of (Representation.trivial ℂ (Equiv.Perm (Fin 3)) ℂ)
  | 1 => FDRep.of permThreeSignRep
  | 2 => FDRep.of (TauCeti.standardRepresentation ℂ (Fin 3))

private instance instSimplePermThreeIrrepFamily : ∀ i : Fin 3, Simple (permThreeIrrepFamily i)
  | 0 => simple_fdRep_of_isIrreducible _ inferInstance
  | 1 => simple_fdRep_of_isIrreducible _ inferInstance
  | 2 => simple_fdRep_of_isIrreducible _
      (TauCeti.isIrreducible_standardRepresentation_fin_three (by norm_num))

private lemma finrank_permThreeIrrepFamily :
    (Module.finrank ℂ (permThreeIrrepFamily 0) = 1) ∧
      (Module.finrank ℂ (permThreeIrrepFamily 1) = 1) ∧
      (Module.finrank ℂ (permThreeIrrepFamily 2) = 2) := by
  refine ⟨Module.finrank_self ℂ, Module.finrank_self ℂ, ?_⟩
  change Module.finrank ℂ
    (TauCeti.augmentationSubrepresentation ℂ (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule = 2
  rw [TauCeti.finrank_augmentationSubrepresentation, Fintype.card_fin]

private lemma char_ofMulAction_perm_fin_three_swap {x y : Fin 3} (hxy : x ≠ y) :
    (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3)) (Fin 3)).character (Equiv.swap x y) = 1 := by
  have hcard_fix : (Finset.univ.filter fun z : Fin 3 ↦ Equiv.swap x y z = z).card = 1 := by
    revert x y hxy
    decide
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis (Fin 3) ℂ), Matrix.trace]
  have hdiag : ∀ z : Fin 3,
      LinearMap.toMatrix (MonoidAlgebra.basis (Fin 3) ℂ) (MonoidAlgebra.basis (Fin 3) ℂ)
          (Representation.ofMulAction ℂ (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap x y)) z z =
        if Equiv.swap x y z = z then (1 : ℂ) else 0 := by
    intro z
    rw [LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
      MonoidAlgebra.basis_repr, Equiv.Perm.smul_def]
    exact (Finsupp.single_apply (a := Equiv.swap x y z) (a' := z)).trans (if_congr eq_comm rfl rfl)
  simp_rw [Matrix.diag_apply, hdiag]
  rw [Finset.sum_boole, hcard_fix, Nat.cast_one]

private lemma char_permThreeIrrepFamily_on_isSwap {σ : Equiv.Perm (Fin 3)} (hσ : σ.IsSwap) :
    (permThreeIrrepFamily 0).character σ = 1 ∧
      (permThreeIrrepFamily 1).character σ = -1 ∧
      (permThreeIrrepFamily 2).character σ = 0 := by
  refine ⟨FDRep.character_of_trivial σ, ?_, ?_⟩
  · change permThreeSignRep.character σ = -1
    rw [Representation.character, permThreeSignRep]
    simp [hσ.sign_eq]
  · obtain ⟨x, y, hxy, rfl⟩ := hσ
    change (TauCeti.standardRepresentation ℂ (Fin 3)).character (Equiv.swap x y) = 0
    rw [TauCeti.char_standardRepresentation, char_ofMulAction_perm_fin_three_swap hxy, sub_self]

private lemma normalCayleyCharEigenvalue_permThreeIrrepFamily :
    let S : Set (Equiv.Perm (Fin 3)) := {σ | σ.IsSwap}
    normalCayleyCharEigenvalue S (permThreeIrrepFamily 0).character = 3 ∧
      normalCayleyCharEigenvalue S (permThreeIrrepFamily 1).character = -3 ∧
      normalCayleyCharEigenvalue S (permThreeIrrepFamily 2).character = 0 := by
  intro S
  have hcard : S.toFinset.card = 3 := card_toFinset_isSwap_fin_three
  have hmem : ∀ σ ∈ S.toFinset, σ.IsSwap := fun σ hσ ↦ Set.mem_toFinset.mp hσ
  refine ⟨?_, ?_, ?_⟩
  · rw [normalCayleyCharEigenvalue_eq_sum_div, FDRep.char_one, finrank_permThreeIrrepFamily.1,
      Finset.sum_congr rfl fun σ hσ ↦ (char_permThreeIrrepFamily_on_isSwap (hmem σ hσ)).1,
      Finset.sum_const, hcard]
    norm_num
  · rw [normalCayleyCharEigenvalue_eq_sum_div, FDRep.char_one, finrank_permThreeIrrepFamily.2.1,
      Finset.sum_congr rfl fun σ hσ ↦ (char_permThreeIrrepFamily_on_isSwap (hmem σ hσ)).2.1,
      Finset.sum_const, hcard]
    norm_num
  · rw [normalCayleyCharEigenvalue_eq_sum_div, FDRep.char_one, finrank_permThreeIrrepFamily.2.2,
      Finset.sum_congr rfl fun σ hσ ↦ (char_permThreeIrrepFamily_on_isSwap (hmem σ hσ)).2.2,
      Finset.sum_const]
    norm_num

private lemma pairwise_isEmpty_iso_permThreeIrrepFamily :
    Pairwise fun i j : Fin 3 ↦ IsEmpty (permThreeIrrepFamily i ≅ permThreeIrrepFamily j) := by
  intro i j hij
  refine ⟨fun φ ↦ ?_⟩
  have hchar := FDRep.char_iso φ
  have h1 := congrFun hchar 1
  have hs := congrFun hchar (Equiv.swap 0 1)
  rw [FDRep.char_one, FDRep.char_one] at h1
  have hsw : (Equiv.swap (0 : Fin 3) 1).IsSwap := ⟨0, 1, by decide, rfl⟩
  obtain ⟨hc0, hc1, hc2⟩ := char_permThreeIrrepFamily_on_isSwap hsw
  obtain ⟨hf0, hf1, hf2⟩ := finrank_permThreeIrrepFamily
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij h1 hs
  · exact hij rfl
  · rw [hc0, hc1] at hs; norm_num at hs
  · rw [hf0, hf2] at h1; norm_num at h1
  · rw [hc1, hc0] at hs; norm_num at hs
  · exact hij rfl
  · rw [hf1, hf2] at h1; norm_num at h1
  · rw [hf2, hf0] at h1; norm_num at h1
  · rw [hf2, hf1] at h1; norm_num at h1
  · exact hij rfl

private lemma card_conjClasses_perm_fin_three :
    Fintype.card (Fin 3) = Nat.card (ConjClasses (Equiv.Perm (Fin 3))) := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin 3)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have _ : ∀ i : Fin 3, Representation.IsIrreducible (permThreeIrrepFamily i).ρ :=
    fun i ↦ FDRep.isIrreducible_of_simple (permThreeIrrepFamily i)
  have hle : 3 ≤ Nat.card (ConjClasses (Equiv.Perm (Fin 3))) := by
    have hli := TauCeti.ClassFunction.linearIndependent_ofCharacter
      (fun i : Fin 3 ↦ (permThreeIrrepFamily i).ρ)
      (fun i j hij ↦ ⟨fun ψ ↦ (pairwise_isEmpty_iso_permThreeIrrepFamily hij).elim
        (ψ.toLinearEquiv.toFDRepIso fun g x ↦ LinearMap.congr_fun (ψ.isIntertwining' g) x)⟩)
    have hfin := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, TauCeti.ClassFunction.finrank_eq_card_conjClasses] at hfin
  have hge : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) ≤ 3 := by
    let reps : Fin 3 → ConjClasses (Equiv.Perm (Fin 3))
      | 0 => ConjClasses.mk 1
      | 1 => ConjClasses.mk (Equiv.swap 0 1)
      | 2 => ConjClasses.mk (Equiv.swap 0 1 * Equiv.swap 1 2)
    have hsurj : Function.Surjective reps := by
      intro c
      obtain ⟨σ, rfl⟩ := c.exists_rep
      have hconj : IsConj (1 : Equiv.Perm (Fin 3)) σ ∨
          IsConj (Equiv.swap 0 1) σ ∨
          IsConj (Equiv.swap 0 1 * Equiv.swap 1 2) σ := by
        revert σ
        decide
      rcases hconj with h | h | h
      · exact ⟨0, ConjClasses.mk_eq_mk_iff_isConj.mpr h⟩
      · exact ⟨1, ConjClasses.mk_eq_mk_iff_isConj.mpr h⟩
      · exact ⟨2, ConjClasses.mk_eq_mk_iff_isConj.mpr h⟩
    simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective reps hsurj
  rw [Fintype.card_fin]
  omega

private lemma adjSpectrum_mulCayley_isSwap_fin_three :
    (mulCayley {σ : Equiv.Perm (Fin 3) | σ.IsSwap}).adjSpectrum =
      Multiset.replicate 1 (3 : ℝ) + Multiset.replicate 1 (-3 : ℝ) +
        Multiset.replicate 4 (0 : ℝ) := by
  rw [isNormalCayleySet_isSwap_fin_three.adjSpectrum_eq_sum permThreeIrrepFamily
    pairwise_isEmpty_iso_permThreeIrrepFamily card_conjClasses_perm_fin_three,
    Fin.sum_univ_three]
  obtain ⟨hf0, hf1, hf2⟩ := finrank_permThreeIrrepFamily
  obtain ⟨hev0, hev1, hev2⟩ := normalCayleyCharEigenvalue_permThreeIrrepFamily
  rw [hf0, hf1, hf2, hev0, hev1, hev2]
  norm_num

/-- `3` is a simple eigenvalue of the transposition Cayley graph of `Equiv.Perm (Fin 3)`. -/
theorem count_adjSpectrum_mulCayley_isSwap_fin_three_three :
    (mulCayley {σ : Equiv.Perm (Fin 3) | σ.IsSwap}).adjSpectrum.count 3 = 1 := by
  rw [adjSpectrum_mulCayley_isSwap_fin_three]
  simp
  norm_num

/-- `0` has multiplicity `4 = 2 ^ 2` in the transposition Cayley graph of `Equiv.Perm (Fin 3)`,
witnessing the `d_i ^ 2` multiplicity contribution of the `2`-dimensional standard representation.
-/
theorem count_adjSpectrum_mulCayley_isSwap_fin_three_zero :
    (mulCayley {σ : Equiv.Perm (Fin 3) | σ.IsSwap}).adjSpectrum.count 0 = 4 := by
  rw [adjSpectrum_mulCayley_isSwap_fin_three]
  simp

/-- `-3` is a simple eigenvalue of the transposition Cayley graph of `Equiv.Perm (Fin 3)`. -/
theorem count_adjSpectrum_mulCayley_isSwap_fin_three_neg_three :
    (mulCayley {σ : Equiv.Perm (Fin 3) | σ.IsSwap}).adjSpectrum.count (-3) = 1 := by
  rw [adjSpectrum_mulCayley_isSwap_fin_three]
  simp
  norm_num

/-- Every adjacency eigenvalue of the transposition Cayley graph of `Equiv.Perm (Fin 3)` is an
integer. -/
theorem exists_int_of_mem_adjSpectrum_mulCayley_isSwap_fin_three {θ : ℝ}
    (hθ : θ ∈ (mulCayley {σ : Equiv.Perm (Fin 3) | σ.IsSwap}).adjSpectrum) :
    ∃ k : ℤ, θ = (k : ℝ) := by
  refine isNormalCayleySet_isSwap_fin_three.exists_int_of_mem_adjSpectrum_of_complete_family
    permThreeIrrepFamily pairwise_isEmpty_iso_permThreeIrrepFamily
    card_conjClasses_perm_fin_three (fun i ↦ ?_) hθ
  obtain ⟨hev0, hev1, hev2⟩ := normalCayleyCharEigenvalue_permThreeIrrepFamily
  fin_cases i
  · exact ⟨3, by simpa using hev0⟩
  · exact ⟨-3, by simpa using hev1⟩
  · exact ⟨0, by simpa using hev2⟩

/-- The transposition Cayley graph of `Equiv.Perm (Fin 3)` has ordered distinct adjacency
eigenvalues `[3, 0, -3]`. -/
theorem distinctEigenvalues_mulCayley_isSwap_fin_three :
    (mulCayley {σ : Equiv.Perm (Fin 3) | σ.IsSwap}).distinctEigenvalues = [3, 0, -3] := by
  refine distinctEigenvalues_eq_of_pairwise_gt _ (by simp) fun θ ↦ ?_
  rw [adjSpectrum_mulCayley_isSwap_fin_three]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Multiset.mem_add, Multiset.mem_replicate,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, one_ne_zero, true_and]
  rw [← or_assoc, or_right_comm]

end Witnesses

end SimpleGraph
