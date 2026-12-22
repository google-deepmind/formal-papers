module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.Janson
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Subgraph Containment Threshold in the Binomial Random Graph

This module formalizes Janson's exponential upper bound on the non-containment probability of a
fixed finite pattern graph `F : SimpleGraph U` in the binomial random graph
`binomialRandomMeasure V p` and Mathlib's `G(V, p)` (Janson–Łuczak–Ruciński, *Random Graphs*,
Theorem 3.9):

1. **Minimum subgraph expectation**: `SimpleGraph.minSubgraphExpectation F n p`, defined as the
   minimum of `n ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard` over all nonempty-edge subgraphs
   `H : F.Subgraph` (and `0` when `F` has no edges), together with its definitional,
   nonnegativity, emptiness, upper-bound, and minimizer-attainment API.
2. **Exponential non-containment bound**: for every pattern graph `F` with at least one edge,
   there exists a constant `c > 0` depending only on `F` such that for every finite host vertex
   type `V` with `Fintype.card U ≤ Fintype.card V` and every `p : unitInterval`,
   `(binomialRandomMeasure V p).real {G : SimpleGraph V | ¬ F ⊑ G}` (and
   `(G(V, p)).real {G | ¬ F ⊑ G}`) is at most
   `Real.exp (-c * minSubgraphExpectation F (Fintype.card V) p)`.
3. **Nontrivial and sharpness witnesses**: concrete computations for `K₂` on `Fin 4` and `K₃` on
   `Fin 8` (demonstrating strict separation between `minSubgraphExpectation` and the full-graph
   expectation), plus sharpness witnesses showing necessity of `Fintype.card U ≤ Fintype.card V`
   and behaviour when `F` is edgeless.

## Main declarations

- `SimpleGraph.minSubgraphExpectation`, `SimpleGraph.minSubgraphExpectation_def`,
  `SimpleGraph.minSubgraphExpectation_nonneg`,
  `SimpleGraph.minSubgraphExpectation_eq_zero_of_not_nonempty`,
  `SimpleGraph.minSubgraphExpectation_le_of_subgraph`,
  `SimpleGraph.exists_subgraph_eq_minSubgraphExpectation`: minimum expected subgraph count
  $\Phi_F(n, p)$ and its API.
- `SimpleGraph.binomialRandomMeasure_real_not_isContained_le_exp_min`,
  `SimpleGraph.binomialRandom_real_not_isContained_le_exp_min`: exponential upper bound on the
  probability of avoiding a copy of `F`.
- `SimpleGraph.exists_nontrivial_subgraphContainment_witness`: nontrivial `K₂`/`K₃` evaluations
  and hypothesis-sharpness witnesses.

## References

* Xiaoyu He, Jiaxi Nie, *Generalized Erdős-Rogers problems for hypergraphs*, arXiv:2504.03138
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Minimum subgraph expectation -/

section MinSubgraphExpectation

/-- The minimum expected number of copies
$\Phi_F(n, p) = \min_{H \subseteq F,\, E(H) \ne \emptyset} n^{|V(H)|} p^{|E(H)|}$ over subgraphs
`H : F.Subgraph` with at least one edge, taking the value `0` when `F` is edgeless
(`sInf ∅ = 0`). -/
noncomputable def minSubgraphExpectation {U : Type*} [Fintype U] (F : SimpleGraph U)
    (n : ℕ) (p : unitInterval) : ℝ := by
  classical
  let S : Finset F.Subgraph := Finset.univ.filter fun H : F.Subgraph ↦ H.edgeSet.Nonempty
  exact sInf ((fun H : F.Subgraph ↦ (n : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
    (S : Set F.Subgraph))

/-- Definitional unfolding of `SimpleGraph.minSubgraphExpectation`. -/
theorem minSubgraphExpectation_def {U : Type*} [Fintype U] (F : SimpleGraph U)
    (n : ℕ) (p : unitInterval) :
    minSubgraphExpectation F n p =
      sInf ((fun H : F.Subgraph ↦ (n : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
        {H : F.Subgraph | H.edgeSet.Nonempty}) := by
  classical
  rw [minSubgraphExpectation]
  refine congrArg sInf (congrArg (_ '' ·) ?_)
  ext H
  simp

private lemma minSubgraphExpectation_set_nonneg {U : Type*} (F : SimpleGraph U)
    (n : ℕ) (p : unitInterval) :
    ∀ x ∈ (fun H : F.Subgraph ↦ (n : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
      {H : F.Subgraph | H.edgeSet.Nonempty}, 0 ≤ x := by
  rintro x ⟨H, -, rfl⟩
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg p.property.1 _)

/-- `minSubgraphExpectation F n p` is always nonnegative. -/
theorem minSubgraphExpectation_nonneg {U : Type*} [Fintype U] (F : SimpleGraph U)
    (n : ℕ) (p : unitInterval) :
    0 ≤ minSubgraphExpectation F n p := by
  rw [minSubgraphExpectation_def]
  exact Real.sInf_nonneg (minSubgraphExpectation_set_nonneg F n p)

/-- When `F` has no edges, `minSubgraphExpectation F n p = 0`. -/
theorem minSubgraphExpectation_eq_zero_of_not_nonempty {U : Type*} [Fintype U]
    (F : SimpleGraph U) (n : ℕ) (p : unitInterval) (hF : ¬ F.edgeSet.Nonempty) :
    minSubgraphExpectation F n p = 0 := by
  have hempty : {H : F.Subgraph | H.edgeSet.Nonempty} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hH
    exact hF (hH.mono H.edgeSet_subset)
  rw [minSubgraphExpectation_def, hempty, Set.image_empty, Real.sInf_empty]

/-- Every subgraph `H : F.Subgraph` with nonempty edge set gives an upper bound on
`minSubgraphExpectation F n p`. -/
theorem minSubgraphExpectation_le_of_subgraph {U : Type*} [Fintype U]
    (F : SimpleGraph U) (n : ℕ) (p : unitInterval) {H : F.Subgraph}
    (hH : H.edgeSet.Nonempty) :
    minSubgraphExpectation F n p ≤ (n : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard := by
  rw [minSubgraphExpectation_def]
  exact csInf_le ⟨0, minSubgraphExpectation_set_nonneg F n p⟩ ⟨H, hH, rfl⟩

/-- When `F` has at least one edge, `minSubgraphExpectation F n p` is attained by some subgraph
`H : F.Subgraph` with `H.edgeSet.Nonempty`. -/
theorem exists_subgraph_eq_minSubgraphExpectation {U : Type*} [Fintype U]
    (F : SimpleGraph U) (n : ℕ) (p : unitInterval) (hF : F.edgeSet.Nonempty) :
    ∃ H : F.Subgraph, H.edgeSet.Nonempty ∧
      minSubgraphExpectation F n p = (n : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard := by
  let S : Set ℝ :=
    (fun H : F.Subgraph ↦ (n : ℝ) ^ H.verts.ncard * (p : ℝ) ^ H.edgeSet.ncard) ''
      {H : F.Subgraph | H.edgeSet.Nonempty}
  have hfin : S.Finite := (Set.toFinite {H : F.Subgraph | H.edgeSet.Nonempty}).image _
  have hne : S.Nonempty := by
    refine ⟨(n : ℝ) ^ (⊤ : F.Subgraph).verts.ncard * (p : ℝ) ^ (⊤ : F.Subgraph).edgeSet.ncard,
      ⊤, ?_, rfl⟩
    simpa using hF
  have hne_fin : hfin.toFinset.Nonempty := Set.Finite.toFinset_nonempty hfin |>.mpr hne
  have hsInf : sInf S = hfin.toFinset.min' hne_fin := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, minSubgraphExpectation_set_nonneg F n p⟩
        (hfin.mem_toFinset.mp (Finset.min'_mem _ hne_fin))
    · exact le_csInf hne fun x hx ↦ Finset.min'_le _ _ (hfin.mem_toFinset.mpr hx)
  have hmem : sInf S ∈ S := by
    rw [hsInf]
    exact hfin.mem_toFinset.mp (Finset.min'_mem _ hne_fin)
  rcases hmem with ⟨H, hH, hEq⟩
  exact ⟨H, hH, by rw [minSubgraphExpectation_def]; exact hEq.symm⟩

private lemma minSubgraphExpectation_eq_zero_of_p_eq_zero {U : Type*} [Fintype U]
    (F : SimpleGraph U) (n : ℕ) {p : unitInterval} (hp : (p : ℝ) = 0)
    (hF : F.edgeSet.Nonempty) :
    minSubgraphExpectation F n p = 0 := by
  have htop : (⊤ : F.Subgraph).edgeSet.Nonempty := by simpa using hF
  have hle := minSubgraphExpectation_le_of_subgraph F n p htop
  have hpos : 0 < (⊤ : F.Subgraph).edgeSet.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr htop
  rw [hp, zero_pow hpos.ne', mul_zero] at hle
  exact le_antisymm hle (minSubgraphExpectation_nonneg F n p)

private lemma minSubgraphExpectation_pos {U : Type*} [Fintype U]
    (F : SimpleGraph U) {n : ℕ} (hn : 0 < n) {p : unitInterval} (hp : 0 < (p : ℝ))
    (hF : F.edgeSet.Nonempty) :
    0 < minSubgraphExpectation F n p := by
  obtain ⟨H, -, hEq⟩ := exists_subgraph_eq_minSubgraphExpectation F n p hF
  rw [hEq]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact mul_pos (pow_pos hnR _) (pow_pos hp _)

end MinSubgraphExpectation

/-! ### 2. Janson exponential upper bound for subgraph avoidance -/

section SubgraphContainmentBound

private lemma card_ge_two_of_edgeSet_nonempty {U : Type*} [Fintype U]
    {F : SimpleGraph U} (hF : F.edgeSet.Nonempty) : 2 ≤ Fintype.card U := by
  classical
  obtain ⟨e, he⟩ := hF
  induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeSet] at he
  have hne : a ≠ b := he.ne
  have hsub : ({a, b} : Finset U) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : #({a, b} : Finset U) = 2 := Finset.card_pair hne
  exact hcard ▸ Finset.card_le_card hsub

private lemma descFactorial_lower_bound {u n : ℕ} (hun : u ≤ n) :
    (n : ℝ) ^ u ≤ (u : ℝ) ^ u * (n.descFactorial u : ℝ) := by
  have hnat : n ^ u ≤ u ^ u * n.descFactorial u := by
    have h1 : n ^ u = ∏ _ ∈ Finset.range u, n := by simp
    have h2 : u ^ u * n.descFactorial u = ∏ k ∈ Finset.range u, u * (n - k) := by
      rw [Nat.descFactorial_eq_prod_range, Finset.prod_mul_distrib]
      simp [Finset.prod_const]
    rw [h1, h2]
    refine Finset.prod_le_prod fun k hk ↦ ?_
    have hku : k < u := Finset.mem_range.mp hk
    have h1u : 1 ≤ u := by omega
    have hku1 : k ≤ u - 1 := by omega
    have h1nk : 1 ≤ n - k := by omega
    have hmul : k ≤ (u - 1) * (n - k) := by
      simpa using Nat.mul_le_mul hku1 h1nk
    calc
      n ≤ (n - k) + k := by omega
      _ ≤ (n - k) + (u - 1) * (n - k) := Nat.add_le_add_left hmul _
      _ = (1 + (u - 1)) * (n - k) := by ring
      _ = u * (n - k) := by rw [Nat.add_comm 1 (u - 1), Nat.sub_add_cancel h1u]
  exact_mod_cast hnat

private lemma map_edgeFinset_subset_compl_diagSet {U V : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] [DecidableEq V] (ι : U ↪ V) :
    ((F.edgeFinset.image (Sym2.map ι) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_image, mem_edgeFinset] at hx
  rcases hx with ⟨e, he, rfl⟩
  induction e using Sym2.ind with | _ a b =>
  rw [mem_edgeSet] at he
  simp [Sym2.mem_diagSet, ι.injective.ne he.ne]

private lemma card_image_edgeFinset {U V : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] [DecidableEq V] (ι : U ↪ V) :
    #(F.edgeFinset.image (Sym2.map ι)) = F.edgeSet.ncard := by
  rw [Finset.card_image_of_injective _ (Sym2.map.injective ι.injective),
    ← Set.ncard_coe_finset, coe_edgeFinset]

private lemma le_comap_fromEdgeSet_iff {U V : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] [DecidableEq V] (ι : U ↪ V) (S : Set (Sym2 V)) :
    F ≤ (fromEdgeSet S).comap ι ↔
      ((F.edgeFinset.image (Sym2.map ι) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ S := by
  constructor
  · intro h x hx
    simp only [Finset.mem_coe, Finset.mem_image, mem_edgeFinset] at hx
    rcases hx with ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at he
    have hadj := h he
    simp only [comap_adj, fromEdgeSet_adj] at hadj
    exact hadj.1
  · intro h u v huv
    simp only [comap_adj, fromEdgeSet_adj]
    refine ⟨h ?_, ι.injective.ne huv.ne⟩
    simp only [Finset.mem_coe, Finset.mem_image, mem_edgeFinset]
    exact ⟨s(u, v), huv, rfl⟩

private lemma preimage_not_isContained_eq_biInter {U V : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] [Fintype V] [DecidableEq V] :
    fromEdgeSet ⁻¹' {G : SimpleGraph V | ¬ F ⊑ G} =
      ⋂ ι ∈ (Finset.univ : Finset (U ↪ V)),
        {S : Set (Sym2 V) |
          ((F.edgeFinset.image (Sym2.map ι) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ S}ᶜ := by
  ext S
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ,
    true_implies, Set.mem_compl_iff, isContained_iff_exists_le_comap, not_exists]
  exact forall_congr' fun ι ↦ not_congr (le_comap_fromEdgeSet_iff ι S)

private def subgraphOfEdgeFinset {U : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] [DecidableEq U] {E' : Finset (Sym2 U)}
    (hE' : E' ⊆ F.edgeFinset) : F.Subgraph where
  verts := ((E'.biUnion Sym2.toFinset : Finset U) : Set U)
  Adj u v := s(u, v) ∈ E'
  adj_sub h := by
    have := hE' h
    simpa [mem_edgeFinset] using this
  edge_vert {u v} h := by
    simp only [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨s(u, v), h, by simp⟩
  symm := ⟨fun u v h ↦ by simpa [Sym2.eq_swap] using h⟩

private lemma edgeSet_subgraphOfEdgeFinset {U : Type*} [Fintype U] {F : SimpleGraph U}
    [DecidableRel F.Adj] [DecidableEq U] {E' : Finset (Sym2 U)}
    (hE' : E' ⊆ F.edgeFinset) :
    (subgraphOfEdgeFinset hE').edgeSet = (E' : Set (Sym2 U)) := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp [subgraphOfEdgeFinset]

private lemma card_filter_shared_edges_le {U V : Type*} [Fintype U] [DecidableEq U]
    {F : SimpleGraph U} [DecidableRel F.Adj] [Fintype V] [DecidableEq V]
    (hF : F.edgeSet.Nonempty) (ι₁ : U ↪ V) {E' : Finset (Sym2 U)} :
    #((Finset.univ : Finset (U ↪ V)).filter fun ι₂ : U ↪ V ↦
        ∀ e ∈ E', Sym2.map ι₁ e ∈ F.edgeFinset.image (Sym2.map ι₂)) ≤
      (Fintype.card U) ^ (Fintype.card U) *
        (Fintype.card V) ^ (Fintype.card U - #(E'.biUnion Sym2.toFinset)) := by
  classical
  let V₀ : Finset U := E'.biUnion Sym2.toFinset
  let T : Finset (U ↪ V) := (Finset.univ : Finset (U ↪ V)).filter fun ι₂ : U ↪ V ↦
    ∀ e ∈ E', Sym2.map ι₁ e ∈ F.edgeFinset.image (Sym2.map ι₂)
  let Tφ : (V₀ ↪ U) → Finset (U ↪ V) := fun φ ↦ T.filter fun ι₂ ↦ ∀ u : V₀, ι₂ (φ u) = ι₁ u.val
  have hsub : T ⊆ (Finset.univ : Finset (V₀ ↪ U)).biUnion Tφ := by
    intro ι₂ hι₂
    have hex : ∀ u : V₀, ∃ w : U, ι₂ w = ι₁ u.val := by
      intro u
      obtain ⟨e, heE', hue⟩ := Finset.mem_biUnion.mp u.property
      have hmem := (Finset.mem_filter.mp hι₂).2 e heE'
      obtain ⟨e₂, _, he₂⟩ := Finset.mem_image.mp hmem
      have h1 : ι₁ u.val ∈ Sym2.map ι₁ e := Sym2.mem_map.mpr ⟨u.val, Sym2.mem_toFinset.mp hue, rfl⟩
      rw [← he₂] at h1
      obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp h1
      exact ⟨w, hw⟩
    let φ₀ : V₀ → U := fun u ↦ Classical.choose (hex u)
    have hφ₀_eq : ∀ u : V₀, ι₂ (φ₀ u) = ι₁ u.val := fun u ↦ Classical.choose_spec (hex u)
    have hφ₀_inj : Function.Injective φ₀ := fun u₁ u₂ h ↦ Subtype.ext <| by
      apply ι₁.injective
      rw [← hφ₀_eq u₁, ← hφ₀_eq u₂, h]
    let φ : V₀ ↪ U := ⟨φ₀, hφ₀_inj⟩
    exact Finset.mem_biUnion.mpr ⟨φ, Finset.mem_univ φ, Finset.mem_filter.mpr ⟨hι₂, hφ₀_eq⟩⟩
  have hfiber : ∀ φ : V₀ ↪ U, #(Tφ φ) ≤ (Fintype.card V) ^ (Fintype.card U - #V₀) := by
    intro φ
    let res : Tφ φ → ({w : U // w ∉ Set.range φ} → V) := fun ι₂ w ↦ ι₂.val w.val
    have hres_inj : Function.Injective res := by
      intro a b hab
      apply Subtype.ext
      ext w
      by_cases hw : w ∈ Set.range φ
      · obtain ⟨u, rfl⟩ := hw
        have ha := (Finset.mem_filter.mp a.property).2 u
        have hb := (Finset.mem_filter.mp b.property).2 u
        exact ha.trans hb.symm
      · exact congrFun hab ⟨w, hw⟩
    have hcard_le := Fintype.card_le_of_injective res hres_inj
    rw [Fintype.card_coe] at hcard_le
    refine hcard_le.trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_subtype_compl, Set.card_range_of_injective φ.injective,
      Fintype.card_coe]
  have hT_le : #T ≤ ∑ φ : V₀ ↪ U, #(Tφ φ) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_le : ∑ φ : V₀ ↪ U, #(Tφ φ) ≤
      Fintype.card (V₀ ↪ U) * (Fintype.card V) ^ (Fintype.card U - #V₀) := by
    calc
      ∑ φ : V₀ ↪ U, #(Tφ φ) ≤ ∑ _ : V₀ ↪ U, (Fintype.card V) ^ (Fintype.card U - #V₀) :=
        Finset.sum_le_sum fun φ _ ↦ hfiber φ
      _ = Fintype.card (V₀ ↪ U) * (Fintype.card V) ^ (Fintype.card U - #V₀) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hφ_le : Fintype.card (V₀ ↪ U) ≤ (Fintype.card U) ^ (Fintype.card U) := by
    have h1 : Fintype.card (V₀ ↪ U) ≤ Fintype.card (V₀ → U) :=
      Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
    rw [Fintype.card_fun, Fintype.card_coe] at h1
    have hpos : 0 < Fintype.card U := by
      have h2 := card_ge_two_of_edgeSet_nonempty hF
      omega
    exact h1.trans (Nat.pow_le_pow_right hpos (Finset.card_le_univ V₀))
  exact hT_le.trans (hsum_le.trans (Nat.mul_le_mul_right _ hφ_le))

private lemma jansonDelta_mul_min_le {U V : Type*} [Fintype U]
    {F : SimpleGraph U} [DecidableRel F.Adj] [Fintype V] [DecidableEq V]
    (hF : F.edgeSet.Nonempty) (p : unitInterval) :
    let B : (U ↪ V) → Finset (Sym2 V) := fun ι ↦ F.edgeFinset.image (Sym2.map ι)
    jansonDelta (Sym2.diagSetᶜ : Set (Sym2 V)) p Finset.univ B *
        minSubgraphExpectation F (Fintype.card V) p ≤
      (2 : ℝ) ^ F.edgeSet.ncard * (Fintype.card U : ℝ) ^ Fintype.card U *
        ((Fintype.card V : ℝ) ^ Fintype.card U * (p : ℝ) ^ F.edgeSet.ncard) ^ 2 := by
  classical
  let B : (U ↪ V) → Finset (Sym2 V) := fun ι ↦ F.edgeFinset.image (Sym2.map ι)
  let s : Finset (U ↪ V) := Finset.univ
  have hBu : ∀ ι ∈ s, (B ι : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun ι _ ↦
    map_edgeFinset_subset_compl_diagSet ι
  let u := Fintype.card U
  let n := Fintype.card V
  let m := F.edgeSet.ncard
  let Φ := minSubgraphExpectation F n p
  let M : ℝ := (n : ℝ) ^ u * (p : ℝ) ^ m
  have hp_nn : 0 ≤ (p : ℝ) := p.property.1
  have hΦ_nn : 0 ≤ Φ := minSubgraphExpectation_nonneg F n p
  have hm_eq : m = #F.edgeFinset := by
    dsimp [m]; rw [← coe_edgeFinset, Set.ncard_coe_finset]
  let shared : (U ↪ V) → (U ↪ V) → Finset (Sym2 U) :=
    fun ι₁ ι₂ ↦ F.edgeFinset.filter fun e ↦ Sym2.map ι₁ e ∈ B ι₂
  have hshared_card : ∀ ι₁ ι₂ : U ↪ V, #(B ι₁ ∩ B ι₂) = #(shared ι₁ ι₂) := fun ι₁ ι₂ ↦ by
    have heq : B ι₁ ∩ B ι₂ = (shared ι₁ ι₂).image (Sym2.map ι₁) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, B, shared]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hx2⟩
        exact ⟨e, ⟨he, hx2⟩, rfl⟩
      · rintro ⟨e, ⟨he, hx2⟩, rfl⟩
        exact ⟨⟨e, he, rfl⟩, hx2⟩
    rw [heq, Finset.card_image_of_injective _ (Sym2.map.injective ι₁.injective)]
  have hunion_card : ∀ ι₁ ι₂ : U ↪ V, #(B ι₁ ∪ B ι₂) = 2 * m - #(shared ι₁ ι₂) := fun ι₁ ι₂ ↦ by
    have hadd := Finset.card_union_add_card_inter (B ι₁) (B ι₂)
    rw [card_image_edgeFinset, card_image_edgeFinset, hshared_card] at hadd
    omega
  let A : Finset ((U ↪ V) × (U ↪ V)) :=
    (s ×ˢ s).filter fun x ↦ x.2 ≠ x.1 ∧ ¬ Disjoint (B x.1) (B x.2)
  let P : Finset (Finset (Sym2 U)) := F.edgeFinset.powerset.filter Finset.Nonempty
  have hmaps : ∀ x ∈ A, shared x.1 x.2 ∈ P := by
    intro x hx
    have hxnd : ¬ Disjoint (B x.1) (B x.2) := (Finset.mem_filter.mp hx).2.2
    obtain ⟨y, hy1, hy2⟩ := Finset.not_disjoint_iff.mp hxnd
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hy1
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨heF, hy2⟩⟩
  have hΔ_eq : jansonDelta (Sym2.diagSetᶜ : Set (Sym2 V)) p s B =
      ∑ x ∈ A, (p : ℝ) ^ (2 * m - #(shared x.1 x.2)) := by
    rw [jansonDelta_eq_sum_pow p hBu, ← Finset.sum_product']
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hc
    · rw [hunion_card]
    · rfl
  have hfib : jansonDelta (Sym2.diagSetᶜ : Set (Sym2 V)) p s B =
      ∑ E' ∈ P, ∑ _ ∈ A.filter (fun x ↦ shared x.1 x.2 = E'), (p : ℝ) ^ (2 * m - #E') := by
    rw [hΔ_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun E' _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  have hterm : ∀ E' ∈ P,
      (∑ _ ∈ A.filter (fun x ↦ shared x.1 x.2 = E'), (p : ℝ) ^ (2 * m - #E')) * Φ ≤
        (u : ℝ) ^ u * M ^ 2 := by
    intro E' hE'P
    have hE'sub : E' ⊆ F.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hE'P).1
    have hE'ne : E'.Nonempty := (Finset.mem_filter.mp hE'P).2
    let V₀ : Finset U := E'.biUnion Sym2.toFinset
    let S : Finset ((U ↪ V) × (U ↪ V)) :=
      (s ×ˢ s).filter fun x ↦ ∀ e ∈ E', Sym2.map x.1 e ∈ B x.2
    have hsubS : A.filter (fun x ↦ shared x.1 x.2 = E') ⊆ S := by
      intro x hx
      have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
      have hxeq : shared x.1 x.2 = E' := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxA).1, fun e he ↦ ?_⟩
      rw [← hxeq] at he
      exact (Finset.mem_filter.mp he).2
    have hS_le : #S ≤ n ^ u * (u ^ u * n ^ (u - #V₀)) := by
      have hpart : #S ≤ ∑ ι₁ ∈ s,
          #(s.filter fun ι₂ ↦ ∀ e ∈ E', Sym2.map ι₁ e ∈ B ι₂) := by
        have hSsub : S ⊆ s.biUnion fun ι₁ ↦
            (s.filter fun ι₂ ↦ ∀ e ∈ E', Sym2.map ι₁ e ∈ B ι₂).map
              ⟨fun ι₂ ↦ (ι₁, ι₂), fun a b hab ↦ (Prod.ext_iff.mp hab).2⟩ := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxss, hxE'⟩
          rcases Finset.mem_product.mp hxss with ⟨hx1, hx2⟩
          refine Finset.mem_biUnion.mpr ⟨x.1, hx1, Finset.mem_map.mpr ?_⟩
          exact ⟨x.2, Finset.mem_filter.mpr ⟨hx2, hxE'⟩, rfl⟩
        refine (Finset.card_le_card hSsub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun ι₁ _ ↦ ?_
        rw [Finset.card_map]
      refine hpart.trans ?_
      calc
        ∑ ι₁ ∈ s, #(s.filter fun ι₂ ↦ ∀ e ∈ E', Sym2.map ι₁ e ∈ B ι₂)
            ≤ ∑ _ ∈ s, u ^ u * n ^ (u - #V₀) :=
          Finset.sum_le_sum fun ι₁ _ ↦ card_filter_shared_edges_le hF ι₁
        _ = #s * (u ^ u * n ^ (u - #V₀)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ n ^ u * (u ^ u * n ^ (u - #V₀)) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Finset.card_univ, Fintype.card_embedding_eq]
          exact Nat.descFactorial_le_pow n u
    have hsum_card : (∑ _ ∈ A.filter (fun x ↦ shared x.1 x.2 = E'), (p : ℝ) ^ (2 * m - #E')) ≤
        ((n : ℝ) ^ u * ((u : ℝ) ^ u * (n : ℝ) ^ (u - #V₀))) * (p : ℝ) ^ (2 * m - #E') := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.property.1 _)
      have hcard : #(A.filter (fun x ↦ shared x.1 x.2 = E')) ≤
          n ^ u * (u ^ u * n ^ (u - #V₀)) := (Finset.card_le_card hsubS).trans hS_le
      exact_mod_cast hcard
    let H : F.Subgraph := subgraphOfEdgeFinset hE'sub
    have hHedge : H.edgeSet.Nonempty := by
      rw [edgeSet_subgraphOfEdgeFinset]
      exact hE'ne
    have hΦ_le : Φ ≤ (n : ℝ) ^ #V₀ * (p : ℝ) ^ #E' := by
      have hle := minSubgraphExpectation_le_of_subgraph F n p hHedge
      have hvc : H.verts.ncard = #V₀ := Set.ncard_coe_finset V₀
      have hec : H.edgeSet.ncard = #E' := by
        rw [edgeSet_subgraphOfEdgeFinset, Set.ncard_coe_finset]
      rwa [hvc, hec] at hle
    have hV₀_le : #V₀ ≤ u := Finset.card_le_univ V₀
    have hE'_le : #E' ≤ m := by
      rw [hm_eq]
      exact Finset.card_le_card hE'sub
    have hexp_n : u + (u - #V₀) + #V₀ = 2 * u := by omega
    have hexp_p : (2 * m - #E') + #E' = 2 * m := by omega
    have hsum_nn : 0 ≤ ∑ _ ∈ A.filter (fun x ↦ shared x.1 x.2 = E'),
        (p : ℝ) ^ (2 * m - #E') := Finset.sum_nonneg fun _ _ ↦ pow_nonneg p.property.1 _
    calc
      (∑ _ ∈ A.filter (fun x ↦ shared x.1 x.2 = E'), (p : ℝ) ^ (2 * m - #E')) * Φ
          ≤ (((n : ℝ) ^ u * ((u : ℝ) ^ u * (n : ℝ) ^ (u - #V₀))) * (p : ℝ) ^ (2 * m - #E')) *
              ((n : ℝ) ^ #V₀ * (p : ℝ) ^ #E') :=
        mul_le_mul hsum_card hΦ_le hΦ_nn (by positivity)
      _ = (u : ℝ) ^ u *
            (((n : ℝ) ^ u * (n : ℝ) ^ (u - #V₀) * (n : ℝ) ^ #V₀) *
              ((p : ℝ) ^ (2 * m - #E') * (p : ℝ) ^ #E')) := by ring
      _ = (u : ℝ) ^ u * ((n : ℝ) ^ (2 * u) * (p : ℝ) ^ (2 * m)) := by
        rw [← pow_add, ← pow_add, ← pow_add, hexp_n, hexp_p]
      _ = (u : ℝ) ^ u * M ^ 2 := by
        dsimp only [M]
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm u 2, mul_comm m 2]
  have hP_card : (#P : ℝ) ≤ (2 : ℝ) ^ m := by
    have hle : #P ≤ #F.edgeFinset.powerset := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_powerset, ← hm_eq] at hle
    exact_mod_cast hle
  calc
    jansonDelta (Sym2.diagSetᶜ : Set (Sym2 V)) p s B * Φ
        = ∑ E' ∈ P,
            (∑ _ ∈ A.filter (fun x ↦ shared x.1 x.2 = E'), (p : ℝ) ^ (2 * m - #E')) * Φ := by
      rw [hfib, Finset.sum_mul]
    _ ≤ ∑ _ ∈ P, (u : ℝ) ^ u * M ^ 2 := Finset.sum_le_sum hterm
    _ = (#P : ℝ) * ((u : ℝ) ^ u * M ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * ((u : ℝ) ^ u * M ^ 2) :=
      mul_le_mul_of_nonneg_right hP_card (by positivity)
    _ = (2 : ℝ) ^ m * (u : ℝ) ^ u * M ^ 2 := by ring

/-- **Janson–Łuczak–Ruciński subgraph containment upper bound** for `binomialRandomMeasure V p`:
for any pattern graph `F : SimpleGraph U` on a finite vertex type `U` with at least one edge,
there exists `c > 0` depending only on `F` such that for every finite host vertex type `V` with
`Fintype.card U ≤ Fintype.card V` and every `p : unitInterval`, the probability that
`binomialRandomMeasure V p` avoids `F` is at most
`Real.exp (-c * minSubgraphExpectation F (Fintype.card V) p)`. -/
theorem binomialRandomMeasure_real_not_isContained_le_exp_min
    {U : Type*} [Fintype U] (F : SimpleGraph U) (hF : F.edgeSet.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V],
      Fintype.card U ≤ Fintype.card V → ∀ p : unitInterval,
        (binomialRandomMeasure V p).real {G : SimpleGraph V | ¬ F ⊑ G} ≤
          Real.exp (-c * minSubgraphExpectation F (Fintype.card V) p) := by
  classical
  let u := Fintype.card U
  let m := F.edgeSet.ncard
  let CF : ℝ := (1 + (2 : ℝ) ^ m * (u : ℝ) ^ u) * (u : ℝ) ^ (2 * u)
  have hu2 : 2 ≤ u := card_ge_two_of_edgeSet_nonempty hF
  have hCF_pos : 0 < CF := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    positivity
  refine ⟨1 / (2 * CF), by positivity, ?_⟩
  intro V _ hUV p
  by_cases hp0 : (p : ℝ) = 0
  · have hΦ0 : minSubgraphExpectation F (Fintype.card V) p = 0 :=
      minSubgraphExpectation_eq_zero_of_p_eq_zero F (Fintype.card V) hp0 hF
    rw [hΦ0, mul_zero, Real.exp_zero]
    exact measureReal_le_one
  · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.property.1 (Ne.symm hp0)
    have hp_nn : 0 ≤ (p : ℝ) := p.property.1
    let B : (U ↪ V) → Finset (Sym2 V) := fun ι ↦ F.edgeFinset.image (Sym2.map ι)
    let s : Finset (U ↪ V) := Finset.univ
    have hm_ev : MeasurableSet {G : SimpleGraph V | ¬ F ⊑ G} :=
      (Set.toFinite _).measurableSet
    have hprob_eq : (binomialRandomMeasure V p).real {G : SimpleGraph V | ¬ F ⊑ G} =
        (setBer(Sym2.diagSetᶜ, p)).real
          (⋂ ι ∈ s, {S : Set (Sym2 V) | (B ι : Set (Sym2 V)) ⊆ S}ᶜ) := by
      rw [measureReal_def, binomialRandomMeasure_apply p hm_ev,
        preimage_not_isContained_eq_biInter, ← measureReal_def]
    rw [hprob_eq]
    refine (janson_exp_sq_div_le (Sym2.diagSetᶜ : Set (Sym2 V)) p s B).trans ?_
    rw [Real.exp_le_exp]
    let n := Fintype.card V
    let Φ := minSubgraphExpectation F n p
    let μ := jansonMean (Sym2.diagSetᶜ : Set (Sym2 V)) p s B
    let Δ := jansonDelta (Sym2.diagSetᶜ : Set (Sym2 V)) p s B
    let M : ℝ := (n : ℝ) ^ u * (p : ℝ) ^ m
    have hBu : ∀ ι ∈ s, (B ι : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun ι _ ↦
      map_edgeFinset_subset_compl_diagSet ι
    have hμ_eq : μ = ((n.descFactorial u : ℝ)) * (p : ℝ) ^ m := by
      dsimp only [μ]
      rw [jansonMean_eq_sum_pow p hBu]
      have hcard : ∀ ι ∈ s, #(B ι) = m := fun ι _ ↦ card_image_edgeFinset ι
      rw [Finset.sum_congr rfl fun ι hi ↦ by rw [hcard ι hi]]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]
    have hμ_le_M : μ ≤ M := by
      rw [hμ_eq]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.property.1 _)
      exact_mod_cast Nat.descFactorial_le_pow n u
    have hM_le_μ : M ≤ (u : ℝ) ^ u * μ := by
      rw [hμ_eq]
      calc
        M = (n : ℝ) ^ u * (p : ℝ) ^ m := rfl
        _ ≤ ((u : ℝ) ^ u * (n.descFactorial u : ℝ)) * (p : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (descFactorial_lower_bound hUV) (pow_nonneg p.property.1 _)
        _ = (u : ℝ) ^ u * ((n.descFactorial u : ℝ) * (p : ℝ) ^ m) := by ring
    have hM_sq_le : M ^ 2 ≤ (u : ℝ) ^ (2 * u) * μ ^ 2 := by
      have hM_nn : 0 ≤ M := by positivity
      have hsq := pow_le_pow_left₀ hM_nn hM_le_μ 2
      conv_rhs at hsq => rw [mul_pow, ← pow_mul, mul_comm u 2]
      exact hsq
    have hΦ_le_M : Φ ≤ M := by
      have htop : (⊤ : F.Subgraph).edgeSet.Nonempty := by simpa using hF
      have hle := minSubgraphExpectation_le_of_subgraph F n p htop
      have hvc : (⊤ : F.Subgraph).verts.ncard = u := by
        simp [u, Set.ncard_univ, Nat.card_eq_fintype_card]
      have hec : (⊤ : F.Subgraph).edgeSet.ncard = m := by simp [m]
      rwa [hvc, hec] at hle
    have hμ_nn : 0 ≤ μ := jansonMean_nonneg _ _ _ _
    have hΔ_nn : 0 ≤ Δ := jansonDelta_nonneg _ _ _ _
    have hΦ_nn : 0 ≤ Φ := minSubgraphExpectation_nonneg F n p
    have hμΦ : μ * Φ ≤ M ^ 2 := by
      calc
        μ * Φ ≤ M * M := mul_le_mul hμ_le_M hΦ_le_M hΦ_nn (by positivity)
        _ = M ^ 2 := by ring
    have hΔΦ : Δ * Φ ≤ (2 : ℝ) ^ m * (u : ℝ) ^ u * M ^ 2 :=
      jansonDelta_mul_min_le hF p
    have hsumΦ : (μ + Δ) * Φ ≤ CF * μ ^ 2 := by
      calc
        (μ + Δ) * Φ = μ * Φ + Δ * Φ := by ring
        _ ≤ M ^ 2 + (2 : ℝ) ^ m * (u : ℝ) ^ u * M ^ 2 := add_le_add hμΦ hΔΦ
        _ = (1 + (2 : ℝ) ^ m * (u : ℝ) ^ u) * M ^ 2 := by ring
        _ ≤ (1 + (2 : ℝ) ^ m * (u : ℝ) ^ u) * ((u : ℝ) ^ (2 * u) * μ ^ 2) :=
          mul_le_mul_of_nonneg_left hM_sq_le (by positivity)
        _ = CF * μ ^ 2 := by dsimp only [CF]; ring
    have hμ_pos : 0 < μ := by
      have hn_pos : 0 < n := by omega
      have hM_pos : 0 < M := mul_pos (pow_pos (Nat.cast_pos.mpr hn_pos) _) (pow_pos hp_pos _)
      have hu_pos : (0 : ℝ) < (u : ℝ) ^ u := by positivity
      nlinarith
    have hden_pos : 0 < 2 * (μ + Δ) := by linarith
    rw [neg_div, neg_mul, neg_le_neg_iff, one_div_mul_eq_div,
      div_le_div_iff₀ (by positivity) hden_pos]
    calc
      Φ * (2 * (μ + Δ)) = 2 * ((μ + Δ) * Φ) := by ring
      _ ≤ 2 * (CF * μ ^ 2) := mul_le_mul_of_nonneg_left hsumΦ (by norm_num)
      _ = μ ^ 2 * (2 * CF) := by ring

/-- **Janson–Łuczak–Ruciński subgraph containment upper bound** for Mathlib's `G(V, p)`. -/
theorem binomialRandom_real_not_isContained_le_exp_min
    {U : Type*} [Fintype U] (F : SimpleGraph U) (hF : F.edgeSet.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V],
      Fintype.card U ≤ Fintype.card V → ∀ p : unitInterval,
        (G(V, p)).real {G : SimpleGraph V | ¬ F ⊑ G} ≤
          Real.exp (-c * minSubgraphExpectation F (Fintype.card V) p) := by
  obtain ⟨c, hc, h⟩ := binomialRandomMeasure_real_not_isContained_le_exp_min F hF
  refine ⟨c, hc, fun {V} _ hUV p ↦ ?_⟩
  rw [← binomialRandomMeasure_eq_binomialRandom]
  exact h hUV p

end SubgraphContainmentBound

/-! ### 3. Nontrivial and sharpness witnesses -/

section NonVacuityWitnesses

private lemma not_isContained_top_fin_two_iff {V : Type*} (G : SimpleGraph V) :
    ¬ (⊤ : SimpleGraph (Fin 2)) ⊑ G ↔ G = ⊥ := by
  constructor
  · intro h
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    apply h
    refine ⟨⟨⟨fun i ↦ if i = 0 then u else v, fun {a b} hab ↦ ?_⟩, fun {a b} hab ↦ ?_⟩⟩
    · fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · exact hadj
      · exact hadj.symm
      · exact False.elim (hab rfl)
    · fin_cases a <;> fin_cases b
      · rfl
      · have huv : u = v := by simpa using hab
        exact False.elim (hadj.ne huv)
      · have hvu : v = u := by simpa using hab
        exact False.elim (hadj.ne.symm hvu)
      · rfl
  · rintro rfl
    exact free_bot fun h ↦ by
      have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      rw [h] at h01
      exact h01

private lemma minSubgraphExpectation_top_fin_two (n : ℕ) (p : unitInterval) :
    minSubgraphExpectation (⊤ : SimpleGraph (Fin 2)) n p = (n : ℝ) ^ 2 * (p : ℝ) := by
  have htop : (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty := ⟨s(0, 1), by simp⟩
  have hle : minSubgraphExpectation (⊤ : SimpleGraph (Fin 2)) n p ≤ (n : ℝ) ^ 2 * (p : ℝ) := by
    have hsub := minSubgraphExpectation_le_of_subgraph (⊤ : SimpleGraph (Fin 2)) n p
      (H := ⊤) (by simpa using htop)
    have hv : (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).verts.ncard = 2 := by
      simp [Set.ncard_univ, Nat.card_eq_fintype_card]
    have he : (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).edgeSet.ncard = 1 := by
      rw [Subgraph.edgeSet_top, edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        Sym2.card_diagSet_compl]
      decide
    rw [hv, he, pow_one] at hsub
    exact hsub
  refine le_antisymm hle ?_
  obtain ⟨H, hHne, hEq⟩ := exists_subgraph_eq_minSubgraphExpectation
    (⊤ : SimpleGraph (Fin 2)) n p htop
  rw [hEq]
  obtain ⟨e, heH⟩ := hHne
  induction e using Sym2.ind with | _ a b =>
  rw [Subgraph.mem_edgeSet] at heH
  have hab : a ≠ b := heH.ne
  have ha : a ∈ H.verts := H.edge_vert heH
  have hb : b ∈ H.verts := H.edge_vert heH.symm
  have hv_eq : H.verts = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    fin_cases a <;> fin_cases b <;> fin_cases x <;> first | contradiction | exact ha | exact hb
  have he_sub : H.edgeSet ⊆ (⊤ : SimpleGraph (Fin 2)).edgeSet := H.edgeSet_subset
  have htop_card : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
    decide
  have he_le : H.edgeSet.ncard ≤ 1 :=
    (Set.ncard_le_ncard he_sub (Set.toFinite _)).trans_eq htop_card
  have he_pos : 0 < H.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(a, b), heH⟩
  have he_eq : H.edgeSet.ncard = 1 := by omega
  have hv_card : H.verts.ncard = 2 := by
    rw [hv_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp [hv_card, he_eq]

private lemma minSubgraphExpectation_top_fin_three_eight_half :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    minSubgraphExpectation (⊤ : SimpleGraph (Fin 3)) 8 half = 32 := by
  intro half
  have htop : (⊤ : SimpleGraph (Fin 3)).edgeSet.Nonempty := ⟨s(0, 1), by simp⟩
  let H₀ := (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj
    (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
  have hle : minSubgraphExpectation (⊤ : SimpleGraph (Fin 3)) 8 half ≤ 32 := by
    have hH₀ne : H₀.edgeSet.Nonempty := ⟨s(0, 1), by simp [H₀]⟩
    have hsub := minSubgraphExpectation_le_of_subgraph (⊤ : SimpleGraph (Fin 3)) 8 half hH₀ne
    have hv : H₀.verts.ncard = 2 := by
      have heq : H₀.verts = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
        ext x; simp [H₀]
      rw [heq, Set.ncard_coe_finset]
      decide
    have he : H₀.edgeSet.ncard = 1 := by
      have heq : H₀.edgeSet = ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3))) := by
        ext e; induction e using Sym2.ind; simp [H₀]
      rw [heq, Set.ncard_singleton]
    rw [hv, he] at hsub
    norm_num [half] at hsub ⊢
    exact hsub
  refine le_antisymm hle ?_
  obtain ⟨H, hHne, hEq⟩ := exists_subgraph_eq_minSubgraphExpectation
    (⊤ : SimpleGraph (Fin 3)) 8 half htop
  rw [hEq]
  have he_le3 : H.edgeSet.ncard ≤ 3 := by
    have htop_card : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
      decide
    exact (Set.ncard_le_ncard H.edgeSet_subset (Set.toFinite _)).trans_eq htop_card
  have he_pos : 1 ≤ H.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hHne
  have hv_le3 : H.verts.ncard ≤ 3 := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ H.verts)
  have hv_ge2 : 2 ≤ H.verts.ncard := by
    obtain ⟨e, he⟩ := hHne
    induction e using Sym2.ind with | _ a b =>
    rw [Subgraph.mem_edgeSet] at he
    have hsub : (({a, b} : Finset (Fin 3)) : Set (Fin 3)) ⊆ H.verts := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact H.edge_vert he
      · exact H.edge_vert he.symm
    have hpair : #({a, b} : Finset (Fin 3)) = 2 := by
      classical exact Finset.card_pair he.ne
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_coe_finset, hpair] at hnc
  by_cases he1 : H.edgeSet.ncard = 1
  · rw [he1]
    have hpow : (8 : ℝ) ^ 2 ≤ (8 : ℝ) ^ H.verts.ncard :=
      pow_le_pow_right₀ (by norm_num) hv_ge2
    have hhalf : (half : ℝ) = 1 / 2 := rfl
    rw [hhalf, pow_one]
    linarith
  · have hv3 : H.verts.ncard = 3 := by
      by_contra hne3
      have hv2 : H.verts.ncard = 2 := by omega
      have h_all : ∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet, e₁ = e₂ := by
        intro e₁ he₁ e₂ he₂
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        rw [Subgraph.mem_edgeSet] at he₁ he₂
        have ha₁ : a₁ ∈ H.verts := H.edge_vert he₁
        have hb₁ : b₁ ∈ H.verts := H.edge_vert he₁.symm
        have ha₂ : a₂ ∈ H.verts := H.edge_vert he₂
        have hb₂ : b₂ ∈ H.verts := H.edge_vert he₂.symm
        have hsub12 : (({a₁, b₁} : Finset (Fin 3)) : Set (Fin 3)) = H.verts := by
          refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · classical
            rw [Set.ncard_coe_finset, Finset.card_pair he₁.ne, hv2]
        have ha₂' : a₂ = a₁ ∨ a₂ = b₁ := by
          have := hsub12.symm ▸ ha₂
          simpa using this
        have hb₂' : b₂ = a₁ ∨ b₂ = b₁ := by
          have := hsub12.symm ▸ hb₂
          simpa using this
        have hne2 : a₂ ≠ b₂ := he₂.ne
        rcases ha₂' with rfl | rfl <;> rcases hb₂' with rfl | rfl
        · exact (hne2 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hne2 rfl).elim
      obtain ⟨e₀, he₀⟩ := hHne
      have hsub1 : H.edgeSet ⊆ {e₀} := fun e he ↦ h_all e he e₀ he₀
      have hle1 : H.edgeSet.ncard ≤ 1 := by
        simpa using Set.ncard_le_ncard hsub1 (Set.toFinite _)
      omega
    rw [hv3]
    have hpow : (half : ℝ) ^ 3 ≤ (half : ℝ) ^ H.edgeSet.ncard :=
      pow_le_pow_of_le_one half.property.1 half.property.2 he_le3
    have hmul : (8 : ℝ) ^ 3 * (half : ℝ) ^ 3 ≤ (8 : ℝ) ^ 3 * (half : ℝ) ^ H.edgeSet.ncard :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    norm_num [half] at hmul ⊢
    exact (by norm_num : (32 : ℝ) ≤ 64).trans hmul

/-- Non-vacuity and sharpness witnesses for `SimpleGraph.minSubgraphExpectation` and
`SimpleGraph.binomialRandom_real_not_isContained_le_exp_min`:
1. Exact `K₂` calculation on `Fin 4` at `p = 1 / 2`: `minSubgraphExpectation = 8` and
   `(G(Fin 4, 1 / 2)).real {G | ¬ K₂ ⊑ G} = 1 / 64`.
2. Exact `K₃` calculation on `Fin 8` at `p = 1 / 2`: `minSubgraphExpectation = 32 < 64` (strictly
   smaller than the full-graph expectation `(8 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 3 = 64`).
3. Sharpness of `Fintype.card U ≤ Fintype.card V`: for `U = Fin 3`, `F = K₃`, `V = Fin 2`,
   `p = 1`, avoidance occurs with probability `1` while `0 < minSubgraphExpectation K₃ 2 1`, so
   no `c > 0` yields `1 ≤ Real.exp (-c * minSubgraphExpectation K₃ 2 1)`.
4. Edgeless graph behaviour: `(⊥ : SimpleGraph (Fin 2))` has no edges and
   `minSubgraphExpectation = 0` for all `n` and `p`. -/
theorem exists_nontrivial_subgraphContainment_witness :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ((⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty ∧
      minSubgraphExpectation (⊤ : SimpleGraph (Fin 2)) 4 half = 8 ∧
      (G(Fin 4, half)).real {G : SimpleGraph (Fin 4) | ¬ (⊤ : SimpleGraph (Fin 2)) ⊑ G} =
        1 / 64) ∧
    ((⊤ : SimpleGraph (Fin 3)).edgeSet.Nonempty ∧
      minSubgraphExpectation (⊤ : SimpleGraph (Fin 3)) 8 half = 32 ∧
      minSubgraphExpectation (⊤ : SimpleGraph (Fin 3)) 8 half <
        (8 : ℝ) ^ 3 * (half : ℝ) ^ 3) ∧
    ((G(Fin 2, (1 : unitInterval))).real
        {G : SimpleGraph (Fin 2) | ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ G} = 1 ∧
      0 < minSubgraphExpectation (⊤ : SimpleGraph (Fin 3)) (Fintype.card (Fin 2)) 1 ∧
      ∀ c : ℝ, 0 < c →
        (G(Fin 2, (1 : unitInterval))).real
            {G : SimpleGraph (Fin 2) | ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ G} >
          Real.exp (-c * minSubgraphExpectation (⊤ : SimpleGraph (Fin 3))
            (Fintype.card (Fin 2)) 1)) ∧
    (¬ (⊥ : SimpleGraph (Fin 2)).edgeSet.Nonempty ∧
      ∀ n : ℕ, ∀ p : unitInterval,
        minSubgraphExpectation (⊥ : SimpleGraph (Fin 2)) n p = 0) := by
  intro half
  refine ⟨⟨⟨s(0, 1), by simp⟩, ?_, ?_⟩, ⟨⟨s(0, 1), by simp⟩, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨by simp, fun n p ↦ minSubgraphExpectation_eq_zero_of_not_nonempty _ n p (by simp)⟩⟩
  · rw [minSubgraphExpectation_top_fin_two]; norm_num [half]
  · have heq : {G : SimpleGraph (Fin 4) | ¬ (⊤ : SimpleGraph (Fin 2)) ⊑ G} = {⊥} := by
      ext G
      exact not_isContained_top_fin_two_iff G
    rw [heq, measureReal_def, binomialRandom_singleton]
    simp [edgeSet_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num [half, Nat.choose]
  · exact minSubgraphExpectation_top_fin_three_eight_half
  · rw [minSubgraphExpectation_top_fin_three_eight_half]
    norm_num [half]
  · have huniv : {G : SimpleGraph (Fin 2) | ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ G} = Set.univ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rintro ⟨f⟩
      have hle := Fintype.card_le_of_injective f f.injective
      simp at hle
    rw [huniv, probReal_univ]
  · exact minSubgraphExpectation_pos (⊤ : SimpleGraph (Fin 3)) (by decide) (by norm_num)
      ⟨s(0, 1), by simp⟩
  · intro c hc
    have huniv : {G : SimpleGraph (Fin 2) | ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ G} = Set.univ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rintro ⟨f⟩
      have hle := Fintype.card_le_of_injective f f.injective
      simp at hle
    have hΦ : 0 < minSubgraphExpectation (⊤ : SimpleGraph (Fin 3)) (Fintype.card (Fin 2)) 1 :=
      minSubgraphExpectation_pos (⊤ : SimpleGraph (Fin 3)) (by decide) (by norm_num)
        ⟨s(0, 1), by simp⟩
    rw [huniv, probReal_univ, gt_iff_lt, Real.exp_lt_one_iff]
    nlinarith

end NonVacuityWitnesses

end SimpleGraph
