module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Data.Finset.CastCard

/-!
# General `q`-Clique Counting Lemma and `q`-Clique Removal Lemma

This module generalizes Mathlib's triangle counting and triangle removal lemmas
(`SimpleGraph.triangle_counting` and `SimpleGraph.triangle_removal`) to arbitrary clique orders
`q ≥ 2` via Szemerédi's regularity lemma.

The development proceeds in four steps:
1. **Uniform-subset transfer**: passing from an `ε`-uniform pair `(s, t)` to large subsets `s' ⊆ s`
   and `t' ⊆ t` of relative density at least `a ≥ ε` preserves the edge density up to `ε` and
   yields a `(2 * ε / a)`-uniform pair `(s', t')`.
2. **General `q`-clique counting lemma**: for recursive threshold functions
   `SimpleGraph.cliqueCountingEps q δ` and `SimpleGraph.cliqueCountingConst q δ` (strictly positive
   for `2 ≤ q` and `0 < δ`), any `q` vertex sets `V : Fin q → Finset α` whose distinct pairs are
   `ε`-uniform with `ε ≤ cliqueCountingEps q δ` and have edge density at least `δ` support at least
   `cliqueCountingConst q δ * ∏ i, #(V i)` transversal `q`-clique tuples; when the `V i` are
   pairwise disjoint, these tuples inject into `G.cliqueFinset q`.
3. **General edge-loss bound and `q`-clique removal lemma**: for any `2 ≤ q` and `0 < ε`, every
   finite simple graph `G` with strictly fewer than `cliqueRemovalBound q ε * |V|^q` `q`-cliques
   admits a `q`-clique-free spanning subgraph `G' ≤ G` obtained by deleting fewer than `ε * |V|^2`
   edges (together with the standard `ε`–`δ` non-strict corollary).
4. **Non-vacuity witnesses**: explicit witnesses at `q = 4` showing that `K₄` is not
   `4`-clique-free, the edgeless graph on `Fin 4` is `4`-clique-free, and
   `SimpleGraph.cliqueRemovalBound 4 ε` is strictly positive for `0 < ε`.

## Main declarations

* `SimpleGraph.edgeDensity_sub_le_of_isUniform`, `SimpleGraph.IsUniform.subset`: density stability
  and uniformity transfer to large subsets of an `ε`-uniform pair.
* `SimpleGraph.cliqueCountingEps`, `SimpleGraph.cliqueCountingEps_def`,
  `SimpleGraph.cliqueCountingEps_two`, `SimpleGraph.cliqueCountingEps_succ`,
  `SimpleGraph.cliqueCountingEps_pos`: recursive uniformity tolerance for `q`-clique counting.
* `SimpleGraph.cliqueCountingConst`, `SimpleGraph.cliqueCountingConst_def`,
  `SimpleGraph.cliqueCountingConst_two`, `SimpleGraph.cliqueCountingConst_succ`,
  `SimpleGraph.cliqueCountingConst_pos`: recursive density constant for `q`-clique counting.
* `SimpleGraph.clique_counting_tuples`, `SimpleGraph.clique_counting`: general `q`-clique counting
  lemma in tuple form and in `G.cliqueFinset q` form for all `2 ≤ q`.
* `SimpleGraph.regularityReduced_edges_card_lt`: strict `ε * |V|^2` edge-loss bound for
  `G.regularityReduced P ε' (ε / 4)` when `0 < ε' ≤ ε / 8`.
* `SimpleGraph.cliqueRemovalBound`, `SimpleGraph.cliqueRemovalBound_def`,
  `SimpleGraph.cliqueRemovalBound_pos`: explicit positive constant for `q`-clique removal.
* `SimpleGraph.clique_removal`, `SimpleGraph.exists_cliqueFree_subgraph_of_card_cliqueFinset_le`:
  general `q`-clique removal lemma and its `ε`–`δ` corollary for all `2 ≤ q`.
* `SimpleGraph.not_cliqueFree_top_fin_four`, `SimpleGraph.cliqueFree_bot_fin_four`,
  `SimpleGraph.cliqueRemovalBound_four_pos`: non-vacuity and positivity witnesses at `q = 4`.

## References

* Lior Gishboliner, Asaf Shapira, Yuval Wigderson, *An efficient asymmetric removal lemma and
  its limitations*, arXiv:2301.07693 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### Section 1: Uniform-Subset Transfer and Bad-Vertex Bounds -/

section UniformSubsetTransfer

variable {α 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {G : SimpleGraph α} [DecidableRel G.Adj] {ε a : 𝕜} {s t s' t' : Finset α}

/-- If `(s, t)` is `ε`-uniform in `G` and `s' ⊆ s`, `t' ⊆ t` have relative sizes at least `a ≥ ε`,
then `G.edgeDensity s' t'` is at least `G.edgeDensity s t - ε`. -/
theorem edgeDensity_sub_le_of_isUniform (hst : G.IsUniform ε s t) (hs' : s' ⊆ s) (ht' : t' ⊆ t)
    (hεa : ε ≤ a) (hcard_s : a * #s ≤ #s') (hcard_t : a * #t ≤ #t') :
    (G.edgeDensity s t : 𝕜) - ε ≤ G.edgeDensity s' t' := by
  have hs : (#s : 𝕜) * ε ≤ #s' := by
    calc (#s : 𝕜) * ε = ε * #s := mul_comm _ _
      _ ≤ a * #s := mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg _)
      _ ≤ #s' := hcard_s
  have ht : (#t : 𝕜) * ε ≤ #t' := by
    calc (#t : 𝕜) * ε = ε * #t := mul_comm _ _
      _ ≤ a * #t := mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg _)
      _ ≤ #t' := hcard_t
  have habs := hst hs' ht' hs ht
  rw [abs_sub_lt_iff] at habs
  linarith

/-- **Uniform-subset transfer lemma.** If `(s, t)` is `ε`-uniform in `G` and `s' ⊆ s`, `t' ⊆ t`
satisfy `a * #s ≤ #s'` and `a * #t ≤ #t'` with `0 < a` and `ε ≤ a`, then `(s', t')` is
`(2 * ε / a)`-uniform in `G`. -/
theorem IsUniform.subset (hst : G.IsUniform ε s t) (hs' : s' ⊆ s) (ht' : t' ⊆ t)
    (ha : 0 < a) (hεa : ε ≤ a) (hcard_s : a * #s ≤ #s') (hcard_t : a * #t ≤ #t') :
    G.IsUniform (2 * ε / a) s' t' := by
  have hε : 0 < ε := hst.pos
  intro s'' hs'' t'' ht'' hs''_card ht''_card
  rcases le_or_gt a 1 with ha1 | ha1
  · have hmul : a * (2 * ε / a) = 2 * ε := mul_div_cancel₀ _ ha.ne'
    have hs'_ε : (#s : 𝕜) * ε ≤ #s' := by
      calc (#s : 𝕜) * ε = ε * #s := mul_comm _ _
        _ ≤ a * #s := mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg _)
        _ ≤ #s' := hcard_s
    have ht'_ε : (#t : 𝕜) * ε ≤ #t' := by
      calc (#t : 𝕜) * ε = ε * #t := mul_comm _ _
        _ ≤ a * #t := mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg _)
        _ ≤ #t' := hcard_t
    have hs''_ε : (#s : 𝕜) * ε ≤ #s'' := by
      calc (#s : 𝕜) * ε ≤ (#s : 𝕜) * (2 * ε) := by
            gcongr; linarith
        _ = (a * #s) * (2 * ε / a) := by
            rw [mul_comm a, mul_assoc, hmul]
        _ ≤ #s' * (2 * ε / a) := mul_le_mul_of_nonneg_right hcard_s (by positivity)
        _ ≤ #s'' := hs''_card
    have ht''_ε : (#t : 𝕜) * ε ≤ #t'' := by
      calc (#t : 𝕜) * ε ≤ (#t : 𝕜) * (2 * ε) := by
            gcongr; linarith
        _ = (a * #t) * (2 * ε / a) := by
            rw [mul_comm a, mul_assoc, hmul]
        _ ≤ #t' * (2 * ε / a) := mul_le_mul_of_nonneg_right hcard_t (by positivity)
        _ ≤ #t'' := ht''_card
    have h1 := hst (hs''.trans hs') (ht''.trans ht') hs''_ε ht''_ε
    have h2 := hst hs' ht' hs'_ε ht'_ε
    have htri : |(G.edgeDensity s'' t'' : 𝕜) - G.edgeDensity s' t'| < 2 * ε := by
      calc |(G.edgeDensity s'' t'' : 𝕜) - G.edgeDensity s' t'|
          = |((G.edgeDensity s'' t'' : 𝕜) - G.edgeDensity s t) -
              ((G.edgeDensity s' t' : 𝕜) - G.edgeDensity s t)| := by ring_nf
        _ ≤ |(G.edgeDensity s'' t'' : 𝕜) - G.edgeDensity s t| +
              |(G.edgeDensity s' t' : 𝕜) - G.edgeDensity s t| := abs_sub _ _
        _ < ε + ε := add_lt_add h1 h2
        _ = 2 * ε := by ring
    have hle : 2 * ε ≤ 2 * ε / a := by
      rw [le_div_iff₀ ha]
      nlinarith
    exact htri.trans_le hle
  · have hs_le : (#s' : 𝕜) ≤ #s := Nat.cast_le.2 (card_le_card hs')
    have hs_zero : #s = 0 := by
      by_contra hne
      have hs_pos : (0 : 𝕜) < #s := Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)
      nlinarith
    have hs_empty : s = ∅ := card_eq_zero.1 hs_zero
    have hs'_empty : s' = ∅ := subset_empty.1 (hs_empty ▸ hs')
    have hs''_empty : s'' = ∅ := subset_empty.1 (hs'_empty ▸ hs'')
    subst hs'_empty hs''_empty
    simp only [edgeDensity_empty_left, Rat.cast_zero, sub_self, abs_zero]
    positivity

end UniformSubsetTransfer

section BadVertices

variable {α 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Vertices of `s` having fewer than `(G.edgeDensity s t - ε) * #t` neighbors in `t`. -/
private noncomputable def cliqueBadVertices (G : SimpleGraph α) [DecidableRel G.Adj]
    (ε : 𝕜) (s t : Finset α) : Finset α :=
  {x ∈ s | (#{y ∈ t | G.Adj x y} : 𝕜) < (G.edgeDensity s t - ε) * #t}

private lemma card_interedges_cliqueBadVertices_le {G : SimpleGraph α} [DecidableRel G.Adj]
    {ε : 𝕜} {s t : Finset α} :
    (#(G.interedges (cliqueBadVertices G ε s t) t) : 𝕜) ≤
      #(cliqueBadVertices G ε s t) * #t * (G.edgeDensity s t - ε) := by
  classical
  have h1 : #(G.interedges (cliqueBadVertices G ε s t) t) ≤
      ∑ x ∈ cliqueBadVertices G ε s t, #{y ∈ t | G.Adj x y} := by
    refine ((card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
      card_biUnion_le).trans_eq ?_
    refine sum_congr rfl fun x _ ↦ card_map _
  refine (Nat.cast_le.2 h1).trans ?_
  rw [Nat.cast_sum]
  calc ∑ x ∈ cliqueBadVertices G ε s t, (#{y ∈ t | G.Adj x y} : 𝕜)
      ≤ #(cliqueBadVertices G ε s t) • ((G.edgeDensity s t - ε) * #t) :=
        sum_le_card_nsmul _ _ _ fun x hx ↦ (mem_filter.1 hx).2.le
    _ = #(cliqueBadVertices G ε s t) * #t * (G.edgeDensity s t - ε) := by
        rw [nsmul_eq_mul]; ring

private lemma edgeDensity_cliqueBadVertices_le {G : SimpleGraph α} [DecidableRel G.Adj]
    {ε : 𝕜} {s t : Finset α} (hdst : ε ≤ G.edgeDensity s t) :
    (G.edgeDensity (cliqueBadVertices G ε s t) t : 𝕜) ≤ G.edgeDensity s t - ε := by
  rw [edgeDensity_def]
  push_cast
  refine div_le_of_le_mul₀ (by positivity) (sub_nonneg.2 hdst) ?_
  rw [mul_comm]
  exact card_interedges_cliqueBadVertices_le

private lemma card_cliqueBadVertices_le {G : SimpleGraph α} [DecidableRel G.Adj]
    {ε : 𝕜} {s t : Finset α} (hdst : ε ≤ G.edgeDensity s t) (hst : G.IsUniform ε s t) :
    (#(cliqueBadVertices G ε s t) : 𝕜) ≤ #s * ε := by
  have hε1 : ε ≤ 1 := hdst.trans (mod_cast G.edgeDensity_le_one s t)
  by_contra! h
  have habs : |(G.edgeDensity (cliqueBadVertices G ε s t) t : 𝕜) - G.edgeDensity s t| < ε :=
    hst (filter_subset _ _) Subset.rfl h.le (mul_le_of_le_one_right (Nat.cast_nonneg _) hε1)
  rw [abs_sub_lt_iff] at habs
  linarith [edgeDensity_cliqueBadVertices_le (G := G) (s := s) (t := t) hdst]

end BadVertices

/-! ### Section 2: Recursive Parameters and General `q`-Clique Counting Lemma -/

section CliqueCounting

/-- Recursive uniformity tolerance `ε₀(q, δ)` for the `q`-clique counting lemma.
Returns `0` for `q < 2`; for `q = 2` returns `δ / 2`; for `q + 1 ≥ 3` returns
`min (1 / (2 * q)) (min (δ / 2) ((δ / 4) * cliqueCountingEps q (δ / 2)))`. -/
noncomputable def cliqueCountingEps : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, δ => δ / 2
  | q + 1, δ => min (1 / (2 * (q : ℝ))) (min (δ / 2) ((δ / 4) * cliqueCountingEps q (δ / 2)))

/-- Definitional unfolding of `SimpleGraph.cliqueCountingEps`. -/
theorem cliqueCountingEps_def (q : ℕ) (δ : ℝ) :
    cliqueCountingEps q δ = match q with
      | 0 => 0
      | 1 => 0
      | 2 => δ / 2
      | k + 1 => min (1 / (2 * (k : ℝ))) (min (δ / 2) ((δ / 4) * cliqueCountingEps k (δ / 2))) := by
  match q with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => rfl

/-- Base value `cliqueCountingEps 2 δ = δ / 2`. -/
@[simp, grind =]
theorem cliqueCountingEps_two (δ : ℝ) : cliqueCountingEps 2 δ = δ / 2 := rfl

/-- Recursive step for `cliqueCountingEps (q + 1) δ` when `2 ≤ q`. -/
theorem cliqueCountingEps_succ {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    cliqueCountingEps (q + 1) δ =
      min (1 / (2 * (q : ℝ))) (min (δ / 2) ((δ / 4) * cliqueCountingEps q (δ / 2))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rfl

/-- For `2 ≤ q` and `0 < δ`, the clique-counting uniformity threshold `cliqueCountingEps q δ` is
strictly positive. -/
theorem cliqueCountingEps_pos {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    0 < cliqueCountingEps q δ := by
  induction q, hq using Nat.le_induction generalizing δ with
  | base =>
    rw [cliqueCountingEps_two]
    positivity
  | succ k hk ih =>
    rw [cliqueCountingEps_succ hk]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hrec : 0 < cliqueCountingEps k (δ / 2) := ih (by positivity)
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Recursive density constant `c(q, δ)` for the `q`-clique counting lemma.
Returns `0` for `q < 2`; for `q = 2` returns `δ`; for `q + 1 ≥ 3` returns
`(1 / 2) * (δ / 2) ^ q * cliqueCountingConst q (δ / 2)`. -/
noncomputable def cliqueCountingConst : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, δ => δ
  | q + 1, δ => (1 / 2) * (δ / 2) ^ q * cliqueCountingConst q (δ / 2)

/-- Definitional unfolding of `SimpleGraph.cliqueCountingConst`. -/
theorem cliqueCountingConst_def (q : ℕ) (δ : ℝ) :
    cliqueCountingConst q δ = match q with
      | 0 => 0
      | 1 => 0
      | 2 => δ
      | k + 1 => (1 / 2) * (δ / 2) ^ k * cliqueCountingConst k (δ / 2) := by
  match q with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => rfl

/-- Base value `cliqueCountingConst 2 δ = δ`. -/
@[simp, grind =]
theorem cliqueCountingConst_two (δ : ℝ) : cliqueCountingConst 2 δ = δ := rfl

/-- Recursive step for `cliqueCountingConst (q + 1) δ` when `2 ≤ q`. -/
theorem cliqueCountingConst_succ {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    cliqueCountingConst (q + 1) δ = (1 / 2) * (δ / 2) ^ q * cliqueCountingConst q (δ / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rfl

/-- For `2 ≤ q` and `0 < δ`, the clique-counting density constant `cliqueCountingConst q δ` is
strictly positive. -/
theorem cliqueCountingConst_pos {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    0 < cliqueCountingConst q δ := by
  induction q, hq using Nat.le_induction generalizing δ with
  | base =>
    simpa [cliqueCountingConst_two] using hδ
  | succ k hk ih =>
    rw [cliqueCountingConst_succ hk]
    have hrec : 0 < cliqueCountingConst k (δ / 2) := ih (by positivity)
    positivity

private lemma card_cliqueTuples_two {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (V : Fin 2 → Finset α) :
    #((Fintype.piFinset V).filter fun f ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j)) =
      #(G.interedges (V 0) (V 1)) := by
  classical
  refine Finset.card_bij (fun f _ ↦ (f 0, f 1)) ?_ ?_ ?_
  · intro f hf
    rw [mem_filter, Fintype.mem_piFinset] at hf
    rw [G.mem_interedges_iff]
    exact ⟨hf.1 0, hf.1 1, hf.2 0 1 (by decide)⟩
  · intro f₁ _ f₂ _ hEq
    have h0 : f₁ 0 = f₂ 0 := congrArg Prod.fst hEq
    have h1 : f₁ 1 = f₂ 1 := congrArg Prod.snd hEq
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro ⟨a, b⟩ hab
    rw [G.mem_interedges_iff] at hab
    refine ⟨![a, b], ?_, rfl⟩
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact hab.1
      · exact hab.2.1
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hab.2.2
      · exact hab.2.2.symm
      · exact (hij rfl).elim

private lemma clique_counting_tuples_base {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    {δ : ℝ} (V : Fin 2 → Finset α)
    (hdens : ∀ ⦃i j : Fin 2⦄, i ≠ j → δ ≤ G.edgeDensity (V i) (V j)) :
    cliqueCountingConst 2 δ * ∏ i, (#(V i) : ℝ) ≤
      (#((Fintype.piFinset V).filter fun f ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j)) : ℝ) := by
  rw [cliqueCountingConst_two, Fin.prod_univ_two, card_cliqueTuples_two]
  have hd : δ ≤ (G.edgeDensity (V 0) (V 1) : ℝ) := hdens (by decide)
  rw [edgeDensity_def] at hd
  push_cast at hd
  rcases eq_or_ne (#(V 0) * #(V 1) : ℝ) 0 with h0 | hne
  · rw [h0, mul_zero]
    positivity
  · have hpos : (0 : ℝ) < (#(V 0) : ℝ) * (#(V 1) : ℝ) :=
      lt_of_le_of_ne (by positivity) hne.symm
    exact (le_div_iff₀ hpos).1 hd

/-- **General `q`-clique counting lemma (tuple form).** For `2 ≤ q`, `0 < δ`, and
`0 < ε ≤ cliqueCountingEps q δ`, if `V : Fin q → Finset α` is a family of vertex sets whose
distinct pairs are `ε`-uniform in `G` with edge density at least `δ`, then at least
`cliqueCountingConst q δ * ∏ i, #(V i)` transversal tuples in `Fintype.piFinset V` have pairwise
adjacent entries in `G`. -/
theorem clique_counting_tuples {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    {q : ℕ} (hq : 2 ≤ q) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hε_le : ε ≤ cliqueCountingEps q δ) (V : Fin q → Finset α)
    (hunif : ∀ ⦃i j : Fin q⦄, i ≠ j → G.IsUniform ε (V i) (V j))
    (hdens : ∀ ⦃i j : Fin q⦄, i ≠ j → δ ≤ G.edgeDensity (V i) (V j)) :
    cliqueCountingConst q δ * ∏ i, (#(V i) : ℝ) ≤
      (#((Fintype.piFinset V).filter fun f ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j)) : ℝ) := by
  classical
  induction q, hq using Nat.le_induction generalizing δ ε with
  | base =>
    exact clique_counting_tuples_base G V hdens
  | succ k hk ih =>
    rw [cliqueCountingEps_succ hk] at hε_le
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hε_k : ε ≤ 1 / (2 * (k : ℝ)) := hε_le.trans (min_le_left _ _)
    have hε_δ2 : ε ≤ δ / 2 := (hε_le.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hε_rec : ε ≤ (δ / 4) * cliqueCountingEps k (δ / 2) :=
      (hε_le.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hε_δ : ε ≤ δ := by linarith
    have hkε : (k : ℝ) * ε ≤ 1 / 2 := by
      have h1 : 2 * (k : ℝ) * ε ≤ 1 := by
        rwa [le_div_iff₀' (by positivity)] at hε_k
      linarith
    have h4ε_le : 4 * ε / δ ≤ cliqueCountingEps k (δ / 2) := by
      rw [div_le_iff₀ hδ]
      linarith
    let B : Fin k → Finset α := fun j ↦ cliqueBadVertices G ε (V 0) (V j.succ)
    let S : Finset α := V 0 \ Finset.univ.biUnion B
    have hB_sub : Finset.univ.biUnion B ⊆ V 0 :=
      biUnion_subset.2 fun j _ ↦ filter_subset _ _
    have hB_card : (#(Finset.univ.biUnion B) : ℝ) ≤ (k : ℝ) * ε * #(V 0) := by
      have h1 : #(Finset.univ.biUnion B) ≤ ∑ j : Fin k, #(B j) := card_biUnion_le
      refine (Nat.cast_le.2 h1).trans ?_
      rw [Nat.cast_sum]
      calc ∑ j : Fin k, (#(B j) : ℝ)
          ≤ ∑ _j : Fin k, (#(V 0) : ℝ) * ε := by
            refine sum_le_sum fun j _ ↦ ?_
            exact card_cliqueBadVertices_le
              (hε_δ.trans (hdens (Fin.succ_ne_zero j).symm))
              (hunif (Fin.succ_ne_zero j).symm)
        _ = (k : ℝ) * ε * #(V 0) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hS_card : (1 / 2 : ℝ) * #(V 0) ≤ #S := by
      rw [card_sdiff_of_subset hB_sub, Nat.cast_sub (card_le_card hB_sub)]
      nlinarith
    let W : α → Fin k → Finset α := fun x j ↦ {y ∈ V j.succ | G.Adj x y}
    have hW_card : ∀ x ∈ S, ∀ j : Fin k, (δ / 2) * #(V j.succ) ≤ #(W x j) := by
      intro x hx j
      rw [mem_sdiff, mem_biUnion] at hx
      have hnot : x ∉ B j := fun hmem ↦ hx.2 ⟨j, mem_univ j, hmem⟩
      have hge : (G.edgeDensity (V 0) (V j.succ) - ε) * #(V j.succ) ≤ #(W x j) := by
        simpa [B, W, cliqueBadVertices, hx.1] using hnot
      have hd : δ / 2 ≤ (G.edgeDensity (V 0) (V j.succ) : ℝ) - ε := by
        have := hdens (Fin.succ_ne_zero j).symm
        linarith
      exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans hge
    have hper_x : ∀ x ∈ S,
        cliqueCountingConst k (δ / 2) * (δ / 2) ^ k * ∏ j : Fin k, (#(V j.succ) : ℝ) ≤
          (#((Fintype.piFinset (W x)).filter fun g ↦ ∀ i j, i ≠ j → G.Adj (g i) (g j)) : ℝ) := by
      intro x hx
      have hW_unif : ∀ ⦃i j : Fin k⦄, i ≠ j → G.IsUniform (4 * ε / δ) (W x i) (W x j) := by
        intro i j hij
        have heq : 2 * ε / (δ / 2) = 4 * ε / δ := by ring
        rw [← heq]
        exact (hunif (Fin.succ_injective k |>.ne hij)).subset
          (filter_subset _ _) (filter_subset _ _) (by positivity) hε_δ2
          (hW_card x hx i) (hW_card x hx j)
      have hW_dens : ∀ ⦃i j : Fin k⦄, i ≠ j → δ / 2 ≤ G.edgeDensity (W x i) (W x j) := by
        intro i j hij
        have hsub := edgeDensity_sub_le_of_isUniform (hunif (Fin.succ_injective k |>.ne hij))
          (filter_subset _ _) (filter_subset _ _) hε_δ2 (hW_card x hx i) (hW_card x hx j)
        have hd := hdens (Fin.succ_injective k |>.ne hij)
        linarith
      have hih := ih (by positivity : 0 < δ / 2) (by positivity : 0 < 4 * ε / δ) h4ε_le (W x)
        hW_unif hW_dens
      have hprod : (δ / 2) ^ k * ∏ j : Fin k, (#(V j.succ) : ℝ) ≤
          ∏ j : Fin k, (#(W x j) : ℝ) := by
        calc (δ / 2) ^ k * ∏ j : Fin k, (#(V j.succ) : ℝ)
            = ∏ j : Fin k, ((δ / 2) * #(V j.succ)) := by
              rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
          _ ≤ ∏ j : Fin k, (#(W x j) : ℝ) := by
              gcongr with j _
              exact hW_card x hx j
      have hc_pos : 0 ≤ cliqueCountingConst k (δ / 2) :=
        (cliqueCountingConst_pos hk (by positivity)).le
      calc cliqueCountingConst k (δ / 2) * (δ / 2) ^ k * ∏ j : Fin k, (#(V j.succ) : ℝ)
          = cliqueCountingConst k (δ / 2) * ((δ / 2) ^ k * ∏ j : Fin k, (#(V j.succ) : ℝ)) := by
            ring
        _ ≤ cliqueCountingConst k (δ / 2) * ∏ j : Fin k, (#(W x j) : ℝ) :=
            mul_le_mul_of_nonneg_left hprod hc_pos
        _ ≤ _ := hih
    have hsum_le : ∑ x ∈ S,
        #((Fintype.piFinset (W x)).filter fun g ↦ ∀ i j, i ≠ j → G.Adj (g i) (g j)) ≤
        #((Fintype.piFinset V).filter fun f ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j)) := by
      rw [← card_sigma]
      refine Finset.card_le_card_of_injOn (fun p ↦ Fin.cons p.1 p.2) ?_ ?_
      · rintro ⟨x, g⟩ hp
        rw [mem_coe, mem_sigma, mem_filter, Fintype.mem_piFinset] at hp
        rw [mem_coe, mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ Fin.cases (sdiff_subset hp.1) (fun j ↦ (mem_filter.1 (hp.2.1 j)).1) i, ?_⟩
        intro i j
        refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j <;> intro hij
        · exact (hij rfl).elim
        · exact (mem_filter.1 (hp.2.1 b)).2
        · exact (mem_filter.1 (hp.2.1 a)).2.symm
        · exact hp.2.2 a b (fun h ↦ hij (congrArg Fin.succ h))
      · rintro ⟨x₁, g₁⟩ _ ⟨x₂, g₂⟩ _ hEq
        have hx : x₁ = x₂ := by
          have := congrFun hEq 0
          simpa using this
        subst hx
        congr 1
        funext j
        have := congrFun hEq j.succ
        simpa using this
    have hconst_nn : 0 ≤ cliqueCountingConst k (δ / 2) * (δ / 2) ^ k *
        ∏ j : Fin k, (#(V j.succ) : ℝ) := by
      have hc : 0 ≤ cliqueCountingConst k (δ / 2) :=
        (cliqueCountingConst_pos hk (by positivity)).le
      have hprod_nn : 0 ≤ ∏ j : Fin k, (#(V j.succ) : ℝ) :=
        Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      exact mul_nonneg (mul_nonneg hc (by positivity)) hprod_nn
    rw [cliqueCountingConst_succ hk, Fin.prod_univ_succ]
    calc (1 / 2) * (δ / 2) ^ k * cliqueCountingConst k (δ / 2) *
          ((#(V 0) : ℝ) * ∏ j : Fin k, (#(V j.succ) : ℝ))
        = ((1 / 2) * #(V 0)) *
          (cliqueCountingConst k (δ / 2) * (δ / 2) ^ k * ∏ j : Fin k, (#(V j.succ) : ℝ)) := by
          ring
      _ ≤ (#S : ℝ) *
          (cliqueCountingConst k (δ / 2) * (δ / 2) ^ k * ∏ j : Fin k, (#(V j.succ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hS_card hconst_nn
      _ ≤ ∑ x ∈ S,
          (#((Fintype.piFinset (W x)).filter fun g ↦ ∀ i j, i ≠ j → G.Adj (g i) (g j)) : ℝ) := by
          rw [← nsmul_eq_mul]
          exact card_nsmul_le_sum S _ _ hper_x
      _ ≤ (#((Fintype.piFinset V).filter fun f ↦ ∀ i j, i ≠ j → G.Adj (f i) (f j)) : ℝ) := by
          exact_mod_cast hsum_le

/-- **General `q`-clique counting lemma.** For `2 ≤ q`, `0 < δ`, and
`0 < ε ≤ cliqueCountingEps q δ`, if `V : Fin q → Finset α` are pairwise disjoint vertex sets whose
distinct pairs are `ε`-uniform in `G` with edge density at least `δ`, then `G` contains at least
`cliqueCountingConst q δ * ∏ i, #(V i)` `q`-cliques. -/
theorem clique_counting {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {q : ℕ} (hq : 2 ≤ q) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hε_le : ε ≤ cliqueCountingEps q δ) {V : Fin q → Finset α}
    (hdisj : Pairwise (Disjoint on V))
    (hunif : ∀ ⦃i j : Fin q⦄, i ≠ j → G.IsUniform ε (V i) (V j))
    (hdens : ∀ ⦃i j : Fin q⦄, i ≠ j → δ ≤ G.edgeDensity (V i) (V j)) :
    cliqueCountingConst q δ * ∏ i, (#(V i) : ℝ) ≤ (#(G.cliqueFinset q) : ℝ) := by
  refine (clique_counting_tuples G hq hδ hε hε_le V hunif hdens).trans ?_
  rw [Nat.cast_le]
  refine Finset.card_le_card_of_injOn (fun f ↦ Finset.univ.image f) ?_ ?_
  · intro f hf
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hf
    rw [mem_coe, mem_cliqueFinset_iff]
    have hinj : Injective f := fun i j hij ↦ by
      by_contra hne
      exact G.ne_of_adj (hf.2 i j hne) hij
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [mem_coe, mem_image] at hx hy
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨j, -, rfl⟩ := hy
      exact hf.2 i j fun h ↦ hxy (congrArg f h)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro f₁ hf₁ f₂ hf₂ hEq
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hf₁ hf₂
    dsimp only at hEq
    funext i
    have hmem : f₁ i ∈ Finset.univ.image f₂ := hEq ▸ mem_image_of_mem f₁ (mem_univ i)
    obtain ⟨j, -, hj⟩ := mem_image.1 hmem
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hne) (hf₁.1 i) (hj ▸ hf₂.1 j)
    subst hij
    exact hj.symm

end CliqueCounting

/-! ### Section 3: General Edge-Loss Bound and `q`-Clique Removal Lemma -/

section CliqueRemoval

private lemma unreduced_edges_subset_general {α 𝕜 : Type*} [DecidableEq α]
    [Field 𝕜] [LinearOrder 𝕜]
    {G : SimpleGraph α} [DecidableRel G.Adj] {A : Finset α} {P : Finpartition A} {ε' δ : 𝕜} :
    (A ×ˢ A).filter (fun (x, y) ↦ G.Adj x y ∧ ¬(G.regularityReduced P ε' δ).Adj x y) ⊆
      (P.nonUniforms G ε').biUnion (fun (U, V) ↦ U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G δ).biUnion fun (U, V) ↦ G.interedges U V := by
  rintro ⟨x, y⟩
  simp only [mem_filter, regularityReduced_adj, not_and, not_exists, not_le, mem_biUnion,
    mem_union, mem_product, Prod.exists, mem_offDiag, and_imp, or_assoc, and_assoc,
    P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨V, hV, hy⟩ := P.exists_mem hy
  obtain rfl | hUV := eq_or_ne U V
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases hunif : G.IsUniform ε' U V
  · exact Or.inr (Or.inr ⟨U, V, hU, hV, hUV, h' _ hU _ hV hx hy hUV hunif, hx, hy, h⟩)
  · exact Or.inl ⟨U, V, hU, hV, hUV, hunif, hx, hy⟩

/-- **Strict quantitative edge-loss bound for `G.regularityReduced P ε' (ε / 4)`.** On a nonempty
finite vertex set `V`, if `P` is an `ε'`-uniform equipartition of `univ` with `0 < ε' ≤ ε / 8` and
`4 / ε ≤ #P.parts`, then fewer than `ε * |V|^2` edges of `G` are deleted in
`G.regularityReduced P ε' (ε / 4)`. -/
theorem regularityReduced_edges_card_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : Finpartition (univ : Finset V)}
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hε'_le : ε' ≤ ε / 8)
    (hP : P.IsEquipartition) (hPε' : P.IsUniform G ε') (hP' : 4 / ε ≤ #P.parts) :
    (#G.edgeFinset - #(G.regularityReduced P ε' (ε / 4)).edgeFinset : ℝ) <
      ε * (Fintype.card V : ℝ) ^ 2 := by
  let A := (P.nonUniforms G ε').biUnion fun (U, W) ↦ U ×ˢ W
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G (ε / 4)).biUnion fun (U, W) ↦ G.interedges U W
  have h2 : 2 * (#G.edgeFinset - #(G.regularityReduced P ε' (ε / 4)).edgeFinset : ℝ) <
      2 * ε * (Fintype.card V : ℝ) ^ 2 := by
    calc 2 * (#G.edgeFinset - #(G.regularityReduced P ε' (ε / 4)).edgeFinset : ℝ)
        = (#((univ ×ˢ univ).filter fun (x, y) ↦
            G.Adj x y ∧ ¬(G.regularityReduced P ε' (ε / 4)).Adj x y) : ℝ) := by
          rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
          · norm_cast
            rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
          · gcongr with xy _
            exact fun hxy ↦ regularityReduced_le hxy
      _ ≤ #(A ∪ B ∪ C) := by gcongr; exact unreduced_edges_subset_general
      _ ≤ #(A ∪ B) + #C := mod_cast card_union_le _ _
      _ ≤ #A + #B + #C := by gcongr; exact mod_cast card_union_le _ _
      _ < 4 * ε' * (Fintype.card V : ℝ) ^ 2 + #B + #C := by
          gcongr
          simpa [A, card_univ] using hP.sum_nonUniforms_lt univ_nonempty hε' hPε'
      _ ≤ 4 * (ε / 8) * (Fintype.card V : ℝ) ^ 2 +
            ε / 2 * (Fintype.card V : ℝ) ^ 2 +
            4 * (ε / 4) * (Fintype.card V : ℝ) ^ 2 := by
          gcongr
          · simpa [B, card_univ] using hP.card_biUnion_offDiag_le hε hP'
          · simpa [C, card_univ] using
              hP.card_interedges_sparsePairs_le (G := G) (ε := ε / 4) (by positivity)
      _ = 2 * ε * (Fintype.card V : ℝ) ^ 2 := by ring
  linarith

private lemma nat_lt_two_mul_mul_div {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) : n < 2 * k * (n / k) := by
  rw [mul_assoc, two_mul, ← add_lt_add_iff_right (n % k), add_right_comm, add_assoc,
    Nat.mod_add_div n k, add_comm, add_lt_add_iff_right]
  apply (Nat.mod_lt n hk).trans_le
  simpa using Nat.mul_le_mul_left k ((Nat.one_le_div_iff hk).2 hn)

private lemma card_part_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (univ : Finset V)} {M : ℕ}
    (hP₁ : P.IsEquipartition) (hP₃ : #P.parts ≤ M) {s : Finset V} (hs : s ∈ P.parts) :
    (Fintype.card V : ℝ) / (2 * (M : ℝ)) ≤ #s := by
  cases isEmpty_or_nonempty V
  · simp [Fintype.card_eq_zero]
  have hP_pos : 0 < #P.parts := Finset.Nonempty.card_pos ⟨_, hs⟩
  calc (Fintype.card V : ℝ) / (2 * (M : ℝ))
      ≤ (Fintype.card V : ℝ) / (2 * (#P.parts : ℝ)) := by gcongr
    _ ≤ ↑(Fintype.card V / #P.parts) :=
        (div_le_iff₀' (by positivity)).2 <|
          mod_cast (nat_lt_two_mul_mul_div hP_pos P.card_parts_le_card).le
    _ ≤ (#s : ℝ) := mod_cast hP₁.average_le_card_part hs

/-- Explicit constant for the general `q`-clique removal lemma.
For `2 ≤ q` and `0 < ε`, `cliqueRemovalBound q ε` is strictly positive and depends only on `q` and
`ε` (through `SzemerediRegularity.bound`, `cliqueCountingEps`, and `cliqueCountingConst`). -/
noncomputable def cliqueRemovalBound (q : ℕ) (ε : ℝ) : ℝ :=
  min (2 * (⌈4 / ε⌉₊ : ℝ) ^ q)⁻¹
    (cliqueCountingConst q (min (ε / 4) 1) /
      (2 * (SzemerediRegularity.bound
        (min (ε / 8) (cliqueCountingEps q (min (ε / 4) 1))) ⌈4 / ε⌉₊ : ℝ)) ^ q)

/-- Definitional unfolding of `SimpleGraph.cliqueRemovalBound`. -/
theorem cliqueRemovalBound_def (q : ℕ) (ε : ℝ) :
    cliqueRemovalBound q ε =
      min (2 * (⌈4 / ε⌉₊ : ℝ) ^ q)⁻¹
        (cliqueCountingConst q (min (ε / 4) 1) /
          (2 * (SzemerediRegularity.bound
            (min (ε / 8) (cliqueCountingEps q (min (ε / 4) 1))) ⌈4 / ε⌉₊ : ℝ)) ^ q) := rfl

/-- For `2 ≤ q` and `0 < ε`, `SimpleGraph.cliqueRemovalBound q ε` is strictly positive. -/
theorem cliqueRemovalBound_pos {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    0 < cliqueRemovalBound q ε := by
  rw [cliqueRemovalBound_def]
  have hδ₀ : 0 < min (ε / 4) 1 := lt_min (by positivity) zero_lt_one
  have hl : 0 < ⌈4 / ε⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hc : 0 < cliqueCountingConst q (min (ε / 4) 1) := cliqueCountingConst_pos hq hδ₀
  have hM : 0 < SzemerediRegularity.bound
      (min (ε / 8) (cliqueCountingEps q (min (ε / 4) 1))) ⌈4 / ε⌉₊ :=
    SzemerediRegularity.bound_pos _ _
  exact lt_min (by positivity) (by positivity)

/-- **General `q`-Clique Removal Lemma.** For `2 ≤ q` and `0 < ε`, any finite simple graph `G` on
`V` with strictly fewer than `cliqueRemovalBound q ε * |V|^q` `q`-cliques admits a `q`-clique-free
subgraph `G' ≤ G` obtained by removing fewer than `ε * |V|^2` edges. -/
theorem clique_removal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hG : (#(G.cliqueFinset q) : ℝ) < cliqueRemovalBound q ε * (Fintype.card V : ℝ) ^ q) :
    ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
      (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 ∧ G'.CliqueFree q := by
  have hV_pos : 0 < Fintype.card V := by
    by_contra h0
    have hcard : Fintype.card V = 0 := Nat.eq_zero_of_not_pos h0
    have hq0 : q ≠ 0 := by omega
    rw [hcard, Nat.cast_zero, zero_pow hq0, mul_zero] at hG
    exact (Nat.cast_nonneg _).not_gt hG
  have : Nonempty V := Fintype.card_pos_iff.1 hV_pos
  let δ₀ : ℝ := min (ε / 4) 1
  let ε' : ℝ := min (ε / 8) (cliqueCountingEps q δ₀)
  let l : ℕ := ⌈4 / ε⌉₊
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) zero_lt_one
  have hε' : 0 < ε' := lt_min (by positivity) (cliqueCountingEps_pos hq hδ₀)
  have hl_pos : 0 < l := Nat.ceil_pos.2 (by positivity)
  rcases lt_or_ge (Fintype.card V) l with hlt | hl'
  · by_cases hfree : G.CliqueFree q
    · refine ⟨G, le_rfl, inferInstance, ?_, hfree⟩
      rw [sub_self]
      positivity
    · exfalso
      have hne : (G.cliqueFinset q).Nonempty := by
        rw [← ne_empty_iff_nonempty]
        intro hemp
        exact hfree (G.cliqueFinset_eq_empty_iff.1 hemp)
      have h1 : (1 : ℝ) ≤ #(G.cliqueFinset q) := by exact_mod_cast hne.card_pos
      have hle_l : (Fintype.card V : ℝ) ≤ l := Nat.cast_le.2 hlt.le
      have hcr_pos : 0 ≤ cliqueRemovalBound q ε := (cliqueRemovalBound_pos hq hε).le
      have hbound : cliqueRemovalBound q ε * (Fintype.card V : ℝ) ^ q < 1 := by
        calc cliqueRemovalBound q ε * (Fintype.card V : ℝ) ^ q
            ≤ cliqueRemovalBound q ε * (l : ℝ) ^ q := by gcongr
          _ ≤ (2 * (l : ℝ) ^ q)⁻¹ * (l : ℝ) ^ q := by
              gcongr
              exact min_le_left _ _
          _ = 2⁻¹ := by
              rw [mul_inv, inv_mul_cancel_right₀ (by positivity)]
          _ < 1 := by norm_num
      linarith
  · obtain ⟨P, hP₁, hP₂, hP₃, hP₄⟩ := szemeredi_regularity G hε' hl'
    let G' : SimpleGraph V := G.regularityReduced P ε' (ε / 4)
    have hP_parts : 4 / ε ≤ #P.parts := (Nat.le_ceil (4 / ε)).trans (Nat.cast_le.2 hP₂)
    have hedges : (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (Fintype.card V : ℝ) ^ 2 :=
      regularityReduced_edges_card_lt hε hε' (min_le_left _ _) hP₁ hP₄ hP_parts
    refine ⟨G', regularityReduced_le, inferInstance, hedges, ?_⟩
    intro t ht
    let e : Fin q ≃ t := (t.equivFinOfCardEq ht.card_eq).symm
    let v : Fin q → V := fun i ↦ (e i : V)
    let U : Fin q → Finset V := fun i ↦ P.part (v i)
    have hv_mem : ∀ i, v i ∈ t := fun i ↦ (e i).property
    have hv_inj : Injective v := Subtype.coe_injective.comp e.injective
    have hU_mem : ∀ i, U i ∈ P.parts := fun i ↦ P.part_mem.2 (mem_univ (v i))
    have hv_U : ∀ i, v i ∈ U i := fun i ↦ P.mem_part (mem_univ (v i))
    have hpair : ∀ ⦃i j : Fin q⦄, i ≠ j →
        U i ≠ U j ∧ G.IsUniform ε' (U i) (U j) ∧ (ε / 4 : ℝ) ≤ G.edgeDensity (U i) (U j) := by
      intro i j hij
      have hadj : G'.Adj (v i) (v j) := ht.isClique (hv_mem i) (hv_mem j) (hv_inj.ne hij)
      obtain ⟨-, A, hA, B, hB, hviA, hvjB, hAB, hunif, hdens⟩ := hadj
      have hAi : A = U i := P.disjoint.elim_finset hA (hU_mem i) (v i) hviA (hv_U i)
      have hBj : B = U j := P.disjoint.elim_finset hB (hU_mem j) (v j) hvjB (hv_U j)
      subst hAi hBj
      exact ⟨hAB, hunif, hdens⟩
    have hdisj : Pairwise (Disjoint on U) := fun i j hij ↦
      P.disjoint (hU_mem i) (hU_mem j) (hpair hij).1
    have hunif : ∀ ⦃i j : Fin q⦄, i ≠ j → G.IsUniform ε' (U i) (U j) :=
      fun _ _ hij ↦ (hpair hij).2.1
    have hdens : ∀ ⦃i j : Fin q⦄, i ≠ j → δ₀ ≤ G.edgeDensity (U i) (U j) :=
      fun _ _ hij ↦ (min_le_left _ _).trans (hpair hij).2.2
    have hcount := clique_counting G hq hδ₀ hε' (min_le_right _ _) hdisj hunif hdens
    let M : ℕ := SzemerediRegularity.bound ε' l
    have hM_pos : 0 < M := SzemerediRegularity.bound_pos _ _
    have hprod_bound : ((Fintype.card V : ℝ) / (2 * (M : ℝ))) ^ q ≤ ∏ i : Fin q, (#(U i) : ℝ) := by
      calc ((Fintype.card V : ℝ) / (2 * (M : ℝ))) ^ q
          = ∏ _i : Fin q, ((Fintype.card V : ℝ) / (2 * (M : ℝ))) := by
            rw [prod_const, card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin q, (#(U i) : ℝ) := by
            gcongr with i _
            exact card_part_lower_bound hP₁ hP₃ (hU_mem i)
    have hc_nn : 0 ≤ cliqueCountingConst q δ₀ := (cliqueCountingConst_pos hq hδ₀).le
    have hlower : cliqueRemovalBound q ε * (Fintype.card V : ℝ) ^ q ≤
        (#(G.cliqueFinset q) : ℝ) := by
      calc cliqueRemovalBound q ε * (Fintype.card V : ℝ) ^ q
          ≤ (cliqueCountingConst q δ₀ / (2 * (M : ℝ)) ^ q) * (Fintype.card V : ℝ) ^ q := by
            gcongr
            exact min_le_right _ _
        _ = cliqueCountingConst q δ₀ * ((Fintype.card V : ℝ) / (2 * (M : ℝ))) ^ q := by
            rw [div_pow]; ring
        _ ≤ cliqueCountingConst q δ₀ * ∏ i : Fin q, (#(U i) : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_bound hc_nn
        _ ≤ (#(G.cliqueFinset q) : ℝ) := hcount
    exact hG.not_ge hlower

/-- **General `q`-Clique Removal Lemma (`ε`–`δ` form).** For every `2 ≤ q` and `0 < ε`, there
exists `δ > 0` such that any finite simple graph `G` with at most `δ * |V|^q` `q`-cliques can be
made `q`-clique-free by deleting at most `ε * |V|^2` edges. -/
theorem exists_cliqueFree_subgraph_of_card_cliqueFinset_le.{u} {q : ℕ} (hq : 2 ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      (#(G.cliqueFinset q) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ q →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          (#G.edgeFinset - #G'.edgeFinset : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
            G'.CliqueFree q := by
  refine ⟨cliqueRemovalBound q ε / 2, by linarith [cliqueRemovalBound_pos hq hε], ?_⟩
  intro V _ _ G _ hle
  cases isEmpty_or_nonempty V
  · refine ⟨G, le_rfl, inferInstance, by simp, ?_⟩
    intro t ht
    have hcard : #t = q := ht.card_eq
    have hne : t.Nonempty := card_pos.1 (by omega : 0 < #t)
    exact (IsEmpty.false hne.choose).elim
  · have hV : (0 : ℝ) < (Fintype.card V : ℝ) ^ q :=
      pow_pos (Nat.cast_pos.2 Fintype.card_pos) q
    have hlt : (#(G.cliqueFinset q) : ℝ) < cliqueRemovalBound q ε * (Fintype.card V : ℝ) ^ q :=
      hle.trans_lt (mul_lt_mul_of_pos_right
        (half_lt_self (cliqueRemovalBound_pos hq hε)) hV)
    obtain ⟨G', hG'le, hdec, hedges, hfree⟩ := clique_removal G hq hε hlt
    exact ⟨G', hG'le, hdec, hedges.le, hfree⟩

end CliqueRemoval

/-! ### Section 4: Non-Vacuity and Positivity Witnesses -/

section Witnesses

/-- Non-vacuity witness: the complete graph `K₄` on `Fin 4` is not `4`-clique-free. -/
theorem not_cliqueFree_top_fin_four : ¬(⊤ : SimpleGraph (Fin 4)).CliqueFree 4 := by
  intro hfree
  exact hfree Finset.univ ⟨fun _ _ _ _ hne ↦ hne, by simp⟩

/-- Non-vacuity witness: the edgeless graph on `Fin 4` is `4`-clique-free. -/
theorem cliqueFree_bot_fin_four : (⊥ : SimpleGraph (Fin 4)).CliqueFree 4 := by
  intro t ht
  have hcard : #t = 4 := ht.card_eq
  have h1 : 1 < #t := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
  exact ht.isClique ha hb hab

/-- Concrete positivity witness: `cliqueRemovalBound 4 ε` is strictly positive for all `0 < ε`. -/
theorem cliqueRemovalBound_four_pos {ε : ℝ} (hε : 0 < ε) : 0 < cliqueRemovalBound 4 ε :=
  cliqueRemovalBound_pos (by decide) hε

end Witnesses

end SimpleGraph
