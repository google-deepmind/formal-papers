module

public import PaperLib.Combinatorics.Hypergraph.LinearExpansionEmbed

import PaperLib.Combinatorics.Hypergraph.LinearTuran
import PaperLib.Combinatorics.SpectralGraph.SpectralStability
import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Spectral Turán Bounds for Linear Uniform Hypergraphs Avoiding Clique Expansions

This module establishes the asymptotic spectral Turán bound for the primal `2`-section and the
adjacency tensor of linear `r`-uniform hypergraphs (`3 ≤ r`) avoiding the `r`-uniform clique
expansion `K_{r + 1}^+`.

## Main results

- `PaperLib.UniformHypergraph.primalGraph_adjSpectralRadius_le_of_not_embeds_expansion_top`:
  for every `r ≥ 3`, there exists `N : ℕ` such that every linear `r`-uniform hypergraph `H` on
  at least `N` vertices not embedding `K_{r + 1}^+` satisfies
  $\rho(G_2(H)) \le (1 - 1 / r) |V|$.
- `PaperLib.UniformHypergraph.spectralRadius_le_card_div_of_not_embeds_expansion_top`:
  combining the primal-graph bound with
  `PaperLib.UniformHypergraph.spectralRadius_le_primalGraph_div` yields $\rho(H) \le |V| / r$ for
  $|V| \ge N$.

## References

- G. Gao, A. Chang, and Y. Hou, *Spectral radius on linear $r$-graphs without expanded
  $K_{r+1}$*, SIAM J. Discrete Math. 36 (2022), no. 2, 1000–1011.
* Jiang Zhou, Changjiang Bu, *Spectral characterizations of local structures of graphs and
  hypergraphs*, arXiv:2512.00896 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph
open scoped Matrix symmDiff

namespace PaperLib.UniformHypergraph

/-! ### 1. Chromatic Number, Pushforward Transfer, and Partition Helpers -/

section Helpers

private lemma chromaticNumber_completeEquipartiteGraph_succ (r t : ℕ) (ht : 0 < t) :
    (SimpleGraph.completeEquipartiteGraph (r + 1) t).chromaticNumber = (r + 1 : ℕ) := by
  refine le_antisymm SimpleGraph.completeEquipartiteGraph_colorable.chromaticNumber_le ?_
  by_contra hlt; push Not at hlt
  have hle : (SimpleGraph.completeEquipartiteGraph (r + 1) t).chromaticNumber ≤ (r : ℕ) := by
    cases h : (SimpleGraph.completeEquipartiteGraph (r + 1) t).chromaticNumber with
    | top => rw [h] at hlt; exact (not_top_lt hlt).elim
    | coe k => rw [h] at hlt; exact_mod_cast Nat.le_of_lt_succ (Nat.cast_lt.mp hlt)
  obtain ⟨col⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  have hinj : Function.Injective fun i : Fin (r + 1) ↦ col (i, ⟨0, ht⟩) := fun i j hij ↦ by
    by_contra hne; exact col.valid (SimpleGraph.completeEquipartiteGraph_adj.mpr hne) hij
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard; omega

private def primalGraphIsoMapEquiv {U V : Type*} {r : ℕ}
    (φ : U ≃ V) (H : UniformHypergraph r U) : H.primalGraph ≃g (H.mapEquiv φ).primalGraph where
  toEquiv := φ
  map_rel_iff' := fun {u v} ↦ by
    simp only [primalGraph_adj, φ.injective.ne_iff]; constructor
    · rintro ⟨huv, e, he, hu, hv⟩
      exact ⟨huv, e.map φ.symm.toEmbedding, mem_mapEquiv_edges_iff.mp he,
        mem_map.mpr ⟨φ u, hu, by simp⟩, mem_map.mpr ⟨φ v, hv, by simp⟩⟩
    · rintro ⟨huv, e, he, hu, hv⟩
      exact ⟨huv, e.map φ.toEmbedding, map_mem_mapEquiv_edges_iff.mpr he,
        mem_map.mpr ⟨u, hu, rfl⟩, mem_map.mpr ⟨v, hv, rfl⟩⟩

private lemma embeds_of_embeds_mapEquiv {W U V : Type*} [DecidableEq U] [DecidableEq V] {r : ℕ}
    {F : UniformHypergraph r W} {H : UniformHypergraph r U} {φ : U ≃ V}
    (h : F.Embeds (H.mapEquiv φ)) : F.Embeds H := by
  rcases embeds_iff.mp h with ⟨f, hf⟩
  have hsymm : (H.mapEquiv φ).IsEmbed H φ.symm :=
    isEmbed_iff.mpr ⟨φ.symm.injective, isHom_iff.mpr fun e he ↦ by
      have himg : e.image φ.symm = e.map φ.symm.toEmbedding := by
        ext x; simp only [mem_image, mem_map, Equiv.coe_toEmbedding]
      rw [himg]; exact mem_mapEquiv_edges_iff.mp he⟩
  exact (hsymm.comp hf).embeds

private def cutGraph {V : Type*} {r : ℕ} (c : V → Fin r) : SimpleGraph V where
  Adj u v := c u ≠ c v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelCutGraph {V : Type*} {r : ℕ} (c : V → Fin r) :
    DecidableRel (cutGraph c).Adj := fun u v ↦ inferInstanceAs (Decidable (c u ≠ c v))

private def colorPart {n r : ℕ} (c : Fin n → Fin r) (i : Fin r) : Finset (Fin n) :=
  univ.filter fun v ↦ c v = i

private def missCross {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u ↦ c u ≠ c v ∧ ¬ G.Adj v u

private noncomputable def badSet {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (γ : ℝ) : Finset (Fin n) :=
  univ.filter fun v ↦ γ * (n : ℝ) ≤ (#(missCross G c v) : ℝ)

private noncomputable def sharpBadSet {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin n → Fin r) (γ : ℝ) : Finset (Fin n) :=
  univ.filter fun w ↦ ∃ j : Fin r, j ≠ c w ∧
    (n : ℝ) / (4 * (r : ℝ)) ≤ (#((colorPart c j \ badSet G c γ).filter fun u ↦ ¬ G.Adj w u) : ℝ)

private lemma sum_card_missCross_eq_two_mul_sdiff {n r : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n → Fin r) :
    ∑ v : Fin n, #(missCross G c v) = 2 * #((cutGraph c).edgeFinset \ G.edgeFinset) := by
  let M : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ c u ≠ c v ∧ ¬ G.Adj u v
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h ↦ h2 h.symm⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩ }
  have : DecidableRel M.Adj := fun u v ↦ inferInstanceAs (Decidable (c u ≠ c v ∧ ¬ G.Adj u v))
  have hnb : ∀ v : Fin n, missCross G c v = M.neighborFinset v := fun v ↦ by
    ext u
    simp only [missCross, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset, M,
      ne_comm]
  have hedge : M.edgeFinset = (cutGraph c).edgeFinset \ G.edgeFinset := by
    ext e; induction e using Sym2.ind with
    | _ u v => simp only [mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl
  calc
    ∑ v : Fin n, #(missCross G c v) = ∑ v : Fin n, M.degree v :=
      sum_congr rfl fun v _ ↦ by rw [hnb v, SimpleGraph.card_neighborFinset_eq_degree]
    _ = 2 * #M.edgeFinset := M.sum_degrees_eq_twice_card_edges
    _ = 2 * #((cutGraph c).edgeFinset \ G.edgeFinset) := by rw [hedge]

private lemma card_sdiff_ge_sub_real {α : Type*} [DecidableEq α] (A B : Finset α) :
    (#A : ℝ) - (#B : ℝ) ≤ (#(A \ B) : ℝ) := by
  have hnat : #A ≤ #(A \ B) + #B := by
    have h1 := card_sdiff_add_card_inter A B
    have h2 : #(A ∩ B) ≤ #B := card_le_card inter_subset_right
    omega
  have hreal : (#A : ℝ) ≤ (#(A \ B) : ℝ) + (#B : ℝ) := by exact_mod_cast hnat
  linarith only [hreal]

private lemma sum_le_card_real {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s, f x ≤ 1) : ∑ x ∈ s, f x ≤ (#s : ℝ) := by
  have h : ∑ x ∈ s, f x ≤ ∑ _x ∈ s, (1 : ℝ) := sum_le_sum hf
  rw [sum_const, nsmul_eq_mul, mul_one] at h; exact h

private lemma sum_prod_filter_eq_sum_mul {n : ℕ} (X : Finset (Fin n)) (P : Fin n → Fin n → Prop)
    [∀ w u, Decidable (P w u)] (y : Fin n → ℝ) :
    ∑ p ∈ univ.filter fun p : Fin n × Fin n ↦ p.1 ∈ X ∧ P p.1 p.2, y p.1 * y p.2 =
      ∑ w ∈ X, y w * ∑ u ∈ univ.filter fun u : Fin n ↦ P w u, y u := by
  rw [sum_filter, Fintype.sum_prod_type]
  have hinner : ∀ w : Fin n, (∑ u : Fin n, if w ∈ X ∧ P w u then y w * y u else 0) =
      if w ∈ X then y w * ∑ u ∈ univ.filter (P w), y u else 0 := fun w ↦ by
    by_cases hw : w ∈ X
    · simp only [hw, true_and, ↓reduceIte]; rw [mul_sum, ← sum_filter]
    · simp [hw]
  rw [sum_congr rfl fun w _ ↦ hinner w, ← sum_filter, filter_mem_eq_inter, univ_inter]

private lemma sum_prod_swap_eq {n : ℕ} (P : Fin n → Fin n → Prop) [∀ w u, Decidable (P w u)]
    (y : Fin n → ℝ) :
    ∑ p ∈ univ.filter fun p : Fin n × Fin n ↦ P p.2 p.1, y p.1 * y p.2 =
      ∑ p ∈ univ.filter fun p : Fin n × Fin n ↦ P p.1 p.2, y p.1 * y p.2 :=
  Finset.sum_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun q hq ↦ ⟨(q.2, q.1), by simpa using hq, Prod.ext rfl rfl⟩)
    (fun _ _ ↦ by ring)

end Helpers

/-! ### 2. Internal Degree, Eigenvector Lower Bound, and Quadratic-Form Contradiction -/

section CoreSteps

private lemma internal_degree_lt_of_not_embeds {n r : ℕ} (hr : 3 ≤ r)
    {H : UniformHypergraph r (Fin n)} (hlin : H.IsLinear)
    (hfree : ¬ (graphExpansion (⊤ : SimpleGraph (Fin (r + 1))) r (by omega)).Embeds H)
    (c : Fin n → Fin r)
    (hc_max : ∀ (v : Fin n) (j : Fin r),
      #(H.primalGraph.neighborFinset v ∩ colorPart c (c v)) ≤
        #(H.primalGraph.neighborFinset v ∩ colorPart c j))
    {β γ : ℝ} (hB_card : (#(badSet H.primalGraph c γ) : ℝ) ≤ (1 / 10 : ℝ) * β * (n : ℝ))
    (hfloor : ((r * ⌊γ * (n : ℝ)⌋₊ + (r + 1) ^ 5 : ℕ) : ℝ) < (9 / 10 : ℝ) * β * (n : ℝ))
    (w : Fin n) : (#(H.primalGraph.neighborFinset w ∩ colorPart c (c w)) : ℝ) < β * (n : ℝ) := by
  by_contra hge; push Not at hge
  let D : Fin (r + 1 - 1) → Finset (Fin n) :=
    fun j ↦ (H.primalGraph.neighborFinset w ∩ colorPart c j) \ badSet H.primalGraph c γ
  have hD_core : ∀ (i : Fin (r + 1 - 1)) (a : Fin 1) (z : Fin n), z ∈ D i →
      H.primalGraph.Adj ((fun _ : Fin 1 ↦ w) a) z := fun i _ z hz ↦
    (SimpleGraph.mem_neighborFinset H.primalGraph w z).mp (mem_inter.mp (mem_sdiff.mp hz).1).1
  have hD_miss : ∀ (i j : Fin (r + 1 - 1)), i < j → ∀ z ∈ D i,
      #((D j).filter fun u ↦ ¬ H.primalGraph.Adj z u) ≤ ⌊γ * (n : ℝ)⌋₊ := fun i j hij z hz ↦ by
    have hzB : z ∉ badSet H.primalGraph c γ := (mem_sdiff.mp hz).2
    have hcz : c z = i := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp hz).1).2).2
    have hsub : (D j).filter (fun u ↦ ¬ H.primalGraph.Adj z u) ⊆ missCross H.primalGraph c z :=
      fun u hu ↦ by
        rcases mem_filter.mp hu with ⟨huD, hna⟩
        have hcu : c u = j := (mem_filter.mp (mem_inter.mp (mem_sdiff.mp huD).1).2).2
        exact mem_filter.mpr ⟨mem_univ u, by rw [hcu, hcz]; exact hij.ne', hna⟩
    have hlt : (#(missCross H.primalGraph c z) : ℝ) < γ * (n : ℝ) := by
      by_contra h; push Not at h; exact hzB (mem_filter.mpr ⟨mem_univ z, h⟩)
    exact (card_le_card hsub).trans (Nat.le_floor hlt.le)
  have hD_card : ∀ i : Fin (r + 1 - 1), r * ⌊γ * (n : ℝ)⌋₊ + (r + 1) ^ 5 < #(D i) := fun i ↦ by
    have hdeg_i : β * (n : ℝ) ≤ (#(H.primalGraph.neighborFinset w ∩ colorPart c i) : ℝ) :=
      hge.trans (Nat.cast_le.mpr (hc_max w i))
    have hsdiff := card_sdiff_ge_sub_real (H.primalGraph.neighborFinset w ∩ colorPart c i)
      (badSet H.primalGraph c γ)
    exact_mod_cast (by linarith only [hdeg_i, hsdiff, hB_card, hfloor] :
      ((r * ⌊γ * (n : ℝ)⌋₊ + (r + 1) ^ 5 : ℕ) : ℝ) < (#(D i) : ℝ))
  exact hfree (embeds_expansionHypergraph_top_of_dense_parts (m := 1) (by omega) (by omega) hlin
    (fun _ : Fin 1 ↦ w) (fun a b _ ↦ Subsingleton.elim a b)
    (fun a b hab ↦ (hab (Subsingleton.elim a b)).elim)
    (fun a₁ b₁ _ _ h ↦ (lt_irrefl _ (Subsingleton.elim a₁ b₁ ▸ h)).elim)
    (fun a b _ h ↦ (lt_irrefl _ (Subsingleton.elim a b ▸ h)).elim)
    D hD_core hD_miss hD_card)

private lemma exists_normalized_perron_eigenvector {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ (y : Fin n → ℝ) (vStar : Fin n),
      (∀ v, 0 ≤ y v ∧ y v ≤ 1) ∧ y vStar = 1 ∧ 0 < y ⬝ᵥ y ∧
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = G.adjSpectralRadius * (y ⬝ᵥ y) ∧
      ∀ v : Fin n, G.adjSpectralRadius * y v = ∑ u ∈ G.neighborFinset v, y u := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨y₀, hy₀_nn, hy₀_unit, hy₀_eig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨vStar, _, hvStar_max⟩ := Finset.exists_max_image (univ : Finset (Fin n)) y₀ univ_nonempty
  have hy₀_pos : 0 < y₀ vStar := by
    by_contra hle; push Not at hle
    have hzero : ∀ v : Fin n, y₀ v = 0 := fun v ↦
      le_antisymm ((hvStar_max v (mem_univ v)).trans hle) (hy₀_nn v)
    have hdot : y₀ ⬝ᵥ y₀ = 0 := by simp [dotProduct, hzero]
    linarith only [hy₀_unit, hdot]
  let y : Fin n → ℝ := fun v ↦ y₀ v / y₀ vStar
  have hy_nn : ∀ v, 0 ≤ y v := fun v ↦ div_nonneg (hy₀_nn v) hy₀_pos.le
  have hy_le_one : ∀ v, y v ≤ 1 := fun v ↦ (div_le_one hy₀_pos).mpr (hvStar_max v (mem_univ v))
  have hy_vStar : y vStar = 1 := div_self hy₀_pos.ne'
  have hy_dot_pos : 0 < y ⬝ᵥ y := by
    have h1 := single_le_sum (f := fun v ↦ y v * y v)
      (fun v _ ↦ mul_nonneg (hy_nn v) (hy_nn v)) (mem_univ vStar)
    rw [hy_vStar, mul_one] at h1; change 0 < ∑ v : Fin n, y v * y v; linarith only [h1]
  have hy_mulVec : G.adjMatrix ℝ *ᵥ y = G.adjSpectralRadius • y := by
    rw [show y = (y₀ vStar)⁻¹ • y₀ by ext v; simp [y, div_eq_inv_mul],
      Matrix.mulVec_smul, hy₀_eig, smul_comm]
  have hy_eig : ∀ v : Fin n, G.adjSpectralRadius * y v = ∑ u ∈ G.neighborFinset v, y u := fun v ↦ by
    have hv := congr_fun hy_mulVec v
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hv; rw [← hv]
    have hterm : ∀ u : Fin n, G.adjMatrix ℝ v u * y u = if u ∈ G.neighborFinset v then y u else 0 :=
      fun u ↦ by simp only [SimpleGraph.adjMatrix_apply,
        SimpleGraph.mem_neighborFinset]; split_ifs <;> ring
    rw [sum_congr rfl fun u _ ↦ hterm u, sum_ite_mem, univ_inter]
  exact ⟨y, vStar, fun v ↦ ⟨hy_nn v, hy_le_one v⟩, hy_vStar, hy_dot_pos,
    by rw [hy_mulVec, dotProduct_smul, smul_eq_mul], hy_eig⟩

private lemma eigenvector_lower_bound_outside_bad {n r : ℕ} (hr : 3 ≤ r) (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n → Fin r)
    {β γ : ℝ} (hβ_eq : β = 1 / (200 * (r : ℝ) ^ 3)) (hγ_eq : γ = β / (10 * (r : ℝ)))
    (hgt : (1 - 1 / (r : ℝ)) * (n : ℝ) < G.adjSpectralRadius)
    (hbal : ∀ i : Fin r, |(n : ℝ) / (r : ℝ) - (#(colorPart c i) : ℝ)| ≤ β * (n : ℝ))
    (hB_card : (#(badSet G c γ) : ℝ) ≤ (1 / 10 : ℝ) * β * (n : ℝ))
    (hdeg_in : ∀ w : Fin n, (#(G.neighborFinset w ∩ colorPart c (c w)) : ℝ) < β * (n : ℝ)) :
    ∃ y : Fin n → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 1) ∧ 0 < y ⬝ᵥ y ∧
      y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = G.adjSpectralRadius * (y ⬝ᵥ y) ∧
      ∀ v : Fin n, v ∉ badSet G c γ → (9 / 10 : ℝ) ≤ y v := by
  have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hr_ge3]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hβ_pos : 0 < β := by rw [hβ_eq]; positivity
  have hr2 : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr_ge3]
  set lam : ℝ := G.adjSpectralRadius
  have htwo_thirds : (2 / 3 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hr_ge3]
    linarith only [this]
  have hlam_pos : 0 < lam := by nlinarith only [htwo_thirds, hn_pos, hgt]
  obtain ⟨y, vStar, hy_bounds, hy_vStar, hy_dot_pos, hy_quad, hy_eig⟩ :=
    exists_normalized_perron_eigenvector hn G
  let S : Fin r → ℝ := fun i ↦ ∑ v ∈ colorPart c i, y v
  let Stot : ℝ := ∑ v : Fin n, y v
  have hStot_eq : Stot = ∑ i : Fin r, S i := by
    dsimp only [Stot, S, colorPart]
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Fin r))) (g := c) (fun _ _ ↦ mem_univ _)]
  have hpart_bounds : ∀ i : Fin r, (1 / (r : ℝ) - β) * (n : ℝ) ≤ (#(colorPart c i) : ℝ) ∧
      (#(colorPart c i) : ℝ) ≤ (1 / (r : ℝ) + β) * (n : ℝ) := fun i ↦ by
    have hbi := abs_le.mp (hbal i)
    have hdiv : (n : ℝ) / (r : ℝ) = (1 / (r : ℝ)) * (n : ℝ) := by ring
    constructor <;> linarith only [hbi.1, hbi.2, hdiv]
  have hS_le : ∀ i : Fin r, S i ≤ (1 / (r : ℝ) + β) * (n : ℝ) := fun i ↦
    (sum_le_card_real (colorPart c i) fun v _ ↦ (hy_bounds v).2).trans (hpart_bounds i).2
  have h_sdiff_sum : ∀ i : Fin r, ∑ u ∈ univ \ colorPart c i, y u = Stot - S i := fun i ↦ by
    linarith only [sum_sdiff (subset_univ (colorPart c i)) (f := y)]
  have h_upper : ∀ v : Fin n, lam * y v ≤ (Stot - S (c v)) + β * (n : ℝ) := fun v ↦ by
    rw [hy_eig v]
    have hdisj : Disjoint (G.neighborFinset v \ colorPart c (c v))
        (G.neighborFinset v ∩ colorPart c (c v)) :=
      disjoint_left.mpr fun u h1 h2 ↦ (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
    have hsplit : ∑ u ∈ G.neighborFinset v, y u =
        (∑ u ∈ G.neighborFinset v \ colorPart c (c v), y u) +
          (∑ u ∈ G.neighborFinset v ∩ colorPart c (c v), y u) := by
      rw [← sum_union hdisj, sdiff_union_inter]
    have h1 := (sum_le_card_real (G.neighborFinset v ∩ colorPart c (c v))
      fun u _ ↦ (hy_bounds u).2).trans (hdeg_in v).le
    have h2 : ∑ u ∈ G.neighborFinset v \ colorPart c (c v), y u ≤ Stot - S (c v) := by
      rw [← h_sdiff_sum (c v)]
      exact sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (subset_univ _) subset_rfl)
        (fun u _ _ ↦ (hy_bounds u).1)
    linarith only [hsplit, h1, h2]
  have h_lower : ∀ v : Fin n, (Stot - S (c v)) - (#(missCross G c v) : ℝ) ≤ lam * y v := fun v ↦ by
    rw [hy_eig v, ← h_sdiff_sum (c v)]
    have hunion : (G.neighborFinset v \ colorPart c (c v)) ∪ missCross G c v =
        univ \ colorPart c (c v) := by
      ext u; simp only [mem_union, mem_sdiff, SimpleGraph.mem_neighborFinset, mem_filter, mem_univ,
        true_and, colorPart, missCross]; tauto
    have hdisj : Disjoint (G.neighborFinset v \ colorPart c (c v)) (missCross G c v) :=
      disjoint_left.mpr fun u hu1 hu2 ↦
        (mem_filter.mp hu2).2.2 ((SimpleGraph.mem_neighborFinset G v u).mp (mem_sdiff.mp hu1).1)
    have hsum_eq : ∑ u ∈ univ \ colorPart c (c v), y u =
        (∑ u ∈ G.neighborFinset v \ colorPart c (c v), y u) + ∑ u ∈ missCross G c v, y u := by
      rw [← hunion, sum_union hdisj]
    have hmiss_le := sum_le_card_real (missCross G c v) fun u _ ↦ (hy_bounds u).2
    have hnb_le : ∑ u ∈ G.neighborFinset v \ colorPart c (c v), y u ≤
        ∑ u ∈ G.neighborFinset v, y u :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun u _ _ ↦ (hy_bounds u).1)
    linarith only [hsum_eq, hmiss_le, hnb_le]
  have h_sum_erase_le : ∀ i : Fin r,
      Stot - S i ≤ (1 - 1 / (r : ℝ) + ((r : ℝ) - 1) * β) * (n : ℝ) := fun i ↦ by
    have h1 : Stot - S i = ∑ j ∈ univ.erase i, S j := by
      rw [hStot_eq, ← add_sum_erase _ _ (mem_univ i)]; ring
    have hle : ∑ j ∈ univ.erase i, S j ≤ ∑ _j ∈ univ.erase i, (1 / (r : ℝ) + β) * (n : ℝ) :=
      sum_le_sum fun j _ ↦ hS_le j
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hle
    linarith only [h1, hle, (by field_simp : ((r : ℝ) - 1) * ((1 / (r : ℝ) + β) * (n : ℝ)) =
      (1 - 1 / (r : ℝ) + ((r : ℝ) - 1) * β) * (n : ℝ))]
  have h_sum_erase2_le : ∀ {i j : Fin r}, i ≠ j →
      Stot - S i - S j ≤ (1 - 2 / (r : ℝ) + ((r : ℝ) - 2) * β) * (n : ℝ) := fun {i j} hij ↦ by
    have h1 : Stot - S i - S j = ∑ k ∈ (univ.erase i).erase j, S k := by
      rw [hStot_eq, ← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]; ring
    have hle : ∑ k ∈ (univ.erase i).erase j, S k ≤
        ∑ _k ∈ (univ.erase i).erase j, (1 / (r : ℝ) + β) * (n : ℝ) := sum_le_sum fun k _ ↦ hS_le k
    rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.sub_sub, Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat] at hle
    linarith only [h1, hle, (by field_simp : ((r : ℝ) - 2) * ((1 / (r : ℝ) + β) * (n : ℝ)) =
      (1 - 2 / (r : ℝ) + ((r : ℝ) - 2) * β) * (n : ℝ))]
  let iStar : Fin r := c vStar
  have huStar_v : lam ≤ Stot - S iStar + β * (n : ℝ) := by
    have := h_upper vStar; rw [hy_vStar, mul_one] at this; exact this
  have hlam_le : lam ≤ (1 - 1 / (r : ℝ) + (r : ℝ) * β) * (n : ℝ) := by
    linarith only [huStar_v, h_sum_erase_le iStar, (by ring :
      (1 - 1 / (r : ℝ) + ((r : ℝ) - 1) * β) * (n : ℝ) + β * (n : ℝ) =
      (1 - 1 / (r : ℝ) + (r : ℝ) * β) * (n : ℝ))]
  have hSj_ge : ∀ j : Fin r, j ≠ iStar → (1 / (r : ℝ) - ((r : ℝ) - 1) * β) * (n : ℝ) ≤ S j :=
    fun j hj ↦ by
      linarith only [hgt, huStar_v, h_sum_erase2_le hj.symm, (by ring :
        (1 - 1 / (r : ℝ)) * (n : ℝ) - β * (n : ℝ) -
        (1 - 2 / (r : ℝ) + ((r : ℝ) - 2) * β) * (n : ℝ) =
        (1 / (r : ℝ) - ((r : ℝ) - 1) * β) * (n : ℝ))]
  let j₀ : Fin r := if iStar = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₀_ne : j₀ ≠ iStar := by
    dsimp only [j₀]; split_ifs with h
    · rw [h]; intro hEq; have hval := congrArg Fin.val hEq; simp at hval
    · exact Ne.symm h
  let A : Finset (Fin n) := colorPart c j₀ \ badSet G c γ
  have hA_card : (n : ℝ) / (2 * (r : ℝ)) ≤ (#A : ℝ) := by
    have hβ_small : (11 / 10 : ℝ) * β ≤ 1 / (2 * (r : ℝ)) := by
      rw [hβ_eq, show (11 / 10 : ℝ) * (1 / (200 * (r : ℝ) ^ 3)) = 11 / (2000 * (r : ℝ) ^ 3) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hr_pos, hr2, show (r : ℝ) ^ 3 = (r : ℝ) * (r : ℝ) ^ 2 by ring]
    have hid : (1 / (r : ℝ) - β) * (n : ℝ) - (1 / 10 : ℝ) * β * (n : ℝ) -
        (n : ℝ) / (2 * (r : ℝ)) = (1 / (2 * (r : ℝ))) * (n : ℝ) - (11 / 10 : ℝ) * β * (n : ℝ) := by
      field_simp; ring
    linarith only [card_sdiff_ge_sub_real (colorPart c j₀) (badSet G c γ),
      (hpart_bounds j₀).1, hB_card, mul_le_mul_of_nonneg_right hβ_small hn_pos.le, hid]
  have hA_ne : A.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hA_card))
  obtain ⟨uStar, huStar_mem, huStar_min⟩ := Finset.exists_min_image A (fun u ↦ 1 - y u) hA_ne
  have huStar_y : 1 - 2 * (r : ℝ) ^ 2 * β ≤ y uStar := by
    have hsum_le : ∑ u ∈ A, (1 - y u) ≤ (r : ℝ) * β * (n : ℝ) := by
      have h1 : ∑ u ∈ A, (1 - y u) ≤ ∑ u ∈ colorPart c j₀, (1 - y u) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun u _ _ ↦ by linarith only [(hy_bounds u).2])
      have h2 : ∑ u ∈ colorPart c j₀, (1 - y u) = (#(colorPart c j₀) : ℝ) - S j₀ := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      linarith only [h1, h2, (hpart_bounds j₀).2, hSj_ge j₀ hj₀_ne, (by ring :
        (1 / (r : ℝ) + β) * (n : ℝ) - (1 / (r : ℝ) - ((r : ℝ) - 1) * β) * (n : ℝ) =
        (r : ℝ) * β * (n : ℝ))]
    have hmin_le : (#A : ℝ) * (1 - y uStar) ≤ ∑ u ∈ A, (1 - y u) := by
      have h1 : ∑ _u ∈ A, (1 - y uStar) ≤ ∑ u ∈ A, (1 - y u) :=
        sum_le_sum fun u hu ↦ huStar_min u hu
      rw [sum_const, nsmul_eq_mul] at h1; exact h1
    have hmul := (mul_le_mul_of_nonneg_right hA_card (by linarith only [(hy_bounds uStar).2])).trans
      (hmin_le.trans hsum_le)
    have hid : (n : ℝ) / (2 * (r : ℝ)) * (2 * (r : ℝ) ^ 2 * β) = (r : ℝ) * β * (n : ℝ) := by
      field_simp
    have hbound : 1 - y uStar ≤ 2 * (r : ℝ) ^ 2 * β :=
      le_of_mul_le_mul_left (by linarith only [hmul, hid])
        (show 0 < (n : ℝ) / (2 * (r : ℝ)) by positivity)
    linarith only [hbound]
  have hS_all_ge : ∀ i : Fin r, (1 / (r : ℝ) - 4 * (r : ℝ) ^ 2 * β) * (n : ℝ) ≤ S i := fun i ↦ by
    by_cases hi : i = iStar
    · rw [hi]
      have hu : lam * y uStar ≤ Stot - S j₀ + β * (n : ℝ) := by
        have := h_upper uStar; rwa [(mem_filter.mp (mem_sdiff.mp huStar_mem).1).2] at this
      have hcoeff_nn : 0 ≤ 1 - 2 * (r : ℝ) ^ 2 * β := by
        rw [hβ_eq, show 2 * (r : ℝ) ^ 2 * (1 / (200 * (r : ℝ) ^ 3)) = 1 / (100 * (r : ℝ)) by
          field_simp; ring]
        have : 1 / (100 * (r : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hr_ge3]
        linarith only [this]
      have hlam_y : (1 - 1 / (r : ℝ) - 2 * (r : ℝ) ^ 2 * β) * (n : ℝ) ≤ lam * y uStar := by
        have h1 := (mul_le_mul_of_nonneg_right hgt.le hcoeff_nn).trans
          (mul_le_mul_of_nonneg_left huStar_y hlam_pos.le)
        linarith only [h1, show 0 ≤ (1 / (r : ℝ)) * (2 * (r : ℝ) ^ 2 * β * (n : ℝ)) by positivity,
          (by ring : (1 - 1 / (r : ℝ)) * (n : ℝ) * (1 - 2 * (r : ℝ) ^ 2 * β) =
            (1 - 1 / (r : ℝ) - 2 * (r : ℝ) ^ 2 * β) * (n : ℝ) +
              (1 / (r : ℝ)) * (2 * (r : ℝ) ^ 2 * β * (n : ℝ)))]
      have hmono := mul_le_mul_of_nonneg_right
        (show (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1) ≤ 4 * (r : ℝ) ^ 2 by nlinarith only [hr_ge3])
        (mul_nonneg hβ_pos.le hn_pos.le)
      linarith only [hu, hlam_y, h_sum_erase2_le hj₀_ne, hmono, (by ring :
        (1 - 1 / (r : ℝ) - 2 * (r : ℝ) ^ 2 * β) * (n : ℝ) - β * (n : ℝ) -
        (1 - 2 / (r : ℝ) + ((r : ℝ) - 2) * β) * (n : ℝ) -
        (1 / (r : ℝ) - 4 * (r : ℝ) ^ 2 * β) * (n : ℝ) =
        (4 * (r : ℝ) ^ 2) * (β * (n : ℝ)) - (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1) * (β * (n : ℝ)))]
    · have hmono := mul_le_mul_of_nonneg_right
        (show (r : ℝ) - 1 ≤ 4 * (r : ℝ) ^ 2 by nlinarith only [hr_ge3])
        (mul_nonneg hβ_pos.le hn_pos.le)
      linarith only [hSj_ge i hi, hmono, (by ring :
        (1 / (r : ℝ) - ((r : ℝ) - 1) * β) * (n : ℝ) -
        (1 / (r : ℝ) - 4 * (r : ℝ) ^ 2 * β) * (n : ℝ) =
        (4 * (r : ℝ) ^ 2) * (β * (n : ℝ)) - ((r : ℝ) - 1) * (β * (n : ℝ)))]
  have h_diff_ge : ∀ i : Fin r,
      (1 - 1 / (r : ℝ) - 4 * (r : ℝ) ^ 3 * β) * (n : ℝ) ≤ Stot - S i := fun i ↦ by
    have h1 : Stot - S i = ∑ j ∈ univ.erase i, S j := by
      rw [hStot_eq, ← add_sum_erase _ _ (mem_univ i)]; ring
    have hge_sum : ∑ _j ∈ univ.erase i, (1 / (r : ℝ) - 4 * (r : ℝ) ^ 2 * β) * (n : ℝ) ≤
        ∑ j ∈ univ.erase i, S j := sum_le_sum fun j _ ↦ hS_all_ge j
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hge_sum
    linarith only [h1, hge_sum, show 0 ≤ 4 * (r : ℝ) ^ 2 * β * (n : ℝ) by positivity,
      (by field_simp; ring : ((r : ℝ) - 1) * ((1 / (r : ℝ) - 4 * (r : ℝ) ^ 2 * β) * (n : ℝ)) =
        (1 - 1 / (r : ℝ) - 4 * (r : ℝ) ^ 3 * β) * (n : ℝ) + 4 * (r : ℝ) ^ 2 * β * (n : ℝ))]
  have hcoeff : (9 / 10 : ℝ) * (1 - 1 / (r : ℝ) + (r : ℝ) * β) ≤
      1 - 1 / (r : ℝ) - 4 * (r : ℝ) ^ 3 * β - γ := by
    have h4r3 : 4 * (r : ℝ) ^ 3 * β = 1 / 50 := by rw [hβ_eq]; field_simp; norm_num
    have hrb : (r : ℝ) * β ≤ 1 / 1800 := by
      rw [hβ_eq, show (r : ℝ) * (1 / (200 * (r : ℝ) ^ 3)) = 1 / (200 * (r : ℝ) ^ 2) by field_simp,
        div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1800)]; nlinarith only [hr2]
    have hγ_le : γ ≤ 1 / 1000 := by
      rw [hγ_eq, hβ_eq, show 1 / (200 * (r : ℝ) ^ 3) / (10 * (r : ℝ)) =
        1 / (2000 * (r : ℝ) ^ 4) by field_simp; norm_num,
        div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1000)]
      nlinarith only [hr2, show (r : ℝ) ^ 4 = (r : ℝ) ^ 2 * (r : ℝ) ^ 2 by ring]
    linarith only [htwo_thirds, h4r3, hrb, hγ_le]
  refine ⟨y, hy_bounds, hy_dot_pos, hy_quad, fun v hvB ↦ ?_⟩
  have hmiss_lt : (#(missCross G c v) : ℝ) < γ * (n : ℝ) := by
    by_contra h; push Not at h; exact hvB (mem_filter.mpr ⟨mem_univ v, h⟩)
  have hmul2 := mul_le_mul_of_nonneg_right hcoeff hn_pos.le
  have hlam_yv : lam * (9 / 10 : ℝ) ≤ lam * y v := by
    linarith only [hlam_le, hmul2, h_diff_ge (c v), hmiss_lt, h_lower v,
      (by ring : (9 / 10 : ℝ) * (1 - 1 / (r : ℝ) + (r : ℝ) * β) * (n : ℝ) =
        (9 / 10 : ℝ) * ((1 - 1 / (r : ℝ) + (r : ℝ) * β) * (n : ℝ))),
      (by ring : (1 - 1 / (r : ℝ) - 4 * (r : ℝ) ^ 3 * β - γ) * (n : ℝ) =
        (1 - 1 / (r : ℝ) - 4 * (r : ℝ) ^ 3 * β) * (n : ℝ) - γ * (n : ℝ))]
  exact le_of_mul_le_mul_left hlam_yv hlam_pos

private lemma sharp_bad_set_properties {n r : ℕ} (hr : 3 ≤ r)
    {H : UniformHypergraph r (Fin n)} (hlin : H.IsLinear)
    (hfree : ¬ (graphExpansion (⊤ : SimpleGraph (Fin (r + 1))) r (by omega)).Embeds H)
    (c : Fin n → Fin r)
    {β γ : ℝ} (hβ_eq : β = 1 / (200 * (r : ℝ) ^ 3)) (hγ_eq : γ = β / (10 * (r : ℝ)))
    (hbal : ∀ i : Fin r, |(n : ℝ) / (r : ℝ) - (#(colorPart c i) : ℝ)| ≤ β * (n : ℝ))
    (hB_card : (#(badSet H.primalGraph c γ) : ℝ) ≤ (1 / 10 : ℝ) * β * (n : ℝ))
    (hfloor : ((r * ⌊γ * (n : ℝ)⌋₊ + (r + 1) ^ 5 : ℕ) : ℝ) < (2 / (5 * (r : ℝ))) * (n : ℝ)) :
    sharpBadSet H.primalGraph c γ ⊆ badSet H.primalGraph c γ ∧
      ∀ u v : Fin n, c u = c v → H.primalGraph.Adj u v →
        u ∈ sharpBadSet H.primalGraph c γ ∨ v ∈ sharpBadSet H.primalGraph c γ := by
  have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hr_ge3]
  have hr2 : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr_ge3]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hX_sub_B : sharpBadSet H.primalGraph c γ ⊆ badSet H.primalGraph c γ := fun w hw ↦ by
    rcases (mem_filter.mp hw).2 with ⟨j, hjne, hcard⟩
    have hsub : (colorPart c j \ badSet H.primalGraph c γ).filter
        (fun u ↦ ¬ H.primalGraph.Adj w u) ⊆ missCross H.primalGraph c w := fun u hu ↦ by
      rcases mem_filter.mp hu with ⟨huA, hna⟩
      exact mem_filter.mpr ⟨mem_univ u, by rw [(mem_filter.mp (mem_sdiff.mp huA).1).2]; exact hjne,
        hna⟩
    have hγ_le : γ ≤ 1 / (4 * (r : ℝ)) := by
      rw [hγ_eq, hβ_eq, show 1 / (200 * (r : ℝ) ^ 3) / (10 * (r : ℝ)) =
        1 / (2000 * (r : ℝ) ^ 4) by field_simp; norm_num,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hr3 : (27 : ℝ) ≤ (r : ℝ) * (r : ℝ) ^ 2 := by nlinarith only [hr_ge3, hr2]
      nlinarith only [hr_pos, hr3, show (r : ℝ) ^ 4 = (r : ℝ) * ((r : ℝ) * (r : ℝ) ^ 2) by ring]
    have hle1 : γ * (n : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) := by
      rw [show (n : ℝ) / (4 * (r : ℝ)) = (1 / (4 * (r : ℝ))) * (n : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hγ_le hn_nn
    exact mem_filter.mpr ⟨mem_univ w,
      (hle1.trans hcard).trans (Nat.cast_le.mpr (card_le_card hsub))⟩
  refine ⟨hX_sub_B, fun u v hcol huv ↦ ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨huX, hvX⟩
  have huv_ne : u ≠ v := H.primalGraph.ne_of_adj huv
  let idx : Fin (r + 1 - 2) → Fin r := fun k ↦
    if h : k.val < (c u).val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  have hidx_ne : ∀ k : Fin (r + 1 - 2), idx k ≠ c u := fun k ↦ by
    dsimp only [idx]; split_ifs with h <;> intro hEq <;>
      have hval := congrArg Fin.val hEq <;> simp at hval <;> omega
  have hidx_inj : Function.Injective idx := fun k₁ k₂ hEq ↦ by
    dsimp only [idx] at hEq; split_ifs at hEq with h₁ h₂ h₂ <;>
      have hval := congrArg Fin.val hEq <;> simp at hval <;> ext <;> omega
  let D : Fin (r + 1 - 2) → Finset (Fin n) := fun k ↦
    (colorPart c (idx k) \ badSet H.primalGraph c γ).filter fun w ↦
      H.primalGraph.Adj u w ∧ H.primalGraph.Adj v w
  have hD_core : ∀ (i : Fin (r + 1 - 2)) (a : Fin 2) (z : Fin n), z ∈ D i →
      H.primalGraph.Adj (![u, v] a) z := fun i a z hz ↦
    match a with | ⟨0, _⟩ => (mem_filter.mp hz).2.1 | ⟨1, _⟩ => (mem_filter.mp hz).2.2
  have hD_miss : ∀ (i j : Fin (r + 1 - 2)), i < j → ∀ z ∈ D i,
      #((D j).filter fun w ↦ ¬ H.primalGraph.Adj z w) ≤ ⌊γ * (n : ℝ)⌋₊ := fun i j hij z hz ↦ by
    have hzB : z ∉ badSet H.primalGraph c γ := (mem_sdiff.mp (mem_filter.mp hz).1).2
    have hcz : c z = idx i := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hz).1).1).2
    have hsub : (D j).filter (fun w ↦ ¬ H.primalGraph.Adj z w) ⊆ missCross H.primalGraph c z :=
      fun w hw ↦ by
        rcases mem_filter.mp hw with ⟨hwD, hna⟩
        have hcw : c w = idx j := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hwD).1).1).2
        exact mem_filter.mpr ⟨mem_univ w, by rw [hcw, hcz]; exact fun h ↦ hij.ne' (hidx_inj h), hna⟩
    have hlt : (#(missCross H.primalGraph c z) : ℝ) < γ * (n : ℝ) := by
      by_contra h; push Not at h; exact hzB (mem_filter.mpr ⟨mem_univ z, h⟩)
    exact (card_le_card hsub).trans (Nat.le_floor hlt.le)
  have hD_card : ∀ k : Fin (r + 1 - 2), r * ⌊γ * (n : ℝ)⌋₊ + (r + 1) ^ 5 < #(D k) := fun k ↦ by
    let j := idx k
    have hj_ne_u : j ≠ c u := hidx_ne k
    have hj_ne_v : j ≠ c v := by rw [← hcol]; exact hj_ne_u
    have hu_lt : (#((colorPart c j \ badSet H.primalGraph c γ).filter
        fun w ↦ ¬ H.primalGraph.Adj u w) : ℝ) < (n : ℝ) / (4 * (r : ℝ)) := by
      by_contra hge; push Not at hge; exact huX (mem_filter.mpr ⟨mem_univ u, j, hj_ne_u, hge⟩)
    have hv_lt : (#((colorPart c j \ badSet H.primalGraph c γ).filter
        fun w ↦ ¬ H.primalGraph.Adj v w) : ℝ) < (n : ℝ) / (4 * (r : ℝ)) := by
      by_contra hge; push Not at hge; exact hvX (mem_filter.mpr ⟨mem_univ v, j, hj_ne_v, hge⟩)
    have hcov : colorPart c j \ badSet H.primalGraph c γ ⊆
        D k ∪ ((colorPart c j \ badSet H.primalGraph c γ).filter fun w ↦ ¬ H.primalGraph.Adj u w) ∪
          ((colorPart c j \ badSet H.primalGraph c γ).filter fun w ↦ ¬ H.primalGraph.Adj v w) :=
      fun w hw ↦ by
        by_cases h1 : H.primalGraph.Adj u w
        · by_cases h2 : H.primalGraph.Adj v w
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, h1, h2⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨hw, h2⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, h1⟩))
    have hcard_cov : #(colorPart c j \ badSet H.primalGraph c γ) ≤ #(D k) +
        #((colorPart c j \ badSet H.primalGraph c γ).filter fun w ↦ ¬ H.primalGraph.Adj u w) +
        #((colorPart c j \ badSet H.primalGraph c γ).filter fun w ↦ ¬ H.primalGraph.Adj v w) :=
      (card_le_card hcov).trans <| (card_union_le _ _).trans <|
        Nat.add_le_add_right (card_union_le _ _) _
    have hreal1 : (#(colorPart c j \ badSet H.primalGraph c γ) : ℝ) ≤ (#(D k) : ℝ) +
        (#((colorPart c j \ badSet H.primalGraph c γ).filter fun w ↦ ¬ H.primalGraph.Adj u w) : ℝ) +
        (#((colorPart c j \ badSet H.primalGraph c γ).filter fun w ↦ ¬ H.primalGraph.Adj v w) : ℝ)
          :=
      by exact_mod_cast hcard_cov
    have hβ_small : (11 / 10 : ℝ) * β ≤ 1 / (10 * (r : ℝ)) := by
      rw [hβ_eq, show (11 / 10 : ℝ) * (1 / (200 * (r : ℝ) ^ 3)) = 11 / (2000 * (r : ℝ) ^ 3) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hr_pos, hr2, show (r : ℝ) ^ 3 = (r : ℝ) * (r : ℝ) ^ 2 by ring]
    have hid : (n : ℝ) / (r : ℝ) - (n : ℝ) / (4 * (r : ℝ)) - (n : ℝ) / (4 * (r : ℝ)) -
        (1 / (10 * (r : ℝ))) * (n : ℝ) = (2 / (5 * (r : ℝ))) * (n : ℝ) := by field_simp; ring
    exact_mod_cast (by linarith only [hfloor, hreal1,
      card_sdiff_ge_sub_real (colorPart c j) (badSet H.primalGraph c γ), (abs_le.mp (hbal j)).2,
      hB_card, hu_lt, hv_lt, mul_le_mul_of_nonneg_right hβ_small hn_nn, hid] :
      ((r * ⌊γ * (n : ℝ)⌋₊ + (r + 1) ^ 5 : ℕ) : ℝ) < (#(D k) : ℝ))
  have hcore_inj : Function.Injective (![u, v] : Fin 2 → Fin n) := fun a b hEq ↦
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => (huv_ne hEq).elim
    | ⟨1, _⟩, ⟨0, _⟩ => (huv_ne hEq.symm).elim
  have hcore_adj : ∀ a b : Fin 2, a ≠ b → H.primalGraph.Adj (![u, v] a) (![u, v] b) := fun a b hab ↦
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => (hab rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩ => huv
    | ⟨1, _⟩, ⟨0, _⟩ => huv.symm
  have hcore_disj : ∀ (a₁ b₁ a₂ b₂ : Fin 2), a₁ < b₁ → a₂ < b₂ → (a₁, b₁) ≠ (a₂, b₂) →
      ∀ e₁ ∈ H.edges, ![u, v] a₁ ∈ e₁ → ![u, v] b₁ ∈ e₁ →
      ∀ e₂ ∈ H.edges, ![u, v] a₂ ∈ e₂ → ![u, v] b₂ ∈ e₂ →
      Disjoint (e₁ \ {![u, v] a₁, ![u, v] b₁}) (e₂ \ {![u, v] a₂, ![u, v] b₂}) :=
    fun a₁ b₁ a₂ b₂ h1 h2 hne ↦ by
      have ha : a₁ = a₂ := Fin.ext (by omega)
      have hb : b₁ = b₂ := Fin.ext (by omega)
      exact (hne (Prod.ext ha hb)).elim
  have hcore_priv : ∀ (a b d : Fin 2), a < b →
      ∀ e ∈ H.edges, ![u, v] a ∈ e → ![u, v] b ∈ e → ![u, v] d ∈ e → d = a ∨ d = b :=
    fun a b d hab _ _ _ _ _ ↦ by
      rcases (by omega : d.val = a.val ∨
          d.val = b.val) with h | h <;> [left; right] <;> exact Fin.ext h
  exact hfree (embeds_expansionHypergraph_top_of_dense_parts (m := 2) (by omega) (by omega) hlin
    ![u, v] hcore_inj hcore_adj hcore_disj hcore_priv D hD_core hD_miss hD_card)

private lemma quad_form_contradiction {n r : ℕ} (hr : 3 ≤ r)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n → Fin r)
    {β γ : ℝ} (hβ_eq : β = 1 / (200 * (r : ℝ) ^ 3))
    (hgt : (1 - 1 / (r : ℝ)) * (n : ℝ) < G.adjSpectralRadius)
    (hdeg_in : ∀ w : Fin n, (#(G.neighborFinset w ∩ colorPart c (c w)) : ℝ) < β * (n : ℝ))
    {y : Fin n → ℝ} (hy_bounds : ∀ v, 0 ≤ y v ∧ y v ≤ 1) (hy_dot_pos : 0 < y ⬝ᵥ y)
    (hy_quad : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = G.adjSpectralRadius * (y ⬝ᵥ y))
    (hy_good : ∀ v : Fin n, v ∉ badSet G c γ → (9 / 10 : ℝ) ≤ y v)
    (hX_sub_B : sharpBadSet G c γ ⊆ badSet G c γ)
    (hX_cover : ∀ u v : Fin n, c u = c v → G.Adj u v →
      u ∈ sharpBadSet G c γ ∨ v ∈ sharpBadSet G c γ) : False := by
  let B := badSet G c γ; let X := sharpBadSet G c γ; let K := cutGraph c
  have hK_rho : K.adjSpectralRadius ≤ (1 - 1 / (r : ℝ)) * (n : ℝ) := by
    have hcf : K.CliqueFree (r + 1) :=
      (SimpleGraph.Coloring.mk (G := K) c (fun h ↦ h)).colorable.cliqueFree (by simp)
    simpa [Fintype.card_fin] using hcf.adjSpectralRadius_le_one_sub_inv_mul_card (by omega)
  have hdiff_pos : 0 < y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) - y ⬝ᵥ (K.adjMatrix ℝ *ᵥ y) := by
    have hK_quad := (K.adjSpectralRadius_dotProduct_mulVec_le y).trans
      (mul_le_mul_of_nonneg_right hK_rho hy_dot_pos.le)
    linarith only [hK_quad, hy_quad, mul_lt_mul_of_pos_right hgt hy_dot_pos]
  let Pin : Finset (Fin n × Fin n) := univ.filter fun p ↦ c p.1 = c p.2 ∧ G.Adj p.1 p.2
  let Pout : Finset (Fin n × Fin n) := univ.filter fun p ↦ c p.1 ≠ c p.2 ∧ ¬ G.Adj p.1 p.2
  have hquad_eq : ∀ (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      y ⬝ᵥ (A.adjMatrix ℝ *ᵥ y) =
        ∑ p : Fin n × Fin n, if A.Adj p.1 p.2 then y p.1 * y p.2 else 0 := fun A _ ↦ by
    calc
      y ⬝ᵥ (A.adjMatrix ℝ *ᵥ y) = ∑ u : Fin n, ∑ v : Fin n, if A.Adj u v then y u * y v else 0 := by
        rw [dotProduct]; refine sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, mul_sum]
        exact sum_congr rfl fun v _ ↦ by rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> ring
      _ = ∑ p : Fin n × Fin n, if A.Adj p.1 p.2 then y p.1 * y p.2 else 0 :=
          (Fintype.sum_prod_type fun p : Fin n × Fin n ↦
            if A.Adj p.1 p.2 then y p.1 * y p.2 else 0).symm
  have hdiff_eq : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) - y ⬝ᵥ (K.adjMatrix ℝ *ᵥ y) =
      (∑ p ∈ Pin, y p.1 * y p.2) - ∑ p ∈ Pout, y p.1 * y p.2 := by
    rw [hquad_eq G, hquad_eq K, ← sum_sub_distrib, sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    dsimp only [K, cutGraph]
    by_cases hc : c p.1 = c p.2 <;> by_cases hG : G.Adj p.1 p.2 <;> simp [hc, hG]
  have hprod_nn : ∀ p : Fin n × Fin n, 0 ≤ y p.1 * y p.2 :=
    fun p ↦ mul_nonneg (hy_bounds p.1).1 (hy_bounds p.2).1
  let Q₁ : Finset (Fin n × Fin n) :=
    univ.filter fun p ↦ p.1 ∈ X ∧ p.2 ∈ G.neighborFinset p.1 ∩ colorPart c (c p.1)
  let Q₂ : Finset (Fin n × Fin n) :=
    univ.filter fun p ↦ p.2 ∈ X ∧ p.1 ∈ G.neighborFinset p.2 ∩ colorPart c (c p.2)
  have hPin_sub : Pin ⊆ Q₁ ∪ Q₂ := fun p hp ↦ by
    rcases (mem_filter.mp hp).2 with ⟨hcol, hadj⟩
    rcases hX_cover p.1 p.2 hcol hadj with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ p, h1, mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G p.1 p.2).mpr hadj, mem_filter.mpr ⟨mem_univ p.2,
          hcol.symm⟩⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ p, h2, mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G p.2 p.1).mpr hadj.symm, mem_filter.mpr ⟨mem_univ p.1,
          hcol⟩⟩⟩)
  have hQ₁_le : ∑ p ∈ Q₁, y p.1 * y p.2 ≤ β * (n : ℝ) * ∑ w ∈ X, y w := by
    rw [sum_prod_filter_eq_sum_mul X (fun w u ↦ u ∈ G.neighborFinset w ∩ colorPart c (c w)) y,
      mul_sum]
    refine sum_le_sum fun w _ ↦ ?_
    rw [filter_mem_eq_inter, univ_inter]
    have hdeg_le := (sum_le_card_real (G.neighborFinset w ∩ colorPart c (c w))
      fun u _ ↦ (hy_bounds u).2).trans (hdeg_in w).le
    linarith only [mul_le_mul_of_nonneg_left hdeg_le (hy_bounds w).1]
  have hPin_le : ∑ p ∈ Pin, y p.1 * y p.2 ≤ 2 * β * (n : ℝ) * ∑ w ∈ X, y w := by
    have h1 := sum_le_sum_of_subset_of_nonneg hPin_sub (fun p _ _ ↦ hprod_nn p)
    have h2 : (∑ p ∈ Q₁ ∪ Q₂, y p.1 * y p.2) + ∑ p ∈ Q₁ ∩ Q₂, y p.1 * y p.2 =
        (∑ p ∈ Q₁, y p.1 * y p.2) + ∑ p ∈ Q₂, y p.1 * y p.2 := sum_union_inter
    have hQ₂ := sum_prod_swap_eq (fun w u ↦ w ∈ X ∧ u ∈ G.neighborFinset w ∩ colorPart c (c w)) y
    linarith only [h1, h2, sum_nonneg fun p (_ : p ∈ Q₁ ∩ Q₂) ↦ hprod_nn p, hQ₁_le, hQ₂]
  let R₁ : Finset (Fin n × Fin n) :=
    univ.filter fun p ↦ p.1 ∈ X ∧ p.2 ∉ B ∧ c p.2 ≠ c p.1 ∧ ¬ G.Adj p.1 p.2
  let R₂ : Finset (Fin n × Fin n) :=
    univ.filter fun p ↦ p.2 ∈ X ∧ p.1 ∉ B ∧ c p.1 ≠ c p.2 ∧ ¬ G.Adj p.2 p.1
  have hR_disj : Disjoint R₁ R₂ := disjoint_left.mpr fun p hp1 hp2 ↦
    (mem_filter.mp hp2).2.2.1 (hX_sub_B (mem_filter.mp hp1).2.1)
  have hR_sub : R₁ ∪ R₂ ⊆ Pout := fun p hp ↦ by
    rcases mem_union.mp hp with h1 | h2
    · rcases (mem_filter.mp h1).2 with ⟨_, _, hne, hna⟩; exact mem_filter.mpr ⟨mem_univ p, hne.symm,
      hna⟩
    · rcases (mem_filter.mp h2).2 with ⟨_, _, hne, hna⟩
      exact mem_filter.mpr ⟨mem_univ p, hne, fun h ↦ hna h.symm⟩
  have hR₁_ge : (9 / (40 * (r : ℝ))) * (n : ℝ) * ∑ w ∈ X, y w ≤ ∑ p ∈ R₁, y p.1 * y p.2 := by
    rw [sum_prod_filter_eq_sum_mul X (fun w u ↦ u ∉ B ∧ c u ≠ c w ∧ ¬ G.Adj w u) y, mul_sum]
    refine sum_le_sum fun w hw ↦ ?_
    rcases (mem_filter.mp hw).2 with ⟨j, hjne, hcard⟩
    let S_w := (colorPart c j \ B).filter fun u ↦ ¬ G.Adj w u
    have hsub : S_w ⊆ univ.filter fun u : Fin n ↦ u ∉ B ∧ c u ≠ c w ∧ ¬ G.Adj w u := fun u hu ↦ by
      rcases mem_filter.mp hu with ⟨huA, hna⟩; rcases mem_sdiff.mp huA with ⟨hup, huB⟩
      exact mem_filter.mpr ⟨mem_univ u, huB, by rw [(mem_filter.mp hup).2]; exact hjne, hna⟩
    have h1 : ∑ u ∈ S_w, (9 / 10 : ℝ) ≤ ∑ u ∈ S_w, y u :=
      sum_le_sum fun u hu ↦ hy_good u (mem_sdiff.mp (mem_filter.mp hu).1).2
    rw [sum_const, nsmul_eq_mul] at h1
    have h3 : (9 / (40 * (r : ℝ))) * (n : ℝ) ≤ (#S_w : ℝ) * (9 / 10 : ℝ) := by
      rw [show (9 / (40 * (r : ℝ))) * (n : ℝ) = ((n : ℝ) / (4 * (r : ℝ))) * (9 / 10 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hcard (by norm_num)
    have hsum_ge := h3.trans (h1.trans
      (sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ (hy_bounds u).1))
    linarith only [mul_le_mul_of_nonneg_left hsum_ge (hy_bounds w).1]
  have hPout_ge : 2 * (9 / (40 * (r : ℝ))) * (n : ℝ) * ∑ w ∈ X, y w ≤
      ∑ p ∈ Pout, y p.1 * y p.2 := by
    have h1 := (sum_union hR_disj (f := fun p : Fin n × Fin n ↦ y p.1 * y p.2)).symm
    have h2 := sum_le_sum_of_subset_of_nonneg hR_sub (fun p _ _ ↦ hprod_nn p)
    have hR₂ := sum_prod_swap_eq (fun w u ↦ w ∈ X ∧ u ∉ B ∧ c u ≠ c w ∧ ¬ G.Adj w u) y
    linarith only [h1, h2, hR₁_ge, hR₂]
  have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hr_ge3]
  have hr2 : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr_ge3]
  have hβ_lt : β ≤ 9 / (40 * (r : ℝ)) := by
    rw [hβ_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hr_pos, hr2, show (r : ℝ) ^ 3 = (r : ℝ) * (r : ℝ) ^ 2 by ring]
  have hnonpos : 2 * (β - 9 / (40 * (r : ℝ))) * (n : ℝ) * (∑ w ∈ X, y w) ≤ 0 := by
    have h2 : 0 ≤ (n : ℝ) * ∑ w ∈ X, y w :=
      mul_nonneg (Nat.cast_nonneg n) (sum_nonneg fun w _ ↦ (hy_bounds w).1)
    nlinarith only [show β - 9 / (40 * (r : ℝ)) ≤ 0 by linarith only [hβ_lt], h2]
  linarith only [hdiff_pos, hdiff_eq, hPin_le, hPout_ge, hnonpos]

private lemma primalGraph_adjSpectralRadius_le_fin (r : ℕ) (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
      ∀ (H : UniformHypergraph r (Fin n)), H.IsLinear →
        ¬ (graphExpansion (⊤ : SimpleGraph (Fin (r + 1))) r (by omega)).Embeds H →
        H.primalGraph.adjSpectralRadius ≤ (1 - 1 / (r : ℝ)) * (n : ℝ) := by
  have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith only [hr_ge3]
  have hr2 : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr_ge3]
  let F := SimpleGraph.completeEquipartiteGraph (r + 1) ((r + 1) ^ 5 + 1)
  have hχ_F : F.chromaticNumber = (r + 1 : ℕ) :=
    chromaticNumber_completeEquipartiteGraph_succ r _ (by positivity)
  let β : ℝ := 1 / (200 * (r : ℝ) ^ 3)
  let γ : ℝ := β / (10 * (r : ℝ))
  let ε : ℝ := γ * β / (100 * (r : ℝ))
  have hβ_pos : 0 < β := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_eq : ε = 1 / (40000000 * (r : ℝ) ^ 8) := by dsimp only [ε, γ, β]; field_simp; ring
  have hsqrt_le : Real.sqrt (3 * ε) ≤ β := by
    rw [← Real.sqrt_sq hβ_pos.le]; apply Real.sqrt_le_sqrt; dsimp only [ε, γ, β]; rw [sq]
    rw [show 3 * (1 / (200 * (r : ℝ) ^ 3) / (10 * (r : ℝ)) * (1 / (200 * (r : ℝ) ^ 3)) /
        (100 * (r : ℝ))) = (3 / (1000 * (r : ℝ) ^ 2)) *
        (1 / (200 * (r : ℝ) ^ 3) * (1 / (200 * (r : ℝ) ^ 3))) by field_simp; ring]
    have h2 : 3 / (1000 * (r : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hr2]
    nlinarith only [h2, show 0 ≤ 1 / (200 * (r : ℝ) ^ 3) * (1 / (200 * (r : ℝ) ^ 3)) by positivity]
  obtain ⟨δ, hδ_pos, N₁, hstab⟩ :=
    PaperLib.SimpleGraph.exists_iso_turanGraph_card_symmDiff_le_of_free_adjSpectralRadius.{0, 0}
      F (by omega) hχ_F hε_pos
  refine ⟨max N₁ (10000000 * r ^ 9 + 500 * r ^ 3 * (r + 1) ^ 5 + 100), fun n hn H hlin hfree ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge : (10000000 * (r : ℝ) ^ 9 + 500 * (r : ℝ) ^ 3 * ((r : ℝ) + 1) ^ 5 + 100) ≤ (n : ℝ) :=
    by exact_mod_cast (le_max_right _ _).trans hn
  by_contra hgt; push Not at hgt
  have hfree_F : F.Free H.primalGraph :=
    not_completeEquipartiteGraph_isContained_primalGraph (by omega) hlin hfree
  have hρ_ge : (1 - 1 / (r : ℝ) - δ) * (Fintype.card (Fin n) : ℝ) ≤
      H.primalGraph.adjSpectralRadius := by
    rw [Fintype.card_fin]; linarith only [hgt, show 0 < δ * (n : ℝ) by positivity]
  obtain ⟨T, _, hT, hdiff⟩ :=
    hstab H.primalGraph (by simpa [Fintype.card_fin] using (le_max_left _ _).trans hn) hfree_F hρ_ge
  have hn_sq : (r : ℝ) / 4 ≤ ε * (Fintype.card (Fin n) : ℝ) ^ 2 := by
    rw [Fintype.card_fin, hε_eq]
    have hterm_nn : 0 ≤ 500 * (r : ℝ) ^ 3 * ((r : ℝ) + 1) ^ 5 := by positivity
    have h1 : 10000000 * (r : ℝ) ^ 9 ≤ (n : ℝ) := by linarith only [hn_ge, hterm_nn]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
      linarith only [hn_ge, hterm_nn, show 0 ≤ 10000000 * (r : ℝ) ^ 9 by positivity]
    have h3 : 10000000 * (r : ℝ) ^ 9 ≤ (n : ℝ) ^ 2 := h1.trans (by nlinarith only [hn_ge1])
    rw [show 1 / (40000000 * (r : ℝ) ^ 8) * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 / (40000000 * (r : ℝ) ^ 8)
      by ring, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
    linarith only [h3, show (r : ℝ) * (40000000 * (r : ℝ) ^ 8) =
      4 * (10000000 * (r : ℝ) ^ 9) by ring]
  obtain ⟨c, hc_max, hc_K, hc_bal⟩ :=
    PaperLib.SimpleGraph.exists_maxCut_balanced_of_symmDiff_turanGraph_le
      H.primalGraph (by omega) hε_pos hn_sq hT hdiff
  have hKG : (#((cutGraph c).edgeFinset \ H.primalGraph.edgeFinset) : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    simpa [Fintype.card_fin] using (hc_K (cutGraph c) (fun _ _ ↦ Iff.rfl)).2
  have hbal : ∀ i : Fin r, |(n : ℝ) / (r : ℝ) - (#(colorPart c i) : ℝ)| ≤ β * (n : ℝ) := fun i ↦ by
    have hi := hc_bal i; rw [Fintype.card_fin, abs_sub_comm] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right hsqrt_le hn_pos_r.le)
  have hB_card : (#(badSet H.primalGraph c γ) : ℝ) ≤ (1 / 10 : ℝ) * β * (n : ℝ) := by
    have hsum_eq : (∑ v : Fin n, (#(missCross H.primalGraph c v) : ℝ)) =
        2 * (#((cutGraph c).edgeFinset \ H.primalGraph.edgeFinset) : ℝ) := by
      exact_mod_cast sum_card_missCross_eq_two_mul_sdiff H.primalGraph c
    have hB_mul : (#(badSet H.primalGraph c γ) : ℝ) * (γ * (n : ℝ)) ≤ 2 * ε * (n : ℝ) ^ 2 := by
      have h1 : (#(badSet H.primalGraph c γ) : ℝ) * (γ * (n : ℝ)) ≤
          ∑ v ∈ badSet H.primalGraph c γ, (#(missCross H.primalGraph c v) : ℝ) := by
        have hle : ∑ _v ∈ badSet H.primalGraph c γ, γ * (n : ℝ) ≤
            ∑ v ∈ badSet H.primalGraph c γ, (#(missCross H.primalGraph c v) : ℝ) :=
          sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
        rw [sum_const, nsmul_eq_mul] at hle; exact hle
      have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ (badSet H.primalGraph c γ))
        (fun v _ _ ↦ (Nat.cast_nonneg _ : (0 : ℝ) ≤ (#(missCross H.primalGraph c v) : ℝ)))
      linarith only [h1, h2, hsum_eq, hKG]
    have hB_le : (#(badSet H.primalGraph c γ) : ℝ) ≤ (β / (50 * (r : ℝ))) * (n : ℝ) := by
      have hid : (β / (50 * (r : ℝ))) * (n : ℝ) * (γ * (n : ℝ)) = 2 * ε * (n : ℝ) ^ 2 := by
        dsimp only [ε]; field_simp; ring
      have hmul' : (#(badSet H.primalGraph c γ) : ℝ) * (γ * (n : ℝ)) ≤
          (β / (50 * (r : ℝ))) * (n : ℝ) * (γ * (n : ℝ)) := by linarith only [hB_mul, hid]
      exact le_of_mul_le_mul_right hmul' (by positivity)
    have h50 : β / (50 * (r : ℝ)) ≤ (1 / 10 : ℝ) * β := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hr_ge3, hβ_pos]
    exact hB_le.trans (mul_le_mul_of_nonneg_right h50 hn_pos_r.le)
  have hfloor1 : ((r * ⌊γ * (n : ℝ)⌋₊ + (r + 1) ^ 5 : ℕ) : ℝ) < (9 / 10 : ℝ) * β * (n : ℝ) := by
    push_cast
    have hfl : (⌊γ * (n : ℝ)⌋₊ : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
    have hrγ : (r : ℝ) * (γ * (n : ℝ)) = (1 / 10 : ℝ) * β * (n : ℝ) := by dsimp only [γ]; field_simp
    have hpow : ((r : ℝ) + 1) ^ 5 < (4 / 5 : ℝ) * β * (n : ℝ) := by
      have h250 : 250 * (r : ℝ) ^ 3 * ((r : ℝ) + 1) ^ 5 < (n : ℝ) := by
        linarith only [hn_ge, show 0 ≤ 10000000 * (r : ℝ) ^ 9 by positivity,
          show 0 ≤ 250 * (r : ℝ) ^ 3 * ((r : ℝ) + 1) ^ 5 by positivity]
      rw [show (4 / 5 : ℝ) * β * (n : ℝ) = (n : ℝ) / (250 * (r : ℝ) ^ 3) by
        dsimp only [β]; field_simp; ring, lt_div_iff₀ (by positivity)]
      linarith only [h250]
    linarith only [mul_le_mul_of_nonneg_left hfl hr_pos.le, hrγ, hpow]
  have hfloor2 : ((r * ⌊γ * (n : ℝ)⌋₊ + (r + 1) ^ 5 : ℕ) : ℝ) < (2 / (5 * (r : ℝ))) * (n : ℝ) := by
    have hβ_lt : (9 / 10 : ℝ) * β ≤ 2 / (5 * (r : ℝ)) := by
      dsimp only [β]
      rw [show (9 / 10 : ℝ) * (1 / (200 * (r : ℝ) ^ 3)) = 9 / (2000 * (r : ℝ) ^ 3) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hr_pos, hr2, show (r : ℝ) ^ 3 = (r : ℝ) * (r : ℝ) ^ 2 by ring]
    exact hfloor1.trans_le (mul_le_mul_of_nonneg_right hβ_lt hn_pos_r.le)
  have hdeg_in := internal_degree_lt_of_not_embeds hr hlin hfree c hc_max hB_card hfloor1
  obtain ⟨y, hy_bounds, hy_dot_pos, hy_quad, hy_good⟩ :=
    eigenvector_lower_bound_outside_bad hr hn_pos H.primalGraph c rfl rfl hgt hbal hB_card hdeg_in
  obtain ⟨hX_sub_B, hX_cover⟩ :=
    sharp_bad_set_properties hr hlin hfree c rfl rfl hbal hB_card hfloor2
  exact quad_form_contradiction hr H.primalGraph c rfl hgt hdeg_in hy_bounds hy_dot_pos hy_quad
    hy_good hX_sub_B hX_cover

end CoreSteps

/-! ### 3. Public Spectral Turán Theorems and Sharpness Witness -/

section MainTheorems

/-- **Primal-graph spectral Turán theorem for linear `K_{r + 1}^+`-free `r`-graphs**: for every
`r ≥ 3`, there exists a threshold `N : ℕ` (independent of the vertex universe) such that every
linear `r`-uniform hypergraph `H` on at least `N` vertices not embedding the `r`-uniform clique
expansion `K_{r + 1}^+` satisfies `H.primalGraph.adjSpectralRadius ≤ (1 - 1 / r) * |V|`. -/
theorem primalGraph_adjSpectralRadius_le_of_not_embeds_expansion_top
    (r : ℕ) (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N ≤ Fintype.card V →
      ∀ (H : UniformHypergraph r V) [DecidableRel H.primalGraph.Adj],
        H.IsLinear →
        ¬ (graphExpansion (⊤ : SimpleGraph (Fin (r + 1))) r (by omega)).Embeds H →
        H.primalGraph.adjSpectralRadius ≤ (1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ) := by
  obtain ⟨N, hN⟩ := primalGraph_adjSpectralRadius_le_fin r hr
  refine ⟨N, fun {V} _ _ hcard H _ hlin hfree ↦ ?_⟩
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : UniformHypergraph r (Fin (Fintype.card V)) := H.mapEquiv φ
  have hlin' : H'.IsLinear := (isLinear_mapEquiv φ H).mpr hlin
  have hfree' : ¬ (graphExpansion (⊤ : SimpleGraph (Fin (r + 1))) r (by omega)).Embeds H' :=
    fun h ↦ hfree (embeds_of_embeds_mapEquiv h)
  rw [(primalGraphIsoMapEquiv φ H).adjSpectralRadius_eq]
  exact hN (Fintype.card V) hcard H' hlin' hfree'

/-- **Hypergraph spectral Turán theorem for linear `K_{r + 1}^+`-free `r`-graphs**: for every
`r ≥ 3`, there exists `N : ℕ` such that every linear `r`-uniform hypergraph `H` on at least `N`
vertices not embedding the `r`-uniform clique expansion `K_{r + 1}^+` has adjacency tensor
spectral radius at most `|V| / r`. -/
theorem spectralRadius_le_card_div_of_not_embeds_expansion_top
    (r : ℕ) (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N ≤ Fintype.card V →
      ∀ H : UniformHypergraph r V,
        H.IsLinear →
        ¬ (graphExpansion (⊤ : SimpleGraph (Fin (r + 1))) r (by omega)).Embeds H →
        H.toHypergraph.spectralRadius r ≤ (Fintype.card V : ℝ) / (r : ℝ) := by
  obtain ⟨N, hN⟩ := primalGraph_adjSpectralRadius_le_of_not_embeds_expansion_top r hr
  refine ⟨N, fun {V} _ _ hcard H hlin hfree ↦ ?_⟩
  have h1 := spectralRadius_le_primalGraph_div (by omega) hlin
  have h2 := hN hcard H hlin hfree
  have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hr_ge3]
  have h3 := div_le_div_of_nonneg_right h2 hr_sub_pos.le
  have h4 : ((1 - 1 / (r : ℝ)) * (Fintype.card V : ℝ)) / ((r : ℝ) - 1) =
      (Fintype.card V : ℝ) / (r : ℝ) := by
    have hr0 : (r : ℝ) ≠ 0 := by linarith only [hr_ge3]
    have hr1 : (r : ℝ) - 1 ≠ 0 := hr_sub_pos.ne'
    field_simp
  linarith only [h1, h3, h4]

-- Small-order sharpness witness: the Fano plane `fanoLinearHypergraph` on `Fin 7` is a linear
-- `3`-uniform hypergraph not embedding `K_4^+` (which has `10` vertices), yet its primal graph
-- spectral radius `6` strictly exceeds the asymptotic Turán bound `(1 - 1 / 3) * 7 = 14 / 3`,
-- showing that the large-order threshold `N` is genuinely necessary.
example :
    fanoLinearHypergraph.IsLinear ∧
      ¬ (graphExpansion (⊤ : SimpleGraph (Fin 4)) 3 (by decide)).Embeds
          fanoLinearHypergraph ∧
      (1 - 1 / (3 : ℝ)) * 7 < fanoLinearHypergraph.primalGraph.adjSpectralRadius := by
  obtain ⟨hlin, _, _, hρG, _⟩ := fanoLinearHypergraph_primalGraph_spectral_sharpness
  refine ⟨hlin, ?_, by rw [hρG]; norm_num⟩
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  have hcard := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
  have hcard_lhs :
      Fintype.card (Fin 4 ⊕ (⊤ : SimpleGraph (Fin 4)).edgeSet × Fin (3 - 2)) = 10 := by
    have hedge : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
      rw [← Set.toFinset_card]
      have heq : (⊤ : SimpleGraph (Fin 4)).edgeSet.toFinset =
          (⊤ : SimpleGraph (Fin 4)).edgeFinset := by ext e; simp
      rw [heq]; decide
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hedge]
  rw [hcard_lhs, Fintype.card_fin] at hcard; omega

end MainTheorems

end PaperLib.UniformHypergraph
