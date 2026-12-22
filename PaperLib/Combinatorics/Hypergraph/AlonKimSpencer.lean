module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Hypergraph.LinearNibbleIteration
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Alon–Kim–Spencer Near-Perfect Matching Theorem and Slope-Cloning Regularization

This module formalizes the Alon–Kim–Spencer theorem (1997) on nearly perfect matchings in regular
linear `k`-uniform hypergraphs (`k ≥ 3`) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) via the randomized linear-hypergraph nibble construction in
`PaperLib.Combinatorics.Hypergraph.LinearNibbleIteration`, together with unconditional base
cases, sharpness counterexamples, and near-regular corollaries derived via `Fin D × ZMod q`
slope-cloning regularization reducing `(1 ± ε)a`-nearly-regular linear hypergraphs (`B * ε ≤ 1`,
`B ≤ a ^ (1 / (k - 1))`) directly to Alon–Kim–Spencer.

## Main declarations

- `TauCeti.UniformHypergraph.alonKimSpencer_base_case_degree_one`,
  `TauCeti.UniformHypergraph.alonKimSpencer_base_case_affineLine`,
  `TauCeti.UniformHypergraph.alonKimSpencer_sharpness_degree_zero`,
  `TauCeti.UniformHypergraph.alonKimSpencer_sharpness_C_zero_fano`,
  `TauCeti.UniformHypergraph.alonKimSpencer_sharpness_not_regular`.
- `TauCeti.UniformHypergraph.alonKimSpencer_regular_nearPerfectMatching`.
- `TauCeti.UniformHypergraph.alonKimSpencer_regular_nearPerfectMatching_fintype`,
  `TauCeti.UniformHypergraph.alonKimSpencer_nearRegular_nearPerfectMatching`,
  `Hypergraph.alonKimSpencer_regular_nearPerfectMatching`,
  `Hypergraph.alonKimSpencer_nearRegular_nearPerfectMatching`.

## References

- N. Alon, J.-H. Kim, and J. Spencer, *Nearly perfect matchings in regular simple hypergraphs*,
  *Israel J. Math.* 100 (1997), 171–187.
- N. Pippenger and J. Spencer, *Asymptotic behavior of the chromatic index for hypergraphs*,
  *J. Combin. Theory Ser. A* 51 (1989), 24–42.
- V. Rödl, *On a packing and covering problem*, *European J. Combin.* 6 (1985), 69–78.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2000.
- M. Molloy and B. Reed, *Graph Colouring and the Probabilistic Method*, Springer, 2002.
* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter
open scoped Hypergraph Topology

namespace TauCeti.UniformHypergraph

/-! ### 1. Base Cases and Hypothesis-Sharpness Counterexamples (Standard Axioms) -/

section BaseAndSharpness

private lemma exp_one_lt_three_aks : Real.exp 1 < 3 := by
  have h1 : ((6 / 5 : ℝ)⁻¹) ≤ Real.exp (-1 / 6 : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h2 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
    rw [show (1 / 6 : ℝ) = -(-1 / 6) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) h1
  have h3 : Real.exp 1 = (Real.exp (1 / 6 : ℝ)) ^ 6 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  calc Real.exp 1
      = (Real.exp (1 / 6 : ℝ)) ^ 6 := h3
    _ ≤ (6 / 5 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos _).le h2 6
    _ < 3 := by norm_num

private lemma one_le_log_of_three_le_aks {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have hexp : Real.exp 1 ≤ x := exp_one_lt_three_aks.le.trans hx
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) hexp

private lemma tendsto_rpow_neg_mul_log_rpow_zero {α c : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ x ^ (-α) * (Real.log x) ^ c) atTop (𝓝 0) := by
  let m : ℕ := Nat.ceil (max 0 c)
  have hm_ge : c ≤ (m : ℝ) := (le_max_right 0 c).trans (Nat.le_ceil _)
  have ho := isLittleO_log_rpow_rpow_atTop (m : ℝ) hα
  have hpow_lim : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (m : ℝ) / x ^ α) atTop (𝓝 0) :=
    ho.tendsto_div_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog1 : 1 ≤ Real.log x := one_le_log_of_three_le_aks hx
    have hlog_le : (Real.log x) ^ c ≤ (Real.log x) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 hm_ge
    calc x ^ (-α) * (Real.log x) ^ c
        = (Real.log x) ^ c / x ^ α := by rw [Real.rpow_neg hx_pos.le, div_eq_inv_mul]
      _ ≤ (Real.log x) ^ (m : ℝ) / x ^ α :=
          div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hx_pos.le _)

/-- Base case `D = 1` (standard axioms): every `1`-regular `k`-uniform hypergraph (`k ≥ 1`)
admits `M = H.edges` as a perfect matching covering all `n` vertices. -/
theorem alonKimSpencer_base_case_degree_one {k n : ℕ} (_hk : 1 ≤ k)
    (H : UniformHypergraph k (Fin n)) (hreg : ∀ v : Fin n, H.degree v = 1)
    {C c : ℝ} (hC : 0 ≤ C) :
    ∃ M : Finset (Finset (Fin n)),
      M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        ((n : ℝ) - (k : ℝ) * (#M : ℝ)) = 0 ∧
        ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
          C * (n : ℝ) * (1 : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (1 : ℝ)) ^ c := by
  have hsum : k * #H.edges = n := by
    have h := H.sum_degree_eq_mul_card_edges
    simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at h
    exact h.symm
  have hcast : (k : ℝ) * (#H.edges : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have hzero : (n : ℝ) - (k : ℝ) * (#H.edges : ℝ) = 0 := by linarith
  refine ⟨H.edges, Finset.Subset.rfl, ?_, hzero, ?_⟩
  · intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
    have hm₁ : e₁ ∈ H.incEdges v := mem_incEdges_iff.mpr ⟨Finset.mem_coe.mp he₁, hv₁⟩
    have hm₂ : e₂ ∈ H.incEdges v := mem_incEdges_iff.mpr ⟨Finset.mem_coe.mp he₂, hv₂⟩
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp ((degree_def H v).symm.trans (hreg v))
    rw [he₀, Finset.mem_singleton] at hm₁ hm₂
    exact hm₁.trans hm₂.symm
  · rw [hzero]
    have h0 : 0 ≤ (Real.log (1 : ℝ)) ^ c := by rw [Real.log_one]; exact Real.rpow_nonneg le_rfl c
    exact mul_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg n))
      (Real.rpow_nonneg zero_le_one _)) h0

/-- Unconditional perfect-matching base case via `affineLineHypergraph` (standard axioms): for
every `k ≥ 2`, `D ≥ 1`, `C ≥ 0`, and `c : ℝ`, there exist `n ≥ 1` and a `D`-regular linear
`k`-uniform hypergraph on `Fin n` with a perfect matching (`n - k * #M = 0`). -/
theorem alonKimSpencer_base_case_affineLine {k D : ℕ} (hk : 2 ≤ k) (hD : 1 ≤ D)
    {C : ℝ} (hC : 0 ≤ C) (c : ℝ) :
    ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      1 ≤ n ∧ H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = D) ∧
        ∃ M : Finset (Finset (Fin n)),
          M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) = 0 ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
              C * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := by
  obtain ⟨n, H, hn, hne, hlin, hdeg, M, hM, hdisj, hperf⟩ :=
    exists_regular_linear_uniformHypergraph k D hk hD
  have hcast : (k : ℝ) * (#M : ℝ) = (n : ℝ) := by exact_mod_cast hperf
  have hzero : (n : ℝ) - (k : ℝ) * (#M : ℝ) = 0 := by linarith
  refine ⟨n, H, hn, hne, hlin, hdeg, M, hM, hdisj, hzero, ?_⟩
  rw [hzero]
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  exact mul_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg n))
    (Real.rpow_nonneg (Nat.cast_nonneg D) _)) (Real.rpow_nonneg (Real.log_nonneg hD1) c)

/-- Necessity of `D ≥ 1` for nontrivial matchings (standard axioms): for every `k ≥ 1`, `n ≥ 1`,
and target uncovered fraction `ε < 1`, `empty k (Fin n)` is linear and `0`-regular, and every
`0`-regular `k`-uniform hypergraph `H` on `Fin n` has `H.edges = ∅`, so every matching
`M ⊆ H.edges` is empty and leaves all `n` vertices uncovered (`n - k * #M = n > ε * n`). -/
theorem alonKimSpencer_sharpness_degree_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {ε : ℝ} (hε : ε < 1) :
    (empty k (Fin n)).IsLinear ∧ (∀ v : Fin n, (empty k (Fin n)).degree v = 0) ∧
      ∀ (H : UniformHypergraph k (Fin n)), (∀ v : Fin n, H.degree v = 0) →
        H.edges = ∅ ∧
          ∀ M : Finset (Finset (Fin n)), M ⊆ H.edges →
            M = ∅ ∧
              ((n : ℝ) - (k : ℝ) * (#M : ℝ)) = (n : ℝ) ∧
              #(Finset.univ \ M.biUnion id) = n ∧
              ε * (n : ℝ) < ((n : ℝ) - (k : ℝ) * (#M : ℝ)) := by
  refine ⟨isLinear_empty, fun v ↦ degree_empty v, fun H hdeg ↦ ?_⟩
  have hE : H.edges = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
    have hpos : 0 < H.degree v := by
      rw [degree_def]
      exact Finset.card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, hv⟩⟩
    have hzero : H.degree v = 0 := hdeg v
    omega
  refine ⟨hE, fun M hM ↦ ?_⟩
  have hMe : M = ∅ := Finset.subset_empty.mp (hE ▸ hM)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨hMe, by simp [hMe], by simp [hMe], ?_⟩
  simp only [hMe, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hε hn_pos

/-- Sharpness of `C > 0` (standard axioms): `fanoHypergraph` is `3`-uniform, linear, and
`3`-regular, and every matching has cardinality at most `1`, leaving at least `4 > 0` uncovered
vertices, so the bound fails when `C = 0`. -/
theorem alonKimSpencer_sharpness_C_zero_fano (c : ℝ) :
    fanoHypergraph.IsLinear ∧ (∀ v : Fin 7, fanoHypergraph.degree v = 3) ∧
      ∀ M : Finset (Finset (Fin 7)),
        M ⊆ fanoHypergraph.edges → (M : Set (Finset (Fin 7))).PairwiseDisjoint id →
          (0 : ℝ) * ((7 : ℕ) : ℝ) * ((3 : ℝ) ^ (-((3 : ℝ) - 1)⁻¹)) *
              (Real.log ((3 : ℕ) : ℝ)) ^ c <
            (((7 : ℕ) : ℝ) - ((3 : ℝ) : ℝ) * (#M : ℝ)) := by
  refine ⟨isLinear_fanoHypergraph, degree_fanoHypergraph, fun M hM hdisj ↦ ?_⟩
  have hM1 : #M ≤ 1 := by
    by_contra hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #M)
    have hdisj12 : Disjoint e₁ e₂ := hdisj he₁ he₂ hne
    let rest : Finset (Finset (Fin 7)) := (fanoHypergraph.edges.erase e₁).erase e₂
    have hrest_card : #rest = 5 := by
      have he₂f : e₂ ∈ fanoHypergraph.edges.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, hM he₂⟩
      rw [Finset.card_erase_of_mem he₂f, Finset.card_erase_of_mem (hM he₁),
        card_edges_fanoHypergraph]
    let φ : ↥rest ≃ Fin 5 := rest.equivFinOfCardEq hrest_card
    let col : Finset (Fin 7) → ℕ := fun e ↦ if he : e ∈ rest then (φ ⟨e, he⟩).val + 1 else 0
    have hcol_prop : fanoHypergraph.IsProperEdgeColoring col := by
      intro f₁ hf₁ f₂ hf₂ hfne hfnd hEq
      dsimp only [col] at hEq
      by_cases h1 : f₁ ∈ rest <;> by_cases h2' : f₂ ∈ rest
      · simp only [h1, h2', ↓reduceDIte] at hEq
        exact hfne (congrArg Subtype.val (φ.injective (Fin.ext (Nat.succ_inj.mp hEq))))
      · simp [h1, h2'] at hEq
      · simp [h1, h2'] at hEq
      · have hmem : ∀ {f}, f ∈ fanoHypergraph.edges → f ∉ rest → f = e₁ ∨ f = e₂ := by
          intro f hf hnr
          by_contra hnot; push Not at hnot
          exact hnr (Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hf⟩⟩)
        rcases hmem hf₁ h1 with rfl | rfl <;> rcases hmem hf₂ h2' with rfl | rfl
        · exact hfne rfl
        · exact hfnd hdisj12
        · exact hfnd hdisj12.symm
        · exact hfne rfl
    have hle6 : fanoHypergraph.chromaticIndex ≤ 6 := by
      refine fanoHypergraph.chromaticIndex_le_iff.mpr ⟨col, fun e _ ↦ ?_, hcol_prop⟩
      dsimp only [col]
      split_ifs with hr
      · exact Nat.succ_lt_succ (φ ⟨e, hr⟩).isLt
      · decide
    have h7 := chromaticIndex_fanoHypergraph
    omega
  have hcast : (#M : ℝ) ≤ 1 := by exact_mod_cast hM1
  simp only [zero_mul]
  norm_num
  linarith

private abbrev StarV (k D : ℕ) := Unit ⊕ (Fin D × Fin (k - 1))

private def starEdgeFun (k D : ℕ) (r : Fin D) : Option (Fin (k - 1)) → StarV k D
  | none => Sum.inl ()
  | some j => Sum.inr (r, j)

private lemma starEdgeFun_injective (k D : ℕ) (r : Fin D) :
    Function.Injective (starEdgeFun k D r) := by
  intro a b hEq
  rcases a with _ | j₁ <;> rcases b with _ | j₂
  · rfl
  · simp [starEdgeFun] at hEq
  · simp [starEdgeFun] at hEq
  · exact congrArg some (Prod.mk.inj (Sum.inr.inj hEq)).2

private def starEdge (k D : ℕ) (r : Fin D) : Finset (StarV k D) :=
  Finset.univ.map ⟨starEdgeFun k D r, starEdgeFun_injective k D r⟩

private lemma card_starEdge {k D : ℕ} (hk : 3 ≤ k) (r : Fin D) : #(starEdge k D r) = k := by
  rw [starEdge, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  omega

private lemma mem_starEdge_inl {k D : ℕ} {r : Fin D} : Sum.inl () ∈ starEdge k D r :=
  Finset.mem_map.mpr ⟨none, Finset.mem_univ _, rfl⟩

private lemma mem_starEdge_inr {k D : ℕ} {r r₀ : Fin D} {j₀ : Fin (k - 1)} :
    Sum.inr (r₀, j₀) ∈ starEdge k D r ↔ r₀ = r := by
  simp only [starEdge, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_ | j, hj⟩
    · simp [starEdgeFun] at hj
    · exact (Prod.mk.inj (Sum.inr.inj hj)).1.symm
  · rintro rfl
    exact ⟨some j₀, rfl⟩

private lemma starEdge_injective {k D : ℕ} (hk : 3 ≤ k) :
    Function.Injective (starEdge k D) := by
  intro r₁ r₂ hEq
  let j₀ : Fin (k - 1) := ⟨0, by omega⟩
  exact mem_starEdge_inr.mp (hEq ▸ (mem_starEdge_inr (r₀ := r₁) (j₀ := j₀)).mpr rfl)

private def starHypergraph (k D : ℕ) (hk : 3 ≤ k) : UniformHypergraph k (StarV k D) where
  edges := (Finset.univ : Finset (Fin D)).image (starEdge k D)
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
    exact card_starEdge hk r

private lemma isLinear_starHypergraph {k D : ℕ} (hk : 3 ≤ k) :
    (starHypergraph k D hk).IsLinear := by
  rw [isLinear_iff]
  intro e₁ he₁ e₂ he₂ hne
  rcases Finset.mem_image.mp he₁ with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp he₂ with ⟨r₂, _, rfl⟩
  have hrne : r₁ ≠ r₂ := fun h ↦ hne (congrArg (starEdge k D) h)
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rcases Finset.mem_inter.mp hv₁ with ⟨hv₁₁, hv₁₂⟩
  rcases Finset.mem_inter.mp hv₂ with ⟨hv₂₁, hv₂₂⟩
  rcases v₁ with ⟨⟩ | ⟨r₁', j₁'⟩
  · rcases v₂ with ⟨⟩ | ⟨r₂', j₂'⟩
    · rfl
    · exact (hrne ((mem_starEdge_inr.mp hv₂₁).symm.trans (mem_starEdge_inr.mp hv₂₂))).elim
  · exact (hrne ((mem_starEdge_inr.mp hv₁₁).symm.trans (mem_starEdge_inr.mp hv₁₂))).elim

private lemma maxDegree_starHypergraph {k D : ℕ} (hk : 3 ≤ k) (hD : 1 ≤ D) :
    (starHypergraph k D hk).maxDegree = D := by
  have hdeg_inl : (starHypergraph k D hk).degree (Sum.inl ()) = D := by
    have hinc : (starHypergraph k D hk).incEdges (Sum.inl ()) =
        (Finset.univ : Finset (Fin D)).image (starEdge k D) := by
      ext e
      simp only [mem_incEdges_iff, starHypergraph, Finset.mem_image, Finset.mem_univ, true_and,
        and_iff_left_iff_imp]
      rintro ⟨r, rfl⟩
      exact mem_starEdge_inl
    rw [degree_def, hinc, Finset.card_image_of_injective _ (starEdge_injective hk),
      Finset.card_univ, Fintype.card_fin]
  have hdeg_inr : ∀ r₀ j₀, (starHypergraph k D hk).degree (Sum.inr (r₀, j₀)) = 1 := fun r₀ j₀ ↦ by
    have hinc : (starHypergraph k D hk).incEdges (Sum.inr (r₀, j₀)) = {starEdge k D r₀} := by
      ext e
      simp only [mem_incEdges_iff, starHypergraph, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨r, rfl⟩, hm⟩; rw [mem_starEdge_inr.mp hm]
      · rintro rfl; exact ⟨⟨r₀, rfl⟩, mem_starEdge_inr.mpr rfl⟩
    rw [degree_def, hinc, Finset.card_singleton]
  refine le_antisymm ((starHypergraph k D hk).maxDegree_le_of_forall_degree_le fun v ↦ ?_) ?_
  · rcases v with ⟨⟩ | ⟨r₀, j₀⟩
    · exact hdeg_inl.le
    · rw [hdeg_inr]; exact hD
  · exact hdeg_inl.symm.trans_le ((starHypergraph k D hk).degree_le_maxDegree (Sum.inl ()))

/-- Sharpness of regularity (`∀ v, H.degree v = D`, standard axioms): for every `k ≥ 3`,
`D₀ : ℕ`, and `C, c : ℝ`, there exist `D ≥ max 2 D₀`, `n = m + 1 ≥ 1`, and a **linear**
`k`-uniform hypergraph `H` on `Fin (m + 1)` with `H.maxDegree = D` (not `D`-regular) such that
every matching `M ⊆ H.edges` leaves strictly more than
`C * (m + 1) * D ^ (-1/(k-1)) * (log D)^c` vertices uncovered. -/
theorem alonKimSpencer_sharpness_not_regular {k : ℕ} (hk : 3 ≤ k) (D₀ : ℕ) (C c : ℝ) :
    ∃ (D m : ℕ) (H : UniformHypergraph k (Fin (m + 1))),
      D₀ ≤ D ∧ 2 ≤ D ∧ H.IsLinear ∧ H.maxDegree = D ∧
        ∀ M : Finset (Finset (Fin (m + 1))),
          M ⊆ H.edges → (M : Set (Finset (Fin (m + 1)))).PairwiseDisjoint id →
            C * ((m + 1 : ℕ) : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c <
              (((m + 1 : ℕ) : ℝ) - (k : ℝ) * (#M : ℝ)) := by
  have hk_gt1 : (0 : ℝ) < ((k : ℝ) - 1)⁻¹ := by
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    exact inv_pos.mpr (sub_pos.mpr hk1)
  have hlim_nat : Tendsto (fun D : ℕ ↦ (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c)
      atTop (𝓝 0) :=
    (tendsto_rpow_neg_mul_log_rpow_zero (c := c) hk_gt1).comp tendsto_natCast_atTop_atTop
  have hlimC : Tendsto (fun D : ℕ ↦
      |C| * ((D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := |C|)).mul hlim_nat
  obtain ⟨D₁, hD₁⟩ :=
    (hlimC.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).exists_forall_of_atTop
  let D : ℕ := max (max D₀ 3) D₁
  have hD_D₀ : D₀ ≤ D := (le_max_left D₀ 3).trans (le_max_left _ D₁)
  have hD3 : 3 ≤ D := (le_max_right D₀ 3).trans (le_max_left _ D₁)
  have hD_D₁ : D₁ ≤ D := le_max_right _ D₁
  have hC_bound : C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c < 1 / 2 := by
    have hnn : 0 ≤ (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg D) _)
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D))) c)
    calc C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c
        = C * ((D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) := by ring
      _ ≤ |C| * ((D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hnn
      _ < 1 / 2 := hD₁ D hD_D₁
  let H₀ := starHypergraph k D hk
  let m : ℕ := D * (k - 1)
  have hcard_eq : Fintype.card (StarV k D) = m + 1 := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, m]
    omega
  let φ : StarV k D ≃ Fin (m + 1) := (Fintype.equivFin (StarV k D)).trans (finCongr hcard_eq)
  let H : UniformHypergraph k (Fin (m + 1)) := H₀.mapEquiv φ
  have hm_eq : m + 1 = 1 + D * (k - 1) := by dsimp only [m]; omega
  have hlin : H.IsLinear := (isLinear_starHypergraph hk).mapEquiv φ
  have hmax : H.maxDegree = D :=
    (H₀.isoMapEquiv φ).maxDegree_eq.symm.trans (maxDegree_starHypergraph hk (by omega))
  refine ⟨D, m, H, hD_D₀, by omega, hlin, hmax, fun M hM hdisj ↦ ?_⟩
  have hM1 : #M ≤ 1 := by
    by_contra hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #M)
    rcases Finset.mem_image.mp (mem_mapEquiv_edges_iff.mp (hM he₁)) with ⟨r₁, _, hr₁⟩
    rcases Finset.mem_image.mp (mem_mapEquiv_edges_iff.mp (hM he₂)) with ⟨r₂, _, hr₂⟩
    have hv₁ : φ (Sum.inl ()) ∈ e₁ := by
      rcases Finset.mem_map.mp (hr₁ ▸ mem_starEdge_inl : Sum.inl () ∈ e₁.map φ.symm.toEmbedding)
        with ⟨w, hw, hw_eq⟩
      simpa [← hw_eq] using hw
    have hv₂ : φ (Sum.inl ()) ∈ e₂ := by
      rcases Finset.mem_map.mp (hr₂ ▸ mem_starEdge_inl : Sum.inl () ∈ e₂.map φ.symm.toEmbedding)
        with ⟨w, hw, hw_eq⟩
      simpa [← hw_eq] using hw
    exact Finset.disjoint_left.mp (hdisj he₁ he₂ hne) hv₁ hv₂
  obtain ⟨D', hD_eq⟩ : ∃ D', D = D' + 3 := ⟨D - 3, by omega⟩
  obtain ⟨k', hk_eq⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  have hk_sub : k - 1 = k' + 2 := by omega
  have hn_dec : m + 1 = (D' + 2) * (k' + 2) + (k' + 3) := by
    rw [hm_eq, hD_eq, hk_sub]
    ring
  have hle_nk : k ≤ m + 1 := by rw [hk_eq, hn_dec]; omega
  have hgap_nat : m + 1 ≤ 2 * (m + 1 - k) := by
    have hsub : m + 1 - k = (D' + 2) * (k' + 2) := by
      rw [hn_dec, hk_eq, Nat.add_sub_cancel]
    rw [hsub, hn_dec]
    nlinarith
  have hn_real_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hgap_half : (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) - (k : ℝ) * (#M : ℝ) := by
    have hnat_real : ((m + 1 : ℕ) : ℝ) ≤ 2 * (((m + 1 : ℕ) : ℝ) - (k : ℝ)) := by
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((2 * (m + 1 - k) : ℕ) : ℝ) := by exact_mod_cast hgap_nat
      rw [Nat.cast_mul, Nat.cast_sub hle_nk] at hcast
      push_cast at hcast ⊢
      exact hcast
    have hM_real : (#M : ℝ) ≤ 1 := by exact_mod_cast hM1
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  calc C * ((m + 1 : ℕ) : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c
      = (C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) * ((m + 1 : ℕ) : ℝ) := by ring
    _ < (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hC_bound hn_real_pos
    _ ≤ ((m + 1 : ℕ) : ℝ) - (k : ℝ) * (#M : ℝ) := hgap_half

end BaseAndSharpness

/-! ### 2. Alon–Kim–Spencer Theorem (1997, Theorems 1.1 & 2.1) -/

section AlonKimSpencerTheorem

/-- **Alon–Kim–Spencer Theorem** (N. Alon, J.-H. Kim, and J. Spencer, *Nearly perfect matchings
in regular simple hypergraphs*, *Israel J. Math.* 100 (1997), 171–187, Theorems 1.1 & 2.1):
for every `k ≥ 3`, there exist `D₀ ≥ 2` and `C, c ≥ 0` (depending only on `k`) such that every
strictly `D`-regular (`D ≥ D₀`) linear `k`-uniform hypergraph on `Fin n` admits a matching
`M ⊆ H.edges` leaving at most `C * n * D ^ (-1 / (k - 1)) * (log D) ^ c` vertices uncovered.
Proved unconditionally under standard Lean axioms via
`Combinatorics.LinearNibble.alonKimSpencer_regular_nearPerfectMatching_proof`. -/
theorem alonKimSpencer_regular_nearPerfectMatching (k : ℕ) (hk : 3 ≤ k) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ c : ℝ, 0 ≤ c ∧
          ∀ {n D : ℕ} (H : UniformHypergraph k (Fin n)),
            D₀ ≤ D → H.IsLinear → (∀ v : Fin n, H.degree v = D) →
              ∃ M : Finset (Finset (Fin n)),
                M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                  ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                    C * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c :=
  Combinatorics.LinearNibble.alonKimSpencer_regular_nearPerfectMatching_proof k hk

end AlonKimSpencerTheorem

/-! ### 3. Finite-Type Lift and Slope-Cloning Regularization -/

section SlopeCloningAndCorollaries

private lemma degree_mapEquiv {k : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : UniformHypergraph k V) (φ : V ≃ W) (u : W) :
    (H.mapEquiv φ).degree u = H.degree (φ.symm u) := by
  have hEq := (H.isoMapEquiv φ).degree_eq (φ.symm u)
  simp only [isoMapEquiv_apply, Equiv.apply_symm_apply] at hEq
  exact hEq

private lemma matching_mapEquiv_back {k : ℕ} {V W : Type*}
    (φ : V ≃ W) (H : UniformHypergraph k V)
    {M' : Finset (Finset W)} (hM' : M' ⊆ (H.mapEquiv φ).edges)
    (hdisj' : (M' : Set (Finset W)).PairwiseDisjoint id) :
    ∃ M : Finset (Finset V),
      M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧ #M = #M' := by
  classical
  let emb : Finset W ↪ Finset V := (Finset.mapEmbedding φ.symm.toEmbedding).toEmbedding
  refine ⟨M'.map emb, fun e he ↦ ?_, ?_, Finset.card_map emb⟩
  · rcases Finset.mem_map.mp he with ⟨f, hf, rfl⟩
    exact mem_mapEquiv_edges_iff.mp (hM' hf)
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨f₂, hf₂, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    dsimp only [id, emb] at hv₁ hv₂
    rcases Finset.mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_map.mp hv₂ with ⟨u₂, hu₂, hu₂_eq⟩
    obtain rfl := φ.symm.injective hu₂_eq
    exact Finset.disjoint_left.mp (hdisj' hf₁ hf₂ fun hEq ↦ hne (congrArg emb hEq)) hu₁ hu₂

/-- Universe-polymorphic Alon–Kim–Spencer near-perfect-matching bound on arbitrary finite vertex
types `V : Type u`. -/
theorem alonKimSpencer_regular_nearPerfectMatching_fintype.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ c : ℝ, 0 ≤ c ∧
          ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) {D : ℕ},
            D₀ ≤ D → H.IsLinear → (∀ v : V, H.degree v = D) →
              ∃ M : Finset (Finset V),
                M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
                  ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                    C * (Fintype.card V : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                      (Real.log (D : ℝ)) ^ c ∧
                  (#(Finset.univ \ M.biUnion id) : ℝ) ≤
                    C * (Fintype.card V : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                      (Real.log (D : ℝ)) ^ c := by
  obtain ⟨D₀, hD₀, C, hC, c, hc, hAKS⟩ := alonKimSpencer_regular_nearPerfectMatching k hk
  refine ⟨D₀, hD₀, C, hC, c, hc, fun {V} _ _ H {D} hD hlin hreg ↦ ?_⟩
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hreg' : ∀ u : Fin (Fintype.card V), (H.mapEquiv φ).degree u = D := fun u ↦ by
    rw [degree_mapEquiv H φ u]
    exact hreg (φ.symm u)
  obtain ⟨M', hM', hdisj', hbound⟩ := hAKS (H.mapEquiv φ) hD (hlin.mapEquiv φ) hreg'
  obtain ⟨M, hM, hdisj, hcardM⟩ := matching_mapEquiv_back φ H hM' hdisj'
  have hmain : ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
      C * (Fintype.card V : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := by
    rw [hcardM]; exact hbound
  have hsdiff_eq : (#(Finset.univ \ M.biUnion id) : ℝ) =
      (Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ) := by
    rw [card_sdiff_biUnion_of_pairwiseDisjoint hM hdisj,
      Nat.cast_sub (mul_card_le_card_of_pairwiseDisjoint hM hdisj), Nat.cast_mul]
  exact ⟨M, hM, hdisj, hmain, hsdiff_eq ▸ hmain⟩

private lemma slopeClone_natCast_zmod_injOn {q a b : ℕ} (ha : a < q) (hb : b < q)
    (heq : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private abbrev CloneSlot {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D : ℕ) :=
  Σ u : Fin n, Fin (D - H.degree u)

private abbrev CloneV {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ) :=
  (Fin n × Fin D × ZMod q) ⊕ (CloneSlot H D × Fin (k - 1) × ZMod q)

private def cloneCopyFun {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (r : Fin D) (x : ZMod q) : Fin n ↪ CloneV H D q :=
  ⟨fun v ↦ Sum.inl (v, r, x), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1⟩

private def cloneCopyEdge {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (e : Finset (Fin n)) (r : Fin D) (x : ZMod q) : Finset (CloneV H D q) :=
  e.map (cloneCopyFun H D q r x)

private lemma mem_cloneCopyEdge_inl {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    {e : Finset (Fin n)} {r r' : Fin D} {x x' : ZMod q} {v : Fin n} :
    Sum.inl (v, r', x') ∈ cloneCopyEdge H D q e r x ↔ v ∈ e ∧ r' = r ∧ x' = x := by
  simp only [cloneCopyEdge, Finset.mem_map]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by dsimp [cloneCopyFun] at h; cases h; exact ⟨hu, rfl, rfl⟩,
    fun ⟨hv, hr, hx⟩ ↦ ⟨v, hv, by subst hr hx; rfl⟩⟩

private lemma not_mem_cloneCopyEdge_inr {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    {e : Finset (Fin n)} {r : Fin D} {x : ZMod q}
    {w : CloneSlot H D × Fin (k - 1) × ZMod q} :
    Sum.inr w ∉ cloneCopyEdge H D q e r x := by simp [cloneCopyEdge, cloneCopyFun]

private def cloneCrossFun {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (s : CloneSlot H D) (r : Fin D) (x : ZMod q) : Option (Fin (k - 1)) → CloneV H D q
  | none => Sum.inl (s.1, r, x)
  | some j => Sum.inr (s, j, x + ((j.val + 1 : ℕ) : ZMod q) * (r.val : ZMod q))

private lemma cloneCrossFun_injective {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (s : CloneSlot H D) (r : Fin D) (x : ZMod q) :
    Function.Injective (cloneCrossFun H D q s r x) := by
  rintro (_ | j₁) (_ | j₂) hEq
  · rfl
  · simp [cloneCrossFun] at hEq
  · simp [cloneCrossFun] at hEq
  · exact congrArg some (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hEq)).2).1

private def cloneCrossEdge {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (s : CloneSlot H D) (r : Fin D) (x : ZMod q) : Finset (CloneV H D q) :=
  Finset.univ.map ⟨cloneCrossFun H D q s r x, cloneCrossFun_injective H D q s r x⟩

private lemma mem_cloneCrossEdge_inl {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    {s : CloneSlot H D} {r r' : Fin D} {x x' : ZMod q} {v : Fin n} :
    Sum.inl (v, r', x') ∈ cloneCrossEdge H D q s r x ↔ v = s.1 ∧ r' = r ∧ x' = x := by
  simp only [cloneCrossEdge, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_ | j, hEq⟩
    · simp only [cloneCrossFun, Sum.inl.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq; exact ⟨rfl, rfl, rfl⟩
    · simp [cloneCrossFun] at hEq
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨none, rfl⟩

private lemma mem_cloneCrossEdge_inr {k n : ℕ} (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    {s s' : CloneSlot H D} {r : Fin D} {x y : ZMod q} {j : Fin (k - 1)} :
    Sum.inr (s', j, y) ∈ cloneCrossEdge H D q s r x ↔
      s' = s ∧ y = x + ((j.val + 1 : ℕ) : ZMod q) * (r.val : ZMod q) := by
  simp only [cloneCrossEdge, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_ | j', hEq⟩
    · simp [cloneCrossFun] at hEq
    · simp only [cloneCrossFun, Sum.inr.injEq, Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, hy⟩ := hEq; exact ⟨rfl, hy.symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨some j, rfl⟩

private lemma cloneCopyEdge_ne_cloneCrossEdge {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ)
    (e : Finset (Fin n)) (r₁ : Fin D) (x₁ : ZMod q)
    (s : CloneSlot H D) (r₂ : Fin D) (x₂ : ZMod q) :
    cloneCopyEdge H D q e r₁ x₁ ≠ cloneCrossEdge H D q s r₂ x₂ := fun hEq ↦
  not_mem_cloneCopyEdge_inr H D q
    (hEq ▸ (mem_cloneCrossEdge_inr H D q (j := ⟨0, by omega⟩)).mpr ⟨rfl, rfl⟩)

private lemma cloneCopyEdge_eq_of_mem {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ) {e₁ e₂ : Finset (Fin n)} (he₁ : e₁ ∈ H.edges)
    {r₁ r₂ : Fin D} {x₁ x₂ : ZMod q}
    (hEq : cloneCopyEdge H D q e₁ r₁ x₁ = cloneCopyEdge H D q e₂ r₂ x₂) :
    e₁ = e₂ ∧ r₁ = r₂ ∧ x₁ = x₂ := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [H.edge_card e₁ he₁]; omega)
  obtain ⟨_, rfl, rfl⟩ := (mem_cloneCopyEdge_inl H D q).mp
    (hEq ▸ (mem_cloneCopyEdge_inl H D q).mpr ⟨hv₀, rfl, rfl⟩)
  refine ⟨Finset.ext fun v ↦ ?_, rfl, rfl⟩
  have hiff : Sum.inl (v, r₁, x₁) ∈ cloneCopyEdge H D q e₁ r₁ x₁ ↔
      Sum.inl (v, r₁, x₁) ∈ cloneCopyEdge H D q e₂ r₁ x₁ := by rw [hEq]
  simpa [mem_cloneCopyEdge_inl] using hiff

private lemma cloneCrossEdge_eq {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ) {s₁ s₂ : CloneSlot H D} {r₁ r₂ : Fin D}
    {x₁ x₂ : ZMod q} (hEq : cloneCrossEdge H D q s₁ r₁ x₁ = cloneCrossEdge H D q s₂ r₂ x₂) :
    s₁ = s₂ ∧ r₁ = r₂ ∧ x₁ = x₂ := by
  obtain ⟨_, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp
    (hEq ▸ (mem_cloneCrossEdge_inl H D q).mpr ⟨rfl, rfl, rfl⟩)
  obtain ⟨rfl, _⟩ := (mem_cloneCrossEdge_inr H D q (j := ⟨0, by omega⟩)).mp
    (hEq ▸ (mem_cloneCrossEdge_inr H D q (j := ⟨0, by omega⟩)).mpr ⟨rfl, rfl⟩)
  exact ⟨rfl, rfl, rfl⟩

private def cloneHypergraph {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ) [NeZero q] :
    UniformHypergraph k (CloneV H D q) where
  edges :=
    (H.edges ×ˢ (Finset.univ : Finset (Fin D × ZMod q))).image
        (fun p ↦ cloneCopyEdge H D q p.1 p.2.1 p.2.2) ∪
      (Finset.univ : Finset (CloneSlot H D × Fin D × ZMod q)).image
        (fun p ↦ cloneCrossEdge H D q p.1 p.2.1 p.2.2)
  edge_card _ he := by
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_image.mp he with ⟨⟨e, r, x⟩, hmem, rfl⟩
      rw [cloneCopyEdge, Finset.card_map]; exact H.edge_card e (Finset.mem_product.mp hmem).1
    · rcases Finset.mem_image.mp he with ⟨⟨s, r, x⟩, _, rfl⟩
      rw [cloneCrossEdge, Finset.card_map, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      omega

private lemma mem_cloneHypergraph_edges_iff {k n : ℕ} (hk : 3 ≤ k)
    (H : UniformHypergraph k (Fin n)) (D q : ℕ) [NeZero q] {e : Finset (CloneV H D q)} :
    e ∈ (cloneHypergraph hk H D q).edges ↔
      (∃ f ∈ H.edges, ∃ (r : Fin D) (x : ZMod q), cloneCopyEdge H D q f r x = e) ∨
      (∃ (s : CloneSlot H D) (r : Fin D) (x : ZMod q), cloneCrossEdge H D q s r x = e) := by
  simp only [cloneHypergraph, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and, and_true, Prod.exists]
  exact ⟨fun h ↦ h.elim (fun ⟨f, r, x, hf, hEq⟩ ↦ Or.inl ⟨f, hf, r, x, hEq⟩) Or.inr,
    fun h ↦ h.elim (fun ⟨f, hf, r, x, hEq⟩ ↦ Or.inl ⟨f, r, x, hf, hEq⟩) Or.inr⟩

private lemma isLinear_cloneHypergraph {k n D q : ℕ} (hk : 3 ≤ k) [NeZero q]
    (hq_prime : Nat.Prime q) (_hkq : k ≤ q) (hDq : D ≤ q)
    {H : UniformHypergraph k (Fin n)} (hlin : H.IsLinear) :
    (cloneHypergraph hk H D q).IsLinear := by
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  rw [isLinear_iff]
  intro e₁ he₁ e₂ he₂ hne
  rcases (mem_cloneHypergraph_edges_iff hk H D q).mp he₁ with
      ⟨f₁, hf₁, r₁, x₁, rfl⟩ | ⟨s₁, r₁, x₁, rfl⟩ <;>
    rcases (mem_cloneHypergraph_edges_iff hk H D q).mp he₂ with
      ⟨f₂, hf₂, r₂, x₂, rfl⟩ | ⟨s₂, r₂, x₂, rfl⟩ <;>
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_ <;>
    rcases Finset.mem_inter.mp hw₁ with ⟨hw₁₁, hw₁₂⟩ <;>
    rcases Finset.mem_inter.mp hw₂ with ⟨hw₂₁, hw₂₂⟩
  · rcases w₁ with ⟨v₁, r₁', x₁'⟩ | w₁
    · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | w₂
      · obtain ⟨hv₁₁, rfl, rfl⟩ := (mem_cloneCopyEdge_inl H D q).mp hw₁₁
        obtain ⟨hv₁₂, rfl, rfl⟩ := (mem_cloneCopyEdge_inl H D q).mp hw₁₂
        obtain ⟨hv₂₁, hr₂', hx₂'⟩ := (mem_cloneCopyEdge_inl H D q).mp hw₂₁
        obtain ⟨hv₂₂, _, _⟩ := (mem_cloneCopyEdge_inl H D q).mp hw₂₂
        have hv_eq := Finset.card_le_one.mp
          (hlin.card_inter_le_one hf₁ hf₂ fun hEq ↦ hne (by rw [hEq]))
          v₁ (Finset.mem_inter.mpr ⟨hv₁₁, hv₁₂⟩) v₂ (Finset.mem_inter.mpr ⟨hv₂₁, hv₂₂⟩)
        rw [hv_eq, hr₂', hx₂']
      · exact (not_mem_cloneCopyEdge_inr H D q hw₂₁).elim
    · exact (not_mem_cloneCopyEdge_inr H D q hw₁₁).elim
  · rcases w₁ with ⟨v₁, r₁', x₁'⟩ | w₁
    · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | w₂
      · obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₂
        obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₂; rfl
      · exact (not_mem_cloneCopyEdge_inr H D q hw₂₁).elim
    · exact (not_mem_cloneCopyEdge_inr H D q hw₁₁).elim
  · rcases w₁ with ⟨v₁, r₁', x₁'⟩ | w₁
    · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | w₂
      · obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₁
        obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₁; rfl
      · exact (not_mem_cloneCopyEdge_inr H D q hw₂₂).elim
    · exact (not_mem_cloneCopyEdge_inr H D q hw₁₂).elim
  · by_cases hs : s₁ = s₂
    · subst hs
      rcases w₁ with ⟨v₁, r₁', x₁'⟩ | ⟨s₁', j₁, y₁⟩
      · obtain ⟨_, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₁
        obtain ⟨_, r₂eq, x₂eq⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₂
        exact (hne (by rw [r₂eq, x₂eq])).elim
      · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | ⟨s₂', j₂, y₂⟩
        · obtain ⟨_, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₁
          obtain ⟨_, r₂eq, x₂eq⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₂
          exact (hne (by rw [r₂eq, x₂eq])).elim
        · obtain ⟨rfl, hy₁₁⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₁₁
          obtain ⟨_, hy₁₂⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₁₂
          obtain ⟨rfl, hy₂₁⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₂₁
          obtain ⟨_, hy₂₂⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₂₂
          have h1 := hy₁₁.symm.trans hy₁₂
          have h2 := hy₂₁.symm.trans hy₂₂
          have hmul : (((j₁.val : ZMod q) - (j₂.val : ZMod q)) *
              ((r₁.val : ZMod q) - (r₂.val : ZMod q))) = 0 := by
            calc ((j₁.val : ZMod q) - (j₂.val : ZMod q)) * ((r₁.val : ZMod q) - (r₂.val : ZMod q))
                = (x₁ + ((j₁.val + 1 : ℕ) : ZMod q) * (r₁.val : ZMod q) -
                    (x₂ + ((j₁.val + 1 : ℕ) : ZMod q) * (r₂.val : ZMod q))) -
                  (x₁ + ((j₂.val + 1 : ℕ) : ZMod q) * (r₁.val : ZMod q) -
                    (x₂ + ((j₂.val + 1 : ℕ) : ZMod q) * (r₂.val : ZMod q))) := by push_cast; ring
              _ = 0 := by rw [h1, h2, sub_self, sub_self, sub_zero]
          have hr_ne : (r₁.val : ZMod q) ≠ (r₂.val : ZMod q) := fun hr_eq ↦ by
            have hr' : r₁ = r₂ := Fin.ext (slopeClone_natCast_zmod_injOn (r₁.isLt.trans_le hDq)
              (r₂.isLt.trans_le hDq) hr_eq)
            subst hr'; exact hne (congrArg (cloneCrossEdge H D q s₂' r₁) (add_right_cancel h1))
          have hj : j₁ = j₂ := Fin.ext (slopeClone_natCast_zmod_injOn
            (j₁.isLt.trans_le (by omega : k - 1 ≤ q)) (j₂.isLt.trans_le (by omega : k - 1 ≤ q))
            (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr_ne))))
          rw [hy₁₁, hy₂₁, hj]
    · rcases w₁ with ⟨v₁, r₁', x₁'⟩ | ⟨s₁', j₁, y₁⟩
      · rcases w₂ with ⟨v₂, r₂', x₂'⟩ | ⟨s₂', j₂, y₂⟩
        · obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₁₁
          obtain ⟨rfl, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hw₂₁; rfl
        · obtain ⟨rfl, _⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₂₁
          exact (hs ((mem_cloneCrossEdge_inr H D q).mp hw₂₂).1).elim
      · obtain ⟨rfl, _⟩ := (mem_cloneCrossEdge_inr H D q).mp hw₁₁
        exact (hs ((mem_cloneCrossEdge_inr H D q).mp hw₁₂).1).elim

private lemma degree_cloneHypergraph_inl {k n D q : ℕ} (hk : 3 ≤ k) [NeZero q]
    {H : UniformHypergraph k (Fin n)} (hdeg : ∀ v : Fin n, H.degree v ≤ D)
    (v : Fin n) (r : Fin D) (x : ZMod q) :
    (cloneHypergraph hk H D q).degree (Sum.inl (v, r, x)) = D := by
  let S₁ : Finset (Finset (CloneV H D q)) :=
    (H.incEdges v).image (fun e ↦ cloneCopyEdge H D q e r x)
  let S₂ : Finset (Finset (CloneV H D q)) :=
    (Finset.univ : Finset (Fin (D - H.degree v))).image
      (fun t ↦ cloneCrossEdge H D q ⟨v, t⟩ r x)
  have hinc : (cloneHypergraph hk H D q).incEdges (Sum.inl (v, r, x)) = S₁ ∪ S₂ := by
    ext e
    rw [mem_incEdges_iff, mem_cloneHypergraph_edges_iff, Finset.mem_union]
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and, mem_incEdges_iff]
    constructor
    · rintro ⟨(⟨f, hf, r', x', rfl⟩ | ⟨s, r', x', rfl⟩), hmem⟩
      · obtain ⟨hvf, rfl, rfl⟩ := (mem_cloneCopyEdge_inl H D q).mp hmem
        exact Or.inl ⟨f, ⟨hf, hvf⟩, rfl⟩
      · obtain ⟨hvs, rfl, rfl⟩ := (mem_cloneCrossEdge_inl H D q).mp hmem
        rcases s with ⟨u, t⟩
        dsimp only at hvs
        subst hvs
        exact Or.inr ⟨t, rfl⟩
    · rintro (⟨f, ⟨hfE, hvf⟩, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨Or.inl ⟨f, hfE, r, x, rfl⟩, (mem_cloneCopyEdge_inl H D q).mpr ⟨hvf, rfl, rfl⟩⟩
      · exact ⟨Or.inr ⟨⟨v, t⟩, r, x, rfl⟩, (mem_cloneCrossEdge_inl H D q).mpr ⟨rfl, rfl, rfl⟩⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨f, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨t, _, hEq⟩
    exact cloneCopyEdge_ne_cloneCrossEdge hk H D q f r x ⟨v, t⟩ r x hEq.symm
  have hinj₁ : Set.InjOn (fun e ↦ cloneCopyEdge H D q e r x) (H.incEdges v) := fun e₁ he₁ e₂ _ hEq ↦
    (cloneCopyEdge_eq_of_mem hk H D q
      (mem_incEdges_iff.mp (Finset.mem_coe.mp he₁)).1 hEq).1
  have hinj₂ : Function.Injective (fun t : Fin (D - H.degree v) ↦
      cloneCrossEdge H D q ⟨v, t⟩ r x) := fun t₁ t₂ hEq ↦ by
    have hp := cloneCrossEdge_eq hk H D q hEq
    exact eq_of_heq (Sigma.ext_iff.mp hp.1).2
  have hS₁ : #S₁ = H.degree v := by
    rw [Finset.card_image_of_injOn hinj₁, degree_def]
  have hS₂ : #S₂ = D - H.degree v := by
    rw [Finset.card_image_of_injective _ hinj₂, Finset.card_univ, Fintype.card_fin]
  rw [degree_def, hinc, Finset.card_union_of_disjoint hdisj, hS₁, hS₂]
  exact Nat.add_sub_of_le (hdeg v)

private lemma degree_cloneHypergraph_inr {k n D q : ℕ} (hk : 3 ≤ k) [NeZero q]
    (H : UniformHypergraph k (Fin n)) (s₀ : CloneSlot H D) (j₀ : Fin (k - 1)) (y : ZMod q) :
    (cloneHypergraph hk H D q).degree (Sum.inr (s₀, j₀, y)) = D := by
  let g : Fin D → Finset (CloneV H D q) :=
    fun r ↦ cloneCrossEdge H D q s₀ r (y - ((j₀.val + 1 : ℕ) : ZMod q) * (r.val : ZMod q))
  have hinc : (cloneHypergraph hk H D q).incEdges (Sum.inr (s₀, j₀, y)) =
      (Finset.univ : Finset (Fin D)).image g := by
    ext e
    simp only [mem_incEdges_iff, mem_cloneHypergraph_edges_iff, Finset.mem_image,
      Finset.mem_univ, true_and, g]
    constructor
    · rintro ⟨(⟨f, _, r, x, rfl⟩ | ⟨s, r, x, rfl⟩), hmem⟩
      · exact (not_mem_cloneCopyEdge_inr H D q hmem).elim
      · obtain ⟨rfl, hy⟩ := (mem_cloneCrossEdge_inr H D q).mp hmem
        refine ⟨r, ?_⟩
        rw [hy, add_sub_cancel_right]
    · rintro ⟨r, rfl⟩
      exact ⟨Or.inr ⟨s₀, r, _, rfl⟩, (mem_cloneCrossEdge_inr H D q).mpr ⟨rfl, by ring⟩⟩
  have hinj : Function.Injective g := fun r₁ r₂ hEq ↦ (cloneCrossEdge_eq hk H D q hEq).2.1
  rw [degree_def, hinc, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma slopeClone_regular_reduction {k : ℕ} (hk : 3 ≤ k)
    {D₀ : ℕ} (hD₀ : 2 ≤ D₀) {C c : ℝ} (hC : 0 ≤ C) (_hc : 0 ≤ c)
    (hAKS : ∀ {n D : ℕ} (H : UniformHypergraph k (Fin n)),
      D₀ ≤ D → H.IsLinear → (∀ v : Fin n, H.degree v = D) →
        ∃ M : Finset (Finset (Fin n)),
          M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
            ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
              C * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c)
    {n D : ℕ} (hD : D₀ ≤ D) (H : UniformHypergraph k (Fin n)) (hlin : H.IsLinear)
    (hdeg : ∀ v : Fin n, H.degree v ≤ D) :
    ∃ M₀ : Finset (Finset (Fin n)),
      M₀ ⊆ H.edges ∧ (M₀ : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        ((n : ℝ) - (k : ℝ) * (#M₀ : ℝ)) ≤
          C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c +
            ((∑ v : Fin n, (D - H.degree v) : ℕ) : ℝ) / (D : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max k D + 1)
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  let G := cloneHypergraph hk H D q
  have hG_lin : G.IsLinear := isLinear_cloneHypergraph hk hq_prime (by omega) (by omega) hlin
  have hG_deg : ∀ w : CloneV H D q, G.degree w = D
    | Sum.inl (v, r, x) => degree_cloneHypergraph_inl hk hdeg v r x
    | Sum.inr (s, j, y) => degree_cloneHypergraph_inr hk H s j y
  let m : ℕ := Fintype.card (CloneV H D q)
  let φ : CloneV H D q ≃ Fin m := Fintype.equivFin (CloneV H D q)
  have hGfin_deg : ∀ u : Fin m, (G.mapEquiv φ).degree u = D := fun u ↦ by
    rw [degree_mapEquiv G φ u]; exact hG_deg (φ.symm u)
  obtain ⟨M_fin, hM_fin, hdisj_fin, hbound_fin⟩ :=
    hAKS (G.mapEquiv φ) hD (hG_lin.mapEquiv φ) hGfin_deg
  obtain ⟨M_hat, hM_hat, hdisj_hat, hcard_M_hat⟩ := matching_mapEquiv_back φ G hM_fin hdisj_fin
  let isCopy : Finset (CloneV H D q) → Prop :=
    fun e ↦ ∃ f ∈ H.edges, ∃ (r : Fin D) (x : ZMod q), cloneCopyEdge H D q f r x = e
  let isCross : Finset (CloneV H D q) → Prop :=
    fun e ↦ ∃ (s : CloneSlot H D) (r : Fin D) (x : ZMod q), cloneCrossEdge H D q s r x = e
  classical
  let M_copy := M_hat.filter isCopy
  let M_cross := M_hat.filter isCross
  have hdisj_cc : Disjoint M_copy M_cross := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨f, _, r₁, x₁, rfl⟩ := (Finset.mem_filter.mp he₁).2
    obtain ⟨s, r₂, x₂, hEq⟩ := (Finset.mem_filter.mp he₂).2
    exact cloneCopyEdge_ne_cloneCrossEdge hk H D q f r₁ x₁ s r₂ x₂ hEq.symm
  have hunion_cc : M_hat = M_copy ∪ M_cross := by
    ext e; simp only [M_copy, M_cross, Finset.mem_union, Finset.mem_filter, isCopy, isCross]
    exact ⟨fun he ↦ ((mem_cloneHypergraph_edges_iff hk H D q).mp (hM_hat he)).imp
      (fun h1 ↦ ⟨he, h1⟩) (fun h2 ↦ ⟨he, h2⟩), fun h ↦ h.elim And.left And.left⟩
  have hcard_hat_eq : #M_hat = #M_copy + #M_cross := by
    rw [hunion_cc, Finset.card_union_of_disjoint hdisj_cc]
  let S : ℕ := ∑ v : Fin n, (D - H.degree v)
  have hcard_slot : Fintype.card (CloneSlot H D) = S := by simp [CloneSlot, S]
  have hm_eq : m = n * D * q + S * (k - 1) * q := by
    simp only [m, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, hcard_slot]
    ring
  let W := CloneSlot H D × Fin (k - 1) × ZMod q
  let inrProj : Finset (CloneV H D q) → Finset W :=
    fun e ↦ (Finset.univ : Finset W).filter fun w ↦ Sum.inr w ∈ e
  have hinr_card : ∀ e ∈ M_cross, #(inrProj e) = k - 1 := fun e he ↦ by
    obtain ⟨s, r, x, rfl⟩ := (Finset.mem_filter.mp he).2
    let f : Fin (k - 1) → W := fun j ↦ (s, j, x + ((j.val + 1 : ℕ) : ZMod q) * (r.val : ZMod q))
    have hinj : Function.Injective f := fun _ _ hEq ↦ (Prod.mk.inj (Prod.mk.inj hEq).2).1
    have himg : inrProj (cloneCrossEdge H D q s r x) = Finset.univ.image f := by
      ext ⟨s', j, y⟩
      simp only [inrProj, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_cloneCrossEdge_inr H D q, Finset.mem_image]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨j, by simp [f, h1, h2]⟩, fun ⟨j', hj'⟩ ↦ ?_⟩
      rcases Prod.mk.inj hj' with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hinr_disj : (M_cross : Set (Finset (CloneV H D q))).PairwiseDisjoint inrProj :=
    fun _ he₁ _ he₂ hne ↦ Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ Finset.disjoint_left.mp
      (hdisj_hat (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1 hne)
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hcross_mul_le : (k - 1) * #M_cross ≤ S * (k - 1) * q := by
    have hsum : ∑ e ∈ M_cross, #(inrProj e) = (k - 1) * #M_cross := by
      rw [Finset.sum_congr rfl fun e he ↦ hinr_card e he, Finset.sum_const, smul_eq_mul, mul_comm]
    have hcardW : Fintype.card W = S * (k - 1) * q := by
      simp [W, Fintype.card_prod, Fintype.card_fin, ZMod.card, hcard_slot, mul_assoc]
    rw [← hsum, ← Finset.card_biUnion hinr_disj, ← hcardW]; exact Finset.card_le_univ _
  have hcross_le : #M_cross ≤ S * q :=
    Nat.le_of_mul_le_mul_left (by nlinarith [hcross_mul_le]) (by omega : 0 < k - 1)
  let slice : Fin D × ZMod q → Finset (Finset (Fin n)) :=
    fun p ↦ H.edges.filter fun f ↦ cloneCopyEdge H D q f p.1 p.2 ∈ M_copy
  let liftCopy : Fin D × ZMod q → Finset (Fin n) → Finset (CloneV H D q) :=
    fun p f ↦ cloneCopyEdge H D q f p.1 p.2
  have hM_copy_bi : M_copy = (Finset.univ : Finset (Fin D × ZMod q)).biUnion fun p ↦
      (slice p).image (liftCopy p) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, slice,
      Finset.mem_filter, liftCopy]
    exact ⟨fun he ↦ let ⟨f, hf, r, x, hEq⟩ := (Finset.mem_filter.mp he).2
      ⟨(r, x), f, ⟨hf, hEq.symm ▸ he⟩, hEq⟩, fun ⟨_, _, ⟨_, he⟩, hEq⟩ ↦ hEq ▸ he⟩
  have hbi_disj :
      ((Finset.univ : Finset (Fin D × ZMod q)) : Set (Fin D × ZMod q)).PairwiseDisjoint
        fun p ↦ (slice p).image (liftCopy p) := fun _ _ _ _ hpne ↦
    Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
      rcases Finset.mem_image.mp he₁ with ⟨f₁, hf₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨f₂, _, hEq⟩
      have hp := cloneCopyEdge_eq_of_mem hk H D q (Finset.mem_filter.mp hf₁).1 hEq.symm
      exact hpne (Prod.ext hp.2.1 hp.2.2)
  have hsum_slice : ∑ p : Fin D × ZMod q, #(slice p) = #M_copy := by
    have hinj_p : ∀ p : Fin D × ZMod q, Set.InjOn (liftCopy p) (slice p) := fun _ _ hf₁ _ _ hEq ↦
      (cloneCopyEdge_eq_of_mem hk H D q (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).1 hEq).1
    calc ∑ p : Fin D × ZMod q, #(slice p)
        = ∑ p : Fin D × ZMod q, #((slice p).image (liftCopy p)) :=
          Finset.sum_congr rfl fun p _ ↦ (Finset.card_image_of_injOn (hinj_p p)).symm
      _ = #M_copy := by rw [← Finset.card_biUnion hbi_disj, ← hM_copy_bi]
  have hcard_prod : #(Finset.univ : Finset (Fin D × ZMod q)) = D * q := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card q]
  have hD_pos : 0 < D := by omega
  have hex_slice : ∃ p : Fin D × ZMod q, #M_copy ≤ (D * q) * #(slice p) := by
    by_contra hlt; push Not at hlt
    have hlt_sum : ∑ p : Fin D × ZMod q, (D * q) * #(slice p) < ∑ _p : Fin D × ZMod q, #M_copy :=
      Finset.sum_lt_sum_of_nonempty ⟨(⟨0, hD_pos⟩, 0), Finset.mem_univ _⟩ (fun p _ ↦ hlt p)
    rw [← Finset.mul_sum, hsum_slice, Finset.sum_const, hcard_prod, smul_eq_mul] at hlt_sum
    exact Nat.lt_irrefl _ hlt_sum
  obtain ⟨p, hp⟩ := hex_slice
  let M₀ := slice p
  have hM₀_disj : (M₀ : Set (Finset (Fin n))).PairwiseDisjoint id := fun f₁ hf₁ f₂ hf₂ hne ↦ by
    have hcopy_ne : liftCopy p f₁ ≠ liftCopy p f₂ := fun hEq ↦ hne <|
      (cloneCopyEdge_eq_of_mem hk H D q (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).1 hEq).1
    have hdisj_copy := hdisj_hat
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)).2).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)).2).1 hcopy_ne
    exact Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ Finset.disjoint_left.mp hdisj_copy
      ((mem_cloneCopyEdge_inl H D q).mpr ⟨hv₁, rfl, rfl⟩)
      ((mem_cloneCopyEdge_inl H D q).mpr ⟨hv₂, rfl, rfl⟩)
  have hS_le : S ≤ n * D :=
    (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le D _).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have hm_le : m ≤ k * n * D * q := by
    have hk1 : 1 + (k - 1) = k := by omega
    calc m = n * D * q + S * (k - 1) * q := hm_eq
      _ ≤ n * D * q + n * D * (k - 1) * q :=
          Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.mul_le_mul_right (k - 1) hS_le)) _
      _ = (1 + (k - 1)) * n * D * q := by ring
      _ = k * n * D * q := by rw [hk1]
  have hD_pos_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hDq_pos : (0 : ℝ) < (D : ℝ) * (q : ℝ) := mul_pos hD_pos_real (by exact_mod_cast hq_prime.pos)
  have hbound_hat : (m : ℝ) - (k : ℝ) * (#M_hat : ℝ) ≤
      C * (m : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c :=
    hcard_M_hat ▸ hbound_fin
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
  have hm_real : (m : ℝ) = (n : ℝ) * (D : ℝ) * (q : ℝ) + (S : ℝ) * ((k : ℝ) - 1) * (q : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hm_eq; push_cast at h; rwa [hk1_cast] at h
  have hm_le_real : (m : ℝ) ≤ (k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hm_le; push_cast at h; exact h
  have haks_nn : 0 ≤ C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hD_pos_real.le _))
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hD_pos)) c)
  have hhat_le : (m : ℝ) - (k : ℝ) * (#M_hat : ℝ) ≤
      C * (k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ) *
        (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := by
    calc (m : ℝ) - (k : ℝ) * (#M_hat : ℝ)
        ≤ (m : ℝ) * (C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) := by
          linarith [hbound_hat]
      _ ≤ ((k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ)) *
            (C * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) :=
          mul_le_mul_of_nonneg_right hm_le_real haks_nn
      _ = C * (k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ) *
            (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := by ring
  have hcross_mul_real : ((k : ℝ) - 1) * (#M_cross : ℝ) ≤ (S : ℝ) * ((k : ℝ) - 1) * (q : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcross_mul_le; push_cast at h; rwa [hk1_cast] at h
  have hcross_real : (#M_cross : ℝ) ≤ (S : ℝ) * (q : ℝ) := by exact_mod_cast hcross_le
  have hp_real : (#M_copy : ℝ) ≤ (D : ℝ) * (q : ℝ) * (#M₀ : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hp; push_cast at h; exact h
  have hhat_cast : (#M_hat : ℝ) = (#M_copy : ℝ) + (#M_cross : ℝ) := by exact_mod_cast hcard_hat_eq
  have hscaled : ((D : ℝ) * (q : ℝ)) * ((n : ℝ) - (k : ℝ) * (#M₀ : ℝ)) ≤
      (C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c +
        (S : ℝ) / (D : ℝ)) * ((D : ℝ) * (q : ℝ)) := by
    have hlhs : ((D : ℝ) * (q : ℝ)) * ((n : ℝ) - (k : ℝ) * (#M₀ : ℝ)) ≤
        (n : ℝ) * (D : ℝ) * (q : ℝ) - (k : ℝ) * (#M_copy : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    have hmid : (n : ℝ) * (D : ℝ) * (q : ℝ) - (k : ℝ) * (#M_copy : ℝ) ≤
        ((m : ℝ) - (k : ℝ) * (#M_hat : ℝ)) + (S : ℝ) * (q : ℝ) := by
      have hk_split : (k : ℝ) * (#M_cross : ℝ) =
          ((k : ℝ) - 1) * (#M_cross : ℝ) + (#M_cross : ℝ) := by ring
      have hSq_split : (S : ℝ) * ((k : ℝ) - 1) * (q : ℝ) + (S : ℝ) * (q : ℝ) =
          (S : ℝ) * (k : ℝ) * (q : ℝ) := by ring
      have hM_split : (k : ℝ) * (#M_hat : ℝ) =
          (k : ℝ) * (#M_copy : ℝ) + (k : ℝ) * (#M_cross : ℝ) := by rw [hhat_cast]; ring
      linarith
    have hrhs_eq :
        (C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c +
          (S : ℝ) / (D : ℝ)) * ((D : ℝ) * (q : ℝ)) =
        C * (k : ℝ) * (n : ℝ) * (D : ℝ) * (q : ℝ) *
          (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c + (S : ℝ) * (q : ℝ) := by
      field_simp [hD_pos_real.ne']
    linarith [hlhs, hmid, hhat_le, hrhs_eq]
  exact ⟨M₀, Finset.filter_subset _ _, hM₀_disj,
    le_of_mul_le_mul_right (by rwa [mul_comm ((D : ℝ) * (q : ℝ))] at hscaled) hDq_pos⟩

private lemma alonKimSpencer_nearRegular_fin (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {n : ℕ} (H : UniformHypergraph k (Fin n)),
                H.IsLinear →
                (∀ v : Fin n,
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Finset (Finset (Fin n)),
                  M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                    ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                      (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
  obtain ⟨D₀, hD₀, C, hC, c, hc, hAKS⟩ :=
    Combinatorics.LinearNibble.alonKimSpencer_regular_nearPerfectMatching_proof k hk
  let A : ℝ := c + 1
  have hA : 1 ≤ A := by linarith
  refine ⟨A, hA, 1 / 2, by norm_num, by norm_num, fun θ hθ_pos hθ_lt ↦ ?_⟩
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  let M₀ : ℝ := C * (k : ℝ) * (2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * (2 : ℝ) ^ c
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let α : ℝ := θ / ((k : ℝ) - 1)
  have hα_pos : 0 < α := div_pos hθ_pos hk_sub_pos
  obtain ⟨X, hX⟩ :=
    ((tendsto_rpow_atTop hα_pos).eventually_ge_atTop (2 * M₀)).exists_forall_of_atTop
  let a₀ : ℝ := max (max 10 ((D₀ : ℝ) + 1)) (max (Real.exp 8) X)
  have ha₀ : 10 ≤ a₀ := (le_max_left 10 _).trans (le_max_left _ _)
  refine ⟨a₀, ha₀, fun a ε B ha hε hB hBa hBε {n} H hlin hdeg ↦ ?_⟩
  have ha10 : 10 ≤ a := ha₀.trans ha
  have haD₀ : (D₀ : ℝ) + 1 ≤ a := ((le_max_right 10 _).trans (le_max_left _ _)).trans ha
  have haExp : Real.exp 8 ≤ a := ((le_max_left _ X).trans (le_max_right _ _)).trans ha
  have haX : X ≤ a := ((le_max_right _ X).trans (le_max_right _ _)).trans ha
  have ha_pos : 0 < a := by linarith
  have hlog8 : 8 ≤ Real.log a := by
    rw [← Real.log_exp 8]
    exact Real.log_le_log (Real.exp_pos 8) haExp
  have hlog1 : 1 ≤ Real.log a := by linarith
  have hlogA_ge8 : 8 ≤ (Real.log a) ^ A :=
    hlog8.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hlog1 hA)
  have hB_pos : 0 < B := by linarith
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  by_cases hB4 : B < 4
  · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    have hBpow : 1 / 4 ≤ B ^ (-1 + θ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hB (by linarith : (-1 : ℝ) ≤ -1 + θ)
      have h2 : (4 : ℝ) ^ (-1 : ℝ) ≤ B ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, Real.rpow_neg_one]
        exact inv_anti₀ hB_pos hB4.le
      norm_num at h2
      exact h2.trans h1
    have hprod1 : 1 ≤ B ^ (-1 + θ) * (Real.log a) ^ A := by
      have h1 : (1 : ℝ) ≤ (1 / 4 : ℝ) * 8 := by norm_num
      exact h1.trans (mul_le_mul hBpow hlogA_ge8 (by norm_num) (Real.rpow_nonneg hB_pos.le _))
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hprod1
  · have hB_ge4 : 4 ≤ B := le_of_not_gt hB4
    have hε_le : ε ≤ 1 / 4 := by nlinarith only [hBε, hB_ge4, hε]
    let D : ℕ := Nat.floor ((1 + ε) * a)
    have h1ε_nn : 0 ≤ (1 + ε) * a := by positivity
    have ha_le_mul : a ≤ (1 + ε) * a :=
      le_mul_of_one_le_left ha_pos.le (by linarith only [hε])
    have hD_lt : (D₀ : ℝ) < (D : ℝ) + 1 := by
      have hfl := Nat.lt_floor_add_one ((1 + ε) * a)
      linarith only [hfl, ha_le_mul, haD₀]
    have hD_ge : D₀ ≤ D := by
      have hD₀_lt : (D₀ : ℝ) < ((D + 1 : ℕ) : ℝ) := by push_cast; exact hD_lt
      have hnat : D₀ < D + 1 := by exact_mod_cast hD₀_lt
      omega
    have hD_ge_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    have hD_le_real : (D : ℝ) ≤ (1 + ε) * a := Nat.floor_le h1ε_nn
    have hD_ge_half : a / 2 ≤ (D : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((1 + ε) * a)
      linarith only [hfl, ha_le_mul, ha10]
    have hD_pos_real : (0 : ℝ) < (D : ℝ) := by linarith only [ha_pos, hD_ge_half]
    have hD_le_2a : (D : ℝ) ≤ 2 * a :=
      hD_le_real.trans (mul_le_mul_of_nonneg_right (by linarith only [hε_le]) ha_pos.le)
    have hH_deg_le : ∀ u : Fin n, H.degree u ≤ D := fun u ↦
      (Nat.le_floor_iff h1ε_nn).mpr (hdeg u).2
    obtain ⟨M, hM, hdisj, hred⟩ :=
      slopeClone_regular_reduction hk hD₀ hC hc hAKS hD_ge H hlin hH_deg_le
    have hS_le_real : ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) ≤ (n : ℝ) * (2 * ε * a) := by
      have hsub : (1 + ε) * a - (1 - ε) * a = 2 * ε * a := by ring
      calc ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ)
          = ∑ u : Fin n, ((D : ℝ) - (H.degree u : ℝ)) := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun u _ ↦ Nat.cast_sub (hH_deg_le u)
        _ ≤ ∑ _u : Fin n, 2 * ε * a := Finset.sum_le_sum fun u _ ↦ by
            linarith only [(hdeg u).1, hD_le_real, hsub]
        _ = (n : ℝ) * (2 * ε * a) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hS_div : ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) / (D : ℝ) ≤
        4 * ε * (n : ℝ) := by
      have ha_le_2D : a ≤ 2 * (D : ℝ) := by linarith only [hD_ge_half]
      have h2εa : (n : ℝ) * (2 * ε * a) ≤ (n : ℝ) * (2 * ε * (2 * (D : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ha_le_2D (mul_nonneg (by norm_num) hε))
          (Nat.cast_nonneg n)
      calc ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) / (D : ℝ)
          ≤ ((n : ℝ) * (2 * ε * a)) / (D : ℝ) :=
            div_le_div_of_nonneg_right hS_le_real hD_pos_real.le
        _ ≤ ((n : ℝ) * (2 * ε * (2 * (D : ℝ)))) / (D : ℝ) :=
            div_le_div_of_nonneg_right h2εa hD_pos_real.le
        _ = 4 * ε * (n : ℝ) := by field_simp [hD_pos_real.ne']; ring
    have hε_half : 4 * ε ≤ (1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
      have hε_B : ε ≤ B ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ hB_pos]
        linarith only [hBε]
      have hε_Bθ : ε ≤ B ^ (-1 + θ) :=
        hε_B.trans (Real.rpow_le_rpow_of_exponent_le hB (by linarith only [hθ_pos]))
      have hBθ_nn : 0 ≤ B ^ (-1 + θ) := Real.rpow_nonneg hB_pos.le _
      have h1 : 4 * ε ≤ 4 * B ^ (-1 + θ) := mul_le_mul_of_nonneg_left hε_Bθ (by norm_num)
      have h4le : (4 : ℝ) ≤ (1 / 2 : ℝ) * (Real.log a) ^ A := by linarith only [hlogA_ge8]
      calc 4 * ε ≤ 4 * B ^ (-1 + θ) := h1
        _ ≤ ((1 / 2 : ℝ) * (Real.log a) ^ A) * B ^ (-1 + θ) :=
            mul_le_mul_of_nonneg_right h4le hBθ_nn
        _ = (1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by ring
    have hD_rpow : (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) ≤
        (2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * a ^ (-((k : ℝ) - 1)⁻¹) := by
      have h1 : (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) ≤ (a / 2) ^ (-((k : ℝ) - 1)⁻¹) :=
        Real.rpow_le_rpow_of_nonpos (div_pos ha_pos (by norm_num)) hD_ge_half
          (neg_nonpos.mpr (inv_nonneg.mpr hk_sub_pos.le))
      have h2 : (a / 2) ^ (-((k : ℝ) - 1)⁻¹) =
          (2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * a ^ (-((k : ℝ) - 1)⁻¹) := by
        rw [div_eq_mul_inv, Real.mul_rpow ha_pos.le (by positivity),
          ← Real.rpow_neg_one 2, ← Real.rpow_mul (by norm_num), neg_one_mul, neg_neg, mul_comm]
      exact h1.trans_eq h2
    have hD_log : (Real.log (D : ℝ)) ^ c ≤ (2 : ℝ) ^ c * (Real.log a) ^ A := by
      have hD_le_a2 : (D : ℝ) ≤ a ^ 2 := by
        calc (D : ℝ) ≤ 2 * a := hD_le_2a
          _ ≤ a * a := mul_le_mul_of_nonneg_right (by linarith only [ha10]) ha_pos.le
          _ = a ^ 2 := (sq a).symm
      have hlogD_le : Real.log (D : ℝ) ≤ 2 * Real.log a := by
        calc Real.log (D : ℝ) ≤ Real.log (a ^ 2) := Real.log_le_log hD_pos_real hD_le_a2
          _ = 2 * Real.log a := by rw [Real.log_pow]; norm_num
      have hc1 : (Real.log (D : ℝ)) ^ c ≤ (2 * Real.log a) ^ c :=
        Real.rpow_le_rpow (Real.log_nonneg hD_ge_one) hlogD_le hc
      have hc2 : (2 * Real.log a) ^ c = (2 : ℝ) ^ c * (Real.log a) ^ c :=
        Real.mul_rpow (by norm_num) (by linarith only [hlog1])
      have hc3 : (Real.log a) ^ c ≤ (Real.log a) ^ A :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by dsimp only [A]; linarith only)
      exact (hc1.trans_eq hc2).trans
        (mul_le_mul_of_nonneg_left hc3 (Real.rpow_nonneg (by norm_num) c))
    have hAKS_half :
        C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c ≤
          (1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
      have hstep1 :
          C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c ≤
            M₀ * a ^ (-((k : ℝ) - 1)⁻¹) * (Real.log a) ^ A := by
        have hmul := mul_le_mul hD_rpow hD_log (Real.rpow_nonneg (Real.log_nonneg hD_ge_one) c)
          (by positivity)
        calc C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c
            = (C * (k : ℝ)) * ((D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) := by ring
          _ ≤ (C * (k : ℝ)) * (((2 : ℝ) ^ (((k : ℝ) - 1)⁻¹) * a ^ (-((k : ℝ) - 1)⁻¹)) *
                ((2 : ℝ) ^ c * (Real.log a) ^ A)) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = M₀ * a ^ (-((k : ℝ) - 1)⁻¹) * (Real.log a) ^ A := by dsimp only [M₀]; ring
      have hM₀_a : M₀ * a ^ (-α) ≤ 1 / 2 := by
        have hX_a : 2 * M₀ ≤ a ^ α := hX a haX
        have ha_α_pos : 0 < a ^ α := Real.rpow_pos_of_pos ha_pos α
        rw [Real.rpow_neg ha_pos.le]
        calc M₀ * (a ^ α)⁻¹ ≤ ((1 / 2 : ℝ) * a ^ α) * (a ^ α)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith only [hX_a]) (inv_nonneg.mpr ha_α_pos.le)
          _ = 1 / 2 := by rw [mul_assoc, mul_inv_cancel₀ ha_α_pos.ne', mul_one]
      have hB_a : a ^ (-((k : ℝ) - 1)⁻¹) ≤ a ^ (-α) * B ^ (-1 + θ) := by
        have hB1θ : B ^ (1 - θ) ≤ (a ^ (((k : ℝ) - 1)⁻¹)) ^ (1 - θ) :=
          Real.rpow_le_rpow hB_pos.le hBa (by linarith only [hθ_lt])
        rw [← Real.rpow_mul ha_pos.le] at hB1θ
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos hB_pos _) hB1θ
        rw [← Real.rpow_neg ha_pos.le, ← Real.rpow_neg hB_pos.le,
          show -(1 - θ) = -1 + θ by ring] at hinv
        have hsplit : -((k : ℝ) - 1)⁻¹ = -α + -(((k : ℝ) - 1)⁻¹ * (1 - θ)) := by
          dsimp only [α]; ring
        rw [hsplit, Real.rpow_add ha_pos]
        exact mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg ha_pos.le _)
      have hlogA_nn : 0 ≤ (Real.log a) ^ A := Real.rpow_nonneg (by linarith only [hlog1]) A
      calc C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c
          ≤ M₀ * a ^ (-((k : ℝ) - 1)⁻¹) * (Real.log a) ^ A := hstep1
        _ ≤ (M₀ * a ^ (-α)) * (B ^ (-1 + θ) * (Real.log a) ^ A) := by
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hB_a hM₀_nn) hlogA_nn
            simpa only [mul_assoc] using h1
        _ ≤ (1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by
            have hBθ_nn : 0 ≤ B ^ (-1 + θ) := Real.rpow_nonneg hB_pos.le (-1 + θ)
            have h2 := mul_le_mul_of_nonneg_right hM₀_a (mul_nonneg hBθ_nn hlogA_nn)
            simpa only [mul_assoc] using h2
    refine ⟨M, hM, hdisj, ?_⟩
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc (n : ℝ) - (k : ℝ) * (#M : ℝ)
        ≤ C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c +
            ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) / (D : ℝ) := hred
      _ ≤ (n : ℝ) * (C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c) +
            (n : ℝ) * (4 * ε) := by
            have heq : C * (k : ℝ) * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                (Real.log (D : ℝ)) ^ c =
              (n : ℝ) * (C * (k : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                (Real.log (D : ℝ)) ^ c) := by ring
            have h2 : ((∑ u : Fin n, (D - H.degree u) : ℕ) : ℝ) / (D : ℝ) ≤
                (n : ℝ) * (4 * ε) := by
              rw [mul_comm (n : ℝ)]; exact hS_div
            rw [heq]
            exact add_le_add le_rfl h2
      _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A) +
            (n : ℝ) * ((1 / 2 : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A) :=
          add_le_add (mul_le_mul_of_nonneg_left hAKS_half hn_nn)
            (mul_le_mul_of_nonneg_left hε_half hn_nn)
      _ = (n : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by ring

/-- **Near-regular Alon–Kim–Spencer bound via `Fin D × ZMod q` slope-cloning regularization**:
for every `k ≥ 3`, there exist `A ≥ 1` and `θ₀ ∈ (0, 1)` such that for every `θ ∈ (0, θ₀)`
there exists `a₀ ≥ 10` such that any linear `k`-uniform hypergraph `H` on a finite type `V` with
`(1 - ε) * a ≤ H.degree v ≤ (1 + ε) * a` (`a ≥ a₀`, `ε ≥ 0`, `1 ≤ B ≤ a ^ (1/(k-1))`,
`B * ε ≤ 1`) has a matching leaving at most `|V| * B ^ (-1 + θ) * (log a) ^ A` vertices
uncovered. -/
theorem alonKimSpencer_nearRegular_nearPerfectMatching.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
                H.IsLinear →
                (∀ v : V,
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Finset (Finset V),
                  M ⊆ H.edges ∧ (M : Set (Finset V)).PairwiseDisjoint id ∧
                    ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                      (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    (#(Finset.univ \ M.biUnion id) : ℝ) ≤
                      (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (Fintype.card V : ℝ) / (k : ℝ) ≤
                      (#M : ℝ) := by
  obtain ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, hgk⟩ := alonKimSpencer_nearRegular_fin k hk
  refine ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, fun θ hθ_pos hθ_lt ↦ ?_⟩
  obtain ⟨a₀, ha₀, hgkθ⟩ := hgk θ hθ_pos hθ_lt
  refine ⟨a₀, ha₀, fun a ε B ha hε hB hBa hBε {V} _ _ H hlin hdeg ↦ ?_⟩
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hdeg' : ∀ u : Fin (Fintype.card V),
      (1 - ε) * a ≤ ((H.mapEquiv φ).degree u : ℝ) ∧
        ((H.mapEquiv φ).degree u : ℝ) ≤ (1 + ε) * a := fun u ↦ by
    rw [degree_mapEquiv H φ u]; exact hdeg (φ.symm u)
  obtain ⟨M', hM', hdisj', hbound⟩ :=
    hgkθ a ε B ha hε hB hBa hBε (H.mapEquiv φ) (hlin.mapEquiv φ) hdeg'
  obtain ⟨M, hM, hdisj, hcardM⟩ := matching_mapEquiv_back φ H hM' hdisj'
  have hmain : ((Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
      (Fintype.card V : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A := by rw [hcardM]; exact hbound
  have hsdiff_eq : (#(Finset.univ \ M.biUnion id) : ℝ) =
      (Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ) := by
    rw [card_sdiff_biUnion_of_pairwiseDisjoint hM hdisj,
      Nat.cast_sub (mul_card_le_card_of_pairwiseDisjoint hM hdisj), Nat.cast_mul]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlower :
      (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (Fintype.card V : ℝ) / (k : ℝ) ≤ (#M : ℝ) := by
    rw [div_le_iff₀ hkpos, mul_comm (#M : ℝ) (k : ℝ)]; linarith
  exact ⟨M, hM, hdisj, hmain, hsdiff_eq ▸ hmain, hlower⟩

end SlopeCloningAndCorollaries

end TauCeti.UniformHypergraph

namespace Hypergraph

section AlonKimSpencerCorollaries

/-- Universe-polymorphic Alon–Kim–Spencer near-perfect-matching theorem for strictly `D`-regular
(`D ≥ D₀`) linear `k`-uniform (`k ≥ 3`) set-based `Hypergraph V` with `V(H).Finite`. -/
theorem alonKimSpencer_regular_nearPerfectMatching.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ c : ℝ, 0 ≤ c ∧
          ∀ {V : Type u} (H : Hypergraph V) {D : ℕ},
            V(H).Finite → H.IsUniform k → H.IsLinear → D₀ ≤ D →
              (∀ v ∈ V(H), H.degree v = D) →
              ∃ M : Set (Set V),
                M ⊆ E(H) ∧ M.Pairwise Disjoint ∧
                  ((V(H).ncard : ℝ) - (k : ℝ) * (M.ncard : ℝ)) ≤
                    C * (V(H).ncard : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                      (Real.log (D : ℝ)) ^ c ∧
                  ((V(H) \ ⋃₀ M).ncard : ℝ) ≤
                    C * (V(H).ncard : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) *
                      (Real.log (D : ℝ)) ^ c := by
  obtain ⟨D₀, hD₀, C, hC, c, hc, haks⟩ :=
    TauCeti.UniformHypergraph.alonKimSpencer_regular_nearPerfectMatching_fintype.{u} k hk
  refine ⟨D₀, hD₀, C, hC, c, hc, fun {V} H {D} hV hu hlin hD hdeg ↦ ?_⟩
  classical
  have hfinU : Finite ↥V(H) := hV.to_subtype
  let _ : Fintype ↥V(H) := Fintype.ofFinite ↥V(H)
  let liftSet : Finset ↥V(H) → Set V := fun s ↦ Subtype.val '' (s : Set ↥V(H))
  have hlift_inj : Function.Injective liftSet := fun s₁ s₂ hEq ↦
    Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective hEq)
  let H₀ : TauCeti.UniformHypergraph k ↥V(H) :=
    { edges := Finset.univ.filter fun s : Finset ↥V(H) ↦ liftSet s ∈ E(H)
      edge_card := fun s hs ↦ by
        rw [← hu.ncard_eq (Finset.mem_filter.mp hs).2,
          Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] }
  have hH₀_lin : H₀.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff]
    intro s₁ hs₁ s₂ hs₂ hne
    refine Finset.card_le_one.mpr fun x hx y hy ↦ Subtype.ext ?_
    rw [Finset.mem_inter] at hx hy
    exact (hlin.inter_subsingleton (Finset.mem_filter.mp hs₁).2 (Finset.mem_filter.mp hs₂).2
      fun hEq ↦ hne (hlift_inj hEq))
      ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩ ⟨⟨y, hy.1, rfl⟩, ⟨y, hy.2, rfl⟩⟩
  have hH₀_deg : ∀ v : ↥V(H), H₀.degree v = D := fun v ↦ by
    have himg : H.incEdges v.val = liftSet '' (H₀.incEdges v : Set (Finset ↥V(H))) := by
      ext e
      simp only [mem_incEdges_iff, Set.mem_image, Finset.mem_coe,
        TauCeti.UniformHypergraph.mem_incEdges_iff, H₀, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨he, hv⟩
        let s : Finset ↥V(H) := (Set.toFinite (Subtype.val ⁻¹' e)).toFinset
        have hs_lift : liftSet s = e := by
          ext x
          simp only [liftSet, s, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset,
            Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨H.mem_vertexSet_of_mem_edgeSet he hx, hx⟩⟩
        exact ⟨s, ⟨hs_lift.symm ▸ he, by simpa [s] using hv⟩, hs_lift⟩
      · rintro ⟨s, ⟨hsE, hvs⟩, rfl⟩
        exact ⟨hsE, Set.mem_image_of_mem Subtype.val hvs⟩
    rw [← hdeg v.val v.property, degree_def, himg, Set.ncard_image_of_injective _ hlift_inj,
      Set.ncard_coe_finset, TauCeti.UniformHypergraph.degree_def]
  obtain ⟨M₀, hM₀, hdisj₀, hmain₀, hsdiff₀⟩ := haks H₀ hD hH₀_lin hH₀_deg
  have hcardV : Fintype.card ↥V(H) = V(H).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let M : Set (Set V) := liftSet '' (M₀ : Set (Finset ↥V(H)))
  have hM : M ⊆ E(H) := by rintro e ⟨s, hs, rfl⟩; exact (Finset.mem_filter.mp (hM₀ hs)).2
  have hdisj : M.Pairwise Disjoint := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
    refine Set.disjoint_left.mpr fun x ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩ ↦ ?_
    obtain rfl := Subtype.ext (h₁.trans h₂.symm)
    exact Finset.disjoint_left.mp (hdisj₀ hs₁ hs₂ fun hEq ↦ hne (congrArg liftSet hEq)) hv₁ hv₂
  have hM_card : M.ncard = #M₀ := by
    rw [Set.ncard_image_of_injective _ hlift_inj, Set.ncard_coe_finset]
  have hsdiff_set : V(H) \ ⋃₀ M = liftSet (Finset.univ \ M₀.biUnion id) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_sUnion, liftSet, Set.mem_image, Finset.mem_coe,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, id_eq, true_and, not_exists,
      not_and, M]
    constructor
    · rintro ⟨hxV, hnot⟩
      exact ⟨⟨x, hxV⟩, fun s hs hxs ↦ hnot (liftSet s) ⟨s, hs, rfl⟩ ⟨⟨x, hxV⟩, hxs, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hyV⟩, hnot, rfl⟩
      refine ⟨hyV, ?_⟩
      rintro _ ⟨s, hs, rfl⟩ ⟨⟨z, hzV⟩, hzs, hzy⟩
      obtain rfl : z = y := hzy
      exact hnot s hs (by convert hzs)
  have hsdiff_card : (V(H) \ ⋃₀ M).ncard = #(Finset.univ \ M₀.biUnion id) := by
    rw [hsdiff_set, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  rw [hcardV] at hmain₀ hsdiff₀
  rw [← hM_card] at hmain₀
  rw [← hsdiff_card] at hsdiff₀
  exact ⟨M, hM, hdisj, hmain₀, hsdiff₀⟩

/-- Unconditional universe-polymorphic near-regular near-perfect-matching bound for set-based
`Hypergraph V` with `V(H).Finite`, `H.IsUniform k` (`k ≥ 3`), `H.IsLinear`, and `(1 ± ε)a`
degree bounds. -/
theorem alonKimSpencer_nearRegular_nearPerfectMatching.{u} (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ →
          ∃ a₀ : ℝ, 10 ≤ a₀ ∧
            ∀ (a ε B : ℝ), a₀ ≤ a → 0 ≤ ε → 1 ≤ B →
              B ≤ a ^ (((k : ℝ) - 1)⁻¹) → B * ε ≤ 1 →
              ∀ {V : Type u} (H : Hypergraph V),
                V(H).Finite → H.IsUniform k → H.IsLinear →
                (∀ v ∈ V(H),
                  (1 - ε) * a ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε) * a) →
                ∃ M : Set (Set V),
                  M ⊆ E(H) ∧ M.Pairwise Disjoint ∧
                    ((V(H).ncard : ℝ) - (k : ℝ) * (M.ncard : ℝ)) ≤
                      (V(H).ncard : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    ((V(H) \ ⋃₀ M).ncard : ℝ) ≤
                      (V(H).ncard : ℝ) * B ^ (-1 + θ) * (Real.log a) ^ A ∧
                    (1 - B ^ (-1 + θ) * (Real.log a) ^ A) * (V(H).ncard : ℝ) / (k : ℝ) ≤
                      (M.ncard : ℝ) := by
  obtain ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, hgk⟩ :=
    TauCeti.UniformHypergraph.alonKimSpencer_nearRegular_nearPerfectMatching.{u} k hk
  refine ⟨A, hA, θ₀, hθ₀_pos, hθ₀_lt, fun θ hθ_pos hθ_lt ↦ ?_⟩
  obtain ⟨a₀, ha₀, hgkθ⟩ := hgk θ hθ_pos hθ_lt
  refine ⟨a₀, ha₀, fun a ε B ha hε hB hBa hBε {V} H hV hu hlin hdeg ↦ ?_⟩
  classical
  have hfinU : Finite ↥V(H) := hV.to_subtype
  let _ : Fintype ↥V(H) := Fintype.ofFinite ↥V(H)
  let liftSet : Finset ↥V(H) → Set V := fun s ↦ Subtype.val '' (s : Set ↥V(H))
  have hlift_inj : Function.Injective liftSet := fun s₁ s₂ hEq ↦
    Finset.coe_injective (Set.image_injective.mpr Subtype.val_injective hEq)
  let H₀ : TauCeti.UniformHypergraph k ↥V(H) :=
    { edges := Finset.univ.filter fun s : Finset ↥V(H) ↦ liftSet s ∈ E(H)
      edge_card := fun s hs ↦ by
        have hsE : liftSet s ∈ E(H) := (Finset.mem_filter.mp hs).2
        rw [← hu.ncard_eq hsE, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_coe_finset] }
  have hH₀_lin : H₀.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff]
    intro s₁ hs₁ s₂ hs₂ hne
    have he₁ : liftSet s₁ ∈ E(H) := (Finset.mem_filter.mp hs₁).2
    have he₂ : liftSet s₂ ∈ E(H) := (Finset.mem_filter.mp hs₂).2
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [Finset.mem_inter] at hx hy
    have hsub := hlin.inter_subsingleton he₁ he₂ (fun hEq ↦ hne (hlift_inj hEq))
    have hxy := hsub
      ⟨Set.mem_image_of_mem Subtype.val hx.1, Set.mem_image_of_mem Subtype.val hx.2⟩
      ⟨Set.mem_image_of_mem Subtype.val hy.1, Set.mem_image_of_mem Subtype.val hy.2⟩
    exact Subtype.ext hxy
  have hH₀_deg : ∀ v : ↥V(H),
      (1 - ε) * a ≤ (H₀.degree v : ℝ) ∧ (H₀.degree v : ℝ) ≤ (1 + ε) * a := fun v ↦ by
    have himg : H.incEdges v.val = liftSet '' (H₀.incEdges v : Set (Finset ↥V(H))) := by
      ext e
      simp only [mem_incEdges_iff, Set.mem_image, Finset.mem_coe,
        TauCeti.UniformHypergraph.mem_incEdges_iff, H₀, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨he, hv⟩
        let s : Finset ↥V(H) := (Set.toFinite (Subtype.val ⁻¹' e)).toFinset
        have hs_lift : liftSet s = e := by
          ext x; dsimp only [s]
          simp only [liftSet, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset,
            Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨H.mem_vertexSet_of_mem_edgeSet he hx, hx⟩⟩
        refine ⟨s, ⟨hs_lift.symm ▸ he, ?_⟩, hs_lift⟩
        dsimp only [s]; simp only [Set.Finite.mem_toFinset, Set.mem_preimage]; exact hv
      · rintro ⟨s, ⟨hsE, hvs⟩, rfl⟩
        exact ⟨hsE, Set.mem_image_of_mem Subtype.val hvs⟩
    have hdeg_eq : H.degree v.val = H₀.degree v := by
      rw [degree_def, himg, Set.ncard_image_of_injective _ hlift_inj, Set.ncard_coe_finset,
        TauCeti.UniformHypergraph.degree_def]
    rw [← hdeg_eq]; exact hdeg v.val v.property
  obtain ⟨M₀, hM₀, hdisj₀, hmain₀, hsdiff₀, hlower₀⟩ :=
    hgkθ a ε B ha hε hB hBa hBε H₀ hH₀_lin hH₀_deg
  have hcardV : Fintype.card ↥V(H) = V(H).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let M : Set (Set V) := liftSet '' (M₀ : Set (Finset ↥V(H)))
  have hM : M ⊆ E(H) := by rintro e ⟨s, hs, rfl⟩; exact (Finset.mem_filter.mp (hM₀ hs)).2
  have hdisj : M.Pairwise Disjoint := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
    refine Set.disjoint_left.mpr fun x ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩ ↦ ?_
    obtain rfl := Subtype.ext (h₁.trans h₂.symm)
    exact Finset.disjoint_left.mp (hdisj₀ hs₁ hs₂ fun hEq ↦ hne (congrArg liftSet hEq)) hv₁ hv₂
  have hM_card : M.ncard = #M₀ := by
    rw [Set.ncard_image_of_injective _ hlift_inj, Set.ncard_coe_finset]
  have hsdiff_set : V(H) \ ⋃₀ M = liftSet (Finset.univ \ M₀.biUnion id) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_sUnion, liftSet, Set.mem_image, Finset.mem_coe,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, id_eq, true_and, not_exists,
      not_and, M]
    constructor
    · rintro ⟨hxV, hnot⟩
      exact ⟨⟨x, hxV⟩, fun s hs hxs ↦ hnot (liftSet s) ⟨s, hs, rfl⟩ ⟨⟨x, hxV⟩, hxs, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hyV⟩, hnot, rfl⟩
      refine ⟨hyV, ?_⟩
      rintro _ ⟨s, hs, rfl⟩ ⟨⟨z, hzV⟩, hzs, hzy⟩
      obtain rfl : z = y := hzy
      exact hnot s hs (by convert hzs)
  have hsdiff_card : (V(H) \ ⋃₀ M).ncard = #(Finset.univ \ M₀.biUnion id) := by
    rw [hsdiff_set, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  rw [hcardV] at hmain₀ hsdiff₀ hlower₀
  rw [← hM_card] at hmain₀ hlower₀
  rw [← hsdiff_card] at hsdiff₀
  exact ⟨M, hM, hdisj, hmain₀, hsdiff₀, hlower₀⟩

end AlonKimSpencerCorollaries

end Hypergraph
