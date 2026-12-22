module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Erdős's Quantitative Power-Law High-Girth Independence Bound

This module strengthens Erdős's 1959 high-girth probabilistic alteration theorem to a quantitative
power-law upper bound on the independence number: for every girth threshold `g : ℕ`, there exists
an explicit exponent `ε > 0` (`ε = 1 / (8 * max g 3)`) such that arbitrarily large finite simple
graphs `G : SimpleGraph (Fin n)` simultaneously satisfy `(g : ℕ∞) ≤ G.egirth` and
`(G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)`. The proof uses a logarithm-free integer-power parameter
choice on Bernoulli edge-sampled random graphs (`Finset.bernoulliWeight`,
`SimpleGraph.edgeSampleGraph`) combined with short-cycle vertex-transversal alteration.

Because sufficiently large extended girth excludes every non-acyclic graph (as both a subgraph
and an induced subgraph) as well as every `(k + 1)`-clique (`2 ≤ k`), this yields power-law
small-independence witnesses for any single or finite family of non-acyclic forbidden induced
subgraphs, refuting any uniform `n ^ (1 - ε)` independence lower bound for every `ε > 0`.

## Main declarations

- `SimpleGraph.exists_egirth_ge_and_indepNum_le_rpow`: for every `g : ℕ`, there exists `ε > 0`
  such that for all `N₀ : ℕ`, there exist `n ≥ N₀` and `G : SimpleGraph (Fin n)` with
  `(g : ℕ∞) ≤ G.egirth` and `(G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)`.
- `SimpleGraph.exists_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow`: for any
  non-acyclic graph `H` and any `k ≥ 2`, there exists `ε > 0` yielding arbitrarily large finite
  induced-`H`-free, `(k + 1)`-clique-free graphs with `(G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)`.
- `SimpleGraph.exists_forall_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow`: finite
  family extension excluding simultaneously a finite family `H i` of non-acyclic graphs and
  `(k + 1)`-cliques (`2 ≤ k`) while achieving `(G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)`.
- `SimpleGraph.not_forall_indepNum_ge_rpow_of_not_isAcyclic`: refutation of uniform `n ^ (1 - ε)`
  independence-number lower bounds for induced-`H`-free, `(k + 1)`-clique-free graphs whenever `H`
  is non-acyclic and `2 ≤ k`.
- `SimpleGraph.exists_isInducedSubgraphFree_cycleGraph_three_indepNum_le_rpow`,
  `SimpleGraph.exists_isInducedSubgraphFree_cycleGraph_four_indepNum_le_rpow`,
  `SimpleGraph.not_forall_indepNum_ge_rpow_cycleGraph_three`,
  `SimpleGraph.not_forall_indepNum_ge_rpow_cycleGraph_four`,
  `SimpleGraph.exists_nontrivial_power_girth_cycleGraph_witnesses`: concrete `[Nontrivial]`
  witnesses on `cycleGraph 3` and `cycleGraph 4`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *Trees and near-linear stable sets*, arXiv:2409.09397
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

section PowerAlteration

private noncomputable def powerShortCycleCount (n g : ℕ) (A : Finset (Sym2 (Fin n))) : ℕ :=
  ∑ m ∈ Finset.Ico 3 g, #{f : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}

private def powerIndepSetCount (n a : ℕ) (A : Finset (Sym2 (Fin n))) : ℕ :=
  #{S ∈ (Finset.univ : Finset (Fin n)).powersetCard a |
    (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))}

private lemma copy_cycleGraph_mem_filter_power {m n : ℕ} {A : Finset (Sym2 (Fin n))}
    (f : Copy (cycleGraph m) (edgeSampleGraph A)) :
    f.toEmbedding ∈
      ({emb : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map emb) ⊆ A} :
        Finset (Fin m ↪ Fin n)) := by
  rw [mem_filter]
  refine ⟨mem_univ _, fun e he ↦ ?_⟩
  rcases mem_image.mp he with ⟨⟨u, v⟩, he₀, rfl⟩
  rw [mem_edgeFinset, mem_edgeSet] at he₀
  exact (edgeSampleGraph_adj.mp (f.toHom.map_adj he₀)).1

private lemma power_param_props {g s n a : ℕ} {p : ℝ}
    (hg : 3 ≤ g) (hs : 4 ≤ s) (hn : n = s ^ (4 * g)) (ha : a = s ^ (4 * g - 1))
    (hp : p = ((s ^ 2 : ℕ) : ℝ) / (n : ℝ)) :
    1 ≤ n ∧ 2 ≤ a ∧ 0 ≤ p ∧ p ≤ 1 := by
  have hn_pos : 1 ≤ n := hn ▸ Nat.one_le_pow _ _ (by omega)
  have ha_ge2 : 2 ≤ a := by
    rw [ha]
    exact (by omega : 2 ≤ s).trans (Nat.le_self_pow (by omega) s)
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hs2_le_n : s ^ 2 ≤ n := hn ▸ Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hn_pos, ha_ge2, ?_, ?_⟩
  · rw [hp]; exact div_nonneg (Nat.cast_nonneg _) hn_cast_pos.le
  · rw [hp]; exact (div_le_one hn_cast_pos).mpr (by exact_mod_cast hs2_le_n)

private lemma power_shortCycleCopies_lt_half {g s n : ℕ} {p : ℝ}
    (hg : 3 ≤ g) (hs : 4 * g + 1 ≤ s) (hn : n = s ^ (4 * g))
    (hp : p = ((s ^ 2 : ℕ) : ℝ) / (n : ℝ)) :
    (2 / (n : ℝ)) *
      (∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
        Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
          (powerShortCycleCount n g A : ℝ)) < 1 / 2 := by
  obtain ⟨hn_pos, -, hp₀, -⟩ :=
    power_param_props hg (by omega) hn (a := s ^ (4 * g - 1)) rfl hp
  have hs_pos : 1 ≤ s := by omega
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnp : (n : ℝ) * p = (s : ℝ) ^ 2 := by
    rw [hp, mul_div_cancel₀ _ hn_cast_pos.ne']; push_cast; rfl
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hstep1 :
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (powerShortCycleCount n g A : ℝ) ≤
        ∑ m ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ m := by
    simpa only [powerShortCycleCount, Nat.cast_sum] using
      sum_bernoulliWeight_shortCycleCopies_le (n := n) (g := g) hp₀
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hs2_1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ hs1
  have hstep2 : ∑ m ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ m ≤ (g : ℝ) * (s : ℝ) ^ (2 * g) := by
    rw [hnp]
    calc
      ∑ m ∈ Finset.Ico 3 g, ((s : ℝ) ^ 2) ^ m
          ≤ ∑ _m ∈ Finset.Ico 3 g, ((s : ℝ) ^ 2) ^ g :=
        sum_le_sum fun m hm ↦ pow_le_pow_right₀ hs2_1 (mem_Ico.mp hm).2.le
      _ = ((#(Finset.Ico 3 g) : ℕ) : ℝ) * (s : ℝ) ^ (2 * g) := by rw [← pow_mul]; simp
      _ ≤ (g : ℝ) * (s : ℝ) ^ (2 * g) := by gcongr; rw [Nat.card_Ico]; omega
  have h4g_lt_s : 4 * (g : ℝ) < (s : ℝ) := by exact_mod_cast (show 4 * g < s by omega)
  have hs2g_pos : (0 : ℝ) < (s : ℝ) ^ (2 * g) := by positivity
  have hs4g_eq : (s : ℝ) ^ (2 * g) * (s : ℝ) ^ (2 * g) = (n : ℝ) := by
    rw [← pow_add, show 2 * g + 2 * g = 4 * g by omega, hn]; norm_cast
  have hprod_lt : 2 * ((g : ℝ) * (s : ℝ) ^ (2 * g)) < (n : ℝ) / 2 := by
    have h1 : 4 * (g : ℝ) * (s : ℝ) ^ (2 * g) < (s : ℝ) * (s : ℝ) ^ (2 * g) :=
      mul_lt_mul_of_pos_right h4g_lt_s hs2g_pos
    have h2 : (s : ℝ) * (s : ℝ) ^ (2 * g) ≤ (s : ℝ) ^ (2 * g) * (s : ℝ) ^ (2 * g) := by
      refine mul_le_mul_of_nonneg_right ?_ hs2g_pos.le
      simpa using pow_le_pow_right₀ hs1 (by omega : 1 ≤ 2 * g)
    linarith
  calc
    (2 / (n : ℝ)) *
        (∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (powerShortCycleCount n g A : ℝ))
      ≤ (2 / (n : ℝ)) * ((g : ℝ) * (s : ℝ) ^ (2 * g)) :=
        mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (div_pos zero_lt_two hn_cast_pos).le
    _ < 1 / 2 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hn_cast_pos]; linarith

private lemma power_indepSets_lt_half {g s n a : ℕ} {p : ℝ}
    (hg : 3 ≤ g) (hs1 : 4 ≤ s)
    (hs2 : 2 * 4 ^ (4 * g + 1) * (4 * g + 1).factorial ≤ s)
    (hn : n = s ^ (4 * g)) (ha : a = s ^ (4 * g - 1))
    (hp : p = ((s ^ 2 : ℕ) : ℝ) / (n : ℝ)) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        (powerIndepSetCount n a A : ℝ) < 1 / 2 := by
  obtain ⟨hn_pos, ha_ge2, hp₀, hp₁⟩ := power_param_props hg hs1 hn ha hp
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hstep1 :
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (powerIndepSetCount n a A : ℝ) ≤
        (n : ℝ) ^ a * Real.exp (- p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2) := by
    simpa only [powerIndepSetCount] using sum_bernoulliWeight_indepSets_le (n := n) (a := a) hp₁
  have hpa : p * (a : ℝ) = (s : ℝ) := by
    have hmul : s ^ 2 * a = s * n := by
      rw [ha, hn, ← pow_add, ← pow_succ']
      congr 1; omega
    have hmul_r : ((s ^ 2 : ℕ) : ℝ) * (a : ℝ) = (s : ℝ) * (n : ℝ) := by exact_mod_cast hmul
    rw [hp, div_mul_eq_mul_div, hmul_r, mul_div_cancel_right₀ _ hn_cast_pos.ne']
  have ha_half : (a : ℝ) / 2 ≤ ((a - 1 : ℕ) : ℝ) := by
    have hnat : a ≤ 2 * (a - 1) := by omega
    have hcast : (a : ℝ) ≤ 2 * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_le :
      - p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2 ≤ - ((a : ℝ) * ((s : ℝ) / 4)) := by
    have h1 : p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) = (s : ℝ) * ((a - 1 : ℕ) : ℝ) := by rw [hpa]
    have h2 : (s : ℝ) * ((a : ℝ) / 2) ≤ (s : ℝ) * ((a - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left ha_half (Nat.cast_nonneg s)
    linarith
  have h2n_le_exp : 2 * (n : ℝ) ≤ Real.exp ((s : ℝ) / 4) := by
    have hpow_exp := Real.pow_div_factorial_le_exp ((s : ℝ) / 4) (by positivity) (4 * g + 1)
    have hfac_pos : (0 : ℝ) < ((4 * g + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h4pow_pos : (0 : ℝ) < (4 : ℝ) ^ (4 * g + 1) := by positivity
    have hs_cast :
        (2 : ℝ) * (4 : ℝ) ^ (4 * g + 1) * ((4 * g + 1).factorial : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast hs2
    have hn_cast_eq : (n : ℝ) = (s : ℝ) ^ (4 * g) := by rw [hn]; norm_cast
    have hbound :
        2 * (n : ℝ) ≤ ((s : ℝ) / 4) ^ (4 * g + 1) / ((4 * g + 1).factorial : ℝ) := by
      rw [div_pow, div_div, le_div_iff₀ (mul_pos h4pow_pos hfac_pos), hn_cast_eq]
      calc
        2 * (s : ℝ) ^ (4 * g) * ((4 : ℝ) ^ (4 * g + 1) * ((4 * g + 1).factorial : ℝ))
          = (s : ℝ) ^ (4 * g) *
              ((2 : ℝ) * (4 : ℝ) ^ (4 * g + 1) * ((4 * g + 1).factorial : ℝ)) := by ring
        _ ≤ (s : ℝ) ^ (4 * g) * (s : ℝ) := mul_le_mul_of_nonneg_left hs_cast (by positivity)
        _ = (s : ℝ) ^ (4 * g + 1) := by rw [pow_succ]
    exact hbound.trans hpow_exp
  have h_na_exp : (n : ℝ) ^ a * Real.exp (- ((a : ℝ) * ((s : ℝ) / 4))) < 1 / 2 := by
    have hexp_pow : Real.exp (- ((a : ℝ) * ((s : ℝ) / 4))) =
        (Real.exp ((s : ℝ) / 4))⁻¹ ^ a := by
      rw [← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
    rw [hexp_pow, ← mul_pow]
    have hbase_le : (n : ℝ) * (Real.exp ((s : ℝ) / 4))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    calc
      ((n : ℝ) * (Real.exp ((s : ℝ) / 4))⁻¹) ^ a ≤ (1 / 2 : ℝ) ^ a :=
        pow_le_pow_left₀ (by positivity) hbase_le a
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha_ge2
      _ < 1 / 2 := by norm_num
  have hstep2 :
      (n : ℝ) ^ a * Real.exp (- p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2) ≤
        (n : ℝ) ^ a * Real.exp (- ((a : ℝ) * ((s : ℝ) / 4))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  exact (hstep1.trans hstep2).trans_lt h_na_exp

private lemma exists_edgeSampleGraph_power_of_sum_lt_one {g n a : ℕ} {p : ℝ}
    (hn_pos : 1 ≤ n) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hlt : (2 / (n : ℝ)) *
        (∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
          Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
            (powerShortCycleCount n g A : ℝ)) +
      (∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
        Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
          (powerIndepSetCount n a A : ℝ)) < 1) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)),
      (∀ m (hm : 3 ≤ m), m < g → ∀ f : Copy (cycleGraph m) G, f ⟨0, by omega⟩ ∈ U) ∧
      2 * #U < n ∧
      G.IndepSetFree a := by
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let φ : Finset (Sym2 (Fin n)) → ℝ := fun A ↦
    (2 / (n : ℝ)) * (powerShortCycleCount n g A : ℝ) + (powerIndepSetCount n a A : ℝ)
  have hsum_φ : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A < 1 := by
    have hsplit : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A =
        (2 / (n : ℝ)) *
          (∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (powerShortCycleCount n g A : ℝ)) +
          ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (powerIndepSetCount n a A : ℝ) := by
      simp_rw [φ, mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ ↦ by ring
    exact hsplit.trans_lt hlt
  obtain ⟨A, _, hφA⟩ := Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ E hsum_φ
  have hcyc_nonneg : (0 : ℝ) ≤ (2 / (n : ℝ)) * (powerShortCycleCount n g A : ℝ) := by positivity
  have hind_zero : powerIndepSetCount n a A = 0 := by
    by_contra hne
    have h1_cast : (1 : ℝ) ≤ (powerIndepSetCount n a A : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    dsimp only [φ] at hφA; linarith
  have h2cyc_lt_n : 2 * powerShortCycleCount n g A < n := by
    have hind_cast : (powerIndepSetCount n a A : ℝ) = 0 := by simp [hind_zero]
    dsimp only [φ] at hφA
    rw [hind_cast, add_zero, div_mul_eq_mul_div, div_lt_one hn_cast_pos] at hφA
    exact_mod_cast hφA
  let U : Finset (Fin n) :=
    (Finset.Ico 3 g).biUnion fun m ↦
      if hm : 3 ≤ m then
        ({emb : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map emb) ⊆ A} :
          Finset (Fin m ↪ Fin n)).image (fun emb ↦ emb ⟨0, by omega⟩)
      else ∅
  have hU_card : #U ≤ powerShortCycleCount n g A := by
    rw [powerShortCycleCount]
    refine card_biUnion_le.trans (sum_le_sum fun m hm ↦ ?_)
    have hm3 : 3 ≤ m := (mem_Ico.mp hm).1
    simp only [hm3, ↓reduceDIte]; exact card_image_le
  refine ⟨edgeSampleGraph A, U, ?_, by omega, ?_⟩
  · intro m hm3 hmg f
    rw [mem_biUnion]
    refine ⟨m, mem_Ico.mpr ⟨hm3, hmg⟩, ?_⟩
    simp only [hm3, ↓reduceDIte]
    exact mem_image.mpr ⟨f.toEmbedding, copy_cycleGraph_mem_filter_power f, rfl⟩
  · intro S hS
    rw [isNIndepSet_iff] at hS
    have hpos : 0 < powerIndepSetCount n a A := card_pos.mpr
      ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S, hS.2⟩, hS.1⟩⟩
    omega

/-- **Erdős's quantitative power-law high-girth independence theorem.** For every girth threshold
`g : ℕ`, there exists `ε > 0` such that for every `N₀ : ℕ` there exist `n ≥ N₀` and a simple graph
`G : SimpleGraph (Fin n)` satisfying `(g : ℕ∞) ≤ G.egirth` and
`(G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)`. -/
theorem exists_egirth_ge_and_indepNum_le_rpow (g : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧ (g : ℕ∞) ≤ G.egirth ∧ (G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
  let g' : ℕ := max g 3
  have hg' : 3 ≤ g' := le_max_right g 3
  have hgg' : g ≤ g' := le_max_left g 3
  let ε : ℝ := 1 / (8 * (g' : ℝ))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun N₀ ↦ ?_⟩
  let s : ℕ := max (max (4 * g' + 1) (2 * 4 ^ (4 * g' + 1) * (4 * g' + 1).factorial))
    (2 * N₀ + 4)
  have hs_4g : 4 * g' + 1 ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hs_fac : 2 * 4 ^ (4 * g' + 1) * (4 * g' + 1).factorial ≤ s :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hs_N : 2 * N₀ + 4 ≤ s := le_max_right _ _
  have hs4 : 4 ≤ s := by omega
  let n₀ : ℕ := s ^ (4 * g')
  let a : ℕ := s ^ (4 * g' - 1)
  let p : ℝ := ((s ^ 2 : ℕ) : ℝ) / (n₀ : ℝ)
  obtain ⟨hn₀_pos, ha_ge2, hp₀, hp₁⟩ := power_param_props hg' hs4 rfl rfl rfl
  have hcyc := power_shortCycleCopies_lt_half hg' hs_4g rfl rfl
  have hind := power_indepSets_lt_half hg' hs4 hs_fac rfl rfl rfl
  have hsum_lt : (2 / (n₀ : ℝ)) *
      (∑ A ∈ (⊤ : SimpleGraph (Fin n₀)).edgeFinset.powerset,
        Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n₀)).edgeFinset A *
          (powerShortCycleCount n₀ g' A : ℝ)) +
      (∑ A ∈ (⊤ : SimpleGraph (Fin n₀)).edgeFinset.powerset,
        Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n₀)).edgeFinset A *
          (powerIndepSetCount n₀ a A : ℝ)) < 1 :=
    (add_lt_add hcyc hind).trans_eq (by norm_num)
  obtain ⟨G₀, U, hU, h2U, hind₀⟩ := exists_edgeSampleGraph_power_of_sum_lt_one hn₀_pos hp₀ hp₁
    hsum_lt
  let S : Set (Fin n₀) := (U : Set (Fin n₀))ᶜ
  let n : ℕ := Fintype.card S
  let e : S ≃ Fin n := Fintype.equivFin S
  let G : SimpleGraph (Fin n) := (G₀.induce S).comap e.symm
  let φ : G ≃g G₀.induce S := Iso.comap e.symm (G₀.induce S)
  have hU_card : Fintype.card (U : Set (Fin n₀)) = U.card := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
  have hn_eq : n = n₀ - U.card := by
    simp only [n, S, Fintype.card_compl_set, Fintype.card_fin, hU_card]
  have hn₀_lt_2n : n₀ < 2 * n := by omega
  have hs_le_n₀ : s ≤ n₀ := Nat.le_self_pow (by omega) s
  have hN₀_le_n : N₀ ≤ n := by omega
  have heg_ind : (g' : ℕ∞) ≤ (G₀.induce S).egirth :=
    le_egirth_induce_compl_of_forall_copy_cycleGraph fun m hm hmg f ↦
      ⟨⟨0, by omega⟩, Finset.mem_coe.mpr (hU m hm hmg f)⟩
  have heg : (g : ℕ∞) ≤ G.egirth :=
    (Nat.cast_le.mpr hgg').trans (heg_ind.trans_eq φ.egirth_eq.symm)
  have hindG : G.IndepSetFree a := by
    intro t ht
    refine (hind₀.induce S) (t.map φ.toEquiv.toEmbedding)
      ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact φ.map_adj_iff.not.mpr (ht.isIndepSet hx hy (φ.injective.ne_iff.mp hne))
  have hind_le_a : G.indepNum ≤ a := (IndepSetFree.indepNum_le (by omega) hindG).trans (by omega)
  have h2pow_le_n₀ : 2 ^ (8 * g' - 1) ≤ n₀ := calc
    2 ^ (8 * g' - 1) ≤ 2 ^ (8 * g') := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4 ^ (4 * g') := by rw [show 8 * g' = 2 * (4 * g') by omega, pow_mul]; norm_num
    _ ≤ s ^ (4 * g') := Nat.pow_le_pow_left hs4 (4 * g')
  have ha_pow_le_nat : a ^ (8 * g') ≤ n ^ (8 * g' - 1) := by
    have hstep : n₀ * a ^ (8 * g') = n₀ ^ (8 * g' - 1) := by
      dsimp only [n₀, a]
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      have h1 : (4 * g' - 1) * (8 * g') + 8 * g' = 4 * g' * (8 * g') := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have h2 : 4 * g' * (8 * g' - 1) + 4 * g' = 4 * g' * (8 * g') := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hmul : 2 ^ (8 * g' - 1) * a ^ (8 * g') ≤ 2 ^ (8 * g' - 1) * n ^ (8 * g' - 1) := calc
      2 ^ (8 * g' - 1) * a ^ (8 * g') ≤ n₀ * a ^ (8 * g') := Nat.mul_le_mul_right _ h2pow_le_n₀
      _ = n₀ ^ (8 * g' - 1) := hstep
      _ ≤ (2 * n) ^ (8 * g' - 1) := Nat.pow_le_pow_left hn₀_lt_2n.le _
      _ = 2 ^ (8 * g' - 1) * n ^ (8 * g' - 1) := mul_pow 2 n _
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
  have hind_rpow : (G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
    have hpow_real : (G.indepNum : ℝ) ^ (8 * g') ≤ (n : ℝ) ^ (8 * g' - 1) := by
      exact_mod_cast (Nat.pow_le_pow_left hind_le_a (8 * g')).trans ha_pow_le_nat
    have hexp_pos : (0 : ℝ) ≤ ((8 * g' : ℕ) : ℝ)⁻¹ := by positivity
    have hroot := Real.rpow_le_rpow (by positivity) hpow_real hexp_pos
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)] at hroot
    have hrhs : ((n : ℝ) ^ (8 * g' - 1)) ^ ((8 * g' : ℕ) : ℝ)⁻¹ = (n : ℝ) ^ (1 - ε) := by
      rw [← Real.rpow_natCast (n : ℝ) (8 * g' - 1), ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      have hsub : ((8 * g' - 1 : ℕ) : ℝ) = (8 * (g' : ℝ)) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have h8g_ne : (8 * (g' : ℝ)) ≠ 0 := by positivity
      dsimp only [ε]
      rw [hsub, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [h8g_ne]
    exact hroot.trans_eq hrhs
  exact ⟨n, G, hN₀_le_n, heg, hind_rpow⟩

end PowerAlteration

section NonAcyclicForbidden

private lemma isInducedSubgraphFree_of_egirth_gt {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hH : ¬ H.IsAcyclic) (hg : ((H.girth + 1 : ℕ) : ℕ∞) ≤ G.egirth) :
    G.IsInducedSubgraphFree H := by
  rw [isInducedSubgraphFree_def]
  intro hsub
  have hle : G.egirth ≤ H.egirth := hsub.isContained.egirth_le
  rw [egirth_eq_coe_girth_of_not_isAcyclic hH] at hle
  have hlt : H.girth + 1 ≤ H.girth := Nat.cast_le.mp (hg.trans hle)
  omega

/-- **Power-law independence bound for a finite family of non-acyclic forbidden induced subgraphs.**
For any finite family `H i` of non-acyclic simple graphs and any `k ≥ 2`, there exists `ε > 0` such
that arbitrarily large finite simple graphs `G : SimpleGraph (Fin n)` simultaneously avoid every
`H i` as an induced subgraph, are `(k + 1)`-clique-free, and satisfy
`(G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)`. -/
theorem exists_forall_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow
    {ι : Type*} [Finite ι] {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (hH : ∀ i, ¬ (H i).IsAcyclic) {k : ℕ} (hk : 2 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧ (∀ i, G.IsInducedSubgraphFree (H i)) ∧ G.CliqueFree (k + 1) ∧
      (G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
  have : Fintype ι := Fintype.ofFinite ι
  let g : ℕ := max (k + 2) (Finset.univ.sup fun i : ι ↦ (H i).girth + 1)
  obtain ⟨ε, hε, hG⟩ := exists_egirth_ge_and_indepNum_le_rpow g
  refine ⟨ε, hε, fun N₀ ↦ ?_⟩
  obtain ⟨n, G, hN₀, hg, hind⟩ := hG N₀
  have hfree : ∀ i : ι, G.IsInducedSubgraphFree (H i) := fun i ↦ by
    have hi_le : (H i).girth + 1 ≤ g :=
      (Finset.le_sup (f := fun j : ι ↦ (H j).girth + 1) (Finset.mem_univ i)).trans
        (le_max_right _ _)
    exact isInducedSubgraphFree_of_egirth_gt (hH i) ((Nat.cast_le.mpr hi_le).trans hg)
  have hcl : G.CliqueFree (k + 1) := by
    have hlt : ((k + 1 : ℕ) : ℕ∞) < G.egirth :=
      (Nat.cast_lt.mpr (by omega : k + 1 < k + 2)).trans_le
        ((Nat.cast_le.mpr (le_max_left _ _)).trans hg)
    exact cliqueFree_of_lt_egirth (by omega) hlt
  exact ⟨n, G, hN₀, hfree, hcl, hind⟩

/-- **Power-law independence bound for a single non-acyclic forbidden induced subgraph.** For any
non-acyclic simple graph `H` and any `k ≥ 2`, there exists `ε > 0` such that arbitrarily large
finite simple graphs `G : SimpleGraph (Fin n)` are simultaneously induced-`H`-free,
`(k + 1)`-clique-free, and satisfy `(G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)`. -/
theorem exists_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow
    {W : Type*} {H : SimpleGraph W} (hH : ¬ H.IsAcyclic) {k : ℕ} (hk : 2 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧ G.IsInducedSubgraphFree H ∧ G.CliqueFree (k + 1) ∧
      (G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
  obtain ⟨ε, hε, h⟩ := exists_forall_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow
    (ι := Fin 1) (W := fun _ ↦ W) (fun _ ↦ H) (fun _ ↦ hH) hk
  refine ⟨ε, hε, fun N₀ ↦ ?_⟩
  obtain ⟨n, G, hN₀, hfree, hcl, hind⟩ := h N₀
  exact ⟨n, G, hN₀, hfree 0, hcl, hind⟩

/-- **Refutation of near-linear independence lower bounds for non-acyclic forbidden subgraphs.**
For any non-acyclic simple graph `H` and any `k ≥ 2`, it is false that for every `ε > 0` all
sufficiently large induced-`H`-free, `(k + 1)`-clique-free graphs satisfy
`(n : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ)`. -/
theorem not_forall_indepNum_ge_rpow_of_not_isAcyclic
    {W : Type*} {H : SimpleGraph W} (hH : ¬ H.IsAcyclic) {k : ℕ} (hk : 2 ≤ k) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n → G.IsInducedSubgraphFree H → G.CliqueFree (k + 1) →
      (n : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ)) := by
  intro hall
  obtain ⟨ε, hε, hex⟩ :=
    exists_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow hH hk
  obtain ⟨N₀, hN₀⟩ := hall (ε / 2) (by linarith)
  obtain ⟨n, G, hn, hfree, hcl, hind_le⟩ := hex (max N₀ 2)
  have hge := hN₀ n G ((le_max_left N₀ 2).trans hn) hfree hcl
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hstrict : (n : ℝ) ^ (1 - ε) < (n : ℝ) ^ (1 - ε / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
  linarith

end NonAcyclicForbidden

section Witnesses

/-- Concrete witness on `cycleGraph 3`: there exists `ε > 0` yielding arbitrarily large finite
induced-`C₃`-free, triangle-free simple graphs with `(G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)`. -/
theorem exists_isInducedSubgraphFree_cycleGraph_three_indepNum_le_rpow :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧ G.IsInducedSubgraphFree (cycleGraph 3) ∧ G.CliqueFree 3 ∧
      (G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε) :=
  exists_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow
    (not_isAcyclic_cycleGraph (by decide)) (k := 2) le_rfl

/-- Concrete witness on `cycleGraph 4`: there exists `ε > 0` yielding arbitrarily large finite
induced-`C₄`-free, triangle-free simple graphs with `(G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)`. -/
theorem exists_isInducedSubgraphFree_cycleGraph_four_indepNum_le_rpow :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧ G.IsInducedSubgraphFree (cycleGraph 4) ∧ G.CliqueFree 3 ∧
      (G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε) :=
  exists_isInducedSubgraphFree_and_cliqueFree_and_indepNum_le_rpow
    (not_isAcyclic_cycleGraph (by decide)) (k := 2) le_rfl

/-- Concrete refutation on `cycleGraph 3`: triangle-free induced-`C₃`-free graphs do not admit a
uniform `n ^ (1 - ε)` independence lower bound for every `ε > 0`. -/
theorem not_forall_indepNum_ge_rpow_cycleGraph_three :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n → G.IsInducedSubgraphFree (cycleGraph 3) → G.CliqueFree 3 →
      (n : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ)) :=
  not_forall_indepNum_ge_rpow_of_not_isAcyclic (not_isAcyclic_cycleGraph (by decide)) (k := 2)
    le_rfl

/-- Concrete refutation on `cycleGraph 4`: triangle-free induced-`C₄`-free graphs do not admit a
uniform `n ^ (1 - ε)` independence lower bound for every `ε > 0`. -/
theorem not_forall_indepNum_ge_rpow_cycleGraph_four :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n → G.IsInducedSubgraphFree (cycleGraph 4) → G.CliqueFree 3 →
      (n : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ)) :=
  not_forall_indepNum_ge_rpow_of_not_isAcyclic (not_isAcyclic_cycleGraph (by decide)) (k := 2)
    le_rfl

/-- Bundled `[Nontrivial]` concrete witness pairing `cycleGraph 3` and `cycleGraph 4`: both vertex
carriers `Fin 3` and `Fin 4` are nontrivial, admit arbitrarily large triangle-free induced-free
graphs with power-law small independence number, and refute uniform `n ^ (1 - ε)` independence
lower bounds. -/
theorem exists_nontrivial_power_girth_cycleGraph_witnesses :
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 4) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        N₀ ≤ n ∧ G.IsInducedSubgraphFree (cycleGraph 3) ∧ G.CliqueFree 3 ∧
        (G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        N₀ ≤ n ∧ G.IsInducedSubgraphFree (cycleGraph 4) ∧ G.CliqueFree 3 ∧
        (G.indepNum : ℝ) ≤ (n : ℝ) ^ (1 - ε)) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        N₀ ≤ n → G.IsInducedSubgraphFree (cycleGraph 3) → G.CliqueFree 3 →
        (n : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ)) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        N₀ ≤ n → G.IsInducedSubgraphFree (cycleGraph 4) → G.CliqueFree 3 →
        (n : ℝ) ^ (1 - ε) ≤ (G.indepNum : ℝ)) :=
  ⟨inferInstance, inferInstance,
    exists_isInducedSubgraphFree_cycleGraph_three_indepNum_le_rpow,
    exists_isInducedSubgraphFree_cycleGraph_four_indepNum_le_rpow,
    not_forall_indepNum_ge_rpow_cycleGraph_three,
    not_forall_indepNum_ge_rpow_cycleGraph_four⟩

end Witnesses

end SimpleGraph

end
