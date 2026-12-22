module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.HypergraphRegularity.WeightedHypergraph
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Positivity

/-!
# Weighted Hypergraph Turán Numbers and Densities

This module develops the unweighted and edge-weighted Turán extremal theory for finite `r`-uniform
hypergraphs on the canonical carrier `TauCeti.UniformHypergraph r V` with plain edge-weight
functions `w : Finset V → ℕ`:

1. **Unweighted Turán extremal numbers and densities**:
   `extremalNumber r n F` and `extremalDensity r F` for a single forbidden `r`-uniform hypergraph
   `F`, with upper bounds, achievement on `Fin n`, averaging monotonicity
   (`extremalNumber_div_choose_antitone_step`), convergence of `ex(n, F) / C(n, r)` to
   `extremalDensity r F`, eventual bound characterizations, and isomorphism invariance.
2. **Weighted `r`-uniform hypergraphs, weighted Turán numbers, and weighted Turán densities**:
   `uniformTotalWeight r w`, `weightedDegree r w v`, `IsWeightedFree F t w`,
   `weightedExtremalNumber r n F t`, and `weightedTuranDensity r F t`, with bridge to
   `WeightedHypergraph.totalWeight`, handshaking (`sum_weightedDegree_eq_mul_uniformTotalWeight`),
   pointwise and total-weight upper bounds under `IsWeightedFree`, achievement on `Fin n`,
   monotonicity in the threshold `t`, averaging monotonicity
   (`weightedExtremalNumber_div_choose_antitone_step`), convergence to `weightedTuranDensity r F t`,
   and eventual bound characterizations.
3. **Unweighted-to-weighted bridge**:
   using `TauCeti.UniformHypergraph.indicatorWeight`, exact equivalence between `F`-freeness and
   weighted `#F.edges`-freeness (`isWeightedFree_indicatorWeight_iff`), constant-plus-indicator
   constructions, and the sharp comparison inequalities
   `k * C(n, r) + extremalNumber r n F ≤ weightedExtremalNumber r n F ((k + 1) * #F.edges)` and
   `(k : ℝ) + extremalDensity r F ≤ weightedTuranDensity r F ((k + 1) * #F.edges)`.
4. **Non-vacuity and exact small evaluations**:
   positive and negative witnesses for `IsWeightedFree`, plus exact evaluations
   `extremalNumber 2 3 (complete 2 (Fin 3)) = 2` and
   `weightedExtremalNumber 2 3 (complete 2 (Fin 2)) 2 = 3`.

## Main declarations

- `TauCeti.UniformHypergraph.extremalNumber`, `extremalDensity`,
  `card_edges_le_extremalNumber`, `exists_not_embeds_card_edges_eq_extremalNumber`,
  `extremalNumber_le_choose`, `extremalNumber_div_choose_antitone_step`,
  `tendsto_extremalNumber_div_choose`, `extremalDensity_nonneg`, `extremalDensity_le_one`,
  `extremalDensity_le_of_eventually_le`, `le_extremalDensity_of_eventually_le`,
  `extremalNumber_congr_iso`, `extremalDensity_congr_iso`
- `TauCeti.UniformHypergraph.uniformTotalWeight`, `weightedDegree`, `IsWeightedFree`,
  `weightedExtremalNumber`, `weightedTuranDensity`,
  `uniformTotalWeight_eq_totalWeight_of_isUniformWeight`, `isWeightedFree_iff_injective`,
  `sum_weightedDegree_eq_mul_uniformTotalWeight`, `weight_lt_of_isWeightedFree`,
  `uniformTotalWeight_le_of_isWeightedFree`, `uniformTotalWeight_le_weightedExtremalNumber`,
  `exists_isWeightedFree_uniformTotalWeight_eq`,
  `weightedExtremalNumber_div_choose_antitone_step`,
  `tendsto_weightedExtremalNumber_div_choose`, `weightedTuranDensity_nonneg`,
  `weightedTuranDensity_one_eq_zero`, `weightedTuranDensity_mono_t`
- `TauCeti.UniformHypergraph.uniformTotalWeight_indicatorWeight`,
  `isWeightedFree_indicatorWeight_iff`, `isWeightedFree_const_add_indicatorWeight`,
  `extremalNumber_le_weightedExtremalNumber`, `extremalDensity_le_weightedTuranDensity`,
  `mul_choose_le_weightedExtremalNumber`, `le_weightedTuranDensity_of_mul_lt`,
  `mul_choose_add_extremalNumber_le_weightedExtremalNumber`,
  `add_extremalDensity_le_weightedTuranDensity`
-/

public section

open Finset Filter Topology

namespace TauCeti.UniformHypergraph

/-! ### Auxiliary averaging and convergence helpers -/

private lemma choose_succ_mul_sub (r n : ℕ) :
    (n + 1 - r) * (n + 1).choose r = (n + 1) * n.choose r := by
  have h := Nat.choose_mul_succ_eq n r; linarith

private lemma tendsto_limUnder_of_antitone_from {f : ℕ → ℝ} {N : ℕ}
    (hanti : ∀ n ≥ N, f (n + 1) ≤ f n) (hnonneg : ∀ n, 0 ≤ f n) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  let g : ℕ → ℝ := fun k ↦ f (k + N)
  have hg_anti : Antitone g := antitone_nat_of_succ_le fun k ↦ by
    simpa [g, Nat.add_right_comm] using hanti (k + N) (Nat.le_add_left N k)
  have hg_bdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg (k + N)⟩
  have hf_tend : Tendsto f atTop (𝓝 (⨅ k, g k)) :=
    (tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf hg_anti hg_bdd)
  simpa only [hf_tend.limUnder_eq] using hf_tend

private lemma div_choose_step_of_mul_le {r n a b : ℕ} (hrn : r ≤ n)
    (hmul : (n + 1 - r) * b ≤ (n + 1) * a) :
    (b : ℝ) / ((n + 1).choose r : ℝ) ≤ (a : ℝ) / (n.choose r : ℝ) := by
  have hpos_n : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrn)
  have hpos_succ : (0 : ℝ) < ((n + 1).choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hrn.trans (Nat.le_succ n)))
  have hpos_sub : (0 : ℝ) < ((n + 1 - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hpos_succ hpos_n]
  have hid : ((n + 1 - r : ℕ) : ℝ) * ((n + 1).choose r : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (n.choose r : ℝ) := by exact_mod_cast choose_succ_mul_sub r n
  have hmulR : ((n + 1 - r : ℕ) : ℝ) * (b : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (a : ℝ) := by
    exact_mod_cast hmul
  exact le_of_mul_le_mul_left (by nlinarith :
    ((n + 1 - r : ℕ) : ℝ) * ((b : ℝ) * (n.choose r : ℝ)) ≤
      ((n + 1 - r : ℕ) : ℝ) * ((a : ℝ) * ((n + 1).choose r : ℝ))) hpos_sub

private lemma sum_card_succAbove_avoid {r n : ℕ} (e : Finset (Fin (n + 1))) (he : #e = r) :
    #(univ.filter fun v : Fin (n + 1) ↦ v ∉ e) = n + 1 - r := by
  have hcompl : univ.filter (fun v : Fin (n + 1) ↦ v ∉ e) = univ \ e := by ext v; simp
  rw [hcompl, card_sdiff_of_subset (subset_univ e), card_univ, Fintype.card_fin, he]

private lemma map_succAbove_preimage_eq {n : ℕ} {v : Fin (n + 1)} {e : Finset (Fin (n + 1))}
    (hv : v ∉ e) :
    (e.preimage (Fin.succAbove v)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)).map (Fin.succAboveEmb v) = e := by
  ext x; simp only [Finset.mem_map, Fin.succAboveEmb_apply]
  refine ⟨fun ⟨y, hy, hEq⟩ ↦ hEq ▸ mem_preimage.mp hy, fun hx ↦ ?_⟩
  rcases Fin.exists_succAbove_eq (fun hEq ↦ hv (hEq ▸ hx) : x ≠ v) with ⟨y, rfl⟩
  exact ⟨y, mem_preimage.mpr hx, rfl⟩

/-! ### 1. Unweighted Turán Extremal Number and Density -/

section UnweightedTuran

variable {r n : ℕ} {W W' V : Type*}

/-- The **Turán extremal number** `ex(n, F)` of a forbidden `r`-uniform hypergraph `F`: the
maximum number of edges in an `F`-free `r`-uniform hypergraph on `Fin n`. -/
noncomputable def extremalNumber (r n : ℕ) {W : Type*} (F : UniformHypergraph r W) : ℕ :=
  sSup {m : ℕ | ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H ∧ #H.edges = m}

/-- Definitional unfolding of `extremalNumber r n F`. -/
lemma extremalNumber_def (r n : ℕ) (F : UniformHypergraph r W) :
    extremalNumber r n F =
      sSup {m : ℕ | ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H ∧ #H.edges = m} := by rfl

/-- The **unweighted Turán extremal density** `π(F) = lim_{n → ∞} ex(n, F) / C(n, r)` of a
single forbidden `r`-uniform hypergraph `F`. -/
noncomputable def extremalDensity (r : ℕ) {W : Type*} (F : UniformHypergraph r W) : ℝ :=
  limUnder atTop fun n ↦ (extremalNumber r n F : ℝ) / (n.choose r : ℝ)

/-- Definitional unfolding of `extremalDensity r F`. -/
lemma extremalDensity_def (r : ℕ) (F : UniformHypergraph r W) :
    extremalDensity r F =
      limUnder atTop fun n ↦ (extremalNumber r n F : ℝ) / (n.choose r : ℝ) := by rfl

/-- The set of edge counts of `F`-free `r`-uniform hypergraphs on `Fin n` is bounded above by
`n.choose r`. -/
lemma bddAbove_extremalNumber_set (r n : ℕ) (F : UniformHypergraph r W) :
    BddAbove {m : ℕ | ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H ∧ #H.edges = m} := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨H, -, rfl⟩
  simpa using H.card_edges_le

/-- Every `F`-free `r`-uniform hypergraph on a finite vertex type `V` has at most
`extremalNumber r (Fintype.card V) F` edges. -/
theorem card_edges_le_extremalNumber [Fintype V] [DecidableEq V] {F : UniformHypergraph r W}
    {H : UniformHypergraph r V} (hfree : ¬ F.Embeds H) :
    #H.edges ≤ extremalNumber r (Fintype.card V) F := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : UniformHypergraph r (Fin (Fintype.card V)) := H.mapEquiv e
  have hfree' : ¬ F.Embeds H' := fun hemb ↦ by
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    refine hfree (embeds_iff.mpr ⟨e.symm ∘ f, isEmbed_iff.mpr
      ⟨e.symm.injective.comp (isEmbed_iff.mp hf).1, isHom_iff.mpr fun s hs ↦ ?_⟩⟩)
    have hmem' : (s.image f).map e.symm.toEmbedding ∈ H.edges :=
      mem_mapEquiv_edges_iff.mp ((isEmbed_iff.mp hf).2.image_mem hs)
    simpa [Finset.map_eq_image, Finset.image_image] using hmem'
  rw [extremalNumber_def]
  exact le_csSup (bddAbove_extremalNumber_set r (Fintype.card V) F)
    ⟨H', hfree', H.card_edges_mapEquiv e⟩

/-- If there exists at least one `F`-free `r`-uniform hypergraph on `Fin n`, then
`extremalNumber r n F` is attained by some `F`-free `r`-uniform hypergraph on `Fin n`. -/
theorem exists_not_embeds_card_edges_eq_extremalNumber {F : UniformHypergraph r W}
    (hne : ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H) :
    ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H ∧ #H.edges = extremalNumber r n F := by
  rcases hne with ⟨H₀, hH₀⟩
  have hS :
      {m : ℕ | ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H ∧ #H.edges = m}.Nonempty :=
    ⟨#H₀.edges, H₀, hH₀, rfl⟩
  exact Nat.sSup_mem hS (bddAbove_extremalNumber_set r n F)

/-- If `F` has at least one hyperedge, the empty hypergraph on `V` is `F`-free. -/
lemma not_embeds_empty_of_edges_nonempty {F : UniformHypergraph r W} [DecidableEq V]
    (hF : F.edges.Nonempty) : ¬ F.Embeds (empty r V) := fun hemb ↦ by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases hF with ⟨e, he⟩
  have himg := (isEmbed_iff.mp hf).2.image_mem he
  rw [edges_empty] at himg
  exact notMem_empty _ himg

/-- For every `r`, `n`, and `F`, `extremalNumber r n F ≤ n.choose r`. -/
theorem extremalNumber_le_choose (r n : ℕ) (F : UniformHypergraph r W) :
    extremalNumber r n F ≤ n.choose r := by
  rw [extremalNumber_def]
  by_cases hne :
      {m : ℕ | ∃ H : UniformHypergraph r (Fin n), ¬ F.Embeds H ∧ #H.edges = m}.Nonempty
  · refine csSup_le hne ?_
    rintro m ⟨H, -, rfl⟩
    simpa using H.card_edges_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty, Nat.bot_eq_zero]
    exact Nat.zero_le _

/-- **Katona–Nemetz–Simonovits averaging monotonicity**: for `r ≤ n`, the normalized extremal
number `ex(n, F) / C(n, r)` is nonincreasing in `n`. -/
theorem extremalNumber_div_choose_antitone_step {F : UniformHypergraph r W} (hrn : r ≤ n) :
    (extremalNumber r (n + 1) F : ℝ) / ((n + 1).choose r : ℝ) ≤
      (extremalNumber r n F : ℝ) / (n.choose r : ℝ) := by
  by_cases hne : ∃ H : UniformHypergraph r (Fin (n + 1)), ¬ F.Embeds H
  · rcases exists_not_embeds_card_edges_eq_extremalNumber hne with ⟨H, hfree, hcard⟩
    let del (v : Fin (n + 1)) : UniformHypergraph r (Fin n) :=
      { edges := (H.edges.filter (v ∉ ·)).preimage (fun s ↦ s.map (Fin.succAboveEmb v))
          (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Fin.succAboveEmb v)).injective h)
        edge_card := fun e he ↦ by
          simpa using H.edge_card _ (mem_filter.mp (mem_preimage.mp he)).1 }
    have hdel_free : ∀ v : Fin (n + 1), ¬ F.Embeds (del v) := fun v hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      refine hfree (embeds_iff.mpr ⟨Fin.succAbove v ∘ f, isEmbed_iff.mpr
        ⟨Fin.succAbove_right_injective.comp (isEmbed_iff.mp hf).1,
          isHom_iff.mpr fun e he ↦ ?_⟩⟩)
      have hmem : e.image f ∈ (del v).edges := (isEmbed_iff.mp hf).2.image_mem he
      dsimp only [del] at hmem
      have hH := (mem_filter.mp (mem_preimage.mp hmem)).1
      simpa [Finset.map_eq_image, Finset.image_image] using hH
    have hdel_card : ∀ v : Fin (n + 1), #(del v).edges = #(H.edges.filter (v ∉ ·)) := fun v ↦
      card_bij (fun e _ ↦ e.map (Fin.succAboveEmb v))
        (fun e he ↦ by dsimp only [del] at he; exact mem_preimage.mp he)
        (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Fin.succAboveEmb v)).injective h)
        fun e he ↦
          have hmap := map_succAbove_preimage_eq (mem_filter.mp he).2
          ⟨_, by dsimp only [del]; exact mem_preimage.mpr (hmap.symm ▸ he), hmap⟩
    have hsum_eq : ∑ v : Fin (n + 1), #(del v).edges = (n + 1 - r) * #H.edges := by
      calc ∑ v : Fin (n + 1), #(del v).edges
          = ∑ v : Fin (n + 1), #(H.edges.filter (v ∉ ·)) :=
            sum_congr rfl fun v _ ↦ hdel_card v
        _ = ∑ v : Fin (n + 1), ∑ e ∈ H.edges, if v ∉ e then 1 else 0 := by
            simp only [card_filter]
        _ = ∑ e ∈ H.edges, ∑ v : Fin (n + 1), if v ∉ e then 1 else 0 := sum_comm
        _ = ∑ e ∈ H.edges, (n + 1 - r) := sum_congr rfl fun e he ↦ by
            rw [← card_filter, sum_card_succAbove_avoid e (H.edge_card e he)]
        _ = (n + 1 - r) * #H.edges := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsum_le : ∑ v : Fin (n + 1), #(del v).edges ≤ (n + 1) * extremalNumber r n F := by
      calc ∑ v : Fin (n + 1), #(del v).edges
          ≤ ∑ _v : Fin (n + 1), extremalNumber r n F := sum_le_sum fun v _ ↦ by
            simpa using card_edges_le_extremalNumber (hdel_free v)
        _ = (n + 1) * extremalNumber r n F := by simp
    exact div_choose_step_of_mul_le hrn (by rw [← hcard, ← hsum_eq]; exact hsum_le)
  · have hzero : extremalNumber r (n + 1) F = 0 := by
      rw [extremalNumber_def]
      have hemp :
          {m : ℕ |
            ∃ H : UniformHypergraph r (Fin (n + 1)), ¬ F.Embeds H ∧ #H.edges = m} = ∅ := by
        ext m
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro H hH; exact absurd ⟨H, hH⟩ hne
      rw [hemp, sSup_empty, Nat.bot_eq_zero]
    rw [hzero, Nat.cast_zero, zero_div]; positivity

/-- The normalized extremal numbers `ex(n, F) / C(n, r)` converge to `extremalDensity r F` as
`n → ∞`. -/
theorem tendsto_extremalNumber_div_choose {F : UniformHypergraph r W} :
    Tendsto (fun n ↦ (extremalNumber r n F : ℝ) / (n.choose r : ℝ))
      atTop (𝓝 (extremalDensity r F)) := by
  rw [extremalDensity_def]
  exact tendsto_limUnder_of_antitone_from
    (fun _ hn ↦ extremalNumber_div_choose_antitone_step hn) (fun _ ↦ by positivity)

/-- `extremalDensity r F` is nonnegative. -/
theorem extremalDensity_nonneg {F : UniformHypergraph r W} : 0 ≤ extremalDensity r F :=
  ge_of_tendsto' (tendsto_extremalNumber_div_choose (F := F)) fun _ ↦ by positivity

/-- `extremalDensity r F` is at most `1`. -/
theorem extremalDensity_le_one {F : UniformHypergraph r W} : extremalDensity r F ≤ 1 := by
  refine le_of_tendsto (tendsto_extremalNumber_div_choose (F := F)) ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have hpos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  exact (div_le_one hpos).mpr (by exact_mod_cast extremalNumber_le_choose r n F)

/-- If `(extremalNumber r n F : ℝ) / (n.choose r : ℝ) ≤ c` eventually, then
`extremalDensity r F ≤ c`. -/
theorem extremalDensity_le_of_eventually_le {F : UniformHypergraph r W} {c : ℝ}
    (h : ∀ᶠ n in atTop, (extremalNumber r n F : ℝ) / (n.choose r : ℝ) ≤ c) :
    extremalDensity r F ≤ c :=
  le_of_tendsto (tendsto_extremalNumber_div_choose (F := F)) h

/-- If `c ≤ (extremalNumber r n F : ℝ) / (n.choose r : ℝ)` eventually, then
`c ≤ extremalDensity r F`. -/
theorem le_extremalDensity_of_eventually_le {F : UniformHypergraph r W} {c : ℝ}
    (h : ∀ᶠ n in atTop, c ≤ (extremalNumber r n F : ℝ) / (n.choose r : ℝ)) :
    c ≤ extremalDensity r F :=
  ge_of_tendsto (tendsto_extremalNumber_div_choose (F := F)) h

/-- Isomorphic forbidden hypergraphs have equal extremal numbers. -/
theorem extremalNumber_congr_iso {F : UniformHypergraph r W} {F' : UniformHypergraph r W'}
    (hiso : F.IsIso F') (n : ℕ) :
    extremalNumber r n F = extremalNumber r n F' := by
  classical
  rcases isIso_iff.mp hiso with ⟨φ⟩
  have hiff : ∀ H : UniformHypergraph r (Fin n), F.Embeds H ↔ F'.Embeds H := fun H ↦
    ⟨fun hemb ↦ let ⟨f, hf⟩ := embeds_iff.mp hemb
        embeds_iff.mpr ⟨f ∘ φ.symm, hf.comp φ.symm.isInducedEmbed.isEmbed⟩,
      fun hemb ↦ let ⟨g, hg⟩ := embeds_iff.mp hemb
        embeds_iff.mpr ⟨g ∘ φ, hg.comp φ.isInducedEmbed.isEmbed⟩⟩
  simp only [extremalNumber_def, hiff]

/-- Isomorphic forbidden hypergraphs have equal extremal densities. -/
theorem extremalDensity_congr_iso {F : UniformHypergraph r W} {F' : UniformHypergraph r W'}
    (hiso : F.IsIso F') : extremalDensity r F = extremalDensity r F' := by
  simp only [extremalDensity_def, extremalNumber_congr_iso hiso]

end UnweightedTuran

/-! ### 2. Weighted `r`-Uniform Hypergraphs, Weighted Turán Numbers, and Densities -/

section WeightedTuran

variable {r n t t₁ t₂ k : ℕ} {U V W : Type*}

/-- The **`r`-uniform total weight** of an edge-weighting `w : Finset V → ℕ`: the sum of `w e`
over all `r`-element subsets `e ⊆ V`. -/
def uniformTotalWeight (r : ℕ) [Fintype V] (w : Finset V → ℕ) : ℕ :=
  ∑ e ∈ (univ : Finset V).powersetCard r, w e

/-- Definitional unfolding of `uniformTotalWeight r w`. -/
lemma uniformTotalWeight_def (r : ℕ) [Fintype V] (w : Finset V → ℕ) :
    uniformTotalWeight r w = ∑ e ∈ (univ : Finset V).powersetCard r, w e := by rfl

/-- For any `r`-uniform weight function (`IsUniformWeight r w`), `uniformTotalWeight r w` agrees
with `WeightedHypergraph.totalWeight w`. -/
lemma uniformTotalWeight_eq_totalWeight_of_isUniformWeight [Fintype V] {w : Finset V → ℕ}
    (hw : IsUniformWeight r w) : uniformTotalWeight r w = totalWeight w := by
  rw [uniformTotalWeight_def, totalWeight_def]
  refine sum_subset (subset_univ _) fun e _ he ↦ ?_
  by_contra hne
  exact he (mem_powersetCard.mpr ⟨subset_univ e, hw.card_eq (Nat.pos_of_ne_zero hne)⟩)

/-- The **weighted degree** of a vertex `v : V` in an `r`-uniform weighting `w : Finset V → ℕ`:
the sum of `w e` over all `r`-element subsets `e ⊆ V` containing `v`. -/
def weightedDegree (r : ℕ) [Fintype V] [DecidableEq V] (w : Finset V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ ((univ : Finset V).powersetCard r).filter (v ∈ ·), w e

/-- Definitional unfolding of `weightedDegree r w v`. -/
lemma weightedDegree_def (r : ℕ) [Fintype V] [DecidableEq V] (w : Finset V → ℕ) (v : V) :
    weightedDegree r w v =
      ∑ e ∈ ((univ : Finset V).powersetCard r).filter (v ∈ ·), w e := by rfl

/-- An edge-weighting `w : Finset V → ℕ` is **weighted `(F, t)`-free** (`IsWeightedFree F t w`)
if for every injective map `f : W ↪ V`, the total weight of the embedded copy of `F` is strictly
less than `t`. -/
def IsWeightedFree (F : UniformHypergraph r W) (t : ℕ) (w : Finset V → ℕ) : Prop :=
  ∀ f : W ↪ V, ∑ e ∈ F.edges, w (e.map f) < t

/-- Definitional unfolding of `IsWeightedFree F t w`. -/
lemma isWeightedFree_def (F : UniformHypergraph r W) (t : ℕ) (w : Finset V → ℕ) :
    IsWeightedFree F t w = (∀ f : W ↪ V, ∑ e ∈ F.edges, w (e.map f) < t) := by rfl

/-- The **weighted Turán extremal number** `ex_w(n, F, t)`: the maximum `r`-uniform total weight
of a weighted `(F, t)`-free weighting `w : Finset (Fin n) → ℕ`. -/
noncomputable def weightedExtremalNumber (r n : ℕ) {W : Type*} (F : UniformHypergraph r W)
    (t : ℕ) : ℕ :=
  sSup {m : ℕ |
    ∃ w : Finset (Fin n) → ℕ, IsWeightedFree F t w ∧ uniformTotalWeight r w = m}

/-- Definitional unfolding of `weightedExtremalNumber r n F t`. -/
lemma weightedExtremalNumber_def (r n : ℕ) (F : UniformHypergraph r W) (t : ℕ) :
    weightedExtremalNumber r n F t =
      sSup {m : ℕ |
        ∃ w : Finset (Fin n) → ℕ, IsWeightedFree F t w ∧ uniformTotalWeight r w = m} := by
  rfl

/-- The **weighted Turán density** `π_w(F, t) = lim_{n → ∞} ex_w(n, F, t) / C(n, r)`. -/
noncomputable def weightedTuranDensity (r : ℕ) {W : Type*} (F : UniformHypergraph r W)
    (t : ℕ) : ℝ :=
  limUnder atTop fun n ↦ (weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ)

/-- Definitional unfolding of `weightedTuranDensity r F t`. -/
lemma weightedTuranDensity_def (r : ℕ) (F : UniformHypergraph r W) (t : ℕ) :
    weightedTuranDensity r F t =
      limUnder atTop fun n ↦ (weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ) := by rfl

/-- Under `[DecidableEq V]`, `IsWeightedFree F t w` is equivalent to quantifying over injective
functions `f : W → V` using `Finset.image`. -/
theorem isWeightedFree_iff_injective [DecidableEq V] {F : UniformHypergraph r W}
    {w : Finset V → ℕ} :
    IsWeightedFree F t w ↔
      ∀ f : W → V, Function.Injective f → ∑ e ∈ F.edges, w (e.image f) < t := by
  rw [isWeightedFree_def]
  exact ⟨fun h f hf ↦ by simpa [Finset.map_eq_image] using h ⟨f, hf⟩,
    fun h f ↦ by simpa [Finset.map_eq_image] using h f f.injective⟩

/-- Weighted `(F, t)`-freeness is monotone in the threshold `t`. -/
lemma isWeightedFree_mono_t {F : UniformHypergraph r W} {w : Finset V → ℕ}
    (ht : t₁ ≤ t₂) (hw : IsWeightedFree F t₁ w) : IsWeightedFree F t₂ w :=
  fun f ↦ lt_of_lt_of_le (hw f) ht

/-- Decreasing weights on all `r`-sets preserves `IsWeightedFree F t`. -/
lemma isWeightedFree_mono_weight {F : UniformHypergraph r W} {w₁ w₂ : Finset V → ℕ}
    (hle : ∀ e : Finset V, #e = r → w₁ e ≤ w₂ e) (hw₂ : IsWeightedFree F t w₂) :
    IsWeightedFree F t w₁ := fun f ↦
  lt_of_le_of_lt
    (sum_le_sum fun e he ↦ hle (e.map f) (by rw [card_map, F.edge_card e he])) (hw₂ f)

/-- Pulling back a weighted `(F, t)`-free weighting along an embedding `g : U ↪ V` preserves
weighted `(F, t)`-freeness. -/
lemma isWeightedFree_comp_emb {F : UniformHypergraph r W} {w : Finset V → ℕ}
    (g : U ↪ V) (hw : IsWeightedFree F t w) :
    IsWeightedFree F t (fun e ↦ w (e.map g)) := fun f ↦ by
  simpa [Finset.map_map] using hw (f.trans g)

/-- **Weighted handshaking lemma**: the sum of weighted degrees over all vertices equals `r` times
the `r`-uniform total weight. -/
theorem sum_weightedDegree_eq_mul_uniformTotalWeight [Fintype V] [DecidableEq V]
    (r : ℕ) (w : Finset V → ℕ) :
    ∑ v : V, weightedDegree r w v = r * uniformTotalWeight r w := by
  simp_rw [weightedDegree_def, sum_filter]
  rw [sum_comm, uniformTotalWeight_def, mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  calc ∑ v : V, (if v ∈ e then w e else 0)
      = ∑ _v ∈ e, w e := by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = r * w e := by rw [sum_const, smul_eq_mul, (mem_powersetCard.mp he).2]

/-- If `w e ≤ k` for every `r`-element subset `e`, then
`uniformTotalWeight r w ≤ k * C(|V|, r)`. -/
lemma uniformTotalWeight_le_mul_choose_of_forall_le [Fintype V] {w : Finset V → ℕ}
    (hk : ∀ e : Finset V, #e = r → w e ≤ k) :
    uniformTotalWeight r w ≤ k * (Fintype.card V).choose r := by
  rw [uniformTotalWeight_def]
  calc ∑ e ∈ (univ : Finset V).powersetCard r, w e
      ≤ ∑ _e ∈ (univ : Finset V).powersetCard r, k :=
        sum_le_sum fun e he ↦ hk e (mem_powersetCard.mp he).2
    _ = k * (Fintype.card V).choose r := by
        rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, mul_comm]

/-- The `r`-uniform total weight of the constant weighting `k` is `k * C(|V|, r)`. -/
@[simp] lemma uniformTotalWeight_const [Fintype V] (r k : ℕ) :
    uniformTotalWeight r (fun _ : Finset V ↦ k) = k * (Fintype.card V).choose r := by
  rw [uniformTotalWeight_def, sum_const, smul_eq_mul, card_powersetCard, card_univ, mul_comm]

/-- `uniformTotalWeight r` is additive in the weighting function. -/
lemma uniformTotalWeight_add [Fintype V] (r : ℕ) (w₁ w₂ : Finset V → ℕ) :
    uniformTotalWeight r (fun e ↦ w₁ e + w₂ e) =
      uniformTotalWeight r w₁ + uniformTotalWeight r w₂ := by
  rw [uniformTotalWeight_def, uniformTotalWeight_def, uniformTotalWeight_def, sum_add_distrib]

private lemma uniformTotalWeight_comp_equiv [Fintype U] [Fintype V] (r : ℕ) (e : U ≃ V)
    (w : Finset V → ℕ) :
    uniformTotalWeight r (fun s ↦ w (s.map e.toEmbedding)) = uniformTotalWeight r w := by
  rw [uniformTotalWeight_def, uniformTotalWeight_def]
  refine sum_bij (fun s _ ↦ s.map e.toEmbedding)
    (fun s hs ↦
      mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hs).2]⟩)
    (fun _ _ _ _ h ↦ (Finset.mapEmbedding e.toEmbedding).injective h)
    (fun s hs ↦ ⟨s.map e.symm.toEmbedding,
      mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hs).2]⟩,
      by ext x; simp⟩)
    (fun _ _ ↦ rfl)

/-- If `F` has at least one edge and `|W| ≤ |V|`, then every weighted `(F, t)`-free weighting `w`
on `V` satisfies `w e < t` on every `r`-element subset `e ⊆ V`. -/
theorem weight_lt_of_isWeightedFree [Fintype W] [Fintype V] {F : UniformHypergraph r W}
    {w : Finset V → ℕ} (hF : F.edges.Nonempty) (hcard : Fintype.card W ≤ Fintype.card V)
    (hw : IsWeightedFree F t w) {e : Finset V} (he : #e = r) : w e < t := by
  classical
  rcases hF with ⟨e₀, he₀⟩
  have he₀_card : #e₀ = r := F.edge_card e₀ he₀
  have hcompl_card : #(univ \ e₀) ≤ #(univ \ e) := by
    rw [card_sdiff_of_subset (subset_univ e₀), card_sdiff_of_subset (subset_univ e),
      card_univ, card_univ, he₀_card, he]
    omega
  have hbij_e : Nonempty (↥e₀ ≃ ↥e) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe, he₀_card, he]
  rcases hbij_e with ⟨φ⟩
  let ψ : ↥(univ \ e₀) ↪ ↥(univ \ e) :=
    ((Fintype.equivFin ↥(univ \ e₀)).toEmbedding.trans
      (Fin.castLEEmb (by simpa only [Fintype.card_coe] using hcompl_card))).trans
        (Fintype.equivFin ↥(univ \ e)).symm.toEmbedding
  let ffun : W → V := fun x ↦
    if hx : x ∈ e₀ then (φ ⟨x, hx⟩).val
    else (ψ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).val
  have hfinj : Function.Injective ffun := by
    intro x y hxy
    dsimp only [ffun] at hxy
    split_ifs at hxy with hx hy hy
    · exact congrArg Subtype.val (φ.injective (Subtype.ext hxy))
    · exact absurd (hxy ▸ (φ ⟨x, hx⟩).property)
        (mem_sdiff.mp (ψ ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).property).2
    · exact absurd (hxy.symm ▸ (φ ⟨y, hy⟩).property)
        (mem_sdiff.mp (ψ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).property).2
    · exact congrArg Subtype.val (ψ.injective (Subtype.ext hxy))
  let f : W ↪ V := ⟨ffun, hfinj⟩
  have hmap : e₀.map f = e := by
    ext v; simp only [Finset.mem_map, f, ffun]
    refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_,
      fun hv ↦ ⟨(φ.symm ⟨v, hv⟩).val, (φ.symm ⟨v, hv⟩).property, ?_⟩⟩
    · subst hEq; change (if hx' : x ∈ e₀ then (φ ⟨x, hx'⟩).val else _) ∈ e
      split_ifs; exact (φ ⟨x, hx⟩).property
    · change (if hx' : (φ.symm ⟨v, hv⟩).val ∈ e₀ then (φ ⟨_, hx'⟩).val else _) = v
      have hmem := (φ.symm ⟨v, hv⟩).property; split_ifs
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv⟩)
  exact lt_of_le_of_lt
    (hmap ▸ single_le_sum (f := fun s ↦ w (s.map f)) (fun _ _ ↦ Nat.zero_le _) he₀) (hw f)

/-- If `F` has at least one edge and `|W| ≤ |V|`, then every weighted `(F, t)`-free weighting `w`
on `V` satisfies `uniformTotalWeight r w ≤ (t - 1) * C(|V|, r)`. -/
theorem uniformTotalWeight_le_of_isWeightedFree [Fintype W] [Fintype V]
    {F : UniformHypergraph r W} {w : Finset V → ℕ} (hF : F.edges.Nonempty)
    (hcard : Fintype.card W ≤ Fintype.card V) (hw : IsWeightedFree F t w) :
    uniformTotalWeight r w ≤ (t - 1) * (Fintype.card V).choose r :=
  uniformTotalWeight_le_mul_choose_of_forall_le fun _ he ↦
    Nat.le_sub_one_of_lt (weight_lt_of_isWeightedFree hF hcard hw he)

/-- For `F.edges.Nonempty` and `Fintype.card W ≤ n`, the set of total weights of
weighted `(F, t)`-free weightings on `Fin n` is bounded above by `(t - 1) * n.choose r`. -/
lemma bddAbove_weightedExtremalNumber_set [Fintype W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (hcard : Fintype.card W ≤ n) :
    BddAbove {m : ℕ |
      ∃ w : Finset (Fin n) → ℕ, IsWeightedFree F t w ∧ uniformTotalWeight r w = m} := by
  refine ⟨(t - 1) * n.choose r, ?_⟩
  rintro m ⟨w, hw, rfl⟩
  simpa using uniformTotalWeight_le_of_isWeightedFree hF (by simpa using hcard) hw

/-- Every weighted `(F, t)`-free weighting `w` on a finite type `V` with `|W| ≤ |V|` has
`uniformTotalWeight r w ≤ weightedExtremalNumber r (Fintype.card V) F t`. -/
theorem uniformTotalWeight_le_weightedExtremalNumber [Fintype W] [Fintype V]
    {F : UniformHypergraph r W} {w : Finset V → ℕ} (hF : F.edges.Nonempty)
    (hcard : Fintype.card W ≤ Fintype.card V) (hw : IsWeightedFree F t w) :
    uniformTotalWeight r w ≤ weightedExtremalNumber r (Fintype.card V) F t := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [weightedExtremalNumber_def]
  exact le_csSup (bddAbove_weightedExtremalNumber_set hF hcard)
    ⟨fun s ↦ w (s.map e.toEmbedding), isWeightedFree_comp_emb e.toEmbedding hw,
      uniformTotalWeight_comp_equiv r e w⟩

/-- For `F.edges.Nonempty`, `|W| ≤ n`, and `1 ≤ t`, `weightedExtremalNumber r n F t` is attained
by some weighted `(F, t)`-free weighting on `Fin n`. -/
theorem exists_isWeightedFree_uniformTotalWeight_eq [Fintype W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (hcard : Fintype.card W ≤ n) (ht : 1 ≤ t) :
    ∃ w : Finset (Fin n) → ℕ,
      IsWeightedFree F t w ∧ uniformTotalWeight r w = weightedExtremalNumber r n F t := by
  have hzero : IsWeightedFree F t (fun _ : Finset (Fin n) ↦ 0) := fun _ ↦ by
    simp only [sum_const_zero]; omega
  have hS :
      Set.Nonempty {m : ℕ |
        ∃ w : Finset (Fin n) → ℕ, IsWeightedFree F t w ∧ uniformTotalWeight r w = m} :=
    ⟨0, fun _ ↦ 0, hzero, by simp⟩
  exact Nat.sSup_mem hS (bddAbove_weightedExtremalNumber_set hF hcard)

/-- For `F.edges.Nonempty` and `|W| ≤ n`, `weightedExtremalNumber r n F t` is monotone in `t` for
`1 ≤ t₁ ≤ t₂`. -/
theorem weightedExtremalNumber_mono_t [Fintype W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (hcard : Fintype.card W ≤ n) (ht₁ : 1 ≤ t₁)
    (ht : t₁ ≤ t₂) :
    weightedExtremalNumber r n F t₁ ≤ weightedExtremalNumber r n F t₂ := by
  rcases exists_isWeightedFree_uniformTotalWeight_eq hF hcard ht₁ with ⟨w, hw, hwt⟩
  rw [← hwt]
  simpa using uniformTotalWeight_le_weightedExtremalNumber hF (by simpa using hcard)
    (isWeightedFree_mono_t ht hw)

/-- At threshold `t = 1`, `weightedExtremalNumber r n F 1 = 0` whenever `F` has at least one edge
and `|W| ≤ n`. -/
theorem weightedExtremalNumber_one_eq_zero [Fintype W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (hcard : Fintype.card W ≤ n) :
    weightedExtremalNumber r n F 1 = 0 := by
  rcases exists_isWeightedFree_uniformTotalWeight_eq hF hcard le_rfl with ⟨w, hw, hwt⟩
  simpa [hwt] using uniformTotalWeight_le_of_isWeightedFree hF (by simpa using hcard) hw

/-- **Weighted averaging monotonicity**: for `F.edges.Nonempty`, `1 ≤ t`, and `max r |W| ≤ n`,
the normalized weighted extremal number `ex_w(n, F, t) / C(n, r)` is nonincreasing in `n`. -/
theorem weightedExtremalNumber_div_choose_antitone_step [Fintype W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (ht : 1 ≤ t) (hn : max r (Fintype.card W) ≤ n) :
    (weightedExtremalNumber r (n + 1) F t : ℝ) / ((n + 1).choose r : ℝ) ≤
      (weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ) := by
  have hrn : r ≤ n := le_trans (le_max_left _ _) hn
  have hWn : Fintype.card W ≤ n := le_trans (le_max_right _ _) hn
  rcases exists_isWeightedFree_uniformTotalWeight_eq hF (hWn.trans (Nat.le_succ n)) ht with
    ⟨w, hw, hwt⟩
  let del (v : Fin (n + 1)) : Finset (Fin n) → ℕ := fun s ↦ w (s.map (Fin.succAboveEmb v))
  have hdel_wt : ∀ v : Fin (n + 1),
      uniformTotalWeight r (del v) =
        ∑ e ∈ ((univ : Finset (Fin (n + 1))).powersetCard r).filter (v ∉ ·), w e := by
    intro v
    rw [uniformTotalWeight_def]
    refine sum_bij (fun s _ ↦ s.map (Fin.succAboveEmb v))
      (fun s hs ↦ mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hs).2]⟩,
        fun hv ↦ by
          rcases Finset.mem_map.mp hv with ⟨y, -, hy⟩
          exact Fin.succAbove_ne v y hy⟩)
      (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Fin.succAboveEmb v)).injective h)
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    rcases mem_filter.mp he with ⟨heCard, hv⟩
    have hmap := map_succAbove_preimage_eq hv
    refine ⟨_, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, hmap⟩
    have hcr := (mem_powersetCard.mp heCard).2
    rwa [← hmap, card_map] at hcr
  have hsum_eq :
      ∑ v : Fin (n + 1), uniformTotalWeight r (del v) = (n + 1 - r) * uniformTotalWeight r w := by
    calc ∑ v : Fin (n + 1), uniformTotalWeight r (del v)
        = ∑ v : Fin (n + 1),
            ∑ e ∈ ((univ : Finset (Fin (n + 1))).powersetCard r).filter (v ∉ ·), w e :=
          sum_congr rfl fun v _ ↦ hdel_wt v
      _ = ∑ v : Fin (n + 1),
            ∑ e ∈ (univ : Finset (Fin (n + 1))).powersetCard r, if v ∉ e then w e else 0 := by
          simp_rw [sum_filter]
      _ = ∑ e ∈ (univ : Finset (Fin (n + 1))).powersetCard r,
            ∑ v : Fin (n + 1), if v ∉ e then w e else 0 := sum_comm
      _ = ∑ e ∈ (univ : Finset (Fin (n + 1))).powersetCard r, (n + 1 - r) * w e :=
          sum_congr rfl fun e he ↦ by
            rw [← sum_filter, sum_const, smul_eq_mul,
              sum_card_succAbove_avoid e (mem_powersetCard.mp he).2]
      _ = (n + 1 - r) * uniformTotalWeight r w := by rw [← mul_sum, uniformTotalWeight_def]
  have hsum_le :
      ∑ v : Fin (n + 1), uniformTotalWeight r (del v) ≤
        (n + 1) * weightedExtremalNumber r n F t := by
    calc ∑ v : Fin (n + 1), uniformTotalWeight r (del v)
        ≤ ∑ _v : Fin (n + 1), weightedExtremalNumber r n F t := sum_le_sum fun v _ ↦ by
          simpa using uniformTotalWeight_le_weightedExtremalNumber hF (by simpa using hWn)
            (isWeightedFree_comp_emb (Fin.succAboveEmb v) hw)
      _ = (n + 1) * weightedExtremalNumber r n F t := by simp
  exact div_choose_step_of_mul_le hrn (by rw [← hwt, ← hsum_eq]; exact hsum_le)

/-- For `F.edges.Nonempty` and `1 ≤ t`, the normalized weighted extremal numbers
`ex_w(n, F, t) / C(n, r)` converge to `weightedTuranDensity r F t` as `n → ∞`. -/
theorem tendsto_weightedExtremalNumber_div_choose [Finite W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (ht : 1 ≤ t) :
    Tendsto (fun n ↦ (weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ))
      atTop (𝓝 (weightedTuranDensity r F t)) := by
  have _ : Fintype W := Fintype.ofFinite W
  rw [weightedTuranDensity_def]
  exact tendsto_limUnder_of_antitone_from
    (fun _ hn ↦ weightedExtremalNumber_div_choose_antitone_step hF ht hn)
    (fun _ ↦ by positivity)

/-- For `F.edges.Nonempty` and `1 ≤ t`, `weightedTuranDensity r F t` is nonnegative. -/
theorem weightedTuranDensity_nonneg [Finite W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (ht : 1 ≤ t) : 0 ≤ weightedTuranDensity r F t :=
  ge_of_tendsto' (tendsto_weightedExtremalNumber_div_choose hF ht) fun _ ↦ by positivity

/-- If `(weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ) ≤ c` eventually, then
`weightedTuranDensity r F t ≤ c`. -/
theorem weightedTuranDensity_le_of_eventually_le [Finite W] {F : UniformHypergraph r W} {c : ℝ}
    (hF : F.edges.Nonempty) (ht : 1 ≤ t)
    (h : ∀ᶠ n in atTop, (weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ) ≤ c) :
    weightedTuranDensity r F t ≤ c :=
  le_of_tendsto (tendsto_weightedExtremalNumber_div_choose hF ht) h

/-- If `c ≤ (weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ)` eventually, then
`c ≤ weightedTuranDensity r F t`. -/
theorem le_weightedTuranDensity_of_eventually_le [Finite W] {F : UniformHypergraph r W} {c : ℝ}
    (hF : F.edges.Nonempty) (ht : 1 ≤ t)
    (h : ∀ᶠ n in atTop, c ≤ (weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ)) :
    c ≤ weightedTuranDensity r F t :=
  ge_of_tendsto (tendsto_weightedExtremalNumber_div_choose hF ht) h

/-- If the normalized weighted extremal numbers are eventually sandwiched above and below by `c`,
then `weightedTuranDensity r F t = c`. -/
theorem weightedTuranDensity_eq_of_bounds [Finite W] {F : UniformHypergraph r W} {c : ℝ}
    (hF : F.edges.Nonempty) (ht : 1 ≤ t)
    (hle : ∀ᶠ n in atTop, (weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ) ≤ c)
    (hge : ∀ᶠ n in atTop, c ≤ (weightedExtremalNumber r n F t : ℝ) / (n.choose r : ℝ)) :
    weightedTuranDensity r F t = c :=
  le_antisymm (weightedTuranDensity_le_of_eventually_le hF ht hle)
    (le_weightedTuranDensity_of_eventually_le hF ht hge)

/-- At threshold `t = 1`, `weightedTuranDensity r F 1 = 0`. -/
theorem weightedTuranDensity_one_eq_zero [Finite W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) : weightedTuranDensity r F 1 = 0 := by
  have _ : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ (weightedTuranDensity_nonneg hF le_rfl)
  refine weightedTuranDensity_le_of_eventually_le hF le_rfl ?_
  filter_upwards [eventually_ge_atTop (Fintype.card W)] with n hn
  rw [weightedExtremalNumber_one_eq_zero hF hn, Nat.cast_zero, zero_div]

/-- `weightedTuranDensity r F t` is monotone in `t` for `1 ≤ t₁ ≤ t₂`. -/
theorem weightedTuranDensity_mono_t [Finite W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (ht₁ : 1 ≤ t₁) (ht : t₁ ≤ t₂) :
    weightedTuranDensity r F t₁ ≤ weightedTuranDensity r F t₂ := by
  have _ : Fintype W := Fintype.ofFinite W
  refine le_of_tendsto_of_tendsto
    (tendsto_weightedExtremalNumber_div_choose hF ht₁)
    (tendsto_weightedExtremalNumber_div_choose hF (ht₁.trans ht)) ?_
  filter_upwards [eventually_ge_atTop (Fintype.card W)] with n hn
  gcongr
  exact weightedExtremalNumber_mono_t hF hn ht₁ ht

end WeightedTuran

/-! ### 3. Bridge Between Unweighted and Weighted Turán Theory -/

section Bridge

variable {r n t k : ℕ} {V W : Type*}

/-- The `r`-uniform total weight of `indicatorWeight H` equals `#H.edges`. -/
@[simp] lemma uniformTotalWeight_indicatorWeight [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    uniformTotalWeight r (indicatorWeight H) = #H.edges := by
  rw [uniformTotalWeight_eq_totalWeight_of_isUniformWeight (isUniformWeight_indicatorWeight H),
    totalWeight_indicatorWeight]

/-- An `r`-uniform hypergraph `H` is `F`-free iff its indicator weight is weighted
`(F, #F.edges)`-free. -/
theorem isWeightedFree_indicatorWeight_iff [DecidableEq V] {F : UniformHypergraph r W}
    {H : UniformHypergraph r V} :
    IsWeightedFree F (#F.edges) (indicatorWeight H) ↔ ¬ F.Embeds H := by
  rw [isWeightedFree_iff_injective, embeds_iff]
  push Not
  refine forall_congr' fun f ↦ ?_
  rw [isEmbed_iff, isHom_iff]
  refine ⟨fun h ⟨hf, hhom⟩ ↦ ?_, fun h hf ↦ ?_⟩
  · have hlt := h hf
    have heq : ∑ e ∈ F.edges, indicatorWeight H (e.image f) = #F.edges := by
      calc ∑ e ∈ F.edges, indicatorWeight H (e.image f)
          = ∑ _e ∈ F.edges, 1 := sum_congr rfl fun e he ↦ by
            simp [indicatorWeight_apply, hhom e he]
        _ = #F.edges := by simp
    omega
  · have hnot : ¬ ∀ e ∈ F.edges, e.image f ∈ H.edges := fun hhom ↦ h ⟨hf, hhom⟩
    push Not at hnot
    rcases hnot with ⟨e₀, he₀, he₀_not⟩
    have hlt : ∑ e ∈ F.edges, indicatorWeight H (e.image f) < ∑ _e ∈ F.edges, 1 := by
      refine sum_lt_sum (fun e _ ↦ ?_) ⟨e₀, he₀, ?_⟩
      · simp only [indicatorWeight_apply]; split_ifs <;> omega
      · simp [indicatorWeight_apply, he₀_not]
    simpa using hlt

/-- Adding a constant weight `k` to the indicator weight of an `F`-free hypergraph yields a
weighted `(F, (k + 1) * #F.edges)`-free weighting. -/
theorem isWeightedFree_const_add_indicatorWeight [DecidableEq V] {F : UniformHypergraph r W}
    {H : UniformHypergraph r V} (hfree : ¬ F.Embeds H) (k : ℕ) :
    IsWeightedFree F ((k + 1) * #F.edges) (fun e ↦ k + indicatorWeight H e) := fun f ↦ by
  have hind : ∑ e ∈ F.edges, indicatorWeight H (e.map f) < #F.edges :=
    (isWeightedFree_indicatorWeight_iff.mpr hfree) f
  rw [sum_add_distrib, sum_const, smul_eq_mul]
  calc #F.edges * k + ∑ e ∈ F.edges, indicatorWeight H (e.map f)
      < #F.edges * k + #F.edges := Nat.add_lt_add_left hind _
    _ = (k + 1) * #F.edges := by ring

/-- The unweighted extremal number `ex(n, F)` is bounded above by the weighted extremal number at
threshold `#F.edges`. -/
theorem extremalNumber_le_weightedExtremalNumber [Fintype W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (hcard : Fintype.card W ≤ n) :
    extremalNumber r n F ≤ weightedExtremalNumber r n F (#F.edges) := by
  rcases exists_not_embeds_card_edges_eq_extremalNumber
      ⟨empty r (Fin n), not_embeds_empty_of_edges_nonempty hF⟩ with ⟨H, hfree, hH⟩
  simpa [uniformTotalWeight_indicatorWeight, hH] using
    uniformTotalWeight_le_weightedExtremalNumber hF (by simpa using hcard)
      (isWeightedFree_indicatorWeight_iff.mpr hfree)

/-- The unweighted Turán density `π(F)` is bounded above by `π_w(F, #F.edges)`. -/
theorem extremalDensity_le_weightedTuranDensity [Finite W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) :
    extremalDensity r F ≤ weightedTuranDensity r F (#F.edges) := by
  have _ : Fintype W := Fintype.ofFinite W
  refine le_of_tendsto_of_tendsto (tendsto_extremalNumber_div_choose (F := F))
    (tendsto_weightedExtremalNumber_div_choose hF (card_pos.mpr hF)) ?_
  filter_upwards [eventually_ge_atTop (Fintype.card W)] with n hn
  gcongr; exact extremalNumber_le_weightedExtremalNumber hF hn

/-- If `k * #F.edges < t`, the constant weighting `k` gives
`k * n.choose r ≤ weightedExtremalNumber r n F t`. -/
theorem mul_choose_le_weightedExtremalNumber [Fintype W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (hcard : Fintype.card W ≤ n) (hkt : k * #F.edges < t) :
    k * n.choose r ≤ weightedExtremalNumber r n F t := by
  simpa [uniformTotalWeight_const] using
    uniformTotalWeight_le_weightedExtremalNumber hF (by simpa using hcard)
      (w := fun _ : Finset (Fin n) ↦ k)
      fun _ ↦ by simpa [sum_const, smul_eq_mul, mul_comm] using hkt

/-- If `k * #F.edges < t`, then `(k : ℝ) ≤ weightedTuranDensity r F t`. -/
theorem le_weightedTuranDensity_of_mul_lt [Finite W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (hkt : k * #F.edges < t) :
    (k : ℝ) ≤ weightedTuranDensity r F t := by
  have _ : Fintype W := Fintype.ofFinite W
  have ht : 1 ≤ t := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hkt)
  refine le_weightedTuranDensity_of_eventually_le hF ht ?_
  filter_upwards [eventually_ge_atTop (max r (Fintype.card W))] with n hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (le_trans (le_max_left _ _) hn)))]
  exact_mod_cast mul_choose_le_weightedExtremalNumber hF (le_trans (le_max_right _ _) hn) hkt

/-- Shifting an extremal `F`-free hypergraph by constant weight `k` gives
`k * n.choose r + ex(n, F) ≤ ex_w(n, F, (k + 1) * #F.edges)`. -/
theorem mul_choose_add_extremalNumber_le_weightedExtremalNumber [Fintype W]
    {F : UniformHypergraph r W} (hF : F.edges.Nonempty) (hcard : Fintype.card W ≤ n) (k : ℕ) :
    k * n.choose r + extremalNumber r n F ≤
      weightedExtremalNumber r n F ((k + 1) * #F.edges) := by
  rcases exists_not_embeds_card_edges_eq_extremalNumber
      ⟨empty r (Fin n), not_embeds_empty_of_edges_nonempty hF⟩ with ⟨H, hfree, hH⟩
  have hle := uniformTotalWeight_le_weightedExtremalNumber hF (by simpa using hcard)
    (isWeightedFree_const_add_indicatorWeight hfree k)
  rw [uniformTotalWeight_add, uniformTotalWeight_const, uniformTotalWeight_indicatorWeight,
    Fintype.card_fin, hH] at hle
  exact hle

/-- In the density limit,
`(k : ℝ) + extremalDensity r F ≤ weightedTuranDensity r F ((k + 1) * #F.edges)`. -/
theorem add_extremalDensity_le_weightedTuranDensity [Finite W] {F : UniformHypergraph r W}
    (hF : F.edges.Nonempty) (k : ℕ) :
    (k : ℝ) + extremalDensity r F ≤ weightedTuranDensity r F ((k + 1) * #F.edges) := by
  have _ : Fintype W := Fintype.ofFinite W
  have ht : 1 ≤ (k + 1) * #F.edges := Nat.mul_pos (Nat.succ_pos k) (card_pos.mpr hF)
  refine le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (tendsto_extremalNumber_div_choose (F := F)))
    (tendsto_weightedExtremalNumber_div_choose hF ht) ?_
  filter_upwards [eventually_ge_atTop (max r (Fintype.card W))] with n hn
  have hpos : (0 : ℝ) < (n.choose r : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (le_trans (le_max_left _ _) hn))
  have hmul : ((k * n.choose r + extremalNumber r n F : ℕ) : ℝ) ≤
      (weightedExtremalNumber r n F ((k + 1) * #F.edges) : ℝ) := by
    exact_mod_cast mul_choose_add_extremalNumber_le_weightedExtremalNumber hF
      (le_trans (le_max_right _ _) hn) k
  rw [show (k : ℝ) + (extremalNumber r n F : ℝ) / (n.choose r : ℝ) =
      ((k * n.choose r + extremalNumber r n F : ℕ) : ℝ) / (n.choose r : ℝ) by
    push_cast; field_simp [hpos.ne']]
  exact div_le_div_of_nonneg_right hmul hpos.le

end Bridge

/-! ### 4. Non-Vacuity Witnesses and Concrete Exact Evaluations -/

section Witnesses

/-- Positive and negative witnesses for `IsWeightedFree` on `complete 2 (Fin 2)` over `Fin 3`. -/
theorem exists_nontrivial_isWeightedFree_witnesses :
    IsWeightedFree (complete 2 (Fin 2)) 2 (fun _ : Finset (Fin 3) ↦ 1) ∧
      ¬ IsWeightedFree (complete 2 (Fin 2)) 2 (fun _ : Finset (Fin 3) ↦ 2) := by
  have hcard : #(complete 2 (Fin 2)).edges = 1 := by
    rw [card_edges_complete, Fintype.card_fin]; decide
  refine ⟨fun _ ↦ by rw [sum_const, smul_eq_mul, hcard]; norm_num, fun h ↦ ?_⟩
  have hlt := h (Fin.castLEEmb (by decide : 2 ≤ 3))
  rw [sum_const, smul_eq_mul, hcard] at hlt; omega

/-- Exact small evaluation: `extremalNumber 2 3 (complete 2 (Fin 3)) = 2`. -/
theorem extremalNumber_two_three_complete_three :
    extremalNumber 2 3 (complete 2 (Fin 3)) = 2 := by
  have hFne : (complete 2 (Fin 3)).edges.Nonempty := by
    rw [← card_pos, card_edges_complete, Fintype.card_fin]; decide
  refine le_antisymm ?_ ?_
  · rcases exists_not_embeds_card_edges_eq_extremalNumber
        ⟨empty 2 (Fin 3), not_embeds_empty_of_edges_nonempty hFne⟩ with ⟨H, hfree, hcard⟩
    have hle3 : #H.edges ≤ 3 := by simpa using H.card_edges_le
    have hne3 : #H.edges ≠ 3 := fun hEq ↦ by
      have heq : H.edges = (complete 2 (Fin 3)).edges :=
        eq_of_subset_of_card_le (fun e he ↦ mem_edges_complete.mpr (H.edge_card e he))
          (by rw [card_edges_complete, Fintype.card_fin, hEq]; decide)
      exact hfree (embeds_iff.mpr ⟨id, isEmbed_iff.mpr
        ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ by simpa [heq] using he⟩⟩)
    omega
  · let H₂ : UniformHypergraph 2 (Fin 3) :=
      ⟨{{0, 1}, {1, 2}}, fun e he ↦ by
        rcases mem_insert.mp he with rfl | he'
        · decide
        · rw [mem_singleton.mp he']; decide⟩
    have hH₂_card : #H₂.edges = 2 := by decide
    have hH₂_free : ¬ (complete 2 (Fin 3)).Embeds H₂ := fun hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have hsub : (complete 2 (Fin 3)).edges.image (Finset.image f) ⊆ H₂.edges := by
        intro s hs; rcases mem_image.mp hs with ⟨e, he, rfl⟩
        exact (isEmbed_iff.mp hf).2.image_mem he
      have hinj : Function.Injective (Finset.image f) := fun s₁ s₂ hEq ↦ by
        have hfinj := (isEmbed_iff.mp hf).1
        ext x; have hiff : f x ∈ s₁.image f ↔ f x ∈ s₂.image f := by rw [hEq]
        simp only [mem_image] at hiff
        exact ⟨fun hx ↦ let ⟨_, hy, h⟩ := hiff.mp ⟨x, hx, rfl⟩; hfinj h ▸ hy,
          fun hx ↦ let ⟨_, hy, h⟩ := hiff.mpr ⟨x, hx, rfl⟩; hfinj h ▸ hy⟩
      have hle := card_le_card hsub
      rw [card_image_of_injective _ hinj, card_edges_complete, Fintype.card_fin, hH₂_card] at hle
      revert hle; decide
    simpa [hH₂_card] using card_edges_le_extremalNumber hH₂_free

/-- Exact small evaluation: `weightedExtremalNumber 2 3 (complete 2 (Fin 2)) 2 = 3`. -/
theorem weightedExtremalNumber_two_three_complete_two :
    weightedExtremalNumber 2 3 (complete 2 (Fin 2)) 2 = 3 := by
  have hFne : (complete 2 (Fin 2)).edges.Nonempty := by
    rw [← card_pos, card_edges_complete, Fintype.card_fin]; decide
  have hFcard : #(complete 2 (Fin 2)).edges = 1 := by
    rw [card_edges_complete, Fintype.card_fin]; decide
  refine le_antisymm ?_ ?_
  · rcases exists_isWeightedFree_uniformTotalWeight_eq (n := 3) (t := 2) hFne (by decide)
      (by decide) with ⟨w, hw, hwt⟩
    have hle := uniformTotalWeight_le_of_isWeightedFree hFne (by decide) hw
    rw [hwt, Fintype.card_fin] at hle; exact hle.trans (by decide)
  · exact (by decide : 3 ≤ 1 * Nat.choose 3 2).trans
      (mul_choose_le_weightedExtremalNumber (r := 2) (n := 3) (k := 1) (t := 2)
        hFne (by decide) (by rw [hFcard]; decide))

end Witnesses

end TauCeti.UniformHypergraph
