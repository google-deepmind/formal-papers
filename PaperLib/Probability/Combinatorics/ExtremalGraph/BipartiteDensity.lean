module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Ramsey
import PaperLib.Probability.Combinatorics.ExtremalGraph.MaxCut
import PaperLib.Probability.Combinatorics.SchwartzJanson
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Bipartite Density, Cut Concentration in `G(V, p)`, and Erdős's Triangle-Free Max-Cut Theorem

This module formalizes bipartite density `SimpleGraph.bipartiteDensity`, binomial cut and
edge-count laws with multiplicative Chernoff bounds under `G(V, p)`, triangle-deletion edge
alteration, and Erdős's 1967 theorem showing that the `1 / 2` bipartite density threshold cannot be
improved even for triangle-free graphs:

1. **Bipartite density (`SimpleGraph.bipartiteDensity`)**: the maximum fraction
   `|E_G(S, V \ S)| / |E(G)|` over vertex cuts `S ⊆ V` (guarded to `0` when `G.edgeSet = ∅`),
   together with attainment, monotonicity/iff criteria, `1 / 2 ≤ b(G)` via
   `SimpleGraph.exists_ncard_edgeSet_le_two_mul_between_compl`, `b(G) = 1` on bipartite graphs, and
   graph-isomorphism invariance.
2. **Binomial laws and Chernoff bounds in `G(V, p)`**: exact laws
   `G.edgeSet.ncard ~ Bin((card V).choose 2, p)` and
   `(G.between S Sᶜ).edgeSet.ncard ~ Bin(S.ncard * Sᶜ.ncard, p)`, lower-tail edge concentration,
   mean-majorized upper-tail Chernoff concentration for cuts, union bound over all `2 ^ |V|` cuts,
   and Markov's upper-tail bound for triangles via `SimpleGraph.labelledCopyCount`.
3. **Erdős's 1967 triangle-free max-cut theorem and benchmark witnesses**: deleting one edge per
   triangle from `G(Fin (m ^ 3), 1 / m ^ 2)` yields nonempty triangle-free graphs with
   `bipartiteDensity G ≤ 1 / 2 + ε` for every `ε > 0`, verified alongside concrete witnesses on
   `cycleGraph 5` (`b = 4 / 5`, triangle-free), `⊤ : SimpleGraph (Fin 3)` (`b = 2 / 3`, not
   triangle-free), `⊤ : SimpleGraph (Fin 2)` (`b = 1`), and `⊥ : SimpleGraph (Fin 3)` (`b = 0`).

## Main declarations

- `SimpleGraph.bipartiteDensity`, `SimpleGraph.bipartiteDensity_def`,
  `SimpleGraph.bipartiteDensity_eq_zero_of_ncard_eq_zero`, `SimpleGraph.bipartiteDensity_bot`,
  `SimpleGraph.bipartiteDensity_nonneg`, `SimpleGraph.bipartiteDensity_le_one`,
  `SimpleGraph.ncard_edgeSet_between_compl_div_le_bipartiteDensity`,
  `SimpleGraph.ncard_edgeSet_between_compl_le_bipartiteDensity_mul`,
  `SimpleGraph.exists_ncard_edgeSet_between_compl_div_eq_bipartiteDensity`,
  `SimpleGraph.bipartiteDensity_le_iff`, `SimpleGraph.le_bipartiteDensity_iff`,
  `SimpleGraph.half_le_bipartiteDensity`, `SimpleGraph.bipartiteDensity_eq_one_of_isBipartite`,
  `SimpleGraph.bipartiteDensity_congr`: bipartite density API.
- `SimpleGraph.hasLaw_ncard_edgeSet_binomialRandom`,
  `SimpleGraph.hasLaw_ncard_edgeSet_between_compl_binomialRandom`,
  `SimpleGraph.binomialRandom_real_ncard_edgeSet_le`,
  `ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial_of_le`,
  `SimpleGraph.binomialRandom_real_ncard_edgeSet_between_compl_ge`,
  `SimpleGraph.binomialRandom_real_exists_between_compl_ge`,
  `SimpleGraph.binomialRandom_real_ncard_cliqueSet_three_ge_le`: binomial cut laws and
  Chernoff / Markov concentration bounds in `G(V, p)`.
- `SimpleGraph.exists_cliqueFree_three_ncard_edgeSet_between_compl_le`,
  `SimpleGraph.exists_cliqueFree_three_bipartiteDensity_le`,
  `SimpleGraph.exists_cliqueFree_three_card_edgeFinset_between_compl_le`: Erdős's 1967 theorem.
- `SimpleGraph.cycleGraph5_cliqueFree3`, `SimpleGraph.bipartiteDensity_cycleGraph_five`,
  `SimpleGraph.bipartiteDensity_top_fin_three`,
  `SimpleGraph.exists_nontrivial_triangleFree_bipartiteDensity_witness`: non-vacuity and
  separation witnesses.

## Formalization notes

None.

## References

* Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Tamás Schwarcz, *Monotonic
  Decompositions of Submodular Set Functions*, arXiv:2406.04728 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

namespace ProbabilityTheory

/-- **Mean-majorized upper-tail multiplicative Chernoff bound for `Bin(n, p)`**: if `X` has law
`Bin(n, p)` under `P` with mean `(p : ℝ) * n ≤ m₀` (`0 < m₀`), then for every `η ≥ 0`,
`P.real {ω | (1 + η) * m₀ ≤ (X ω : ℝ)} ≤ exp (-m₀ * η ^ 2 / (2 + 2 * η / 3))`. -/
theorem measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial_of_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ}
    {n : ℕ} {p : unitInterval} {m₀ η : ℝ}
    (hX : HasLaw X Bin(n, p) P) (hm₀ : (p : ℝ) * n ≤ m₀) (hm₀_pos : 0 < m₀) (hη : 0 ≤ η) :
    P.real {ω | (1 + η) * m₀ ≤ (X ω : ℝ)} ≤
      Real.exp (-m₀ * η ^ 2 / (2 + 2 * η / 3)) := by
  set m : ℝ := (p : ℝ) * n
  have hm_nonneg : 0 ≤ m := mul_nonneg p.property.1 (Nat.cast_nonneg n)
  rcases eq_or_lt_of_le hm_nonneg with hm_zero | hm_pos
  · have hm0 : (p : ℝ) = 0 ∨ (n : ℝ) = 0 := mul_eq_zero.mp hm_zero.symm
    have hbin0 : Bin(n, p).real {0} = 1 := by
      rw [binomial_real_zero]
      rcases hm0 with hp0 | hn0
      · simp [hp0]
      · simp [Nat.cast_eq_zero.mp hn0]
    have hbin_compl : Bin(n, p).real ({0}ᶜ : Set ℕ) = 0 := by
      rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), hbin0, sub_self]
    have hsub : {k : ℕ | (1 + η) * m₀ ≤ (k : ℝ)} ⊆ ({0}ᶜ : Set ℕ) := by
      intro k hk
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hk ⊢
      rintro rfl
      simp only [Nat.cast_zero] at hk
      have hpos_thr : 0 < (1 + η) * m₀ := by positivity
      linarith
    have hmeas : P.real {ω | (1 + η) * m₀ ≤ (X ω : ℝ)} =
        Bin(n, p).real {k : ℕ | (1 + η) * m₀ ≤ (k : ℝ)} := by
      rw [← hX.map_eq, measureReal_def, measureReal_def,
        Measure.map_apply_of_aemeasurable hX.aemeasurable .of_discrete]
      rfl
    have hprob0 : P.real {ω | (1 + η) * m₀ ≤ (X ω : ℝ)} = 0 :=
      le_antisymm
        (hmeas.symm ▸ (measureReal_mono hsub (measure_ne_top _ _)).trans_eq hbin_compl)
        measureReal_nonneg
    rw [hprob0]
    exact (Real.exp_pos _).le
  · set δ : ℝ := ((1 + η) * m₀ - m) / m
    have hδ_ge : η ≤ δ := by
      rw [le_div_iff₀ hm_pos]
      nlinarith
    have hδ_nonneg : 0 ≤ δ := hη.trans hδ_ge
    have hthr : (1 + δ) * m = (1 + η) * m₀ := by
      dsimp only [δ]
      field_simp [hm_pos.ne']
      ring
    have hcher := measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial hX hδ_nonneg
    change P.real {ω | (1 + δ) * m ≤ (X ω : ℝ)} ≤
      Real.exp (-m * δ ^ 2 / (2 + 2 * δ / 3)) at hcher
    rw [hthr] at hcher
    refine hcher.trans (Real.exp_le_exp.mpr ?_)
    have hΔ : m * δ = (1 + η) * m₀ - m := mul_div_cancel₀ _ hm_pos.ne'
    have hΔ_ge : η * m₀ ≤ m * δ := by nlinarith
    have hnum : m₀ ^ 2 * η ^ 2 ≤ (m * δ) ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) hΔ_ge
      linarith
    have hden_pos1 : 0 < 2 * m + 2 * (m * δ) / 3 := by positivity
    have hden_le : 2 * m + 2 * (m * δ) / 3 ≤ m₀ * (2 + 2 * η / 3) := by nlinarith
    have hlhs : m₀ * η ^ 2 / (2 + 2 * η / 3) = (m₀ ^ 2 * η ^ 2) / (m₀ * (2 + 2 * η / 3)) := by
      field_simp [hm₀_pos.ne']
    have hrhs : m * δ ^ 2 / (2 + 2 * δ / 3) = (m * δ) ^ 2 / (2 * m + 2 * (m * δ) / 3) := by
      have hden : (2 + 2 * δ / 3 : ℝ) ≠ 0 := by positivity
      have hden' : (2 * m + 2 * (m * δ) / 3 : ℝ) ≠ 0 := by positivity
      field_simp [hden, hden', hm_pos.ne']
    have hrate : m₀ * η ^ 2 / (2 + 2 * η / 3) ≤ m * δ ^ 2 / (2 + 2 * δ / 3) := by
      rw [hlhs, hrhs]
      exact div_le_div₀ (by positivity) hnum hden_pos1 hden_le
    have hneg1 : -m * δ ^ 2 / (2 + 2 * δ / 3) = -(m * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
    have hneg2 : -m₀ * η ^ 2 / (2 + 2 * η / 3) = -(m₀ * η ^ 2 / (2 + 2 * η / 3)) := by ring
    rw [hneg1, hneg2]
    linarith

end ProbabilityTheory

namespace SimpleGraph

/-! ### 1. Bipartite Density -/

section BipartiteDensity

private lemma ncard_edgeSet_between_compl_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Set V) : (G.between S Sᶜ).edgeSet.ncard ≤ G.edgeSet.ncard :=
  Set.ncard_le_ncard (edgeSet_mono G.between_le) (Set.toFinite _)

private lemma cutRatioSet_finite {V : Type*} [Finite V] (G : SimpleGraph V) :
    {r : ℝ | ∃ S : Set V,
      r = ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ)}.Finite := by
  have h : {r : ℝ | ∃ S : Set V,
      r = ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ)} =
      (fun S : Set V ↦ ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ)) ''
        (Set.univ : Set (Set V)) := by
    ext r; simp [eq_comm]
  rw [h]
  exact Set.finite_univ.image _

private lemma cutRatioSet_nonempty {V : Type*} (G : SimpleGraph V) :
    {r : ℝ | ∃ S : Set V,
      r = ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ)}.Nonempty :=
  ⟨_, ∅, rfl⟩

/-- The *bipartite density* `b(G)` of a simple graph `G`, defined as the supremum of
`|E_G(S, V \ S)| / |E(G)|` over `S ⊆ V`, and guarded to `0` when `G.edgeSet.ncard = 0`
(i.e. when `G.edgeSet` is empty or infinite). -/
noncomputable def bipartiteDensity {V : Type*} (G : SimpleGraph V) : ℝ :=
  if G.edgeSet.ncard = 0 then 0
  else sSup {r : ℝ | ∃ S : Set V,
    r = ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ)}

/-- Definitional unfolding of `SimpleGraph.bipartiteDensity`. -/
theorem bipartiteDensity_def {V : Type*} (G : SimpleGraph V) :
    G.bipartiteDensity =
      if G.edgeSet.ncard = 0 then 0
      else sSup {r : ℝ | ∃ S : Set V,
        r = ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ)} :=
  rfl

/-- Any graph with `G.edgeSet.ncard = 0` (empty or infinite edge set) has bipartite density `0`. -/
theorem bipartiteDensity_eq_zero_of_ncard_eq_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.edgeSet.ncard = 0) : G.bipartiteDensity = 0 := by
  simp [bipartiteDensity_def, hG]

/-- The edgeless graph `⊥` has bipartite density `0`. -/
@[simp, grind =]
theorem bipartiteDensity_bot {V : Type*} :
    (⊥ : SimpleGraph V).bipartiteDensity = 0 :=
  bipartiteDensity_eq_zero_of_ncard_eq_zero (by simp)

/-- The bipartite density of any finite simple graph is nonnegative. -/
theorem bipartiteDensity_nonneg {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 ≤ G.bipartiteDensity := by
  rw [bipartiteDensity_def]
  split_ifs with h0
  · exact le_rfl
  · refine le_csSup_of_le (cutRatioSet_finite G).bddAbove ⟨∅, rfl⟩ ?_
    positivity

/-- The bipartite density of any finite simple graph is at most `1`. -/
theorem bipartiteDensity_le_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.bipartiteDensity ≤ 1 := by
  rw [bipartiteDensity_def]
  split_ifs with h0
  · norm_num
  · refine csSup_le (cutRatioSet_nonempty G) ?_
    rintro r ⟨S, rfl⟩
    have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr (by exact_mod_cast G.ncard_edgeSet_between_compl_le S)

/-- Every cut ratio `|E_G(S, V \ S)| / |E(G)|` is at most `G.bipartiteDensity`. -/
theorem ncard_edgeSet_between_compl_div_le_bipartiteDensity {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ) ≤ G.bipartiteDensity := by
  rw [bipartiteDensity_def]
  split_ifs with h0
  · simp [h0]
  · exact le_csSup (cutRatioSet_finite G).bddAbove ⟨S, rfl⟩

/-- Every cut size `|E_G(S, V \ S)|` is at most `G.bipartiteDensity * |E(G)|`. -/
theorem ncard_edgeSet_between_compl_le_bipartiteDensity_mul {V : Type*} [Finite V]
    (G : SimpleGraph V) (S : Set V) :
    ((G.between S Sᶜ).edgeSet.ncard : ℝ) ≤ G.bipartiteDensity * (G.edgeSet.ncard : ℝ) := by
  by_cases h0 : G.edgeSet.ncard = 0
  · have hcut0 : (G.between S Sᶜ).edgeSet.ncard = 0 :=
      Nat.le_zero.mp (h0 ▸ G.ncard_edgeSet_between_compl_le S)
    simp [h0, hcut0]
  · have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_iff₀ hpos).mp (G.ncard_edgeSet_between_compl_div_le_bipartiteDensity S)

/-- Every nonempty finite simple graph attains its bipartite density at some vertex subset `S`. -/
theorem exists_ncard_edgeSet_between_compl_div_eq_bipartiteDensity {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : 0 < G.edgeSet.ncard) :
    ∃ S : Set V,
      ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ) = G.bipartiteDensity := by
  rw [bipartiteDensity_def, ite_eq_right]
  · have hmem :
        sSup {r : ℝ | ∃ S : Set V,
          r = ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ)} ∈
          {r : ℝ | ∃ S : Set V,
            r = ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ)} :=
      (cutRatioSet_nonempty G).csSup_mem (cutRatioSet_finite G)
    rcases hmem with ⟨S, hS⟩
    exact ⟨S, hS.symm⟩
  · intro h0
    exact False.elim (hG.ne' h0)

/-- Upper-bound equivalence for `bipartiteDensity` on graphs with at least one edge. -/
theorem bipartiteDensity_le_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : 0 < G.edgeSet.ncard) {c : ℝ} :
    G.bipartiteDensity ≤ c ↔
      ∀ S : Set V, ((G.between S Sᶜ).edgeSet.ncard : ℝ) ≤ c * (G.edgeSet.ncard : ℝ) := by
  have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr hG
  refine ⟨fun h S ↦ (G.ncard_edgeSet_between_compl_le_bipartiteDensity_mul S).trans
    (mul_le_mul_of_nonneg_right h hpos.le), fun h ↦ ?_⟩
  obtain ⟨S, hS⟩ := G.exists_ncard_edgeSet_between_compl_div_eq_bipartiteDensity hG
  rw [← hS, div_le_iff₀ hpos]
  exact h S

/-- Lower-bound equivalence for `bipartiteDensity` on graphs with at least one edge. -/
theorem le_bipartiteDensity_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : 0 < G.edgeSet.ncard) {c : ℝ} :
    c ≤ G.bipartiteDensity ↔
      ∃ S : Set V, c * (G.edgeSet.ncard : ℝ) ≤ ((G.between S Sᶜ).edgeSet.ncard : ℝ) := by
  have hpos : (0 : ℝ) < (G.edgeSet.ncard : ℝ) := Nat.cast_pos.mpr hG
  refine ⟨fun h ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · obtain ⟨S, hS⟩ := G.exists_ncard_edgeSet_between_compl_div_eq_bipartiteDensity hG
    exact ⟨S, (le_div_iff₀ hpos).mp (hS.symm ▸ h)⟩
  · exact ((le_div_iff₀ hpos).mpr hS).trans
      (G.ncard_edgeSet_between_compl_div_le_bipartiteDensity S)

/-- **Erdős's `1 / 2` lower bound on bipartite density**: every finite simple graph with at least
one edge satisfies `1 / 2 ≤ G.bipartiteDensity`. -/
theorem half_le_bipartiteDensity {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : 0 < G.edgeSet.ncard) : 1 / 2 ≤ G.bipartiteDensity := by
  rw [G.le_bipartiteDensity_iff hG]
  obtain ⟨S, hS⟩ := G.exists_ncard_edgeSet_le_two_mul_between_compl
  refine ⟨S, ?_⟩
  have hS' : (G.edgeSet.ncard : ℝ) ≤ 2 * ((G.between S Sᶜ).edgeSet.ncard : ℝ) := by
    exact_mod_cast hS
  linarith

/-- Every bipartite finite simple graph with at least one edge has bipartite density `1`. -/
theorem bipartiteDensity_eq_one_of_isBipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : 0 < G.edgeSet.ncard) (hbip : G.IsBipartite) : G.bipartiteDensity = 1 := by
  refine le_antisymm G.bipartiteDensity_le_one ((G.le_bipartiteDensity_iff hG).mpr ?_)
  obtain ⟨c⟩ := hbip
  refine ⟨{v : V | c v = 0}, ?_⟩
  have heq : G.between {v : V | c v = 0} {v : V | c v = 0}ᶜ = G := by
    refine le_antisymm G.between_le fun u v huv ↦ ?_
    have hne : c u ≠ c v := c.valid huv
    have hbin : ∀ w : V, c w = 0 ∨ c w = 1 := fun w ↦ by
      match c w with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
    rcases hbin u with hu | hu <;> rcases hbin v with hv | hv
    · exact False.elim (hne (hu.trans hv.symm))
    · exact (between_adj ..).mpr ⟨huv, Or.inl ⟨hu, fun h ↦ by simp [hv] at h⟩⟩
    · exact (between_adj ..).mpr ⟨huv, Or.inr ⟨fun h ↦ by simp [hu] at h, hv⟩⟩
    · exact False.elim (hne (hu.trans hv.symm))
  rw [heq, one_mul]

/-- Graph isomorphisms preserve `SimpleGraph.bipartiteDensity`. -/
theorem bipartiteDensity_congr {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.bipartiteDensity = H.bipartiteDensity := by
  have he : G.edgeSet.ncard = H.edgeSet.ncard := by
    have himg : (Sym2.map e) '' G.edgeSet = H.edgeSet := by
      ext x
      induction x using Sym2.ind with | _ a b =>
      simp only [Set.mem_image, mem_edgeSet]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hab ↦ ⟨s(e.symm a, e.symm b), ?_, by simp⟩⟩
      · induction y using Sym2.ind with | _ u v =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hyx
        rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e.map_rel_iff.mpr hy
        · exact e.map_rel_iff.mpr hy.symm
      · exact e.symm.map_rel_iff.mpr hab
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]
  have hbet (S : Set V) :
      (G.between S Sᶜ).edgeSet.ncard = (H.between (e '' S) (e '' S)ᶜ).edgeSet.ncard := by
    let e' : G.between S Sᶜ ≃g H.between (e '' S) (e '' S)ᶜ :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          change H.Adj (e a) (e b) ∧
              ((e a ∈ e '' S ∧ e b ∈ (e '' S)ᶜ) ∨ (e a ∈ (e '' S)ᶜ ∧ e b ∈ e '' S)) ↔
            G.Adj a b ∧ ((a ∈ S ∧ b ∈ Sᶜ) ∨ (a ∈ Sᶜ ∧ b ∈ S))
          simp only [Set.mem_compl_iff, e.injective.mem_set_image, e.map_rel_iff] }
    have himg : (Sym2.map e') '' (G.between S Sᶜ).edgeSet =
        (H.between (e '' S) (e '' S)ᶜ).edgeSet := by
      ext x
      induction x using Sym2.ind with | _ a b =>
      simp only [Set.mem_image, mem_edgeSet]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hab ↦ ⟨s(e'.symm a, e'.symm b), ?_, by simp⟩⟩
      · induction y using Sym2.ind with | _ u v =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hyx
        rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e'.map_rel_iff.mpr hy
        · exact e'.map_rel_iff.mpr hy.symm
      · exact e'.symm.map_rel_iff.mpr hab
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e'.injective)]
  have hset :
      {r : ℝ | ∃ S : Set V,
        r = ((G.between S Sᶜ).edgeSet.ncard : ℝ) / (G.edgeSet.ncard : ℝ)} =
      {r : ℝ | ∃ T : Set W,
        r = ((H.between T Tᶜ).edgeSet.ncard : ℝ) / (H.edgeSet.ncard : ℝ)} := by
    ext r
    refine ⟨fun ⟨S, hS⟩ ↦ ⟨e '' S, by rw [hS, he, hbet S]⟩, fun ⟨T, hT⟩ ↦ ⟨e.symm '' T, ?_⟩⟩
    have himg : e '' (e.symm '' T) = T := by
      ext y; simp [e.apply_symm_apply]
    rw [hT, he, hbet (e.symm '' T), himg]
  rw [bipartiteDensity_def, bipartiteDensity_def, hset, he]

end BipartiteDensity

/-! ### 2. Binomial Laws, Chernoff Cut Tails, and Triangle Markov Bound in `G(V, p)` -/

section BinomialLawsAndChernoff

private lemma hasLaw_ncard_edgeSet_inter_binomialRandom {V : Type*} [Finite V]
    (p : unitInterval) {T : Finset (Sym2 V)} (hT : ∀ e ∈ T, ¬ e.IsDiag) :
    HasLaw (fun G : SimpleGraph V ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard)
      Bin(#T, p) G(V, p) := by
  have _ : Countable V := Finite.to_countable
  have hTu : (T : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := fun e he hdiag ↦
    hT e he (Sym2.mem_diagSet.mp hdiag)
  have hber : HasLaw (fun S : Set (Sym2 V) ↦ (S ∩ (T : Set (Sym2 V))).ncard)
      Bin(#T, p) setBer(Sym2.diagSetᶜ, p) :=
    hasLaw_ncard_inter_setBernoulli p hTu
  let f : SimpleGraph V → ℕ := fun G ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard
  have hf_meas : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet
  have hcomp : f ∘ fromEdgeSet = fun S : Set (Sym2 V) ↦ (S ∩ (T : Set (Sym2 V))).ncard := by
    ext S
    change ((fromEdgeSet S).edgeSet ∩ (T : Set (Sym2 V))).ncard = (S ∩ (T : Set (Sym2 V))).ncard
    congr 1
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_inter_iff, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun ⟨⟨hS, _⟩, heT⟩ ↦ ⟨hS, heT⟩, fun ⟨hS, heT⟩ ↦ ⟨⟨hS, fun huv ↦ ?_⟩, heT⟩⟩
    exact hT _ heT (by simpa [Sym2.mk_isDiag_iff] using huv)
  refine ⟨hf_meas.aemeasurable, ?_⟩
  rw [binomialRandom_eq_map V p, Measure.map_map hf_meas measurable_fromEdgeSet, hcomp]
  exact hber.map_eq

/-- Under `G(V, p)` on a finite vertex type `V`, the total edge count `G.edgeSet.ncard` follows
`Bin((Fintype.card V).choose 2, p)`. -/
theorem hasLaw_ncard_edgeSet_binomialRandom {V : Type*} [Fintype V] (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
      Bin((Fintype.card V).choose 2, p) G(V, p) := by
  classical
  let T : Finset (Sym2 V) := Finset.univ.filter (¬ ·.IsDiag)
  have hT_card : #T = (Fintype.card V).choose 2 := by
    rw [← Fintype.card_of_subtype T (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp [T]),
      Sym2.card_subtype_not_diag]
  have hT_diag : ∀ e ∈ T, ¬ e.IsDiag := fun e he ↦ (Finset.mem_filter.mp he).2
  have heq : (fun G : SimpleGraph V ↦ G.edgeSet.ncard) =
      fun G ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard := by
    ext G
    congr 1
    ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      T]
    exact ⟨fun he ↦ ⟨he, G.not_isDiag_of_mem_edgeSet he⟩, (·.1)⟩
  rw [heq, ← hT_card]
  exact hasLaw_ncard_edgeSet_inter_binomialRandom p hT_diag

/-- Under `G(V, p)` on a finite vertex type `V`, for any fixed vertex subset `S : Set V`, the cut
edge count `(G.between S Sᶜ).edgeSet.ncard` follows `Bin(S.ncard * Sᶜ.ncard, p)`. -/
theorem hasLaw_ncard_edgeSet_between_compl_binomialRandom {V : Type*} [Finite V]
    (p : unitInterval) (S : Set V) :
    HasLaw (fun G : SimpleGraph V ↦ (G.between S Sᶜ).edgeSet.ncard)
      Bin(S.ncard * Sᶜ.ncard, p) G(V, p) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let T : Finset (Sym2 V) := ((⊤ : SimpleGraph V).between S Sᶜ).edgeFinset
  have hT_diag : ∀ e ∈ T, ¬ e.IsDiag := fun e he ↦
    ((⊤ : SimpleGraph V).between S Sᶜ).not_isDiag_of_mem_edgeSet
      (mem_edgeFinset.mp he)
  let S₀ : Finset V := (Set.toFinite S).toFinset
  let S₁ : Finset V := S₀ᶜ
  have hS₀_coe : (S₀ : Set V) = S := Set.Finite.coe_toFinset _
  have hS₁_coe : (S₁ : Set V) = Sᶜ := by rw [Finset.coe_compl, hS₀_coe]
  have hS₀_card : S.ncard = #S₀ := by rw [← hS₀_coe, Set.ncard_coe_finset]
  have hS₁_card : Sᶜ.ncard = #S₁ := by rw [← hS₁_coe, Set.ncard_coe_finset]
  have hT_card : #T = S.ncard * Sᶜ.ncard := by
    rw [hS₀_card, hS₁_card, ← Finset.card_product]
    symm
    refine Finset.card_bij (fun x _ ↦ s(x.1, x.2)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product] at hx
      have hx1 : x.1 ∈ S := hS₀_coe ▸ hx.1
      have hx2 : x.2 ∈ Sᶜ := hS₁_coe ▸ hx.2
      have hne : x.1 ≠ x.2 := fun h ↦ hx2 (h ▸ hx1)
      simpa [T, mem_edgeFinset, mem_edgeSet, between_adj, top_adj] using
        ⟨hne, Or.inl ⟨hx1, hx2⟩⟩
    · intro x hx y hy hxy
      rw [Finset.mem_product] at hx hy
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hx1 : x.1 ∈ S₀ := hx.1
        have hy2 : y.2 ∈ S₀ᶜ := hy.2
        exact (Finset.mem_compl.mp hy2) (h1 ▸ hx1)
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      simp only [T, mem_edgeFinset, mem_edgeSet, between_adj, top_adj, Set.mem_compl_iff] at he
      rcases he with ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · refine ⟨(u, v), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
        · exact (Set.Finite.mem_toFinset _).mpr hu
        · exact Finset.mem_compl.mpr ((Set.Finite.mem_toFinset _).not.mpr hv)
      · refine ⟨(v, u), Finset.mem_product.mpr ⟨?_, ?_⟩, Sym2.eq_swap⟩
        · exact (Set.Finite.mem_toFinset _).mpr hv
        · exact Finset.mem_compl.mpr ((Set.Finite.mem_toFinset _).not.mpr hu)
  have heq : (fun G : SimpleGraph V ↦ (G.between S Sᶜ).edgeSet.ncard) =
      fun G ↦ (G.edgeSet ∩ (T : Set (Sym2 V))).ncard := by
    ext G
    congr 1
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [T, Set.mem_inter_iff, Finset.mem_coe, mem_edgeFinset, mem_edgeSet, between_adj,
      top_adj]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ⟨G.ne_of_adj h1, h2⟩⟩, fun ⟨h1, ⟨_, h2⟩⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq, ← hT_card]
  exact hasLaw_ncard_edgeSet_inter_binomialRandom p hT_diag

/-- **Lower-tail Chernoff bound for edge count in `G(V, p)`**: for every `δ ≥ 0`,
`(G(V, p)).real {G | G.edgeSet.ncard ≤ (1 - δ) * p * choose |V| 2} ≤`
`exp (-p * choose |V| 2 * δ ^ 2 / 2)`. -/
theorem binomialRandom_real_ncard_edgeSet_le {V : Type*} [Fintype V] (p : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (G(V, p)).real
        {G : SimpleGraph V |
          (G.edgeSet.ncard : ℝ) ≤ (1 - δ) * ((p : ℝ) * ((Fintype.card V).choose 2 : ℝ))} ≤
      Real.exp (-((p : ℝ) * ((Fintype.card V).choose 2 : ℝ)) * δ ^ 2 / 2) :=
  measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial (hasLaw_ncard_edgeSet_binomialRandom p) hδ

private lemma four_mul_ncard_mul_compl_le_sq {V : Type*} [Fintype V] (S : Set V) :
    4 * (S.ncard * Sᶜ.ncard) ≤ (Fintype.card V) ^ 2 := by
  have hsum : S.ncard + Sᶜ.ncard = Fintype.card V := by
    rw [Set.ncard_add_ncard_compl S (Set.toFinite _), Nat.card_eq_fintype_card]
  have hsq : (S.ncard : ℤ) ^ 2 + (Sᶜ.ncard : ℤ) ^ 2 ≥ 2 * (S.ncard : ℤ) * (Sᶜ.ncard : ℤ) := by
    have : ((S.ncard : ℤ) - (Sᶜ.ncard : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
    linarith
  zify
  rw [← hsum]
  push_cast
  linarith

/-- **Upper-tail Chernoff bound for a fixed cut in `G(V, p)`**: for any `S : Set V`, `m₀ > 0`
majorizing `(p : ℝ) * (|V| ^ 2 / 4)`, and `η ≥ 0`,
`(G(V, p)).real {G | (1 + η) * m₀ ≤ |(G.between S Sᶜ).edgeSet|} ≤`
`exp (-m₀ * η ^ 2 / (2 + 2 * η / 3))`. -/
theorem binomialRandom_real_ncard_edgeSet_between_compl_ge {V : Type*} [Fintype V]
    (p : unitInterval) (S : Set V) {m₀ η : ℝ}
    (hm₀ : (p : ℝ) * ((Fintype.card V : ℝ) ^ 2 / 4) ≤ m₀) (hm₀_pos : 0 < m₀) (hη : 0 ≤ η) :
    (G(V, p)).real
        {G : SimpleGraph V | (1 + η) * m₀ ≤ ((G.between S Sᶜ).edgeSet.ncard : ℝ)} ≤
      Real.exp (-m₀ * η ^ 2 / (2 + 2 * η / 3)) := by
  have hle_prod : ((S.ncard * Sᶜ.ncard : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 4 := by
    have h4 : (4 : ℝ) * ((S.ncard * Sᶜ.ncard : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast four_mul_ncard_mul_compl_le_sq S
    linarith
  have hm_le : (p : ℝ) * ((S.ncard * Sᶜ.ncard : ℕ) : ℝ) ≤ m₀ :=
    (mul_le_mul_of_nonneg_left hle_prod p.property.1).trans hm₀
  exact measureReal_ge_one_add_mul_le_exp_of_hasLaw_binomial_of_le
    (hasLaw_ncard_edgeSet_between_compl_binomialRandom p S) hm_le hm₀_pos hη

/-- **Union bound over all `2 ^ |V|` cuts in `G(V, p)`**: for any `m₀ > 0` majorizing
`(p : ℝ) * (|V| ^ 2 / 4)` and `η ≥ 0`, the probability that some cut exceeds `(1 + η) * m₀` is at
most `2 ^ |V| * exp (-m₀ * η ^ 2 / (2 + 2 * η / 3))`. -/
theorem binomialRandom_real_exists_between_compl_ge {V : Type*} [Fintype V]
    (p : unitInterval) {m₀ η : ℝ}
    (hm₀ : (p : ℝ) * ((Fintype.card V : ℝ) ^ 2 / 4) ≤ m₀) (hm₀_pos : 0 < m₀) (hη : 0 ≤ η) :
    (G(V, p)).real
        {G : SimpleGraph V | ∃ S : Set V, (1 + η) * m₀ ≤ ((G.between S Sᶜ).edgeSet.ncard : ℝ)} ≤
      (2 : ℝ) ^ Fintype.card V * Real.exp (-m₀ * η ^ 2 / (2 + 2 * η / 3)) := by
  classical
  let E : Set V → Set (SimpleGraph V) := fun S ↦
    {G : SimpleGraph V | (1 + η) * m₀ ≤ ((G.between S Sᶜ).edgeSet.ncard : ℝ)}
  have hsub :
      {G : SimpleGraph V | ∃ S : Set V, (1 + η) * m₀ ≤ ((G.between S Sᶜ).edgeSet.ncard : ℝ)} =
        ⋃ S ∈ (Finset.univ : Finset (Set V)), E S := by
    ext G; simp [E]
  rw [hsub]
  calc
    (G(V, p)).real (⋃ S ∈ (Finset.univ : Finset (Set V)), E S)
      ≤ ∑ S ∈ (Finset.univ : Finset (Set V)), (G(V, p)).real (E S) :=
        measureReal_biUnion_finset_le Finset.univ E
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Set V)), Real.exp (-m₀ * η ^ 2 / (2 + 2 * η / 3)) :=
        Finset.sum_le_sum fun S _ ↦
          binomialRandom_real_ncard_edgeSet_between_compl_ge p S hm₀ hm₀_pos hη
    _ = (2 : ℝ) ^ Fintype.card V * Real.exp (-m₀ * η ^ 2 / (2 + 2 * η / 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_set, nsmul_eq_mul]
        norm_cast

/-- **Markov upper bound for triangles in `G(V, p)`**: for any `M > 0`,
`(G(V, p)).real {G | M ≤ (G.cliqueSet 3).ncard} ≤ ((|V| * p) ^ 3) / (6 * M)`. -/
theorem binomialRandom_real_ncard_cliqueSet_three_ge_le {V : Type*} [Fintype V]
    (p : unitInterval) {M : ℝ} (hM : 0 < M) :
    (G(V, p)).real {G : SimpleGraph V | M ≤ ((G.cliqueSet 3).ncard : ℝ)} ≤
      ((Fintype.card V : ℝ) * (p : ℝ)) ^ 3 / (6 * M) := by
  classical
  have htop_card : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
    decide
  have hncard_eq (G : SimpleGraph V) : (G.cliqueSet 3).ncard = #(G.cliqueFinset 3) := by
    rw [← coe_cliqueFinset, Set.ncard_coe_finset]
  have hcopy (G : SimpleGraph V) :
      (G.labelledCopyCount (⊤ : SimpleGraph (Fin 3)) : ℝ) = 6 * ((G.cliqueSet 3).ncard : ℝ) := by
    have hnat : G.labelledCopyCount (⊤ : SimpleGraph (Fin 3)) = 6 * (G.cliqueSet 3).ncard := by
      rw [hncard_eq]
      have htop := labelledCopyCount_top (V := Fin 3) G
      simpa [Nat.factorial] using htop
    exact_mod_cast hnat
  have hint_copy :
      ∫ G : SimpleGraph V, ((G.cliqueSet 3).ncard : ℝ) ∂G(V, p) =
        ((Fintype.card V).descFactorial 3 : ℝ) * (p : ℝ) ^ 3 / 6 := by
    have h6 : 6 * ∫ G : SimpleGraph V, ((G.cliqueSet 3).ncard : ℝ) ∂G(V, p) =
        ((Fintype.card V).descFactorial 3 : ℝ) * (p : ℝ) ^ 3 := by
      rw [← integral_const_mul]
      simp_rw [← hcopy]
      rw [integral_labelledCopyCount_binomialRandom p (⊤ : SimpleGraph (Fin 3)),
        Fintype.card_fin, htop_card]
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all G(V, p) fun G ↦ (Nat.cast_nonneg (G.cliqueSet 3).ncard :
      (0 : ℝ) ≤ ((G.cliqueSet 3).ncard : ℝ)))
    (Integrable.of_finite) M
  have hdesc : ((Fintype.card V).descFactorial 3 : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) 3
  have hmean_le : ∫ G : SimpleGraph V, ((G.cliqueSet 3).ncard : ℝ) ∂G(V, p) ≤
      ((Fintype.card V : ℝ) * (p : ℝ)) ^ 3 / 6 := by
    rw [hint_copy, mul_pow]
    have hp3 : 0 ≤ (p : ℝ) ^ 3 := pow_nonneg p.property.1 3
    have hmul : ((Fintype.card V).descFactorial 3 : ℝ) * (p : ℝ) ^ 3 ≤
        (Fintype.card V : ℝ) ^ 3 * (p : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hdesc hp3
    linarith
  have hM_le : M * (G(V, p)).real {G : SimpleGraph V | M ≤ ((G.cliqueSet 3).ncard : ℝ)} ≤
      ((Fintype.card V : ℝ) * (p : ℝ)) ^ 3 / 6 := hmarkov.trans hmean_le
  rw [le_div_iff₀ (by positivity)]
  linarith

end BinomialLawsAndChernoff

/-! ### 3. Triangle-Deletion Alteration and Erdős's 1967 Theorem -/

section TriangleAlterationAndErdosMaxCut

private lemma exists_edge_in_isNClique_three {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] {t : Finset V} (ht : t ∈ G₀.cliqueFinset 3) :
    ∃ e ∈ G₀.edgeFinset, ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ e = s(u, v) := by
  rw [mem_cliqueFinset_iff, isNClique_iff] at ht
  obtain ⟨a, b, c, hab, -, -, htabc⟩ := Finset.card_eq_three.mp ht.2
  have ha : a ∈ t := htabc ▸ by simp
  have hb : b ∈ t := htabc ▸ by simp
  have hadj : G₀.Adj a b := ht.1 ha hb hab
  exact ⟨s(a, b), mem_edgeFinset.mpr hadj, a, ha, b, hb, hab, rfl⟩

private noncomputable def triangleDeletedEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] : Finset (Sym2 V) :=
  (G₀.cliqueFinset 3).attach.image fun t ↦
    (exists_edge_in_isNClique_three G₀ t.property).choose

private lemma triangleDeletedEdges_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] {t : Finset V} (ht : t ∈ G₀.cliqueFinset 3) :
    ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ s(u, v) ∈ triangleDeletedEdges G₀ := by
  have hspec := (exists_edge_in_isNClique_three G₀ ht).choose_spec
  obtain ⟨_, u, hu, v, hv, huv, heq⟩ := hspec
  refine ⟨u, hu, v, hv, huv, ?_⟩
  rw [← heq]
  exact Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩

private lemma card_triangleDeletedEdges_le {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] :
    #(triangleDeletedEdges G₀) ≤ #(G₀.cliqueFinset 3) := by
  simpa [triangleDeletedEdges] using
    (Finset.card_image_le (s := (G₀.cliqueFinset 3).attach)
      (f := fun t ↦ (exists_edge_in_isNClique_three G₀ t.property).choose))

private lemma cliqueFree_three_deleteEdges_triangleDeletedEdges {V : Type*} [Fintype V]
    [DecidableEq V] (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] :
    (G₀.deleteEdges (triangleDeletedEdges G₀ : Set (Sym2 V))).CliqueFree 3 := by
  intro t ht
  have ht₀ : t ∈ G₀.cliqueFinset 3 :=
    (mem_cliqueFinset_iff ..).mpr (ht.mono (G₀.deleteEdges_le _))
  obtain ⟨u, hu, v, hv, huv, hdel⟩ := triangleDeletedEdges_spec G₀ ht₀
  have hadj : (G₀.deleteEdges (triangleDeletedEdges G₀ : Set (Sym2 V))).Adj u v :=
    ht.isClique hu hv huv
  exact ((deleteEdges_adj ..).mp hadj).2 (Finset.mem_coe.mpr hdel)

private lemma ncard_edgeSet_le_add_deleteEdges_triangleDeletedEdges {V : Type*} [Fintype V]
    [DecidableEq V] (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] :
    G₀.edgeSet.ncard ≤
      (G₀.deleteEdges (triangleDeletedEdges G₀ : Set (Sym2 V))).edgeSet.ncard +
        (G₀.cliqueSet 3).ncard := by
  set S : Set (Sym2 V) := (triangleDeletedEdges G₀ : Set (Sym2 V))
  have hsub : G₀.edgeSet ⊆ (G₀.deleteEdges S).edgeSet ∪ S := by
    intro e he
    by_cases heS : e ∈ S
    · exact Or.inr heS
    · refine Or.inl ?_
      rw [edgeSet_deleteEdges]
      exact ⟨he, heS⟩
  have hle1 : G₀.edgeSet.ncard ≤ ((G₀.deleteEdges S).edgeSet ∪ S).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hle2 : ((G₀.deleteEdges S).edgeSet ∪ S).ncard ≤ (G₀.deleteEdges S).edgeSet.ncard + S.ncard :=
    Set.ncard_union_le _ _
  have hle3 : S.ncard ≤ (G₀.cliqueSet 3).ncard := by
    rw [Set.ncard_coe_finset, ← coe_cliqueFinset, Set.ncard_coe_finset]
    exact card_triangleDeletedEdges_le G₀
  omega

private lemma exp_neg_two_lt_third : Real.exp (-2 : ℝ) < 1 / 3 := by
  have hexp : (3 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hsum
    norm_num at hsum
    linarith
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hsum
  norm_num at hsum
  linarith

private lemma exists_cliqueFree_three_alteration {V : Type*} [Finite V] (G₀ : SimpleGraph V) :
    ∃ G : SimpleGraph V, G ≤ G₀ ∧ G.CliqueFree 3 ∧
      G₀.edgeSet.ncard ≤ G.edgeSet.ncard + (G₀.cliqueSet 3).ncard := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨G₀.deleteEdges (triangleDeletedEdges G₀ : Set (Sym2 V)), G₀.deleteEdges_le _,
    cliqueFree_three_deleteEdges_triangleDeletedEdges G₀,
    ncard_edgeSet_le_add_deleteEdges_triangleDeletedEdges G₀⟩

private lemma real_four_le_props {x : ℝ} (hx : 4 ≤ x) :
    2 * x ≤ x ^ 4 ∧ 16 ≤ x ^ 2 ∧ 2 ≤ x ^ 3 ∧ x ≤ x ^ 3 := by
  have hx0 : 0 ≤ x := by linarith
  have hx2 : 16 ≤ x ^ 2 := by nlinarith
  have hx3 : x ^ 2 * 4 ≤ x ^ 3 := by
    calc x ^ 2 * 4 ≤ x ^ 2 * x := mul_le_mul_of_nonneg_left hx (sq_nonneg x)
      _ = x ^ 3 := by ring
  have hx4 : 16 * x ≤ x ^ 3 * x := by
    have h16x : 16 * x ≤ x ^ 3 := by nlinarith
    calc 16 * x ≤ x ^ 3 := h16x
      _ ≤ x ^ 3 * 4 := by linarith
      _ ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left hx (by positivity)
  have hx4' : x ^ 4 = x ^ 3 * x := by ring
  refine ⟨by linarith, hx2, by linarith, by nlinarith⟩

private lemma alteration_edges_lower_bound {m η μE e₀ t₀ e : ℝ}
    (hmη : 3 ≤ η * m) (hm_nonneg : 0 ≤ m) (hm_le_m3 : m ≤ m ^ 3)
    (hμE_eq : μE = (m ^ 4 - m) / 2)
    (hE₀ : (1 - η) * μE < e₀) (hT₀ : t₀ < m ^ 3) (hdel : e₀ ≤ e + t₀) :
    (1 - 2 * η) * (m ^ 4 / 2) ≤ e := by
  have h1 : (1 - η) * ((m ^ 4 - m) / 2) - m ^ 3 ≤ e := by
    rw [hμE_eq] at hE₀
    linarith
  have h1m : (1 - η) * m ≤ m := by nlinarith
  have h3m : 2 * m ^ 3 + (1 - η) * m ≤ 3 * m ^ 3 := by linarith
  have h3m' : 3 * m ^ 3 ≤ (η * m) * m ^ 3 :=
    mul_le_mul_of_nonneg_right hmη (pow_nonneg hm_nonneg 3)
  have hloss : 2 * m ^ 3 + (1 - η) * m ≤ η * m ^ 4 := by
    have hstep : η * m ^ 4 = (η * m) * m ^ 3 := by ring
    linarith
  linarith

private lemma erdos_cut_ratio_ineq {ε η : ℝ} (hε : 0 < ε) (hη_le14 : η ≤ 1 / 4)
    (hη_le_eps : η ≤ ε / 3) :
    (1 + η) / 2 ≤ (1 / 2 + ε) * (1 - 2 * η) := by
  have h1 : ε / 2 ≤ ε * (1 - 2 * η) := by nlinarith
  linarith

/-- **Erdős's 1967 triangle-free max-cut theorem** (cut-size form): for every `ε > 0`, there exist
a finite vertex set `Fin n` and a nonempty triangle-free simple graph `G : SimpleGraph (Fin n)` such
that every cut `(S, Sᶜ)` captures at most `(1 / 2 + ε) * G.edgeSet.ncard` edges. -/
theorem exists_cliqueFree_three_ncard_edgeSet_between_compl_le {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      0 < G.edgeSet.ncard ∧ G.CliqueFree 3 ∧
      ∀ S : Set (Fin n),
        ((G.between S Sᶜ).edgeSet.ncard : ℝ) ≤ (1 / 2 + ε) * (G.edgeSet.ncard : ℝ) := by
  classical
  set η : ℝ := min (1 / 4 : ℝ) (ε / 3)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le14 : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_eps : η ≤ ε / 3 := min_le_right _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (max 4 (max (3 / η) (24 / η ^ 2)))
  have hm4 : 4 ≤ m := by
    have : (4 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
    exact Nat.le_of_lt (by exact_mod_cast this)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨h2m_le_m4, hm2_ge16, hm3_ge2, hm_le_m3⟩ :=
    real_four_le_props (by exact_mod_cast hm4 : (4 : ℝ) ≤ m)
  have hmη : 3 ≤ η * (m : ℝ) := by
    have hlt : 3 / η < (m : ℝ) :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm
    exact ((div_lt_iff₀ hη_pos).mp hlt).le.trans_eq (by ring)
  have hmη2 : 24 ≤ (m : ℝ) * η ^ 2 := by
    have hlt : 24 / η ^ 2 < (m : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm
    exact ((div_lt_iff₀ (by positivity)).mp hlt).le.trans_eq (by ring)
  set n : ℕ := m ^ 3
  have hn_pos : 0 < n := pow_pos (by omega) 3
  have hp_nonneg : 0 ≤ (1 : ℝ) / ((m : ℝ) ^ 2) := by positivity
  have hp_le_one : (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  let p : unitInterval := ⟨1 / ((m : ℝ) ^ 2), hp_nonneg, hp_le_one⟩
  have hp_val : (p : ℝ) = 1 / ((m : ℝ) ^ 2) := rfl
  let V := Fin n
  have hV_card : Fintype.card V = m ^ 3 := Fintype.card_fin n
  set m₀ : ℝ := (m : ℝ) ^ 4 / 4
  have hm₀_pos : 0 < m₀ := by positivity
  have hm₀_eq : (p : ℝ) * ((Fintype.card V : ℝ) ^ 2 / 4) = m₀ := by
    rw [hV_card, hp_val]
    push_cast
    field_simp [hm_pos.ne']
    ring
  set μE : ℝ := (p : ℝ) * ((n.choose 2 : ℕ) : ℝ)
  have hchoose2_real : ((n.choose 2 : ℕ) : ℝ) = ((n : ℝ) ^ 2 - (n : ℝ)) / 2 := by
    have h2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have h2r : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) h2
      simpa [Nat.cast_sub hn_pos] using this
    linarith
  have hμE_eq : μE = ((m : ℝ) ^ 4 - (m : ℝ)) / 2 := by
    dsimp only [μE]
    rw [hp_val, hchoose2_real]
    have hn_real : (n : ℝ) = (m : ℝ) ^ 3 := by push_cast [n]; rfl
    rw [hn_real]
    field_simp [hm_pos.ne']
  have hμE_ge : (m : ℝ) ^ 4 / 4 ≤ μE := by
    rw [hμE_eq]
    linarith
  let B₁ : Set (SimpleGraph V) :=
    {G : SimpleGraph V | (G.edgeSet.ncard : ℝ) ≤ (1 - η) * μE}
  let B₂ : Set (SimpleGraph V) :=
    {G : SimpleGraph V | (n : ℝ) ≤ ((G.cliqueSet 3).ncard : ℝ)}
  let B₃ : Set (SimpleGraph V) :=
    {G : SimpleGraph V | ∃ S : Set V, (1 + η) * m₀ ≤ ((G.between S Sᶜ).edgeSet.ncard : ℝ)}
  have hB₁_prob : (G(V, p)).real B₁ < 1 / 3 := by
    have h1 := binomialRandom_real_ncard_edgeSet_le (V := V) p hη_pos.le
    rw [hV_card] at h1
    change (G(V, p)).real B₁ ≤ Real.exp (-μE * η ^ 2 / 2) at h1
    have hexp_arg : 2 ≤ μE * η ^ 2 / 2 := by
      have h1' : (m : ℝ) ^ 4 * η ^ 2 / 8 ≤ μE * η ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right hμE_ge (sq_nonneg η)
        linarith
      have hm4_sq : (9 : ℝ) * 16 ≤ (m : ℝ) ^ 4 * η ^ 2 := by
        have hsq : (9 : ℝ) ≤ ((m : ℝ) * η) ^ 2 := by nlinarith
        calc
          (9 : ℝ) * 16 ≤ ((m : ℝ) * η) ^ 2 * (m : ℝ) ^ 2 :=
            mul_le_mul hsq hm2_ge16 (by positivity) (by positivity)
          _ = (m : ℝ) ^ 4 * η ^ 2 := by ring
      linarith
    exact h1.trans_lt ((Real.exp_le_exp.mpr (by linarith)).trans_lt exp_neg_two_lt_third)
  have hB₂_prob : (G(V, p)).real B₂ ≤ 1 / 6 := by
    have h2 := binomialRandom_real_ncard_cliqueSet_three_ge_le (V := V) p
      (Nat.cast_pos.mpr hn_pos)
    have hbase : ((Fintype.card V : ℝ) * (p : ℝ)) ^ 3 / (6 * (n : ℝ)) = 1 / 6 := by
      rw [hV_card, hp_val]
      have hn_real : (n : ℝ) = (m : ℝ) ^ 3 := by push_cast [n]; rfl
      rw [hn_real]
      field_simp [hm_pos.ne']
    exact h2.trans_eq hbase
  have hB₃_prob : (G(V, p)).real B₃ < 1 / 3 := by
    have h3 := binomialRandom_real_exists_between_compl_ge (V := V) p hm₀_eq.le hm₀_pos hη_pos.le
    rw [hV_card] at h3
    have hden_le3 : 2 + 2 * η / 3 ≤ 3 := by linarith
    have hrate_ge : (m : ℝ) ^ 4 * η ^ 2 / 12 ≤ m₀ * η ^ 2 / (2 + 2 * η / 3) := by
      have h1 : m₀ * η ^ 2 / 3 ≤ m₀ * η ^ 2 / (2 + 2 * η / 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le3
      dsimp only [m₀] at h1 ⊢
      linarith
    have hpow2 : (2 : ℝ) ^ (m ^ 3) * Real.exp (-m₀ * η ^ 2 / (2 + 2 * η / 3)) ≤
        Real.exp (-2 : ℝ) := by
      have h2exp : (2 : ℝ) ^ (m ^ 3) = Real.exp ((m : ℝ) ^ 3 * Real.log 2) := by
        calc (2 : ℝ) ^ (m ^ 3) = (Real.exp (Real.log 2)) ^ (m ^ 3) := by
              rw [Real.exp_log (by norm_num)]
          _ = Real.exp (((m ^ 3 : ℕ) : ℝ) * Real.log 2) := (Real.exp_natCast_mul _ _).symm
          _ = Real.exp ((m : ℝ) ^ 3 * Real.log 2) := by push_cast; rfl
      rw [h2exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hstep : (m : ℝ) ^ 3 * ((m : ℝ) * η ^ 2 / 12) = (m : ℝ) ^ 4 * η ^ 2 / 12 := by ring
      have hneg : -m₀ * η ^ 2 / (2 + 2 * η / 3) = -(m₀ * η ^ 2 / (2 + 2 * η / 3)) := by ring
      have hdiff : (m : ℝ) ^ 3 * Real.log 2 + (-m₀ * η ^ 2 / (2 + 2 * η / 3)) ≤
          (m : ℝ) ^ 3 * (Real.log 2 - (m : ℝ) * η ^ 2 / 12) := by
        rw [hneg]
        linarith
      have hneg1 : Real.log 2 - (m : ℝ) * η ^ 2 / 12 ≤ -1 := by
        linarith [log_two_lt_one]
      have hprod : (m : ℝ) ^ 3 * (Real.log 2 - (m : ℝ) * η ^ 2 / 12) ≤ -2 := by nlinarith
      linarith
    exact h3.trans_lt (hpow2.trans_lt exp_neg_two_lt_third)
  have hUnion_lt : (G(V, p)).real (B₁ ∪ B₂ ∪ B₃) < 1 := by
    have h12 : (G(V, p)).real (B₁ ∪ B₂) ≤ (G(V, p)).real B₁ + (G(V, p)).real B₂ :=
      measureReal_union_le B₁ B₂
    have h123 : (G(V, p)).real (B₁ ∪ B₂ ∪ B₃) ≤ (G(V, p)).real (B₁ ∪ B₂) + (G(V, p)).real B₃ :=
      measureReal_union_le (B₁ ∪ B₂) B₃
    linarith
  have hcompl_pos : 0 < (G(V, p)).real (B₁ ∪ B₂ ∪ B₃)ᶜ := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    linarith
  have hcompl_ne : (B₁ ∪ B₂ ∪ B₃)ᶜ.Nonempty := by
    by_contra! hempty
    simp [hempty] at hcompl_pos
  obtain ⟨G₀, hG₀⟩ := hcompl_ne
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hG₀
  obtain ⟨⟨hG₀_edges, hG₀_tri⟩, hG₀_cuts⟩ := hG₀
  have hE₀ : (1 - η) * μE < (G₀.edgeSet.ncard : ℝ) := lt_of_not_ge hG₀_edges
  have hT₀ : ((G₀.cliqueSet 3).ncard : ℝ) < (n : ℝ) := lt_of_not_ge hG₀_tri
  have hC₀ : ∀ S : Set V, ((G₀.between S Sᶜ).edgeSet.ncard : ℝ) < (1 + η) * m₀ :=
    fun S ↦ lt_of_not_ge fun hS ↦ hG₀_cuts ⟨S, hS⟩
  obtain ⟨G, hG_le, hG_cf, hG_del⟩ := exists_cliqueFree_three_alteration G₀
  have hG_del_real :
      (G₀.edgeSet.ncard : ℝ) ≤ (G.edgeSet.ncard : ℝ) + ((G₀.cliqueSet 3).ncard : ℝ) := by
    exact_mod_cast hG_del
  have hT₀_m3 : ((G₀.cliqueSet 3).ncard : ℝ) < (m : ℝ) ^ 3 := by
    simpa [n] using hT₀
  have hG_edges_ge : (1 - 2 * η) * ((m : ℝ) ^ 4 / 2) ≤ (G.edgeSet.ncard : ℝ) :=
    alteration_edges_lower_bound hmη hm_pos.le hm_le_m3 hμE_eq hE₀ hT₀_m3 hG_del_real
  have hG_edges_pos_real : 0 < (G.edgeSet.ncard : ℝ) := by
    have : 0 < (1 - 2 * η) * ((m : ℝ) ^ 4 / 2) := by
      have : 0 < 1 - 2 * η := by linarith
      positivity
    exact this.trans_le hG_edges_ge
  have hG_edges_pos : 0 < G.edgeSet.ncard := Nat.cast_pos.mp hG_edges_pos_real
  refine ⟨n, G, hG_edges_pos, hG_cf, fun S ↦ ?_⟩
  have hcut_le : ((G.between S Sᶜ).edgeSet.ncard : ℝ) ≤ ((G₀.between S Sᶜ).edgeSet.ncard : ℝ) := by
    have hbet_le : G.between S Sᶜ ≤ G₀.between S Sᶜ := fun u v huv ↦ by
      rw [between_adj] at huv ⊢
      exact ⟨hG_le huv.1, huv.2⟩
    exact_mod_cast Set.ncard_le_ncard (edgeSet_mono hbet_le) (Set.toFinite _)
  have hcut_m₀ : ((G.between S Sᶜ).edgeSet.ncard : ℝ) ≤ (1 + η) * ((m : ℝ) ^ 4 / 4) :=
    hcut_le.trans (hC₀ S).le
  have hratio : (1 + η) / 2 ≤ (1 / 2 + ε) * (1 - 2 * η) :=
    erdos_cut_ratio_ineq hε hη_le14 hη_le_eps
  calc
    ((G.between S Sᶜ).edgeSet.ncard : ℝ)
      ≤ ((1 + η) / 2) * ((m : ℝ) ^ 4 / 2) := by linarith
    _ ≤ ((1 / 2 + ε) * (1 - 2 * η)) * ((m : ℝ) ^ 4 / 2) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = (1 / 2 + ε) * ((1 - 2 * η) * ((m : ℝ) ^ 4 / 2)) := by ring
    _ ≤ (1 / 2 + ε) * (G.edgeSet.ncard : ℝ) :=
        mul_le_mul_of_nonneg_left hG_edges_ge (by positivity)

/-- **Erdős's 1967 triangle-free max-cut theorem** (`bipartiteDensity` form): for every `ε > 0`,
there exist `n : ℕ` and a triangle-free graph `G : SimpleGraph (Fin n)` with `0 < G.edgeSet.ncard`
and `G.bipartiteDensity ≤ 1 / 2 + ε`. -/
theorem exists_cliqueFree_three_bipartiteDensity_le {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      0 < G.edgeSet.ncard ∧ G.CliqueFree 3 ∧ G.bipartiteDensity ≤ 1 / 2 + ε := by
  obtain ⟨n, G, hpos, hcf, hcuts⟩ := exists_cliqueFree_three_ncard_edgeSet_between_compl_le hε
  exact ⟨n, G, hpos, hcf, (G.bipartiteDensity_le_iff hpos).mpr hcuts⟩

/-- **Erdős's 1967 triangle-free max-cut theorem** (`Finset` / `edgeFinset` form): for every
`ε > 0`, there exist `n : ℕ` and a triangle-free graph `G : SimpleGraph (Fin n)` with
`0 < #G.edgeFinset` and `#(G.between S Sᶜ).edgeFinset ≤ (1 / 2 + ε) * #G.edgeFinset` for all
`S : Finset (Fin n)`. -/
theorem exists_cliqueFree_three_card_edgeFinset_between_compl_le {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      0 < #G.edgeFinset ∧ G.CliqueFree 3 ∧
      ∀ S : Finset (Fin n),
        (#(G.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset : ℝ) ≤
          (1 / 2 + ε) * (#G.edgeFinset : ℝ) := by
  classical
  obtain ⟨n, G, hpos, hcf, hcuts⟩ := exists_cliqueFree_three_ncard_edgeSet_between_compl_le hε
  have hed : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  refine ⟨n, G, inferInstance, hed ▸ hpos, hcf, fun S ↦ ?_⟩
  have hbet :
      (G.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeSet.ncard =
        #(G.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))).edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [← hbet, ← hed, Finset.coe_compl]
  exact hcuts (S : Set (Fin n))

end TriangleAlterationAndErdosMaxCut

/-! ### 4. Benchmark Witnesses and Non-Vacuity -/

section Witnesses

/-- The `5`-cycle `cycleGraph 5` is triangle-free. -/
theorem cycleGraph5_cliqueFree3 : (cycleGraph 5).CliqueFree 3 := by
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, htabc⟩ := Finset.card_eq_three.mp ht.2
  have ha : a ∈ t := htabc ▸ by simp
  have hb : b ∈ t := htabc ▸ by simp
  have hc : c ∈ t := htabc ▸ by simp
  have h3 : ∀ x y z : Fin 5,
      x ≠ y → y ≠ z → x ≠ z →
        (cycleGraph 5).Adj x y → (cycleGraph 5).Adj y z → (cycleGraph 5).Adj x z → False := by
    decide
  exact h3 a b c hab hbc hac (ht.1 ha hb hab) (ht.1 hb hc hbc) (ht.1 ha hc hac)

/-- The `5`-cycle `cycleGraph 5` has bipartite density `4 / 5`. -/
theorem bipartiteDensity_cycleGraph_five : (cycleGraph 5).bipartiteDensity = 4 / 5 := by
  have he : (cycleGraph 5).edgeSet.ncard = 5 := by
    rw [← (cycleGraph 5).coe_edgeFinset, Set.ncard_coe_finset]
    decide
  have hpos : 0 < (cycleGraph 5).edgeSet.ncard := by omega
  refine le_antisymm ((bipartiteDensity_le_iff hpos).mpr fun S ↦ ?_)
    ((le_bipartiteDensity_iff hpos).mpr ?_)
  · classical
    let T : Finset (Fin 5) := (Set.toFinite S).toFinset
    have hS : S = (T : Set (Fin 5)) := (Set.Finite.coe_toFinset _).symm
    have hSc : Sᶜ = ((Tᶜ : Finset (Fin 5)) : Set (Fin 5)) := by rw [Finset.coe_compl, ← hS]
    have hbet : ((cycleGraph 5).between S Sᶜ).edgeSet.ncard =
        #((cycleGraph 5).between (T : Set (Fin 5))
          ((Tᶜ : Finset (Fin 5)) : Set (Fin 5))).edgeFinset := by
      rw [hSc, hS, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hle4 : ∀ U : Finset (Fin 5),
        #((cycleGraph 5).between (U : Set (Fin 5))
          ((Uᶜ : Finset (Fin 5)) : Set (Fin 5))).edgeFinset ≤ 4 := by
      decide
    rw [hbet, he]
    have h4 : (((cycleGraph 5).between (T : Set (Fin 5))
        ((Tᶜ : Finset (Fin 5)) : Set (Fin 5))).edgeFinset.card : ℝ) ≤ 4 := by
      exact_mod_cast hle4 T
    linarith
  · classical
    let U : Finset (Fin 5) := {0, 2}
    refine ⟨(U : Set (Fin 5)), ?_⟩
    have hbet :
        ((cycleGraph 5).between (U : Set (Fin 5)) (U : Set (Fin 5))ᶜ).edgeSet.ncard = 4 := by
      rw [← Finset.coe_compl, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      decide
    rw [hbet, he]
    norm_num

/-- The triangle `⊤ : SimpleGraph (Fin 3)` has bipartite density `2 / 3`. -/
theorem bipartiteDensity_top_fin_three : (⊤ : SimpleGraph (Fin 3)).bipartiteDensity = 2 / 3 := by
  have he : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← (⊤ : SimpleGraph (Fin 3)).coe_edgeFinset, Set.ncard_coe_finset]
    decide
  have hpos : 0 < (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard := by omega
  refine le_antisymm ((bipartiteDensity_le_iff hpos).mpr fun S ↦ ?_)
    ((le_bipartiteDensity_iff hpos).mpr ?_)
  · classical
    let T : Finset (Fin 3) := (Set.toFinite S).toFinset
    have hS : S = (T : Set (Fin 3)) := (Set.Finite.coe_toFinset _).symm
    have hSc : Sᶜ = ((Tᶜ : Finset (Fin 3)) : Set (Fin 3)) := by rw [Finset.coe_compl, ← hS]
    have hbet : ((⊤ : SimpleGraph (Fin 3)).between S Sᶜ).edgeSet.ncard =
        #((⊤ : SimpleGraph (Fin 3)).between (T : Set (Fin 3))
          ((Tᶜ : Finset (Fin 3)) : Set (Fin 3))).edgeFinset := by
      rw [hSc, hS, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hle2 : ∀ U : Finset (Fin 3),
        #((⊤ : SimpleGraph (Fin 3)).between (U : Set (Fin 3))
          ((Uᶜ : Finset (Fin 3)) : Set (Fin 3))).edgeFinset ≤ 2 := by
      decide
    rw [hbet, he]
    have h2 : (((⊤ : SimpleGraph (Fin 3)).between (T : Set (Fin 3))
        ((Tᶜ : Finset (Fin 3)) : Set (Fin 3))).edgeFinset.card : ℝ) ≤ 2 := by
      exact_mod_cast hle2 T
    linarith
  · classical
    let U : Finset (Fin 3) := {0}
    refine ⟨(U : Set (Fin 3)), ?_⟩
    have hbet : ((⊤ : SimpleGraph (Fin 3)).between (U : Set (Fin 3))
        (U : Set (Fin 3))ᶜ).edgeSet.ncard = 2 := by
      rw [← Finset.coe_compl, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      decide
    rw [hbet, he]
    norm_num

/-- **Non-vacuity and separation witness** for `SimpleGraph.bipartiteDensity` and
`SimpleGraph.CliqueFree 3`: `cycleGraph 5` is triangle-free with `b = 4 / 5 ∈ (1 / 2, 1)`,
`⊤ : SimpleGraph (Fin 2)` is bipartite and triangle-free with `b = 1`,
`⊤ : SimpleGraph (Fin 3)` is non-triangle-free with `b = 2 / 3`, and `⊥ : SimpleGraph (Fin 3)` has
`b = 0`. -/
theorem exists_nontrivial_triangleFree_bipartiteDensity_witness :
    Nontrivial (Fin 5) ∧
      (cycleGraph 5).CliqueFree 3 ∧
      0 < (cycleGraph 5).edgeSet.ncard ∧
      (cycleGraph 5).bipartiteDensity = 4 / 5 ∧
      (⊤ : SimpleGraph (Fin 2)).CliqueFree 3 ∧
      (⊤ : SimpleGraph (Fin 2)).bipartiteDensity = 1 ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).CliqueFree 3 ∧
      (⊤ : SimpleGraph (Fin 3)).bipartiteDensity = 2 / 3 ∧
      (⊥ : SimpleGraph (Fin 3)).bipartiteDensity = 0 := by
  refine ⟨inferInstance, cycleGraph5_cliqueFree3, ?_, bipartiteDensity_cycleGraph_five,
    ?_, ?_, ?_, bipartiteDensity_top_fin_three, bipartiteDensity_bot⟩
  · rw [← (cycleGraph 5).coe_edgeFinset, Set.ncard_coe_finset]
    decide
  · intro t ht
    have hcard := ht.card_eq
    have hle : #t ≤ 2 := by simpa using Finset.card_le_univ t
    omega
  · refine bipartiteDensity_eq_one_of_isBipartite ?_ ?_
    · rw [← (⊤ : SimpleGraph (Fin 2)).coe_edgeFinset, Set.ncard_coe_finset]
      decide
    · exact ⟨Coloring.mk id fun h ↦ by simpa using h⟩
  · intro hcf
    exact hcf Finset.univ ⟨by intro x _ y _ h; simpa using h, by simp⟩

end Witnesses

end SimpleGraph
