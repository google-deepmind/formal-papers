module

public import PaperLib.Combinatorics.SimpleGraph.MultiStar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Robust Sublinear Expanders and Dense Subgraph Extraction

This module formalizes *robust sublinear expanders* on finite simple graphs (in the sense of
Komlós–Szemerédi, Haslegrave–Kim–Liu, and Alon–Bucić–Sauermann–Zakharov–Zamir), proves that every
simple graph with at least one edge contains an induced robust sublinear expander subgraph
preserving the ratio $\bar{d}(H) / \log |V(H)|$ up to an absolute factor, and establishes the
red/blue boundary-edge dichotomy for sublinear vertex subsets:

1. **Exterior neighborhoods and robust sublinear expansion (`SimpleGraph.extNeighborhood`,
   `SimpleGraph.extNeighborhoodDelete`, `SimpleGraph.IsRobustSublinearExpander`)**: a nonempty
   finite simple graph `G` on $n$ vertices is a robust sublinear expander if for every
   $0 \le \varepsilon \le 1$, every nonempty vertex subset $U \subseteq V$ of size
   $|U| \le n^{1 - \varepsilon}$, and every edge set $F$ of size
   $|F| \le (\varepsilon / 3) \bar{d}(G) |U|$, the exterior neighborhood of $U$ after deleting $F$
   has size at least $(\varepsilon / 3) |U|$.
2. **Induced robust sublinear expander extraction
   (`SimpleGraph.exists_isRobustSublinearExpander_induce`)**: maximizing
   $\bar{d}(G[S]) / (\log |S| - 1/3)$ over nonempty vertex subsets $S \subseteq V$ of any graph `G`
   with `G.edgeFinset.Nonempty` produces a subset $S$ with $|S| \ge 2$ whose induced subgraph is a
   robust sublinear expander with average degree at least
   $\frac{\log |S| - 1/3}{\log |V| - 1/3} \bar{d}(G) \ge \frac{1}{3} \frac{\log |S|}{\log |V|}
   \bar{d}(G)$.
3. **Red/blue boundary-edge dichotomy
   (`SimpleGraph.IsRobustSublinearExpander.exists_bipartite_red_or_blue_subset`)**: for any robust
   sublinear expander `G`, parameter $0 \le \varepsilon \le 1$, vertex subset $U$ with
   $|U| \le |V|^{1 - \varepsilon}$, and two-coloring of the boundary edges between $U$ and
   $V \setminus U$, either there exist at least $(\varepsilon / 7) \bar{d}(G) |U|$ red boundary
   edges with maximum degree at most $\lceil \bar{d}(G) \rceil$ on $U$, or there exist at least
   $(\varepsilon / 7) \bar{d}(G) |U|$ blue boundary edges with maximum degree at most
   $\lceil \bar{d}(G) \rceil$ on $V \setminus U$.

## Main declarations

* `SimpleGraph.extNeighborhood`, `SimpleGraph.extNeighborhood_def`,
  `SimpleGraph.mem_extNeighborhood_iff`, `SimpleGraph.extNeighborhoodDelete`,
  `SimpleGraph.extNeighborhoodDelete_def`, `SimpleGraph.mem_extNeighborhoodDelete_iff`,
  `SimpleGraph.extNeighborhoodDelete_empty`
* `SimpleGraph.IsRobustSublinearExpander`, `SimpleGraph.isRobustSublinearExpander_def`,
  `SimpleGraph.isRobustSublinearExpander_iff`,
  `SimpleGraph.IsRobustSublinearExpander.two_le_card`,
  `SimpleGraph.isRobustSublinearExpander_top_fin_two`,
  `SimpleGraph.not_isRobustSublinearExpander_bot_fin_two`
* `SimpleGraph.exists_isRobustSublinearExpander_induce`
* `SimpleGraph.IsRobustSublinearExpander.exists_bipartite_red_or_blue_subset`

## Source correspondence

* `exists_isRobustSublinearExpander_induce` (Alon, Bucić, Sauermann,
  Zakharov, and Zamir, *Proc. London Math. Soc.* (3) 130 (2025), e70010, Lemma 3.2).
* `IsRobustSublinearExpander.exists_bipartite_red_or_blue_subset`
  (Alon, Bucić, Sauermann, Zakharov, and Zamir (2025), Lemma 4.1).

## References

* Mason DiCicco, Henry Poskanzer, Daniel Reichman, *Inoculation strategies for bounded degree
  graphs*, arXiv:2304.12303 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Exterior Vertex Neighborhoods and Robust Sublinear Expanders -/

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *exterior vertex neighborhood* of a finite vertex subset `U : Finset V` in `G`: all vertices
outside `U` that are adjacent in `G` to at least one vertex in `U`. -/
def extNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ U ∧ ∃ u ∈ U, G.Adj u v

/-- Definitional expansion of `SimpleGraph.extNeighborhood`. -/
theorem extNeighborhood_def (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    G.extNeighborhood U = Finset.univ.filter fun v ↦ v ∉ U ∧ ∃ u ∈ U, G.Adj u v := rfl

/-- Membership characterization for `SimpleGraph.extNeighborhood`. -/
@[simp, grind =]
theorem mem_extNeighborhood_iff {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V} :
    v ∈ G.extNeighborhood U ↔ v ∉ U ∧ ∃ u ∈ U, G.Adj u v := by
  simp [extNeighborhood]

/-- The exterior vertex neighborhood of `U : Finset V` in `G` after deleting an edge subset
`F : Finset (Sym2 V)`: all vertices outside `U` joined to some `u ∈ U` by an edge of `G` not in
`F`. -/
def extNeighborhoodDelete (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (F : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ U ∧ ∃ u ∈ U, G.Adj u v ∧ s(u, v) ∉ F

/-- Definitional expansion of `SimpleGraph.extNeighborhoodDelete`. -/
theorem extNeighborhoodDelete_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (F : Finset (Sym2 V)) :
    G.extNeighborhoodDelete U F =
      Finset.univ.filter fun v ↦ v ∉ U ∧ ∃ u ∈ U, G.Adj u v ∧ s(u, v) ∉ F := rfl

/-- Membership characterization for `SimpleGraph.extNeighborhoodDelete`. -/
@[simp, grind =]
theorem mem_extNeighborhoodDelete_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {F : Finset (Sym2 V)} {v : V} :
    v ∈ G.extNeighborhoodDelete U F ↔ v ∉ U ∧ ∃ u ∈ U, G.Adj u v ∧ s(u, v) ∉ F := by
  simp [extNeighborhoodDelete]

/-- Deleting the empty edge set recovers `SimpleGraph.extNeighborhood`. -/
@[simp]
theorem extNeighborhoodDelete_empty (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    G.extNeighborhoodDelete U ∅ = G.extNeighborhood U := by
  ext v
  simp

private lemma disjoint_extNeighborhoodDelete (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (F : Finset (Sym2 V)) :
    Disjoint U (G.extNeighborhoodDelete U F) :=
  Finset.disjoint_right.mpr fun _ hv ↦ (mem_extNeighborhoodDelete_iff.mp hv).1

/-- A finite simple graph `G` on `n = Fintype.card V` vertices is a *robust sublinear expander* if
`1 ≤ n` and for every `0 ≤ ε ≤ 1`, every nonempty subset `U : Finset V` of size `#U ≤ n ^ (1 - ε)`,
and every edge subset `F : Finset (Sym2 V)` of size `#F ≤ (ε / 3) * G.avgDegree * #U`, deleting `F`
leaves an exterior neighborhood of `U` of size at least `(ε / 3) * #U`. -/
def IsRobustSublinearExpander (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  1 ≤ Fintype.card V ∧
    ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ 1 →
      ∀ ⦃U : Finset V⦄, U.Nonempty → (#U : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε) →
        ∀ ⦃F : Finset (Sym2 V)⦄, (#F : ℝ) ≤ (ε / 3) * G.avgDegree * (#U : ℝ) →
          (ε / 3) * (#U : ℝ) ≤ (#(G.extNeighborhoodDelete U F) : ℝ)

/-- Definitional expansion of `SimpleGraph.IsRobustSublinearExpander`. -/
theorem isRobustSublinearExpander_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsRobustSublinearExpander =
      (1 ≤ Fintype.card V ∧
        ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ 1 →
          ∀ ⦃U : Finset V⦄, U.Nonempty → (#U : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε) →
            ∀ ⦃F : Finset (Sym2 V)⦄, (#F : ℝ) ≤ (ε / 3) * G.avgDegree * (#U : ℝ) →
              (ε / 3) * (#U : ℝ) ≤ (#(G.extNeighborhoodDelete U F) : ℝ)) := rfl

/-- Characterization of `SimpleGraph.IsRobustSublinearExpander`. -/
theorem isRobustSublinearExpander_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.IsRobustSublinearExpander ↔
      1 ≤ Fintype.card V ∧
        ∀ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ 1 →
          ∀ ⦃U : Finset V⦄, U.Nonempty → (#U : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε) →
            ∀ ⦃F : Finset (Sym2 V)⦄, (#F : ℝ) ≤ (ε / 3) * G.avgDegree * (#U : ℝ) →
              (ε / 3) * (#U : ℝ) ≤ (#(G.extNeighborhoodDelete U F) : ℝ) := Iff.rfl

/-- Every robust sublinear expander has at least `2` vertices: on a `1`-vertex graph, taking `ε = 1`
and `U = univ` gives an empty exterior neighborhood of size `0 < 1 / 3`. -/
theorem IsRobustSublinearExpander.two_le_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRobustSublinearExpander) : 2 ≤ Fintype.card V := by
  obtain ⟨h1, hexp⟩ := hG
  by_contra hlt
  have hcard1 : Fintype.card V = 1 := by omega
  have huniv_ne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by simp [hcard1])
  have huniv_le : (#(Finset.univ : Finset V) : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - (1 : ℝ)) := by
    simp [hcard1]
  have hf_le : (#(∅ : Finset (Sym2 V)) : ℝ) ≤
      ((1 : ℝ) / 3) * G.avgDegree * (#(Finset.univ : Finset V) : ℝ) := by
    have havg : 0 ≤ G.avgDegree := G.avgDegree_nonneg
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  have hbd := hexp zero_le_one le_rfl huniv_ne huniv_le hf_le
  have hemp : G.extNeighborhoodDelete Finset.univ ∅ = ∅ := by
    ext v
    simp
  simp only [hemp, Finset.card_empty, Nat.cast_zero, Finset.card_univ, hcard1, Nat.cast_one] at hbd
  linarith

/-- Positive witness: the complete graph `⊤ : SimpleGraph (Fin 2)` ($K_2$) is a robust sublinear
expander. -/
theorem isRobustSublinearExpander_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsRobustSublinearExpander := by
  refine ⟨by decide, fun ε hε0 _ U hUne hUle F hFle ↦ ?_⟩
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · simp
  · have havg : (⊤ : SimpleGraph (Fin 2)).avgDegree = 1 := by
      rw [avgDegree_top]
      norm_num
    have hrpow_lt : ((2 : ℝ) ^ (1 - ε)) < 2 := by
      have h1 : (2 : ℝ) ^ (1 - ε) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      simpa using h1
    have hU_lt : (#U : ℝ) < 2 := lt_of_le_of_lt (by simpa using hUle) hrpow_lt
    have hU_lt_nat : #U < 2 := by exact_mod_cast hU_lt
    have hU_pos : 1 ≤ #U := Finset.card_pos.mpr hUne
    have hU_card : #U = 1 := by omega
    rw [havg, hU_card, Nat.cast_one, mul_one, mul_one] at hFle
    have hε_le1 : ε ≤ 1 := by
      by_contra hgt
      have hlt1 : ((2 : ℝ) ^ (1 - ε)) < 1 := by
        have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : 1 - ε < 0)
        simpa using this
      have : (1 : ℝ) ≤ (#U : ℝ) := by exact_mod_cast hU_pos
      have : (#U : ℝ) ≤ (2 : ℝ) ^ (1 - ε) := by simpa using hUle
      linarith
    have hF_lt : (#F : ℝ) < 1 := by linarith
    have hF_zero : #F = 0 := by
      have : #F < 1 := by exact_mod_cast hF_lt
      omega
    have hF_emp : F = ∅ := Finset.card_eq_zero.mp hF_zero
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hU_card
    let w : Fin 2 := 1 - u
    have hwu : w ≠ u := by fin_cases u <;> decide
    have hw_mem : w ∈ (⊤ : SimpleGraph (Fin 2)).extNeighborhoodDelete {u} F := by
      rw [mem_extNeighborhoodDelete_iff]
      exact ⟨by simpa using hwu, u, Finset.mem_singleton_self u, hwu.symm, by simp [hF_emp]⟩
    have hcard_ge : 1 ≤ #((⊤ : SimpleGraph (Fin 2)).extNeighborhoodDelete {u} F) :=
      Finset.card_pos.mpr ⟨w, hw_mem⟩
    have hcard_real : (1 : ℝ) ≤ (#((⊤ : SimpleGraph (Fin 2)).extNeighborhoodDelete {u} F) : ℝ) := by
      exact_mod_cast hcard_ge
    simp only [Finset.card_singleton, Nat.cast_one, mul_one]
    linarith

/-- Negative witness: the edgeless graph `⊥ : SimpleGraph (Fin 2)` is not a robust sublinear
expander. -/
theorem not_isRobustSublinearExpander_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsRobustSublinearExpander := by
  intro ⟨_, hexp⟩
  have hne : ({0} : Finset (Fin 2)).Nonempty := Finset.singleton_nonempty 0
  have hUle : (#({0} : Finset (Fin 2)) : ℝ) ≤ (Fintype.card (Fin 2) : ℝ) ^ (1 - (1 : ℝ)) := by
    simp
  have hFle : (#(∅ : Finset (Sym2 (Fin 2))) : ℝ) ≤
      ((1 : ℝ) / 3) * (⊥ : SimpleGraph (Fin 2)).avgDegree * (#({0} : Finset (Fin 2)) : ℝ) := by
    simp
  have hbd := hexp zero_le_one le_rfl hne hUle hFle
  have hemp : (⊥ : SimpleGraph (Fin 2)).extNeighborhoodDelete {0} ∅ = ∅ := by
    ext v
    simp
  simp only [hemp, Finset.card_empty, Nat.cast_zero, Finset.card_singleton, Nat.cast_one] at hbd
  linarith

end Defs

/-! ### 2. Induced Robust Sublinear Expander Extraction -/

section Extraction

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) < 2 * 2 := by
      rw [← Real.exp_add]
      norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp
  rwa [Real.log_exp] at hlog

private lemma log_sub_third_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    0 < Real.log (m : ℝ) - 1 / 3 := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hm2
  linarith [half_lt_log_two]

private lemma third_mul_log_le_log_sub_third {m : ℕ} (hm : 2 ≤ m) :
    (1 / 3 : ℝ) * Real.log (m : ℝ) ≤ Real.log (m : ℝ) - 1 / 3 := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hm2
  linarith [half_lt_log_two]

private noncomputable def expanderScore {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  (G.induce (S : Set V)).avgDegree / (Real.log (#S : ℝ) - 1 / 3)

private lemma card_coe_finset {V : Type*} (S : Finset V) :
    Fintype.card (S : Set V) = #S :=
  Fintype.card_coe S

private lemma avgDegree_induce_eq_zero_of_card_le_one {V : Type*}
    (G : SimpleGraph V) {S : Finset V} [DecidableRel (G.induce (S : Set V)).Adj] (hS : #S ≤ 1) :
    (G.induce (S : Set V)).avgDegree = 0 := by
  rw [avgDegree_def]
  have hsum : ∑ v : (S : Set V), ((G.induce (S : Set V)).degree v : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have hdeg : (G.induce (S : Set V)).degree v = 0 := by
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_neighborFinset] at hw
      have hne : v ≠ w := (G.induce (S : Set V)).ne_of_adj hw
      have hcard : 2 ≤ Fintype.card (S : Set V) :=
        Fintype.one_lt_card_iff.mpr ⟨v, w, hne⟩
      rw [card_coe_finset] at hcard
      omega
    simp [hdeg]
  rw [hsum, zero_div]

private noncomputable def induceInduceIso {V : Type*} (G : SimpleGraph V)
    (S : Finset V) (W : Finset (S : Set V)) :
    (G.induce (S : Set V)).induce (W : Set (S : Set V)) ≃g
      G.induce ((W.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) where
  toFun x := ⟨x.val.val, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩)⟩
  invFun y :=
    let hy : ∃ a ∈ W, a.val = y.val := Finset.mem_map.mp (Finset.mem_coe.mp y.property)
    let a : (S : Set V) := hy.choose
    have haW : a ∈ W := hy.choose_spec.1
    have ha_eq : a.val = y.val := hy.choose_spec.2
    have hyS : y.val ∈ (S : Set V) := ha_eq ▸ a.property
    have hsub : (⟨y.val, hyS⟩ : (S : Set V)) = a := Subtype.ext ha_eq.symm
    ⟨⟨y.val, hyS⟩, hsub ▸ haW⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_rel_iff' := Iff.rfl

private lemma card_edgeFinset_induce_compl_add_incident {H : Type*} [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj] (U : Finset H) :
    #(G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ U) +
      #(G.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) = #G.edgeFinset := by
  have hpart := Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (p := fun e ↦ ∃ u ∈ U, u ∈ e)
  have hcongr : (G.edgeFinset.filter fun e ↦ ¬ ∃ u ∈ U, u ∈ e) =
      G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ U := by
    ext e
    simp only [Finset.mem_filter, not_exists, not_and]
    tauto
  rw [← hcongr, add_comm]
  exact hpart

private lemma card_filter_edgeFinset_subset_eq_induce {H : Type*} [Fintype H] [DecidableEq H]
    (G : SimpleGraph H) [DecidableRel G.Adj] (W : Finset H) :
    #(G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ W) = #(G.induce (W : Set H)).edgeFinset := by
  let f : (G.induce (W : Set H)).edgeSet →
      {e : Sym2 H // e ∈ G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ W} :=
    fun e ↦ ⟨Sym2.map Subtype.val e.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter, mem_edgeFinset]
        refine ⟨he, ?_⟩
        intro x hx
        rw [Sym2.mem_map] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact z.property⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)
    · rw [Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have ha : a ∈ (W : Set H) := he.2 a (Sym2.mem_mk_left a b)
        have hb : b ∈ (W : Set H) := he.2 b (Sym2.mem_mk_right a b)
        refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), he.1⟩, ?_⟩
        ext1
        simp [f]
  rw [← Fintype.card_coe, ← (G.induce (W : Set H)).card_edgeSet]
  exact (Fintype.card_of_bijective hf_bij).symm

/-- **Induced robust sublinear expander extraction** (Alon–Bucić–Sauermann–Zakharov–Zamir, 2025,
Lemma 3.2): every finite simple graph `G` with at least one edge contains a vertex subset
`S : Finset V` with `2 ≤ #S` whose induced subgraph `G.induce (S : Set V)` is a robust sublinear
expander satisfying
`((Real.log #S - 1 / 3) / (Real.log (Fintype.card V) - 1 / 3)) * G.avgDegree ≤
  (G.induce (S : Set V)).avgDegree`
and `(1 / 3) * (Real.log #S / Real.log (Fintype.card V)) * G.avgDegree ≤
  (G.induce (S : Set V)).avgDegree`. -/
theorem exists_isRobustSublinearExpander_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    ∃ S : Finset V, 2 ≤ #S ∧
      (G.induce (S : Set V)).IsRobustSublinearExpander ∧
      ((Real.log (#S : ℝ) - 1 / 3) / (Real.log (Fintype.card V : ℝ) - 1 / 3)) * G.avgDegree ≤
        (G.induce (S : Set V)).avgDegree ∧
      (1 / 3) * (Real.log (#S : ℝ) / Real.log (Fintype.card V : ℝ)) * G.avgDegree ≤
        (G.induce (S : Set V)).avgDegree := by
  obtain ⟨e₀, he₀⟩ := hne
  have hV2 : 2 ≤ Fintype.card V := by
    rw [mem_edgeFinset] at he₀
    induction e₀ using Sym2.ind with
    | _ u v => exact Fintype.one_lt_card_iff.mpr ⟨u, v, G.ne_of_adj he₀⟩
  have hdG_pos : 0 < G.avgDegree := by
    rw [avgDegree_eq_two_mul_card_edgeFinset_div]
    have hcard_e : 1 ≤ #G.edgeFinset := Finset.card_pos.mpr ⟨e₀, he₀⟩
    have hcard_e_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := by exact_mod_cast hcard_e
    have hcard_v_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V)
    positivity
  let dom : Finset (Finset V) := Finset.univ.filter Finset.Nonempty
  have huniv_mem : Finset.univ ∈ dom := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.card_pos.mp (by simp; omega)⟩
  obtain ⟨S, hS_dom, hS_max⟩ :=
    Finset.exists_max_image dom (expanderScore G) ⟨Finset.univ, huniv_mem⟩
  have hiso_univ : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hscore_univ : 0 < expanderScore G Finset.univ := by
    unfold expanderScore
    rw [hiso_univ.avgDegree_eq, Finset.card_univ]
    exact div_pos hdG_pos (log_sub_third_pos_of_two_le hV2)
  have hscore_S_pos : 0 < expanderScore G S := lt_of_lt_of_le hscore_univ (hS_max _ huniv_mem)
  have hS2 : 2 ≤ #S := by
    by_contra hlt
    have hle1 : #S ≤ 1 := by omega
    have hzero : expanderScore G S = 0 := by
      unfold expanderScore
      rw [avgDegree_induce_eq_zero_of_card_le_one G hle1, zero_div]
    linarith
  let H := G.induce (S : Set V)
  have hden_S : 0 < Real.log (#S : ℝ) - 1 / 3 := log_sub_third_pos_of_two_le hS2
  have hden_V : 0 < Real.log (Fintype.card V : ℝ) - 1 / 3 := log_sub_third_pos_of_two_le hV2
  have hdH_pos : 0 < H.avgDegree := by
    have hq : 0 < H.avgDegree / (Real.log (#S : ℝ) - 1 / 3) := hscore_S_pos
    exact (div_pos_iff_of_pos_right hden_S).mp hq
  have hmid_ineq :
      ((Real.log (#S : ℝ) - 1 / 3) / (Real.log (Fintype.card V : ℝ) - 1 / 3)) * G.avgDegree ≤
        H.avgDegree := by
    have h1 := hS_max Finset.univ huniv_mem
    unfold expanderScore at h1
    rw [hiso_univ.avgDegree_eq, Finset.card_univ] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_V]
    have h2 := (div_le_div_iff₀ hden_V hden_S).mp h1
    linarith
  have hright_ineq :
      (1 / 3) * (Real.log (#S : ℝ) / Real.log (Fintype.card V : ℝ)) * G.avgDegree ≤
        H.avgDegree := by
    have hnum : (1 / 3) * Real.log (#S : ℝ) ≤ Real.log (#S : ℝ) - 1 / 3 :=
      third_mul_log_le_log_sub_third hS2
    have hden_le : Real.log (Fintype.card V : ℝ) - 1 / 3 ≤ Real.log (Fintype.card V : ℝ) := by
      linarith
    have hfrac : (1 / 3) * (Real.log (#S : ℝ) / Real.log (Fintype.card V : ℝ)) ≤
        (Real.log (#S : ℝ) - 1 / 3) / (Real.log (Fintype.card V : ℝ) - 1 / 3) := by
      rw [← mul_div_assoc]
      exact div_le_div₀ hden_S.le hnum hden_V hden_le
    exact le_trans (mul_le_mul_of_nonneg_right hfrac hdG_pos.le) hmid_ineq
  refine ⟨S, hS2, ?_, hmid_ineq, hright_ineq⟩
  refine ⟨by rw [card_coe_finset]; omega, fun ε hε0 hε1 U hUne hUle F hFle ↦ ?_⟩
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · simp
  by_contra hlt_nbhd
  push Not at hlt_nbhd
  set m : ℕ := #S
  have hm_eq : Fintype.card (S : Set V) = m := card_coe_finset S
  -- Step 1: Upper-bound edges of `H` inside `Uᶜ` by `(1 / 2) * H.avgDegree * #Uᶜ`.
  let Ucompl : Finset (S : Set V) := Finset.univ \ U
  have hcard_Ucompl : #Ucompl = m - #U := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hm_eq]
  have hedges_Ucompl :
      2 * (#(H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ U) : ℝ) ≤
        H.avgDegree * (#Ucompl : ℝ) := by
    have hfilt_eq : (H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ U) =
        H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Ucompl := by
      ext e
      simp [Ucompl]
    rw [hfilt_eq, card_filter_edgeFinset_subset_eq_induce H Ucompl]
    by_cases hUc2 : 2 ≤ #Ucompl
    · let Wmap : Finset V := Ucompl.map ⟨Subtype.val, Subtype.val_injective⟩
      have hWcard : #Wmap = #Ucompl := Finset.card_map _
      have hW_mem : Wmap ∈ dom := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
      have hmax_W := hS_max Wmap hW_mem
      have hiso_W := induceInduceIso G S Ucompl
      have havg_W : (H.induce (Ucompl : Set (S : Set V))).avgDegree =
          (G.induce (Wmap : Set V)).avgDegree := hiso_W.avgDegree_eq
      unfold expanderScore at hmax_W
      rw [← havg_W, hWcard] at hmax_W
      have hden_W : 0 < Real.log (#Ucompl : ℝ) - 1 / 3 := log_sub_third_pos_of_two_le hUc2
      have hU_pos_nat : 1 ≤ #U := Finset.card_pos.mpr hUne
      have hUc_le_m : (#Ucompl : ℝ) ≤ (m : ℝ) := by
        have : #Ucompl ≤ m := by omega
        exact_mod_cast this
      have hlog_le : Real.log (#Ucompl : ℝ) - 1 / 3 ≤ Real.log (m : ℝ) - 1 / 3 := by
        have := Real.log_le_log (by positivity) hUc_le_m
        linarith
      have hdW_le : (H.induce (Ucompl : Set (S : Set V))).avgDegree ≤ H.avgDegree := by
        have hmul := (div_le_div_iff₀ hden_W hden_S).mp hmax_W
        have hprod : (H.induce (Ucompl : Set (S : Set V))).avgDegree *
            (Real.log (m : ℝ) - 1 / 3) ≤ H.avgDegree * (Real.log (m : ℝ) - 1 / 3) :=
          hmul.trans (mul_le_mul_of_nonneg_left hlog_le hdH_pos.le)
        exact le_of_mul_le_mul_right hprod hden_S
      have h2e : 2 * (#(H.induce (Ucompl : Set (S : Set V))).edgeFinset : ℝ) =
          (#Ucompl : ℝ) * (H.induce (Ucompl : Set (S : Set V))).avgDegree := by
        have hc := (H.induce (Ucompl : Set (S : Set V))).card_mul_avgDegree
        have hhand : (∑ v : (Ucompl : Set (S : Set V)),
            ((H.induce (Ucompl : Set (S : Set V))).degree v : ℝ)) =
            2 * (#(H.induce (Ucompl : Set (S : Set V))).edgeFinset : ℝ) := by
          exact_mod_cast (H.induce (Ucompl : Set (S : Set V))).sum_degrees_eq_twice_card_edges
        rw [card_coe_finset, hhand] at hc
        exact hc.symm
      rw [h2e, mul_comm]
      exact mul_le_mul_of_nonneg_right hdW_le (Nat.cast_nonneg _)
    · have hUc_le1 : #Ucompl ≤ 1 := by omega
      have havg0 := avgDegree_induce_eq_zero_of_card_le_one H hUc_le1
      have h2e : 2 * (#(H.induce (Ucompl : Set (S : Set V))).edgeFinset : ℝ) =
          (#Ucompl : ℝ) * (H.induce (Ucompl : Set (S : Set V))).avgDegree := by
        have hc := (H.induce (Ucompl : Set (S : Set V))).card_mul_avgDegree
        have hhand : (∑ v : (Ucompl : Set (S : Set V)),
            ((H.induce (Ucompl : Set (S : Set V))).degree v : ℝ)) =
            2 * (#(H.induce (Ucompl : Set (S : Set V))).edgeFinset : ℝ) := by
          exact_mod_cast (H.induce (Ucompl : Set (S : Set V))).sum_degrees_eq_twice_card_edges
        rw [card_coe_finset, hhand] at hc
        exact hc.symm
      rw [h2e, havg0, mul_zero]
      exact mul_nonneg hdH_pos.le (Nat.cast_nonneg _)
  -- Step 2: Lower-bound edges of `H` incident to `U`, and surviving edges in `H[X]`.
  have h2e_H : 2 * (#H.edgeFinset : ℝ) = (m : ℝ) * H.avgDegree := by
    have hc := H.card_mul_avgDegree
    have hhand : (∑ v : (S : Set V), (H.degree v : ℝ)) = 2 * (#H.edgeFinset : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    rw [hm_eq, hhand] at hc
    exact hc.symm
  have hU_sub_m : #U ≤ m := by
    rw [← hm_eq]
    exact Finset.card_le_univ U
  have hUcompl_real : (#Ucompl : ℝ) = (m : ℝ) - (#U : ℝ) := by
    rw [hcard_Ucompl, Nat.cast_sub hU_sub_m]
  have hinc_part : (#(H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∉ U) : ℝ) +
      (#(H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) : ℝ) = (#H.edgeFinset : ℝ) := by
    exact_mod_cast card_edgeFinset_induce_compl_add_incident H U
  have hinc_lb : H.avgDegree * (#U : ℝ) ≤
      2 * (#(H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) : ℝ) := by
    rw [hUcompl_real] at hedges_Ucompl
    nlinarith
  let N : Finset (S : Set V) := H.extNeighborhoodDelete U F
  let X : Finset (S : Set V) := U ∪ N
  have hsurv_sub : ((H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) \ F) ⊆
      H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ X := by
    intro e he
    rw [Finset.mem_sdiff, Finset.mem_filter, mem_edgeFinset] at he
    obtain ⟨⟨heH, u, huU, hue⟩, heF⟩ := he
    rw [Finset.mem_filter, mem_edgeFinset]
    refine ⟨heH, fun x hxe ↦ ?_⟩
    rw [Finset.mem_union]
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · right
      rw [mem_extNeighborhoodDelete_iff]
      refine ⟨hxU, u, huU, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hue hxe
        have hadj_ab : H.Adj a b := heH
        rcases hue with rfl | rfl <;> rcases hxe with rfl | rfl
        · exact (hxU huU).elim
        · exact ⟨hadj_ab, heF⟩
        · exact ⟨hadj_ab.symm, by simpa [Sym2.eq_swap] using heF⟩
        · exact (hxU huU).elim
  have hcard_EX_ge : ((#(H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) : ℝ) - (#F : ℝ)) ≤
      (#(H.induce (X : Set (S : Set V))).edgeFinset : ℝ) := by
    rw [← card_filter_edgeFinset_subset_eq_induce H X]
    have hsub_card : #((H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) \ F) ≤
        #(H.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ X) := Finset.card_le_card hsurv_sub
    have hsdiff_ge : #(H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) - #F ≤
        #((H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) \ F) := Finset.le_card_sdiff _ _
    have h1 : ((#(H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) : ℝ) - (#F : ℝ)) ≤
        (#((H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) \ F) : ℝ) := by
      by_cases hle : #F ≤ #(H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e)
      · rw [← Nat.cast_sub hle]
        exact_mod_cast hsdiff_ge
      · have hneg : (#(H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) : ℝ) - (#F : ℝ) ≤ 0 := by
          have : (#(H.edgeFinset.filter fun e ↦ ∃ u ∈ U, u ∈ e) : ℝ) ≤ (#F : ℝ) := by
            exact_mod_cast le_of_not_ge hle
          linarith
        exact hneg.trans (Nat.cast_nonneg _)
    exact h1.trans (by exact_mod_cast hsub_card)
  have h2EX_ge : (1 - 2 * ε / 3) * H.avgDegree * (#U : ℝ) ≤
      2 * (#(H.induce (X : Set (S : Set V))).edgeFinset : ℝ) := by
    linarith
  have hU_pos_real : (0 : ℝ) < (#U : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hUne
  have hEX_pos : 0 < 2 * (#(H.induce (X : Set (S : Set V))).edgeFinset : ℝ) := by
    have h1 : 0 < 1 - 2 * ε / 3 := by linarith
    exact lt_of_lt_of_le (by positivity) h2EX_ge
  have hX2 : 2 ≤ #X := by
    by_contra hXlt
    have hXle1 : #X ≤ 1 := by omega
    have havg0 := avgDegree_induce_eq_zero_of_card_le_one H hXle1
    have h2e : 2 * (#(H.induce (X : Set (S : Set V))).edgeFinset : ℝ) =
        (#X : ℝ) * (H.induce (X : Set (S : Set V))).avgDegree := by
      have hc := (H.induce (X : Set (S : Set V))).card_mul_avgDegree
      have hhand : (∑ v : (X : Set (S : Set V)),
          ((H.induce (X : Set (S : Set V))).degree v : ℝ)) =
          2 * (#(H.induce (X : Set (S : Set V))).edgeFinset : ℝ) := by
        exact_mod_cast (H.induce (X : Set (S : Set V))).sum_degrees_eq_twice_card_edges
      rw [card_coe_finset, hhand] at hc
      exact hc.symm
    rw [h2e, havg0, mul_zero] at hEX_pos
    linarith
  have hX_card_eq : #X = #U + #N :=
    Finset.card_union_of_disjoint (disjoint_extNeighborhoodDelete H U F)
  have hX_lt : (#X : ℝ) < (1 + ε / 3) * (#U : ℝ) := by
    have : (#X : ℝ) = (#U : ℝ) + (#N : ℝ) := by exact_mod_cast hX_card_eq
    linarith
  -- Step 3: Split on `ε = 1` vs `ε < 1`.
  rcases eq_or_lt_of_le hε1 with rfl | hεlt1
  · rw [hm_eq] at hUle
    have hU_le1 : (#U : ℝ) ≤ 1 := by simpa using hUle
    have hU_eq1 : #U = 1 := by
      have : #U ≤ 1 := by exact_mod_cast hU_le1
      have : 1 ≤ #U := Finset.card_pos.mpr hUne
      omega
    rw [hU_eq1, Nat.cast_one, mul_one] at hlt_nbhd
    have hN0 : #N = 0 := by
      have : #N < 1 := by
        have : (#N : ℝ) < 1 := by linarith
        exact_mod_cast this
      omega
    omega
  · have hX_pos : (0 : ℝ) < (#X : ℝ) := by exact_mod_cast (by omega : 0 < #X)
    have hdX_eq : (#X : ℝ) * (H.induce (X : Set (S : Set V))).avgDegree =
        2 * (#(H.induce (X : Set (S : Set V))).edgeFinset : ℝ) := by
      have hc := (H.induce (X : Set (S : Set V))).card_mul_avgDegree
      have hhand : (∑ v : (X : Set (S : Set V)),
          ((H.induce (X : Set (S : Set V))).degree v : ℝ)) =
          2 * (#(H.induce (X : Set (S : Set V))).edgeFinset : ℝ) := by
        exact_mod_cast (H.induce (X : Set (S : Set V))).sum_degrees_eq_twice_card_edges
      rwa [card_coe_finset, hhand] at hc
    have hdX_gt : (1 - ε) * H.avgDegree < (H.induce (X : Set (S : Set V))).avgDegree := by
      have hstep1 : ((1 - 2 * ε / 3) / (1 + ε / 3)) * H.avgDegree <
          (H.induce (X : Set (S : Set V))).avgDegree := by
        have hpos_1e : 0 < 1 + ε / 3 := by positivity
        rw [div_mul_eq_mul_div, div_lt_iff₀ hpos_1e]
        have hmul_X : (H.induce (X : Set (S : Set V))).avgDegree * (#X : ℝ) <
            (H.induce (X : Set (S : Set V))).avgDegree * ((1 + ε / 3) * (#U : ℝ)) := by
          have hdX_pos : 0 < (H.induce (X : Set (S : Set V))).avgDegree := by
            nlinarith
          exact mul_lt_mul_of_pos_left hX_lt hdX_pos
        have hlhs : (1 - 2 * ε / 3) * H.avgDegree * (#U : ℝ) ≤
            (H.induce (X : Set (S : Set V))).avgDegree * (#X : ℝ) := by
          linarith
        have hcomb : (1 - 2 * ε / 3) * H.avgDegree * (#U : ℝ) <
            (H.induce (X : Set (S : Set V))).avgDegree * (1 + ε / 3) * (#U : ℝ) := by
          linarith
        exact lt_of_mul_lt_mul_right hcomb hU_pos_real.le
      have hrat : 1 - ε ≤ (1 - 2 * ε / 3) / (1 + ε / 3) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrat hdH_pos.le) hstep1
    have hlogX_lt : Real.log (#X : ℝ) - 1 / 3 < (1 - ε) * (Real.log (m : ℝ) - 1 / 3) := by
      have hlog1 : Real.log (#X : ℝ) < Real.log ((1 + ε / 3) * (#U : ℝ)) :=
        Real.log_lt_log hX_pos hX_lt
      rw [Real.log_mul (by positivity) hU_pos_real.ne'] at hlog1
      have hlog_1pe : Real.log (1 + ε / 3) ≤ ε / 3 := by
        have hle := Real.add_one_le_exp (ε / 3)
        have hlog_exp :=
          Real.log_le_log (by positivity) (by linarith : 1 + ε / 3 ≤ Real.exp (ε / 3))
        rwa [Real.log_exp] at hlog_exp
      rw [hm_eq] at hUle
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlog_U : Real.log (#U : ℝ) ≤ (1 - ε) * Real.log (m : ℝ) := by
        have h1 := Real.log_le_log hU_pos_real hUle
        rwa [Real.log_rpow hm_pos] at h1
      linarith
    let Xmap : Finset V := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hXmap_card : #Xmap = #X := Finset.card_map _
    have hXmap_mem : Xmap ∈ dom := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.card_pos.mp (by omega)⟩
    have hiso_X := induceInduceIso G S X
    have havg_X : (H.induce (X : Set (S : Set V))).avgDegree =
        (G.induce (Xmap : Set V)).avgDegree := hiso_X.avgDegree_eq
    have hden_X : 0 < Real.log (#X : ℝ) - 1 / 3 := log_sub_third_pos_of_two_le hX2
    have hscore_gt : expanderScore G S < expanderScore G Xmap := by
      unfold expanderScore
      rw [← havg_X, hXmap_card]
      rw [div_lt_div_iff₀ hden_S hden_X]
      have h1 : H.avgDegree * (Real.log (#X : ℝ) - 1 / 3) <
          H.avgDegree * ((1 - ε) * (Real.log (m : ℝ) - 1 / 3)) :=
        mul_lt_mul_of_pos_left hlogX_lt hdH_pos
      have h2 : H.avgDegree * ((1 - ε) * (Real.log (m : ℝ) - 1 / 3)) <
          (H.induce (X : Set (S : Set V))).avgDegree * (Real.log (m : ℝ) - 1 / 3) := by
        have : (1 - ε) * H.avgDegree * (Real.log (m : ℝ) - 1 / 3) <
            (H.induce (X : Set (S : Set V))).avgDegree * (Real.log (m : ℝ) - 1 / 3) :=
          mul_lt_mul_of_pos_right hdX_gt hden_S
        linarith
      exact lt_trans h1 h2
    exact not_le_of_gt hscore_gt (hS_max Xmap hXmap_mem)

end Extraction

/-! ### 3. Red/Blue Boundary-Edge Dichotomy for Robust Sublinear Expanders -/

section RedBlueDichotomy

/-- **Red/blue boundary-edge dichotomy for robust sublinear expanders**
(Alon–Bucić–Sauermann–Zakharov–Zamir, 2025, Lemma 4.1): let `G` be a robust sublinear expander on
`n = Fintype.card V` vertices, let `0 ≤ ε ≤ 1`, let `U : Finset V` satisfy `#U ≤ n ^ (1 - ε)`, and
let `isRed : Sym2 V → Prop` partition the boundary edges of `G` between `U` and `V \ U` into red
and blue edges. Then either:
* there exists a subset `F_red ⊆ G.edgeFinset` of red boundary edges of size at least
  `(ε / 7) * G.avgDegree * #U` with degree at most `⌈G.avgDegree⌉₊` at every `u ∈ U`, or
* there exists a subset `F_blue ⊆ G.edgeFinset` of blue boundary edges of size at least
  `(ε / 7) * G.avgDegree * #U` with degree at most `⌈G.avgDegree⌉₊` at every `w ∉ U`. -/
theorem IsRobustSublinearExpander.exists_bipartite_red_or_blue_subset
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRobustSublinearExpander) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (U : Finset V) (hU : (#U : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε))
    (isRed : Sym2 V → Prop) :
    (∃ Fred ⊆ G.edgeFinset,
        (∀ e ∈ Fred, isRed e ∧ ∃ u ∈ U, ∃ w ∉ U, e = s(u, w)) ∧
        (ε / 7) * G.avgDegree * (#U : ℝ) ≤ (#Fred : ℝ) ∧
        ∀ u ∈ U, #(Fred.filter fun e ↦ u ∈ e) ≤ ⌈G.avgDegree⌉₊) ∨
      (∃ Fblue ⊆ G.edgeFinset,
        (∀ e ∈ Fblue, ¬ isRed e ∧ ∃ u ∈ U, ∃ w ∉ U, e = s(u, w)) ∧
        (ε / 7) * G.avgDegree * (#U : ℝ) ≤ (#Fblue : ℝ) ∧
        ∀ w ∉ U, #(Fblue.filter fun e ↦ w ∈ e) ≤ ⌈G.avgDegree⌉₊) := by
  classical
  by_cases htriv : ε = 0 ∨ U = ∅ ∨ G.avgDegree = 0
  · left
    refine ⟨∅, Finset.empty_subset _, by simp, ?_, by simp⟩
    rcases htriv with rfl | hU0 | hd0
    · simp
    · simp [hU0]
    · simp [hd0]
  push Not at htriv
  obtain ⟨hε_ne, hU_ne, hd_ne⟩ := htriv
  have hε_pos : 0 < ε := lt_of_le_of_ne hε0 hε_ne.symm
  have hd_pos : 0 < G.avgDegree := lt_of_le_of_ne G.avgDegree_nonneg hd_ne.symm
  let D : ℕ := ⌈G.avgDegree⌉₊
  have hD_ge : G.avgDegree ≤ (D : ℝ) := Nat.le_ceil G.avgDegree
  let bdry : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∃ u ∈ U, ∃ w ∉ U, e = s(u, w)
  let Ered : Finset (Sym2 V) := bdry.filter isRed
  let Eblue : Finset (Sym2 V) := bdry.filter fun e ↦ ¬ isRed e
  let Ured : Finset V := U.filter fun u ↦ D ≤ #(Ered.filter fun e ↦ u ∈ e)
  let Vblue : Finset V := (Finset.univ \ U).filter fun w ↦ D ≤ #(Eblue.filter fun e ↦ w ∈ e)
  let Fred' : Finset (Sym2 V) := Ered.filter fun e ↦ ∀ u ∈ U, u ∈ e → u ∉ Ured
  let Fblue' : Finset (Sym2 V) := Eblue.filter fun e ↦ ∀ w ∉ U, w ∈ e → w ∉ Vblue
  -- Check if `Fred'` already suffices.
  by_cases hFred' : (ε / 7) * G.avgDegree * (#U : ℝ) ≤ (#Fred' : ℝ)
  · left
    refine ⟨Fred', ?_, ?_, hFred', fun u huU ↦ ?_⟩
    · exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
        (Finset.filter_subset _ _))
    · intro e he
      have he1 := Finset.mem_filter.mp he
      have he2 := Finset.mem_filter.mp he1.1
      have he3 := Finset.mem_filter.mp he2.1
      exact ⟨he2.2, he3.2⟩
    · by_cases hu_red : u ∈ Ured
      · have hemp : (Fred'.filter fun e ↦ u ∈ e) = ∅ := by
          ext e
          simp only [Fred', Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro he huv
          exact he.2 u huU huv hu_red
        simp [hemp]
      · have hnot_D : ¬ D ≤ #(Ered.filter fun e ↦ u ∈ e) := by
          intro hD
          exact hu_red (Finset.mem_filter.mpr ⟨huU, hD⟩)
        have hsub : (Fred'.filter fun e ↦ u ∈ e) ⊆ Ered.filter fun e ↦ u ∈ e :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        have hlt : #(Fred'.filter fun e ↦ u ∈ e) < D :=
          lt_of_le_of_lt (Finset.card_le_card hsub) (not_le.mp hnot_D)
        omega
  -- Check if `Fblue'` already suffices.
  by_cases hFblue' : (ε / 7) * G.avgDegree * (#U : ℝ) ≤ (#Fblue' : ℝ)
  · right
    refine ⟨Fblue', ?_, ?_, hFblue', fun w hwU ↦ ?_⟩
    · exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
        (Finset.filter_subset _ _))
    · intro e he
      have he1 := Finset.mem_filter.mp he
      have he2 := Finset.mem_filter.mp he1.1
      have he3 := Finset.mem_filter.mp he2.1
      exact ⟨he2.2, he3.2⟩
    · by_cases hw_blue : w ∈ Vblue
      · have hemp : (Fblue'.filter fun e ↦ w ∈ e) = ∅ := by
          ext e
          simp only [Fblue', Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro he hwv
          exact he.2 w hwU hwv hw_blue
        simp [hemp]
      · have hnot_D : ¬ D ≤ #(Eblue.filter fun e ↦ w ∈ e) := by
          intro hD
          exact hw_blue (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwU⟩, hD⟩)
        have hsub : (Fblue'.filter fun e ↦ w ∈ e) ⊆ Eblue.filter fun e ↦ w ∈ e :=
          Finset.filter_subset_filter _ (Finset.filter_subset _ _)
        have hlt : #(Fblue'.filter fun e ↦ w ∈ e) < D :=
          lt_of_le_of_lt (Finset.card_le_card hsub) (not_le.mp hnot_D)
        omega
  -- Check if `Ured` is large enough to choose `D` red edges per vertex in `Ured`.
  by_cases hUred : (ε / 7) * (#U : ℝ) ≤ (#Ured : ℝ)
  · left
    have hex_S : ∀ u, ∃ S : Finset (Sym2 V),
        (u ∈ Ured → S ⊆ Ered.filter (fun e ↦ u ∈ e) ∧ #S = D) ∧ (u ∉ Ured → S = ∅) := by
      intro u
      by_cases hu : u ∈ Ured
      · have hD_le : D ≤ #(Ered.filter fun e ↦ u ∈ e) := (Finset.mem_filter.mp hu).2
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hD_le
        exact ⟨S, fun _ ↦ ⟨hSsub, hScard⟩, fun h ↦ (h hu).elim⟩
      · exact ⟨∅, fun h ↦ (hu h).elim, fun _ ↦ rfl⟩
    choose S hS_in _ using hex_S
    have hbdry_red : ∀ e ∈ Ered, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w) := by
      intro e he
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hdisj : (Ured : Set V).PairwiseDisjoint S := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint (S u₁) (S u₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have he₁' := Finset.mem_filter.mp ((hS_in u₁ hu₁).1 he₁)
      have he₂' := Finset.mem_filter.mp ((hS_in u₂ hu₂).1 he₂)
      obtain ⟨a, _, b, hbU, rfl⟩ := hbdry_red e he₁'.1
      have hu₁_eq : u₁ = a := by
        rcases Sym2.mem_iff.mp he₁'.2 with rfl | rfl
        · rfl
        · exact (hbU (Finset.mem_filter.mp hu₁).1).elim
      have hu₂_eq : u₂ = a := by
        rcases Sym2.mem_iff.mp he₂'.2 with rfl | rfl
        · rfl
        · exact (hbU (Finset.mem_filter.mp hu₂).1).elim
      exact hne (hu₁_eq.trans hu₂_eq.symm)
    let Fred := Ured.biUnion S
    have hFred_sub_Ered : Fred ⊆ Ered := by
      intro e he
      obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp he
      exact (Finset.filter_subset _ _) ((hS_in u hu).1 heu)
    refine ⟨Fred, hFred_sub_Ered.trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _)), ?_, ?_, fun u huU ↦ ?_⟩
    · intro e he
      have he' := hFred_sub_Ered he
      exact ⟨(Finset.mem_filter.mp he').2, hbdry_red e he'⟩
    · have hcard_Fred : #Fred = #Ured * D := by
        rw [Finset.card_biUnion hdisj, Finset.sum_const_nat fun x hx ↦ (hS_in x hx).2]
      have hcard_real : (#Fred : ℝ) = (#Ured : ℝ) * (D : ℝ) := by exact_mod_cast hcard_Fred
      rw [hcard_real]
      calc (ε / 7) * G.avgDegree * (#U : ℝ)
          = ((ε / 7) * (#U : ℝ)) * G.avgDegree := by ring
        _ ≤ (#Ured : ℝ) * (D : ℝ) :=
          mul_le_mul hUred hD_ge hd_pos.le (Nat.cast_nonneg _)
    · have hsub_u : (Fred.filter fun e ↦ u ∈ e) ⊆ if u ∈ Ured then S u else ∅ := by
        intro e he
        rw [Finset.mem_filter, Finset.mem_biUnion] at he
        obtain ⟨⟨v, hv, heS⟩, hue⟩ := he
        have he_filt := Finset.mem_filter.mp ((hS_in v hv).1 heS)
        obtain ⟨a, _, b, hbU, rfl⟩ := hbdry_red e he_filt.1
        have hv_eq : v = a := by
          rcases Sym2.mem_iff.mp he_filt.2 with rfl | rfl
          · rfl
          · exact (hbU (Finset.mem_filter.mp hv).1).elim
        have hu_eq : u = a := by
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · rfl
          · exact (hbU huU).elim
        have huv : v = u := hv_eq.trans hu_eq.symm
        subst huv
        simp [hv, heS]
      refine (Finset.card_le_card hsub_u).trans ?_
      split_ifs with hu
      · exact ((hS_in u hu).2).le
      · simp
  -- Check if `Vblue` is large enough to choose `D` blue edges per vertex in `Vblue`.
  by_cases hVblue : (ε / 7) * (#U : ℝ) ≤ (#Vblue : ℝ)
  · right
    have hex_T : ∀ w, ∃ T : Finset (Sym2 V),
        (w ∈ Vblue → T ⊆ Eblue.filter (fun e ↦ w ∈ e) ∧ #T = D) ∧ (w ∉ Vblue → T = ∅) := by
      intro w
      by_cases hw : w ∈ Vblue
      · have hD_le : D ≤ #(Eblue.filter fun e ↦ w ∈ e) := (Finset.mem_filter.mp hw).2
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hD_le
        exact ⟨T, fun _ ↦ ⟨hTsub, hTcard⟩, fun h ↦ (h hw).elim⟩
      · exact ⟨∅, fun h ↦ (hw h).elim, fun _ ↦ rfl⟩
    choose T hT_in _ using hex_T
    have hbdry_blue : ∀ e ∈ Eblue, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w) := by
      intro e he
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have hdisj : (Vblue : Set V).PairwiseDisjoint T := by
      intro w₁ hw₁ w₂ hw₂ hne
      change Disjoint (T w₁) (T w₂)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have he₁' := Finset.mem_filter.mp ((hT_in w₁ hw₁).1 he₁)
      have he₂' := Finset.mem_filter.mp ((hT_in w₂ hw₂).1 he₂)
      obtain ⟨a, haU, b, _, rfl⟩ := hbdry_blue e he₁'.1
      have hw₁_notU : w₁ ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₁).1).2
      have hw₂_notU : w₂ ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₂).1).2
      have hw₁_eq : w₁ = b := by
        rcases Sym2.mem_iff.mp he₁'.2 with rfl | rfl
        · exact (hw₁_notU haU).elim
        · rfl
      have hw₂_eq : w₂ = b := by
        rcases Sym2.mem_iff.mp he₂'.2 with rfl | rfl
        · exact (hw₂_notU haU).elim
        · rfl
      exact hne (hw₁_eq.trans hw₂_eq.symm)
    let Fblue := Vblue.biUnion T
    have hFblue_sub_Eblue : Fblue ⊆ Eblue := by
      intro e he
      obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
      exact (Finset.filter_subset _ _) ((hT_in w hw).1 hew)
    refine ⟨Fblue, hFblue_sub_Eblue.trans ((Finset.filter_subset _ _).trans
      (Finset.filter_subset _ _)), ?_, ?_, fun w hwU ↦ ?_⟩
    · intro e he
      have he' := hFblue_sub_Eblue he
      exact ⟨(Finset.mem_filter.mp he').2, hbdry_blue e he'⟩
    · have hcard_Fblue : #Fblue = #Vblue * D := by
        rw [Finset.card_biUnion hdisj, Finset.sum_const_nat fun x hx ↦ (hT_in x hx).2]
      have hcard_real : (#Fblue : ℝ) = (#Vblue : ℝ) * (D : ℝ) := by exact_mod_cast hcard_Fblue
      rw [hcard_real]
      calc (ε / 7) * G.avgDegree * (#U : ℝ)
          = ((ε / 7) * (#U : ℝ)) * G.avgDegree := by ring
        _ ≤ (#Vblue : ℝ) * (D : ℝ) :=
          mul_le_mul hVblue hD_ge hd_pos.le (Nat.cast_nonneg _)
    · have hsub_w : (Fblue.filter fun e ↦ w ∈ e) ⊆ if w ∈ Vblue then T w else ∅ := by
        intro e he
        rw [Finset.mem_filter, Finset.mem_biUnion] at he
        obtain ⟨⟨v, hv, heT⟩, hwe⟩ := he
        have he_filt := Finset.mem_filter.mp ((hT_in v hv).1 heT)
        obtain ⟨a, haU, b, _, rfl⟩ := hbdry_blue e he_filt.1
        have hv_notU : v ∉ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hv_eq : v = b := by
          rcases Sym2.mem_iff.mp he_filt.2 with rfl | rfl
          · exact (hv_notU haU).elim
          · rfl
        have hw_eq : w = b := by
          rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact (hwU haU).elim
          · rfl
        have hvw : v = w := hv_eq.trans hw_eq.symm
        subst hvw
        simp [hv, heT]
      refine (Finset.card_le_card hsub_w).trans ?_
      split_ifs with hw
      · exact ((hT_in w hw).2).le
      · simp
  -- Otherwise, all four quantities are small, contradicting `hG` on `U' = U \ Ured`.
  exfalso
  push Not at hFred' hFblue' hUred hVblue
  let U' : Finset V := U \ Ured
  let F : Finset (Sym2 V) := Fred' ∪ Fblue'
  have hUred_sub : Ured ⊆ U := Finset.filter_subset _ _
  have hU'_card_nat : #U' = #U - #Ured := Finset.card_sdiff_of_subset hUred_sub
  have hU'_real : (#U' : ℝ) = (#U : ℝ) - (#Ured : ℝ) := by
    rw [hU'_card_nat, Nat.cast_sub (Finset.card_le_card hUred_sub)]
  have hU_pos_real : (0 : ℝ) < (#U : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU_ne
  have hU'_ge : (6 / 7 : ℝ) * (#U : ℝ) ≤ (#U' : ℝ) := by
    have : ε * (#U : ℝ) ≤ (#U : ℝ) := mul_le_of_le_one_left hU_pos_real.le hε1
    linarith
  have hU'_ne : U'.Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < (#U' : ℝ) := by linarith
    exact_mod_cast this
  have hU'_le_rpow : (#U' : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 - ε) :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) hU
  have hF_le : (#F : ℝ) ≤ (ε / 3) * G.avgDegree * (#U' : ℝ) := by
    have hcard_union : (#F : ℝ) ≤ (#Fred' : ℝ) + (#Fblue' : ℝ) := by
      exact_mod_cast Finset.card_union_le Fred' Fblue'
    have h67 : (2 * ε / 7) * G.avgDegree * (#U : ℝ) ≤ (ε / 3) * G.avgDegree * (#U' : ℝ) := by
      nlinarith
    linarith
  have hexp := hG.2 hε0 hε1 hU'_ne hU'_le_rpow hF_le
  have hnbhd_sub : G.extNeighborhoodDelete U' F ⊆ Ured ∪ Vblue := by
    intro w hw
    rw [mem_extNeighborhoodDelete_iff] at hw
    obtain ⟨hw_notU', u, huU', hadjG, he_notF⟩ := hw
    obtain ⟨huU, hu_notUred⟩ := Finset.mem_sdiff.mp huU'
    rw [Finset.mem_union]
    by_cases hwU : w ∈ U
    · left
      by_contra hw_notUred
      exact hw_notU' (Finset.mem_sdiff.mpr ⟨hwU, hw_notUred⟩)
    · right
      by_contra hw_notVblue
      have he_bdry : s(u, w) ∈ bdry := by
        rw [Finset.mem_filter, mem_edgeFinset]
        exact ⟨hadjG, u, huU, w, hwU, rfl⟩
      by_cases hred : isRed s(u, w)
      · have he_Fred' : s(u, w) ∈ Fred' := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨he_bdry, hred⟩, fun x hxU hxe ↦ ?_⟩
          rcases Sym2.mem_iff.mp hxe with rfl | rfl
          · exact hu_notUred
          · exact (hwU hxU).elim
        exact he_notF (Finset.mem_union_left _ he_Fred')
      · have he_Fblue' : s(u, w) ∈ Fblue' := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨he_bdry, hred⟩, fun y hyU hye ↦ ?_⟩
          rcases Sym2.mem_iff.mp hye with rfl | rfl
          · exact (hyU huU).elim
          · exact hw_notVblue
        exact he_notF (Finset.mem_union_right _ he_Fblue')
  have hnbhd_lt : (#(G.extNeighborhoodDelete U' F) : ℝ) < (ε / 3) * (#U' : ℝ) := by
    have hle1 : (#(G.extNeighborhoodDelete U' F) : ℝ) ≤ (#(Ured ∪ Vblue) : ℝ) := by
      exact_mod_cast Finset.card_le_card hnbhd_sub
    have hle2 : (#(Ured ∪ Vblue) : ℝ) ≤ (#Ured : ℝ) + (#Vblue : ℝ) := by
      exact_mod_cast Finset.card_union_le Ured Vblue
    nlinarith
  linarith

end RedBlueDichotomy

end SimpleGraph
