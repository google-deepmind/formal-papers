module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SpectralGraph.CliqueSpectrum.MoonMoser

/-!
# Moon–Moser Clique-Density Inequality

This module formalizes the Moon–Moser (1962) clique-density inequality relating the counts of
`(t - 1)`-, `t`-, and `(t + 1)`-cliques in a finite simple graph `G`, together with its real ratio
formulation, the `t = 2` triangle specialization, and sharpness checks.

## Main results

* `PaperLib.SimpleGraph.card_cliqueFinset_top`:
  `#((⊤ : SimpleGraph V).cliqueFinset k) = (Fintype.card V).choose k`.
* `PaperLib.SimpleGraph.moonMoser_clique_ineq_nat`: for `1 ≤ t`, `t ^ 2 * k_t(G) ^ 2 ≤`
  `k_{t - 1}(G) * (|V| * k_t(G) + (t ^ 2 - 1) * k_{t + 1}(G))`.
* `PaperLib.SimpleGraph.moonMoser_clique_ineq_real`: for `2 ≤ t` and `0 < #(G.cliqueFinset t)`,
  `1 / (t ^ 2 - 1) * (t ^ 2 * k_t / k_{t - 1} - n) ≤ k_{t + 1} / k_t`.
* `PaperLib.SimpleGraph.moonMoser_triangle_ineq_real`: for `0 < Fintype.card V`,
  `(4 / 3) * k_2 ^ 2 / n - (n / 3) * k_2 ≤ k_3`.
* `PaperLib.SimpleGraph.moonMoser_sharp_top_fin_four`,
  `PaperLib.SimpleGraph.moonMoser_sharp_turanGraph_six_three`,
  `PaperLib.SimpleGraph.moonMoser_strict_deleteEdge_fin_four`: sharpness and strictness examples on
  `K₄`, the Turán graph `T(6, 3)`, and `K₄ - e`.

## References

* J. W. Moon and L. Moser, *On a problem of Turán*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 7
  (1962), 283–286.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  DOI: 10.1007/978-1-4612-0619-4.
* Yihan Chen, Jialin He, Tianying Xie, *On the $4$-clique cover number of graphs*,
  arXiv:2506.10478 (2025) (source licensed under CC BY 4.0).

## Tags

simple graph, clique density, Moon-Moser inequality, extremal graph theory
-/

public section

open Finset
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

section CliqueCountingHelpers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `k`-cliques of the complete graph `⊤` are all `k`-element vertex subsets. -/
@[simp]
theorem card_cliqueFinset_top (k : ℕ) :
    #((⊤ : SimpleGraph V).cliqueFinset k) = (Fintype.card V).choose k := by
  have h : (⊤ : SimpleGraph V).cliqueFinset k = Finset.univ.powersetCard k := by
    ext s
    simp [mem_cliqueFinset_iff, isNClique_iff, IsClique.top]
  rw [h, card_powersetCard, card_univ]

private def cliqueExt (B : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∀ u ∈ B, G.Adj v u

private lemma mem_cliqueExt {B : Finset V} {v : V} :
    v ∈ cliqueExt G B ↔ ∀ u ∈ B, G.Adj v u := by
  simp [cliqueExt]

private lemma notMem_of_mem_cliqueExt {B : Finset V} {v : V} (hv : v ∈ cliqueExt G B) :
    v ∉ B := by
  intro hvB
  exact G.irrefl ((mem_cliqueExt G).mp hv v hvB)

private lemma insert_mem_cliqueFinset_of_mem_cliqueExt {k : ℕ} {B : Finset V} {v : V}
    (hB : B ∈ G.cliqueFinset k) (hv : v ∈ cliqueExt G B) :
    insert v B ∈ G.cliqueFinset (k + 1) :=
  mem_cliqueFinset_iff.mpr ((mem_cliqueFinset_iff.mp hB).insert fun u hu ↦
    (mem_cliqueExt G).mp hv u hu)

private lemma erase_mem_cliqueFinset {k : ℕ} {A : Finset V} {v : V}
    (hA : A ∈ G.cliqueFinset (k + 1)) (hv : v ∈ A) :
    A.erase v ∈ G.cliqueFinset k := by
  have hcl := (mem_cliqueFinset_iff.mp hA).erase_of_mem hv
  simpa using mem_cliqueFinset_iff.mpr hcl

private lemma mem_cliqueExt_erase {k : ℕ} {A : Finset V} {v : V}
    (hA : A ∈ G.cliqueFinset (k + 1)) (hv : v ∈ A) :
    v ∈ cliqueExt G (A.erase v) := by
  rw [mem_cliqueExt]
  intro u hu
  exact (mem_cliqueFinset_iff.mp hA).isClique hv (mem_of_mem_erase hu) (ne_of_mem_erase hu).symm

private lemma sum_cliqueExt_eq (k : ℕ) (f : Finset V → ℕ) :
    ∑ B ∈ G.cliqueFinset k, ∑ _v ∈ cliqueExt G B, f B =
      ∑ A ∈ G.cliqueFinset (k + 1), ∑ v ∈ A, f (A.erase v) := by
  let L : Finset (Finset V × V) :=
    (G.cliqueFinset k ×ˢ Finset.univ).filter fun p ↦ p.2 ∈ cliqueExt G p.1
  let R : Finset (Finset V × V) :=
    (G.cliqueFinset (k + 1) ×ˢ Finset.univ).filter fun q ↦ q.2 ∈ q.1
  have hL : ∑ B ∈ G.cliqueFinset k, ∑ _v ∈ cliqueExt G B, f B = ∑ p ∈ L, f p.1 := by
    simp only [L, sum_filter, sum_product]
    refine sum_congr rfl fun B _ ↦ ?_
    rw [← sum_filter]
    congr 1
    ext v
    simp
  have hR : ∑ A ∈ G.cliqueFinset (k + 1), ∑ v ∈ A, f (A.erase v) =
      ∑ q ∈ R, f (q.1.erase q.2) := by
    simp only [R, sum_filter, sum_product]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [← sum_filter]
    congr 1
    ext v
    simp
  rw [hL, hR]
  refine sum_nbij' (fun p ↦ (insert p.2 p.1, p.2)) (fun q ↦ (q.1.erase q.2, q.2))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [L, mem_filter, mem_product, mem_univ, and_true] at hp
    simp only [R, mem_filter, mem_product, mem_univ, and_true]
    exact ⟨insert_mem_cliqueFinset_of_mem_cliqueExt G hp.1 hp.2, mem_insert_self p.2 p.1⟩
  · intro q hq
    simp only [R, mem_filter, mem_product, mem_univ, and_true] at hq
    simp only [L, mem_filter, mem_product, mem_univ, and_true]
    exact ⟨erase_mem_cliqueFinset G hq.1 hq.2, mem_cliqueExt_erase G hq.1 hq.2⟩
  · intro p hp
    simp only [L, mem_filter, mem_product, mem_univ, and_true] at hp
    ext1
    · exact erase_insert (notMem_of_mem_cliqueExt G hp.2)
    · rfl
  · intro q hq
    simp only [R, mem_filter, mem_product, mem_univ, and_true] at hq
    ext1
    · exact insert_erase hq.2
    · rfl
  · intro p hp
    simp only [L, mem_filter, mem_product, mem_univ, and_true] at hp
    dsimp only
    rw [erase_insert (notMem_of_mem_cliqueExt G hp.2)]

private lemma sum_card_cliqueExt (k : ℕ) :
    ∑ B ∈ G.cliqueFinset k, #(cliqueExt G B) = (k + 1) * #(G.cliqueFinset (k + 1)) := by
  have h := sum_cliqueExt_eq G k (fun _ ↦ 1)
  simp only [sum_const, smul_eq_mul, mul_one] at h
  have hr : ∑ A ∈ G.cliqueFinset (k + 1), #A = (k + 1) * #(G.cliqueFinset (k + 1)) := by
    have hcard : ∀ A ∈ G.cliqueFinset (k + 1), #A = k + 1 := fun A hA ↦
      (mem_cliqueFinset_iff.mp hA).card_eq
    rw [sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm]
  exact h.trans hr

private lemma card_filter_erase_adj_le {t : ℕ} (ht : 1 ≤ t) {A : Finset V}
    (hA : A ∈ G.cliqueFinset t) (u : V) :
    #(A.filter fun v ↦ ∀ x ∈ A.erase v, G.Adj u x) ≤
      1 + if u ∈ cliqueExt G A then t - 1 else 0 := by
  have hcardA : #A = t := (mem_cliqueFinset_iff.mp hA).card_eq
  by_cases hu : u ∈ cliqueExt G A
  · simp only [hu, ↓reduceIte]
    have hle : #(A.filter fun v ↦ ∀ x ∈ A.erase v, G.Adj u x) ≤ #A := card_filter_le _ _
    omega
  · simp only [hu, ↓reduceIte, add_zero]
    rw [mem_cliqueExt] at hu
    push Not at hu
    obtain ⟨x₀, hx₀, hux₀⟩ := hu
    have hsub : (A.filter fun v ↦ ∀ x ∈ A.erase v, G.Adj u x) ⊆ {x₀} := by
      intro v hv
      rw [mem_filter] at hv
      rw [mem_singleton]
      by_contra hne
      exact hux₀ (hv.2 x₀ (mem_erase.mpr ⟨Ne.symm hne, hx₀⟩))
    exact (card_le_card hsub).trans (by simp)

end CliqueCountingHelpers

section MoonMoserInequalities

/-- **Moon–Moser clique-density inequality** (natural-number form): for every finite simple graph
`G` and every integer `t ≥ 1`,
`t ^ 2 * k_t(G) ^ 2 ≤ k_{t - 1}(G) * (|V| * k_t(G) + (t ^ 2 - 1) * k_{t + 1}(G))`. -/
theorem moonMoser_clique_ineq_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    t ^ 2 * #(G.cliqueFinset t) ^ 2 ≤
      #(G.cliqueFinset (t - 1)) *
        (Fintype.card V * #(G.cliqueFinset t) + (t ^ 2 - 1) * #(G.cliqueFinset (t + 1))) := by
  have htm1 : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have hsum1 : ∑ B ∈ G.cliqueFinset (t - 1), #(cliqueExt G B) = t * #(G.cliqueFinset t) := by
    have h := sum_card_cliqueExt G (t - 1)
    rwa [htm1] at h
  have hsum2_eq :
      ∑ B ∈ G.cliqueFinset (t - 1), #(cliqueExt G B) ^ 2 =
        ∑ A ∈ G.cliqueFinset t, ∑ v ∈ A, #(cliqueExt G (A.erase v)) := by
    have h := sum_cliqueExt_eq G (t - 1) (fun B ↦ #(cliqueExt G B))
    simp only [sum_const, smul_eq_mul, ← sq] at h
    rwa [htm1] at h
  have hinner_eq : ∀ A : Finset V,
      ∑ v ∈ A, #(cliqueExt G (A.erase v)) =
        ∑ u : V, #(A.filter fun v ↦ ∀ x ∈ A.erase v, G.Adj u x) := fun A ↦ by
    have hce : ∀ v : V, #(cliqueExt G (A.erase v)) =
        ∑ u : V, if ∀ x ∈ A.erase v, G.Adj u x then 1 else 0 := fun v ↦ by
      rw [cliqueExt, card_filter]
    simp_rw [hce]
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [card_filter]
  have hsum2_le :
      ∑ B ∈ G.cliqueFinset (t - 1), #(cliqueExt G B) ^ 2 ≤
        Fintype.card V * #(G.cliqueFinset t) + (t ^ 2 - 1) * #(G.cliqueFinset (t + 1)) := by
    rw [hsum2_eq]
    calc ∑ A ∈ G.cliqueFinset t, ∑ v ∈ A, #(cliqueExt G (A.erase v))
        = ∑ A ∈ G.cliqueFinset t, ∑ u : V, #(A.filter fun v ↦ ∀ x ∈ A.erase v, G.Adj u x) :=
          sum_congr rfl fun A _ ↦ hinner_eq A
      _ ≤ ∑ A ∈ G.cliqueFinset t,
            ∑ u : V, (1 + if u ∈ cliqueExt G A then t - 1 else 0) :=
          sum_le_sum fun A hA ↦ sum_le_sum fun u _ ↦ card_filter_erase_adj_le G ht hA u
      _ = ∑ A ∈ G.cliqueFinset t, (Fintype.card V + (t - 1) * #(cliqueExt G A)) := by
          refine sum_congr rfl fun A _ ↦ ?_
          rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one, ← sum_filter]
          have hfil : Finset.univ.filter (· ∈ cliqueExt G A) = cliqueExt G A := by
            ext u; simp
          rw [hfil, sum_const, smul_eq_mul, mul_comm]
      _ = Fintype.card V * #(G.cliqueFinset t) +
            (t - 1) * ∑ A ∈ G.cliqueFinset t, #(cliqueExt G A) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm #(G.cliqueFinset t),
            ← mul_sum]
      _ = Fintype.card V * #(G.cliqueFinset t) + (t ^ 2 - 1) * #(G.cliqueFinset (t + 1)) := by
          rw [sum_card_cliqueExt G t, ← mul_assoc]
          have hsq : (t - 1) * (t + 1) = t ^ 2 - 1 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
            simp only [Nat.add_sub_cancel]
            ring_nf
            omega
          rw [hsq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := G.cliqueFinset (t - 1))
    (f := fun B ↦ #(cliqueExt G B))
  rw [hsum1, mul_pow] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ hsum2_le)

/-- **Moon–Moser clique-density inequality** (real ratio form): for every finite simple graph `G`,
every integer `t ≥ 2`, and `0 < #(G.cliqueFinset t)`,
`(1 / (t ^ 2 - 1)) * (t ^ 2 * k_t(G) / k_{t - 1}(G) - |V|) ≤ k_{t + 1}(G) / k_t(G)`. -/
theorem moonMoser_clique_ineq_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hpos : 0 < #(G.cliqueFinset t)) :
    ((1 : ℝ) / ((t : ℝ) ^ 2 - 1)) *
        ((t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) / (#(G.cliqueFinset (t - 1)) : ℝ) -
          (Fintype.card V : ℝ)) ≤
      (#(G.cliqueFinset (t + 1)) : ℝ) / (#(G.cliqueFinset t) : ℝ) := by
  have ht1 : 1 ≤ t := le_trans (by decide) ht
  have htm1_pos : 0 < #(G.cliqueFinset (t - 1)) := by
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by
      rw [(mem_cliqueFinset_iff.mp hA).card_eq]; exact ht1)
    obtain ⟨v, hv⟩ := hA_ne
    have hcl : A.erase v ∈ G.cliqueFinset (t - 1) := by
      have her := (mem_cliqueFinset_iff.mp hA).erase_of_mem hv
      exact mem_cliqueFinset_iff.mpr her
    exact Finset.card_pos.mpr ⟨A.erase v, hcl⟩
  have hnat := moonMoser_clique_ineq_nat G ht1
  have hreal : (t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) ^ 2 ≤
      (#(G.cliqueFinset (t - 1)) : ℝ) *
        ((Fintype.card V : ℝ) * (#(G.cliqueFinset t) : ℝ) +
          ((t : ℝ) ^ 2 - 1) * (#(G.cliqueFinset (t + 1)) : ℝ)) := by
    have hcast : ((t ^ 2 * #(G.cliqueFinset t) ^ 2 : ℕ) : ℝ) ≤
        ((#(G.cliqueFinset (t - 1)) *
          (Fintype.card V * #(G.cliqueFinset t) + (t ^ 2 - 1) * #(G.cliqueFinset (t + 1))) : ℕ) :
          ℝ) := by
      exact_mod_cast hnat
    have h1_le_sq : 1 ≤ t ^ 2 := by nlinarith
    push_cast [Nat.cast_sub h1_le_sq] at hcast
    exact hcast
  have hk_t_pos : (0 : ℝ) < (#(G.cliqueFinset t) : ℝ) := Nat.cast_pos.mpr hpos
  have hk_tm1_pos : (0 : ℝ) < (#(G.cliqueFinset (t - 1)) : ℝ) := Nat.cast_pos.mpr htm1_pos
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden_pos : (0 : ℝ) < (t : ℝ) ^ 2 - 1 := by nlinarith
  rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hden_pos hk_t_pos]
  have hmul : ((t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) / (#(G.cliqueFinset (t - 1)) : ℝ) -
      (Fintype.card V : ℝ)) * (#(G.cliqueFinset t) : ℝ) ≤
      (#(G.cliqueFinset (t + 1)) : ℝ) * ((t : ℝ) ^ 2 - 1) := by
    have hk_tm1_ne : (#(G.cliqueFinset (t - 1)) : ℝ) ≠ 0 := hk_tm1_pos.ne'
    have hdiff : 0 ≤ (#(G.cliqueFinset (t - 1)) : ℝ) *
        ((#(G.cliqueFinset (t + 1)) : ℝ) * ((t : ℝ) ^ 2 - 1) -
          ((t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) / (#(G.cliqueFinset (t - 1)) : ℝ) -
            (Fintype.card V : ℝ)) * (#(G.cliqueFinset t) : ℝ)) := by
      have heq : (#(G.cliqueFinset (t - 1)) : ℝ) *
          ((#(G.cliqueFinset (t + 1)) : ℝ) * ((t : ℝ) ^ 2 - 1) -
            ((t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) / (#(G.cliqueFinset (t - 1)) : ℝ) -
              (Fintype.card V : ℝ)) * (#(G.cliqueFinset t) : ℝ)) =
          (#(G.cliqueFinset (t - 1)) : ℝ) *
            ((Fintype.card V : ℝ) * (#(G.cliqueFinset t) : ℝ) +
              ((t : ℝ) ^ 2 - 1) * (#(G.cliqueFinset (t + 1)) : ℝ)) -
            (t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) ^ 2 := by
        calc (#(G.cliqueFinset (t - 1)) : ℝ) *
              ((#(G.cliqueFinset (t + 1)) : ℝ) * ((t : ℝ) ^ 2 - 1) -
                ((t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) / (#(G.cliqueFinset (t - 1)) : ℝ) -
                  (Fintype.card V : ℝ)) * (#(G.cliqueFinset t) : ℝ))
            = (#(G.cliqueFinset (t - 1)) : ℝ) *
                ((#(G.cliqueFinset (t + 1)) : ℝ) * ((t : ℝ) ^ 2 - 1)) -
              ((#(G.cliqueFinset (t - 1)) : ℝ) *
                  ((t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) / (#(G.cliqueFinset (t - 1)) : ℝ)) -
                (#(G.cliqueFinset (t - 1)) : ℝ) * (Fintype.card V : ℝ)) *
                (#(G.cliqueFinset t) : ℝ) := by ring
          _ = (#(G.cliqueFinset (t - 1)) : ℝ) *
                ((#(G.cliqueFinset (t + 1)) : ℝ) * ((t : ℝ) ^ 2 - 1)) -
              ((t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) -
                (#(G.cliqueFinset (t - 1)) : ℝ) * (Fintype.card V : ℝ)) *
                (#(G.cliqueFinset t) : ℝ) := by rw [mul_div_cancel₀ _ hk_tm1_ne]
          _ = (#(G.cliqueFinset (t - 1)) : ℝ) *
                ((Fintype.card V : ℝ) * (#(G.cliqueFinset t) : ℝ) +
                  ((t : ℝ) ^ 2 - 1) * (#(G.cliqueFinset (t + 1)) : ℝ)) -
              (t : ℝ) ^ 2 * (#(G.cliqueFinset t) : ℝ) ^ 2 := by ring
      rw [heq]
      linarith
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hk_tm1_pos).mp hdiff)
  exact hmul

/-- **Moon–Moser triangle inequality**: for every finite simple graph `G` on a nonempty vertex
type `V`, `(4 / 3) * k_2(G) ^ 2 / |V| - (|V| / 3) * k_2(G) ≤ k_3(G)`. -/
theorem moonMoser_triangle_ineq_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 0 < Fintype.card V) :
    (4 / 3 : ℝ) * (#(G.cliqueFinset 2) : ℝ) ^ 2 / (Fintype.card V : ℝ) -
        (Fintype.card V : ℝ) / 3 * (#(G.cliqueFinset 2) : ℝ) ≤
      (#(G.cliqueFinset 3) : ℝ) := by
  have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hV
  have hnat := moonMoser_clique_ineq_nat G (t := 2) (by decide)
  rw [show 2 - 1 = 1 by rfl, show 2 + 1 = 3 by rfl, card_cliqueFinset_one] at hnat
  have hreal : (4 : ℝ) * (#(G.cliqueFinset 2) : ℝ) ^ 2 ≤
      (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) * (#(G.cliqueFinset 2) : ℝ) + 3 * (#(G.cliqueFinset 3) : ℝ)) := by
    exact_mod_cast hnat
  rw [sub_le_iff_le_add]
  have hden : (0 : ℝ) < 3 * (Fintype.card V : ℝ) := by positivity
  have hmul : (4 : ℝ) * (#(G.cliqueFinset 2) : ℝ) ^ 2 ≤
      ((#(G.cliqueFinset 3) : ℝ) +
        (Fintype.card V : ℝ) / 3 * (#(G.cliqueFinset 2) : ℝ)) * (3 * (Fintype.card V : ℝ)) := by
    have hr : ((#(G.cliqueFinset 3) : ℝ) +
        (Fintype.card V : ℝ) / 3 * (#(G.cliqueFinset 2) : ℝ)) * (3 * (Fintype.card V : ℝ)) =
        (Fintype.card V : ℝ) *
          ((Fintype.card V : ℝ) * (#(G.cliqueFinset 2) : ℝ) +
            3 * (#(G.cliqueFinset 3) : ℝ)) := by ring
    rw [hr]
    exact hreal
  have hdiv := (div_le_iff₀ hden).mpr hmul
  have hlhs : (4 / 3 : ℝ) * (#(G.cliqueFinset 2) : ℝ) ^ 2 / (Fintype.card V : ℝ) =
      4 * (#(G.cliqueFinset 2) : ℝ) ^ 2 / (3 * (Fintype.card V : ℝ)) := by ring
  rwa [hlhs]

end MoonMoserInequalities

section Witnesses

/-- Nontrivial sharpness witness on `⊤ : SimpleGraph (Fin 4)`: exact clique counts and equality
in `moonMoser_clique_ineq_nat`, `moonMoser_clique_ineq_real` (for `t = 2, 3`), and
`moonMoser_triangle_ineq_real`. -/
theorem moonMoser_sharp_top_fin_four :
    #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 1) = 4 ∧
      #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) = 6 ∧
      #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3) = 4 ∧
      #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 4) = 1 ∧
      2 ^ 2 * #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) ^ 2 =
        #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 1) *
          (Fintype.card (Fin 4) * #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) +
            (2 ^ 2 - 1) * #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3)) ∧
      3 ^ 2 * #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3) ^ 2 =
        #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) *
          (Fintype.card (Fin 4) * #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3) +
            (3 ^ 2 - 1) * #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 4)) ∧
      ((1 : ℝ) / ((2 : ℝ) ^ 2 - 1)) *
          ((2 : ℝ) ^ 2 * (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) : ℝ) /
              (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 1) : ℝ) -
            (Fintype.card (Fin 4) : ℝ)) =
        (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3) : ℝ) /
          (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) : ℝ) ∧
      ((1 : ℝ) / ((3 : ℝ) ^ 2 - 1)) *
          ((3 : ℝ) ^ 2 * (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3) : ℝ) /
              (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) : ℝ) -
            (Fintype.card (Fin 4) : ℝ)) =
        (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 4) : ℝ) /
          (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3) : ℝ) ∧
      (4 / 3 : ℝ) * (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) : ℝ) ^ 2 /
          (Fintype.card (Fin 4) : ℝ) -
          (Fintype.card (Fin 4) : ℝ) / 3 * (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) : ℝ) =
        (#((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3) : ℝ) := by
  have h1 : #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 1) = 4 := by
    rw [card_cliqueFinset_top]; decide
  have h2 : #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 2) = 6 := by
    rw [card_cliqueFinset_top]; decide
  have h3 : #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 3) = 4 := by
    rw [card_cliqueFinset_top]; decide
  have h4 : #((⊤ : SimpleGraph (Fin 4)).cliqueFinset 4) = 1 := by
    rw [card_cliqueFinset_top]; decide
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [h1, h2, h3, Fintype.card_fin]; norm_num
  · simp only [h2, h3, h4, Fintype.card_fin]; norm_num
  · simp only [h1, h2, h3, Fintype.card_fin]; norm_num
  · simp only [h2, h3, h4, Fintype.card_fin]; norm_num
  · simp only [h2, h3, Fintype.card_fin]; norm_num

/-- Nontrivial sharpness witness on `turanGraph 6 3` (`K_{2,2,2}`): exact clique counts and
equality in `moonMoser_clique_ineq_nat`, `moonMoser_clique_ineq_real` (for `t = 2, 3`), and
`moonMoser_triangle_ineq_real`. -/
theorem moonMoser_sharp_turanGraph_six_three :
    #((turanGraph 6 3).cliqueFinset 1) = 6 ∧
      #((turanGraph 6 3).cliqueFinset 2) = 12 ∧
      #((turanGraph 6 3).cliqueFinset 3) = 8 ∧
      #((turanGraph 6 3).cliqueFinset 4) = 0 ∧
      2 ^ 2 * #((turanGraph 6 3).cliqueFinset 2) ^ 2 =
        #((turanGraph 6 3).cliqueFinset 1) *
          (Fintype.card (Fin 6) * #((turanGraph 6 3).cliqueFinset 2) +
            (2 ^ 2 - 1) * #((turanGraph 6 3).cliqueFinset 3)) ∧
      3 ^ 2 * #((turanGraph 6 3).cliqueFinset 3) ^ 2 =
        #((turanGraph 6 3).cliqueFinset 2) *
          (Fintype.card (Fin 6) * #((turanGraph 6 3).cliqueFinset 3) +
            (3 ^ 2 - 1) * #((turanGraph 6 3).cliqueFinset 4)) ∧
      ((1 : ℝ) / ((2 : ℝ) ^ 2 - 1)) *
          ((2 : ℝ) ^ 2 * (#((turanGraph 6 3).cliqueFinset 2) : ℝ) /
              (#((turanGraph 6 3).cliqueFinset 1) : ℝ) -
            (Fintype.card (Fin 6) : ℝ)) =
        (#((turanGraph 6 3).cliqueFinset 3) : ℝ) /
          (#((turanGraph 6 3).cliqueFinset 2) : ℝ) ∧
      ((1 : ℝ) / ((3 : ℝ) ^ 2 - 1)) *
          ((3 : ℝ) ^ 2 * (#((turanGraph 6 3).cliqueFinset 3) : ℝ) /
              (#((turanGraph 6 3).cliqueFinset 2) : ℝ) -
            (Fintype.card (Fin 6) : ℝ)) =
        (#((turanGraph 6 3).cliqueFinset 4) : ℝ) /
          (#((turanGraph 6 3).cliqueFinset 3) : ℝ) ∧
      (4 / 3 : ℝ) * (#((turanGraph 6 3).cliqueFinset 2) : ℝ) ^ 2 /
          (Fintype.card (Fin 6) : ℝ) -
          (Fintype.card (Fin 6) : ℝ) / 3 * (#((turanGraph 6 3).cliqueFinset 2) : ℝ) =
        (#((turanGraph 6 3).cliqueFinset 3) : ℝ) := by
  have h1 : #((turanGraph 6 3).cliqueFinset 1) = 6 := by
    rw [card_cliqueFinset_one, Fintype.card_fin]
  have h2 : #((turanGraph 6 3).cliqueFinset 2) = 12 := by decide
  have h3 : #((turanGraph 6 3).cliqueFinset 3) = 8 := by decide
  have h4 : #((turanGraph 6 3).cliqueFinset 4) = 0 := by
    rw [Finset.card_eq_zero, cliqueFinset_eq_empty_iff]
    exact turanGraph_cliqueFree (by decide)
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [h1, h2, h3, Fintype.card_fin]; norm_num
  · simp only [h2, h3, h4, Fintype.card_fin]; norm_num
  · simp only [h1, h2, h3, Fintype.card_fin]; norm_num
  · simp only [h2, h3, h4, Fintype.card_fin]; norm_num
  · simp only [h2, h3, Fintype.card_fin]; norm_num

/-- Strict-inequality witness on `K₄ - e` (`(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}`):
`k₁ = 4`, `k₂ = 5`, `k₃ = 2`, giving strict inequality in `moonMoser_clique_ineq_nat`,
`moonMoser_clique_ineq_real` (`t = 2`), and `moonMoser_triangle_ineq_real`. -/
theorem moonMoser_strict_deleteEdge_fin_four :
    let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}
    #(G.cliqueFinset 1) = 4 ∧
      #(G.cliqueFinset 2) = 5 ∧
      #(G.cliqueFinset 3) = 2 ∧
      2 ^ 2 * #(G.cliqueFinset 2) ^ 2 <
        #(G.cliqueFinset 1) *
          (Fintype.card (Fin 4) * #(G.cliqueFinset 2) + (2 ^ 2 - 1) * #(G.cliqueFinset 3)) ∧
      ((1 : ℝ) / ((2 : ℝ) ^ 2 - 1)) *
          ((2 : ℝ) ^ 2 * (#(G.cliqueFinset 2) : ℝ) / (#(G.cliqueFinset 1) : ℝ) -
            (Fintype.card (Fin 4) : ℝ)) <
        (#(G.cliqueFinset 3) : ℝ) / (#(G.cliqueFinset 2) : ℝ) ∧
      (4 / 3 : ℝ) * (#(G.cliqueFinset 2) : ℝ) ^ 2 / (Fintype.card (Fin 4) : ℝ) -
          (Fintype.card (Fin 4) : ℝ) / 3 * (#(G.cliqueFinset 2) : ℝ) <
        (#(G.cliqueFinset 3) : ℝ) := by
  intro G
  have h1 : #(G.cliqueFinset 1) = 4 := by
    rw [card_cliqueFinset_one, Fintype.card_fin]
  have h2 : #(G.cliqueFinset 2) = 5 := by decide
  have h3 : #(G.cliqueFinset 3) = 2 := by decide
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · simp only [h1, h2, h3, Fintype.card_fin]; norm_num
  · simp only [h1, h2, h3, Fintype.card_fin]; norm_num
  · simp only [h2, h3, Fintype.card_fin]; norm_num

end Witnesses

end PaperLib.SimpleGraph
