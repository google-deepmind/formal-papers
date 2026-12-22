module

public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth

/-!
# Erdős's High-Girth High-Chromatic Theorem

This module proves Erdős's 1959 theorem establishing the existence of finite simple graphs with
arbitrarily large girth and simultaneously arbitrarily small independence ratio—hence arbitrarily
large chromatic number—by combining quantitative Bernoulli random-graph short-cycle and
independent-set expectation bounds with short-cycle vertex-transversal alteration:

1. **High extended girth and small independence ratio**:
   `SimpleGraph.exists_egirth_ge_and_mul_indepNum_lt` constructs, for every `g : ℕ` and every
   `k : ℕ` with `1 ≤ k`, a nonempty finite vertex set `Fin n` (`1 ≤ n`) and a simple graph
   `G : SimpleGraph (Fin n)` with `(g : ℕ∞) ≤ G.egirth` and `k * G.indepNum < n`.
2. **High extended girth, non-colorability, and chromatic number**:
   `SimpleGraph.exists_egirth_ge_and_not_colorable` and
   `SimpleGraph.exists_egirth_ge_and_chromaticNumber_ge` deduce the existence of finite simple
   graphs of extended girth at least `g` that are not `k`-colorable, respectively have chromatic
   number at least `k`, for all `g k : ℕ`.
3. **Non-acyclic finite girth and triangle-free high-chromatic corollaries**:
   `SimpleGraph.exists_not_isAcyclic_and_girth_ge_and_chromaticNumber_ge` upgrades the extended
   girth bound to a non-acyclic finite graph `G : SimpleGraph (Fin n)` with `g ≤ G.girth` and
   `(k : ℕ∞) ≤ G.chromaticNumber`, and
   `SimpleGraph.exists_cliqueFree_three_and_chromaticNumber_ge` specializes `g = 4` to obtain
   triangle-free finite simple graphs of arbitrarily large chromatic number.

## Main declarations

- `SimpleGraph.exists_egirth_ge_and_mul_indepNum_lt`: existence of a nonempty finite simple graph
  `G : SimpleGraph (Fin n)` (`1 ≤ n`) with `(g : ℕ∞) ≤ G.egirth` and `k * G.indepNum < n` for
  `1 ≤ k`.
- `SimpleGraph.exists_egirth_ge_and_not_colorable`: existence of a nonempty finite simple graph
  `G : SimpleGraph (Fin n)` (`1 ≤ n`) with `(g : ℕ∞) ≤ G.egirth` and `¬ G.Colorable k`.
- `SimpleGraph.exists_egirth_ge_and_chromaticNumber_ge`: existence of a finite simple graph
  `G : SimpleGraph (Fin n)` with `(g : ℕ∞) ≤ G.egirth` and `(k : ℕ∞) ≤ G.chromaticNumber`.
- `SimpleGraph.exists_not_isAcyclic_and_girth_ge_and_chromaticNumber_ge`: existence of a
  non-acyclic finite simple graph `G : SimpleGraph (Fin n)` with `g ≤ G.girth` and
  `(k : ℕ∞) ≤ G.chromaticNumber`.
- `SimpleGraph.exists_cliqueFree_three_and_chromaticNumber_ge`: existence of a triangle-free finite
  simple graph `G : SimpleGraph (Fin n)` with `(k : ℕ∞) ≤ G.chromaticNumber`.

## References

* Hao Pan, Li-Lu Zhao, *Clique Numbers of Graphs and Irreducible Exact m-Covers of Z*,
  arXiv:0804.0901 (2008) (source licensed under CC BY 3.0).
-/

public section

namespace SimpleGraph

/-- **Erdős's high-girth small-independence-ratio theorem**: for every `g : ℕ` and every `k : ℕ`
with `1 ≤ k`, there exist `n : ℕ` with `1 ≤ n` and a simple graph `G : SimpleGraph (Fin n)` whose
extended girth is at least `g` and whose independence number satisfies `k * G.indepNum < n`. -/
theorem exists_egirth_ge_and_mul_indepNum_lt (g : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      1 ≤ n ∧ (g : ℕ∞) ≤ G.egirth ∧ k * G.indepNum < n := by
  let g' : ℕ := max g 3
  obtain ⟨n₀, a, G₀, U, hn₀, ha, hU, h2U, h2ka, hind₀⟩ :=
    exists_shortCycle_transversal_and_indepSetFree (le_max_right g 3) hk
  let S : Set (Fin n₀) := (U : Set (Fin n₀))ᶜ
  let n : ℕ := Fintype.card S
  let e : S ≃ Fin n := Fintype.equivFin S
  let G : SimpleGraph (Fin n) := (G₀.induce S).comap e.symm
  let φ : G ≃g G₀.induce S := Iso.comap e.symm (G₀.induce S)
  have hU_card : Fintype.card (U : Set (Fin n₀)) = U.card := by
    rw [← Set.toFinset_card, Finset.toFinset_coe]
  have hn_eq : n = n₀ - U.card := by
    simp only [n, S, Fintype.card_compl_set, Fintype.card_fin, hU_card]
  have hn_pos : 1 ≤ n := by omega
  have hn₀_lt : n₀ < 2 * n := by omega
  have heg_ind : (g' : ℕ∞) ≤ (G₀.induce S).egirth :=
    le_egirth_induce_compl_of_forall_copy_cycleGraph fun m hm hmg f ↦
      ⟨⟨0, by omega⟩, Finset.mem_coe.mpr (hU m hm hmg f)⟩
  have heg : (g : ℕ∞) ≤ G.egirth :=
    (Nat.cast_le.mpr (le_max_left g 3)).trans (heg_ind.trans_eq φ.egirth_eq.symm)
  have hindG : G.IndepSetFree a := by
    intro t ht
    refine (hind₀.induce S) (t.map φ.toEquiv.toEmbedding)
      ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact φ.map_adj_iff.not.mpr (ht.isIndepSet hx hy (φ.injective.ne_iff.mp hne))
  have hind_le : G.indepNum ≤ a - 1 := IndepSetFree.indepNum_le (by omega) hindG
  have hk_ind : k * G.indepNum ≤ k * (a - 1) := Nat.mul_le_mul_left k hind_le
  rw [Nat.mul_assoc] at h2ka
  exact ⟨n, G, hn_pos, heg, by omega⟩

/-- For all `g k : ℕ`, there exist `n : ℕ` with `1 ≤ n` and a simple graph
`G : SimpleGraph (Fin n)` with `(g : ℕ∞) ≤ G.egirth` that is not `k`-colorable. -/
theorem exists_egirth_ge_and_not_colorable (g k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      1 ≤ n ∧ (g : ℕ∞) ≤ G.egirth ∧ ¬ G.Colorable k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, ⊥, le_rfl, isAcyclic_bot.egirth_eq_top ▸ le_top, ?_⟩
    rw [colorable_zero_iff]
    exact not_isEmpty_of_nonempty (Fin 1)
  · obtain ⟨n, G, hn, hg, hlt⟩ := exists_egirth_ge_and_mul_indepNum_lt g hk
    refine ⟨n, G, hn, hg, not_colorable_of_mul_indepNum_lt_natCard ?_⟩
    rwa [Nat.card_fin]

/-- **Erdős's high-girth high-chromatic theorem (extended-girth form)**: for all `g k : ℕ`, there
exist `n : ℕ` and a simple graph `G : SimpleGraph (Fin n)` satisfying `(g : ℕ∞) ≤ G.egirth` and
`(k : ℕ∞) ≤ G.chromaticNumber`. -/
theorem exists_egirth_ge_and_chromaticNumber_ge (g k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      (g : ℕ∞) ≤ G.egirth ∧ (k : ℕ∞) ≤ G.chromaticNumber := by
  rcases k with _ | m
  · exact ⟨0, ⊥, isAcyclic_bot.egirth_eq_top ▸ le_top, zero_le⟩
  · obtain ⟨n, G, -, hg, hnc⟩ := exists_egirth_ge_and_not_colorable g m
    have hlt : (m : ℕ∞) < G.chromaticNumber :=
      not_le.mp (chromaticNumber_le_iff_colorable.not.mpr hnc)
    refine ⟨n, G, hg, ?_⟩
    rw [Nat.cast_add_one]
    exact Order.add_one_le_of_lt hlt

/-- **Erdős's high-girth high-chromatic theorem (finite-girth form)**: for all `g k : ℕ`, there
exist `n : ℕ` and a non-acyclic simple graph `G : SimpleGraph (Fin n)` satisfying `g ≤ G.girth` and
`(k : ℕ∞) ≤ G.chromaticNumber`. -/
theorem exists_not_isAcyclic_and_girth_ge_and_chromaticNumber_ge (g k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ G.IsAcyclic ∧ g ≤ G.girth ∧ (k : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨n, G, hg, hχ⟩ := exists_egirth_ge_and_chromaticNumber_ge g (max k 3)
  have hχ3 : 3 ≤ G.chromaticNumber :=
    le_trans (by exact_mod_cast le_max_right k 3) hχ
  have hχk : (k : ℕ∞) ≤ G.chromaticNumber :=
    (Nat.cast_le.mpr (le_max_left k 3)).trans hχ
  exact ⟨n, G, not_isAcyclic_of_three_le_chromaticNumber hχ3,
    le_girth_of_le_egirth_of_three_le_chromaticNumber hg hχ3, hχk⟩

/-- For every `k : ℕ`, there exist `n : ℕ` and a triangle-free simple graph
`G : SimpleGraph (Fin n)` with `(k : ℕ∞) ≤ G.chromaticNumber`. -/
theorem exists_cliqueFree_three_and_chromaticNumber_ge (k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree 3 ∧ (k : ℕ∞) ≤ G.chromaticNumber := by
  obtain ⟨n, G, hg, hχ⟩ := exists_egirth_ge_and_chromaticNumber_ge 4 k
  have h34 : ((3 : ℕ) : ℕ∞) < ((4 : ℕ) : ℕ∞) := Nat.cast_lt.mpr (by decide)
  exact ⟨n, G, cliqueFree_of_lt_egirth (by decide) (h34.trans_le hg), hχ⟩

end SimpleGraph

end
