module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.MobiusLadder
public import PaperLib.Combinatorics.SimpleGraph.NicelyDistanceBalanced
public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.DistanceRegular.LocallyLinearClassification
import PaperLib.Combinatorics.SimpleGraph.CubicTriangleFree

/-!
# Diameter-Two Regular Nicely Distance-Balanced Graph Families of Index Three

This module establishes regularity, connectedness, diameter `2`, and nice distance balance with
index `γ = 3` (`IsNicelyDistanceBalancedWith 3`) for all five canonical families in Kutnar and
Miklavič's diameter-`2` classification:

1. the Petersen graph `SimpleGraph.petersenGraph` (`3`-regular, `10` vertices);
2. the complement of the Petersen graph `SimpleGraph.petersenGraphᶜ` (`6`-regular, `10` vertices,
   strongly regular with parameters `(10, 6, 3, 4)`);
3. the complete equipartite graphs $K_{t \times 3}$ (`SimpleGraph.completeEquipartiteGraph t 3`
   for `2 ≤ t`, `(3 * (t - 1))`-regular on `3 * t` vertices);
4. the eight-vertex Möbius ladder $M_8$ (`SimpleGraph.mobiusLadderGraph 4`, `3`-regular);
5. the `9`-vertex Paley graph `FiniteField.paleyGraph (GaloisField 3 2) _` (`4`-regular,
   isomorphic to the `3 × 3` rook graph `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))`).

The converse classification theorem appears in the companion module
`PaperLib.Combinatorics.SimpleGraph.DiameterTwoClassification`.

All theorems in this module hold under standard Lean axioms.

## Main declarations

- `SimpleGraph.isNicelyDistanceBalancedWith_petersenGraph`,
  `SimpleGraph.ndbIndex_petersenGraph`
- `SimpleGraph.isRegularOfDegree_petersenGraph_compl`,
  `SimpleGraph.isSRGWith_petersenGraph_compl`,
  `SimpleGraph.connected_petersenGraph_compl`,
  `SimpleGraph.diam_petersenGraph_compl`,
  `SimpleGraph.isNicelyDistanceBalancedWith_petersenGraph_compl`,
  `SimpleGraph.ndbIndex_petersenGraph_compl`
- `SimpleGraph.isRegularOfDegree_completeEquipartiteGraph_three`,
  `SimpleGraph.connected_completeEquipartiteGraph_three`,
  `SimpleGraph.diam_completeEquipartiteGraph_three`,
  `SimpleGraph.isEdgeRegularWith_completeEquipartiteGraph_three`,
  `SimpleGraph.isNicelyDistanceBalancedWith_completeEquipartiteGraph_three`,
  `SimpleGraph.ndbIndex_completeEquipartiteGraph_three`
- `SimpleGraph.isNicelyDistanceBalancedWith_mobiusLadderGraph_four`,
  `SimpleGraph.ndbIndex_mobiusLadderGraph_four`
- `SimpleGraph.instFintypeGaloisField`, `SimpleGraph.card_galoisField_three_two`,
  `SimpleGraph.card_galoisField_three_two_mod_four`,
  `SimpleGraph.instDecidableRelPaleyGraphNineAdj`,
  `SimpleGraph.nonempty_iso_top_boxProd_top_paleyGraph_of_card_eq_nine`,
  `SimpleGraph.nonempty_iso_top_boxProd_top_paleyGraph_nine`,
  `SimpleGraph.isRegularOfDegree_paleyGraph_nine`,
  `SimpleGraph.connected_paleyGraph_nine`, `SimpleGraph.diam_paleyGraph_nine`,
  `SimpleGraph.isNicelyDistanceBalancedWith_paleyGraph_nine`,
  `SimpleGraph.ndbIndex_paleyGraph_nine`

## References

* Blas Fernandez, Štefko Miklavič, Safet Penjić, *On certain regular nicely distance-balanced
  graphs*, arXiv:2105.10655 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 0. Private Diameter Helper -/

private lemma iso_ediam_le {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    G.ediam ≤ H.ediam :=
  ediam_le_of_edist_le fun u v ↦ (φ.edist_eq u v).symm.trans_le edist_le_ediam

private lemma iso_diam_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    G.diam = H.diam := by
  rw [SimpleGraph.diam, SimpleGraph.diam, le_antisymm (iso_ediam_le φ) (iso_ediam_le φ.symm)]

/-! ### 1. Positive Realizations of the Five Canonical Families (`γ = 3`) -/

section PetersenRealizations

/-- The Petersen graph `SimpleGraph.petersenGraph` is nicely distance-balanced with index `3`. -/
theorem isNicelyDistanceBalancedWith_petersenGraph :
    petersenGraph.IsNicelyDistanceBalancedWith 3 :=
  isNicelyDistanceBalancedWith_of_diam_eq_two_of_isEdgeRegularWith
    connected_petersenGraph diam_petersenGraph
    isSRGWith_petersenGraph.isEdgeRegularWith_of_nonempty

/-- The nice distance-balance index of `SimpleGraph.petersenGraph` is `3`. -/
@[simp]
theorem ndbIndex_petersenGraph : petersenGraph.ndbIndex = 3 :=
  isNicelyDistanceBalancedWith_petersenGraph.ndbIndex_eq

/-- The complement of the Petersen graph is `6`-regular. -/
theorem isRegularOfDegree_petersenGraph_compl : petersenGraphᶜ.IsRegularOfDegree 6 := by
  simpa using isSRGWith_petersenGraph.compl_is_regular

/-- The complement of the Petersen graph is strongly regular with parameters `(10, 6, 3, 4)`. -/
theorem isSRGWith_petersenGraph_compl : petersenGraphᶜ.IsSRGWith 10 6 3 4 := by
  simpa using isSRGWith_petersenGraph.compl

private lemma ediam_petersenGraph_compl : petersenGraphᶜ.ediam = 2 := by
  have hne_top : petersenGraphᶜ ≠ ⊤ := fun h ↦ by
    have hadj : petersenGraphᶜ.Adj (0, false) (1, false) := h ▸ (top_adj _ _).mpr (by decide)
    exact (compl_adj _ _ _).mp hadj |>.2 (by decide)
  exact isSRGWith_petersenGraph_compl.ediam_eq_two hne_top (by decide)

/-- The complement of the Petersen graph is connected. -/
theorem connected_petersenGraph_compl : petersenGraphᶜ.Connected :=
  connected_iff_ediam_ne_top.mpr (by rw [ediam_petersenGraph_compl]; decide)

/-- The complement of the Petersen graph has diameter `2`. -/
@[simp]
theorem diam_petersenGraph_compl : petersenGraphᶜ.diam = 2 := by
  rw [SimpleGraph.diam, ediam_petersenGraph_compl]; rfl

/-- The complement of the Petersen graph is nicely distance-balanced with index `3`. -/
theorem isNicelyDistanceBalancedWith_petersenGraph_compl :
    petersenGraphᶜ.IsNicelyDistanceBalancedWith 3 := by
  have h := isNicelyDistanceBalancedWith_of_diam_eq_two_of_isEdgeRegularWith
    connected_petersenGraph_compl diam_petersenGraph_compl
    isSRGWith_petersenGraph_compl.isEdgeRegularWith_of_nonempty
  simpa using h

/-- The nice distance-balance index of `SimpleGraph.petersenGraphᶜ` is `3`. -/
@[simp]
theorem ndbIndex_petersenGraph_compl : petersenGraphᶜ.ndbIndex = 3 :=
  isNicelyDistanceBalancedWith_petersenGraph_compl.ndbIndex_eq

end PetersenRealizations

section CompleteEquipartiteAndMobius

/-- The complete equipartite graph `completeEquipartiteGraph t 3` is `(3 * (t - 1))`-regular. -/
theorem isRegularOfDegree_completeEquipartiteGraph_three {t : ℕ} :
    (completeEquipartiteGraph t 3).IsRegularOfDegree (3 * (t - 1)) := by
  intro v
  rw [degree_completeEquipartiteGraph, mul_comm]

/-- For `2 ≤ t`, `completeEquipartiteGraph t 3` is connected. -/
theorem connected_completeEquipartiteGraph_three {t : ℕ} (ht : 2 ≤ t) :
    (completeEquipartiteGraph t 3).Connected := by
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have : Nonempty (Fin t × Fin 3) := ⟨(i₀, 0)⟩
  refine Connected.mk fun u v ↦ ?_
  by_cases huv : u.1 = v.1
  · let k : Fin t := if u.1 = i₀ then i₁ else i₀
    have hku : u.1 ≠ k := by
      dsimp only [k]
      split_ifs with h
      · exact h ▸ hi01
      · exact h
    have hkv : k ≠ v.1 := huv ▸ hku.symm
    have h1 : (completeEquipartiteGraph t 3).Adj u (k, 0) :=
      completeEquipartiteGraph_adj.mpr hku
    have h2 : (completeEquipartiteGraph t 3).Adj (k, 0) v :=
      completeEquipartiteGraph_adj.mpr hkv
    exact h1.reachable.trans h2.reachable
  · exact (completeEquipartiteGraph_adj.mpr huv).reachable

private lemma ediam_completeEquipartiteGraph_three {t : ℕ} (ht : 2 ≤ t) :
    (completeEquipartiteGraph t 3).ediam = 2 := by
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hed_le : (completeEquipartiteGraph t 3).ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
    by_cases huv : u.1 = v.1
    · let k : Fin t := if u.1 = i₀ then i₁ else i₀
      have hku : u.1 ≠ k := by
        dsimp only [k]
        split_ifs with h
        · exact h ▸ hi01
        · exact h
      have h1 : (completeEquipartiteGraph t 3).Adj u (k, 0) :=
        completeEquipartiteGraph_adj.mpr hku
      have h2 : (completeEquipartiteGraph t 3).Adj (k, 0) v :=
        completeEquipartiteGraph_adj.mpr (huv ▸ hku.symm)
      exact ((completeEquipartiteGraph t 3).edist_triangle (v := (k, 0))).trans_eq
        (by rw [edist_eq_one_iff_adj.mpr h1, edist_eq_one_iff_adj.mpr h2]; rfl)
    · exact (edist_eq_one_iff_adj.mpr (completeEquipartiteGraph_adj.mpr huv)).le.trans (by decide)
  have hgt : (1 : ℕ∞) < (completeEquipartiteGraph t 3).edist (i₀, (0 : Fin 3)) (i₀, 1) := by
    have hne : (i₀, (0 : Fin 3)) ≠ (i₀, 1) := fun h ↦ by cases h
    have hna : ¬ (completeEquipartiteGraph t 3).Adj (i₀, (0 : Fin 3)) (i₀, 1) := by
      rw [completeEquipartiteGraph_adj]
      exact not_not.mpr rfl
    cases hd : (completeEquipartiteGraph t 3).edist (i₀, (0 : Fin 3)) (i₀, 1) with
    | top => decide
    | coe n =>
      have hn0 : n ≠ 0 := fun hn ↦ hne (edist_eq_zero_iff.mp (by rw [hd, hn]; rfl))
      have hn1 : n ≠ 1 := fun hn ↦ hna (edist_eq_one_iff_adj.mp (by rw [hd, hn]; rfl))
      exact_mod_cast (by omega : 1 < n)
  have hle2 : (completeEquipartiteGraph t 3).edist (i₀, (0 : Fin 3)) (i₀, 1) ≤ 2 :=
    edist_le_ediam.trans hed_le
  cases hd : (completeEquipartiteGraph t 3).edist (i₀, (0 : Fin 3)) (i₀, 1) with
  | top => simp [hd] at hle2
  | coe n =>
    rw [hd] at hgt hle2
    have hn1 : 1 < n := Nat.cast_lt.mp hgt
    have hn2 : n ≤ 2 := Nat.cast_le.mp hle2
    have hn_eq : n = 2 := by omega
    refine le_antisymm hed_le ?_
    calc (2 : ℕ∞) = (completeEquipartiteGraph t 3).edist (i₀, (0 : Fin 3)) (i₀, 1) := by
          rw [hd, hn_eq]; rfl
      _ ≤ (completeEquipartiteGraph t 3).ediam := edist_le_ediam

/-- For `2 ≤ t`, `completeEquipartiteGraph t 3` has diameter `2`. -/
theorem diam_completeEquipartiteGraph_three {t : ℕ} (ht : 2 ≤ t) :
    (completeEquipartiteGraph t 3).diam = 2 := by
  rw [SimpleGraph.diam, ediam_completeEquipartiteGraph_three ht]; rfl

/-- For `2 ≤ t`, `completeEquipartiteGraph t 3` is `(3 * t, 3 * (t - 1), 3 * (t - 1) - 3)`
edge-regular. -/
theorem isEdgeRegularWith_completeEquipartiteGraph_three {t : ℕ} (ht : 2 ≤ t) :
    (completeEquipartiteGraph t 3).IsEdgeRegularWith (3 * t) (3 * (t - 1))
      (3 * (t - 1) - 3) := by
  refine ⟨?_, by omega, isRegularOfDegree_completeEquipartiteGraph_three, fun u v huv ↦ ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  · rw [completeEquipartiteGraph_adj] at huv
    rw [← (completeEquipartiteGraph t 3).card_neighborFinset_inter_eq_card_commonNeighbors u v]
    have heq : (completeEquipartiteGraph t 3).neighborFinset u ∩
        (completeEquipartiteGraph t 3).neighborFinset v =
        (Finset.univ \ {u.1, v.1}) ×ˢ (Finset.univ : Finset (Fin 3)) := by
      ext z
      simp only [Finset.mem_inter, mem_neighborFinset, completeEquipartiteGraph_adj,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, and_true, not_or]
      exact ⟨fun ⟨hzu, hzv⟩ ↦ ⟨Ne.symm hzu, Ne.symm hzv⟩,
        fun ⟨huz, hvz⟩ ↦ ⟨Ne.symm huz, Ne.symm hvz⟩⟩
    rw [heq, Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin,
      Finset.card_pair huv]
    omega

/-- For `2 ≤ t`, `completeEquipartiteGraph t 3` is nicely distance-balanced with index `3`. -/
theorem isNicelyDistanceBalancedWith_completeEquipartiteGraph_three {t : ℕ} (ht : 2 ≤ t) :
    (completeEquipartiteGraph t 3).IsNicelyDistanceBalancedWith 3 := by
  have h := isNicelyDistanceBalancedWith_of_diam_eq_two_of_isEdgeRegularWith
    (connected_completeEquipartiteGraph_three ht) (diam_completeEquipartiteGraph_three ht)
    (isEdgeRegularWith_completeEquipartiteGraph_three ht)
  rwa [show 3 * (t - 1) - (3 * (t - 1) - 3) = 3 by omega] at h

/-- For `2 ≤ t`, `completeEquipartiteGraph t 3` has nice distance-balance index `3`. -/
theorem ndbIndex_completeEquipartiteGraph_three {t : ℕ} (ht : 2 ≤ t) :
    (completeEquipartiteGraph t 3).ndbIndex = 3 :=
  (isNicelyDistanceBalancedWith_completeEquipartiteGraph_three ht).ndbIndex_eq

/-- The eight-vertex Möbius ladder `mobiusLadderGraph 4` is nicely distance-balanced with index
`3`. -/
theorem isNicelyDistanceBalancedWith_mobiusLadderGraph_four :
    (mobiusLadderGraph 4).IsNicelyDistanceBalancedWith 3 :=
  isNicelyDistanceBalancedWith_of_diam_eq_two_of_isEdgeRegularWith
    (connected_mobiusLadderGraph (n := 4) (by decide)) diam_mobiusLadderGraph_four
    isEdgeRegularWith_mobiusLadderGraph_four

/-- The nice distance-balance index of `mobiusLadderGraph 4` is `3`. -/
@[simp]
theorem ndbIndex_mobiusLadderGraph_four : (mobiusLadderGraph 4).ndbIndex = 3 :=
  isNicelyDistanceBalancedWith_mobiusLadderGraph_four.ndbIndex_eq

end CompleteEquipartiteAndMobius

section PaleyNine

/-- Canonical `Fintype` structure on `GaloisField p n` derived from its `Finite` instance. -/
noncomputable scoped instance instFintypeGaloisField (p n : ℕ) [Fact p.Prime] :
    Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

/-- The Galois field of order `3^2` has `Fintype.card (GaloisField 3 2) = 9`. -/
theorem card_galoisField_three_two :
    Fintype.card (GaloisField 3 2) = 9 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]
  norm_num

/-- `Fintype.card (GaloisField 3 2) % 4 = 1`. -/
theorem card_galoisField_three_two_mod_four :
    Fintype.card (GaloisField 3 2) % 4 = 1 := by
  rw [card_galoisField_three_two]

/-- Classical decidability of adjacency in the `9`-vertex Paley graph over `GaloisField 3 2`. -/
noncomputable scoped instance instDecidableRelPaleyGraphNineAdj :
    DecidableRel (FiniteField.paleyGraph (GaloisField 3 2)
      card_galoisField_three_two_mod_four).Adj :=
  Classical.decRel _

private lemma fin_three_cast_sub {F : Type*} [Field F] (h3 : (3 : F) = 0) (a b : Fin 3) :
    ((a : ℕ) : F) - ((b : ℕ) : F) = (((a - b : Fin 3) : ℕ) : F) := by
  fin_cases a <;> fin_cases b <;> dsimp
  · ring
  · linear_combination -h3
  · linear_combination -h3
  · ring
  · ring
  · linear_combination -h3
  · ring
  · ring
  · ring

private lemma exists_sq_eq_neg_one_of_card_eq_nine {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 9) : ∃ α : F, α ^ 2 = -1 := by
  classical
  have hcard_u : Fintype.card Fˣ = 8 := by rw [Fintype.card_units, hF]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 8 := (orderOf_eq_card_of_forall_mem_zpowers hg).trans (by
    rw [Nat.card_eq_fintype_card, hcard_u])
  have hg4_ne : (g : F) ^ 4 ≠ 1 := by
    intro h
    have hgu : g ^ 4 = 1 := Units.ext (by simpa using h)
    have hdvd : 8 ∣ 4 := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hgu
    omega
  have hg8 : (g : F) ^ 8 = 1 := by
    have h1 : g ^ 8 = 1 := hcard_u ▸ pow_card_eq_one
    simpa using congrArg Units.val h1
  have hsq : ((g : F) ^ 4) ^ 2 = 1 := by
    calc ((g : F) ^ 4) ^ 2 = (g : F) ^ 8 := by ring
      _ = 1 := hg8
  exact ⟨(g : F) ^ 2, by
    calc ((g : F) ^ 2) ^ 2 = (g : F) ^ 4 := by ring
      _ = -1 := (sq_eq_one_iff.mp hsq).resolve_left hg4_ne⟩

/-- Every Paley graph on a finite field `F` of cardinality `9` is isomorphic to the `3 × 3` rook
graph `(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))`. -/
theorem nonempty_iso_top_boxProd_top_paleyGraph_of_card_eq_nine {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 9) :
    Nonempty (((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) ≃g
      FiniteField.paleyGraph F (by rw [hF])) := by
  classical
  have hchar : CharP F 3 := charP_of_card_eq_prime_pow (p := 3) (f := 2) (by rw [hF]; norm_num)
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2_ne : (2 : F) ≠ 0 := fun h ↦ one_ne_zero (α := F) (by linear_combination h3 - h)
  obtain ⟨α, hα⟩ := exists_sq_eq_neg_one_of_card_eq_nine hF
  let f : Fin 3 × Fin 3 → F := fun p ↦ ((p.1 : ℕ) : F) + ((p.2 : ℕ) : F) * α
  have hlin_zero : ∀ u v : F, (u = 0 ∨ u = 1 ∨ u = 2) → (v = 0 ∨ v = 1 ∨ v = 2) →
      u + v * α = 0 → u = 0 ∧ v = 0 := by
    intro u v hu hv heq
    have huv : u ^ 2 = -(v ^ 2) := by
      have h1 : u = -(v * α) := eq_neg_of_add_eq_zero_left heq
      calc u ^ 2 = (-(v * α)) ^ 2 := by rw [h1]
        _ = v ^ 2 * α ^ 2 := by ring
        _ = -(v ^ 2) := by rw [hα]; ring
    have hsq_cases : ∀ w : F, (w = 0 ∨ w = 1 ∨ w = 2) → w ^ 2 = 0 ∨ w ^ 2 = 1 := by
      rintro w (rfl | rfl | rfl)
      · exact Or.inl (by ring)
      · exact Or.inr (by ring)
      · exact Or.inr (by linear_combination h3)
    rcases hsq_cases u hu with hu0 | hu1 <;> rcases hsq_cases v hv with hv0 | hv1
    · exact ⟨sq_eq_zero_iff.mp hu0, sq_eq_zero_iff.mp hv0⟩
    · rw [hu0, hv1] at huv
      exact False.elim (one_ne_zero (neg_eq_zero.mp huv.symm))
    · rw [hu1, hv0, neg_zero] at huv
      exact False.elim (one_ne_zero (α := F) huv)
    · rw [hu1, hv1] at huv
      exact False.elim (h2_ne (by linear_combination huv))
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hsub : f (a₁ - a₂, b₁ - b₂) = 0 := by
      dsimp only [f] at heq ⊢
      rw [← fin_three_cast_sub h3 a₁ a₂, ← fin_three_cast_sub h3 b₁ b₂]
      linear_combination heq
    have hcases : ∀ c : Fin 3, ((c : ℕ) : F) = 0 ∨ ((c : ℕ) : F) = 1 ∨ ((c : ℕ) : F) = 2 := by
      intro c; fin_cases c <;> simp
    obtain ⟨ha, hb⟩ := hlin_zero _ _ (hcases (a₁ - a₂)) (hcases (b₁ - b₂)) hsub
    have hfin_zero : ∀ c : Fin 3, ((c : ℕ) : F) = 0 → c = 0 := fun c hc ↦ by
      fin_cases c
      · rfl
      · exact False.elim (by simp at hc)
      · exact False.elim (h2_ne (by simpa using hc))
    exact Prod.ext (sub_eq_zero.mp (hfin_zero _ ha)) (sub_eq_zero.mp (hfin_zero _ hb))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hF]⟩
  let e : Fin 3 × Fin 3 ≃ F := Equiv.ofBijective f hf_bij
  have hsq_iff : ∀ a b : Fin 3, IsSquare (f (a, b)) ↔ a = 0 ∨ b = 0 := by
    intro a b
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨⟨x, y⟩, hxy⟩ := hf_bij.2 r
      rw [← hxy] at hr
      have hsq_form : f (a, b) = (f (x, y)) ^ 2 := by simpa [sq] using hr
      have hcalc : (f (x, y)) ^ 2 =
          (((x : ℕ) : F) ^ 2 - ((y : ℕ) : F) ^ 2) + (2 * ((x : ℕ) : F) * ((y : ℕ) : F)) * α := by
        dsimp only [f]
        linear_combination (((y : ℕ) : F) ^ 2) * hα
      rw [hcalc] at hsq_form
      have hfin : ∃ a' b' : Fin 3, (a' = 0 ∨ b' = 0) ∧
          (((x : ℕ) : F) ^ 2 - ((y : ℕ) : F) ^ 2) +
            (2 * ((x : ℕ) : F) * ((y : ℕ) : F)) * α = f (a', b') := by
        fin_cases x <;> fin_cases y
        · exact ⟨0, 0, Or.inl rfl, by dsimp [f]; norm_num⟩
        · exact ⟨2, 0, Or.inr rfl, by dsimp [f]; norm_num; linear_combination -h3⟩
        · exact ⟨2, 0, Or.inr rfl, by dsimp [f]; norm_num; linear_combination -2 * h3⟩
        · exact ⟨1, 0, Or.inr rfl, by dsimp [f]; norm_num⟩
        · exact ⟨0, 2, Or.inl rfl, by dsimp [f]; norm_num⟩
        · exact ⟨0, 1, Or.inl rfl, by dsimp [f]; norm_num; linear_combination (-1 + α) * h3⟩
        · exact ⟨1, 0, Or.inr rfl, by dsimp [f]; norm_num; linear_combination h3⟩
        · exact ⟨0, 1, Or.inl rfl, by dsimp [f]; norm_num; linear_combination (1 + α) * h3⟩
        · exact ⟨0, 2, Or.inl rfl, by
            dsimp [f]; rw [Nat.cast_zero]; linear_combination (2 * α) * h3⟩
      obtain ⟨a', b', hor, heq'⟩ := hfin
      have hp : (a, b) = (a', b') := hf_inj (hsq_form.trans heq')
      cases hp
      exact hor
    · rintro (rfl | rfl)
      · fin_cases b
        · exact ⟨0, by dsimp [f]; norm_num⟩
        · exact ⟨1 - α, by dsimp [f]; norm_num; linear_combination α * h3 - hα⟩
        · exact ⟨1 + α, by dsimp [f]; norm_num; linear_combination -hα⟩
      · fin_cases a
        · exact ⟨0, by dsimp [f]; norm_num⟩
        · exact ⟨1, by dsimp [f]; norm_num⟩
        · exact ⟨α, by dsimp [f]; norm_num; linear_combination h3 - hα⟩
  refine ⟨⟨e, ?_⟩⟩
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  change (FiniteField.paleyGraph F _).Adj (f (a₁, b₁)) (f (a₂, b₂)) ↔
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Adj (a₁, b₁) (a₂, b₂)
  rw [FiniteField.paleyGraph_adj_iff, boxProd_adj, top_adj, top_adj, hf_inj.ne_iff]
  have hdiff : f (a₁, b₁) - f (a₂, b₂) = f (a₁ - a₂, b₁ - b₂) := by
    dsimp only [f]
    rw [← fin_three_cast_sub h3 a₁ a₂, ← fin_three_cast_sub h3 b₁ b₂]
    ring
  rw [hdiff, hsq_iff, sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact Or.inr ⟨fun hb ↦ hne (Prod.ext h hb), h⟩
    · exact Or.inl ⟨fun ha ↦ hne (Prod.ext ha h), h⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨fun h ↦ ha (congrArg Prod.fst h), Or.inr hb⟩
    · exact ⟨fun h ↦ hb (congrArg Prod.snd h), Or.inl ha⟩

/-- The `9`-vertex Paley graph over `GaloisField 3 2` is isomorphic to the `3 × 3` rook graph
`(⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))`. -/
theorem nonempty_iso_top_boxProd_top_paleyGraph_nine :
    Nonempty (((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))) ≃g
      FiniteField.paleyGraph (GaloisField 3 2) card_galoisField_three_two_mod_four) :=
  nonempty_iso_top_boxProd_top_paleyGraph_of_card_eq_nine card_galoisField_three_two

/-- The `9`-vertex Paley graph over `GaloisField 3 2` is `4`-regular. -/
theorem isRegularOfDegree_paleyGraph_nine :
    (FiniteField.paleyGraph (GaloisField 3 2)
      card_galoisField_three_two_mod_four).IsRegularOfDegree 4 := by
  obtain ⟨φ⟩ := nonempty_iso_top_boxProd_top_paleyGraph_nine
  exact (φ.isEdgeRegularWith_iff.mp isEdgeRegularWith_top_boxProd_top_fin_three).regular

/-- The `9`-vertex Paley graph over `GaloisField 3 2` is connected. -/
theorem connected_paleyGraph_nine :
    (FiniteField.paleyGraph (GaloisField 3 2) card_galoisField_three_two_mod_four).Connected := by
  obtain ⟨φ⟩ := nonempty_iso_top_boxProd_top_paleyGraph_nine
  exact φ.connected_iff.mp connected_top_boxProd_top_fin_three

/-- The `9`-vertex Paley graph over `GaloisField 3 2` has diameter `2`. -/
@[simp]
theorem diam_paleyGraph_nine :
    (FiniteField.paleyGraph (GaloisField 3 2) card_galoisField_three_two_mod_four).diam = 2 := by
  obtain ⟨φ⟩ := nonempty_iso_top_boxProd_top_paleyGraph_nine
  exact (iso_diam_eq φ).symm.trans diam_top_boxProd_top_fin_three

/-- The `9`-vertex Paley graph over `GaloisField 3 2` is nicely distance-balanced with index
`3`. -/
theorem isNicelyDistanceBalancedWith_paleyGraph_nine :
    (FiniteField.paleyGraph (GaloisField 3 2)
      card_galoisField_three_two_mod_four).IsNicelyDistanceBalancedWith 3 := by
  classical
  obtain ⟨φ⟩ := nonempty_iso_top_boxProd_top_paleyGraph_nine
  have her := φ.isEdgeRegularWith_iff.mp isEdgeRegularWith_top_boxProd_top_fin_three
  exact isNicelyDistanceBalancedWith_of_diam_eq_two_of_isEdgeRegularWith
    connected_paleyGraph_nine diam_paleyGraph_nine her

/-- The nice distance-balance index of the `9`-vertex Paley graph over `GaloisField 3 2` is `3`.
-/
@[simp]
theorem ndbIndex_paleyGraph_nine :
    (FiniteField.paleyGraph (GaloisField 3 2) card_galoisField_three_two_mod_four).ndbIndex = 3 :=
  isNicelyDistanceBalancedWith_paleyGraph_nine.ndbIndex_eq

end PaleyNine

end SimpleGraph
