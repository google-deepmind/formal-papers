module

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.AvoidanceDefect
public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.LowCrossingPartition
public import PaperLib.Geometry.Convex.PolyhedralCutting.PlanarCutting
public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

/-!
# Pach--Rubin--Tardos Low-Avoidance-Defect Bipartite Extraction

This module proves Lemma 3.3 of Pach--Rubin--Tardos
(`PaperLib.SimpleGraph.exists_separated_avoidanceDefect_le_of_card_ge`),
extracting from any dense general-position geometric graph `(G, p)` on `V` two disjoint `m`-element
vertex subsets `A, B` with separated convex hulls, avoidance defect at most `ε * m^2`, and at
least `δ * m^2` crossing edges, whenever
`prtExtractionConst * m / (ε^4 * δ^5) ≤ |V|`.

The proof combines vertical-slab separated dense bipartite extraction
(`PaperLib.SimpleGraph.exists_separated_bipartite_dense_of_card_ge`), Matoušek's $O(\sqrt{r})$
low-crossing partition (`PaperLib.EuclideanGeometry.exists_lowCrossing_partition`), double counting
of line--convex-hull incidences across partition pairs, and an averaging / Markov argument.

## Main declarations

* `PaperLib.SimpleGraph.prtExtractionConst`, `PaperLib.SimpleGraph.prtExtractionConst_def`:
  explicit constant $18 (64 K_{\mathrm{cross}}^2 + 16 K_{\mathrm{cut}})$ in the vertex threshold.
* `PaperLib.SimpleGraph.exists_separated_avoidanceDefect_le_of_card_ge`: Pach--Rubin--Tardos
  separated low-avoidance-defect dense bipartite extraction theorem.

## References

* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.EuclideanGeometry PaperLib.EuclideanGeometry Finset
open scoped _root_.EuclideanGeometry

/-- Explicit universal constant in
`PaperLib.SimpleGraph.exists_separated_avoidanceDefect_le_of_card_ge`. -/
def prtExtractionConst : ℕ :=
  18 * (64 * PaperLib.EuclideanGeometry.lowCrossingConst ^ 2 + 16 * Convex.cuttingConst)

/-- Definitional expansion of `PaperLib.SimpleGraph.prtExtractionConst`. -/
theorem prtExtractionConst_def :
    prtExtractionConst =
      18 * (64 * PaperLib.EuclideanGeometry.lowCrossingConst ^ 2 + 16 * Convex.cuttingConst) := by
  rfl

noncomputable section AvoidanceExtraction

private lemma delta_lt_half_of_dense_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [inst : Fintype G.edgeSet] {δ : ℝ}
    (hG : δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ))
    (hn_pos : 0 < Fintype.card V) : δ < 1 / 2 := by
  classical
  have h2 : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
    rw [Subsingleton.elim inst G.fintypeEdgeSet]
    exact G.sum_degrees_eq_twice_card_edges
  have hdeg : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [← h2]
    exact (Finset.sum_le_sum fun v _ ↦
      Nat.le_pred_of_lt (G.degree_lt_card_verts v)).trans_eq (by simp)
  have hreal : (2 : ℝ) * G.edgeFinset.card < (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast (by
      rw [sq]
      refine lt_of_le_of_lt hdeg ?_
      rw [Nat.mul_sub_left_distrib, mul_one]
      exact Nat.sub_lt (Nat.mul_pos hn_pos hn_pos) hn_pos :
      2 * G.edgeFinset.card < Fintype.card V ^ 2)
  exact lt_of_mul_lt_mul_right (by linarith :
    δ * (Fintype.card V : ℝ) ^ 2 < 1 / 2 * (Fintype.card V : ℝ) ^ 2) (by positivity)

private lemma isInGeneralPositionSet_image {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2))
    (hp : EuclideanSpace.InGeneralPosition p) (X : Finset V) :
    PaperLib.EuclideanSpace.IsInGeneralPositionSet (X.image p) := by
  classical
  have hp_inj : Function.Injective p := hp.injective (by decide)
  rw [PaperLib.EuclideanSpace.isInGeneralPositionSet_iff]
  intro s hs hs_card
  let t : Finset V := X.filter (fun v ↦ p v ∈ s)
  have ht_img : t.image p = s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, t]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · obtain ⟨v, hvX, rfl⟩ := Finset.mem_image.mp (hs hx)
      exact ⟨v, ⟨hvX, hx⟩, rfl⟩
  have ht_card : t.card ≤ 2 + 1 := by
    rw [← Finset.card_image_of_injective t hp_inj, ht_img]
    exact hs_card
  have haf : AffineIndependent ℝ (fun v : t ↦ p v.val) := hp t ht_card
  have hpick (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ s) : ∃ v ∈ t, p v = x := by
    obtain ⟨v, hvX, hvx⟩ := Finset.mem_image.mp (hs hx)
    exact ⟨v, Finset.mem_filter.mpr ⟨hvX, hvx ▸ hx⟩, hvx⟩
  let f : s → t := fun x ↦
    ⟨(hpick x.val x.property).choose, (hpick x.val x.property).choose_spec.1⟩
  have hf_val (x : s) : p (f x).val = x.val := (hpick x.val x.property).choose_spec.2
  have hinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext ((hf_val x).symm.trans ((congrArg (fun v : t ↦ p v.val) hxy).trans (hf_val y)))
  have hcomp : (fun v : t ↦ p v.val) ∘ (⟨f, hinj⟩ : s ↪ t) = Subtype.val := by
    funext x
    exact hf_val x
  rw [← hcomp]
  exact haf.comp_embedding ⟨f, hinj⟩

private lemma sum_filter_powersetCard_two_lineMeets_le
    {r m : ℕ} (P Q : Fin r → Finset (EuclideanSpace ℝ (Fin 2)))
    (hP_card : ∀ i, (P i).card = m)
    (hQ_cross : ∀ {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}, a₁ ≠ a₂ →
      ((@Finset.filter _ (fun j : Fin r ↦ lineMeetsConvexHull a₁ a₂ (Q j))
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
        (lowCrossingConst : ℝ) * Real.sqrt r) :
    ∑ i : Fin r, ∑ j : Fin r,
      ((@Finset.filter _
        (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (Q j))
        (Classical.decPred _) ((P i).powersetCard 2)).card : ℝ) ≤
      (r : ℝ) * ((m : ℝ) ^ 2 / 2) * ((lowCrossingConst : ℝ) * Real.sqrt r) := by
  classical
  have h_inner (i : Fin r) :
      ∑ j : Fin r,
        ((@Finset.filter _
          (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (Q j))
          (Classical.decPred _) ((P i).powersetCard 2)).card : ℝ) ≤
        ((m : ℝ) ^ 2 / 2) * ((lowCrossingConst : ℝ) * Real.sqrt r) := by
    have hrewrite (j : Fin r) :
        ((@Finset.filter _
          (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (Q j))
          (Classical.decPred _) ((P i).powersetCard 2)).card : ℝ) =
          ∑ s ∈ (P i).powersetCard 2,
            (if ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (Q j)
              then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    have hs_le : ∀ s ∈ (P i).powersetCard 2,
        (∑ j : Fin r,
          if ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (Q j)
            then (1 : ℝ) else 0) ≤
          (lowCrossingConst : ℝ) * Real.sqrt r := by
      intro s hs
      obtain ⟨a₁, a₂, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      have hterm_eq (j : Fin r) :
          (if ∃ a b, ({a₁, a₂} : Finset _) = {a, b} ∧
              lineMeetsConvexHull a b (Q j)
            then (1 : ℝ) else 0) =
            (if lineMeetsConvexHull a₁ a₂ (Q j) then (1 : ℝ) else 0) := by
        refine if_congr ⟨?_, fun h ↦ ⟨a₁, a₂, rfl, h⟩⟩ rfl rfl
        rintro ⟨a, b, hab, hmeet⟩
        have ha1 : a₁ ∈ ({a, b} : Finset _) := hab ▸ Finset.mem_insert_self a₁ {a₂}
        have ha2 : a₂ ∈ ({a, b} : Finset _) :=
          hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
        rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
        · exact absurd rfl hne
        · exact hmeet
        · exact (lineMeetsConvexHull_comm a₂ a₁ (Q j)).mp hmeet
        · exact absurd rfl hne
      simp_rw [hterm_eq]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      convert hQ_cross hne
    have hsum_s :
        ∑ s ∈ (P i).powersetCard 2, ∑ j : Fin r,
          (if ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (Q j)
            then (1 : ℝ) else 0) ≤
          (((P i).powersetCard 2).card : ℝ) *
            ((lowCrossingConst : ℝ) * Real.sqrt r) := by
      calc ∑ s ∈ (P i).powersetCard 2, ∑ j : Fin r,
            (if ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (Q j)
              then (1 : ℝ) else 0)
          ≤ ∑ _s ∈ (P i).powersetCard 2,
              ((lowCrossingConst : ℝ) * Real.sqrt r) :=
            Finset.sum_le_sum hs_le
        _ = (((P i).powersetCard 2).card : ℝ) *
              ((lowCrossingConst : ℝ) * Real.sqrt r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_choose : (((P i).powersetCard 2).card : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
      rw [Finset.card_powersetCard, hP_card i, Nat.choose_two_right]
      have h2_nat : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      have h2_le : 2 * (m * (m - 1) / 2) ≤ m ^ 2 := by
        rw [h2_nat, sq]
        exact Nat.mul_le_mul_left m (Nat.sub_le m 1)
      have h2_real : (2 : ℝ) * ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast h2_le
      linarith
    exact hsum_s.trans (mul_le_mul_of_nonneg_right hcard_choose (by positivity))
  calc ∑ i : Fin r, ∑ j : Fin r,
        ((@Finset.filter _
          (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (Q j))
          (Classical.decPred _) ((P i).powersetCard 2)).card : ℝ)
      ≤ ∑ _i : Fin r,
          ((m : ℝ) ^ 2 / 2) * ((lowCrossingConst : ℝ) * Real.sqrt r) :=
        Finset.sum_le_sum fun i _ ↦ h_inner i
    _ = (r : ℝ) * ((m : ℝ) ^ 2 / 2) * ((lowCrossingConst : ℝ) * Real.sqrt r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Pach--Rubin--Tardos separated low-avoidance-defect extraction (Lemma 3.3)**:
any general-position geometric graph `(G, p)` on `V` with `δ * |V|^2 ≤ |E(G)|` and
`prtExtractionConst * m / (ε^4 * δ^5) ≤ |V|` contains disjoint `m`-element vertex subsets `A, B`
with separated convex hulls, `avoidanceDefect (A.image p) (B.image p) ≤ ε * m^2`, and at least
`δ * m^2` crossing edges. -/
theorem exists_separated_avoidanceDefect_le_of_card_ge
    {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (p : V → EuclideanSpace ℝ (Fin 2)) (hp : EuclideanSpace.InGeneralPosition p)
    {m : ℕ} (hm : 1 ≤ m) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hcard : (prtExtractionConst : ℝ) * m / (ε ^ 4 * δ ^ 5) ≤ (Fintype.card V : ℝ))
    (hG : δ * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ)) :
    ∃ A B : Finset V, Disjoint A B ∧ A.card = m ∧ B.card = m ∧
      AreSeparatedSets (A.image p) (B.image p) ∧
      (avoidanceDefect (A.image p) (B.image p) : ℝ) ≤ ε * (m : ℝ) ^ 2 ∧
      δ * (m : ℝ) ^ 2 ≤ (((A ×ˢ B).filter (fun e ↦ G.Adj e.1 e.2)).card : ℝ) := by
  classical
  obtain ⟨C_c, hCc_eq⟩ : ∃ C_c : ℕ, C_c = Convex.cuttingConst := ⟨_, rfl⟩
  obtain ⟨C_L, hCL_eq⟩ : ∃ C_L : ℕ, C_L = lowCrossingConst := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀_eq⟩ : ∃ M₀ : ℕ, M₀ = 64 * C_L ^ 2 + 16 * C_c := ⟨_, rfl⟩
  have hprt_eq : prtExtractionConst = 18 * M₀ := by
    rw [prtExtractionConst_def, hM₀_eq, hCL_eq, hCc_eq]
  have hC_c_ge : 1 ≤ C_c := by
    rw [hCc_eq, Convex.cuttingConst_def]
    norm_num
  have hC_L_ge : 1 ≤ C_L := by
    rw [hCL_eq, lowCrossingConst_def]
    norm_num
  have hM₀_ge : 1 ≤ M₀ := by rw [hM₀_eq]; omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hprt_pos : (0 : ℝ) < prtExtractionConst := by
    rw [hprt_eq]
    exact_mod_cast (by omega : 0 < 18 * M₀)
  have hn_real_pos : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) hcard
  have hn_pos : 0 < Fintype.card V := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hn_real_pos
    exact lt_irrefl 0 hn_real_pos
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_dense_pos G hG hn_pos
  have hδ_lt_one : δ < 1 := lt_trans hδ_half (by norm_num)
  have hε4_le_one : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1.le
  have hδ3_le_one : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ_lt_one.le
  have hε4δ5_le_δ2 : ε ^ 4 * δ ^ 5 ≤ δ ^ 2 := by
    calc ε ^ 4 * δ ^ 5 = (ε ^ 4 * δ ^ 3) * δ ^ 2 := by ring
      _ ≤ (1 * 1) * δ ^ 2 := by gcongr
      _ = δ ^ 2 := by ring
  have hprt_ge_64 : (64 : ℝ) ≤ (prtExtractionConst : ℝ) * m := by
    have h64_nat : 64 ≤ prtExtractionConst := by
      rw [hprt_eq]
      omega
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h64r : (64 : ℝ) ≤ prtExtractionConst := by exact_mod_cast h64_nat
    nlinarith only [hm1, h64r]
  have hcard64 : (64 : ℝ) / δ ^ 2 ≤ (Fintype.card V : ℝ) := by
    calc (64 : ℝ) / δ ^ 2
        ≤ (prtExtractionConst : ℝ) * m / δ ^ 2 := by gcongr
      _ ≤ (prtExtractionConst : ℝ) * m / (ε ^ 4 * δ ^ 5) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hε4δ5_le_δ2
      _ ≤ (Fintype.card V : ℝ) := hcard
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = Nat.ceil ((M₀ : ℝ) / (ε ^ 4 * δ ^ 4)) := ⟨_, rfl⟩
  obtain ⟨N, hN_eq_nat⟩ : ∃ N : ℕ, N = (r + C_c) * m := ⟨_, rfl⟩
  have hr_pos_real : (0 : ℝ) < (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) := by positivity
  have hr : 1 ≤ r := hr_eq ▸ Nat.one_le_ceil_iff.mpr hr_pos_real
  have hr_ge : (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) ≤ r := hr_eq ▸ Nat.le_ceil _
  have hr_lt : (r : ℝ) < (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) + 1 :=
    hr_eq ▸ Nat.ceil_lt_add_one hr_pos_real.le
  have hε4δ4_le_one : ε ^ 4 * δ ^ 4 ≤ 1 := by
    calc ε ^ 4 * δ ^ 4 ≤ 1 * 1 :=
        mul_le_mul hε4_le_one (pow_le_one₀ hδ.le hδ_lt_one.le) (by positivity) zero_le_one
      _ = 1 := by norm_num
  have h1Cc_le_M₀ : (1 : ℝ) + C_c ≤ M₀ := by
    exact_mod_cast (show 1 + C_c ≤ M₀ by rw [hM₀_eq]; omega)
  have h1Cc_le_div : (1 : ℝ) + C_c ≤ (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) :=
    h1Cc_le_M₀.trans (le_div_self (by positivity) (by positivity) hε4δ4_le_one)
  have hrCc_le : (r : ℝ) + C_c ≤ 3 * (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) := by
    have hnn : (0 : ℝ) ≤ (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) := by positivity
    have h3 : 3 * (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) = 3 * ((M₀ : ℝ) / (ε ^ 4 * δ ^ 4)) := by ring
    linarith only [hr_lt, h1Cc_le_div, hnn, h3]
  have hN_le_real : (N : ℝ) ≤ δ * (Fintype.card V : ℝ) / 6 := by
    have hN_eq : (N : ℝ) = ((r : ℝ) + C_c) * m := by
      rw [hN_eq_nat]
      push_cast
      ring
    calc (N : ℝ) = ((r : ℝ) + C_c) * m := hN_eq
      _ ≤ (3 * (M₀ : ℝ) / (ε ^ 4 * δ ^ 4)) * m := by gcongr
      _ = (δ / 6) * (((18 * M₀ : ℕ) : ℝ) * m / (ε ^ 4 * δ ^ 5)) := by
          push_cast; field_simp; ring
      _ = (δ / 6) * ((prtExtractionConst : ℝ) * m / (ε ^ 4 * δ ^ 5)) := by rw [hprt_eq]
      _ ≤ (δ / 6) * (Fintype.card V : ℝ) := by gcongr
      _ = δ * (Fintype.card V : ℝ) / 6 := by ring
  have hN_floor : N ≤ Nat.floor (δ * (Fintype.card V : ℝ) / 6) := Nat.le_floor hN_le_real
  obtain ⟨U, W, hUW_disj, hU_card, hW_card, hUW_sep, hUW_dense⟩ :=
    exists_separated_bipartite_dense_of_card_ge G p hp hδ hG hcard64 hN_floor
  have hp_inj : Function.Injective p := hp.injective (by decide)
  have hU_gp : PaperLib.EuclideanSpace.IsInGeneralPositionSet (U.image p) :=
    isInGeneralPositionSet_image p hp U
  have hW_gp : PaperLib.EuclideanSpace.IsInGeneralPositionSet (W.image p) :=
    isInGeneralPositionSet_image p hp W
  have hU_img_card : (r + Convex.cuttingConst) * m ≤ (U.image p).card := by
    rw [Finset.card_image_of_injective U hp_inj, hU_card, hN_eq_nat, hCc_eq]
  have hW_img_card : (r + Convex.cuttingConst) * m ≤ (W.image p).card := by
    rw [Finset.card_image_of_injective W hp_inj, hW_card, hN_eq_nat, hCc_eq]
  obtain ⟨partU, hpartU_sub, hpartU_disj, hpartU_cross⟩ :=
    exists_lowCrossing_partition (U.image p) hU_gp hr hm hU_img_card
  obtain ⟨partW, hpartW_sub, hpartW_disj, hpartW_cross⟩ :=
    exists_lowCrossing_partition (W.image p) hW_gp hr hm hW_img_card
  let Us : Fin r → Finset V := fun i ↦ U.filter (fun v ↦ p v ∈ partU i)
  let Ws : Fin r → Finset V := fun j ↦ W.filter (fun v ↦ p v ∈ partW j)
  have hUs_sub (i : Fin r) : Us i ⊆ U := Finset.filter_subset _ _
  have hWs_sub (j : Fin r) : Ws j ⊆ W := Finset.filter_subset _ _
  have hUs_img (i : Fin r) : (Us i).image p = partU i := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Us]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · obtain ⟨v, hvU, rfl⟩ := Finset.mem_image.mp ((hpartU_sub i).1 hx)
      exact ⟨v, ⟨hvU, hx⟩, rfl⟩
  have hWs_img (j : Fin r) : (Ws j).image p = partW j := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Ws]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · obtain ⟨v, hvW, rfl⟩ := Finset.mem_image.mp ((hpartW_sub j).1 hx)
      exact ⟨v, ⟨hvW, hx⟩, rfl⟩
  have hUs_card (i : Fin r) : (Us i).card = m := by
    rw [← Finset.card_image_of_injective (Us i) hp_inj, hUs_img i, (hpartU_sub i).2]
  have hWs_card (j : Fin r) : (Ws j).card = m := by
    rw [← Finset.card_image_of_injective (Ws j) hp_inj, hWs_img j, (hpartW_sub j).2]
  have hUs_disj : Pairwise fun i₁ i₂ ↦ Disjoint (Us i₁) (Us i₂) := fun i₁ i₂ hne ↦
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      Finset.disjoint_left.mp (hpartU_disj hne)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hWs_disj : Pairwise fun j₁ j₂ ↦ Disjoint (Ws j₁) (Ws j₂) := fun j₁ j₂ hne ↦
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      Finset.disjoint_left.mp (hpartW_disj hne)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  -- Total avoidance defect across all pairs (i, j)
  have hdefect_sum :
      ∑ ij : Fin r × Fin r, (avoidanceDefect (partU ij.1) (partW ij.2) : ℝ) ≤
        (C_L : ℝ) * (r : ℝ) * Real.sqrt r * (m : ℝ) ^ 2 := by
    have hsplit :
        ∑ ij : Fin r × Fin r, (avoidanceDefect (partU ij.1) (partW ij.2) : ℝ) =
          (∑ i : Fin r, ∑ j : Fin r,
            ((@Finset.filter _
              (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (partW j))
              (Classical.decPred _) ((partU i).powersetCard 2)).card : ℝ)) +
          (∑ j : Fin r, ∑ i : Fin r,
            ((@Finset.filter _
              (fun s ↦ ∃ a b, s = {a, b} ∧ lineMeetsConvexHull a b (partU i))
              (Classical.decPred _) ((partW j).powersetCard 2)).card : ℝ)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [avoidanceDefect_def, Nat.cast_add, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    rw [hsplit]
    have h1 := sum_filter_powersetCard_two_lineMeets_le partU partW
      (fun i ↦ (hpartU_sub i).2) (fun hne ↦ hpartW_cross hne)
    have h2 := sum_filter_powersetCard_two_lineMeets_le partW partU
      (fun j ↦ (hpartW_sub j).2) (fun hne ↦ hpartU_cross hne)
    calc _
        ≤ (r : ℝ) * ((m : ℝ) ^ 2 / 2) * ((lowCrossingConst : ℝ) * Real.sqrt r) +
            (r : ℝ) * ((m : ℝ) ^ 2 / 2) *
              ((lowCrossingConst : ℝ) * Real.sqrt r) := add_le_add h1 h2
      _ = (C_L : ℝ) * (r : ℝ) * Real.sqrt r * (m : ℝ) ^ 2 := by rw [hCL_eq]; ring
  obtain ⟨defPair, hdefPair_eq⟩ : ∃ defPair : Fin r × Fin r → ℝ,
      ∀ ij, defPair ij = (avoidanceDefect (partU ij.1) (partW ij.2) : ℝ) :=
    ⟨_, fun _ ↦ rfl⟩
  have hdefPair_nn : ∀ ij, 0 ≤ defPair ij := fun ij ↦ by
    rw [hdefPair_eq]
    exact Nat.cast_nonneg _
  have hdefect_sum' : ∑ ij : Fin r × Fin r, defPair ij ≤
      (C_L : ℝ) * (r : ℝ) * Real.sqrt r * (m : ℝ) ^ 2 := by
    simpa only [hdefPair_eq] using hdefect_sum
  -- Edge loss bound
  let U' : Finset V := Finset.univ.biUnion Us
  let W' : Finset V := Finset.univ.biUnion Ws
  have hU'_sub : U' ⊆ U := Finset.biUnion_subset.mpr fun i _ ↦ hUs_sub i
  have hW'_sub : W' ⊆ W := Finset.biUnion_subset.mpr fun j _ ↦ hWs_sub j
  have hU'_card : U'.card = r * m := by
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hUs_disj hij]
    simp [hUs_card]
  have hW'_card : W'.card = r * m := by
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hWs_disj hij]
    simp [hWs_card]
  have hU_rem_card : (U \ U').card = C_c * m := by
    rw [Finset.card_sdiff_of_subset hU'_sub, hU_card, hU'_card, hN_eq_nat, Nat.add_mul,
      Nat.add_sub_cancel_left]
  have hW_rem_card : (W \ W').card = C_c * m := by
    rw [Finset.card_sdiff_of_subset hW'_sub, hW_card, hW'_card, hN_eq_nat, Nat.add_mul,
      Nat.add_sub_cancel_left]
  obtain ⟨ePair, hePair_eq⟩ : ∃ ePair : Fin r × Fin r → ℕ,
      ∀ ij, ePair ij = ((Us ij.1 ×ˢ Ws ij.2).filter (fun e ↦ G.Adj e.1 e.2)).card :=
    ⟨_, fun _ ↦ rfl⟩
  let Eall := (U ×ˢ W).filter (fun e ↦ G.Adj e.1 e.2)
  let Esub := (U' ×ˢ W').filter (fun e ↦ G.Adj e.1 e.2)
  have hE_loss : Eall.card ≤ Esub.card + 2 * C_c * m * N := by
    have hsub_union : Eall ⊆ Esub ∪ (((U \ U') ×ˢ W) ∪ (U ×ˢ (W \ W'))) := by
      intro e he
      obtain ⟨heUW, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨heU, heW⟩ := Finset.mem_product.mp heUW
      by_cases heU' : e.1 ∈ U'
      · by_cases heW' : e.2 ∈ W'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨heU', heW'⟩, hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨heU, Finset.mem_sdiff.mpr ⟨heW, heW'⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨heU, heU'⟩, heW⟩))
    calc Eall.card
        ≤ (Esub ∪ (((U \ U') ×ˢ W) ∪ (U ×ˢ (W \ W')))).card := Finset.card_le_card hsub_union
      _ ≤ Esub.card + (((U \ U') ×ˢ W) ∪ (U ×ˢ (W \ W'))).card := Finset.card_union_le _ _
      _ ≤ Esub.card + (((U \ U') ×ˢ W).card + (U ×ˢ (W \ W')).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = Esub.card + ((U \ U').card * W.card + U.card * (W \ W').card) := by
          simp only [Finset.card_product]
      _ = Esub.card + 2 * C_c * m * N := by
          rw [hU_rem_card, hW_rem_card, hU_card, hW_card]; ring
  have hEsub_le_sum : Esub.card ≤ ∑ ij : Fin r × Fin r, ePair ij := by
    have hsub_bi : Esub ⊆ (Finset.univ : Finset (Fin r × Fin r)).biUnion
        fun ij ↦ (Us ij.1 ×ˢ Ws ij.2).filter (fun e ↦ G.Adj e.1 e.2) := by
      intro e he
      obtain ⟨heUW, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨heU', heW'⟩ := Finset.mem_product.mp heUW
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp heU'
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp heW'
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hadj⟩⟩
    calc Esub.card
        ≤ ((Finset.univ : Finset (Fin r × Fin r)).biUnion
            fun ij ↦ (Us ij.1 ×ˢ Ws ij.2).filter (fun e ↦ G.Adj e.1 e.2)).card :=
          Finset.card_le_card hsub_bi
      _ ≤ ∑ ij : Fin r × Fin r,
            ((Us ij.1 ×ˢ Ws ij.2).filter (fun e ↦ G.Adj e.1 e.2)).card :=
          Finset.card_biUnion_le
      _ = ∑ ij : Fin r × Fin r, ePair ij :=
          Finset.sum_congr rfl fun ij _ ↦ (hePair_eq ij).symm
  have hrm_le_N : (r : ℝ) * m ≤ N := by
    have hN_eq : (N : ℝ) = ((r : ℝ) + C_c) * m := by rw [hN_eq_nat]; push_cast; ring
    rw [hN_eq]
    have hle : (r : ℝ) ≤ (r : ℝ) + C_c := le_add_of_nonneg_right (Nat.cast_nonneg C_c)
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg m)
  have h16Cc_le_N : 16 * (C_c : ℝ) * m ≤ δ * (N : ℝ) := by
    have hM₀_16 : (16 * C_c : ℝ) ≤ M₀ := by
      exact_mod_cast (by rw [hM₀_eq]; omega : 16 * C_c ≤ M₀)
    have hε4δ3_le : ε ^ 4 * δ ^ 3 ≤ 1 := by
      calc ε ^ 4 * δ ^ 3 ≤ 1 * 1 := mul_le_mul hε4_le_one hδ3_le_one (by positivity) (by norm_num)
        _ = 1 := by norm_num
    have h_div_le : 16 * (C_c : ℝ) / δ ≤ (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) := by
      calc 16 * (C_c : ℝ) / δ
          ≤ (M₀ : ℝ) / δ := by gcongr
        _ = (M₀ : ℝ) * 1 / δ := by ring
        _ ≤ (M₀ : ℝ) * 1 / (ε ^ 4 * δ ^ 3 * δ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (by calc ε ^ 4 * δ ^ 3 * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hε4δ3_le hδ.le
                _ = δ := one_mul δ)
        _ = (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) := by ring
    have hr_ge_16 : 16 * (C_c : ℝ) / δ ≤ r := h_div_le.trans hr_ge
    calc 16 * (C_c : ℝ) * m
        = δ * ((16 * (C_c : ℝ) / δ) * m) := by field_simp
      _ ≤ δ * ((r : ℝ) * m) := by gcongr
      _ ≤ δ * (N : ℝ) := by gcongr
  have hloss_real : (2 * C_c * m * N : ℝ) ≤ 1 / 4 * δ * (N : ℝ) ^ 2 := by
    have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    calc (2 * C_c * m * N : ℝ)
        = (1 / 8 : ℝ) * (16 * (C_c : ℝ) * m) * (N : ℝ) := by ring
      _ ≤ (1 / 8 : ℝ) * (δ * (N : ℝ)) * (N : ℝ) := by gcongr
      _ = 1 / 8 * δ * (N : ℝ) ^ 2 := by ring
      _ ≤ 1 / 4 * δ * (N : ℝ) ^ 2 := by gcongr; norm_num
  have hrm_sq_le_N_sq : (r : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
    calc (r : ℝ) ^ 2 * (m : ℝ) ^ 2 = ((r : ℝ) * m) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hrm_le_N 2
  have hE_sum_ge : (5 / 4 : ℝ) * δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤
      ∑ ij : Fin r × Fin r, (ePair ij : ℝ) := by
    have hE_loss_real : (Eall.card : ℝ) ≤ (Esub.card : ℝ) + (2 * C_c * m * N : ℝ) := by
      exact_mod_cast hE_loss
    have hEsub_real : (Esub.card : ℝ) ≤ ∑ ij : Fin r × Fin r, (ePair ij : ℝ) := by
      exact_mod_cast hEsub_le_sum
    have hN_sum : (5 / 4 : ℝ) * δ * (N : ℝ) ^ 2 ≤ ∑ ij : Fin r × Fin r, (ePair ij : ℝ) := by
      linarith only [hUW_dense, hE_loss_real, hloss_real, hEsub_real]
    calc (5 / 4 : ℝ) * δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2
        = (5 / 4 : ℝ) * δ * ((r : ℝ) ^ 2 * (m : ℝ) ^ 2) := by ring
      _ ≤ (5 / 4 : ℝ) * δ * (N : ℝ) ^ 2 := by gcongr
      _ ≤ ∑ ij : Fin r × Fin r, (ePair ij : ℝ) := hN_sum
  -- Markov / pigeonhole over pairs (i, j)
  let bad : Finset (Fin r × Fin r) :=
    (Finset.univ : Finset (Fin r × Fin r)).filter fun ij ↦ ε * (m : ℝ) ^ 2 < defPair ij
  let good : Finset (Fin r × Fin r) :=
    (Finset.univ : Finset (Fin r × Fin r)).filter fun ij ↦ defPair ij ≤ ε * (m : ℝ) ^ 2
  have h8CL_le_sqrt : 8 * (C_L : ℝ) ≤ ε * δ * Real.sqrt r := by
    have hM₀_64 : 64 * (C_L : ℝ) ^ 2 ≤ M₀ := by
      exact_mod_cast (by rw [hM₀_eq]; omega : 64 * C_L ^ 2 ≤ M₀)
    have hsq_r : (8 * (C_L : ℝ) / (ε ^ 2 * δ ^ 2)) ^ 2 ≤ (r : ℝ) := by
      calc (8 * (C_L : ℝ) / (ε ^ 2 * δ ^ 2)) ^ 2
          = 64 * (C_L : ℝ) ^ 2 / (ε ^ 4 * δ ^ 4) := by ring
        _ ≤ (M₀ : ℝ) / (ε ^ 4 * δ ^ 4) := by gcongr
        _ ≤ (r : ℝ) := hr_ge
    have hsqrt_ge : 8 * (C_L : ℝ) / (ε ^ 2 * δ ^ 2) ≤ Real.sqrt r :=
      (Real.le_sqrt_of_sq_le hsq_r).trans_eq' rfl
    have hmul_le : ε ^ 2 * δ ^ 2 ≤ ε * δ := by
      have hεδ1 : ε * δ ≤ 1 := by
        calc ε * δ ≤ 1 * 1 := mul_le_mul hε1.le hδ_lt_one.le hδ.le zero_le_one
          _ = 1 := by norm_num
      calc ε ^ 2 * δ ^ 2 = (ε * δ) * (ε * δ) := by ring
        _ ≤ 1 * (ε * δ) := mul_le_mul_of_nonneg_right hεδ1 (by positivity)
        _ = ε * δ := one_mul _
    calc 8 * (C_L : ℝ)
        = (ε ^ 2 * δ ^ 2) * (8 * (C_L : ℝ) / (ε ^ 2 * δ ^ 2)) := by field_simp
      _ ≤ (ε * δ) * Real.sqrt r :=
          mul_le_mul hmul_le hsqrt_ge (by positivity) (by positivity)
      _ = ε * δ * Real.sqrt r := by ring
  have hbad_card : (bad.card : ℝ) ≤ 1 / 4 * δ * (r : ℝ) ^ 2 := by
    have hbad_sum : (bad.card : ℝ) * (ε * (m : ℝ) ^ 2) ≤ ∑ ij ∈ bad, defPair ij := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun ij hij ↦ (Finset.mem_filter.mp hij).2.le
    have hbad_le_all : ∑ ij ∈ bad, defPair ij ≤ ∑ ij : Fin r × Fin r, defPair ij :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ij _ _ ↦ hdefPair_nn ij
    have hCL_bound :
        (C_L : ℝ) * (r : ℝ) * Real.sqrt r ≤ 1 / 8 * ε * δ * (r : ℝ) ^ 2 := by
      have h1 : (C_L : ℝ) ≤ 1 / 8 * ε * δ * Real.sqrt r := by linarith only [h8CL_le_sqrt]
      calc (C_L : ℝ) * (r : ℝ) * Real.sqrt r
          = (C_L : ℝ) * ((r : ℝ) * Real.sqrt r) := by ring
        _ ≤ (1 / 8 * ε * δ * Real.sqrt r) * ((r : ℝ) * Real.sqrt r) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 / 8 * ε * δ * (r : ℝ) * (Real.sqrt r * Real.sqrt r) := by ring
        _ = 1 / 8 * ε * δ * (r : ℝ) * (r : ℝ) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg r)]
        _ = 1 / 8 * ε * δ * (r : ℝ) ^ 2 := by ring
    have hcomb : (bad.card : ℝ) * (ε * (m : ℝ) ^ 2) ≤
        (1 / 8 * δ * (r : ℝ) ^ 2) * (ε * (m : ℝ) ^ 2) := by
      calc (bad.card : ℝ) * (ε * (m : ℝ) ^ 2)
          ≤ (C_L : ℝ) * (r : ℝ) * Real.sqrt r * (m : ℝ) ^ 2 :=
            hbad_sum.trans (hbad_le_all.trans hdefect_sum')
        _ ≤ (1 / 8 * ε * δ * (r : ℝ) ^ 2) * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hCL_bound (by positivity)
        _ = (1 / 8 * δ * (r : ℝ) ^ 2) * (ε * (m : ℝ) ^ 2) := by ring
    have hbad_18 : (bad.card : ℝ) ≤ 1 / 8 * δ * (r : ℝ) ^ 2 :=
      le_of_mul_le_mul_right hcomb (by positivity)
    have hr2_nn : (0 : ℝ) ≤ δ * (r : ℝ) ^ 2 := by positivity
    linarith only [hbad_18, hr2_nn]
  have hbad_edges : ∑ ij ∈ bad, (ePair ij : ℝ) ≤ 1 / 4 * δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
    have he_le (ij : Fin r × Fin r) : (ePair ij : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hnat : ePair ij ≤ (Us ij.1 ×ˢ Ws ij.2).card := by
        rw [hePair_eq]
        exact Finset.card_filter_le _ _
      have hcard_prod : (Us ij.1 ×ˢ Ws ij.2).card = m * m := by
        rw [Finset.card_product, hUs_card ij.1, hWs_card ij.2]
      exact_mod_cast (hnat.trans_eq hcard_prod).trans_eq (sq m).symm
    calc ∑ ij ∈ bad, (ePair ij : ℝ)
        ≤ ∑ _ij ∈ bad, (m : ℝ) ^ 2 := Finset.sum_le_sum fun ij _ ↦ he_le ij
      _ = (bad.card : ℝ) * (m : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / 4 * δ * (r : ℝ) ^ 2) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hbad_card (by positivity)
      _ = 1 / 4 * δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
  have hgood_sum : δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ ∑ ij ∈ good, (ePair ij : ℝ) := by
    have hpart : ∑ ij : Fin r × Fin r, (ePair ij : ℝ) =
        ∑ ij ∈ good, (ePair ij : ℝ) + ∑ ij ∈ bad, (ePair ij : ℝ) := by
      have hdisj : Disjoint good bad := Finset.disjoint_left.mpr fun ij hg hb ↦
        not_lt.mpr (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hb).2
      have hunion : good ∪ bad = Finset.univ := by
        ext ij
        simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt _ _⟩
      rw [← hunion, Finset.sum_union hdisj]
    calc δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2
        = (5 / 4 : ℝ) * δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 -
            1 / 4 * δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
      _ ≤ (∑ ij : Fin r × Fin r, (ePair ij : ℝ)) - ∑ ij ∈ bad, (ePair ij : ℝ) :=
          sub_le_sub hE_sum_ge hbad_edges
      _ = ∑ ij ∈ good, (ePair ij : ℝ) := by rw [hpart, add_sub_cancel_right]
  have hgood_ne : good.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, Finset.sum_empty] at hgood_sum
    have hpos : (0 : ℝ) < δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      have hr_real_pos : (0 : ℝ) < r := by exact_mod_cast hr
      positivity
    linarith only [hgood_sum, hpos]
  have hgood_card : (good.card : ℝ) ≤ (r : ℝ) ^ 2 := by
    have hnat : good.card ≤ (Finset.univ : Finset (Fin r × Fin r)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hnat
    exact_mod_cast hnat
  have hex_good : ∃ ij ∈ good, δ * (m : ℝ) ^ 2 ≤ (ePair ij : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ ij ∈ good, (ePair ij : ℝ) < ∑ _ij ∈ good, (δ * (m : ℝ) ^ 2) :=
      Finset.sum_lt_sum (fun ij hij ↦ (hno ij hij).le)
        ⟨hgood_ne.choose, hgood_ne.choose_spec, hno hgood_ne.choose hgood_ne.choose_spec⟩
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hle : (good.card : ℝ) * (δ * (m : ℝ) ^ 2) ≤ δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      calc (good.card : ℝ) * (δ * (m : ℝ) ^ 2)
          ≤ (r : ℝ) ^ 2 * (δ * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hgood_card (by positivity)
        _ = δ * (r : ℝ) ^ 2 * (m : ℝ) ^ 2 := by ring
    linarith only [hlt, hle, hgood_sum]
  obtain ⟨⟨i₀, j₀⟩, hij₀_mem, hij₀_edges⟩ := hex_good
  refine ⟨Us i₀, Ws j₀, hUW_disj.mono (hUs_sub i₀) (hWs_sub j₀), hUs_card i₀, hWs_card j₀,
    (hUW_sep.subset_left (Finset.image_subset_image (hUs_sub i₀))).subset_right
      (Finset.image_subset_image (hWs_sub j₀)), ?_, ?_⟩
  · rw [hUs_img i₀, hWs_img j₀, ← hdefPair_eq (i₀, j₀)]
    exact (Finset.mem_filter.mp hij₀_mem).2
  · rw [← hePair_eq (i₀, j₀)]
    exact hij₀_edges

end AvoidanceExtraction

end PaperLib.SimpleGraph

end
