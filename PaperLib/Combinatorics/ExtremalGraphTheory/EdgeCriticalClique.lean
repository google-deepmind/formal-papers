/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.ExtremalGraphTheory.TuranGood
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
import PaperLib.Combinatorics.ExtremalGraphTheory.CompleteMultipartiteTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.GraphRemovalTuran
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovMultipartite
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Clique Turán Numbers and Stability for Edge-Critical Graphs

This module develops lower bounds for copies of colorable patterns in Turán graphs, Gerbner's
clique-count stability theorem for non-`ℓ`-colorable graphs avoiding an edge-critical
`(ℓ + 1)`-chromatic graph `F`, and the exact Ma–Qiu theorem (including uniqueness of `T_ℓ(n)`)
for `ex(n, K_r, F)` (`1 ≤ r ≤ ℓ`):

1. `SimpleGraph.exists_mul_pow_le_copyCount_turanGraph`: every `r`-colorable finite pattern `H`
   (`1 ≤ r`) appears at least `c * n ^ |V(H)|` times in `turanGraph n r` for all large `n`.
2. `SimpleGraph.exists_copyCount_top_sub_ge_of_isEdgeCritical`: Gerbner's stability theorem — if
   `F` is edge-critical with `χ(F) = ℓ + 1` (`2 ≤ ℓ`) and `2 ≤ r ≤ ℓ`, then every `n`-vertex
   `F`-free graph `G` with `¬ G.Colorable ℓ` has at least `c * n ^ (r - 1)` fewer `K_r` copies
   than `turanGraph n ℓ` for all large `n`.
3. `SimpleGraph.eventually_generalizedExtremalNumber_top_of_isEdgeCritical`,
   `SimpleGraph.isTuranGood_top_of_isEdgeCritical`,
   `SimpleGraph.eventually_isIso_turanGraph_of_isEdgeCritical`: Ma–Qiu's exact clique Turán theorem
   and uniqueness of `turanGraph n ℓ` for edge-critical forbidden graphs (`1 ≤ r ≤ ℓ`, uniqueness
   for `2 ≤ r ≤ ℓ`).

## Main declarations

* `SimpleGraph.exists_mul_pow_le_copyCount_turanGraph`
* `SimpleGraph.exists_copyCount_top_sub_ge_of_isEdgeCritical`
* `SimpleGraph.eventually_generalizedExtremalNumber_top_of_isEdgeCritical`
* `SimpleGraph.isTuranGood_top_of_isEdgeCritical`
* `SimpleGraph.eventually_isIso_turanGraph_of_isEdgeCritical`

## References

* J. Ma and Y. Qiu, *Some sharp results on the generalized Turán numbers*, European J. Combin.
  **84** (2020), 103026.
* D. Gerbner and C. Palmer, *Counting copies of a fixed subgraph in F-free graphs*, European J.
  Combin. **82** (2019), 103001.
* Dániel Gerbner, *On Turán-good graphs*, arXiv:2012.12646 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology Asymptotics

namespace SimpleGraph

/-! ### 1. Lower Bound for Colorable Patterns in Turán Graphs -/

section TuranLowerBound

private lemma card_turanClass_ge {n r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    n / r ≤ (Finset.univ.filter fun v : Fin n ↦ v.val % r = i.val).card := by
  have hi : i.val < r := i.isLt
  rw [← Fintype.card_fin (n / r), ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun j : Fin (n / r) ↦ (⟨j.val * r + i.val, by
      have hj : j.val + 1 ≤ n / r := j.isLt
      calc j.val * r + i.val
          < j.val * r + r := Nat.add_lt_add_left hi _
        _ = (j.val + 1) * r := by ring
        _ ≤ (n / r) * r := Nat.mul_le_mul_right r hj
        _ ≤ n := Nat.div_mul_le_self n r⟩ : Fin n))
    (fun j _ ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  · have hval : j₁.val * r + i.val = j₂.val * r + i.val := congrArg Fin.val hEq
    have hmul : j₁.val * r = j₂.val * r := Nat.add_right_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hr hmul)

private lemma card_turanClass_le {n r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    (Finset.univ.filter fun v : Fin n ↦ v.val % r = i.val).card ≤ n / r + 1 := by
  let S := Finset.univ.filter fun v : Fin n ↦ v.val % r = i.val
  have hinj : Function.Injective (fun v : S ↦ (⟨v.val.val / r, by
      have hdiv := Nat.div_add_mod n r
      have hlt : v.val.val < n := v.val.isLt
      have hmod : n % r < r := Nat.mod_lt n hr
      rw [Nat.div_lt_iff_lt_mul hr]
      nlinarith⟩ : Fin (n / r + 1))) := fun v₁ v₂ hEq ↦ by
    have hv₁ := (Finset.mem_filter.mp v₁.property).2
    have hv₂ := (Finset.mem_filter.mp v₂.property).2
    have hdiv : v₁.val.val / r = v₂.val.val / r := congrArg Fin.val hEq
    exact Subtype.ext (Fin.ext (by
      calc v₁.val.val = r * (v₁.val.val / r) + v₁.val.val % r := (Nat.div_add_mod _ _).symm
        _ = r * (v₂.val.val / r) + v₂.val.val % r := by rw [hdiv, hv₁, hv₂]
        _ = v₂.val.val := Nat.div_add_mod _ _))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- For every `r`-colorable finite pattern `H` (`1 ≤ r`), `turanGraph n r` contains at least
`c * n ^ |W|` unlabelled copies of `H` for some `c > 0` and all sufficiently large `n`. -/
theorem exists_mul_pow_le_copyCount_turanGraph {W : Type*} [Fintype W]
    (H : SimpleGraph W) {r : ℕ} (hr : 1 ≤ r) (hcol : H.Colorable r) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ Fintype.card W ≤ ((turanGraph n r).copyCount H : ℝ) := by
  classical
  obtain ⟨C⟩ := hcol
  let m : ℕ := Fintype.card W
  let partH (i : Fin r) : Finset W := Finset.univ.filter fun w ↦ C w = i
  have hsum_part : ∑ i : Fin r, (partH i).card = m := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun w _ h1 h2 ↦
      hij (h1.symm.trans h2))]
    congr 1; ext w; simp
  have haut_pos : 0 < Nat.card (H ≃g H) :=
    Nat.card_pos_iff.mpr ⟨⟨SimpleGraph.Iso.refl⟩,
      Finite.of_injective (fun e : H ≃g H ↦ (e : W → W)) RelIso.coe_fn_injective⟩
  let c : ℝ := (1 / (Nat.card (H ≃g H) : ℝ)) * (1 / (2 * (r : ℝ))) ^ m
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < (Nat.card (H ≃g H) : ℝ) := by exact_mod_cast haut_pos
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    positivity
  refine ⟨c, hc_pos, 2 * r * (m + 1), fun n hn ↦ ?_⟩
  let partT (i : Fin r) : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ v.val % r = i.val
  let F := ∀ i : Fin r, partH i ↪ partT i
  let mkCopy : F → H.Copy (turanGraph n r) := fun f ↦
    { toHom :=
        { toFun := fun w ↦ (f (C w) ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩).val
          map_rel' := by
            intro u v huv
            rw [turanGraph_adj]
            have hu_mem := (f (C u) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).property
            have hv_mem := (f (C v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩).property
            rw [(Finset.mem_filter.mp hu_mem).2, (Finset.mem_filter.mp hv_mem).2]
            exact Fin.val_ne_of_ne (C.valid huv) }
      injective' := fun u v hEq ↦ by
        have hEq' : (f (C u) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).val =
            (f (C v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩).val := hEq
        have hu_mem := (f (C u) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).property
        have hv_mem := (f (C v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩).property
        have hu_val : (f (C u) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).val.val % r =
            (C u).val := (Finset.mem_filter.mp hu_mem).2
        have hv_val : (f (C v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩).val.val % r =
            (C v).val := (Finset.mem_filter.mp hv_mem).2
        have hmod : (C u).val = (C v).val := by
          calc (C u).val = (f (C u) ⟨u, Finset.mem_filter.mpr
                ⟨Finset.mem_univ u, rfl⟩⟩).val.val % r := hu_val.symm
            _ = (f (C v) ⟨v, Finset.mem_filter.mpr
                ⟨Finset.mem_univ v, rfl⟩⟩).val.val % r := by rw [congrArg Fin.val hEq']
            _ = (C v).val := hv_val
        have hC : C u = C v := Fin.ext hmod
        have hf_congr : ∀ {i₁ i₂ : Fin r}, i₁ = i₂ → ∀ (h₁ : v ∈ partH i₁) (h₂ : v ∈ partH i₂),
            (f i₁ ⟨v, h₁⟩).val = (f i₂ ⟨v, h₂⟩).val := by
          rintro i₁ _ rfl h₁ h₂; rfl
        have hEq'' : (f (C u) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩).val =
            (f (C u) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hC.symm⟩⟩).val :=
          hEq'.trans (hf_congr hC.symm _ _)
        exact congrArg Subtype.val ((f (C u)).injective (Subtype.ext hEq'')) }
  have hmk_inj : Function.Injective mkCopy := fun f₁ f₂ hEq ↦ by
    funext i
    refine Function.Embedding.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_
    have hCi : C w = i := (Finset.mem_filter.mp hw).2
    have hval := congrArg (fun g : H.Copy (turanGraph n r) ↦ g w) hEq
    dsimp only [mkCopy] at hval
    have hf₁_congr : ∀ {i₁ i₂ : Fin r}, i₁ = i₂ →
        ∀ (h₁ : w ∈ partH i₁) (h₂ : w ∈ partH i₂),
        (f₁ i₁ ⟨w, h₁⟩).val = (f₁ i₂ ⟨w, h₂⟩).val := by
      rintro i₁ _ rfl h₁ h₂; rfl
    have hf₂_congr : ∀ {i₁ i₂ : Fin r}, i₁ = i₂ →
        ∀ (h₁ : w ∈ partH i₁) (h₂ : w ∈ partH i₂),
        (f₂ i₁ ⟨w, h₁⟩).val = (f₂ i₂ ⟨w, h₂⟩).val := by
      rintro i₁ _ rfl h₁ h₂; rfl
    have h1 : (f₁ (C w) ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩).val =
        (f₂ (C w) ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩).val := hval
    exact (hf₁_congr hCi.symm hw _).trans (h1.trans (hf₂_congr hCi _ hw))
  have hcard_F : Fintype.card F = ∏ i : Fin r, (partT i).card.descFactorial (partH i).card := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
  have hlab_ge : (Fintype.card F : ℝ) ≤ ((turanGraph n r).labelledCopyCount H : ℝ) := by
    have hnat : Fintype.card F ≤ (turanGraph n r).labelledCopyCount H := by
      rw [← card_injective_hom_eq_labelledCopyCount, Fintype.card_eq_nat_card]
      exact Nat.card_le_card_of_injective
        (fun f : F ↦ ⟨(mkCopy f).toHom, (mkCopy f).injective⟩)
        (fun _ _ hEq ↦ hmk_inj (Copy.ext fun w ↦ congrArg (fun p ↦ p.val w) hEq))
    exact_mod_cast hnat
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hterm_ge : ∀ i : Fin r,
      ((n : ℝ) / (2 * (r : ℝ))) ^ (partH i).card ≤
        ((partT i).card.descFactorial (partH i).card : ℝ) := fun i ↦ by
    have hsub_ge : (n : ℝ) / (2 * (r : ℝ)) ≤ ((partT i).card : ℝ) - ((partH i).card : ℝ) := by
      have hT : (n / r : ℕ) ≤ (partT i).card := card_turanClass_ge hr i
      have hdiv_r : (n : ℝ) / (r : ℝ) - 1 ≤ ((n / r : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod n r
        have hmod : (n % r : ℝ) < (r : ℝ) := by exact_mod_cast Nat.mod_lt n hr
        have hdm_r : (r : ℝ) * ((n / r : ℕ) : ℝ) + (n % r : ℝ) = (n : ℝ) := by exact_mod_cast hdm
        linarith [(div_le_iff₀ hr_pos).mpr (by linarith : (n : ℝ) - (r : ℝ) ≤
          ((n / r : ℕ) : ℝ) * (r : ℝ)),
          show ((n : ℝ) - (r : ℝ)) / (r : ℝ) = (n : ℝ) / (r : ℝ) - 1 by field_simp]
      have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) / (2 * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast (show 2 * r * (m + 1) ≤ n by omega).trans_eq' (by ring)
      have hH : (partH i).card ≤ m := Finset.card_le_univ (partH i)
      have hTr : ((n / r : ℕ) : ℝ) ≤ ((partT i).card : ℝ) := by exact_mod_cast hT
      have hHr : ((partH i).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hH
      have hsplit : (n : ℝ) / (r : ℝ) = (n : ℝ) / (2 * (r : ℝ)) + (n : ℝ) / (2 * (r : ℝ)) := by
        ring
      linarith
    have hdesc : ∀ k : ℕ, k ≤ (partH i).card →
        ((n : ℝ) / (2 * (r : ℝ))) ^ k ≤ ((partT i).card.descFactorial k : ℝ) := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Nat.descFactorial_succ, Nat.cast_mul]
        have hk_le : (k : ℝ) ≤ (partH i).card := by exact_mod_cast Nat.le_of_succ_le hk
        have hfac_ge : (n : ℝ) / (2 * (r : ℝ)) ≤ ((partT i).card - k : ℕ) := by
          have hk_lt_T : k ≤ (partT i).card := by
            have hT : m + 1 ≤ (partT i).card := by
              have h1 : n / r ≤ (partT i).card := card_turanClass_ge (n := n) hr i
              have h2 : 2 * (m + 1) ≤ n / r := (Nat.le_div_iff_mul_le hr).mpr (by
                calc 2 * (m + 1) * r = 2 * r * (m + 1) := by ring
                  _ ≤ n := hn)
              omega
            have hH : (partH i).card ≤ m := Finset.card_le_univ _
            omega
          rw [Nat.cast_sub hk_lt_T]
          linarith
        exact mul_le_mul hfac_ge (ih (Nat.le_of_succ_le hk)) (by positivity)
          (Nat.cast_nonneg _)
    exact hdesc (partH i).card le_rfl
  have hprod_ge : ((n : ℝ) / (2 * (r : ℝ))) ^ m ≤ (Fintype.card F : ℝ) := by
    rw [hcard_F, Nat.cast_prod]
    calc ((n : ℝ) / (2 * (r : ℝ))) ^ m
        = ((n : ℝ) / (2 * (r : ℝ))) ^ (∑ i : Fin r, (partH i).card) := by rw [hsum_part]
      _ = ∏ i : Fin r, ((n : ℝ) / (2 * (r : ℝ))) ^ (partH i).card := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ i : Fin r, ((partT i).card.descFactorial (partH i).card : ℝ) := by
          gcongr with i; exact hterm_ge i
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount (turanGraph n r) H
  have horb_r : ((turanGraph n r).labelledCopyCount H : ℝ) =
      (Nat.card (H ≃g H) : ℝ) * ((turanGraph n r).copyCount H : ℝ) := by exact_mod_cast horb
  have hmul_ge : (1 / (2 * (r : ℝ))) ^ m * (n : ℝ) ^ m ≤
      (Nat.card (H ≃g H) : ℝ) * ((turanGraph n r).copyCount H : ℝ) := by
    calc (1 / (2 * (r : ℝ))) ^ m * (n : ℝ) ^ m
        = ((n : ℝ) / (2 * (r : ℝ))) ^ m := by rw [← mul_pow]; ring_nf
      _ ≤ (Fintype.card F : ℝ) := hprod_ge
      _ ≤ ((turanGraph n r).labelledCopyCount H : ℝ) := hlab_ge
      _ = (Nat.card (H ≃g H) : ℝ) * ((turanGraph n r).copyCount H : ℝ) := horb_r
  have haut_r_pos : (0 : ℝ) < (Nat.card (H ≃g H) : ℝ) := by exact_mod_cast haut_pos
  have hdiv := (div_le_iff₀' haut_r_pos).mpr hmul_ge
  calc c * (n : ℝ) ^ m
      = ((1 / (2 * (r : ℝ))) ^ m * (n : ℝ) ^ m) / (Nat.card (H ≃g H) : ℝ) := by
        dsimp only [c]; ring
    _ ≤ ((turanGraph n r).copyCount H : ℝ) := hdiv

end TuranLowerBound

/-! ### 2. Gerbner's Edge-Critical Clique Stability and Ma–Qiu Theorem -/

section EdgeCriticalCliqueStability

private lemma card_cliqueFinset_eq_add_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (x : V) :
    #(G.cliqueFinset r) =
      #((G.cliqueFinset r).filter (x ∈ ·)) + #((G.induce ({x}ᶜ : Set V)).cliqueFinset r) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := G.cliqueFinset r) (p := fun S ↦ x ∈ S)
  rw [← hsplit]
  congr 1
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  let φ : ({S : Finset V // S ∈ (G.cliqueFinset r).filter (fun S ↦ ¬ x ∈ S)}) ≃
      ({T : Finset ({x}ᶜ : Set V) // T ∈ (G.induce ({x}ᶜ : Set V)).cliqueFinset r}) :=
    { toFun := fun ⟨S, hS⟩ ↦
        ⟨S.subtype (· ∈ ({x}ᶜ : Set V)), by
          obtain ⟨hScl, hnot⟩ := Finset.mem_filter.mp hS
          rw [mem_cliqueFinset_iff] at hScl ⊢
          refine ⟨fun a ha b hb hab ↦ hScl.isClique (Finset.mem_subtype.mp ha)
            (Finset.mem_subtype.mp hb) (fun h ↦ hab (Subtype.ext h)), ?_⟩
          rw [← hScl.card_eq]
          exact Finset.card_bij (fun a _ ↦ a.val) (fun a ha ↦ Finset.mem_subtype.mp ha)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦
              ⟨⟨b, fun hbx ↦ hnot (hbx ▸ hb)⟩, Finset.mem_subtype.mpr hb, rfl⟩)⟩
      invFun := fun ⟨T, hT⟩ ↦
        ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.mem_filter.mpr
          ⟨mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ by
            rw [mem_cliqueFinset_iff] at hT
            rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
            rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
            exact hT.isClique ha' hb' fun h ↦ hab (congrArg Subtype.val h),
            by rw [Finset.card_map, (mem_cliqueFinset_iff.mp hT).card_eq]⟩,
            fun hx ↦ by
              rcases Finset.mem_map.mp hx with ⟨a, _, ha⟩
              exact a.property ha⟩⟩
      left_inv := fun ⟨S, hS⟩ ↦ Subtype.ext (Finset.ext fun v ↦ by
        simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨_, _, hvS, rfl⟩ ↦ hvS,
          fun hvS ↦ ⟨v, fun hvx ↦ (Finset.mem_filter.mp hS).2 (hvx ▸ hvS), hvS, rfl⟩⟩)
      right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (Finset.ext fun v ↦ by
        simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨a, ha, hvT, hvEq⟩ ↦ (show (⟨a, ha⟩ : ({x}ᶜ : Set V)) = v from
            Subtype.ext hvEq) ▸ hvT,
          fun hvT ↦ ⟨v.val, v.property, hvT, rfl⟩⟩) }
  exact Fintype.card_congr φ

private lemma card_filter_mem_cliqueFinset_le_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (x : V) :
    #((G.cliqueFinset r).filter (x ∈ ·)) ≤
      #((G.induce (G.neighborSet x)).cliqueFinset (r - 1)) := by
  classical
  let φ (S : Finset V) : Finset (G.neighborSet x) :=
    Finset.univ.filter fun v : G.neighborSet x ↦ v.val ∈ S
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro S hS
    obtain ⟨hScl, hxS⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hS)
    have hSN := mem_cliqueFinset_iff.mp hScl
    rw [Finset.mem_coe, mem_cliqueFinset_iff]
    refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
    · simp only [Finset.mem_coe, φ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hSN.isClique ha hb fun h ↦ hab (Subtype.ext h)
    · have hbij : #(φ S) = #(S.erase x) := by
        refine Finset.card_bij (fun v _ ↦ v.val) (fun v hv ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
        · have hvS : v.val ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
          exact Finset.mem_erase.mpr ⟨(G.ne_of_adj v.property).symm, hvS⟩
        · obtain ⟨hwne, hwS⟩ := Finset.mem_erase.mp hw
          exact ⟨⟨w, hSN.isClique hxS hwS hwne.symm⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩), rfl⟩
      rw [hbij, Finset.card_erase_of_mem hxS, hSN.card_eq]
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hx₁ : x ∈ S₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2
    have hx₂ : x ∈ S₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2
    have hcl₁ := mem_cliqueFinset_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).1
    have hcl₂ := mem_cliqueFinset_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).1
    ext w
    by_cases hwx : w = x
    · subst hwx; simp [hx₁, hx₂]
    · constructor <;> intro hw
      · have hm : (⟨w, hcl₁.isClique hx₁ hw (Ne.symm hwx)⟩ : G.neighborSet x) ∈ φ S₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        rw [hEq] at hm
        exact (Finset.mem_filter.mp hm).2
      · have hm : (⟨w, hcl₂.isClique hx₂ hw (Ne.symm hwx)⟩ : G.neighborSet x) ∈ φ S₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        rw [← hEq] at hm
        exact (Finset.mem_filter.mp hm).2

private lemma card_cliqueFinset_turanGraph_le {n k s : ℕ} (hk : 1 ≤ k) :
    #((turanGraph n k).cliqueFinset s) ≤ k.choose s * (n / k + 1) ^ s := by
  classical
  let part (S : Finset (Fin n)) : Finset (Fin k) :=
    S.image fun v : Fin n ↦ ⟨v.val % k, Nat.mod_lt v.val hk⟩
  have hpart_mem : ∀ S ∈ (turanGraph n k).cliqueFinset s,
      part S ∈ (Finset.univ : Finset (Fin k)).powersetCard s := fun S hS ↦ by
    have hSN := mem_cliqueFinset_iff.mp hS
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injOn]
    · exact hSN.card_eq
    · intro a ha b hb hEq
      by_contra hne
      have hadj : (turanGraph n k).Adj a b := hSN.isClique ha hb hne
      rw [turanGraph_adj] at hadj
      exact hadj (congrArg Fin.val hEq)
  rw [Finset.card_eq_sum_card_fiberwise (f := part) hpart_mem]
  have hterm : ∀ I ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
      #(((turanGraph n k).cliqueFinset s).filter fun S ↦ part S = I) ≤ (n / k + 1) ^ s := by
    intro I hI
    have hIcard : #I = s := (Finset.mem_powersetCard.mp hI).2
    let bucket (i : Fin k) : Finset (Fin n) :=
      Finset.univ.filter fun v : Fin n ↦ v.val % k = i.val
    let F := ∀ i : I, bucket i.val
    have hfib_le :
        #(((turanGraph n k).cliqueFinset s).filter fun S ↦ part S = I) ≤ Fintype.card F := by
      have hmap_ex : ∀ {S : Finset (Fin n)},
          S ∈ ((turanGraph n k).cliqueFinset s).filter (fun S ↦ part S = I) →
          ∀ i : I, ∃ v ∈ S, v.val % k = i.val.val := by
        intro S hS i
        have hpart : part S = I := (Finset.mem_filter.mp hS).2
        have hi_mem : i.val ∈ part S := hpart ▸ i.property
        obtain ⟨v, hvS, hvEq⟩ := Finset.mem_image.mp hi_mem
        exact ⟨v, hvS, congrArg Fin.val hvEq⟩
      let g (S : ((turanGraph n k).cliqueFinset s).filter (fun S ↦ part S = I)) : F := fun i ↦
        ⟨(hmap_ex S.property i).choose, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hmap_ex S.property i).choose_spec.2⟩⟩
      rw [← Fintype.card_coe]
      refine Fintype.card_le_of_injective g ?_
      intro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ hEq
      have hcl₁ := mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hS₁).1
      have hcl₂ := mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hS₂).1
      have hp₁ : part S₁ = I := (Finset.mem_filter.mp hS₁).2
      have hp₂ : part S₂ = I := (Finset.mem_filter.mp hS₂).2
      refine Subtype.ext (Finset.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩)
      · have hi_mem : (⟨v.val % k, Nat.mod_lt v.val hk⟩ : Fin k) ∈ I :=
          hp₁ ▸ Finset.mem_image_of_mem _ hv
        let i : I := ⟨⟨v.val % k, Nat.mod_lt v.val hk⟩, hi_mem⟩
        have hgi := congrArg (fun f : F ↦ (f i).val) hEq
        dsimp only [g] at hgi
        have hw₁_mem := (hmap_ex hS₁ i).choose_spec.1
        have hw₁_mod := (hmap_ex hS₁ i).choose_spec.2
        have hw₂_mem := (hmap_ex hS₂ i).choose_spec.1
        have hv_eq_w₁ : v = (hmap_ex hS₁ i).choose := by
          by_contra hne
          exact (hcl₁.isClique hv hw₁_mem hne) hw₁_mod.symm
        exact hv_eq_w₁ ▸ hgi ▸ hw₂_mem
      · have hi_mem : (⟨v.val % k, Nat.mod_lt v.val hk⟩ : Fin k) ∈ I :=
          hp₂ ▸ Finset.mem_image_of_mem _ hv
        let i : I := ⟨⟨v.val % k, Nat.mod_lt v.val hk⟩, hi_mem⟩
        have hgi := congrArg (fun f : F ↦ (f i).val) hEq
        dsimp only [g] at hgi
        have hw₁_mem := (hmap_ex hS₁ i).choose_spec.1
        have hw₂_mem := (hmap_ex hS₂ i).choose_spec.1
        have hw₂_mod := (hmap_ex hS₂ i).choose_spec.2
        have hv_eq_w₂ : v = (hmap_ex hS₂ i).choose := by
          by_contra hne
          exact (hcl₂.isClique hv hw₂_mem hne) hw₂_mod.symm
        exact hv_eq_w₂ ▸ hgi.symm ▸ hw₁_mem
    have hF_card : Fintype.card F ≤ (n / k + 1) ^ s := by
      rw [Fintype.card_pi]
      calc ∏ i : I, Fintype.card (bucket i.val)
          = ∏ i : I, #(bucket i.val) := by
            refine Finset.prod_congr rfl fun i _ ↦ Fintype.card_coe _
        _ ≤ ∏ _i : I, (n / k + 1) :=
            Finset.prod_le_prod fun i _ ↦ card_turanClass_le hk i.val
        _ = (n / k + 1) ^ s := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hIcard]
    exact hfib_le.trans hF_card
  calc ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
          #(((turanGraph n k).cliqueFinset s).filter fun S ↦ part S = I)
      ≤ ∑ _I ∈ (Finset.univ : Finset (Fin k)).powersetCard s, (n / k + 1) ^ s :=
        Finset.sum_le_sum hterm
    _ = k.choose s * (n / k + 1) ^ s := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

private def turanGraph_induce_compl_last_iso (m ℓ : ℕ) :
    (turanGraph (m + 1) ℓ).induce ({Fin.last m}ᶜ : Set (Fin (m + 1))) ≃g turanGraph m ℓ where
  toFun v := ⟨v.val.val, by
    have hlt := v.val.isLt
    have hne : v.val.val ≠ m := fun h ↦ v.property (Fin.ext h)
    omega⟩
  invFun w := ⟨w.castSucc, fun h ↦ by
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by simp [turanGraph_adj]

private lemma choose_mul_pow_le_card_cliqueFinset_turanGraph_sub {m ℓ r : ℕ}
    (hℓ : 1 ≤ ℓ) (hr : 1 ≤ r) :
    (ℓ - 1).choose (r - 1) * (m / ℓ) ^ (r - 1) ≤
      #((turanGraph (m + 1) ℓ).cliqueFinset r) - #((turanGraph m ℓ).cliqueFinset r) := by
  classical
  let x : Fin (m + 1) := Fin.last m
  have hiso : (turanGraph (m + 1) ℓ).induce ({x}ᶜ : Set (Fin (m + 1))) ≃g turanGraph m ℓ :=
    turanGraph_induce_compl_last_iso m ℓ
  have hcompl_card :
      #(((turanGraph (m + 1) ℓ).induce ({x}ᶜ : Set (Fin (m + 1)))).cliqueFinset r) =
        #((turanGraph m ℓ).cliqueFinset r) := by
    rw [← copyCount_top_eq_card_cliqueFinset, ← copyCount_top_eq_card_cliqueFinset]
    exact copyCount_iso_congr hiso .refl
  have hsplit := card_cliqueFinset_eq_add_induce_compl (turanGraph (m + 1) ℓ) r x
  rw [hcompl_card] at hsplit
  have hdiff_eq :
      #((turanGraph (m + 1) ℓ).cliqueFinset r) - #((turanGraph m ℓ).cliqueFinset r) =
        #(((turanGraph (m + 1) ℓ).cliqueFinset r).filter (x ∈ ·)) := by omega
  rw [hdiff_eq]
  let i₀ : Fin ℓ := ⟨m % ℓ, Nat.mod_lt m hℓ⟩
  let bucket (j : Fin ℓ) : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun v : Fin (m + 1) ↦ v.val % ℓ = j.val
  let P := (Finset.univ.erase i₀).powersetCard (r - 1)
  let Dom := Σ I : P, ∀ j : I.val, bucket j.val
  have hDom_ge : (ℓ - 1).choose (r - 1) * (m / ℓ) ^ (r - 1) ≤ Fintype.card Dom := by
    rw [Fintype.card_sigma]
    have hPcard : #P = (ℓ - 1).choose (r - 1) := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    have hterm : ∀ I : P, (m / ℓ) ^ (r - 1) ≤ Fintype.card (∀ j : I.val, bucket j.val) := by
      intro I
      have hIcard : #I.val = r - 1 := (Finset.mem_powersetCard.mp I.property).2
      rw [Fintype.card_pi]
      calc (m / ℓ) ^ (r - 1)
          = ∏ _j : I.val, (m / ℓ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hIcard]
        _ ≤ ∏ j : I.val, #(bucket j.val) := by
            refine Finset.prod_le_prod fun j _ ↦ ?_
            exact (Nat.div_le_div_right (Nat.le_succ m)).trans (card_turanClass_ge hℓ j.val)
        _ = ∏ j : I.val, Fintype.card (bucket j.val) := by
            refine Finset.prod_congr rfl fun j _ ↦ (Fintype.card_coe _).symm
    calc (ℓ - 1).choose (r - 1) * (m / ℓ) ^ (r - 1)
        = ∑ _I : P, (m / ℓ) ^ (r - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hPcard, smul_eq_mul]
      _ ≤ ∑ I : P, Fintype.card (∀ j : I.val, bucket j.val) := Finset.sum_le_sum fun I _ ↦ hterm I
  refine hDom_ge.trans ?_
  let mkS : Dom → ((turanGraph (m + 1) ℓ).cliqueFinset r).filter (x ∈ ·) := fun ⟨I, f⟩ ↦
    let img := Finset.univ.image fun j : I.val ↦ (f j).val
    have hf_mod : ∀ j : I.val, (f j).val.val % ℓ = j.val.val := fun j ↦
      (Finset.mem_filter.mp (f j).property).2
    have hI_sub : I.val ⊆ Finset.univ.erase i₀ := (Finset.mem_powersetCard.mp I.property).1
    have hf_inj : Function.Injective (fun j : I.val ↦ (f j).val) := fun j₁ j₂ hEq ↦ by
      have hmod : j₁.val.val = j₂.val.val := by
        rw [← hf_mod j₁, ← hf_mod j₂, congrArg Fin.val hEq]
      exact Subtype.ext (Fin.ext hmod)
    have hx_not : x ∉ img := by
      intro hmem
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      have hmod : j.val.val = m % ℓ := by
        rw [← hf_mod j, hj]; simp [x]
      have hj_ne : j.val ≠ i₀ := (Finset.mem_erase.mp (hI_sub j.property)).1
      exact hj_ne (Fin.ext hmod)
    have himg_card : #img = r - 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe,
        (Finset.mem_powersetCard.mp I.property).2]
    ⟨insert x img, Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨fun a ha b hb hab ↦ by
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, img,
        Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      rw [turanGraph_adj]
      rcases ha with rfl | ⟨j₁, rfl⟩ <;> rcases hb with rfl | ⟨j₂, rfl⟩
      · exact (hab rfl).elim
      · have hj₂_ne : j₂.val ≠ i₀ := (Finset.mem_erase.mp (hI_sub j₂.property)).1
        rw [hf_mod j₂]
        intro hEq
        exact hj₂_ne (Fin.ext (by dsimp [i₀]; simp [x, ← hEq]))
      · have hj₁_ne : j₁.val ≠ i₀ := (Finset.mem_erase.mp (hI_sub j₁.property)).1
        rw [hf_mod j₁]
        intro hEq
        exact hj₁_ne (Fin.ext (by dsimp [i₀]; simp [x, hEq]))
      · rw [hf_mod j₁, hf_mod j₂]
        intro hEq
        have hjEq : j₁ = j₂ := Subtype.ext (Fin.ext hEq)
        exact hab (hjEq ▸ rfl),
      by rw [Finset.card_insert_of_notMem hx_not, himg_card]; omega⟩, Finset.mem_insert_self x img⟩⟩
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective mkS ?_
  rintro ⟨⟨I₁, hI₁⟩, f₁⟩ ⟨⟨I₂, hI₂⟩, f₂⟩ hEq
  have hS_eq : insert x (Finset.univ.image fun j : I₁ ↦ (f₁ j).val) =
      insert x (Finset.univ.image fun j : I₂ ↦ (f₂ j).val) :=
    congrArg Subtype.val hEq
  have hf₁_mod : ∀ j : I₁, (f₁ j).val.val % ℓ = j.val.val := fun j ↦
    (Finset.mem_filter.mp (f₁ j).property).2
  have hf₂_mod : ∀ j : I₂, (f₂ j).val.val % ℓ = j.val.val := fun j ↦
    (Finset.mem_filter.mp (f₂ j).property).2
  have hx_not₁ : x ∉ Finset.univ.image fun j : I₁ ↦ (f₁ j).val := by
    intro hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hI₁).1 j.property)).1
      (Fin.ext (by dsimp [i₀]; rw [← hf₁_mod j, hj]; simp [x]))
  have hx_not₂ : x ∉ Finset.univ.image fun j : I₂ ↦ (f₂ j).val := by
    intro hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hI₂).1 j.property)).1
      (Fin.ext (by dsimp [i₀]; rw [← hf₂_mod j, hj]; simp [x]))
  have himg_eq : Finset.univ.image (fun j : I₁ ↦ (f₁ j).val) =
      Finset.univ.image (fun j : I₂ ↦ (f₂ j).val) := by
    rw [← Finset.erase_insert hx_not₁, hS_eq, Finset.erase_insert hx_not₂]
  have hI_eq : I₁ = I₂ := by
    ext j
    have him := congrArg
      (Finset.image fun v : Fin (m + 1) ↦ (⟨v.val % ℓ, Nat.mod_lt v.val hℓ⟩ : Fin ℓ)) himg_eq
    have him_eq1 : (Finset.univ.image (fun j : I₁ ↦ (f₁ j).val)).image
        (fun v : Fin (m + 1) ↦ ⟨v.val % ℓ, Nat.mod_lt v.val hℓ⟩) = I₁ := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨v, ⟨j, hjv⟩, hvk⟩ ↦ ?_, fun hk ↦
        ⟨(f₁ ⟨k, hk⟩).val, ⟨⟨k, hk⟩, rfl⟩, Fin.ext (hf₁_mod ⟨k, hk⟩)⟩⟩
      have hjEq : j.val = k := Fin.ext (by rw [← hf₁_mod j, hjv]; exact congrArg Fin.val hvk)
      exact hjEq ▸ j.property
    have him_eq2 : (Finset.univ.image (fun j : I₂ ↦ (f₂ j).val)).image
        (fun v : Fin (m + 1) ↦ ⟨v.val % ℓ, Nat.mod_lt v.val hℓ⟩) = I₂ := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨v, ⟨j, hjv⟩, hvk⟩ ↦ ?_, fun hk ↦
        ⟨(f₂ ⟨k, hk⟩).val, ⟨⟨k, hk⟩, rfl⟩, Fin.ext (hf₂_mod ⟨k, hk⟩)⟩⟩
      have hjEq : j.val = k := Fin.ext (by rw [← hf₂_mod j, hjv]; exact congrArg Fin.val hvk)
      exact hjEq ▸ j.property
    rw [him_eq1, him_eq2] at him
    rw [him]
  subst hI_eq
  congr 1
  funext j
  have hmem : (f₁ j).val ∈ Finset.univ.image fun j' : I₁ ↦ (f₂ j').val :=
    himg_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨j', -, hj'⟩ := Finset.mem_image.mp hmem
  have hj_eq : j = j' := Subtype.ext (Fin.ext (by
    rw [← hf₁_mod j, ← hf₂_mod j', hj']))
  exact Subtype.ext (hj'.symm.trans (by rw [hj_eq]))

private lemma induce_compl_edgeCrit_prop {U : Type*} (F : SimpleGraph U)
    (hcrit : F.IsEdgeCritical) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hχ : F.chromaticNumber = (ℓ + 1 : ℕ)) :
    ∃ (u₀ : U),
      let F₀ := F.induce ({u₀}ᶜ : Set U)
      2 ≤ F₀.chromaticNumber.toNat ∧ F₀.chromaticNumber.toNat ≤ ℓ ∧
      F₀.chromaticNumber = (F₀.chromaticNumber.toNat : ℕ) ∧
      ∀ {V : Type*} (H : SimpleGraph V), F.Free H →
        ∀ x : V, F₀.Free (H.induce (H.neighborSet x)) := by
  obtain ⟨u₀, v₀, huv₀, hdel_col⟩ := (isEdgeCritical_iff_exists_adj_colorable hχ).mp hcrit
  let F₀ := F.induce ({u₀}ᶜ : Set U)
  have hF₀_col : F₀.Colorable ℓ := by
    obtain ⟨C⟩ := hdel_col
    refine ⟨Coloring.mk (fun w ↦ C w.val) fun {a b} hab ↦ C.valid ?_⟩
    rw [deleteEdges_adj]
    refine ⟨hab, fun hpair ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hpair
    rcases hpair with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact a.property ha
    · exact b.property hb
  have hF₀_not1 : ¬ F₀.Colorable 1 := by
    intro h1
    have hbot : F₀ = ⊥ := colorable_one_iff.mp h1
    have hF2 : F.Colorable 2 := by
      classical
      refine ⟨Coloring.mk (fun u ↦ if u = u₀ then (0 : Fin 2) else 1) fun {a b} hab ↦ ?_⟩
      by_cases ha : a = u₀ <;> by_cases hb : b = u₀
      · subst ha hb; exact absurd hab (F.loopless.irrefl _)
      · simp [ha, hb]
      · simp [ha, hb]
      · have hadj : F₀.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
        rw [hbot] at hadj
        exact False.elim hadj
    have hle : F.chromaticNumber ≤ (2 : ℕ) := hF2.chromaticNumber_le
    rw [hχ] at hle
    have h2 : ℓ + 1 ≤ 2 := by exact_mod_cast hle
    omega
  have hle_ℓ : F₀.chromaticNumber ≤ (ℓ : ℕ) := hF₀_col.chromaticNumber_le
  have hne_top : F₀.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top ℓ) hle_ℓ
  set c := F₀.chromaticNumber.toNat
  have hc_cast : (c : ℕ∞) = F₀.chromaticNumber := ENat.natCast_toNat hne_top
  have hc_le : c ≤ ℓ := by
    rw [← hc_cast] at hle_ℓ
    exact Nat.cast_le.mp hle_ℓ
  have hc_ge : 2 ≤ c := by
    by_contra hlt
    have hc1 : c ≤ 1 := by omega
    have hcol1 : F₀.Colorable 1 := (chromaticNumber_le_iff_colorable.mp
      (by rw [← hc_cast]; exact Nat.cast_le.mpr hc1))
    exact hF₀_not1 hcol1
  refine ⟨u₀, hc_ge, hc_le, hc_cast.symm, fun H hfree x ⟨f⟩ ↦ ?_⟩
  classical
  let g : U → _ := fun u ↦ if hu : u = u₀ then x else (f ⟨u, hu⟩).val
  have hg_inj : Function.Injective g := fun a b hEq ↦ by
    by_cases ha : a = u₀ <;> by_cases hb : b = u₀
    · exact ha.trans hb.symm
    · simp only [g, ha, hb, ↓reduceDIte] at hEq
      have hadj : H.Adj x (f ⟨b, hb⟩).val := (f ⟨b, hb⟩).property
      exact absurd hEq.symm (H.ne_of_adj hadj).symm
    · simp only [g, ha, hb, ↓reduceDIte] at hEq
      have hadj : H.Adj x (f ⟨a, ha⟩).val := (f ⟨a, ha⟩).property
      exact absurd hEq (H.ne_of_adj hadj).symm
    · simp only [g, ha, hb, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (f.injective (Subtype.ext hEq))
  refine hfree ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, hg_inj⟩⟩
  by_cases ha : a = u₀
  · have hb : b ≠ u₀ := fun h ↦ by subst ha h; exact F.loopless.irrefl _ hab
    simp only [g, ha, hb, ↓reduceDIte]
    exact (f ⟨b, hb⟩).property
  · by_cases hb : b = u₀
    · simp only [g, ha, hb, ↓reduceDIte]
      exact ((f ⟨a, ha⟩).property).symm
    · simp only [g, ha, hb, ↓reduceDIte]
      exact f.toHom.map_adj hab

private lemma card_cliqueFinset_fin_one_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : #(G.cliqueFinset 1) = Fintype.card V := by
  have heq : G.cliqueFinset 1 = Finset.univ.image (fun v : V ↦ ({v} : Finset V)) := by
    ext S
    simp only [mem_cliqueFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hcard⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact isNClique_singleton.mpr rfl
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Finset.singleton_injective h),
    Finset.card_univ]

private lemma card_cliqueFinset_neighbor_bound {U : Type*} [Finite U] (F : SimpleGraph U)
    (hcrit : F.IsEdgeCritical) {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hχ : F.chromaticNumber = (ℓ + 1 : ℕ))
    (hr2 : 2 ≤ r) (hrℓ : r ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ (m : ℕ), M₀ ≤ m →
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
        Fintype.card V = m → F.Free H → ∀ x : V,
        (#((H.induce (H.neighborSet x)).cliqueFinset (r - 1)) : ℝ) ≤
          ((ℓ - 1).choose (r - 1) : ℝ) * ((H.degree x : ℝ) / ((ℓ : ℝ) - 1) + 1) ^ (r - 1) +
            ε * (m : ℝ) ^ (r - 1) := by
  classical
  rcases eq_or_lt_of_le hr2 with rfl | hr3
  · refine ⟨0, fun m _ V _ _ H _ _ _ x ↦ ?_⟩
    have h1 : #((H.induce (H.neighborSet x)).cliqueFinset 1) = H.degree x := by
      rw [card_cliqueFinset_fin_one_eq, H.card_neighborSet_eq_degree]
    have hℓ_sub : 1 ≤ ((ℓ : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith
    have hch : ((ℓ - 1).choose 1 : ℝ) = ((ℓ : ℝ) - 1) := by
      rw [Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_one]
    have hmain : (H.degree x : ℝ) ≤
        ((ℓ - 1).choose 1 : ℝ) * ((H.degree x : ℝ) / ((ℓ : ℝ) - 1) + 1) ^ 1 := by
      rw [pow_one, hch, mul_add, mul_div_cancel₀ _ (by linarith), mul_one]
      linarith
    have hm_nonneg : 0 ≤ ε * (m : ℝ) ^ 1 := by positivity
    have hpow1 : (2 - 1 : ℕ) = 1 := rfl
    rw [hpow1, h1]
    linarith
  · obtain ⟨u₀, hc_ge, hc_le, hc_eq, hNfree⟩ := induce_compl_edgeCrit_prop F hcrit hℓ hχ
    let F₀ := F.induce ({u₀}ᶜ : Set U)
    set c := F₀.chromaticNumber.toNat
    obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp
      (eventually_generalizedExtremalNumber_le_top_add (⊤ : SimpleGraph (Fin (r - 1))) F₀
        hc_ge hc_eq hε)
    simp only [Fintype.card_fin] at hD₀
    have htend : Tendsto (fun m : ℕ ↦ ε * (m : ℝ) ^ (r - 1)) atTop atTop :=
      (tendsto_pow_atTop (by omega : r - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop
        |>.const_mul_atTop hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htend.eventually_ge_atTop ((D₀ : ℝ) ^ (r - 1)))
    refine ⟨M₀, fun m hm V _ _ H _ hVm hfree x ↦ ?_⟩
    set d := H.degree x
    have hd_card : Fintype.card (H.neighborSet x) = d := H.card_neighborSet_eq_degree x
    have hfree_N : F₀.Free (H.induce (H.neighborSet x)) := hNfree H hfree x
    have hcount_le_ex : #((H.induce (H.neighborSet x)).cliqueFinset (r - 1)) ≤
        generalizedExtremalNumber d (⊤ : SimpleGraph (Fin (r - 1))) F₀ := by
      rw [← copyCount_top_eq_card_cliqueFinset]
      exact copyCount_le_generalizedExtremalNumber hd_card hfree_N
    by_cases hd_ge : D₀ ≤ d
    · have hex_F₀ : (generalizedExtremalNumber d (⊤ : SimpleGraph (Fin (r - 1))) F₀ : ℝ) ≤
          (generalizedExtremalNumber d (⊤ : SimpleGraph (Fin (r - 1)))
            (⊤ : SimpleGraph (Fin c)) : ℝ) + ε * (d : ℝ) ^ (r - 1) := hD₀ d hd_ge
      have hex_c_le : generalizedExtremalNumber d (⊤ : SimpleGraph (Fin (r - 1)))
            (⊤ : SimpleGraph (Fin c)) ≤
          (turanGraph d (ℓ - 1)).copyCount (⊤ : SimpleGraph (Fin (r - 1))) := by
        by_cases hcr : c ≤ r - 1
        · have hzero : generalizedExtremalNumber d (⊤ : SimpleGraph (Fin (r - 1)))
              (⊤ : SimpleGraph (Fin c)) = 0 := by
            rw [← Nat.le_zero, generalizedExtremalNumber_le_iff]
            intro G' hG'free
            rw [Nat.le_zero, copyCount_eq_zero]
            intro hcont
            have hemb : (⊤ : SimpleGraph (Fin c)) ⊑ (⊤ : SimpleGraph (Fin (r - 1))) :=
              ⟨⟨⟨Fin.castLE hcr, fun hij hEq ↦ hij (Fin.castLE_injective hcr hEq)⟩,
                Fin.castLE_injective hcr⟩⟩
            exact hG'free (hemb.trans hcont)
          rw [hzero]; exact Nat.zero_le _
        · push Not at hcr
          obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
          have hrc' : r - 1 ≤ c' := by omega
          have hrℓ' : r - 1 ≤ ℓ' := by omega
          have : NeZero c' := ⟨by omega⟩
          have hT_free : (⊤ : SimpleGraph (Fin (ℓ' + 1))).Free (turanGraph d c') := by
            refine free_of_colorable (fun hcol ↦ ?_)
              ((Colorable.turanGraph d c').mono (show c' ≤ ℓ' by omega))
            have hle : (ℓ' + 1 : ℕ∞) ≤ ℓ' := by
              simpa [chromaticNumber_top] using hcol.chromaticNumber_le
            have hle' : ℓ' + 1 ≤ ℓ' := by exact_mod_cast hle
            omega
          rw [hc',
            generalizedExtremalNumber_top_top_eq_copyCount_turanGraph (by omega : 1 ≤ r - 1) hrc' d]
          have hle_ext := copyCount_le_generalizedExtremalNumber (Fintype.card_fin d) hT_free
            (H := (⊤ : SimpleGraph (Fin (r - 1))))
          rw [generalizedExtremalNumber_top_top_eq_copyCount_turanGraph
            (by omega : 1 ≤ r - 1) hrℓ' d] at hle_ext
          simpa only [hℓ', Nat.add_sub_cancel] using hle_ext
      have htur_le :
          ((turanGraph d (ℓ - 1)).copyCount (⊤ : SimpleGraph (Fin (r - 1))) : ℝ) ≤
            ((ℓ - 1).choose (r - 1) : ℝ) * ((d : ℝ) / ((ℓ : ℝ) - 1) + 1) ^ (r - 1) := by
        rw [copyCount_top_eq_card_cliqueFinset]
        have hnat := card_cliqueFinset_turanGraph_le (n := d) (k := ℓ - 1) (s := r - 1) (by omega)
        have hreal : (#((turanGraph d (ℓ - 1)).cliqueFinset (r - 1)) : ℝ) ≤
            ((ℓ - 1).choose (r - 1) : ℝ) * (((d / (ℓ - 1) : ℕ) : ℝ) + 1) ^ (r - 1) := by
          exact_mod_cast hnat
        have hdiv : ((d / (ℓ - 1) : ℕ) : ℝ) ≤ (d : ℝ) / ((ℓ : ℝ) - 1) := by
          have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
            linarith
          rw [le_div_iff₀ hℓ_pos]
          have hnat_mul : d / (ℓ - 1) * (ℓ - 1) ≤ d := Nat.div_mul_le_self d (ℓ - 1)
          have hcast : ((d / (ℓ - 1) : ℕ) : ℝ) * ((ℓ - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast hnat_mul
          rwa [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at hcast
        calc (#((turanGraph d (ℓ - 1)).cliqueFinset (r - 1)) : ℝ)
            ≤ ((ℓ - 1).choose (r - 1) : ℝ) * (((d / (ℓ - 1) : ℕ) : ℝ) + 1) ^ (r - 1) := hreal
          _ ≤ ((ℓ - 1).choose (r - 1) : ℝ) * ((d : ℝ) / ((ℓ : ℝ) - 1) + 1) ^ (r - 1) := by
              gcongr
      have hd_le_m : d ≤ m := by
        rw [← hVm]
        exact (H.degree_lt_card_verts x).le
      have hcountR : (#((H.induce (H.neighborSet x)).cliqueFinset (r - 1)) : ℝ) ≤
          (generalizedExtremalNumber d (⊤ : SimpleGraph (Fin (r - 1))) F₀ : ℝ) := by
        exact_mod_cast hcount_le_ex
      have hexcR : (generalizedExtremalNumber d (⊤ : SimpleGraph (Fin (r - 1)))
            (⊤ : SimpleGraph (Fin c)) : ℝ) ≤
          ((turanGraph d (ℓ - 1)).copyCount (⊤ : SimpleGraph (Fin (r - 1))) : ℝ) := by
        exact_mod_cast hex_c_le
      have hdm : ε * (d : ℝ) ^ (r - 1) ≤ ε * (m : ℝ) ^ (r - 1) := by
        have : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hd_le_m
        gcongr
      linarith
    · push Not at hd_ge
      have hsub_le : #((H.induce (H.neighborSet x)).cliqueFinset (r - 1)) ≤ D₀ ^ (r - 1) := by
        have h1 : #((H.induce (H.neighborSet x)).cliqueFinset (r - 1)) ≤ d.choose (r - 1) := by
          have hsub : (H.induce (H.neighborSet x)).cliqueFinset (r - 1) ⊆
              (Finset.univ : Finset (H.neighborSet x)).powersetCard (r - 1) := fun S hS ↦
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_cliqueFinset_iff.mp hS).card_eq⟩
          exact (Finset.card_le_card hsub).trans (by
            rw [Finset.card_powersetCard, Finset.card_univ, hd_card])
        have h2 : d.choose (r - 1) ≤ d ^ (r - 1) := by
          calc d.choose (r - 1)
              ≤ d.descFactorial (r - 1) := by
                have := Nat.descFactorial_eq_factorial_mul_choose d (r - 1)
                have hpos : 0 < (r - 1).factorial := Nat.factorial_pos _
                nlinarith
            _ ≤ d ^ (r - 1) := Nat.descFactorial_le_pow d (r - 1)
        exact h1.trans (h2.trans (Nat.pow_le_pow_left hd_ge.le _))
      have hsubR : (#((H.induce (H.neighborSet x)).cliqueFinset (r - 1)) : ℝ) ≤
          (D₀ : ℝ) ^ (r - 1) := by
        exact_mod_cast hsub_le
      have hℓ_sub_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        linarith
      have hmain_nonneg : 0 ≤ ((ℓ - 1).choose (r - 1) : ℝ) *
          ((d : ℝ) / ((ℓ : ℝ) - 1) + 1) ^ (r - 1) := by positivity
      linarith [hM₀ m hm]

private def induceSubsetEraseIso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (x : (S : Set V)) :
    G.induce ((S.erase x.val : Finset V) : Set V) ≃g
      (G.induce (S : Set V)).induce ({x}ᶜ : Set (S : Set V)) where
  toFun v := ⟨⟨v.val, Finset.mem_of_mem_erase v.property⟩,
    fun h ↦ (Finset.mem_erase.mp v.property).1 (congrArg Subtype.val h)⟩
  invFun v := ⟨v.val.val, Finset.mem_erase.mpr ⟨fun h ↦ v.property (Subtype.ext h), v.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma tendsto_turan_step_ratio (ℓ s : ℕ) (hℓ : 1 ≤ ℓ) :
    Tendsto (fun m : ℕ ↦ ((m / ℓ : ℕ) : ℝ) ^ s / (m : ℝ) ^ s) atTop (𝓝 ((1 / (ℓ : ℝ)) ^ s)) := by
  have ht1 : Tendsto (fun m : ℕ ↦ ((m / ℓ : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 (1 / (ℓ : ℝ))) := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    have hle : ∀ᶠ m : ℕ in atTop,
        1 / (ℓ : ℝ) - 1 / (m : ℝ) ≤ ((m / ℓ : ℕ) : ℝ) / (m : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hdm : (ℓ : ℝ) * ((m / ℓ : ℕ) : ℝ) + (m % ℓ : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.div_add_mod m ℓ
      have hmod : (m % ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast Nat.mod_lt m hℓ
      have hdiv_ge : (m : ℝ) / (ℓ : ℝ) - 1 ≤ ((m / ℓ : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add]
        rw [div_le_iff₀ hℓ_pos]
        nlinarith
      calc 1 / (ℓ : ℝ) - 1 / (m : ℝ)
          = ((m : ℝ) / (ℓ : ℝ) - 1) / (m : ℝ) := by field_simp
        _ ≤ ((m / ℓ : ℕ) : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hdiv_ge hm_pos.le
    have hge : ∀ᶠ m : ℕ in atTop,
        ((m / ℓ : ℕ) : ℝ) / (m : ℝ) ≤ 1 / (ℓ : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hmul : ((m / ℓ : ℕ) : ℝ) * (ℓ : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self m ℓ
      calc ((m / ℓ : ℕ) : ℝ) / (m : ℝ)
          ≤ ((m : ℝ) / (ℓ : ℝ)) / (m : ℝ) :=
            div_le_div_of_nonneg_right ((le_div_iff₀ hℓ_pos).mpr hmul) hm_pos.le
        _ = 1 / (ℓ : ℝ) := by field_simp
    have hlow : Tendsto (fun m : ℕ ↦ 1 / (ℓ : ℝ) - 1 / (m : ℝ)) atTop (𝓝 (1 / (ℓ : ℝ))) := by
      simpa using (tendsto_const_nhds (x := 1 / (ℓ : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hle hge
  have heq : (fun m : ℕ ↦ ((m / ℓ : ℕ) : ℝ) ^ s / (m : ℝ) ^ s) =
      (fun m : ℕ ↦ (((m / ℓ : ℕ) : ℝ) / (m : ℝ)) ^ s) := by
    funext m; rw [div_pow]
  rw [heq]
  exact ht1.pow s

private lemma tendsto_add_one_div_pow (β : ℝ) (s : ℕ) :
    Tendsto (fun m : ℕ ↦ (β + 1 / (m : ℝ)) ^ s) atTop (𝓝 (β ^ s)) := by
  have h1 : Tendsto (fun m : ℕ ↦ β + 1 / (m : ℝ)) atTop (𝓝 β) := by
    simpa using (tendsto_const_nhds (x := β)).add
      (tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_id)
  exact h1.pow s

/-- **Gerbner's edge-critical clique stability theorem.** If `F` is a finite edge-critical graph
with `F.chromaticNumber = ℓ + 1` (`2 ≤ ℓ`) and `2 ≤ r ≤ ℓ`, then there exist `c > 0` and `N₀ : ℕ`
such that every `F`-free graph `G` on `Fin n` (`n ≥ N₀`) with `¬ G.Colorable ℓ` has at least
`c * n ^ (r - 1)` fewer copies of `K_r` than `turanGraph n ℓ`. -/
theorem exists_copyCount_top_sub_ge_of_isEdgeCritical
    {U : Type*} [Finite U] (F : SimpleGraph U) (hcrit : F.IsEdgeCritical)
    {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hχ : F.chromaticNumber = (ℓ + 1 : ℕ))
    (hr2 : 2 ≤ r) (hrℓ : r ≤ ℓ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        F.Free G → ¬ G.Colorable ℓ →
        c * (n : ℝ) ^ (r - 1) ≤
          ((turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) -
            (G.copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) := by
  classical
  obtain ⟨ζ, hζ, N₁, hminDeg⟩ := exists_colorable_of_isEdgeCritical_minDegree_ge.{0} F hcrit hℓ hχ
  let s : ℕ := r - 1
  have hs1 : 1 ≤ s := by omega
  let ζ' : ℝ := min ζ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ_sub_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hζ'_pos : 0 < ζ' := lt_min hζ (div_pos hℓ_sub_pos (by positivity))
  have hζ'_le : ζ' ≤ ζ := min_le_left _ _
  let α : ℝ := 1 / (ℓ : ℝ)
  let β : ℝ := 1 / (ℓ : ℝ) - ζ' / ((ℓ : ℝ) - 1)
  have hβ_pos : 0 < β := by
    have hle : ζ' ≤ ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) := min_le_right _ _
    have hdiv : ζ' / ((ℓ : ℝ) - 1) ≤ 1 / (2 * (ℓ : ℝ)) := by
      rw [div_le_iff₀ hℓ_sub_pos]
      calc ζ' ≤ ((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) := hle
        _ = 1 / (2 * (ℓ : ℝ)) * ((ℓ : ℝ) - 1) := by ring
    dsimp only [β]
    have : 1 / (2 * (ℓ : ℝ)) < 1 / (ℓ : ℝ) := by
      rw [one_div_lt_one_div (by positivity) hℓ_pos]; linarith
    linarith
  have hβ_lt_α : β < α := by
    dsimp only [α, β]
    linarith [div_pos hζ'_pos hℓ_sub_pos]
  have hpow_lt : β ^ s < α ^ s := pow_lt_pow_left₀ hβ_lt_α hβ_pos.le (by omega)
  let C : ℝ := ((ℓ - 1).choose s : ℝ)
  have hC_pos : 0 < C := by
    dsimp only [C]
    exact_mod_cast Nat.choose_pos (by omega : s ≤ ℓ - 1)
  let η : ℝ := C * (α ^ s - β ^ s)
  have hη_pos : 0 < η := mul_pos hC_pos (sub_pos.mpr hpow_lt)
  let ε₁ : ℝ := η / (4 * (2 : ℝ) ^ s)
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨M₁, hM₁⟩ := card_cliqueFinset_neighbor_bound F hcrit hℓ hχ hr2 hrℓ hε₁_pos
  let ε₂ : ℝ := η / 8
  have hε₂_pos : 0 < ε₂ := by positivity
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (eventually_generalizedExtremalNumber_le_top_add (⊤ : SimpleGraph (Fin r)) F
      (by omega : 2 ≤ ℓ + 1) hχ hε₂_pos)
  have hlim₃ : α ^ s - η / (8 * C) < (1 / (ℓ : ℝ)) ^ s := by
    dsimp only [α]
    linarith [div_pos hη_pos (by positivity : (0 : ℝ) < 8 * C)]
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp
    ((tendsto_turan_step_ratio ℓ s (by omega)).eventually (eventually_ge_nhds hlim₃))
  have hlim₄ : β ^ s < β ^ s + η / (4 * C) := by
    linarith [div_pos hη_pos (by positivity : (0 : ℝ) < 4 * C)]
  obtain ⟨M₄, hM₄⟩ := eventually_atTop.mp
    ((tendsto_add_one_div_pow β s).eventually (eventually_le_nhds hlim₄))
  let M : ℕ := max (max N₁ 4) (max (max M₁ M₂) (max M₃ M₄))
  let stepCoeff : ℝ := η / 4
  have hstep_pos : 0 < stepCoeff := by positivity
  let c : ℝ := (η / 8) * (1 / 3 : ℝ) ^ s
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, 2 * M, fun n hn G _ hfree hnotCol ↦ ?_⟩
  have hM_le_half : M ≤ n / 2 := by omega
  have h4_le_half : 4 ≤ n / 2 := ((le_max_right N₁ 4).trans (le_max_left _ _)).trans hM_le_half
  have hN₁_le_half : N₁ ≤ n / 2 := ((le_max_left N₁ 4).trans (le_max_left _ _)).trans hM_le_half
  have hM₁_le_half : M₁ ≤ n / 2 :=
    ((le_max_left M₁ M₂).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hM_le_half)
  have hM₂_le_half : M₂ ≤ n / 2 :=
    ((le_max_right M₁ M₂).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hM_le_half)
  have hM₃_le_half : M₃ ≤ n / 2 :=
    ((le_max_left M₃ M₄).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM_le_half)
  have hM₄_le_half : M₄ ≤ n / 2 :=
    ((le_max_right M₃ M₄).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM_le_half)
  let gap (S : Finset (Fin n)) : ℝ :=
    ((turanGraph S.card ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) -
      ((G.induce (S : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ)
  let step : ℝ := stepCoeff * ((n / 2 : ℕ) : ℝ) ^ s
  have hstep_nonneg : 0 ≤ step := by positivity
  let P : Finset (Finset (Fin n)) := Finset.univ.powerset.filter fun S ↦
    n / 2 ≤ S.card ∧ gap S + ((n - S.card : ℕ) : ℝ) * step ≤ gap Finset.univ
  have huniv_mem : Finset.univ ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]; exact Nat.div_le_self n 2
    · rw [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  obtain ⟨S, hSP, hSmin⟩ := Finset.exists_min_image P Finset.card ⟨Finset.univ, huniv_mem⟩
  obtain ⟨-, hS_half, hS_gap⟩ := Finset.mem_filter.mp hSP
  have hiso_univ : G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hgap_univ : gap Finset.univ =
      ((turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) -
        (G.copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) := by
    dsimp only [gap]
    rw [Finset.card_univ, Fintype.card_fin, copyCount_iso_congr hiso_univ .refl]
  have hS_free : F.Free (G.induce (S : Set (Fin n))) := fun h ↦
    hfree (h.trans ⟨Copy.induce G (S : Set (Fin n))⟩)
  have hhalf_ge_n3 : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod n 2
    have hmod : n % 2 ≤ 1 := by omega
    have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    have h4 : (4 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h4_le_half
    linarith
  have hc_le_half : c * (n : ℝ) ^ s ≤ (η / 8) * ((n / 2 : ℕ) : ℝ) ^ s := by
    calc c * (n : ℝ) ^ s
        = (η / 8) * ((n : ℝ) / 3) ^ s := by dsimp only [c]; ring
      _ ≤ (η / 8) * ((n / 2 : ℕ) : ℝ) ^ s := by gcongr
  by_cases hS_col : (G.induce (S : Set (Fin n))).Colorable ℓ
  · have hS_ne_univ : S ≠ Finset.univ := by
      intro hEq
      subst hEq
      exact hnotCol (hS_col.of_hom hiso_univ.symm.toHom)
    have hS_lt_n : S.card < n := by
      have hssub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hS_ne_univ
      calc S.card < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card hssub
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    have hS_cf : (G.induce (S : Set (Fin n))).CliqueFree (ℓ + 1) :=
      hS_col.cliqueFree (Nat.lt_succ_self ℓ)
    have hS_top_free : (⊤ : SimpleGraph (Fin (ℓ + 1))).Free (G.induce (S : Set (Fin n))) :=
      cliqueFree_iff_free_top_fin.mp hS_cf
    have hS_le_ext : (G.induce (S : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) ≤
        generalizedExtremalNumber S.card (⊤ : SimpleGraph (Fin r))
          (⊤ : SimpleGraph (Fin (ℓ + 1))) :=
      copyCount_le_generalizedExtremalNumber (Fintype.card_coe S) hS_top_free
    rw [generalizedExtremalNumber_top_top_eq_copyCount_turanGraph
      (by omega) hrℓ S.card] at hS_le_ext
    have hgapS_nonneg : 0 ≤ gap S := by
      have : ((G.induce (S : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) ≤
          ((turanGraph S.card ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) := by
        exact_mod_cast hS_le_ext
      dsimp only [gap]; linarith
    have h1_le_sub : (1 : ℝ) ≤ ((n - S.card : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ n - S.card)
    have hstep_le : step ≤ ((n - S.card : ℕ) : ℝ) * step :=
      le_mul_of_one_le_left hstep_nonneg h1_le_sub
    have hfinal : (η / 8) * ((n / 2 : ℕ) : ℝ) ^ s ≤ gap Finset.univ := by
      have h1 : step ≤ gap Finset.univ := by linarith only [hS_gap, hgapS_nonneg, hstep_le]
      dsimp only [step, stepCoeff] at h1
      exact (mul_le_mul_of_nonneg_right (by linarith only [hη_pos] : η / 8 ≤ η / 4)
        (by positivity : (0 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) ^ s)).trans h1
    rw [← hgap_univ]
    exact hc_le_half.trans hfinal
  · by_cases hS_eq_half : S.card = n / 2
    · have hhalf_ge_M₂ : M₂ ≤ S.card := hS_eq_half ▸ hM₂_le_half
      have hS_bound := hM₂ S.card hhalf_ge_M₂
      simp only [Fintype.card_fin] at hS_bound
      have hS_copy_le : ((G.induce (S : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) ≤
          (generalizedExtremalNumber S.card (⊤ : SimpleGraph (Fin r)) F : ℝ) := by
        exact_mod_cast copyCount_le_generalizedExtremalNumber (Fintype.card_coe S) hS_free
          (H := (⊤ : SimpleGraph (Fin r)))
      rw [generalizedExtremalNumber_top_top_eq_copyCount_turanGraph
        (by omega) hrℓ S.card] at hS_bound
      have hS_total : ((G.induce (S : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) ≤
          ((turanGraph S.card ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) +
            ε₂ * (S.card : ℝ) ^ r := hS_copy_le.trans hS_bound
      have hgapS_ge : - (ε₂ * (S.card : ℝ) ^ r) ≤ gap S := by
        dsimp only [gap]; linarith only [hS_total]
      have hsub_ge : (S.card : ℝ) ≤ ((n - S.card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : S.card ≤ n - S.card)
      have hpow_r : (S.card : ℝ) * (S.card : ℝ) ^ s = (S.card : ℝ) ^ r := by
        rw [← pow_succ', show s + 1 = r by omega]
      have hcomb : (stepCoeff - ε₂) * (S.card : ℝ) ^ r ≤ gap Finset.univ := by
        have hstep_r_nonneg : 0 ≤ stepCoeff * (S.card : ℝ) ^ s := by positivity
        have hstep_eq : step = stepCoeff * (S.card : ℝ) ^ s := by
          dsimp only [step]
          rw [show ((n / 2 : ℕ) : ℝ) = (S.card : ℝ) by exact_mod_cast hS_eq_half.symm]
        have hmul_step : (S.card : ℝ) * (stepCoeff * (S.card : ℝ) ^ s) ≤
            ((n - S.card : ℕ) : ℝ) * step := by
          rw [hstep_eq]
          exact mul_le_mul_of_nonneg_right hsub_ge hstep_r_nonneg
        have hlhs : (stepCoeff - ε₂) * (S.card : ℝ) ^ r =
            (S.card : ℝ) * (stepCoeff * (S.card : ℝ) ^ s) - ε₂ * (S.card : ℝ) ^ r := by
          rw [← hpow_r]; ring
        linarith only [hlhs, hmul_step, hgapS_ge, hS_gap]
      have hSr_ge : ((n / 2 : ℕ) : ℝ) ^ s ≤ (S.card : ℝ) ^ r := by
        rw [← hpow_r, hS_eq_half]
        have h1 : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n / 2)
        exact le_mul_of_one_le_left (by positivity) h1
      have hcoeff : η / 8 ≤ stepCoeff - ε₂ := by dsimp only [stepCoeff, ε₂]; linarith only []
      rw [← hgap_univ]
      calc c * (n : ℝ) ^ s
          ≤ (η / 8) * ((n / 2 : ℕ) : ℝ) ^ s := hc_le_half
        _ ≤ (stepCoeff - ε₂) * (S.card : ℝ) ^ r := by
            exact mul_le_mul hcoeff hSr_ge (by positivity)
              (by dsimp only [stepCoeff, ε₂]; linarith only [hη_pos])
        _ ≤ gap Finset.univ := hcomb
    · exfalso
      have hm_ge_half : n / 2 ≤ S.card - 1 := by omega
      set m' := S.card - 1
      have hSm' : S.card = m' + 1 := by omega
      have hS_card_eq : Fintype.card (S : Set (Fin n)) = S.card := Fintype.card_coe S
      have hS_ge_N₁ : N₁ ≤ Fintype.card (S : Set (Fin n)) := by
        rw [hS_card_eq]; exact hN₁_le_half.trans hS_half
      have hmin_lt : ((G.induce (S : Set (Fin n))).minDegree : ℝ) <
          (1 - 1 / (ℓ : ℝ) - ζ) * ((Fintype.card (S : Set (Fin n)) : ℝ) - 1) := by
        by_contra hge
        push Not at hge
        exact hS_col (hminDeg (G.induce (S : Set (Fin n))) hS_ge_N₁ hS_free hge)
      have hS_ne : Nonempty (S : Set (Fin n)) :=
        Finset.Nonempty.to_subtype (Finset.card_pos.mp (by omega))
      obtain ⟨x, hx_deg⟩ := exists_minimal_degree_vertex (G.induce (S : Set (Fin n)))
      rw [hx_deg, hS_card_eq, hSm'] at hmin_lt
      have hx_lt_ζ' : ((G.induce (S : Set (Fin n))).degree x : ℝ) <
          (1 - 1 / (ℓ : ℝ) - ζ') * (m' : ℝ) := by
        have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
        have h1 : ((m' + 1 : ℕ) : ℝ) - 1 = (m' : ℝ) := by push_cast; ring
        rw [h1] at hmin_lt
        have h2 : (1 - 1 / (ℓ : ℝ) - ζ) * (m' : ℝ) ≤ (1 - 1 / (ℓ : ℝ) - ζ') * (m' : ℝ) := by
          gcongr
        exact hmin_lt.trans_le h2
      let S' := S.erase x.val
      have hS'_card : S'.card = m' := Finset.card_erase_of_mem x.property
      have hG_split := card_cliqueFinset_eq_add_induce_compl (G.induce (S : Set (Fin n))) r x
      have hiso_S' := induceSubsetEraseIso G S x
      have hS'_compl_eq :
          #(((G.induce (S : Set (Fin n))).induce ({x}ᶜ : Set (S : Set (Fin n)))).cliqueFinset r) =
            #((G.induce (S' : Set (Fin n))).cliqueFinset r) := by
        rw [← copyCount_top_eq_card_cliqueFinset, ← copyCount_top_eq_card_cliqueFinset]
        exact copyCount_iso_congr hiso_S'.symm .refl
      have hG_diff :
          ((G.induce (S : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) -
            ((G.induce (S' : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) ≤
          (#(((G.induce (S : Set (Fin n))).induce
            ((G.induce (S : Set (Fin n))).neighborSet x)).cliqueFinset (r - 1)) : ℝ) := by
        rw [copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset]
        have hnat1 := hG_split
        rw [hS'_compl_eq] at hnat1
        have hnat2 := card_filter_mem_cliqueFinset_le_neighbor (G.induce (S : Set (Fin n))) r x
        have hnat_sub : #((G.induce (S : Set (Fin n))).cliqueFinset r) -
            #((G.induce (S' : Set (Fin n))).cliqueFinset r) ≤
            #(((G.induce (S : Set (Fin n))).induce
              ((G.induce (S : Set (Fin n))).neighborSet x)).cliqueFinset (r - 1)) := by omega
        have hle_sub : #((G.induce (S' : Set (Fin n))).cliqueFinset r) ≤
            #((G.induce (S : Set (Fin n))).cliqueFinset r) := by omega
        rw [← Nat.cast_sub hle_sub]
        exact_mod_cast hnat_sub
      have hN_bound := hM₁ (m' + 1) (by omega) (G.induce (S : Set (Fin n)))
        (by rw [hS_card_eq, hSm']) hS_free x
      have hdeg_div : ((G.induce (S : Set (Fin n))).degree x : ℝ) / ((ℓ : ℝ) - 1) ≤
          β * (m' : ℝ) := by
        have hnum : (1 - 1 / (ℓ : ℝ) - ζ') / ((ℓ : ℝ) - 1) = β := by
          dsimp only [β]
          field_simp [hℓ_sub_pos.ne', hℓ_pos.ne']
        have h1 : ((G.induce (S : Set (Fin n))).degree x : ℝ) / ((ℓ : ℝ) - 1) ≤
            ((1 - 1 / (ℓ : ℝ) - ζ') * (m' : ℝ)) / ((ℓ : ℝ) - 1) :=
          div_le_div_of_nonneg_right hx_lt_ζ'.le hℓ_sub_pos.le
        calc ((G.induce (S : Set (Fin n))).degree x : ℝ) / ((ℓ : ℝ) - 1)
            ≤ ((1 - 1 / (ℓ : ℝ) - ζ') * (m' : ℝ)) / ((ℓ : ℝ) - 1) := h1
          _ = ((1 - 1 / (ℓ : ℝ) - ζ') / ((ℓ : ℝ) - 1)) * (m' : ℝ) := by ring
          _ = β * (m' : ℝ) := by rw [hnum]
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
      have hpow_m'1 : ((m' + 1 : ℕ) : ℝ) ^ s ≤ (2 : ℝ) ^ s * (m' : ℝ) ^ s := by
        have hle : ((m' + 1 : ℕ) : ℝ) ≤ 2 * (m' : ℝ) := by
          exact_mod_cast (by omega : m' + 1 ≤ 2 * m')
        calc ((m' + 1 : ℕ) : ℝ) ^ s
            ≤ (2 * (m' : ℝ)) ^ s := by gcongr
          _ = (2 : ℝ) ^ s * (m' : ℝ) ^ s := by rw [mul_pow]
      have hM₄_bound : C * (β + 1 / (m' : ℝ)) ^ s ≤ C * β ^ s + η / 4 := by
        have h := hM₄ m' (hM₄_le_half.trans hm_ge_half)
        have h1 := mul_le_mul_of_nonneg_left h hC_pos.le
        calc C * (β + 1 / (m' : ℝ)) ^ s
            ≤ C * (β ^ s + η / (4 * C)) := h1
          _ = C * β ^ s + η / 4 := by field_simp [hC_pos.ne']
      have hloss_le :
          ((G.induce (S : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) -
            ((G.induce (S' : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) ≤
          (C * β ^ s + η / 2) * (m' : ℝ) ^ s := by
        have hbr : ((G.induce (S : Set (Fin n))).degree x : ℝ) / ((ℓ : ℝ) - 1) + 1 ≤
            (β + 1 / (m' : ℝ)) * (m' : ℝ) := by
          calc ((G.induce (S : Set (Fin n))).degree x : ℝ) / ((ℓ : ℝ) - 1) + 1
              ≤ β * (m' : ℝ) + 1 := by linarith only [hdeg_div]
            _ = (β + 1 / (m' : ℝ)) * (m' : ℝ) := by field_simp [hm'_pos.ne']
        have hterm1 : C * (((G.induce (S : Set (Fin n))).degree x : ℝ) / ((ℓ : ℝ) - 1) + 1) ^ s ≤
            (C * β ^ s + η / 4) * (m' : ℝ) ^ s := by
          calc C * (((G.induce (S : Set (Fin n))).degree x : ℝ) / ((ℓ : ℝ) - 1) + 1) ^ s
              ≤ C * ((β + 1 / (m' : ℝ)) * (m' : ℝ)) ^ s := by gcongr
            _ = (C * (β + 1 / (m' : ℝ)) ^ s) * (m' : ℝ) ^ s := by rw [mul_pow]; ring
            _ ≤ (C * β ^ s + η / 4) * (m' : ℝ) ^ s := by gcongr
        have hterm2 : ε₁ * ((m' + 1 : ℕ) : ℝ) ^ s ≤ (η / 4) * (m' : ℝ) ^ s := by
          calc ε₁ * ((m' + 1 : ℕ) : ℝ) ^ s
              ≤ ε₁ * ((2 : ℝ) ^ s * (m' : ℝ) ^ s) := by gcongr
            _ = (η / 4) * (m' : ℝ) ^ s := by
                dsimp only [ε₁]; field_simp [pow_ne_zero s (two_ne_zero)]
        calc ((G.induce (S : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) -
              ((G.induce (S' : Set (Fin n))).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ)
            ≤ (#(((G.induce (S : Set (Fin n))).induce
                ((G.induce (S : Set (Fin n))).neighborSet x)).cliqueFinset (r - 1)) : ℝ) :=
              hG_diff
          _ ≤ C * (((G.induce (S : Set (Fin n))).degree x : ℝ) / ((ℓ : ℝ) - 1) + 1) ^ s +
                ε₁ * ((m' + 1 : ℕ) : ℝ) ^ s := hN_bound
          _ ≤ (C * β ^ s + η / 4) * (m' : ℝ) ^ s + (η / 4) * (m' : ℝ) ^ s := by
              linarith only [hterm1, hterm2]
          _ = (C * β ^ s + η / 2) * (m' : ℝ) ^ s := by ring
      have htur_gain : (C * α ^ s - η / 8) * (m' : ℝ) ^ s ≤
          ((turanGraph (m' + 1) ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) -
            ((turanGraph m' ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) := by
        have hnat := choose_mul_pow_le_card_cliqueFinset_turanGraph_sub (m := m') (ℓ := ℓ) (r := r)
          (by omega) (by omega)
        have hiso' := turanGraph_induce_compl_last_iso m' ℓ
        have hle_tur : #((turanGraph m' ℓ).cliqueFinset r) ≤
            #((turanGraph (m' + 1) ℓ).cliqueFinset r) := by
          have hsp := card_cliqueFinset_eq_add_induce_compl (turanGraph (m' + 1) ℓ) r (Fin.last m')
          have hc_eq : #(((turanGraph (m' + 1) ℓ).induce
              ({Fin.last m'}ᶜ : Set (Fin (m' + 1)))).cliqueFinset r) =
              #((turanGraph m' ℓ).cliqueFinset r) := by
            rw [← copyCount_top_eq_card_cliqueFinset, ← copyCount_top_eq_card_cliqueFinset]
            exact copyCount_iso_congr hiso' .refl
          omega
        have hreal : C * ((m' / ℓ : ℕ) : ℝ) ^ s ≤
            ((turanGraph (m' + 1) ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) -
              ((turanGraph m' ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) := by
          rw [copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset,
            ← Nat.cast_sub hle_tur]
          dsimp only [C, s]
          rw [← Nat.cast_pow, ← Nat.cast_mul]
          exact_mod_cast hnat
        have hM₃_m' := hM₃ m' (hM₃_le_half.trans hm_ge_half)
        have hm's_pos : (0 : ℝ) < (m' : ℝ) ^ s := pow_pos hm'_pos s
        have hrat : (α ^ s - η / (8 * C)) * (m' : ℝ) ^ s ≤ ((m' / ℓ : ℕ) : ℝ) ^ s := by
          calc (α ^ s - η / (8 * C)) * (m' : ℝ) ^ s
              ≤ (((m' / ℓ : ℕ) : ℝ) ^ s / (m' : ℝ) ^ s) * (m' : ℝ) ^ s := by gcongr
            _ = ((m' / ℓ : ℕ) : ℝ) ^ s := div_mul_cancel₀ _ hm's_pos.ne'
        calc (C * α ^ s - η / 8) * (m' : ℝ) ^ s
            = C * ((α ^ s - η / (8 * C)) * (m' : ℝ) ^ s) := by field_simp [hC_pos.ne']
          _ ≤ C * ((m' / ℓ : ℕ) : ℝ) ^ s := by gcongr
          _ ≤ ((turanGraph (m' + 1) ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) -
                ((turanGraph m' ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) := hreal
      have hgap_step : gap S' + step ≤ gap S := by
        have hstep_le_m' : step ≤ (η / 4) * (m' : ℝ) ^ s := by
          dsimp only [step, stepCoeff]
          gcongr
        have hdiff_gap : (η / 4) * (m' : ℝ) ^ s ≤ gap S - gap S' := by
          dsimp only [gap]
          rw [hSm', hS'_card]
          have h1 : (C * α ^ s - η / 8) * (m' : ℝ) ^ s - (C * β ^ s + η / 2) * (m' : ℝ) ^ s =
              (3 * η / 8) * (m' : ℝ) ^ s := by
            dsimp only [η]; ring
          have h38 : (η / 4) * (m' : ℝ) ^ s ≤ (3 * η / 8) * (m' : ℝ) ^ s :=
            mul_le_mul_of_nonneg_right (by linarith only [hη_pos]) (by positivity)
          linarith only [htur_gain, hloss_le, h1, h38]
        linarith only [hstep_le_m', hdiff_gap]
      have hS'_mem : S' ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
        · rw [hS'_card]; exact hm_ge_half
        · have hsub_eq : ((n - S'.card : ℕ) : ℝ) = ((n - S.card : ℕ) : ℝ) + 1 := by
            rw [hS'_card, hSm']
            have : S.card ≤ n := by simpa using Finset.card_le_univ S
            exact_mod_cast (by omega : n - m' = n - (m' + 1) + 1)
          have hmul : ((n - S'.card : ℕ) : ℝ) * step = ((n - S.card : ℕ) : ℝ) * step + step := by
            rw [hsub_eq]; ring
          linarith only [hS_gap, hgap_step, hmul]
      have hlt_card : S'.card < S.card := by omega
      exact absurd (hSmin S' hS'_mem) hlt_card.not_ge

/-- **Ma–Qiu theorem (2020), exact generalized Turán number form.** For every finite edge-critical
graph `F` with `F.chromaticNumber = ℓ + 1` (`2 ≤ ℓ`) and every `1 ≤ r ≤ ℓ`,
`ex(n, K_r, F) = N(K_r, T_ℓ(n))` for all sufficiently large `n`. -/
theorem eventually_generalizedExtremalNumber_top_of_isEdgeCritical
    {U : Type*} [Finite U] (F : SimpleGraph U) (hcrit : F.IsEdgeCritical)
    {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hχ : F.chromaticNumber = (ℓ + 1 : ℕ))
    (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ) :
    ∀ᶠ n : ℕ in atTop,
      generalizedExtremalNumber n (⊤ : SimpleGraph (Fin r)) F =
        (turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin r)) := by
  classical
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · refine Eventually.of_forall fun n ↦ le_antisymm ?_ ?_
    · rw [generalizedExtremalNumber_le_iff]
      intro G _
      rw [copyCount_top_eq_card_cliqueFinset, copyCount_top_eq_card_cliqueFinset,
        card_cliqueFinset_fin_one_eq, card_cliqueFinset_fin_one_eq]
    · exact copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
        (free_turanGraph_of_chromaticNumber_eq (by omega) hχ n)
  · obtain ⟨c, hc_pos, N₀, hstab⟩ :=
      exists_copyCount_top_sub_ge_of_isEdgeCritical F hcrit hℓ hχ hr2 hrℓ
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
    refine le_antisymm ?_ (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
      (free_turanGraph_of_chromaticNumber_eq (by omega) hχ n))
    rw [generalizedExtremalNumber_le_iff]
    intro G hG_free
    by_cases hG_col : G.Colorable ℓ
    · have hG_cf : G.CliqueFree (ℓ + 1) := hG_col.cliqueFree (Nat.lt_succ_self ℓ)
      have hG_top_free : (⊤ : SimpleGraph (Fin (ℓ + 1))).Free G :=
        cliqueFree_iff_free_top_fin.mp hG_cf
      have hle := copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hG_top_free
        (H := (⊤ : SimpleGraph (Fin r)))
      rwa [generalizedExtremalNumber_top_top_eq_copyCount_turanGraph hr1 hrℓ n] at hle
    · have hdiff := hstab n hN₀ G hG_free hG_col
      have hcn_pos : 0 < c * (n : ℝ) ^ (r - 1) := by positivity
      have hltR : (G.copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) <
          ((turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) := by linarith
      exact (Nat.cast_lt (α := ℝ)).mp hltR |>.le

/-- **Ma–Qiu theorem (2020).** If `F` is a finite edge-critical graph with
`F.chromaticNumber = ℓ + 1` (`2 ≤ ℓ`) and `1 ≤ r ≤ ℓ`, then `K_r` is `F`-Turán-good. -/
theorem isTuranGood_top_of_isEdgeCritical
    {U : Type*} [Finite U] (F : SimpleGraph U) (hcrit : F.IsEdgeCritical)
    {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hχ : F.chromaticNumber = (ℓ + 1 : ℕ))
    (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ) :
    (⊤ : SimpleGraph (Fin r)).IsTuranGood F :=
  (isTuranGood_iff_of_chromaticNumber_eq hχ).mpr
    (eventually_generalizedExtremalNumber_top_of_isEdgeCritical F hcrit hℓ hχ hr1 hrℓ)

/-- **Ma–Qiu uniqueness theorem (2020).** For every finite edge-critical graph `F` with
`F.chromaticNumber = ℓ + 1` (`2 ≤ ℓ`) and every `2 ≤ r ≤ ℓ`, for all sufficiently large `n`,
every `F`-free graph `G` on `Fin n` with at least as many copies of `K_r` as `turanGraph n ℓ`
(in particular, every extremal `F`-free graph attaining `ex(n, K_r, F)`) is isomorphic to
`turanGraph n ℓ`. -/
theorem eventually_isIso_turanGraph_of_isEdgeCritical
    {U : Type*} [Finite U] (F : SimpleGraph U) (hcrit : F.IsEdgeCritical)
    {ℓ r : ℕ} (hℓ : 2 ≤ ℓ) (hχ : F.chromaticNumber = (ℓ + 1 : ℕ))
    (hr2 : 2 ≤ r) (hrℓ : r ≤ ℓ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), F.Free G →
        (turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin r)) ≤
          G.copyCount (⊤ : SimpleGraph (Fin r)) →
        Nonempty (G ≃g turanGraph n ℓ) := by
  classical
  obtain ⟨c, hc_pos, N₀, hstab⟩ :=
    exists_copyCount_top_sub_ge_of_isEdgeCritical F hcrit hℓ hχ hr2 hrℓ
  filter_upwards [eventually_ge_atTop (max N₀ ℓ)] with n hn G hG_free hle
  have hN₀ : N₀ ≤ n := (le_max_left N₀ ℓ).trans hn
  have hℓn : ℓ ≤ n := (le_max_right N₀ ℓ).trans hn
  have hG_col : G.Colorable ℓ := by
    by_contra hnotCol
    have hdiff := hstab n hN₀ G hG_free hnotCol
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcn_pos : 0 < c * (n : ℝ) ^ (r - 1) := by positivity
    have hleR : ((turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) ≤
        (G.copyCount (⊤ : SimpleGraph (Fin r)) : ℝ) := by exact_mod_cast hle
    linarith
  have hle_tur : G.copyCount (⊤ : SimpleGraph (Fin r)) ≤
      (turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin r)) := by
    have h1 := hG_col.copyCount_top_le_turanGraph r
    rwa [Fintype.card_fin] at h1
  have heq : G.copyCount (⊤ : SimpleGraph (Fin r)) =
      (turanGraph n ℓ).copyCount (⊤ : SimpleGraph (Fin r)) :=
    le_antisymm hle_tur hle
  have hiso := hG_col.exists_isIso_turanGraph_of_copyCount_top_eq hr2 hrℓ
    (by rw [Fintype.card_fin]; exact hℓn) (by rw [Fintype.card_fin]; exact heq)
  rwa [Fintype.card_fin] at hiso

end EdgeCriticalCliqueStability

end SimpleGraph

end

/-! ### 3. Concrete Witnesses -/

section Witnesses

open SimpleGraph

-- Positive witness: `C₅` (`cycleGraph 5`) is `3`-chromatic and edge-critical, so `K₂` is
-- `C₅`-Turán-good.
example :
    (cycleGraph 5).chromaticNumber = 3 ∧
      (cycleGraph 5).IsEdgeCritical ∧
      (⊤ : SimpleGraph (Fin 2)).IsTuranGood (cycleGraph 5) := by
  have hχ : (cycleGraph 5).chromaticNumber = (2 + 1 : ℕ) := by
    simpa using chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
  have hcol : ((cycleGraph 5).deleteEdges {s(0, 1)}).Colorable 2 := by
    refine ⟨Coloring.mk (fun i : Fin 5 ↦ if i.val = 0 then (0 : Fin 2)
      else ⟨(i.val + 1) % 2, Nat.mod_lt _ (by omega)⟩) ?_⟩
    intro a b hab
    rw [deleteEdges_adj] at hab
    revert a b hab
    decide
  have hcrit : (cycleGraph 5).IsEdgeCritical :=
    (isEdgeCritical_iff_exists_adj_colorable hχ).mpr ⟨0, 1, by decide, hcol⟩
  exact ⟨by simpa using hχ, hcrit,
    isTuranGood_top_of_isEdgeCritical (cycleGraph 5) hcrit (by omega) hχ (by omega) (by omega)⟩

-- Positive witness: the `2`-page book `B₂` (`bookGraph 2`) is `3`-chromatic and edge-critical,
-- so `K₂` is `B₂`-Turán-good.
example :
    (bookGraph 2).chromaticNumber = 3 ∧
      (bookGraph 2).IsEdgeCritical ∧
      (⊤ : SimpleGraph (Fin 2)).IsTuranGood (bookGraph 2) := by
  have hχ : (bookGraph 2).chromaticNumber = (2 + 1 : ℕ) := by
    simpa only [bookGraph_def] using chromaticNumber_genBookGraph (r := 2) (k := 2) (by omega)
  have hdel : ((bookGraph 2).deleteEdges
      {s(Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2))}).Colorable 2 := by
    rw [← chromaticNumber_le_iff_colorable]
    have hdelχ :=
      chromaticNumber_genBookGraph_deleteSpineEdge (r := 2) (k := 2) (by omega) (by omega)
    rw [bookGraph_def]
    convert hdelχ.le <;> decide
  have hcrit : (bookGraph 2).IsEdgeCritical :=
    (isEdgeCritical_iff_exists_adj_colorable hχ).mpr ⟨.inl 0, .inl 1, by simp, hdel⟩
  exact ⟨by simpa using hχ, hcrit,
    isTuranGood_top_of_isEdgeCritical (bookGraph 2) hcrit (by omega) hχ (by omega) (by omega)⟩

end Witnesses
