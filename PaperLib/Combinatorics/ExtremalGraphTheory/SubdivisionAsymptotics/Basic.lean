module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import PaperLib.Combinatorics.ExtremalGraphTheory.SubdivisionAsymptotics.PaddingPeeling
import PaperLib.Combinatorics.ExtremalGraphTheory.SubdivisionAsymptotics.RamseyComplex
import PaperLib.Combinatorics.HypergraphRegularity.PolyadicRegularity
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Data.Nat.Choose.Basic

/-!
# Conlon–Janzer–Lee Turán Asymptotics for $C_4$-Free Bipartite Graphs

This module proves the Conlon–Janzer–Lee (2021) theorem unconditionally under standard Lean
axioms: if `H` is a finite `C_4`-free bipartite simple graph with bipartition `(A, B)` in which
every vertex of `B` has degree at most `r` (`2 ≤ r`), then `ex(n, H) = o(n ^ (2 - 1 / r))`.

Combining `PaddingPeeling` and `RamseyComplex` with Rödl–Skokan–Gowers polyadic regularity, the
dense hypergraph counting lemma, and bad-tuple counting, we derive the explicit `ε`–`N` upper bound,
the `Tendsto` and `IsLittleO` asymptotics, the `r = 2` specialization, a joint non-vacuity witness
on `cycleGraph 6`, and sharpness at `r = 1` on `pathGraph 3`.

## Main declarations

* `SimpleGraph.exists_extremalNumber_le_mul_rpow_of_bipartite_maxDegree_free_cycleGraph_four`
* `SimpleGraph.tendsto_extremalNumber_div_rpow_of_bipartite_maxDegree_free_cycleGraph_four`
* `SimpleGraph.isLittleO_extremalNumber_rpow_of_bipartite_maxDegree_free_cycleGraph_four`
* `SimpleGraph.tendsto_extremalNumber_div_rpow_two_of_bipartite_maxDegree_free_cycleGraph_four`
* `SimpleGraph.isLittleO_extremalNumber_rpow_two_of_bipartite_maxDegree_free_cycleGraph_four`
* `SimpleGraph.cycleGraph_six_bipartite_maxDegree_two_free_cycleGraph_four`
* `SimpleGraph.isLittleO_extremalNumber_cycleGraph_six`
* `SimpleGraph.pathGraph_three_bipartite_maxDegree_one_free_cycleGraph_four`
* `SimpleGraph.extremalNumber_pathGraph_three`
* `SimpleGraph.not_isLittleO_extremalNumber_pathGraph_three`

## References

* Dheer Noal Desai, *Spectral Turán problems for intersecting even cycles*, arXiv:2303.15635
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter Finset TauCeti
open scoped Topology

namespace SimpleGraph

/-! ### 1. Conlon–Janzer–Lee Turán Asymptotics -/

section ConlonJanzerLee

private lemma exists_rpow_half_le_one_sub_inv {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : 2 ≤ r) :
    Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 - 1 / (r : ℝ)) := by
  rw [Real.sqrt_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdiv : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr2
  linarith

private lemma badCopies_card_le {n v r : ℕ}
    (G₁ : SimpleGraph (Fin n)) [DecidableRel G₁.Adj]
    {X' Y_low : Finset (Fin n)} (P : Fin v → Finset {x : Fin n // x ∈ X'})
    {s₀ : ℕ} {K : ℝ} (hX'_le : #X' ≤ n) (hY_le : #Y_low ≤ n)
    (hP_card : ∀ i, #(P i) = s₀) (hs₀_le : s₀ ≤ #X')
    (hdeg_low : ∀ y ∈ Y_low,
      (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ) < K * (n : ℝ) ^ (1 - 1 / (r : ℝ)))
    (hK : 0 ≤ K) (hn : 1 ≤ n) (hr : 2 ≤ r) :
    ∃ Bad : Finset (Fin v → {x : Fin n // x ∈ X'}),
      (#Bad : ℝ) ≤ (v.choose (r + 1) : ℝ) * K ^ (r + 1) * (n : ℝ) ^ ((v : ℝ) - 1 / (r : ℝ)) ∧
      ∀ φ ∈ Fintype.piFinset P, φ ∉ Bad →
        ¬ ∃ y ∈ Y_low, ∃ S ∈ (Finset.univ : Finset (Fin v)).powersetCard (r + 1),
          ∀ i ∈ S, G₁.Adj (φ i).val y := by
  let Bad := Y_low.biUnion fun y ↦
    ((Finset.univ : Finset (Fin v)).powersetCard (r + 1)).biUnion fun S ↦
      (Fintype.piFinset P).filter fun φ ↦ ∀ i ∈ S, G₁.Adj (φ i).val y
  refine ⟨Bad, ?_, fun φ hφ hnot ⟨y, hy, S, hS, hAdj⟩ ↦
    hnot (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_biUnion.mpr
      ⟨S, hS, Finset.mem_filter.mpr ⟨hφ, hAdj⟩⟩⟩)⟩
  by_cases hvr : v < r + 1
  · have hch0 : v.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt hvr
    have hBad_empty : Bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro φ hφ
      rcases Finset.mem_biUnion.mp hφ with ⟨_, _, hφ2⟩
      rcases Finset.mem_biUnion.mp hφ2 with ⟨S, hS, _⟩
      have hcard := (Finset.mem_powersetCard.mp hS).2
      have hle : #S ≤ v := (Finset.card_le_univ S).trans_eq (Fintype.card_fin v)
      omega
    rw [hBad_empty, Finset.card_empty, Nat.cast_zero, hch0, Nat.cast_zero, zero_mul, zero_mul]
  · have hrv1 : r + 1 ≤ v := by omega
    have hterm : ∀ y ∈ Y_low, ∀ S ∈ (Finset.univ : Finset (Fin v)).powersetCard (r + 1),
        (#((Fintype.piFinset P).filter fun φ ↦ ∀ i ∈ S, G₁.Adj (φ i).val y) : ℝ) ≤
          (K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r + 1) * (n : ℝ) ^ (v - (r + 1)) := by
      intro y hy S hS
      let Ay : Finset {x : Fin n // x ∈ X'} := Finset.univ.filter fun x ↦ G₁.Adj x.val y
      have hAy_le : (#Ay : ℝ) ≤ K * (n : ℝ) ^ (1 - 1 / (r : ℝ)) := by
        have hAy_nat : #Ay ≤ #(X'.filter fun x ↦ G₁.Adj x y) := by
          refine Finset.card_le_card_of_injOn Subtype.val (fun x hx ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h)
          exact Finset.mem_filter.mpr ⟨x.property, (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2⟩
        exact (Nat.cast_le.mpr hAy_nat).trans (hdeg_low y hy).le
      have hfilt_sub : ((Fintype.piFinset P).filter fun φ ↦ ∀ i ∈ S, G₁.Adj (φ i).val y) ⊆
          Fintype.piFinset fun i : Fin v ↦ if i ∈ S then Ay else P i := by
        intro φ hφ
        rcases Finset.mem_filter.mp hφ with ⟨hPφ, hAdj⟩
        rw [Fintype.mem_piFinset] at hPφ ⊢
        intro i; split_ifs with hiS
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAdj i hiS⟩
        · exact hPφ i
      have hprod_le :
          (#((Fintype.piFinset P).filter fun φ ↦ ∀ i ∈ S, G₁.Adj (φ i).val y) : ℝ) ≤
            ∏ i : Fin v, (#(if i ∈ S then Ay else P i) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hfilt_sub).trans_eq (Fintype.card_piFinset _)
      have hScard : #S = r + 1 := (Finset.mem_powersetCard.mp hS).2
      have hcompl_card : #(Finset.univ \ S) = v - (r + 1) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hScard]
      have hs₀_n : (s₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs₀_le.trans hX'_le
      calc (#((Fintype.piFinset P).filter fun φ ↦ ∀ i ∈ S, G₁.Adj (φ i).val y) : ℝ)
          ≤ ∏ i : Fin v, (#(if i ∈ S then Ay else P i) : ℝ) := hprod_le
        _ = (∏ i ∈ S, (#Ay : ℝ)) * (∏ i ∈ Finset.univ \ S, (#(P i) : ℝ)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S)]
            congr 1
            · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
            · rw [show Finset.univ.filter (fun i ↦ i ∉ S) = Finset.univ \ S by ext i; simp]
              exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
        _ = (#Ay : ℝ) ^ (r + 1) * (s₀ : ℝ) ^ (v - (r + 1)) := by
            rw [Finset.prod_const, hScard, Finset.prod_congr rfl fun i _ ↦ by rw [hP_card i],
              Finset.prod_const, hcompl_card]
        _ ≤ (K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r + 1) * (n : ℝ) ^ (v - (r + 1)) := by
            gcongr
    have hsum_le : (∑ y ∈ Y_low, ∑ S ∈ (Finset.univ : Finset (Fin v)).powersetCard (r + 1),
          (#((Fintype.piFinset P).filter fun φ ↦ ∀ i ∈ S, G₁.Adj (φ i).val y) : ℝ)) ≤
        (#Y_low : ℝ) * (v.choose (r + 1) : ℝ) *
          ((K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r + 1) * (n : ℝ) ^ (v - (r + 1))) := by
      calc (∑ y ∈ Y_low, ∑ S ∈ (Finset.univ : Finset (Fin v)).powersetCard (r + 1),
            (#((Fintype.piFinset P).filter fun φ ↦ ∀ i ∈ S, G₁.Adj (φ i).val y) : ℝ))
          ≤ ∑ _y ∈ Y_low, ∑ _S ∈ (Finset.univ : Finset (Fin v)).powersetCard (r + 1),
              ((K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r + 1) * (n : ℝ) ^ (v - (r + 1))) :=
            Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun S hS ↦ hterm y hy S hS
        _ = (#Y_low : ℝ) * (v.choose (r + 1) : ℝ) *
              ((K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r + 1) * (n : ℝ) ^ (v - (r + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow_id : (n : ℝ) * ((n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r + 1) * (n : ℝ) ^ (v - (r + 1)) =
        (n : ℝ) ^ ((v : ℝ) - 1 / (r : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - 1 / (r : ℝ))) (r + 1), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast (n : ℝ) (v - (r + 1)), ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 1
      have hsub_cast : ((v - (r + 1) : ℕ) : ℝ) = (v : ℝ) - ((r : ℝ) + 1) := by
        rw [Nat.cast_sub hrv1, Nat.cast_add, Nat.cast_one]
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, hsub_cast]; field_simp [hr0]; ring
    have hcard_le : (#Bad : ℝ) ≤
        ∑ y ∈ Y_low, ∑ S ∈ (Finset.univ : Finset (Fin v)).powersetCard (r + 1),
          (#((Fintype.piFinset P).filter fun φ ↦ ∀ i ∈ S, G₁.Adj (φ i).val y) : ℝ) := by
      exact_mod_cast
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
    calc (#Bad : ℝ)
        ≤ ∑ y ∈ Y_low, ∑ S ∈ (Finset.univ : Finset (Fin v)).powersetCard (r + 1),
            (#((Fintype.piFinset P).filter fun φ ↦ ∀ i ∈ S, G₁.Adj (φ i).val y) : ℝ) := hcard_le
      _ ≤ (#Y_low : ℝ) * (v.choose (r + 1) : ℝ) *
            ((K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r + 1) * (n : ℝ) ^ (v - (r + 1))) := hsum_le
      _ ≤ (n : ℝ) * (v.choose (r + 1) : ℝ) *
            ((K * (n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r + 1) * (n : ℝ) ^ (v - (r + 1))) := by gcongr
      _ = (v.choose (r + 1) : ℝ) * K ^ (r + 1) *
            ((n : ℝ) * ((n : ℝ) ^ (1 - 1 / (r : ℝ))) ^ (r + 1) * (n : ℝ) ^ (v - (r + 1))) := by
          rw [mul_pow]; ring
      _ = (v.choose (r + 1) : ℝ) * K ^ (r + 1) * (n : ℝ) ^ ((v : ℝ) - 1 / (r : ℝ)) := by
          rw [hpow_id]

private lemma embed_H_of_good_copy {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {A B : Finset W}
    (hdisjW : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hbipW : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ y ∈ B, H.degree y ≤ r) (hfree : (cycleGraph 4).Free H)
    (eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r)
    {n : ℕ} {G₁ G : SimpleGraph (Fin n)} [DecidableRel G₁.Adj] [DecidableRel G.Adj]
    {T X Y Y_low X' : Finset (Fin n)}
    (hTne : T.Nonempty) (hdisjXY : Disjoint X Y) (hXY : X ∪ Y = T) (hG₁G : G₁ ≤ G)
    (hdegT' : ∀ x ∈ T, #A + #B ≤ #(T.filter fun w ↦ G.Adj x w))
    (hYlow_sub : Y_low ⊆ Y) (hX'_sub : X' ⊆ X)
    {P : Fin (Fintype.card (PadVert H A B r)) → Finset {x : Fin n // x ∈ X'}}
    (hP_disj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {H_light : UniformHypergraph r {x : Fin n // x ∈ X'}}
    (hH_light : ∀ e ∈ H_light.edges,
      (commonNeighborsY G₁ Y_low (e.image Subtype.val)).Nonempty)
    {J : HypergraphComplex r {x : Fin n // x ∈ X'}}
    (hJ_light : ∀ e ∈ J.faces r le_rfl, e ∈ H_light.edges)
    {φ : Fin (Fintype.card (PadVert H A B r)) → {x : Fin n // x ∈ X'}}
    (hφ_copy : φ ∈ J.canonicalPartiteCopies P (padHypergraph H hbipW hdisjW hdeg eV))
    (hφ_good : ¬ ∃ y ∈ Y_low,
      ∃ S ∈ (Finset.univ : Finset (Fin (Fintype.card (PadVert H A B r)))).powersetCard (r + 1),
        ∀ i ∈ S, G₁.Adj (φ i).val y) :
    H ⊑ G := by
  have hφ_mem : ∀ i, φ i ∈ P i := (HypergraphComplex.mem_canonicalPartiteCopies.mp hφ_copy).1
  have hφ_inj : Function.Injective fun i ↦ (φ i).val := fun i₁ i₂ hEq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj hne) (hφ_mem i₁) ((Subtype.ext hEq) ▸ hφ_mem i₂)
  have hex_yb : ∀ b : {b : W // b ∈ highDegPart H B},
      ∃ y ∈ Y_low, ∀ i ∈ padEdge H hbipW hdisjW r eV b, G₁.Adj (φ i).val y := fun b ↦ by
    let eb := padEdge H hbipW hdisjW r eV b
    have heb_H := hJ_light _ ((HypergraphComplex.mem_canonicalPartiteCopies.mp hφ_copy).2 eb
      ((mem_edges_padHypergraph H hbipW hdisjW hdeg eV).mpr ⟨b, rfl⟩))
    obtain ⟨y, hy⟩ := hH_light _ heb_H
    rcases (mem_commonNeighborsY G₁).mp hy with ⟨hyY, hAdj⟩
    exact ⟨y, hyY, fun i hi ↦ hAdj (φ i).val
      (Finset.mem_image_of_mem Subtype.val (Finset.mem_image_of_mem φ hi))⟩
  let fB₂ : {b : W // b ∈ highDegPart H B} → Fin n := fun b ↦ (hex_yb b).choose
  have hfB₂_inj : Function.Injective fB₂ := by
    intro b₁ b₂ hEq; by_contra hbne
    let e₁ := padEdge H hbipW hdisjW r eV b₁; let e₂ := padEdge H hbipW hdisjW r eV b₂
    have he₁₂_ne : e₁ ≠ e₂ := fun h ↦ hbne (padEdge_injective H hbipW hdisjW hr hdeg hfree eV h)
    have hc1 : #e₁ = r := card_padEdge H hbipW hdisjW hdeg eV b₁
    have hc2 : #e₂ = r := card_padEdge H hbipW hdisjW hdeg eV b₂
    have hgt_r : r < #(e₁ ∪ e₂) := by
      have hle : r ≤ #(e₁ ∪ e₂) := hc1.symm.trans_le (Finset.card_le_card Finset.subset_union_left)
      refine lt_of_le_of_ne hle fun hEq_c ↦ he₁₂_ne ?_
      have h₁ : e₁ = e₁ ∪ e₂ := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have h₂ : e₂ = e₁ ∪ e₂ := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact h₁.trans h₂.symm
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt_r)
    apply hφ_good
    refine ⟨fB₂ b₁, (hex_yb b₁).choose_spec.1, S,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩, fun i hiS ↦ ?_⟩
    rcases Finset.mem_union.mp (hS_sub hiS) with hi₁ | hi₂
    · exact (hex_yb b₁).choose_spec.2 i hi₁
    · exact hEq ▸ (hex_yb b₂).choose_spec.2 i hi₂
  exact embed_H_of_peel_and_b2 hdisjW huniv hbipW hTne hdisjXY hXY hG₁G hdegT'
    (fun a ↦ (φ (eV.symm (Sum.inl a))).val) (fun a ↦ hX'_sub (φ (eV.symm (Sum.inl a))).property)
    (fun a₁ a₂ h ↦ Sum.inl.inj (eV.symm.injective (hφ_inj h)))
    fB₂ (fun b ↦ hYlow_sub (hex_yb b).choose_spec.1) hfB₂_inj
    fun a b hadj ↦ (hex_yb b).choose_spec.2 _ (symm_inl_mem_padEdge H hbipW hdisjW r eV hadj)

private lemma dense_subtype_of_dense_subset {n r L : ℕ}
    (G₁ : SimpleGraph (Fin n)) [DecidableRel G₁.Adj]
    {X Y Y_low X' : Finset (Fin n)} {C₃' η : ℝ}
    (hZ_dense : ∀ Z ⊆ X', C₃' ≤ (#Z : ℝ) →
      η * (#Z : ℝ) ^ r ≤ (#((Z.powersetCard r).filter fun e ↦
        (commonNeighborsY G₁ Y_low e).Nonempty ∧ e ∉ heavyEdges G₁ X Y r L) : ℝ)) :
    let V' := {x : Fin n // x ∈ X'}
    let H_light : UniformHypergraph r V' :=
      { edges := (Finset.univ.powersetCard r).filter fun e ↦
          (commonNeighborsY G₁ Y_low (e.image Subtype.val)).Nonempty ∧
            e.image Subtype.val ∉ heavyEdges G₁ X Y r L
        edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }
    ∀ Z' : Finset V', C₃' ≤ (#Z' : ℝ) →
      η * (#Z' : ℝ) ^ r ≤ (#(H_light.edges.filter fun e ↦ e ⊆ Z') : ℝ) := by
  intro V' H_light Z' hZ'
  let Z : Finset (Fin n) := Z'.image Subtype.val
  have hZX' : Z ⊆ X' := Finset.image_subset_iff.mpr fun x _ ↦ x.property
  have hZcard : #Z = #Z' := Finset.card_image_of_injective Z' Subtype.val_injective
  have hZ_eq : (H_light.edges.filter fun e ↦ e ⊆ Z').image (Finset.image Subtype.val) =
      (Z.powersetCard r).filter fun e ↦
        (commonNeighborsY G₁ Y_low e).Nonempty ∧ e ∉ heavyEdges G₁ X Y r L := by
    ext e; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard, H_light]
    constructor
    · rintro ⟨e', ⟨⟨he', hcn, hnot⟩, heZ'⟩, rfl⟩
      exact ⟨⟨Finset.image_subset_image heZ',
        by rw [Finset.card_image_of_injective e' Subtype.val_injective, he'.2]⟩, hcn, hnot⟩
    · rintro ⟨⟨heZ, her⟩, hcn, hnot⟩
      let e' : Finset V' := Z'.filter fun x ↦ x.val ∈ e
      have he'_img : e'.image Subtype.val = e := by
        ext u; simp only [e', Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨x, ⟨_, hxu⟩, hEq⟩ ↦ hEq ▸ hxu, fun hu ↦
          let ⟨x, hxZ', hxu⟩ := Finset.mem_image.mp (heZ hu); ⟨x, ⟨hxZ', hxu ▸ hu⟩, hxu⟩⟩
      have he'_card : #e' = r := by
        rw [← Finset.card_image_of_injective e' Subtype.val_injective, he'_img, her]
      refine ⟨e', ⟨⟨⟨Finset.subset_univ _, he'_card⟩,
        by simpa only [he'_img] using hcn, by simpa only [he'_img] using hnot⟩,
        Finset.filter_subset _ Z'⟩, he'_img⟩
  have hinj_img : Set.InjOn (Finset.image (Subtype.val : V' → Fin n))
      ((H_light.edges.filter fun e ↦ e ⊆ Z') : Set (Finset V')) := fun _ _ _ _ hEq ↦
    Finset.image_injective Subtype.val_injective hEq
  have hcard_eq : #(H_light.edges.filter fun e ↦ e ⊆ Z') =
      #((Z.powersetCard r).filter fun e ↦
        (commonNeighborsY G₁ Y_low e).Nonempty ∧ e ∉ heavyEdges G₁ X Y r L) := by
    rw [← hZ_eq, Finset.card_image_of_injOn hinj_img]
  rw [hcard_eq, ← hZcard]; exact hZ_dense Z hZX' (hZcard.symm ▸ hZ')

private lemma ceil_add_one_le_real {x : ℝ} {n : ℕ} (h : Nat.ceil x + 1 ≤ n) : x ≤ (n : ℝ) :=
  (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_trans (Nat.le_succ _) h)

private lemma exists_extremalNumber_le_mul_rpow_of_pos_le_one
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hbip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (huniv : A ∪ B = Finset.univ)
    {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hfree : (cycleGraph 4).Free H)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (extremalNumber n H : ℝ) ≤ ε * (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
  classical
  have hdisjW : Disjoint A B := Finset.disjoint_coe.mp hbip.disjoint
  have hbipW : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := fun u v huv ↦ by
    simpa only [Finset.mem_coe] using hbip.mem_of_adj huv
  by_cases hB₂_empty : highDegPart H B = ∅
  · refine ⟨Nat.ceil ((((#A + #B : ℕ) : ℝ) / ε) ^ 2) + 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans hn
    have hAB_le : ((#A + #B : ℕ) : ℝ) ≤ ε * Real.sqrt (n : ℝ) := by
      have h1 := Real.le_sqrt_of_sq_le (ceil_add_one_le_real hn)
      have hmul := mul_le_mul_of_nonneg_left h1 hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at hmul
    have hAB_rpow : ((#A + #B : ℕ) : ℝ) * (n : ℝ) ≤ ε * (n : ℝ) ^ (2 - 1 / (r : ℝ)) := calc
      ((#A + #B : ℕ) : ℝ) * (n : ℝ) ≤ (ε * Real.sqrt (n : ℝ)) * (n : ℝ) := by gcongr
      _ ≤ (ε * (n : ℝ) ^ (1 - 1 / (r : ℝ))) * (n : ℝ) := by
          gcongr; exact exists_rpow_half_le_one_sub_inv hn1 hr
      _ = ε * ((n : ℝ) ^ (1 - 1 / (r : ℝ)) * (n : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = ε * (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
          rw [← Real.rpow_add (by exact_mod_cast hn1)]; congr 2; ring
    conv_lhs => rw [← Fintype.card_fin n]
    rw [extremalNumber_le_iff_of_nonneg H (by positivity)]
    intro G _ hGfree
    exact (Nat.cast_le.mpr (card_edgeFinset_le_of_highDegPart_empty
      hdisjW huniv hbipW hB₂_empty hGfree)).trans (by simpa [Fintype.card_fin] using hAB_rpow)
  · have hB₂_ne : (highDegPart H B).Nonempty := Finset.ne_empty_iff_nonempty.mp hB₂_empty
    let eV : Fin (Fintype.card (PadVert H A B r)) ≃ PadVert H A B r :=
      (Fintype.equivFin (PadVert H A B r)).symm
    let v : ℕ := Fintype.card (PadVert H A B r)
    let F : UniformHypergraph r (Fin v) := padHypergraph H hbipW hdisjW hdeg eV
    have hrv : r ≤ v := le_card_padVert_of_nonempty H hbipW hdisjW hdeg hB₂_ne
    have hF_lin : ∀ e₁ ∈ F.edges, ∀ e₂ ∈ F.edges, e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1 :=
      padHypergraph_linear H hbipW hdisjW hdeg hfree eV
    have hAv : #A ≤ v := card_le_card_padVert H A B r
    let D : ℕ := v + #B; let L : ℕ := v.choose r + v + #B
    have hL : 1 ≤ L := by have hch := Nat.choose_pos hrv; omega
    have hBL : #B ≤ L := by omega
    let K : ℝ := 16 * (2 : ℝ) ^ r * (v.choose r : ℝ) * (L : ℝ) / ε + 1
    let c₀ : ℝ := (ε / 64) / ((v.choose r : ℝ) * (L : ℝ))
    let C₃ : ℝ := 32 * (max v (2 * r) : ℝ) / ε
    let η : ℝ := (ε / 64) ^ r / ((r.factorial : ℝ) * (v.choose r : ℝ) * (L : ℝ))
    have hvr_pos : (0 : ℝ) < (v.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrv
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    have hη1 : η ≤ 1 := by
      have hnum : (ε / 64) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      have h1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have h2 : (1 : ℝ) ≤ (v.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrv
      have h3 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hden : (1 : ℝ) ≤ (r.factorial : ℝ) * (v.choose r : ℝ) * (L : ℝ) := calc
        (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ (r.factorial : ℝ) * (v.choose r : ℝ) * (L : ℝ) := by gcongr
      dsimp only [η]; exact div_le_one_of_le₀ (hnum.trans hden) (by positivity)
    have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
    have hK_nonneg : 0 ≤ K := by dsimp only [K]; positivity
    obtain ⟨δk_cnt, hδk_cnt_pos, hcnt_fn⟩ := HypergraphComplex.dense_hypergraph_counting.{0} hr F
      (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < η / 8) (by linarith)
    let M : ℕ := Nat.ceil (4 * (r : ℝ) ^ 2 / η) + 1
    have hM_gt : 4 * (r : ℝ) ^ 2 / η < (M : ℝ) := by
      have hle := Nat.le_ceil (4 * (r : ℝ) ^ 2 / η); dsimp only [M]; push_cast; linarith
    let T₁ : ℕ := Finset.hypergraphRamsey₂ r v M
    have hM_le_T₁ : M ≤ T₁ := le_hypergraphRamsey₂ hrv
    have hT₁_pos : 1 ≤ T₁ := (by omega : 1 ≤ M).trans hM_le_T₁
    let δk : ℝ := min δk_cnt (η / (1000 * (8 : ℝ) ^ r * (r.factorial : ℝ) * (T₁ : ℝ) ^ r))
    have hδk_pos : 0 < δk := lt_min hδk_cnt_pos (by positivity)
    let dOfVec : (Fin r → ℕ) → ℕ → ℝ := fun w j ↦
      if h : j < r then 1 / (max 1 (w ⟨j, h⟩) : ℝ) else 1
    have hdOfVec : ∀ (w : Fin r → ℕ) j, j ∈ Finset.Icc 2 (r - 1) →
        0 < dOfVec w j ∧ dOfVec w j ≤ 1 := fun w j hj ↦ by
      have hjr : j < r := by have := (Finset.mem_Icc.mp hj).2; omega
      simp only [dOfVec, hjr, ↓reduceDIte]
      have hge1 : (1 : ℝ) ≤ (max 1 (w ⟨j, hjr⟩) : ℝ) := by exact_mod_cast le_max_left 1 _
      exact ⟨by positivity, div_le_one_of_le₀ hge1 (by positivity)⟩
    let vecSpec (w : Fin r → ℕ) := hcnt_fn (dOfVec w) (hdOfVec w)
    let δ_vec : (Fin r → ℕ) → ℝ := fun w ↦ (vecSpec w).choose
    let r_vec : (Fin r → ℕ) → ℕ := fun w ↦ (vecSpec w).choose_spec.choose
    let n₀_vec : (Fin r → ℕ) → ℕ := fun w ↦ (vecSpec w).choose_spec.choose_spec.choose
    have hvec_spec : ∀ w : Fin r → ℕ, 0 < δ_vec w ∧ 1 ≤ r_vec w ∧ 1 ≤ n₀_vec w ∧
        ∀ (V'' : Type) [DecidableEq V''] (m₀ : ℕ) (P : Fin v → Finset V'')
          (J : HypergraphComplex r V'') (dke : Finset (Fin v) → ℝ),
          n₀_vec w ≤ m₀ → (∀ i, #(P i) = m₀) → J.IsPartiteComplex P →
          (∀ j (hj : j ∈ Finset.Icc 2 (r - 1)) (S : Finset (Fin v)) (hSj : #S = j),
            (∃ e ∈ F.edges, S ⊆ e) → J.IsPartitePolyadicRegular P S
              (hSj.le.trans ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le r 1)))
              (δ_vec w) (dOfVec w j) 1) →
          (∀ e (he : e ∈ F.edges), η / 8 ≤ dke e ∧ dke e ≤ 1 ∧
            J.IsPartitePolyadicRegular P e (F.edge_card e he).le δk_cnt (dke e) (r_vec w)) →
          |(#(J.canonicalPartiteCopies P F) : ℝ) -
              HypergraphComplex.expectedPartiteCopies F m₀ (dOfVec w) dke| ≤
            (1 / 2) * HypergraphComplex.expectedPartiteCopies F m₀ (dOfVec w) dke :=
      fun w ↦ (vecSpec w).choose_spec.choose_spec.choose_spec
    let vecOfA : (ℕ → ℕ) → (Fin r → ℕ) := fun a j ↦ if 2 ≤ j.val then a j.val else 1
    obtain ⟨T₀, N₀, hT₀, hN₀, hRSG⟩ := UniformHypergraph.rodl_skokan_gowers_regularity.{0}
      hr hδk_pos (by omega : 1 ≤ 2 * T₁)
      (fun _ a ↦ min (δ_vec (vecOfA a)) 1)
      (fun _ _ a _ ↦ ⟨lt_min (hvec_spec _).1 zero_lt_one, min_le_right _ _⟩)
      (fun a ↦ r_vec (vecOfA a)) (fun a _ ↦ (hvec_spec _).2.1)
    have hT₀_pos : 1 ≤ T₀ := (by omega : 1 ≤ 2 * T₁).trans hT₀
    let N_cnt_max : ℕ :=
      (Finset.univ : Finset (Fin r → Fin (T₀ + 1))).sup fun w ↦ n₀_vec fun j ↦ (w j).val
    let c_copy : ℝ := (1 / 2 : ℝ) * (c₀ / (2 * (T₀ : ℝ))) ^ v *
      (∏ j ∈ Finset.Icc 2 (r - 1), (1 / (T₀ : ℝ)) ^
        #(((Finset.univ : Finset (Fin v)).powersetCard j).filter fun S ↦ ∃ e ∈ F.edges, S ⊆ e)) *
      (η / 8) ^ #F.edges
    have hc_copy_pos : 0 < c_copy := by
      have hprod : 0 < ∏ j ∈ Finset.Icc 2 (r - 1), (1 / (T₀ : ℝ)) ^
          #(((Finset.univ : Finset (Fin v)).powersetCard j).filter fun S ↦ ∃ e ∈ F.edges, S ⊆ e) :=
        Finset.prod_pos fun _ _ ↦ pow_pos (by positivity) _
      dsimp only [c_copy]; positivity
    let B_bad : ℝ := (v.choose (r + 1) : ℝ) * K ^ (r + 1)
    let thr₁ := Nat.ceil ((32 * (max v (2 * r) : ℝ) / ε) ^ 2) + 1
    let thr₂ := Nat.ceil ((2 * (D : ℝ) / ε) ^ 2) + 1
    let thr₃ := Nat.ceil ((N₀ : ℝ) / c₀) + 1
    let thr₄ := Nat.ceil ((max N_cnt_max 1 : ℝ) * (2 * (T₀ : ℝ) / c₀)) + 1
    let thr₅ := Nat.ceil ((C₃ / (c₀ / (2 * (T₀ : ℝ)))) ^ r) + 1
    let thr₆ := Nat.ceil (((B_bad + 1) / c_copy) ^ r) + 1
    refine ⟨max (max thr₁ thr₂) (max (max thr₃ thr₄) (max thr₅ thr₆)), fun n hn ↦ ?_⟩
    have h12 : max thr₁ thr₂ ≤ n := (le_max_left _ _).trans hn
    have h3456 : max (max thr₃ thr₄) (max thr₅ thr₆) ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := (Nat.le_add_left 1 _).trans ((le_max_left _ _).trans h12)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_large : 32 * (max v (2 * r) : ℝ) / ε ≤ (n : ℝ) ^ (1 - 1 / (r : ℝ)) :=
      (Real.le_sqrt_of_sq_le (ceil_add_one_le_real ((le_max_left _ _).trans h12))).trans
        (exists_rpow_half_le_one_sub_inv hn1 hr)
    have hDn_le : (D : ℝ) * (n : ℝ) ≤ (ε / 2) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
      have hD_le : (D : ℝ) ≤ (ε / 2) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) := calc
        (D : ℝ) = (ε / 2) * (2 * (D : ℝ) / ε) := by field_simp [hε.ne']
        _ ≤ (ε / 2) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left
            (Real.le_sqrt_of_sq_le (ceil_add_one_le_real ((le_max_right _ _).trans h12)))
            (by positivity)
        _ ≤ (ε / 2) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) := by
            gcongr; exact exists_rpow_half_le_one_sub_inv hn1 hr
      calc (D : ℝ) * (n : ℝ) ≤ ((ε / 2) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) * (n : ℝ) := by gcongr
        _ = (ε / 2) * ((n : ℝ) ^ (1 - 1 / (r : ℝ)) * (n : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (ε / 2) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
    conv_lhs => rw [← Fintype.card_fin n]
    rw [extremalNumber_le_iff_of_nonneg H (by positivity)]
    intro G _ hGfree; by_contra! hgt
    rcases exists_bipartite_peel_edges G D with
        hD_gt | ⟨T, X, Y, G₁, hTne, hdisjXY, hXY, hG₁G, hbip₁, hdegT, hG_le⟩
    · have hD_real : (#G.edgeFinset : ℝ) ≤ (D : ℝ) * (n : ℝ) := by
        exact_mod_cast (by simpa only [Fintype.card_fin] using hD_gt)
      linarith [show (0 : ℝ) < (ε / 2) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) by positivity]
    have hG₁_edges : (ε / 4) * (n : ℝ) ^ (2 - 1 / (r : ℝ)) ≤ (#G₁.edgeFinset : ℝ) := by
      have hG_real : (#G.edgeFinset : ℝ) ≤ 2 * (#G₁.edgeFinset : ℝ) + (D : ℝ) * (n : ℝ) := by
        exact_mod_cast (by simpa only [Fintype.card_fin] using hG_le)
      linarith
    have hdegT' : ∀ x ∈ T, #A + #B ≤ #(T.filter fun w ↦ G.Adj x w) := fun x hx ↦
      (by omega : #A + #B ≤ D).trans (hdegT x hx)
    have hKfree : ¬ ∃ S ⊆ X, #S = v ∧ ∀ e ∈ S.powersetCard r, e ∈ heavyEdges G₁ X Y r L := by
      rintro ⟨S, hSX, hScard, hheavy⟩
      exact hGfree (embed_H_of_heavy_clique hdisjW huniv hbipW hdeg hBL eV hTne hdisjXY hXY
        hG₁G hdegT' hSX hScard hheavy)
    have hLD := light_density_and_xPrime hbip₁ hr hrv hL hε hε1 hKfree
      (by simpa only [Fintype.card_fin] using hn_large)
      (by simpa only [Fintype.card_fin] using hG₁_edges)
    dsimp only at hLD
    simp only [Fintype.card_fin] at hLD
    set Y_high : Finset (Fin n) :=
      Y.filter fun y ↦ K * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (G₁.degree y : ℝ)
    set Y_low : Finset (Fin n) := Y \ Y_high
    set X' : Finset (Fin n) := X.filter fun x ↦
      (ε / 16) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (#(Y_low.filter fun y ↦ G₁.Adj x y) : ℝ)
    rcases hLD with ⟨hYlow_deg, hX'_lb, hZ_dense⟩
    let V' := {x : Fin n // x ∈ X'}
    let H_light : UniformHypergraph r V' :=
      { edges := (Finset.univ.powersetCard r).filter fun e ↦
          (commonNeighborsY G₁ Y_low (e.image Subtype.val)).Nonempty ∧
            e.image Subtype.val ∉ heavyEdges G₁ X Y r L
        edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }
    have hN₀_X' : N₀ ≤ Fintype.card V' := by
      rw [Fintype.card_coe]
      have h1 := ceil_add_one_le_real ((le_max_left _ _).trans ((le_max_left _ _).trans h3456))
      have hmul := mul_le_mul_of_nonneg_left h1 hc₀_pos.le
      rw [mul_div_cancel₀ _ hc₀_pos.ne'] at hmul
      exact_mod_cast Nat.ceil_le.mp (Nat.ceil_le.mpr (hmul.trans hX'_lb))
    obtain ⟨a, P₁, cell, hFam, ha₁_ge, ha_le, hreg_low, hirreg⟩ := hRSG V' H_light hN₀_X'
    have hX'_card : Fintype.card V' = #X' := Fintype.card_coe X'
    have ha₁_pos : 1 ≤ a 1 := hFam.2.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have ha₁_T₀ : a 1 ≤ T₀ := ha_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hc₀2T₀_pos : 0 < c₀ / (2 * (T₀ : ℝ)) := by positivity
    have hs₀_c₀ : (c₀ / (2 * (T₀ : ℝ))) * (n : ℝ) ≤ ((#X' / a 1 : ℕ) : ℝ) ∧
        (max N_cnt_max 1 : ℝ) ≤ ((#X' / a 1 : ℕ) : ℝ) := by
      have hthr4 := ceil_add_one_le_real ((le_max_right _ _).trans ((le_max_left _ _).trans h3456))
      have h1 : (1 : ℝ) ≤ (max N_cnt_max 1 : ℝ) := by exact_mod_cast le_max_right N_cnt_max 1
      have hc₀n_ge2T₀ : 2 * (T₀ : ℝ) ≤ c₀ * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (show 2 * (T₀ : ℝ) / c₀ ≤ (n : ℝ) by nlinarith)
          hc₀_pos.le
        rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at hmul
      have ha₁_posR : (0 : ℝ) < (a 1 : ℝ) := by exact_mod_cast ha₁_pos
      have hdiv_lt : (c₀ * (n : ℝ)) / (T₀ : ℝ) < ((#X' / a 1 : ℕ) : ℝ) + 1 := by
        have hnat_lt : #X' < (#X' / a 1 + 1) * a 1 := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ #X' ha₁_pos
        have hreal_lt : (#X' : ℝ) < (((#X' / a 1 : ℕ) : ℝ) + 1) * (a 1 : ℝ) := by
          exact_mod_cast hnat_lt
        have h2 : (c₀ * (n : ℝ)) / (T₀ : ℝ) ≤ (#X' : ℝ) / (a 1 : ℝ) :=
          div_le_div₀ (by positivity) hX'_lb (by positivity) (by exact_mod_cast ha₁_T₀)
        exact h2.trans_lt ((div_lt_iff₀ ha₁_posR).mpr hreal_lt)
      have hfirst : (c₀ / (2 * (T₀ : ℝ))) * (n : ℝ) ≤ ((#X' / a 1 : ℕ) : ℝ) := by
        have h2 : 2 ≤ (c₀ * (n : ℝ)) / (T₀ : ℝ) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < (T₀ : ℝ))).mpr (by linarith)
        linarith [show (c₀ * (n : ℝ)) / (T₀ : ℝ) = 2 * ((c₀ / (2 * (T₀ : ℝ))) * (n : ℝ)) by ring]
      have hsecond : (max N_cnt_max 1 : ℝ) ≤ (c₀ / (2 * (T₀ : ℝ))) * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hthr4 hc₀2T₀_pos.le
        rw [show (max N_cnt_max 1 : ℝ) * (2 * (T₀ : ℝ) / c₀) * (c₀ / (2 * (T₀ : ℝ))) =
            (max N_cnt_max 1 : ℝ) by field_simp [hc₀_pos.ne']] at hmul
        linarith
      exact ⟨hfirst, hsecond.trans hfirst⟩
    have hn₀'_ge : 1 ≤ Fintype.card V' / a 1 := by
      rw [hX'_card]
      exact_mod_cast (by exact_mod_cast le_max_right N_cnt_max 1 : (1 : ℝ) ≤ _).trans hs₀_c₀.2
    have rpow_inv_ge : ∀ {A : ℝ}, 0 ≤ A → ∀ {k : ℕ}, k ≤ n →
        (A / (c₀ / (2 * (T₀ : ℝ)))) ^ r ≤ (k : ℝ) →
        A ≤ (c₀ / (2 * (T₀ : ℝ))) * (n : ℝ) ^ (1 / (r : ℝ)) := fun {A} hA {k} hkn hpow ↦ by
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hk : (A / (c₀ / (2 * (T₀ : ℝ)))) ^ r ≤ (n : ℝ) :=
        hpow.trans (by exact_mod_cast hkn)
      have hrpow := Real.rpow_le_rpow (by positivity) hk (by positivity : 0 ≤ 1 / (r : ℝ))
      rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (by positivity), mul_one_div_cancel hr0,
        Real.rpow_one] at hrpow
      have hmul := mul_le_mul_of_nonneg_left hrpow hc₀2T₀_pos.le
      rwa [mul_div_cancel₀ _ hc₀2T₀_pos.ne'] at hmul
    have hC₃' : C₃ * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤
        (M : ℝ) * ((Fintype.card V' / a 1 : ℕ) : ℝ) := by
      have hC₃_le := rpow_inv_ge (by positivity : 0 ≤ C₃) le_rfl
        (ceil_add_one_le_real ((le_max_left _ _).trans ((le_max_right _ _).trans h3456)))
      have h1 : C₃ * (n : ℝ) ^ (1 - 1 / (r : ℝ)) ≤ (c₀ / (2 * (T₀ : ℝ))) * (n : ℝ) := calc
        C₃ * (n : ℝ) ^ (1 - 1 / (r : ℝ))
          ≤ ((c₀ / (2 * (T₀ : ℝ))) * (n : ℝ) ^ (1 / (r : ℝ))) * (n : ℝ) ^ (1 - 1 / (r : ℝ)) := by
              gcongr
        _ = (c₀ / (2 * (T₀ : ℝ))) * ((n : ℝ) ^ (1 / (r : ℝ)) * (n : ℝ) ^ (1 - 1 / (r : ℝ))) := by
              ring
        _ = (c₀ / (2 * (T₀ : ℝ))) * (n : ℝ) := by
              rw [← Real.rpow_add hn_pos]; ring_nf; rw [Real.rpow_one]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      rw [hX'_card]
      exact h1.trans (hs₀_c₀.1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hM1))
    obtain ⟨s₀, P, hs₀_ge, hP_parts, hP_inj, hP_disj, hP_card, hI_irreg, hI_dense⟩ :=
      exists_good_parts_of_regular H_light hFam ha₁_ge hn₀'_ge hδk_pos.le hirreg
        (min_le_right _ _) rfl hM_gt hr hrv hη_pos hη1 hC₃'
        (dense_subtype_of_dense_subset G₁ hZ_dense)
    let w : Fin r → Fin (T₀ + 1) := fun j ↦
      if h2 : 2 ≤ j.val then
        ⟨a j.val, Nat.lt_succ_of_le (ha_le j.val
          (Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩))⟩
      else ⟨1, Nat.succ_le_succ hT₀_pos⟩
    have hn₀_le_max : n₀_vec (vecOfA a) ≤ N_cnt_max := by
      rw [show vecOfA a = fun j ↦ (w j).val from funext fun j ↦ by
        dsimp only [w, vecOfA]; split_ifs <;> rfl]
      exact Finset.le_sup (f := fun w' : Fin r → Fin (T₀ + 1) ↦ n₀_vec fun j ↦ (w' j).val)
        (Finset.mem_univ w)
    have hs₀_lb : (c₀ / (2 * (T₀ : ℝ))) * (n : ℝ) ≤ (s₀ : ℝ) :=
      hs₀_c₀.1.trans (by rw [← hX'_card]; exact_mod_cast hs₀_ge)
    have hn₀_le_s₀ : n₀_vec (vecOfA a) ≤ s₀ := by
      have h1 : (N_cnt_max : ℝ) ≤ (max N_cnt_max 1 : ℝ) := by exact_mod_cast le_max_left N_cnt_max 1
      have h2 : (max N_cnt_max 1 : ℝ) ≤ (s₀ : ℝ) :=
        hs₀_c₀.2.trans (by rw [← hX'_card]; exact_mod_cast hs₀_ge)
      exact hn₀_le_max.trans (by exact_mod_cast h1.trans h2)
    have hcount_compat : ∀ (J : HypergraphComplex r V') (dke : Finset (Fin v) → ℝ),
        n₀_vec (vecOfA a) ≤ s₀ → (∀ i, #(P i) = s₀) → J.IsPartiteComplex P →
        (∀ j (hj : j ∈ Finset.Icc 2 (r - 1)) (S : Finset (Fin v)) (hSj : #S = j),
          (∃ e ∈ F.edges, S ⊆ e) →
          J.IsPartitePolyadicRegular P S
            (hSj.le.trans ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le r 1)))
            (δ_vec (vecOfA a)) (1 / (a j : ℝ)) 1) →
        (∀ e (he : e ∈ F.edges), η / 8 ≤ dke e ∧ dke e ≤ 1 ∧
          J.IsPartitePolyadicRegular P e (F.edge_card e he).le
            δk_cnt (dke e) (r_vec (vecOfA a))) →
        |(#(J.canonicalPartiteCopies P F) : ℝ) -
            HypergraphComplex.expectedPartiteCopies F s₀ (fun j ↦ 1 / (a j : ℝ)) dke| ≤
          (1 / 2) * HypergraphComplex.expectedPartiteCopies F s₀ (fun j ↦ 1 / (a j : ℝ)) dke := by
      intro J dke hn₀P hPc hJpc hlowP htopP
      have hd_eq : ∀ j ∈ Finset.Icc 2 (r - 1), dOfVec (vecOfA a) j = 1 / (a j : ℝ) := fun j hj ↦ by
        have hj_Icc := Finset.mem_Icc.mp hj
        have hjr : j < r := by omega
        have haj1 : 1 ≤ a j := hFam.2.1 j (Finset.mem_Icc.mpr ⟨by omega, hj_Icc.2⟩)
        simp only [dOfVec, hjr, ↓reduceDIte, vecOfA, hj_Icc.1, ↓reduceIte]
        rw [max_eq_right (by exact_mod_cast haj1)]
      have hexp_eq : HypergraphComplex.expectedPartiteCopies F s₀ (dOfVec (vecOfA a)) dke =
          HypergraphComplex.expectedPartiteCopies F s₀ (fun j ↦ 1 / (a j : ℝ)) dke := by
        simp only [HypergraphComplex.expectedPartiteCopies_def]
        congr 1; congr 1
        exact Finset.prod_congr rfl fun j hj ↦ by rw [hd_eq j hj]
      rw [← hexp_eq]
      refine (hvec_spec (vecOfA a)).2.2.2 V' s₀ P J dke hn₀P hPc hJpc
        (fun j hj S hSj hcov ↦ ?_) htopP
      rw [hd_eq j hj]; exact hlowP j hj S hSj hcov
    obtain ⟨J, hJ_light, hJ_copies⟩ := extract_polyad_and_count hr F hF_lin H_light hFam
      hreg_low P hP_parts hP_inj hP_disj hP_card hη_pos hI_irreg hI_dense (min_le_left _ _)
      (min_le_left _ _) rfl hn₀_le_s₀ hcount_compat
    have hc_copy_copies : c_copy * (n : ℝ) ^ v ≤ (#(J.canonicalPartiteCopies P F) : ℝ) := by
      have hs₀_pow : (c₀ / (2 * (T₀ : ℝ))) ^ v * (n : ℝ) ^ v ≤ (s₀ : ℝ) ^ v := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs₀_lb v
      have hprod_ge :
          (∏ j ∈ Finset.Icc 2 (r - 1), (1 / (T₀ : ℝ)) ^
            #(((Finset.univ : Finset (Fin v)).powersetCard j).filter
              fun S ↦ ∃ e ∈ F.edges, S ⊆ e)) ≤
          (∏ j ∈ Finset.Icc 2 (r - 1), (1 / (a j : ℝ)) ^
            #(((Finset.univ : Finset (Fin v)).powersetCard j).filter
              fun S ↦ ∃ e ∈ F.edges, S ⊆ e)) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
        have hj1 : j ∈ Finset.Icc 1 (r - 1) :=
          Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩
        exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
          (by exact_mod_cast hFam.2.1 j hj1) (by exact_mod_cast ha_le j hj1)) _
      let P_prod := ∏ j ∈ Finset.Icc 2 (r - 1), (1 / (T₀ : ℝ)) ^
        #(((Finset.univ : Finset (Fin v)).powersetCard j).filter fun S ↦ ∃ e ∈ F.edges, S ⊆ e)
      have hmid : c_copy * (n : ℝ) ^ v ≤ (1 / 2 : ℝ) * ((s₀ : ℝ) ^ v *
          (∏ j ∈ Finset.Icc 2 (r - 1), (1 / (a j : ℝ)) ^
            #(((Finset.univ : Finset (Fin v)).powersetCard j).filter
              fun S ↦ ∃ e ∈ F.edges, S ⊆ e)) * (η / 8) ^ #F.edges) := by
        calc c_copy * (n : ℝ) ^ v
            = (1 / 2 : ℝ) * (c₀ / (2 * (T₀ : ℝ))) ^ v * P_prod *
                (η / 8) ^ #F.edges * (n : ℝ) ^ v := rfl
          _ = (1 / 2 : ℝ) * (((c₀ / (2 * (T₀ : ℝ))) ^ v * (n : ℝ) ^ v) * P_prod *
                (η / 8) ^ #F.edges) := by ring
          _ ≤ (1 / 2 : ℝ) * ((s₀ : ℝ) ^ v *
                (∏ j ∈ Finset.Icc 2 (r - 1), (1 / (a j : ℝ)) ^
                  #(((Finset.univ : Finset (Fin v)).powersetCard j).filter
                    fun S ↦ ∃ e ∈ F.edges, S ⊆ e)) * (η / 8) ^ #F.edges) := by gcongr
      exact hmid.trans hJ_copies
    have hs₀_le_X' : s₀ ≤ #X' := by
      rw [← hX'_card]
      by_cases hv0 : v = 0
      · omega
      · rw [← hP_card ⟨0, Nat.pos_of_ne_zero hv0⟩]; exact Finset.card_le_univ _
    obtain ⟨Bad, hBad_le, hBad_good⟩ :=
      badCopies_card_le G₁ P ((Finset.card_le_univ X').trans_eq (Fintype.card_fin n))
        ((Finset.card_le_card Finset.sdiff_subset).trans
          ((Finset.card_le_univ Y).trans_eq (Fintype.card_fin n)))
        hP_card hs₀_le_X' hYlow_deg hK_nonneg hn1 hr
    have hBad_lt_copies : (#Bad : ℝ) < (#(J.canonicalPartiteCopies P F) : ℝ) := by
      have hB_lt : B_bad < c_copy * (n : ℝ) ^ (1 / (r : ℝ)) := by
        have h2 : B_bad + 1 ≤ c_copy * (n : ℝ) ^ (1 / (r : ℝ)) := by
          have hrpow := Real.rpow_le_rpow (by positivity)
            (ceil_add_one_le_real ((le_max_right _ _).trans ((le_max_right _ _).trans h3456)))
            (by positivity : 0 ≤ 1 / (r : ℝ))
          rw [← Real.rpow_natCast _ r, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel (by positivity : (r : ℝ) ≠ 0), Real.rpow_one] at hrpow
          have hmul := mul_le_mul_of_nonneg_left hrpow hc_copy_pos.le
          rwa [mul_div_cancel₀ _ hc_copy_pos.ne'] at hmul
        linarith
      have hpow_v : (n : ℝ) ^ ((v : ℝ) - 1 / (r : ℝ)) * (n : ℝ) ^ (1 / (r : ℝ)) = (n : ℝ) ^ v := by
        rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_natCast]
      have hlt_pow : B_bad * (n : ℝ) ^ ((v : ℝ) - 1 / (r : ℝ)) < c_copy * (n : ℝ) ^ v := calc
        B_bad * (n : ℝ) ^ ((v : ℝ) - 1 / (r : ℝ))
          < (c_copy * (n : ℝ) ^ (1 / (r : ℝ))) * (n : ℝ) ^ ((v : ℝ) - 1 / (r : ℝ)) := by gcongr
        _ = c_copy * ((n : ℝ) ^ ((v : ℝ) - 1 / (r : ℝ)) * (n : ℝ) ^ (1 / (r : ℝ))) := by ring
        _ = c_copy * (n : ℝ) ^ v := by rw [hpow_v]
      exact hBad_le.trans_lt (hlt_pow.trans_le hc_copy_copies)
    have hBad_nat : #Bad < #(J.canonicalPartiteCopies P F) := by exact_mod_cast hBad_lt_copies
    have hnot_sub : ¬ (J.canonicalPartiteCopies P F ⊆ Bad) := fun hsub ↦ by
      have hle := Finset.card_le_card hsub; omega
    obtain ⟨φ, hφ_copy, hφ_good⟩ := Finset.not_subset.mp hnot_sub
    have hφ_good' := hBad_good φ (Fintype.mem_piFinset.mpr
      (HypergraphComplex.mem_canonicalPartiteCopies.mp hφ_copy).1) hφ_good
    exact hGfree (embed_H_of_good_copy hdisjW huniv hbipW hr hdeg hfree eV hTne hdisjXY hXY
      hG₁G hdegT' Finset.sdiff_subset (Finset.filter_subset _ X) hP_disj
      (fun _ he ↦ (Finset.mem_filter.mp he).2.1) hJ_light hφ_copy hφ_good')

/-- **Conlon–Janzer–Lee Turán theorem (`ε`–`N` form)**: if `H` is a finite `C_4`-free bipartite
simple graph with vertex bipartition `A ⊔ B` in which every vertex of `B` has degree at most `r`
(`2 ≤ r`), then for every `ε > 0` there exists `N` such that `ex(n, H) ≤ ε * n ^ (2 - 1 / r)`
for all `n ≥ N`. -/
theorem exists_extremalNumber_le_mul_rpow_of_bipartite_maxDegree_free_cycleGraph_four
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hbip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (huniv : A ∪ B = Finset.univ)
    {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hfree : (cycleGraph 4).Free H) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (extremalNumber n H : ℝ) ≤ ε * (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_extremalNumber_le_mul_rpow_of_pos_le_one hbip huniv hr hdeg hfree
    (lt_min hε zero_lt_one) (min_le_right ε 1)
  exact ⟨N, fun n hn ↦
    (hN n hn).trans (mul_le_mul_of_nonneg_right (min_le_left ε 1) (by positivity))⟩

/-- **Conlon–Janzer–Lee Turán theorem (ratio convergence form)**: under the same hypotheses,
`ex(n, H) / n ^ (2 - 1 / r) → 0` as `n → ∞`. -/
theorem tendsto_extremalNumber_div_rpow_of_bipartite_maxDegree_free_cycleGraph_four
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hbip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (huniv : A ∪ B = Finset.univ)
    {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hfree : (cycleGraph 4).Free H) :
    Tendsto (fun n : ℕ ↦ (extremalNumber n H : ℝ) / (n : ℝ) ^ (2 - 1 / (r : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_extremalNumber_le_mul_rpow_of_bipartite_maxDegree_free_cycleGraph_four
    hbip huniv hr hdeg hfree (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by positivity
  have hle : (extremalNumber n H : ℝ) / (n : ℝ) ^ (2 - 1 / (r : ℝ)) ≤ ε / 2 :=
    (div_le_iff₀ hpow_pos).mpr (hN n ((le_max_left N 1).trans hn))
  have hnn : 0 ≤ (extremalNumber n H : ℝ) / (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- **Conlon–Janzer–Lee Turán theorem (`IsLittleO` form)**: under the same hypotheses,
`ex(n, H) = o(n ^ (2 - 1 / r))` as `n → ∞`. -/
theorem isLittleO_extremalNumber_rpow_of_bipartite_maxDegree_free_cycleGraph_four
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hbip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (huniv : A ∪ B = Finset.univ)
    {r : ℕ} (hr : 2 ≤ r) (hdeg : ∀ y ∈ B, H.degree y ≤ r)
    (hfree : (cycleGraph 4).Free H) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_extremalNumber_le_mul_rpow_of_bipartite_maxDegree_free_cycleGraph_four
    hbip huniv hr hdeg hfree c hc
  rw [eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hN n hn

end ConlonJanzerLee

/-! ### 2. Base Case `r = 2`, Joint Witness `C_6`, and Sharpness at `r = 1` (`P_3`) -/

section BaseTwoAndSharpness

/-- **Base case `r = 2` (ratio convergence form)**: for every finite `C_4`-free bipartite graph
`H` with bipartition `A ⊔ B` and maximum degree `≤ 2` on `B`, `ex(n, H) / n ^ (3 / 2) → 0`. -/
theorem tendsto_extremalNumber_div_rpow_two_of_bipartite_maxDegree_free_cycleGraph_four
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hbip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (huniv : A ∪ B = Finset.univ)
    (hdeg : ∀ y ∈ B, H.degree y ≤ 2) (hfree : (cycleGraph 4).Free H) :
    Tendsto (fun n : ℕ ↦ (extremalNumber n H : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)) atTop (𝓝 0) := by
  have h := tendsto_extremalNumber_div_rpow_of_bipartite_maxDegree_free_cycleGraph_four
    hbip huniv (r := 2) le_rfl hdeg hfree
  simpa only [show (2 : ℝ) - 1 / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num] using h

/-- **Base case `r = 2` (`IsLittleO` form)**: under the same hypotheses,
`ex(n, H) = o(n ^ (3 / 2))`. -/
theorem isLittleO_extremalNumber_rpow_two_of_bipartite_maxDegree_free_cycleGraph_four
    {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hbip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (huniv : A ∪ B = Finset.univ)
    (hdeg : ∀ y ∈ B, H.degree y ≤ 2) (hfree : (cycleGraph 4).Free H) :
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have h := isLittleO_extremalNumber_rpow_of_bipartite_maxDegree_free_cycleGraph_four
    hbip huniv (r := 2) le_rfl hdeg hfree
  simpa only [show (2 : ℝ) - 1 / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num] using h

/-- **Joint non-vacuity witness on `C_6`**: `cycleGraph 6` with bipartition
`A = {0, 2, 4}`, `B = {1, 3, 5}` is bipartite, `C_4`-free, and has exact degree `2` on `B`. -/
theorem cycleGraph_six_bipartite_maxDegree_two_free_cycleGraph_four :
    let A : Finset (Fin 6) := {0, 2, 4}
    let B : Finset (Fin 6) := {1, 3, 5}
    (cycleGraph 6).IsBipartiteWith (A : Set (Fin 6)) (B : Set (Fin 6)) ∧
      A ∪ B = Finset.univ ∧
      (∀ y ∈ B, (cycleGraph 6).degree y ≤ 2) ∧
      (cycleGraph 4).Free (cycleGraph 6) ∧
      (∀ y ∈ B, 2 ≤ (cycleGraph 6).degree y) := by
  intro A B
  refine ⟨⟨Finset.disjoint_coe.mpr (by decide), ?_⟩, by decide, ?_, ?_, ?_⟩
  · intro u v huv; revert u v huv; decide
  · intro y _; rw [cycleGraph_degree_three_le]
  · rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]
    intro u v huv; rw [cycleGraph_neighborFinset, cycleGraph_neighborFinset]
    revert u v huv; decide
  · intro y _; rw [cycleGraph_degree_three_le]

/-- **Conlon–Janzer–Lee corollary on `C_6`**: `ex(n, C_6) = o(n ^ (3 / 2))`. -/
theorem isLittleO_extremalNumber_cycleGraph_six :
    (fun n : ℕ ↦ (extremalNumber n (cycleGraph 6) : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨hbip, huniv, hdeg, hfree, _⟩ :=
    cycleGraph_six_bipartite_maxDegree_two_free_cycleGraph_four
  exact isLittleO_extremalNumber_rpow_two_of_bipartite_maxDegree_free_cycleGraph_four
    hbip huniv hdeg hfree

/-- **Sharpness bipartite witness at `r = 1` on `P_3`**: `pathGraph 3` with bipartition
`A = {1}`, `B = {0, 2}` is `C_4`-free and has degree `≤ 1` on `B`. -/
theorem pathGraph_three_bipartite_maxDegree_one_free_cycleGraph_four :
    let A : Finset (Fin 3) := {1}
    let B : Finset (Fin 3) := {0, 2}
    (pathGraph 3).IsBipartiteWith (A : Set (Fin 3)) (B : Set (Fin 3)) ∧
      A ∪ B = Finset.univ ∧
      (∀ y ∈ B, (pathGraph 3).degree y ≤ 1) ∧
      (cycleGraph 4).Free (pathGraph 3) := by
  intro A B
  refine ⟨⟨Finset.disjoint_coe.mpr (by decide), ?_⟩, by decide, ?_, ?_⟩
  · intro u v huv; revert u v huv; decide
  · intro y hy
    rw [← (pathGraph 3).card_neighborFinset_eq_degree]
    have hsub : (pathGraph 3).neighborFinset y ⊆ {1} := fun w hw ↦ by
      rw [mem_neighborFinset] at hw; revert y hy w hw; decide
    exact (Finset.card_le_card hsub).trans (by simp)
  · rintro ⟨f⟩
    have hle := Fintype.card_le_of_injective f f.injective
    simp at hle

private def matchingGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val / 2 = v.val / 2 ∧ u ≠ v
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ ↦ h rfl⟩

private instance (n : ℕ) : DecidableRel (matchingGraph n).Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

/-- **Exact extremal number of `P_3`**: `ex(n, P_3) = ⌊n / 2⌋` for every `n : ℕ`. -/
theorem extremalNumber_pathGraph_three (n : ℕ) :
    extremalNumber n (pathGraph 3) = n / 2 := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← Fintype.card_fin n]
    rw [extremalNumber_le_iff]
    intro G _ hfree
    simpa only [Fintype.card_fin, Nat.sub_self, show 3 - 2 = 1 by rfl, one_mul] using
      card_edgeFinset_le_div_two_of_free_pathGraph (by omega : 2 ≤ 3) hfree
  · have hfree : (pathGraph 3).Free (matchingGraph n) := by
      rintro ⟨f⟩
      have h01 := f.toHom.map_adj (by decide : (pathGraph 3).Adj 0 1)
      have h12 := f.toHom.map_adj (by decide : (pathGraph 3).Adj 1 2)
      change (matchingGraph n).Adj (f 0) (f 1) at h01
      change (matchingGraph n).Adj (f 1) (f 2) at h12
      have h02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
      rcases h01 with ⟨hd01, hn01⟩; rcases h12 with ⟨hd12, hn12⟩
      have h0 : (f 0).val ≠ (f 1).val := fun h ↦ hn01 (Fin.ext h)
      have h1 : (f 1).val ≠ (f 2).val := fun h ↦ hn12 (Fin.ext h)
      have h2 : (f 0).val ≠ (f 2).val := fun h ↦ h02 (Fin.ext h)
      omega
    have hcard : n / 2 ≤ #(matchingGraph n).edgeFinset := by
      have hinj : Function.Injective (fun k : Fin (n / 2) ↦
          s((⟨2 * k.val, by omega⟩ : Fin n), ⟨2 * k.val + 1, by omega⟩)) := by
        intro k₁ k₂ hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact Fin.ext (by have hv := congrArg Fin.val h1; dsimp only at hv; omega)
      calc n / 2 = Fintype.card (Fin (n / 2)) := (Fintype.card_fin (n / 2)).symm
        _ ≤ #(matchingGraph n).edgeFinset := by
            rw [← Finset.card_univ]
            refine Finset.card_le_card_of_injOn _ (fun k _ ↦ ?_) (fun k₁ _ k₂ _ h ↦ hinj h)
            refine mem_edgeFinset.mpr ⟨?_, fun hEq ↦ ?_⟩
            · dsimp only; omega
            · have hv := congrArg Fin.val hEq; dsimp only at hv; omega
    exact hcard.trans (by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree)

/-- **Sharpness of `r ≥ 2`**: `ex(n, P_3)` is not `o(n ^ (2 - 1 / 1)) = o(n)`. -/
theorem not_isLittleO_extremalNumber_pathGraph_three :
    ¬ ((fun n : ℕ ↦ (extremalNumber n (pathGraph 3) : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (1 : ℝ))) := by
  intro ho
  have hbd := (Asymptotics.isLittleO_iff.mp ho) (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [eventually_atTop] at hbd
  obtain ⟨N, hN⟩ := hbd
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have h2m_ge : N ≤ 2 * m := by have := le_max_left N 1; omega
  have hle := hN (2 * m) h2m_ge
  rw [extremalNumber_pathGraph_three (2 * m), show (2 * m) / 2 = m by omega,
    show (2 : ℝ) - 1 / (1 : ℝ) = 1 by norm_num, Real.rpow_one,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    Nat.cast_mul, Nat.cast_ofNat] at hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  linarith

end BaseTwoAndSharpness

end SimpleGraph
