module

public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.CliqueBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Clique-Number Upper-Bound Conjecture for Local Metric Dimension

This module formalizes the open clique-number upper-bound conjecture of Ghalavand, Henning, and
Tavakoli (2023, Conjecture 2) for the local metric dimension `G.localMetricDim` of finite
connected simple graphs `G`:

$$\dim_l(G) \le \left(\frac{\omega(G) - 2}{\omega(G) - 1}\right) |V(G)| \qquad
\text{whenever } |V(G)| \ge \omega(G) + 1 \ge 4.$$

We state the conjecture universe-polymorphically (`SimpleGraph.LocalMetricDimCliqueConjecture`),
provide its cleared-denominator natural-number equivalence
(`SimpleGraph.localMetricDim_le_cliqueRatio_iff_nat`), prove the unconditional $\omega(G) = 3$ case
via `PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.CliqueBounds`, establish the exact
formula `SimpleGraph.localMetricDim_completeGraph` ($\dim_l(K_n) = n - 1$ for $n \ge 1$), and
record concrete witnesses showing necessity of both $|V| \ge \omega(G) + 1$ ($K_3$, $K_4$) and
connectedness ($K_3 \sqcup K_2$), alongside equality attainment on $K_4^{-1}$.

## Main declarations

* `SimpleGraph.LocalMetricDimCliqueConjecture`,
  `SimpleGraph.localMetricDimCliqueConjecture_def`,
  `SimpleGraph.localMetricDim_le_cliqueRatio_iff_nat`,
  `SimpleGraph.localMetricDimCliqueConjecture_iff_nat`.
* `SimpleGraph.localMetricDim_completeGraph`,
  `SimpleGraph.localMetricDim_le_cliqueConjectureBound_of_cliqueNum_eq_three`.
* `SimpleGraph.not_localMetricDim_cliqueBound_completeGraph_three`,
  `SimpleGraph.not_localMetricDim_cliqueBound_completeGraph_four`,
  `SimpleGraph.localMetricDim_completeGraph_erase_edge_four`,
  `SimpleGraph.not_localMetricDim_cliqueBound_triangleDisjointUnionEdge`.

## References

* Ali Ghalavand, Xueliang Li, *On the local metric dimension of $K_5$-free graphs*,
  arXiv:2507.13752 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section Conjecture

/-- **Ghalavand--Henning--Tavakoli Conjecture (2023, Conjecture 2)**: every finite connected
simple graph `G` on `V : Type u` satisfying `3 ≤ G.cliqueNum` and `G.cliqueNum + 1 ≤ Fintype.card V`
obeys `G.localMetricDim ≤ ((G.cliqueNum - 2) / (G.cliqueNum - 1)) * Fintype.card V`. -/
def LocalMetricDimCliqueConjecture.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    G.Connected → 3 ≤ G.cliqueNum → G.cliqueNum + 1 ≤ Fintype.card V →
      (G.localMetricDim : ℝ) ≤
        (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) * (Fintype.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.LocalMetricDimCliqueConjecture`. -/
theorem localMetricDimCliqueConjecture_def.{u} :
    LocalMetricDimCliqueConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.Connected → 3 ≤ G.cliqueNum → G.cliqueNum + 1 ≤ Fintype.card V →
          (G.localMetricDim : ℝ) ≤
            (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) * (Fintype.card V : ℝ) :=
  Iff.rfl

/-- Equivalence between the real-division bound in `LocalMetricDimCliqueConjecture` and the
cleared-denominator natural-number inequality `(G.cliqueNum - 1) * G.localMetricDim ≤
(G.cliqueNum - 2) * Fintype.card V` when `3 ≤ G.cliqueNum`. -/
theorem localMetricDim_le_cliqueRatio_iff_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hω : 3 ≤ G.cliqueNum) :
    (G.localMetricDim : ℝ) ≤
        (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) * (Fintype.card V : ℝ) ↔
      (G.cliqueNum - 1) * G.localMetricDim ≤ (G.cliqueNum - 2) * Fintype.card V := by
  have hden : (0 : ℝ) < (G.cliqueNum : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (G.cliqueNum : ℝ) := by exact_mod_cast hω
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, mul_comm (G.localMetricDim : ℝ)]
  have h1 : (G.cliqueNum : ℝ) - 1 = ((G.cliqueNum - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h2 : (G.cliqueNum : ℝ) - 2 = ((G.cliqueNum - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [h1, h2]
  exact_mod_cast Iff.rfl

/-- Natural-number formulation of `SimpleGraph.LocalMetricDimCliqueConjecture`. -/
theorem localMetricDimCliqueConjecture_iff_nat.{u} :
    LocalMetricDimCliqueConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.Connected → 3 ≤ G.cliqueNum → G.cliqueNum + 1 ≤ Fintype.card V →
          (G.cliqueNum - 1) * G.localMetricDim ≤ (G.cliqueNum - 2) * Fintype.card V := by
  rw [localMetricDimCliqueConjecture_def]
  refine forall₄_congr fun V _ G hconn ↦ forall₂_congr fun hω hcard ↦ ?_
  exact localMetricDim_le_cliqueRatio_iff_nat G hω

end Conjecture

section CompleteAndCliqueThree

/-- Every nonempty finite complete graph `⊤ : SimpleGraph V` has local metric dimension
`Fintype.card V - 1` (Okamoto--Phinezy--Zhang 2010). -/
theorem localMetricDim_completeGraph (V : Type*) [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).localMetricDim = Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hgen :
      (⊤ : SimpleGraph V).IsLocalMetricGenerator ((Finset.univ.erase v₀ : Finset V) : Set V) := by
    rw [connected_top.isLocalMetricGenerator_iff_dist]
    intro u w huw
    by_cases hu : u ∈ Finset.univ.erase v₀
    · refine ⟨u, hu, ?_⟩
      rw [dist_self]
      exact (connected_top.pos_dist_of_ne huw.ne).ne
    · by_cases hw : w ∈ Finset.univ.erase v₀
      · refine ⟨w, hw, ?_⟩
        rw [dist_self]
        exact (connected_top.pos_dist_of_ne huw.ne').ne'
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hu hw
        exact (huw.ne (hu.trans hw.symm)).elim
  have hle : (⊤ : SimpleGraph V).localMetricDim ≤ Fintype.card V - 1 := by
    refine (localMetricDim_le_of_isLocalMetricGenerator hgen).trans_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
  refine le_antisymm hle ?_
  obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph V).exists_finset_card_eq_localMetricDim
  rw [← hcard]
  by_contra! hlt
  have hcompl_ge2 : 2 ≤ (Finset.univ \ S).card := by
    have hsum := Finset.card_sdiff_add_card_inter Finset.univ S
    rw [Finset.univ_inter, Finset.card_univ] at hsum
    omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
  rw [Finset.mem_sdiff] at hu hw
  have hadj : (⊤ : SimpleGraph V).Adj u w := huw
  obtain ⟨v, hvS, hdist⟩ := (connected_top.isLocalMetricGenerator_iff_dist _).mp hS hadj
  have hvu : v ≠ u := fun h ↦ hu.2 (h ▸ hvS)
  have hvw : v ≠ w := fun h ↦ hw.2 (h ▸ hvS)
  have hdu : (⊤ : SimpleGraph V).dist v u = 1 := dist_eq_one_iff_adj.mpr hvu
  have hdw : (⊤ : SimpleGraph V).dist v w = 1 := dist_eq_one_iff_adj.mpr hvw
  exact hdist (hdu.trans hdw.symm)

/-- The clique-number bound of `LocalMetricDimCliqueConjecture` holds unconditionally whenever
`G.cliqueNum = 3` and `4 ≤ Fintype.card V`. -/
theorem localMetricDim_le_cliqueConjectureBound_of_cliqueNum_eq_three {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 4 ≤ Fintype.card V)
    (hω : G.cliqueNum = 3) :
    (G.localMetricDim : ℝ) ≤
      (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) * (Fintype.card V : ℝ) := by
  rw [localMetricDim_le_cliqueRatio_iff_nat G (by omega), hω]
  have hle := localMetricDim_le_half_card_of_cliqueNum_eq_three G hconn hcard hω
  omega

end CompleteAndCliqueThree

section Witnesses

/-- On `K₃` (`⊤ : SimpleGraph (Fin 3)`), `cliqueNum = 3` and `localMetricDim = 2 > (1/2) * 3`,
showing `G.cliqueNum + 1 ≤ Fintype.card V` cannot be weakened to `G.cliqueNum ≤ Fintype.card V`. -/
theorem not_localMetricDim_cliqueBound_completeGraph_three :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
      (⊤ : SimpleGraph (Fin 3)).cliqueNum = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).localMetricDim = 2 ∧
      ¬ ((⊤ : SimpleGraph (Fin 3)).localMetricDim : ℝ) ≤
        ((((⊤ : SimpleGraph (Fin 3)).cliqueNum : ℝ) - 2) /
          (((⊤ : SimpleGraph (Fin 3)).cliqueNum : ℝ) - 1)) * (Fintype.card (Fin 3) : ℝ) := by
  have hdim : (⊤ : SimpleGraph (Fin 3)).localMetricDim = 2 := by
    rw [localMetricDim_completeGraph (Fin 3), Fintype.card_fin]
  have hω : (⊤ : SimpleGraph (Fin 3)).cliqueNum = 3 := by simp [cliqueNum_top]
  refine ⟨connected_top, hω, hdim, fun h ↦ ?_⟩
  rw [localMetricDim_le_cliqueRatio_iff_nat _ (by omega), hω, hdim, Fintype.card_fin] at h
  omega

/-- On `K₄` (`⊤ : SimpleGraph (Fin 4)`), `cliqueNum = 4` and `localMetricDim = 3 > (2/3) * 4`,
showing `G.cliqueNum + 1 ≤ Fintype.card V` is sharp at `ω(G) = 4`. -/
theorem not_localMetricDim_cliqueBound_completeGraph_four :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      (⊤ : SimpleGraph (Fin 4)).cliqueNum = 4 ∧
      (⊤ : SimpleGraph (Fin 4)).localMetricDim = 3 ∧
      ¬ ((⊤ : SimpleGraph (Fin 4)).localMetricDim : ℝ) ≤
        ((((⊤ : SimpleGraph (Fin 4)).cliqueNum : ℝ) - 2) /
          (((⊤ : SimpleGraph (Fin 4)).cliqueNum : ℝ) - 1)) * (Fintype.card (Fin 4) : ℝ) := by
  have hdim : (⊤ : SimpleGraph (Fin 4)).localMetricDim = 3 := by
    rw [localMetricDim_completeGraph (Fin 4), Fintype.card_fin]
  have hω : (⊤ : SimpleGraph (Fin 4)).cliqueNum = 4 := by simp [cliqueNum_top]
  refine ⟨connected_top, hω, hdim, fun h ↦ ?_⟩
  rw [localMetricDim_le_cliqueRatio_iff_nat _ (by omega), hω, hdim, Fintype.card_fin] at h
  omega

/-- The diamond graph `K₄⁻¹` on `Fin 4` is connected with `cliqueNum = 3` and attains equality
`localMetricDim = 2 = (1/2) * 4` in `LocalMetricDimCliqueConjecture`. -/
theorem localMetricDim_completeGraph_erase_edge_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}).Connected ∧
      ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}).cliqueNum = 3 ∧
      ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}).localMetricDim = 2 := by
  let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}
  have hconn : G.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have h01 : G.Adj 0 1 := by simp [G]
    have h02 : G.Adj 0 2 := by simp [G]
    have h03 : G.Adj 0 3 := by simp [G]
    have r01 : G.Reachable 0 1 := h01.reachable
    have r02 : G.Reachable 0 2 := h02.reachable
    have r03 : G.Reachable 0 3 := h03.reachable
    fin_cases u <;> fin_cases v
    · exact Reachable.refl 0
    · exact r01
    · exact r02
    · exact r03
    · exact r01.symm
    · exact Reachable.refl 1
    · exact r01.symm.trans r02
    · exact r01.symm.trans r03
    · exact r02.symm
    · exact r02.symm.trans r01
    · exact Reachable.refl 2
    · exact r02.symm.trans r03
    · exact r03.symm
    · exact r03.symm.trans r01
    · exact r03.symm.trans r02
    · exact Reachable.refl 3
  have hω : G.cliqueNum = 3 := cliqueNum_completeGraph_erase_edge_four
  have hle : G.localMetricDim ≤ 2 :=
    G.localMetricDim_le_localAdjMetricDim.trans_eq localAdjMetricDim_completeGraph_erase_edge_four
  have hge : 2 ≤ G.localMetricDim := by
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_localMetricDim
    rw [← hcard]
    by_contra! hlt
    obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
    have hS' : G.IsLocalMetricGenerator (({s} : Finset (Fin 4)) : Set (Fin 4)) :=
      hS.mono (Finset.coe_subset.mpr hs)
    rw [hconn.isLocalMetricGenerator_iff_dist] at hS'
    fin_cases s
    · obtain ⟨w, hw, hd⟩ := @hS' 1 2 (by simp [G])
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      subst hw
      have h1 : G.dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (by simp [G])
      have h2 : G.dist 0 2 = 1 := dist_eq_one_iff_adj.mpr (by simp [G])
      exact hd (h1.trans h2.symm)
    · obtain ⟨w, hw, hd⟩ := @hS' 0 2 (by simp [G])
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      subst hw
      have h1 : G.dist 1 0 = 1 := dist_eq_one_iff_adj.mpr (by simp [G])
      have h2 : G.dist 1 2 = 1 := dist_eq_one_iff_adj.mpr (by simp [G])
      exact hd (h1.trans h2.symm)
    · obtain ⟨w, hw, hd⟩ := @hS' 0 1 (by simp [G])
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      subst hw
      have h1 : G.dist 2 0 = 1 := dist_eq_one_iff_adj.mpr (by simp [G])
      have h2 : G.dist 2 1 = 1 := dist_eq_one_iff_adj.mpr (by simp [G])
      exact hd (h1.trans h2.symm)
    · obtain ⟨w, hw, hd⟩ := @hS' 0 1 (by simp [G])
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      subst hw
      have h1 : G.dist 3 0 = 1 := dist_eq_one_iff_adj.mpr (by simp [G])
      have h2 : G.dist 3 1 = 1 := dist_eq_one_iff_adj.mpr (by simp [G])
      exact hd (h1.trans h2.symm)
  exact ⟨hconn, hω, le_antisymm hle hge⟩

/-- The disconnected graph `K₃ ⊔ K₂` on `Fin 3 ⊕ Fin 2` has `cliqueNum = 3`, order `5 ≥ 4`, and
`localMetricDim = 3 > (1/2) * 5`, demonstrating that connectedness cannot be omitted from
`LocalMetricDimCliqueConjecture`. -/
theorem not_localMetricDim_cliqueBound_triangleDisjointUnionEdge :
    let G := SimpleGraph.sum (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))
    G.cliqueNum = 3 ∧ G.localMetricDim = 3 ∧
      ¬ (G.localMetricDim : ℝ) ≤
        (((G.cliqueNum : ℝ) - 2) / ((G.cliqueNum : ℝ) - 1)) *
          (Fintype.card (Fin 3 ⊕ Fin 2) : ℝ) := by
  intro G
  have hω : G.cliqueNum = 3 := cliqueNum_triangleDisjointUnionEdge
  have hle : G.localMetricDim ≤ 3 :=
    G.localMetricDim_le_localAdjMetricDim.trans_eq localAdjMetricDim_triangleDisjointUnionEdge
  have hge : 3 ≤ G.localMetricDim := by
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_localMetricDim
    rw [← hcard]
    have hcomp : ∀ x y : Fin 3 ⊕ Fin 2, G.Reachable x y → x.isLeft = y.isLeft := by
      rintro x y ⟨p⟩
      induction p with
      | nil => rfl
      | @cons a b _ hab _ ih =>
        have hside : a.isLeft = b.isLeft := by
          rcases a with _ | _ <;> rcases b with _ | _ <;> simp [G] at hab ⊢
        exact hside.trans ih
    have hL : 2 ≤ (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x).card := by
      by_contra! hlt
      let L_out : Finset (Fin 3 ⊕ Fin 2) :=
        (Finset.univ.image Sum.inl : Finset (Fin 3 ⊕ Fin 2)).filter (· ∉ S)
      have hL_part : (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x).card + L_out.card = 3 := by
        have h1 : (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x) =
            (Finset.univ.image Sum.inl : Finset (Fin 3 ⊕ Fin 2)).filter (· ∈ S) := by
          ext x
          rcases x with a | b <;> simp [and_comm]
        have hcard_img : (Finset.univ.image Sum.inl : Finset (Fin 3 ⊕ Fin 2)).card = 3 := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_univ, Fintype.card_fin]
        rw [h1, Finset.card_filter_add_card_filter_not, hcard_img]
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < L_out.card)
      rw [Finset.mem_filter, Finset.mem_image] at hu hv
      obtain ⟨⟨a, _, rfl⟩, haS⟩ := hu
      obtain ⟨⟨a', _, rfl⟩, ha'S⟩ := hv
      have haa' : a ≠ a' := fun h ↦ huv (congrArg Sum.inl h)
      have hadj : G.Adj (Sum.inl a) (Sum.inl a') := by simp [G, haa']
      obtain ⟨w, hwS, hed⟩ := hS hadj
      rcases w with c | d
      · have hca : c ≠ a := fun h ↦ haS (h ▸ hwS)
        have hca' : c ≠ a' := fun h ↦ ha'S (h ▸ hwS)
        have h1 : G.edist (Sum.inl c) (Sum.inl a) = 1 :=
          edist_eq_one_iff_adj.mpr (by simp [G, hca])
        have h2 : G.edist (Sum.inl c) (Sum.inl a') = 1 :=
          edist_eq_one_iff_adj.mpr (by simp [G, hca'])
        exact hed (h1.trans h2.symm)
      · have hnr1 : ¬ G.Reachable (Sum.inr d) (Sum.inl a) := fun hr ↦ by
          have := hcomp _ _ hr
          simp at this
        have hnr2 : ¬ G.Reachable (Sum.inr d) (Sum.inl a') := fun hr ↦ by
          have := hcomp _ _ hr
          simp at this
        rw [edist_eq_top_of_not_reachable hnr1, edist_eq_top_of_not_reachable hnr2] at hed
        exact hed rfl
    have hR : 1 ≤ (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x).card := by
      by_contra! hlt
      have h0 : (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x).card = 0 := by omega
      obtain ⟨w, hwS, hed⟩ := hS (by simp [G] : G.Adj (Sum.inr (0 : Fin 2)) (Sum.inr 1))
      rcases w with c | d
      · have hnr0 : ¬ G.Reachable (Sum.inl c) (Sum.inr (0 : Fin 2)) := fun hr ↦ by
          have := hcomp _ _ hr
          simp at this
        have hnr1 : ¬ G.Reachable (Sum.inl c) (Sum.inr (1 : Fin 2)) := fun hr ↦ by
          have := hcomp _ _ hr
          simp at this
        rw [edist_eq_top_of_not_reachable hnr0, edist_eq_top_of_not_reachable hnr1] at hed
        exact hed rfl
      · have hmem : Sum.inr d ∈ S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x :=
          Finset.mem_filter.mpr ⟨hwS, rfl⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        simp at hmem
    have hdisj : Disjoint (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x)
        (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x) := by
      rw [Finset.disjoint_left]
      intro x hxL hxR
      rcases x with a | b <;> simp at hxL hxR
    have hunion_sub : (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x) ∪
        (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x) ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_union := Finset.card_union_of_disjoint hdisj
    have hle_card := Finset.card_le_card hunion_sub
    omega
  have hdim : G.localMetricDim = 3 := le_antisymm hle hge
  refine ⟨hω, hdim, fun h ↦ ?_⟩
  rw [localMetricDim_le_cliqueRatio_iff_nat G (by omega), hω, hdim, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at h
  omega

end Witnesses

end SimpleGraph
