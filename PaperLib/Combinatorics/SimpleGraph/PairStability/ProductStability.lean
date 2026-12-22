/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PairStability.BoxProductRefinement
public import PaperLib.Combinatorics.SimpleGraph.PairStability.CartesianSkeleton
public import PaperLib.Combinatorics.SimpleGraph.PairStability.BipartiteStability

/-!
# Direct-Product Stability, Coprime-Valency Decomposition, and Pair Rigidity

This module establishes the main direct-product stability and nontrivial-instability classification
theorems: Hammack–Imrich–Klavžar direct-product stability for connected, twin-free, non-bipartite,
coprime graphs (`isPairStable_of_factors_not_isBipartite`,
`isPairStable_of_connected_not_isBipartite_isTwinFree`), the coprime-valency automorphism
decomposition when one factor is bipartite
(`prodAut_decomp_of_isRegularOfDegree_coprime_isBipartite`,
`isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite`), the `Σ`-automorphism and
nontrivial-instability characterization
(`isNontriviallyUnstable_iff_exists_nonDiagonal_isSigmaAut_or`,
`isNontriviallyUnstable_iff_exists_nonDiagonal_isSigmaAut_of_not_isBipartite`,
`isNontriviallyUnstable_iff_of_isBipartite`), the repaired exclusion/reduction criteria under the
sharp condition `¬ G.IsBipartite ∨ H.IsStable`, and concrete stability/instability witnesses.

## Main declarations

* `SimpleGraph.IsRegularOfDegree.isBipartite_of_one`,
  `SimpleGraph.two_le_degree_of_not_isBipartite`: degree bounds for non-bipartite regular graphs.
* `SimpleGraph.isPairStable_of_factors_not_isBipartite`,
  `SimpleGraph.isPairStable_of_connected_not_isBipartite_isTwinFree`: Hammack–Imrich–Klavžar
  pair-stability theorem (`[HIK2011, Theorem 8.18]`).
* `SimpleGraph.prodAut_decomp_of_isRegularOfDegree_coprime_isBipartite`,
  `SimpleGraph.isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite`: coprime-valency
  bipartite automorphism decomposition and reduction of `(G, H)` pair stability to `G.IsStable`.
* `SimpleGraph.isNontriviallyUnstable_iff_exists_nonDiagonal_isSigmaAut_or`,
  `SimpleGraph.isNontriviallyUnstable_iff_exists_nonDiagonal_isSigmaAut_of_not_isBipartite`,
  `SimpleGraph.isNontriviallyUnstable_iff_of_isBipartite`,
  `SimpleGraph.not_isNontriviallyUnstable_of_not_isBipartite_or_isStable`,
  `SimpleGraph.not_isStable_of_isNontriviallyUnstable_of_not_isBipartite_or_isStable`:
  characterization of nontrivial instability in terms of non-diagonal `Σ`-automorphisms and
  repaired reduction/exclusion theorems.
* Concrete witnesses: `SimpleGraph.isPairStable_completeGraph_fin_three_fin_four`,
  `SimpleGraph.isNontriviallyUnstable_fin12Circulant_cycleGraph_six`,
  `SimpleGraph.not_isNontriviallyUnstable_completeGraph_fin_four_cycleGraph_six`.

## References

* Yan-Li Qin, Binzhou Xia, Sanming Zhou, *Stability of graph pairs involving vertex-transitive
  graphs*, arXiv:2210.06777 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped PaperLib.SimpleGraph.SymmGraph

namespace SimpleGraph

open PaperLib.SimpleGraph (SymmGraph AreCoprime ofSimpleGraph not_areCoprime_of_factor
  areCoprime_of_isRegularOfDegree_coprime areCoprime_completeGraph_fin_three_fin_four)

/-! ### 1. Degree Bounds for Non-Bipartite Regular Graphs -/

section DegreeBounds

private lemma exists_adj_of_degree_pos {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hk : G.IsRegularOfDegree k) (hk_pos : 0 < k) (v : V) :
    ∃ w : V, G.Adj v w := by
  have hpos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree, hk v]
    exact hk_pos
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩

/-- Every finite `1`-regular simple graph is bipartite. -/
theorem IsRegularOfDegree.isBipartite_of_one {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (h1 : G.IsRegularOfDegree 1) : G.IsBipartite := by
  classical
  have hncard : ∀ v : V, (G.neighborSet v).ncard = 1 := fun v ↦ by
    rw [G.ncard_neighborSet, h1 v]
  let f : V → V := fun v ↦ (Set.ncard_eq_one.mp (hncard v)).choose
  have hf_set : ∀ v : V, G.neighborSet v = {f v} := fun v ↦
    (Set.ncard_eq_one.mp (hncard v)).choose_spec
  have hf_adj : ∀ v : V, G.Adj v (f v) := fun v ↦ by
    change f v ∈ G.neighborSet v
    rw [hf_set v]
    rfl
  have hf_unique : ∀ v w : V, G.Adj v w → w = f v := fun v w hvw ↦ by
    have hm : w ∈ G.neighborSet v := hvw
    rwa [hf_set v, Set.mem_singleton_iff] at hm
  have hf_invol : ∀ v : V, f (f v) = v := fun v ↦
    (hf_unique (f v) v (hf_adj v).symm).symm
  have hf_ne : ∀ v : V, f v ≠ v := fun v h ↦ G.irrefl (h ▸ hf_adj v)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let c : V → Bool := fun v ↦ decide ((e v).val < (e (f v)).val)
  refine ⟨G.recolorOfEquiv finTwoEquiv.symm (Coloring.mk c fun {u v} hadj heq ↦ ?_)⟩
  obtain rfl : v = f u := hf_unique u v hadj
  have hne_val : (e u).val ≠ (e (f u)).val := fun h ↦
    (hf_ne u).symm (e.injective (Fin.ext h))
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hc_u : c u = true := decide_eq_true hlt
    have hnot : ¬ ((e (f u)).val < (e (f (f u))).val) := by rw [hf_invol]; omega
    have hc_fu : c (f u) = false := decide_eq_false hnot
    exact Bool.false_ne_true (hc_fu.symm.trans (heq.symm.trans hc_u))
  · have hlt2 : (e (f u)).val < (e (f (f u))).val := by rw [hf_invol]; exact hgt
    have hc_u : c u = false := decide_eq_false (by omega)
    have hc_fu : c (f u) = true := decide_eq_true hlt2
    exact Bool.false_ne_true (hc_u.symm.trans (heq.trans hc_fu))

/-- Every finite non-bipartite `k`-regular simple graph has degree `2 ≤ k`. -/
theorem two_le_degree_of_not_isBipartite {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hk : G.IsRegularOfDegree k) (hnb : ¬ G.IsBipartite) : 2 ≤ k := by
  by_contra hlt
  have hle : k ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
  · have hbot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      intro huv
      have hpos : 0 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      rw [hk u] at hpos
      omega
    exact hnb (hbot ▸ IsBipartite.bot V)
  · exact hnb hk.isBipartite_of_one

private lemma nontrivial_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) : Nontrivial V := by
  by_contra hns
  rw [not_nontrivial_iff_subsingleton] at hns
  exact hnb ⟨Coloring.mk (fun _ ↦ 0) fun {u v} huv ↦
    absurd (Subsingleton.elim u v) huv.ne⟩

private lemma exists_adj_of_connected_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hGc : G.Connected) (hnb : ¬ G.IsBipartite) : ∃ u v : V, G.Adj u v := by
  have : Nontrivial V := nontrivial_of_not_isBipartite hnb
  obtain ⟨u⟩ := hGc.nonempty
  obtain ⟨v, huv⟩ := hGc.neighborSet_nonempty u
  exact ⟨u, v, huv⟩

end DegreeBounds

/-! ### 2. Direct-Product Stability for Non-Bipartite Factors -/

section NonBipartitePairStability

private noncomputable def equivOfSubsingletonFst {α β A B C : Type*}
    [Nonempty B] [Nonempty C] [Subsingleton B] [Subsingleton C]
    (e₁ : α ≃ A × B) (e₂ : β ≃ A × C) : α ≃ β where
  toFun v := e₂.symm ((e₁ v).1, Classical.arbitrary C)
  invFun v' := e₁.symm ((e₂ v').1, Classical.arbitrary B)
  left_inv v := by
    have hp : ((e₂ (e₂.symm ((e₁ v).1, Classical.arbitrary C))).1, Classical.arbitrary B) =
        e₁ v := by
      rw [e₂.apply_symm_apply]; exact Prod.ext rfl (Subsingleton.elim _ (e₁ v).2)
    dsimp only; rw [hp, e₁.symm_apply_apply]
  right_inv v' := by
    have hp : ((e₁ (e₁.symm ((e₂ v').1, Classical.arbitrary B))).1, Classical.arbitrary C) =
        e₂ v' := by
      rw [e₁.apply_symm_apply]; exact Prod.ext rfl (Subsingleton.elim _ (e₂ v').2)
    dsimp only; rw [hp, e₂.symm_apply_apply]

private lemma equivOfSubsingletonFst_apply {α β A B C : Type*}
    [Nonempty B] [Nonempty C] [Subsingleton B] [Subsingleton C]
    (e₁ : α ≃ A × B) (e₂ : β ≃ A × C) (a : A) (b : B) (c : C) :
    equivOfSubsingletonFst e₁ e₂ (e₁.symm (a, b)) = e₂.symm (a, c) := by
  change e₂.symm ((e₁ (e₁.symm (a, b))).1, Classical.arbitrary C) = e₂.symm (a, c)
  rw [e₁.apply_symm_apply]
  exact congrArg e₂.symm (Prod.ext rfl (Subsingleton.elim _ c))

private noncomputable def equivOfSubsingletonSnd {α β C B D : Type*}
    [Nonempty C] [Nonempty B] [Subsingleton C] [Subsingleton B]
    (e₁ : α ≃ C × D) (e₂ : β ≃ B × D) : α ≃ β :=
  equivOfSubsingletonFst (e₁.trans (Equiv.prodComm C D)) (e₂.trans (Equiv.prodComm B D))

private lemma equivOfSubsingletonSnd_apply {α β C B D : Type*}
    [Nonempty C] [Nonempty B] [Subsingleton C] [Subsingleton B]
    (e₁ : α ≃ C × D) (e₂ : β ≃ B × D) (c : C) (d : D) (b : B) :
    equivOfSubsingletonSnd e₁ e₂ (e₁.symm (c, d)) = e₂.symm (b, d) :=
  equivOfSubsingletonFst_apply (e₁.trans (Equiv.prodComm C D)) (e₂.trans (Equiv.prodComm B D))
    d c b

private lemma subsingleton_right_of_intertwine {V W A B C D : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hcop : AreCoprime G H)
    (eG₁ : V ≃ A × B) (eH₁ : W ≃ C × D)
    (eG₂ : V ≃ A × C) (eH₂ : W ≃ B × D)
    (hG_edge : ∃ u₁ u₂ : V, G.Adj u₁ u₂)
    (hH_edge : ∃ w₁ w₂ : W, H.Adj w₁ w₂)
    (h_inter : ∀ (a₁ : A) (b₁ : B) (c₁ : C) (d₁ : D)
        (a₂ : A) (b₂ : B) (c₂ : C) (d₂ : D),
      (G.Adj (eG₁.symm (a₁, b₁)) (eG₁.symm (a₂, b₂)) ∧
        H.Adj (eH₁.symm (c₁, d₁)) (eH₁.symm (c₂, d₂))) ↔
      (G.Adj (eG₂.symm (a₁, c₁)) (eG₂.symm (a₂, c₂)) ∧
        H.Adj (eH₂.symm (b₁, d₁)) (eH₂.symm (b₂, d₂)))) :
    Subsingleton B := by
  obtain ⟨u₁, u₂, hu_adj⟩ := hG_edge
  obtain ⟨w₁, w₂, hw_adj⟩ := hH_edge
  let a₁s := (eG₁ u₁).1
  let b₁s := (eG₁ u₁).2
  let a₂s := (eG₁ u₂).1
  let b₂s := (eG₁ u₂).2
  let c₀ := (eH₁ w₁).1
  let d₀ := (eH₁ w₁).2
  let c₀' := (eH₁ w₂).1
  let d₀' := (eH₁ w₂).2
  have hu_adj' : G.Adj (eG₁.symm (a₁s, b₁s)) (eG₁.symm (a₂s, b₂s)) := by
    simpa [a₁s, b₁s, a₂s, b₂s] using hu_adj
  have hw_adj' : H.Adj (eH₁.symm (c₀, d₀)) (eH₁.symm (c₀', d₀')) := by
    simpa [c₀, d₀, c₀', d₀'] using hw_adj
  let P : A → A → Prop := fun a₁ a₂ ↦ G.Adj (eG₂.symm (a₁, c₀)) (eG₂.symm (a₂, c₀'))
  let Q : B → B → Prop := fun b₁ b₂ ↦ H.Adj (eH₂.symm (b₁, d₀)) (eH₂.symm (b₂, d₀'))
  let R : D → D → Prop := fun d₁ d₂ ↦ H.Adj (eH₁.symm (c₀, d₁)) (eH₁.symm (c₀', d₂))
  have hG_split : ∀ a₁ a₂ b₁ b₂,
      G.Adj (eG₁.symm (a₁, b₁)) (eG₁.symm (a₂, b₂)) ↔ P a₁ a₂ ∧ Q b₁ b₂ := fun a₁ a₂ b₁ b₂ ↦ by
    have h := h_inter a₁ b₁ c₀ d₀ a₂ b₂ c₀' d₀'
    simpa [hw_adj', P, Q] using h
  have hPa : P a₁s a₂s := ((hG_split a₁s a₂s b₁s b₂s).mp hu_adj').1
  have hQb : Q b₁s b₂s := ((hG_split a₁s a₂s b₁s b₂s).mp hu_adj').2
  have hP_symm : ∀ ⦃a₁ a₂ : A⦄, P a₁ a₂ → P a₂ a₁ := fun a₁ a₂ h ↦ by
    have h1 : G.Adj (eG₁.symm (a₁, b₁s)) (eG₁.symm (a₂, b₂s)) :=
      (hG_split a₁ a₂ b₁s b₂s).mpr ⟨h, hQb⟩
    exact ((hG_split a₂ a₁ b₂s b₁s).mp h1.symm).1
  have hQ_symm : ∀ ⦃b₁ b₂ : B⦄, Q b₁ b₂ → Q b₂ b₁ := fun b₁ b₂ h ↦ by
    have h1 : G.Adj (eG₁.symm (a₁s, b₁)) (eG₁.symm (a₂s, b₂)) :=
      (hG_split a₁s a₂s b₁ b₂).mpr ⟨hPa, h⟩
    exact ((hG_split a₂s a₁s b₂ b₁).mp h1.symm).2
  have hH_split : ∀ b₁ b₂ d₁ d₂,
      H.Adj (eH₂.symm (b₁, d₁)) (eH₂.symm (b₂, d₂)) ↔ Q b₁ b₂ ∧ R d₁ d₂ := fun b₁ b₂ d₁ d₂ ↦ by
    have h := h_inter a₁s b₁ c₀ d₁ a₂s b₂ c₀' d₂
    rw [hG_split a₁s a₂s b₁ b₂] at h
    simpa [hPa, P, R] using h.symm
  have hR_symm : ∀ ⦃d₁ d₂ : D⦄, R d₁ d₂ → R d₂ d₁ := fun d₁ d₂ h ↦ by
    have h1 : H.Adj (eH₂.symm (b₁s, d₁)) (eH₂.symm (b₂s, d₂)) :=
      (hH_split b₁s b₂s d₁ d₂).mpr ⟨hQb, h⟩
    exact ((hH_split b₂s b₁s d₂ d₁).mp h1.symm).2
  let SA : SymmGraph A := SymmGraph.mkOfAdj P hP_symm
  let SB : SymmGraph B := SymmGraph.mkOfAdj Q hQ_symm
  let SD : SymmGraph D := SymmGraph.mkOfAdj R hR_symm
  let isoG : ofSimpleGraph G ≃sg SA.tensorProd SB :=
    { toEquiv := eG₁
      map_rel_iff' := fun {x y} ↦ by
        change (SA.tensorProd SB).Adj (eG₁ x) (eG₁ y) ↔ G.Adj x y
        rw [SymmGraph.tensorProd_adj]
        have h := hG_split (eG₁ x).1 (eG₁ y).1 (eG₁ x).2 (eG₁ y).2
        simp only [Prod.mk.eta, eG₁.symm_apply_apply] at h
        exact h.symm }
  let isoH : ofSimpleGraph H ≃sg SD.tensorProd SB :=
    { toEquiv := eH₂.trans (Equiv.prodComm B D)
      map_rel_iff' := fun {x y} ↦ by
        change (SD.tensorProd SB).Adj ((eH₂ x).2, (eH₂ x).1) ((eH₂ y).2, (eH₂ y).1) ↔ H.Adj x y
        rw [SymmGraph.tensorProd_adj, and_comm]
        have h := hH_split (eH₂ x).1 (eH₂ y).1 (eH₂ x).2 (eH₂ y).2
        simp only [Prod.mk.eta, eH₂.symm_apply_apply] at h
        exact h.symm }
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  exact not_areCoprime_of_factor isoG isoH hcop

private lemma factor_iso_of_intertwine_subsingleton {V W A B C D : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W}
    [Nonempty B] [Nonempty C] [Subsingleton B] [Subsingleton C]
    (eG₁ : V ≃ A × B) (eH₁ : W ≃ C × D)
    (eG₂ : V ≃ A × C) (eH₂ : W ≃ B × D)
    (σ : G.tensorProd H ≃g G.tensorProd H)
    (hσ : ∀ (a : A) (b : B) (c : C) (d : D),
      σ (eG₁.symm (a, b), eH₁.symm (c, d)) = (eG₂.symm (a, c), eH₂.symm (b, d)))
    (hG_edge : ∃ u₁ u₂ : V, G.Adj u₁ u₂)
    (hH_edge : ∃ w₁ w₂ : W, H.Adj w₁ w₂) :
    ∃ (φ : G ≃g G) (ψ : H ≃g H), σ = Iso.tensorProdCongr φ ψ := by
  let eV : Equiv.Perm V := equivOfSubsingletonFst eG₁ eG₂
  let eW : Equiv.Perm W := equivOfSubsingletonSnd eH₁ eH₂
  have hσ_eq : ∀ v w, σ (v, w) = (eV v, eW w) := fun v w ↦ by
    have hv : v = eG₁.symm ((eG₁ v).1, (eG₁ v).2) := by rw [Prod.mk.eta, eG₁.symm_apply_apply]
    have hw : w = eH₁.symm ((eH₁ w).1, (eH₁ w).2) := by rw [Prod.mk.eta, eH₁.symm_apply_apply]
    have he1 : eV (eG₁.symm ((eG₁ v).1, (eG₁ v).2)) = eG₂.symm ((eG₁ v).1, (eH₁ w).1) :=
      equivOfSubsingletonFst_apply eG₁ eG₂ _ _ _
    have he2 : eW (eH₁.symm ((eH₁ w).1, (eH₁ w).2)) = eH₂.symm ((eG₁ v).2, (eH₁ w).2) :=
      equivOfSubsingletonSnd_apply eH₁ eH₂ _ _ _
    conv_lhs => rw [hv, hw, hσ]
    conv_rhs => rw [hv, hw, he1, he2]
  obtain ⟨u₁, u₂, hu_adj⟩ := hG_edge
  obtain ⟨w₁, w₂, hw_adj⟩ := hH_edge
  have hprod_edge : (G.tensorProd H).Adj (σ (u₁, w₁)) (σ (u₂, w₂)) :=
    σ.map_rel_iff.mpr (tensorProd_adj.mpr ⟨hu_adj, hw_adj⟩)
  rw [hσ_eq u₁ w₁, hσ_eq u₂ w₂, tensorProd_adj] at hprod_edge
  obtain ⟨hG_img, hH_img⟩ := hprod_edge
  let φ : G ≃g G :=
    { toEquiv := eV
      map_rel_iff' := fun {x y} ↦ by
        have h1 := σ.map_rel_iff (a := (x, w₁)) (b := (y, w₂))
        rw [hσ_eq x w₁, hσ_eq y w₂, tensorProd_adj, tensorProd_adj] at h1
        exact ⟨fun h ↦ (h1.mp ⟨h, hH_img⟩).1, fun h ↦ (h1.mpr ⟨h, hw_adj⟩).1⟩ }
  let ψ : H ≃g H :=
    { toEquiv := eW
      map_rel_iff' := fun {x y} ↦ by
        have h1 := σ.map_rel_iff (a := (u₁, x)) (b := (u₂, y))
        rw [hσ_eq u₁ x, hσ_eq u₂ y, tensorProd_adj, tensorProd_adj] at h1
        exact ⟨fun h ↦ (h1.mp ⟨hG_img, h⟩).2, fun h ↦ (h1.mpr ⟨hu_adj, h⟩).2⟩ }
  exact ⟨φ, ψ, RelIso.ext fun ⟨v, w⟩ ↦ hσ_eq v w⟩

/-- **Hammack–Imrich–Klavžar direct-product stability (factor form)**: if finite graphs `G` and
`H` are coprime, connected, twin-free, and non-bipartite, then `(G, H)` is pair-stable. -/
theorem isPairStable_of_factors_not_isBipartite {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hcop : AreCoprime G H) (hGc : G.Connected)
    (hHc : H.Connected) (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGnb : ¬ G.IsBipartite) (hHnb : ¬ H.IsBipartite) : G.IsPairStable H := by
  have : Nontrivial V := nontrivial_of_not_isBipartite hGnb
  have : Nontrivial W := nontrivial_of_not_isBipartite hHnb
  have hGne : ∀ v : V, (G.neighborSet v).Nonempty := hGc.neighborSet_nonempty
  have hHne : ∀ w : W, (H.neighborSet w).Nonempty := hHc.neighborSet_nonempty
  have hG_edge := exists_adj_of_connected_not_isBipartite hGc hGnb
  have hH_edge := exists_adj_of_connected_not_isBipartite hHc hHnb
  have hSG : G.cartesianSkeleton.Connected :=
    cartesianSkeleton_connected_of_not_isBipartite hGc hGnb
  have hSH : H.cartesianSkeleton.Connected :=
    cartesianSkeleton_connected_of_not_isBipartite hHc hHnb
  rw [isPairStable_iff]
  intro σ
  let φSkel : G.cartesianSkeleton □ H.cartesianSkeleton ≃g
      G.cartesianSkeleton □ H.cartesianSkeleton :=
    { toEquiv := σ.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        rw [← cartesianSkeleton_tensorProd hGtf hHtf hGne hHne]
        exact (Iso.cartesianSkeletonCongr σ).map_rel_iff }
  obtain ⟨A, B, C, D, GA, GB, GC, GD, eG₁, eH₁, eG₂, eH₂, hGA, hGB, hGC, hGD, hφ⟩ :=
    boxProduct_common_refinement hSG hSH φSkel
  have _ : Nonempty A := hGA.nonempty
  have _ : Nonempty B := hGB.nonempty
  have _ : Nonempty C := hGC.nonempty
  have _ : Nonempty D := hGD.nonempty
  have hφ' : ∀ (a : A) (b : B) (c : C) (d : D),
      σ (eG₁.symm (a, b), eH₁.symm (c, d)) = (eG₂.symm (a, c), eH₂.symm (b, d)) := hφ
  have h_inter : ∀ (a₁ : A) (b₁ : B) (c₁ : C) (d₁ : D)
      (a₂ : A) (b₂ : B) (c₂ : C) (d₂ : D),
      (G.Adj (eG₁.symm (a₁, b₁)) (eG₁.symm (a₂, b₂)) ∧
        H.Adj (eH₁.symm (c₁, d₁)) (eH₁.symm (c₂, d₂))) ↔
      (G.Adj (eG₂.symm (a₁, c₁)) (eG₂.symm (a₂, c₂)) ∧
        H.Adj (eH₂.symm (b₁, d₁)) (eH₂.symm (b₂, d₂))) := fun a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ ↦ by
    have h := (σ.map_rel_iff (a := (eG₁.symm (a₁, b₁), eH₁.symm (c₁, d₁)))
      (b := (eG₁.symm (a₂, b₂), eH₁.symm (c₂, d₂)))).symm
    rw [hφ' a₁ b₁ c₁ d₁, hφ' a₂ b₂ c₂ d₂, tensorProd_adj, tensorProd_adj] at h
    exact h
  have _ : Subsingleton B := subsingleton_right_of_intertwine hcop
    eG₁.toEquiv eH₁.toEquiv eG₂.toEquiv eH₂.toEquiv hG_edge hH_edge h_inter
  have _ : Subsingleton C := subsingleton_right_of_intertwine hcop
    eG₂.toEquiv eH₂.toEquiv eG₁.toEquiv eH₁.toEquiv hG_edge hH_edge
    (fun a₁ c₁ b₁ d₁ a₂ c₂ b₂ d₂ ↦ (h_inter a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂).symm)
  exact factor_iso_of_intertwine_subsingleton eG₁.toEquiv eH₁.toEquiv eG₂.toEquiv eH₂.toEquiv
    σ hφ' hG_edge hH_edge

/-- **Hammack–Imrich–Klavžar direct-product stability**: if finite graphs `G` and `H` are coprime
and `G.tensorProd H` is connected, non-bipartite, and twin-free, then `(G, H)` is pair-stable. -/
theorem isPairStable_of_connected_not_isBipartite_isTwinFree {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hcop : AreCoprime G H)
    (hconn : (G.tensorProd H).Connected) (hnb : ¬ (G.tensorProd H).IsBipartite)
    (htf : (G.tensorProd H).IsTwinFree) : G.IsPairStable H := by
  obtain ⟨hGc, hHc⟩ := connected_of_tensorProd_connected hconn
  have : Nonempty V := hGc.nonempty
  have : Nonempty W := hHc.nonempty
  obtain ⟨hGnb, hHnb⟩ := (tensorProd_not_isBipartite_iff G H).mp hnb
  exact isPairStable_of_factors_not_isBipartite hcop hGc hHc
    (isTwinFree_left_of_tensorProd_isTwinFree htf)
    (isTwinFree_right_of_tensorProd_isTwinFree htf) hGnb hHnb

end NonBipartitePairStability

/-! ### 3. Coprime-Valency Bipartite Automorphism Decomposition -/

section BipartiteDecomp

private lemma bool_eq_not_of_ne {a b c : Bool} (ha : a = b) (hne : a ≠ c) : c = !b := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bool_eq_of_ne_not {a b c : Bool} (hne : a ≠ b) (hnc : a ≠ c) : c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma cartesianSkeleton_adj_same_color {W : Type*} {H : SimpleGraph W}
    (c : H.Coloring Bool) {w₁ w₂ : W} (hadj : H.cartesianSkeleton.Adj w₁ w₂) :
    c w₁ = c w₂ := by
  obtain ⟨_, ⟨z, hz⟩, _⟩ := (cartesianSkeleton_adj H w₁ w₂).mp hadj
  rw [mem_commonNeighbors] at hz
  have h1 : c w₁ ≠ c z := c.valid hz.1
  have h2 : c w₂ ≠ c z := c.valid hz.2
  cases hcw1 : c w₁ <;> cases hcw2 : c w₂ <;> cases hcz : c z <;> simp_all

private lemma prod_skel_color_partition {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hGc : G.Connected) (hHc : H.Connected)
    (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGnb : ¬ G.IsBipartite)
    (hGne : ∀ v : V, (G.neighborSet v).Nonempty)
    (hHne : ∀ w : W, (H.neighborSet w).Nonempty)
    (c : H.Coloring Bool) (σ : G.tensorProd H ≃g G.tensorProd H) :
    ∃ b₀ : Bool,
      (∀ v w, c w = true → c (σ (v, w)).2 = b₀) ∧
      (∀ v w, c w = false → c (σ (v, w)).2 = !b₀) ∧
      (∀ v w, c w = b₀ → c (σ.symm (v, w)).2 = true) ∧
      (∀ v w, c w = !b₀ → c (σ.symm (v, w)).2 = false) := by
  obtain ⟨w_ex⟩ := hHc.nonempty
  obtain ⟨w_ex', hw_ex⟩ := hHne w_ex
  have : Nontrivial W := ⟨⟨w_ex, w_ex', hw_ex.ne⟩⟩
  have hSG : G.cartesianSkeleton.Connected :=
    cartesianSkeleton_connected_of_not_isBipartite hGc hGnb
  have hSHt : (H.cartesianSkeleton.induce {w : W | c w = true}).Connected :=
    cartesianSkeleton_induce_connected_of_isBipartite hHc c true
  have hSHf : (H.cartesianSkeleton.induce {w : W | c w = false}).Connected :=
    cartesianSkeleton_induce_connected_of_isBipartite hHc c false
  let φSkel : G.cartesianSkeleton □ H.cartesianSkeleton ≃g
      G.cartesianSkeleton □ H.cartesianSkeleton :=
    { toEquiv := σ.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        rw [← cartesianSkeleton_tensorProd hGtf hHtf hGne hHne]
        exact (Iso.cartesianSkeletonCongr σ).map_rel_iff }
  have hwalk_col : ∀ {x y : V × W},
      (G.cartesianSkeleton □ H.cartesianSkeleton).Walk x y → c x.2 = c y.2 := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons a b _ hab _ ih =>
      have hab' : c a.2 = c b.2 := by
        rcases boxProd_adj.mp hab with ⟨_, heq⟩ | ⟨hH, _⟩
        · rw [heq]
        · exact cartesianSkeleton_adj_same_color c hH
      exact hab'.trans ih
  have hreach_same : ∀ (b : Bool) {v₁ v₂ : V} {w₁ w₂ : W},
      c w₁ = b → c w₂ = b →
      (G.cartesianSkeleton □ (H.cartesianSkeleton.induce {w : W | c w = b})).Connected →
      c (σ (v₁, w₁)).2 = c (σ (v₂, w₂)).2 := fun b {v₁ v₂ w₁ w₂} hw₁ hw₂ hconn ↦ by
    obtain ⟨p⟩ := hconn.preconnected (v₁, ⟨w₁, hw₁⟩) (v₂, ⟨w₂, hw₂⟩)
    let emb : G.cartesianSkeleton □ (H.cartesianSkeleton.induce {w : W | c w = b}) →g
        G.cartesianSkeleton □ H.cartesianSkeleton :=
      { toFun := fun (v, w) ↦ (v, w.val)
        map_rel' := by
          rintro ⟨u₁, s₁⟩ ⟨u₂, s₂⟩ hadj
          rw [boxProd_adj] at hadj ⊢
          rcases hadj with ⟨hG, hs⟩ | ⟨hH, hu⟩
          · exact Or.inl ⟨hG, congrArg Subtype.val hs⟩
          · exact Or.inr ⟨hH, hu⟩ }
    obtain ⟨q⟩ := ((p.map emb).map φSkel.toHom).reachable
    exact hwalk_col q
  obtain ⟨v₀⟩ := hGc.nonempty
  obtain ⟨wt⟩ := hSHt.nonempty
  obtain ⟨wf⟩ := hSHf.nonempty
  let b₀ : Bool := c (σ (v₀, wt.val)).2
  let b₁ : Bool := c (σ (v₀, wf.val)).2
  have ht_const : ∀ v w, c w = true → c (σ (v, w)).2 = b₀ := fun v w hw ↦
    hreach_same true hw wt.property (hSG.boxProd hSHt)
  have hf_const : ∀ v w, c w = false → c (σ (v, w)).2 = b₁ := fun v w hw ↦
    hreach_same false hw wf.property (hSG.boxProd hSHf)
  have hbne : b₀ ≠ b₁ := by
    intro heq
    let ws : W := if b₀ then wf.val else wt.val
    have hws : c ws = !b₀ := by
      have hwt : c wt.val = true := wt.property
      have hwf : c wf.val = false := wf.property
      cases hb : b₀ <;> simp [ws, hb, hwt, hwf]
    let p := σ.symm (v₀, ws)
    have hσp : c (σ p).2 = c ws := congrArg (fun x ↦ c x.2) (σ.apply_symm_apply (v₀, ws))
    cases hc2 : c p.2
    · have hp' := hf_const p.1 p.2 hc2
      rw [Prod.mk.eta, hσp, hws, ← heq] at hp'
      cases hb : b₀ <;> simp [hb] at hp'
    · have hp' := ht_const p.1 p.2 hc2
      rw [Prod.mk.eta, hσp, hws] at hp'
      cases hb : b₀ <;> simp [hb] at hp'
  have hb1 : b₁ = !b₀ := by
    cases hb0 : b₀ <;> cases hb1 : b₁
    · exact absurd (hb0.trans hb1.symm) hbne
    · rfl
    · rfl
    · exact absurd (hb0.trans hb1.symm) hbne
  rw [hb1] at hf_const
  refine ⟨b₀, ht_const, hf_const, fun v w hw ↦ ?_, fun v w hw ↦ ?_⟩
  · cases hc2 : c (σ.symm (v, w)).2
    · exfalso
      have hbad := hf_const (σ.symm (v, w)).1 (σ.symm (v, w)).2 hc2
      rw [Prod.mk.eta, σ.apply_symm_apply, hw] at hbad
      exact absurd hbad (by cases b₀ <;> decide)
    · rfl
  · cases hc2 : c (σ.symm (v, w)).2
    · rfl
    · exfalso
      have hbad := ht_const (σ.symm (v, w)).1 (σ.symm (v, w)).2 hc2
      rw [Prod.mk.eta, σ.apply_symm_apply, hw] at hbad
      exact absurd hbad (by cases b₀ <;> decide)

private noncomputable def restrictBoxSkelIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGne : ∀ v : V, (G.neighborSet v).Nonempty)
    (hHne : ∀ w : W, (H.neighborSet w).Nonempty)
    (c : H.Coloring Bool) (b_src b_dst : Bool)
    (σ : G.tensorProd H ≃g G.tensorProd H)
    (hfwd : ∀ v w, c w = b_src → c (σ (v, w)).2 = b_dst)
    (hbwd : ∀ v w, c w = b_dst → c (σ.symm (v, w)).2 = b_src) :
    G.cartesianSkeleton □ (H.cartesianSkeleton.induce {w : W | c w = b_src}) ≃g
      G.cartesianSkeleton □ (H.cartesianSkeleton.induce {w : W | c w = b_dst}) where
  toFun p := ((σ (p.1, p.2.val)).1, ⟨(σ (p.1, p.2.val)).2, hfwd p.1 p.2.val p.2.property⟩)
  invFun q := ((σ.symm (q.1, q.2.val)).1, ⟨(σ.symm
      (q.1, q.2.val)).2, hbwd q.1 q.2.val q.2.property⟩)
  left_inv := fun ⟨u, ⟨w, hw⟩⟩ ↦ by
    dsimp only
    have h1 : σ.symm ((σ (u, w)).1, (σ (u, w)).2) = (u, w) := by
      rw [Prod.mk.eta, σ.symm_apply_apply]
    apply Prod.ext
    · dsimp only
      exact congrArg Prod.fst h1
    · apply Subtype.ext
      dsimp only
      exact congrArg Prod.snd h1
  right_inv := fun ⟨u, ⟨w, hw⟩⟩ ↦ by
    dsimp only
    have h1 : σ ((σ.symm (u, w)).1, (σ.symm (u, w)).2) = (u, w) := by
      rw [Prod.mk.eta, σ.apply_symm_apply]
    apply Prod.ext
    · dsimp only
      exact congrArg Prod.fst h1
    · apply Subtype.ext
      dsimp only
      exact congrArg Prod.snd h1
  map_rel_iff' := by
    rintro ⟨u₁, ⟨w₁, hw₁⟩⟩ ⟨u₂, ⟨w₂, hw₂⟩⟩
    have hleft : (G.cartesianSkeleton □
        (H.cartesianSkeleton.induce {w : W | c w = b_src})).Adj (u₁, ⟨w₁, hw₁⟩) (u₂, ⟨w₂, hw₂⟩) ↔
        (G.cartesianSkeleton □ H.cartesianSkeleton).Adj (u₁, w₁) (u₂, w₂) := by
      simp [boxProd_adj]
    have hright : (G.cartesianSkeleton □
        (H.cartesianSkeleton.induce {w : W | c w = b_dst})).Adj
          ((σ (u₁, w₁)).1, ⟨(σ (u₁, w₁)).2, hfwd u₁ w₁ hw₁⟩)
          ((σ (u₂, w₂)).1, ⟨(σ (u₂, w₂)).2, hfwd u₂ w₂ hw₂⟩) ↔
        (G.cartesianSkeleton □ H.cartesianSkeleton).Adj (σ (u₁, w₁)) (σ (u₂, w₂)) := by
      simp [boxProd_adj]
    dsimp only [Equiv.coe_fn_mk]
    rw [hleft, hright, ← cartesianSkeleton_tensorProd hGtf hHtf hGne hHne]
    exact (Iso.cartesianSkeletonCongr σ).map_rel_iff

private lemma restrictBoxSkelIso_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGne : ∀ v : V, (G.neighborSet v).Nonempty)
    (hHne : ∀ w : W, (H.neighborSet w).Nonempty)
    (c : H.Coloring Bool) (b_src b_dst : Bool)
    (σ : G.tensorProd H ≃g G.tensorProd H)
    (hfwd : ∀ v w, c w = b_src → c (σ (v, w)).2 = b_dst)
    (hbwd : ∀ v w, c w = b_dst → c (σ.symm (v, w)).2 = b_src)
    (u : V) (w : {w : W | c w = b_src}) :
    ((restrictBoxSkelIso hGtf hHtf hGne hHne c b_src b_dst σ hfwd hbwd (u, w)).1,
      (restrictBoxSkelIso hGtf hHtf hGne hHne c b_src b_dst σ hfwd hbwd (u, w)).2.val) =
      σ (u, w.val) := rfl

private lemma symm_fst_snd_coe {W B D : Type*} {s : Set W} (e : s ≃ B × D) {w : W} (hw : w ∈ s) :
    (e.symm ((e ⟨w, hw⟩).1, (e ⟨w, hw⟩).2)).val = w := by
  rw [Prod.mk.eta, e.symm_apply_apply]

private lemma ncard_dvd_degree_of_prod_equiv {V X Y : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hk : G.IsRegularOfDegree k) (v : V)
    {p : V → Prop} (e : {w : V | p w} ≃ X × Y) (hp : ∀ w ∈ G.neighborSet v, p w)
    (P : X → Prop) (Q : Y → Prop)
    (hadj : ∀ x y, G.Adj v (e.symm (x, y)).val ↔ P x ∧ Q y) :
    {y : Y | Q y}.ncard ∣ k := by
  classical
  let S : Set (X × Y) := {x : X | P x} ×ˢ {y : Y | Q y}
  let eqv : G.neighborSet v ≃ S :=
    { toFun := fun z ↦ ⟨e ⟨z.val, hp z.val z.property⟩, by
        have hz : G.Adj v (e.symm (e ⟨z.val, hp z.val z.property⟩)).val := by
          rw [e.symm_apply_apply]; exact z.property
        rw [← Prod.mk.eta (p := e ⟨z.val, hp z.val z.property⟩)] at hz
        exact (hadj _ _).mp hz⟩
      invFun := fun s ↦ ⟨(e.symm s.val).val, by
        change G.Adj v (e.symm (s.val.1, s.val.2)).val; exact (hadj _ _).mpr s.property⟩
      left_inv := fun z ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val (e.symm_apply_apply ⟨z.val, hp z.val z.property⟩)
      right_inv := fun s ↦ Subtype.ext (by simp) }
  have hcard : k = {x : X | P x}.ncard * {y : Y | Q y}.ncard := by
    calc k = G.degree v := (hk v).symm
      _ = (G.neighborSet v).ncard := (G.ncard_neighborSet v).symm
      _ = S.ncard := Set.ncard_congr' eqv
      _ = {x : X | P x}.ncard * {y : Y | Q y}.ncard := Set.ncard_prod
  exact ⟨{x : X | P x}.ncard, by rw [hcard, mul_comm]⟩

private lemma unique_b_step_of_coprime_refinement {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hk_pos : 0 < k) (hl_pos : 0 < l)
    (c : H.Coloring Bool) (b_src b_dst : Bool)
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ : Type*}
    [Nonempty A₀] [Nonempty C₀]
    (eG₀₁ : V ≃ A₀ × B₀) (eH₀₁ : {w : W | c w = b_src} ≃ C₀ × D₀)
    (eG₀₂ : V ≃ A₀ × C₀) (eH₀₂ : {w : W | c w = b_dst} ≃ B₀ × D₀)
    (eG₁₁ : V ≃ A₁ × B₁) (eH₁₁ : {w : W | c w = !b_src} ≃ C₁ × D₁)
    (eG₁₂ : V ≃ A₁ × C₁) (eH₁₂ : {w : W | c w = !b_dst} ≃ B₁ × D₁)
    (σ : G.tensorProd H ≃g G.tensorProd H)
    (hσ₀ : ∀ (a : A₀) (b : B₀) (c' : C₀) (d : D₀),
      σ (eG₀₁.symm (a, b), (eH₀₁.symm (c', d)).val) =
        (eG₀₂.symm (a, c'), (eH₀₂.symm (b, d)).val))
    (hσ₁ : ∀ (a : A₁) (b : B₁) (c' : C₁) (d : D₁),
      σ (eG₁₁.symm (a, b), (eH₁₁.symm (c', d)).val) =
        (eG₁₂.symm (a, c'), (eH₁₂.symm (b, d)).val)) :
    ∃ β : B₀ → B₁, ∀ (b₁ : B₀) (d₁ : D₀) (b₂ : B₁) (d₂ : D₁),
      H.Adj (eH₀₂.symm (b₁, d₁)).val (eH₁₂.symm (b₂, d₂)).val → b₂ = β b₁ := by
  classical
  let a₁ : A₀ := Classical.arbitrary A₀
  let c₁ : C₀ := Classical.arbitrary C₀
  have hex_u : ∀ b₁ : B₀, ∃ u₂ : V, G.Adj (eG₀₁.symm (a₁, b₁)) u₂ := fun b₁ ↦
    exists_adj_of_degree_pos hGk hk_pos (eG₀₁.symm (a₁, b₁))
  let β : B₀ → B₁ := fun b₁ ↦ (eG₁₁ (hex_u b₁).choose).2
  refine ⟨β, fun b₁ d₁ b₂ d₂ hadj ↦ ?_⟩
  let u₁ : V := eG₀₁.symm (a₁, b₁)
  let u₂s : V := (hex_u b₁).choose
  have hus : G.Adj u₁ u₂s := (hex_u b₁).choose_spec
  let a₂s : A₁ := (eG₁₁ u₂s).1
  let b₂s : B₁ := β b₁
  have hu₂_eq : eG₁₁.symm (a₂s, b₂s) = u₂s := by
    change eG₁₁.symm ((eG₁₁ u₂s).1, (eG₁₁ u₂s).2) = u₂s
    rw [Prod.mk.eta, eG₁₁.symm_apply_apply]
  let w₁ : W := (eH₀₁.symm (c₁, d₁)).val
  obtain ⟨w₂s, hws⟩ := exists_adj_of_degree_pos hHl hl_pos w₁
  have hw₂_col : c w₂s = !b_src := bool_eq_not_of_ne (eH₀₁.symm (c₁, d₁)).property (c.valid hws)
  let c₂s : C₁ := (eH₁₁ ⟨w₂s, hw₂_col⟩).1
  let d₂s : D₁ := (eH₁₁ ⟨w₂s, hw₂_col⟩).2
  have hw₂_eq : (eH₁₁.symm (c₂s, d₂s)).val = w₂s := symm_fst_snd_coe eH₁₁ hw₂_col
  let w' : W := (eH₀₂.symm (b₁, d₁)).val
  let P : A₁ → Prop := fun a₂ ↦ G.Adj (eG₀₂.symm (a₁, c₁)) (eG₁₂.symm (a₂, c₂s))
  let Q : B₁ → Prop := fun b ↦ H.Adj w' (eH₁₂.symm (b, d₂s)).val
  let R : D₁ → Prop := fun d ↦ H.Adj w₁ (eH₁₁.symm (c₂s, d)).val
  have hstar : P a₂s ∧ Q b₂s := by
    have h := σ.map_rel_iff.mpr (show (G.tensorProd H).Adj (u₁, w₁) (u₂s, w₂s) from ⟨hus, hws⟩)
    rw [← hu₂_eq, ← hw₂_eq] at h
    dsimp only [u₁, w₁] at h
    rw [hσ₀ a₁ b₁ c₁ d₁, hσ₁ a₂s b₂s c₂s d₂s, tensorProd_adj] at h
    exact h
  have hG_prod : ∀ a₂ b, G.Adj u₁ (eG₁₁.symm (a₂, b)) ↔ P a₂ ∧ Q b := fun a₂ b ↦ by
    have h := (σ.map_rel_iff (a := (u₁, w₁))
      (b := (eG₁₁.symm (a₂, b), (eH₁₁.symm (c₂s, d₂s)).val))).symm
    dsimp only [u₁, w₁] at h
    rw [hσ₀ a₁ b₁ c₁ d₁, hσ₁ a₂ b c₂s d₂s, tensorProd_adj, tensorProd_adj,
      hw₂_eq, and_iff_left hws] at h
    exact h
  have hH_prod : ∀ b d, H.Adj w' (eH₁₂.symm (b, d)).val ↔ Q b ∧ R d := fun b d ↦ by
    have h := (σ.map_rel_iff (a := (u₁, w₁))
      (b := (eG₁₁.symm (a₂s, b), (eH₁₁.symm (c₂s, d)).val))).symm
    dsimp only [u₁, w₁] at h
    rw [hσ₀ a₁ b₁ c₁ d₁, hσ₁ a₂s b c₂s d, tensorProd_adj, tensorProd_adj,
      and_iff_right hstar.1, hG_prod a₂s b, and_iff_right hstar.1] at h
    exact h.symm
  have hdvd_k : {b : B₁ | Q b}.ncard ∣ k :=
    ncard_dvd_degree_of_prod_equiv hGk u₁ ((Equiv.Set.univ V).trans eG₁₁) (fun _ _ ↦ trivial)
      P Q hG_prod
  have hw'_col : ∀ y ∈ H.neighborSet w', c y = !b_dst := fun y hy ↦
    bool_eq_not_of_ne (eH₀₂.symm (b₁, d₁)).property (c.valid hy)
  have hdvd_l : {b : B₁ | Q b}.ncard ∣ l := by
    have hcard := ncard_dvd_degree_of_prod_equiv hHl w' (eH₁₂.trans (Equiv.prodComm B₁ D₁))
      hw'_col R Q (fun d b ↦ (hH_prod b d).trans and_comm)
    exact hcard
  have hQ_one : {b : B₁ | Q b}.ncard = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_k hdvd_l)
  obtain ⟨b_uniq, huniq⟩ := Set.ncard_eq_one.mp hQ_one
  have h1 : b₂ ∈ ({b_uniq} : Set B₁) := huniq ▸ ((hH_prod b₂ d₂).mp hadj).1
  have h2 : b₂s ∈ ({b_uniq} : Set B₁) := huniq ▸ hstar.2
  exact h1.trans h2.symm

private def equivColorNotNot {W : Type*} (c : W → Bool) (b : Bool) {α : Type*}
    (e : {w : W | c w = b} ≃ α) : {w : W | c w = !(!b)} ≃ α where
  toFun x := e ⟨x.val, x.property.trans (Bool.not_not b)⟩
  invFun p := ⟨(e.symm p).val, (e.symm p).property.trans (Bool.not_not b).symm⟩
  left_inv x := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x.val, x.property.trans (Bool.not_not b)⟩)
  right_inv p := by simp

private lemma exists_adj_b_pair_of_color {W B₀ D₀ B₁ D₁ : Type*} {H : SimpleGraph W}
    [H.LocallyFinite] {l : ℕ} (hHl : H.IsRegularOfDegree l) (hl_pos : 0 < l)
    (c : H.Coloring Bool) (b₀ : Bool) [Nonempty D₀]
    (e₀ : {w : W | c w = b₀} ≃ B₀ × D₀) (e₁ : {w : W | c w = !b₀} ≃ B₁ × D₁)
    (b₁ : B₀) :
    ∃ (d₁ : D₀) (b₂ : B₁) (d₂ : D₁), H.Adj (e₀.symm (b₁, d₁)).val (e₁.symm (b₂, d₂)).val := by
  let d₁ : D₀ := Classical.arbitrary D₀
  obtain ⟨w₂, hadj⟩ := exists_adj_of_degree_pos hHl hl_pos (e₀.symm (b₁, d₁)).val
  have hw₂c : c w₂ = !b₀ := bool_eq_not_of_ne (e₀.symm (b₁, d₁)).property (c.valid hadj)
  exact ⟨d₁, (e₁ ⟨w₂, hw₂c⟩).1, (e₁ ⟨w₂, hw₂c⟩).2, (symm_fst_snd_coe e₁ hw₂c).symm ▸ hadj⟩

private lemma subsingleton_b_factors_of_coprime_refinement {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHc : H.Connected) (hk_pos : 0 < k) (hl_pos : 0 < l)
    (c : H.Coloring Bool) (b_src b_dst : Bool)
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ : Type*}
    [Nonempty A₀] [Nonempty C₀] [Nonempty D₀] [Nonempty A₁] [Nonempty C₁] [Nonempty D₁]
    (eG₀₁ : V ≃ A₀ × B₀) (eH₀₁ : {w : W | c w = b_src} ≃ C₀ × D₀)
    (eG₀₂ : V ≃ A₀ × C₀) (eH₀₂ : {w : W | c w = b_dst} ≃ B₀ × D₀)
    (eG₁₁ : V ≃ A₁ × B₁) (eH₁₁ : {w : W | c w = !b_src} ≃ C₁ × D₁)
    (eG₁₂ : V ≃ A₁ × C₁) (eH₁₂ : {w : W | c w = !b_dst} ≃ B₁ × D₁)
    (σ : G.tensorProd H ≃g G.tensorProd H)
    (hσ₀ : ∀ (a : A₀) (b : B₀) (c' : C₀) (d : D₀),
      σ (eG₀₁.symm (a, b), (eH₀₁.symm (c', d)).val) =
        (eG₀₂.symm (a, c'), (eH₀₂.symm (b, d)).val))
    (hσ₁ : ∀ (a : A₁) (b : B₁) (c' : C₁) (d : D₁),
      σ (eG₁₁.symm (a, b), (eH₁₁.symm (c', d)).val) =
        (eG₁₂.symm (a, c'), (eH₁₂.symm (b, d)).val)) :
    Subsingleton B₀ ∧ Subsingleton B₁ := by
  classical
  obtain ⟨β, hβ⟩ := unique_b_step_of_coprime_refinement hGk hHl hcop hk_pos hl_pos c b_src b_dst
    eG₀₁ eH₀₁ eG₀₂ eH₀₂ eG₁₁ eH₁₁ eG₁₂ eH₁₂ σ hσ₀ hσ₁
  obtain ⟨γ, hγ⟩ := unique_b_step_of_coprime_refinement hGk hHl hcop hk_pos hl_pos c
    (!b_src) (!b_dst) eG₁₁ eH₁₁ eG₁₂ eH₁₂ eG₀₁ (equivColorNotNot c b_src eH₀₁) eG₀₂
    (equivColorNotNot c b_dst eH₀₂) σ hσ₁ hσ₀
  have hleft : Function.LeftInverse γ β := fun b₁ ↦ by
    obtain ⟨d₁, b₂, d₂, hadj⟩ := exists_adj_b_pair_of_color hHl hl_pos c b_dst eH₀₂ eH₁₂ b₁
    rw [← hβ b₁ d₁ b₂ d₂ hadj, ← hγ b₂ d₂ b₁ d₁ hadj.symm]
  have hright : Function.RightInverse γ β := fun b₂ ↦ by
    obtain ⟨d₂, b₁, d₁, hadj⟩ := exists_adj_b_pair_of_color hHl hl_pos c (!b_dst)
      eH₁₂ (equivColorNotNot c b_dst eH₀₂) b₂
    rw [← hγ b₂ d₂ b₁ d₁ hadj, ← hβ b₁ d₁ b₂ d₂ hadj.symm]
  let eB : B₀ ≃ B₁ := ⟨β, γ, hleft, hright⟩
  let projB : W → B₀ := fun w ↦
    if hw : c w = b_dst then (eH₀₂ ⟨w, hw⟩).1
    else γ (eH₁₂ ⟨w, by cases hb : b_dst <;> cases hc : c w <;> simp_all⟩).1
  have hadj_aux : ∀ {w₁ w₂ : W}, c w₁ = b_dst → c w₂ = !b_dst →
      H.Adj w₁ w₂ → projB w₁ = projB w₂ := fun {w₁ w₂} hw₁ hw₂c hadj ↦ by
    have hw₂n : c w₂ ≠ b_dst := hw₁ ▸ c.valid hadj |>.symm
    let b₁ := (eH₀₂ ⟨w₁, hw₁⟩).1
    let d₁ := (eH₀₂ ⟨w₁, hw₁⟩).2
    let b₂ := (eH₁₂ ⟨w₂, hw₂c⟩).1
    let d₂ := (eH₁₂ ⟨w₂, hw₂c⟩).2
    have h1 : (eH₀₂.symm (b₁, d₁)).val = w₁ := symm_fst_snd_coe eH₀₂ hw₁
    have h2 : (eH₁₂.symm (b₂, d₂)).val = w₂ := symm_fst_snd_coe eH₁₂ hw₂c
    have hb2 : b₂ = β b₁ := hβ b₁ d₁ b₂ d₂ (by rw [h1, h2]; exact hadj)
    simp only [projB, hw₁, hw₂n, ↓reduceDIte]
    change b₁ = γ b₂
    rw [hb2, hleft b₁]
  have hadj_eq : ∀ {w₁ w₂ : W}, H.Adj w₁ w₂ → projB w₁ = projB w₂ := fun {w₁ w₂} hadj ↦ by
    have hne : c w₁ ≠ c w₂ := c.valid hadj
    by_cases hw₁ : c w₁ = b_dst
    · exact hadj_aux hw₁ (bool_eq_not_of_ne hw₁ hne) hadj
    · have hw₂ : c w₂ = b_dst := (bool_eq_of_ne_not hne hw₁).symm
      have hw₁c : c w₁ = !b_dst := bool_eq_not_of_ne hw₂ hne.symm
      exact (hadj_aux hw₂ hw₁c hadj.symm).symm
  have hconst : ∀ {w₁ w₂ : W}, H.Reachable w₁ w₂ → projB w₁ = projB w₂ := by
    intro w₁ w₂ ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq hadj).trans ih
  have hsubB₀ : Subsingleton B₀ := ⟨fun b₁ b₂ ↦ by
    let d₀ : D₀ := Classical.arbitrary D₀
    let w₁ := eH₀₂.symm (b₁, d₀)
    let w₂ := eH₀₂.symm (b₂, d₀)
    have hw₁ : c w₁.val = b_dst := w₁.property
    have hw₂ : c w₂.val = b_dst := w₂.property
    have hp := hconst (hHc.preconnected w₁.val w₂.val)
    simp only [projB, dite_eq_left hw₁, dite_eq_left hw₂, Subtype.coe_eta] at hp
    dsimp only [w₁, w₂] at hp
    rw [eH₀₂.apply_symm_apply, eH₀₂.apply_symm_apply] at hp
    exact hp⟩
  exact ⟨hsubB₀, Equiv.subsingleton eB.symm⟩

private def sumColorEquiv {W : Type*} (c : W → Bool) (b₀ : Bool)
    (et : {w : W | c w = true} ≃ {w' : W | c w' = b₀})
    (ef : {w : W | c w = false} ≃ {w' : W | c w' = !b₀}) : Equiv.Perm W where
  toFun w := if hw : c w = true then (et ⟨w, hw⟩).val else (ef ⟨w, Bool.eq_false_iff.mpr hw⟩).val
  invFun w' := if hw' : c w' = b₀ then (et.symm ⟨w', hw'⟩).val
    else (ef.symm ⟨w', by cases hb : b₀ <;> cases hc : c w' <;> simp_all⟩).val
  left_inv w := by
    cases hcw : c w
    · have hmem : c (ef ⟨w, hcw⟩).val = !b₀ := (ef ⟨w, hcw⟩).property
      have hne : c (ef ⟨w, hcw⟩).val ≠ b₀ := by rw [hmem]; cases b₀ <;> decide
      simp only [hcw, Bool.false_eq_true, ↓reduceDIte, hne, Subtype.coe_eta, ef.symm_apply_apply]
    · have hmem : c (et ⟨w, hcw⟩).val = b₀ := (et ⟨w, hcw⟩).property
      simp only [hcw, ↓reduceDIte, hmem, Subtype.coe_eta, et.symm_apply_apply]
  right_inv w' := by
    by_cases hw' : c w' = b₀
    · have hmem : c (et.symm ⟨w', hw'⟩).val = true := (et.symm ⟨w', hw'⟩).property
      simp only [hw', ↓reduceDIte, hmem, Subtype.coe_eta, et.apply_symm_apply]
    · have hw'c : c w' = !b₀ := by cases hb : b₀ <;> cases hc : c w' <;> simp_all
      have hmem : c (ef.symm ⟨w', hw'c⟩).val = false := (ef.symm ⟨w', hw'c⟩).property
      simp only [hw', ↓reduceDIte, hmem, Bool.false_eq_true, Subtype.coe_eta, ef.apply_symm_apply]

private lemma decomp_of_subsingleton_factors {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG_edge : ∃ u₁ u₂ : V, G.Adj u₁ u₂) (c : H.Coloring Bool) (b₀ : Bool)
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ : Type*}
    [Nonempty B₀] [Nonempty C₀] [Nonempty B₁] [Nonempty C₁]
    [Subsingleton B₀] [Subsingleton C₀] [Subsingleton B₁] [Subsingleton C₁]
    (eG₀₁ : V ≃ A₀ × B₀) (eH₀₁ : {w : W | c w = true} ≃ C₀ × D₀)
    (eG₀₂ : V ≃ A₀ × C₀) (eH₀₂ : {w : W | c w = b₀} ≃ B₀ × D₀)
    (eG₁₁ : V ≃ A₁ × B₁) (eH₁₁ : {w : W | c w = false} ≃ C₁ × D₁)
    (eG₁₂ : V ≃ A₁ × C₁) (eH₁₂ : {w : W | c w = !b₀} ≃ B₁ × D₁)
    (σ : G.tensorProd H ≃g G.tensorProd H)
    (hσ₀ : ∀ (a : A₀) (b : B₀) (c' : C₀) (d : D₀),
      σ (eG₀₁.symm (a, b), (eH₀₁.symm (c', d)).val) =
        (eG₀₂.symm (a, c'), (eH₀₂.symm (b, d)).val))
    (hσ₁ : ∀ (a : A₁) (b : B₁) (c' : C₁) (d : D₁),
      σ (eG₁₁.symm (a, b), (eH₁₁.symm (c', d)).val) =
        (eG₁₂.symm (a, c'), (eH₁₂.symm (b, d)).val)) :
    ∃ (α : W → Equiv.Perm V) (ψ : H ≃g H),
      G.IsSigmaAut H α ∧ ∀ v w, σ (v, w) = (α w v, ψ w) := by
  let α₀ : Equiv.Perm V := equivOfSubsingletonFst eG₀₁ eG₀₂
  let α₁ : Equiv.Perm V := equivOfSubsingletonFst eG₁₁ eG₁₂
  let α : W → Equiv.Perm V := fun w ↦ if c w then α₀ else α₁
  let et : {w : W | c w = true} ≃ {w' : W | c w' = b₀} := equivOfSubsingletonSnd eH₀₁ eH₀₂
  let ef : {w : W | c w = false} ≃ {w' : W | c w' = !b₀} := equivOfSubsingletonSnd eH₁₁ eH₁₂
  let eW : Equiv.Perm W := sumColorEquiv c b₀ et ef
  have hσ_eq : ∀ v w, σ (v, w) = (α w v, eW w) := fun v w ↦ by
    cases hcw : c w
    · have hv : v = eG₁₁.symm ((eG₁₁ v).1, (eG₁₁ v).2) := by
        rw [Prod.mk.eta, eG₁₁.symm_apply_apply]
      have hw : w = (eH₁₁.symm ((eH₁₁ ⟨w, hcw⟩).1, (eH₁₁ ⟨w, hcw⟩).2)).val := by
        rw [Prod.mk.eta, eH₁₁.symm_apply_apply]
      have hαv : α w v = eG₁₂.symm ((eG₁₁ v).1, (eH₁₁ ⟨w, hcw⟩).1) := by
        have h := equivOfSubsingletonFst_apply eG₁₁ eG₁₂ (eG₁₁ v).1 (eG₁₁ v).2 (eH₁₁ ⟨w, hcw⟩).1
        rw [← hv] at h
        simpa [α, α₁, hcw] using h
      have hψw : eW w = (eH₁₂.symm ((eG₁₁ v).2, (eH₁₁ ⟨w, hcw⟩).2)).val := by
        change (if hw' : c w = true then (et ⟨w, hw'⟩).val
          else (ef ⟨w, Bool.eq_false_iff.mpr hw'⟩).val) = _
        rw [dite_eq_right (by rw [hcw]; decide)]
        have h := equivOfSubsingletonSnd_apply eH₁₁ eH₁₂
          (eH₁₁ ⟨w, hcw⟩).1 (eH₁₁ ⟨w, hcw⟩).2 (eG₁₁ v).2
        rw [Prod.mk.eta, eH₁₁.symm_apply_apply] at h
        exact congrArg Subtype.val h
      conv_lhs => rw [hv, hw, hσ₁]
      rw [hαv, hψw]
    · have hv : v = eG₀₁.symm ((eG₀₁ v).1, (eG₀₁ v).2) := by
        rw [Prod.mk.eta, eG₀₁.symm_apply_apply]
      have hw : w = (eH₀₁.symm ((eH₀₁ ⟨w, hcw⟩).1, (eH₀₁ ⟨w, hcw⟩).2)).val := by
        rw [Prod.mk.eta, eH₀₁.symm_apply_apply]
      have hαv : α w v = eG₀₂.symm ((eG₀₁ v).1, (eH₀₁ ⟨w, hcw⟩).1) := by
        have h := equivOfSubsingletonFst_apply eG₀₁ eG₀₂ (eG₀₁ v).1 (eG₀₁ v).2 (eH₀₁ ⟨w, hcw⟩).1
        rw [← hv] at h
        simpa [α, α₀, hcw] using h
      have hψw : eW w = (eH₀₂.symm ((eG₀₁ v).2, (eH₀₁ ⟨w, hcw⟩).2)).val := by
        change (if hw' : c w = true then (et ⟨w, hw'⟩).val
          else (ef ⟨w, Bool.eq_false_iff.mpr hw'⟩).val) = _
        rw [dite_eq_left hcw]
        have h := equivOfSubsingletonSnd_apply eH₀₁ eH₀₂
          (eH₀₁ ⟨w, hcw⟩).1 (eH₀₁ ⟨w, hcw⟩).2 (eG₀₁ v).2
        rw [Prod.mk.eta, eH₀₁.symm_apply_apply] at h
        exact congrArg Subtype.val h
      conv_lhs => rw [hv, hw, hσ₀]
      rw [hαv, hψw]
  obtain ⟨u₁, u₂, hu_adj⟩ := hG_edge
  let ψ : H ≃g H :=
    { toEquiv := eW
      map_rel_iff' := fun {w₁ w₂} ↦ by
        constructor
        · intro hadj
          let v₁ := (α w₁)⁻¹ u₁
          let v₂ := (α w₂)⁻¹ u₂
          have hG' : G.Adj (α w₁ v₁) (α w₂ v₂) := by simpa [v₁, v₂] using hu_adj
          have h1 := (σ.map_rel_iff (a := (v₁, w₁)) (b := (v₂, w₂))).mp (by
            rw [hσ_eq v₁ w₁, hσ_eq v₂ w₂, tensorProd_adj]
            exact ⟨hG', hadj⟩)
          exact (tensorProd_adj.mp h1).2
        · intro hadj
          have h1 := σ.map_rel_iff.mpr
            (show (G.tensorProd H).Adj (u₁, w₁) (u₂, w₂) from ⟨hu_adj, hadj⟩)
          rw [hσ_eq u₁ w₁, hσ_eq u₂ w₂, tensorProd_adj] at h1
          exact h1.2 }
  have hα : G.IsSigmaAut H α := fun w₁ w₂ hadj u v ↦ by
    have hψ_adj : H.Adj (ψ w₁) (ψ w₂) := ψ.map_rel_iff.mpr hadj
    have h1 := σ.map_rel_iff (a := (u, w₁)) (b := (v, w₂))
    rw [hσ_eq u w₁, hσ_eq v w₂, tensorProd_adj, tensorProd_adj] at h1
    change G.Adj (α w₁ u) (α w₂ v) ↔ G.Adj u v
    exact ⟨fun h ↦ (h1.mp ⟨h, hψ_adj⟩).1, fun h ↦ (h1.mpr ⟨h, hadj⟩).1⟩
  exact ⟨α, ψ, hα, hσ_eq⟩

/-- **Coprime-valency bipartite automorphism decomposition**: if finite connected twin-free
regular graphs `G` and `H` have coprime valencies `k` and `l` with `G` non-bipartite and `H`
bipartite, then every automorphism `σ` of `G.tensorProd H` splits as
`σ (v, w) = (α w v, ψ w)` for an automorphism `ψ : H ≃g H` and an `H`-automorphism `α` of `G`. -/
theorem prodAut_decomp_of_isRegularOfDegree_coprime_isBipartite {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hGc : G.Connected) (hHc : H.Connected) (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGnb : ¬ G.IsBipartite) (hHbip : H.IsBipartite)
    (σ : G.tensorProd H ≃g G.tensorProd H) :
    ∃ (α : W → Equiv.Perm V) (ψ : H ≃g H),
      G.IsSigmaAut H α ∧ ∀ v w, σ (v, w) = (α w v, ψ w) := by
  have : Nontrivial V := nontrivial_of_not_isBipartite hGnb
  have hGne : ∀ v : V, (G.neighborSet v).Nonempty := hGc.neighborSet_nonempty
  have hk2 : 2 ≤ k := two_le_degree_of_not_isBipartite hGk hGnb
  have hk_pos : 0 < k := by omega
  have hl_pos : 0 < l := Nat.pos_of_ne_zero fun hl0 ↦ by
    rw [hl0, Nat.coprime_zero_right] at hcop; omega
  have : Nontrivial W := by
    obtain ⟨w₀⟩ := hHc.nonempty
    obtain ⟨w₁, hw₁⟩ := exists_adj_of_degree_pos hHl hl_pos w₀
    exact ⟨⟨w₀, w₁, hw₁.ne⟩⟩
  have hHne : ∀ w : W, (H.neighborSet w).Nonempty := hHc.neighborSet_nonempty
  have hG_edge := exists_adj_of_connected_not_isBipartite hGc hGnb
  let c : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv hHbip.some
  obtain ⟨b₀, htf_true, htf_false, hb_true, hb_false⟩ :=
    prod_skel_color_partition hGc hHc hGtf hHtf hGnb hGne hHne c σ
  have hSG : G.cartesianSkeleton.Connected :=
    cartesianSkeleton_connected_of_not_isBipartite hGc hGnb
  have hSHt : (H.cartesianSkeleton.induce {w : W | c w = true}).Connected :=
    cartesianSkeleton_induce_connected_of_isBipartite hHc c true
  have hSHf : (H.cartesianSkeleton.induce {w : W | c w = false}).Connected :=
    cartesianSkeleton_induce_connected_of_isBipartite hHc c false
  let φ₀ := restrictBoxSkelIso hGtf hHtf hGne hHne c true b₀ σ htf_true hb_true
  let φ₁ := restrictBoxSkelIso hGtf hHtf hGne hHne c false (!b₀) σ htf_false hb_false
  obtain ⟨A₀, B₀, C₀, D₀, GA₀, GB₀, GC₀, GD₀, eG₀₁, eH₀₁, eG₀₂, eH₀₂,
    hGA₀, hGB₀, hGC₀, hGD₀, hφ₀⟩ := boxProduct_common_refinement hSG hSHt φ₀
  obtain ⟨A₁, B₁, C₁, D₁, GA₁, GB₁, GC₁, GD₁, eG₁₁, eH₁₁, eG₁₂, eH₁₂,
    hGA₁, hGB₁, hGC₁, hGD₁, hφ₁⟩ := boxProduct_common_refinement hSG hSHf φ₁
  have _ : Nonempty A₀ := hGA₀.nonempty
  have _ : Nonempty B₀ := hGB₀.nonempty
  have _ : Nonempty C₀ := hGC₀.nonempty
  have _ : Nonempty D₀ := hGD₀.nonempty
  have _ : Nonempty A₁ := hGA₁.nonempty
  have _ : Nonempty B₁ := hGB₁.nonempty
  have _ : Nonempty C₁ := hGC₁.nonempty
  have _ : Nonempty D₁ := hGD₁.nonempty
  have hσ₀ : ∀ (a : A₀) (b : B₀) (c' : C₀) (d : D₀),
      σ (eG₀₁.symm (a, b), (eH₀₁.symm (c', d)).val) =
        (eG₀₂.symm (a, c'), (eH₀₂.symm (b, d)).val) := fun a b c' d ↦ by
    have h := hφ₀ a b c' d
    rw [← restrictBoxSkelIso_apply hGtf hHtf hGne hHne c true b₀ σ htf_true hb_true, h]
  have hσ₁ : ∀ (a : A₁) (b : B₁) (c' : C₁) (d : D₁),
      σ (eG₁₁.symm (a, b), (eH₁₁.symm (c', d)).val) =
        (eG₁₂.symm (a, c'), (eH₁₂.symm (b, d)).val) := fun a b c' d ↦ by
    have h := hφ₁ a b c' d
    rw [← restrictBoxSkelIso_apply hGtf hHtf hGne hHne c false (!b₀) σ htf_false hb_false, h]
  have ⟨hsubB₀, hsubB₁⟩ := subsingleton_b_factors_of_coprime_refinement hGk hHl hcop hHc
    hk_pos hl_pos c true b₀ eG₀₁.toEquiv eH₀₁.toEquiv eG₀₂.toEquiv eH₀₂.toEquiv
    eG₁₁.toEquiv eH₁₁.toEquiv eG₁₂.toEquiv eH₁₂.toEquiv σ hσ₀ hσ₁
  have hσ₀_symm : ∀ (a : A₀) (c' : C₀) (b : B₀) (d : D₀),
      σ.symm (eG₀₂.symm (a, c'), (eH₀₂.symm (b, d)).val) =
        (eG₀₁.symm (a, b), (eH₀₁.symm (c', d)).val) := fun a c' b d ↦ by
    rw [← hσ₀ a b c' d, σ.symm_apply_apply]
  have hσ₁_symm : ∀ (a : A₁) (c' : C₁) (b : B₁) (d : D₁),
      σ.symm (eG₁₂.symm (a, c'), (eH₁₂.symm (b, d)).val) =
        (eG₁₁.symm (a, b), (eH₁₁.symm (c', d)).val) := fun a c' b d ↦ by
    rw [← hσ₁ a b c' d, σ.symm_apply_apply]
  have ⟨hsubC₀, hsubC₁⟩ := subsingleton_b_factors_of_coprime_refinement hGk hHl hcop hHc
    hk_pos hl_pos c b₀ true eG₀₂.toEquiv eH₀₂.toEquiv eG₀₁.toEquiv eH₀₁.toEquiv
    eG₁₂.toEquiv eH₁₂.toEquiv eG₁₁.toEquiv eH₁₁.toEquiv σ.symm hσ₀_symm hσ₁_symm
  exact decomp_of_subsingleton_factors hG_edge c b₀
    eG₀₁.toEquiv eH₀₁.toEquiv eG₀₂.toEquiv eH₀₂.toEquiv
    eG₁₁.toEquiv eH₁₁.toEquiv eG₁₂.toEquiv eH₁₂.toEquiv σ hσ₀ hσ₁

private lemma exists_iso_of_diagonal_sigmaAut {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hGc : G.Connected) (hHc : H.Connected) (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGnb : ¬ G.IsBipartite) (hHbip : H.IsBipartite)
    (hno : ¬ ∃ α : W → Equiv.Perm V, G.IsSigmaAut H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂) :
    G.IsPairStable H := by
  have hk2 : 2 ≤ k := two_le_degree_of_not_isBipartite hGk hGnb
  have hl_pos : 0 < l := Nat.pos_of_ne_zero fun hl0 ↦ by
    rw [hl0, Nat.coprime_zero_right] at hcop; omega
  obtain ⟨w₀⟩ := hHc.nonempty
  obtain ⟨w₁, hw₀₁⟩ := exists_adj_of_degree_pos hHl hl_pos w₀
  rw [isPairStable_iff]
  intro σ
  obtain ⟨α, ψ, hα, hσ⟩ := prodAut_decomp_of_isRegularOfDegree_coprime_isBipartite
    hGk hHl hcop hGc hHc hGtf hHtf hGnb hHbip σ
  have hdiag : ∀ x y : W, α x = α y := fun x y ↦ by
    by_contra hne
    exact hno ⟨α, hα, x, y, hne⟩
  have hself : G.IsDoubleCoverPairAut (α w₀) (α w₀) := by
    have h := hα hw₀₁
    rwa [hdiag w₁ w₀] at h
  obtain ⟨φ, hφ⟩ := (G.isDoubleCoverPairAut_self_iff_exists_iso (α w₀)).mp hself
  refine ⟨φ, ψ, RelIso.ext fun ⟨v, w⟩ ↦ ?_⟩
  rw [hσ v w, hdiag w w₀, ← hφ]
  rfl

/-- For finite connected twin-free regular graphs `G` and `H` of coprime valencies with `G`
non-bipartite and `H` bipartite, `(G, H)` is pair-stable if and only if `G` is stable. -/
theorem isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hGc : G.Connected) (hHc : H.Connected) (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGnb : ¬ G.IsBipartite) (hHbip : H.IsBipartite) : G.IsPairStable H ↔ G.IsStable := by
  have hk2 : 2 ≤ k := two_le_degree_of_not_isBipartite hGk hGnb
  have hl_pos : 0 < l := Nat.pos_of_ne_zero fun hl0 ↦ by
    rw [hl0, Nat.coprime_zero_right] at hcop; omega
  obtain ⟨w₀⟩ := hHc.nonempty
  obtain ⟨w₁, hw₀₁⟩ := exists_adj_of_degree_pos hHl hl_pos w₀
  constructor
  · intro hpair
    by_contra hns
    obtain ⟨g₁, g₂, hne, hp⟩ := (not_isStable_iff_exists_pairAut hGc hGnb).mp hns
    let c : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv hHbip.some
    let α : W → Equiv.Perm V := fun w ↦ if c w then g₁ else g₂
    have hα : G.IsSigmaAut H α := IsSigmaAut.of_isBipartite c hp
    have hdiag_ne : α w₀ ≠ α w₁ := by
      have hvalid : c w₀ ≠ c w₁ := c.valid hw₀₁
      cases h0 : c w₀ <;> cases h1 : c w₁ <;>
        simp only [α, h0, h1, Bool.false_eq_true, ↓reduceIte]
      · exact absurd (h0.trans h1.symm) hvalid
      · exact hne.symm
      · exact hne
      · exact absurd (h0.trans h1.symm) hvalid
    exact hα.not_isPairStable ⟨w₀, w₁, hdiag_ne⟩ hpair
  · intro hstab
    refine exists_iso_of_diagonal_sigmaAut hGk hHl hcop hGc hHc hGtf hHtf hGnb hHbip ?_
    rintro ⟨α, hα, w₁', w₂', hne⟩
    obtain ⟨g₁, g₂, hgne, hp⟩ :=
      exists_pairAut_of_connected_nonDiagonal_isSigmaAut hHc hα ⟨w₁', w₂', hne⟩
    exact not_isStable_of_exists_pairAut hgne hp hstab

end BipartiteDecomp

/-! ### 4. Nontrivial Instability Characterization and Repaired Criteria -/

section NontrivialInstability

/-- Characterization of nontrivial instability for finite connected twin-free regular graphs of
coprime valencies with at least one non-bipartite factor: `(G, H)` is nontrivially unstable if
and only if `G` admits a non-diagonal `H`-automorphism or `H` admits a non-diagonal
`G`-automorphism. -/
theorem isNontriviallyUnstable_iff_exists_nonDiagonal_isSigmaAut_or {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hGc : G.Connected) (hHc : H.Connected) (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hnb : ¬ G.IsBipartite ∨ ¬ H.IsBipartite) :
    G.IsNontriviallyUnstable H ↔
      (∃ α : W → Equiv.Perm V, G.IsSigmaAut H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂) ∨
        (∃ β : V → Equiv.Perm W, H.IsSigmaAut G β ∧ ∃ v₁ v₂ : V, β v₁ ≠ β v₂) := by
  have hcopG : AreCoprime G H :=
    areCoprime_of_isRegularOfDegree_coprime hGk hHl hcop hGc hHc hnb
  rw [isNontriviallyUnstable_iff]
  constructor
  · rintro ⟨hns, _⟩
    by_contra hnone
    rw [not_or] at hnone
    obtain ⟨hnoG, hnoH⟩ := hnone
    by_cases hG : G.IsBipartite
    · have hHnb : ¬ H.IsBipartite := hnb.resolve_left (not_not.mpr hG)
      have hHpair : H.IsPairStable G := exists_iso_of_diagonal_sigmaAut
        hHl hGk hcop.symm hHc hGc hHtf hGtf hHnb hG hnoH
      exact hns ((isPairStable_comm G H).mpr hHpair)
    · by_cases hH : H.IsBipartite
      · exact hns (exists_iso_of_diagonal_sigmaAut hGk hHl hcop hGc hHc hGtf hHtf hG hH hnoG)
      · exact hns (isPairStable_of_factors_not_isBipartite hcopG hGc hHc hGtf hHtf hG hH)
  · rintro (hα | hβ)
    · exact ⟨not_isPairStable_of_exists_nonDiagonal_isSigmaAut hα, hGc, hHc, hcopG, hGtf, hHtf, hnb⟩
    · refine ⟨?_, hGc, hHc, hcopG, hGtf, hHtf, hnb⟩
      rw [isPairStable_comm]
      exact not_isPairStable_of_exists_nonDiagonal_isSigmaAut hβ

/-- For finite connected twin-free regular graphs `G` and `H` of coprime valencies with `G`
non-bipartite, `(G, H)` is nontrivially unstable if and only if `G` admits a non-diagonal
`H`-automorphism. -/
theorem isNontriviallyUnstable_iff_exists_nonDiagonal_isSigmaAut_of_not_isBipartite {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hGc : G.Connected) (hHc : H.Connected) (hGtf : G.IsTwinFree) (hHtf : H.IsTwinFree)
    (hGnb : ¬ G.IsBipartite) :
    G.IsNontriviallyUnstable H ↔
      ∃ α : W → Equiv.Perm V, G.IsSigmaAut H α ∧ ∃ w₁ w₂ : W, α w₁ ≠ α w₂ := by
  rw [isNontriviallyUnstable_iff_exists_nonDiagonal_isSigmaAut_or
    hGk hHl hcop hGc hHc hGtf hHtf (Or.inl hGnb)]
  exact or_iff_left (not_exists_nonDiagonal_isSigmaAut_of_not_isBipartite hGc hGnb hHtf)

/-- **Reduction to single-graph nontrivial instability**: for finite regular graphs `G` and `H` of
coprime valencies with `H` connected, twin-free, and bipartite, `(G, H)` is nontrivially unstable
if and only if `G` is nontrivially unstable. -/
theorem isNontriviallyUnstable_iff_of_isBipartite {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHc : H.Connected) (hHtf : H.IsTwinFree) (hHbip : H.IsBipartite) :
    G.IsNontriviallyUnstable H ↔ G.IsGraphNontriviallyUnstable := by
  rw [isNontriviallyUnstable_iff, isGraphNontriviallyUnstable_iff]
  constructor
  · rintro ⟨hns, hGc, _, _, hGtf, _, hnb⟩
    have hGnb : ¬ G.IsBipartite := hnb.resolve_right (not_not.mpr hHbip)
    have hiff := isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
      hGk hHl hcop hGc hHc hGtf hHtf hGnb hHbip
    exact ⟨fun hstab ↦ hns (hiff.mpr hstab), hGc, hGtf, hGnb⟩
  · rintro ⟨hGns, hGc, hGtf, hGnb⟩
    have hcopG : AreCoprime G H :=
      areCoprime_of_isRegularOfDegree_coprime hGk hHl hcop hGc hHc (Or.inl hGnb)
    have hiff := isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
      hGk hHl hcop hGc hHc hGtf hHtf hGnb hHbip
    exact ⟨fun hpair ↦ hGns (hiff.mp hpair), hGc, hHc, hcopG, hGtf, hHtf, Or.inl hGnb⟩

/-- **Repaired exclusion criterion**: for finite regular graphs `G` and `H` of coprime valencies, if
`H` is disconnected, `R`-thick, or non-bipartite, and additionally `¬ G.IsBipartite ∨ H.IsStable`,
then `(G, H)` cannot be nontrivially unstable. -/
theorem not_isNontriviallyUnstable_of_not_isBipartite_or_isStable {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hHcase : ¬ H.Connected ∨ ¬ H.IsTwinFree ∨ ¬ H.IsBipartite)
    (hrep : ¬ G.IsBipartite ∨ H.IsStable) : ¬ G.IsNontriviallyUnstable H := by
  intro hnu
  obtain ⟨hns, hGc, hHc, hcopG, hGtf, hHtf, _⟩ := (isNontriviallyUnstable_iff).mp hnu
  have hHnb : ¬ H.IsBipartite := by
    rcases hHcase with hnc | hntf | hnb
    · exact absurd hHc hnc
    · exact absurd hHtf hntf
    · exact hnb
  rcases hrep with hGnb | hHstab
  · exact hns (isPairStable_of_factors_not_isBipartite hcopG hGc hHc hGtf hHtf hGnb hHnb)
  · by_cases hG : G.IsBipartite
    · have hiff := isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
        hHl hGk hcop.symm hHc hGc hHtf hGtf hHnb hG
      exact hns ((isPairStable_comm G H).mpr (hiff.mpr hHstab))
    · exact hns (isPairStable_of_factors_not_isBipartite hcopG hGc hHc hGtf hHtf hG hHnb)

/-- **Repaired instability transfer**: for finite regular graphs `G` and `H` of coprime valencies
satisfying `¬ G.IsBipartite ∨ H.IsStable`, if `(G, H)` is nontrivially unstable then `G` is
unstable. -/
theorem not_isStable_of_isNontriviallyUnstable_of_not_isBipartite_or_isStable {V W : Type*}
    [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] {k l : ℕ}
    (hGk : G.IsRegularOfDegree k) (hHl : H.IsRegularOfDegree l) (hcop : Nat.Coprime k l)
    (hrep : ¬ G.IsBipartite ∨ H.IsStable) (hnu : G.IsNontriviallyUnstable H) : ¬ G.IsStable := by
  obtain ⟨hns, hGc, hHc, _, hGtf, hHtf, hnb⟩ := (isNontriviallyUnstable_iff).mp hnu
  by_cases hH : H.IsBipartite
  · have hGnb : ¬ G.IsBipartite := hnb.resolve_right (not_not.mpr hH)
    have hiff := isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
      hGk hHl hcop hGc hHc hGtf hHtf hGnb hH
    exact fun hstab ↦ hns (hiff.mpr hstab)
  · exact absurd hnu (not_isNontriviallyUnstable_of_not_isBipartite_or_isStable
      hGk hHl hcop (Or.inr (Or.inr hH)) hrep)

end NontrivialInstability

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: `(completeGraph (Fin 3), completeGraph (Fin 4))` is pair-stable. -/
theorem isPairStable_completeGraph_fin_three_fin_four :
    (completeGraph (Fin 3)).IsPairStable (completeGraph (Fin 4)) :=
  isPairStable_of_factors_not_isBipartite areCoprime_completeGraph_fin_three_fin_four
    connected_top connected_top (isTwinFree_completeGraph (Fin 3))
    (isTwinFree_completeGraph (Fin 4))
    (not_isBipartite_completeGraph (by decide)) (not_isBipartite_completeGraph (by decide))

/-- Positive witness: `(fin12Circulant, cycleGraph 6)` is a nontrivially unstable coprime
regular pair (`(5, 2)`). -/
theorem isNontriviallyUnstable_fin12Circulant_cycleGraph_six :
    fin12Circulant.IsNontriviallyUnstable (cycleGraph 6) :=
  (isNontriviallyUnstable_iff_of_isBipartite fin12Circulant_isRegularOfDegree
    (isRegularOfDegree_cycleGraph (by decide)) (by decide) connected_cycleGraph_add_one
    ((isTwinFree_cycleGraph_iff (by decide)).mpr (by decide))
    (isBipartite_cycleGraph_iff.mpr (by decide))).mpr
    fin12Circulant_isGraphNontriviallyUnstable

/-- Stability witness: `(completeGraph (Fin 4), cycleGraph 6)` is pair-stable and hence not
nontrivially unstable. -/
theorem not_isNontriviallyUnstable_completeGraph_fin_four_cycleGraph_six :
    ¬ (completeGraph (Fin 4)).IsNontriviallyUnstable (cycleGraph 6) ∧
      (completeGraph (Fin 4)).IsPairStable (cycleGraph 6) := by
  have hpair : (completeGraph (Fin 4)).IsPairStable (cycleGraph 6) :=
    (isPairStable_iff_isStable_of_isRegularOfDegree_coprime_isBipartite
      (IsRegularOfDegree.top : (completeGraph (Fin 4)).IsRegularOfDegree 3)
      (isRegularOfDegree_cycleGraph (by decide)) (by decide)
      connected_top connected_cycleGraph_add_one
      (isTwinFree_completeGraph (Fin 4))
      ((isTwinFree_cycleGraph_iff (by decide)).mpr (by decide))
      (not_isBipartite_completeGraph (by decide))
      (isBipartite_cycleGraph_iff.mpr (by decide))).mpr
      isStable_completeGraph_fin_four
  exact ⟨fun hnu ↦ ((isNontriviallyUnstable_iff).mp hnu).1 hpair, hpair⟩

end Witnesses

end SimpleGraph
