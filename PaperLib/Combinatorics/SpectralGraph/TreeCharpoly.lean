/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.VertexSpan.Metric

import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz
import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# Tree Characteristic Polynomials, Path-Sprout Perturbations, and Unit-Leaf Coronas

Characteristic-polynomial and spectral-radius perturbation theory for trees, stars, multi-leaf
attachments, path-sprout attachments, and unit-leaf coronas on top of `BridgeSpectrum.lean`,
`SpectralRadius.lean`, `BipartiteSpectrum.lean`, `BipartiteExtremal.lean`,
`CollatzSinogowitz.lean`, `SimpleGraph/Spectrum.lean`, `VertexSpan/Metric.lean`,
`LinearAlgebra/Matrix/BlockDeterminant.lean`, and
`TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility`.

## Main declarations

- `SimpleGraph.IsTree.charpoly_adjMatrix_eq_sub_sum_neighbors`,
  `SimpleGraph.charpoly_adjMatrix_starGraph`, `SimpleGraph.adjSpectralRadius_starGraph`.
- `SimpleGraph.attachPendantLeaves` (`_def`, `_adj`), `SimpleGraph.Iso.attachPendantLeaves`,
  `SimpleGraph.Connected.attachPendantLeaves`, `SimpleGraph.IsTree.attachPendantLeaves`,
  `SimpleGraph.charpoly_adjMatrix_attachPendantLeaves_zero`,
  `SimpleGraph.charpoly_adjMatrix_attachPendantLeaves`,
  `SimpleGraph.attachTwoLeaves` (`_def`, `_adj`), `SimpleGraph.attachTwoLeavesSymmIso`,
  `SimpleGraph.attachTwoLeavesSelfIso`, `SimpleGraph.Iso.attachTwoLeaves`,
  `SimpleGraph.Connected.attachTwoLeaves`, `SimpleGraph.IsTree.attachTwoLeaves`,
  `SimpleGraph.charpoly_adjMatrix_attachTwoLeaves` (`_comm`, `_sub`),
  `SimpleGraph.Connected.adjSpectralRadius_attachTwoLeaves_lt` (`_balanced_le`, `_balanced_lt`),
  `SimpleGraph.exists_attachTwoLeaves_eq_self_adjSpectralRadius_eq`.
- `SimpleGraph.chebyshev_S_sub_one_mul_add_one_sub_S_mul`,
  `SimpleGraph.chebyshev_S_sub_two_mul_add_one_sub_S_mul_sub_one`, `SimpleGraph.attachPath`
  (`_def`, `_adj`), `SimpleGraph.Iso.attachPath`, `SimpleGraph.Connected.attachPath`,
  `SimpleGraph.IsTree.attachPath`, `SimpleGraph.charpoly_adjMatrix_attachPath`,
  `SimpleGraph.attachTwoPaths` (`_def`, `_adj`), `SimpleGraph.attachTwoPathsSymmIso`,
  `SimpleGraph.Iso.attachTwoPaths`, `SimpleGraph.Connected.attachTwoPaths`,
  `SimpleGraph.IsTree.attachTwoPaths`, `SimpleGraph.charpoly_adjMatrix_attachTwoPaths` (`_sub`),
  `SimpleGraph.Connected.adjSpectralRadius_attachTwoPaths_lt`,
  `SimpleGraph.attachTwoPaths_bot_unit_adjSpectralRadius_eq`.
- `SimpleGraph.Iso.coronaK1`, `SimpleGraph.IsTree.coronaK1`,
  `SimpleGraph.charpoly_adjMatrix_coronaK1` (`_eq_prod_adjEigenvalues`),
  `SimpleGraph.adjSpectralRadius_coronaK1` (`_lt_iff`),
  `SimpleGraph.IsTree.adjSpectralRadius_pathGraph_coronaK1_le`,
  `SimpleGraph.IsTree.adjSpectralRadius_coronaK1_eq_pathGraph_iff`, and witnesses on `Fin 4` /
  `pathGraph 2`.

## References

* Chang Liu, Jianping Li, *The minimum spectral radius of graphs with a given domination
  number*, arXiv:2212.01017 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Spectral-Radius, Root-Sign, and Elementary Graph Helpers -/

section Helpers

private lemma adjSpectralRadius_lt_of_eval_charpoly_neg {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {x : ℝ}
    (hneg : ((H.adjMatrix ℝ).charpoly).eval x < 0) : x < H.adjSpectralRadius := by
  by_contra hle; push Not at hle
  have hnn : 0 ≤ ((H.adjMatrix ℝ).charpoly).eval x := by
    rw [charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod]
    exact Finset.prod_nonneg fun i _ ↦ by
      simpa [sub_nonneg] using (H.adjEigenvalues_le_adjSpectralRadius i).trans hle
  linarith

private lemma eval_charpoly_pos_of_adjSpectralRadius_lt {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {x : ℝ} (hlt : H.adjSpectralRadius < x) :
    0 < ((H.adjMatrix ℝ).charpoly).eval x := by
  rw [charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod]
  exact Finset.prod_pos fun i _ ↦ by
    simpa [sub_pos] using (H.adjEigenvalues_le_adjSpectralRadius i).trans_lt hlt

private lemma adjSpectralRadius_le_of_charpoly_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hchar : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly) :
    G.adjSpectralRadius ≤ H.adjSpectralRadius := by
  have hroot : ((H.adjMatrix ℝ).charpoly).eval G.adjSpectralRadius = 0 := by
    rw [← hchar, adjSpectralRadius_eq_adjEigenvalues_zero]
    exact G.eval_charpoly_adjMatrix_adjEigenvalues ⟨0, Fintype.card_pos⟩
  have hmem := (H.mem_spectrumMultiset_iff_eval_charpoly_eq_zero _).mpr hroot
  rw [spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem; exact hi ▸ H.adjEigenvalues_le_adjSpectralRadius i

private lemma adjSpectralRadius_eq_of_charpoly_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype W] [DecidableEq W] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hchar : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly) :
    G.adjSpectralRadius = H.adjSpectralRadius :=
  le_antisymm (adjSpectralRadius_le_of_charpoly_eq hchar)
    (adjSpectralRadius_le_of_charpoly_eq hchar.symm)

private lemma isTree_bot_unit : (⊥ : SimpleGraph Unit).IsTree :=
  (show (⊥ : SimpleGraph Unit) = starGraph () by ext x y; cases x; cases y; simp) ▸
    isTree_starGraph ()

private lemma charpoly_adjMatrix_bot_eq {V : Type*} [Fintype V] [DecidableEq V] (R : Type*)
    [CommRing R] : ((⊥ : SimpleGraph V).adjMatrix R).charpoly = Polynomial.X ^ Fintype.card V := by
  rw [adjMatrix_bot, Matrix.charpoly_zero]

private lemma adjSpectralRadius_pos_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) : 1 ≤ G.adjSpectralRadius := by
  classical
  let f : pathGraph 2 →g G := ⟨fun i ↦ if i = 0 then a else b, fun {i j} hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [pathGraph_adj, hab.symm]⟩
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, hab.ne, hab.ne.symm]
  have hmat : (pathGraph 2).adjMatrix ℝ = (⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ := by
    ext i j; simp [adjMatrix_apply, pathGraph_two_eq_top]
  have h1 : (pathGraph 2).adjSpectralRadius = 1 := by
    rw [adjSpectralRadius_def, hmat, ← adjSpectralRadius_def, adjSpectralRadius_top_fin_two]
  exact h1 ▸ f.adjSpectralRadius_le_of_injective hinj

private lemma charpoly_induce_pos_of_connected {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hG : G.Connected) (f : H →g G) (hf : Function.Injective f)
    (hnsurj : ¬ Function.Surjective f) :
    0 < ((H.adjMatrix ℝ).charpoly).eval G.adjSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty W with hW | hW
  · rw [charpoly_adjMatrix_of_isEmpty, Polynomial.eval_one]; exact zero_lt_one
  · exact eval_charpoly_pos_of_adjSpectralRadius_lt
      (hG.adjSpectralRadius_lt_of_hom_injective_of_not_iso f hf fun ⟨hbij, _⟩ ↦ hnsurj hbij.2)

private lemma eval_charpoly_eq_det {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) :
    ((G.adjMatrix ℝ).charpoly).eval x = (x • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).det := by
  rw [Matrix.eval_charpoly]; congr 1; ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

private def pathGraphCongr {m n : ℕ} (h : m = n) : pathGraph m ≃g pathGraph n :=
  by subst h; exact Iso.refl

end Helpers

/-! ### 2. Vertex Expansion of Tree Characteristic Polynomials and Star Graphs -/

section TreeVertexExpansionAndStars

private noncomputable def treeBridgeJoinIso {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v u₀ : V} (hvu₀ : T.Adj v u₀) :
    bridgeJoin (T.induce (T.bridgeReachSet v u₀)) (T.induce (T.bridgeReachSet u₀ v))
      ⟨v, T.self_mem_bridgeReachSet v u₀⟩ ⟨u₀, T.self_mem_bridgeReachSet u₀ v⟩ ≃g T :=
  let _ := Classical.propDecidable
  have hbr : T.IsBridge s(v, u₀) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hvu₀
  let S₁ := T.bridgeReachSet v u₀
  let fromV : V → S₁ ⊕ T.bridgeReachSet u₀ v := fun x ↦
    if hx : x ∈ S₁ then .inl ⟨x, hx⟩
    else .inr ⟨x, (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr x).mpr hx⟩
  { toEquiv :=
      { toFun := Sum.elim Subtype.val Subtype.val, invFun := fromV
        left_inv := fun z ↦ match z with
          | .inl ⟨x, hx⟩ => by
            dsimp only [fromV, Sum.elim_inl]; split_ifs with h; exacts [rfl, absurd hx h]
          | .inr ⟨y, hy⟩ => by
            dsimp only [fromV, Sum.elim_inr]; split_ifs with h
            exacts [absurd h (Set.disjoint_left.mp hbr.disjoint_bridgeReachSet.symm hy), rfl]
        right_inv := fun x ↦ by by_cases hx : x ∈ S₁ <;> simp [fromV, hx] }
    map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩
      · simp
      · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, bridgeJoin_adj_inl_inr]
        refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · obtain ⟨rfl, rfl⟩ := hbr.eq_of_mem_bridgeReachSet_of_adj_or_eq hx hy (.inl h)
          exact ⟨rfl, rfl⟩
        · obtain rfl : x = v := congrArg Subtype.val h1
          obtain rfl : y = u₀ := congrArg Subtype.val h2; exact hvu₀
      · simp only [Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, bridgeJoin_adj_inr_inl]
        refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · obtain ⟨rfl, rfl⟩ := hbr.eq_of_mem_bridgeReachSet_of_adj_or_eq hy hx (.inl h.symm)
          exact ⟨rfl, rfl⟩
        · obtain rfl : y = v := congrArg Subtype.val h1
          obtain rfl : x = u₀ := congrArg Subtype.val h2; exact hvu₀.symm
      · simp }

private noncomputable def bridgeJoinIsoInduceLeft {V₁ V₂ W : Type*} {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} {K : SimpleGraph W} {a : V₁} {b : V₂} (e : bridgeJoin G H a b ≃g K)
    (S : Set V₁) (ha : a ∉ S) (Q : Set W)
    (hQ : ∀ z, (match z with | .inl v => v ∈ S | .inr _ => True) ↔ e z ∈ Q) :
    (G.induce S) ⊕g H ≃g K.induce Q :=
  let toQ : ↑S ⊕ V₂ → ↑Q := fun y ↦ match y with
    | .inl ⟨v, hv⟩ => ⟨e (.inl v), (hQ (.inl v)).mp hv⟩
    | .inr w => ⟨e (.inr w), (hQ (.inr w)).mp trivial⟩
  have hbij : Function.Bijective toQ := ⟨fun x y h ↦ by
    have hval : e (match x with | .inl ⟨v, _⟩ => .inl v | .inr w => .inr w) =
        e (match y with | .inl ⟨v, _⟩ => .inl v | .inr w => .inr w) := by
      rcases x with ⟨_, _⟩ | _ <;> rcases y with ⟨_, _⟩ | _ <;>
        simpa [toQ] using congrArg Subtype.val h
    have he := e.injective hval
    rcases x with ⟨_, _⟩ | _ <;> rcases y with ⟨_, _⟩ | _ <;> simp_all, fun ⟨z, hz⟩ ↦ by
    have hz' := (hQ (e.symm z)).mpr (by simpa using hz)
    rcases h : e.symm z with v | w
    exacts [⟨.inl ⟨v, by simpa [h] using hz'⟩, Subtype.ext (by simp [toQ, ← h])⟩,
      ⟨.inr w, Subtype.ext (by simp [toQ, ← h])⟩]⟩
  { toEquiv := Equiv.ofBijective toQ hbij, map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨x₁, hx⟩ | _ <;> rcases y with ⟨y₁, hy⟩ | _
      · simp [toQ, e.map_rel_iff]
      · have : x₁ ≠ a := fun h ↦ ha (h ▸ hx); simp [toQ, e.map_rel_iff, this]
      · have : y₁ ≠ a := fun h ↦ ha (h ▸ hy); simp [toQ, e.map_rel_iff, this]
      · simp [toQ, e.map_rel_iff] }

private noncomputable def bridgeJoinIsoInduceBoth {V₁ V₂ W : Type*} {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} {K : SimpleGraph W} {a : V₁} {b : V₂} (e : bridgeJoin G H a b ≃g K)
    (Q : Set W) (hQ : ∀ z, (z ≠ .inl a ∧ z ≠ .inr b) ↔ e z ∈ Q) :
    (G.induce {v | v ≠ a}) ⊕g (H.induce {w | w ≠ b}) ≃g K.induce Q :=
  let toQ : ↑({v : V₁ | v ≠ a} : Set V₁) ⊕ ↑({w : V₂ | w ≠ b} : Set V₂) → ↑Q := fun y ↦
    match y with
    | .inl ⟨v, hv⟩ => ⟨e (.inl v), (hQ (.inl v)).mp ⟨fun h ↦ hv (Sum.inl.inj h), Sum.inl_ne_inr⟩⟩
    | .inr ⟨w, hw⟩ => ⟨e (.inr w), (hQ (.inr w)).mp ⟨Sum.inr_ne_inl, fun h ↦ hw (Sum.inr.inj h)⟩⟩
  have hbij : Function.Bijective toQ := ⟨fun x y h ↦ by
    have hval : e (match x with | .inl ⟨v, _⟩ => .inl v | .inr ⟨w, _⟩ => .inr w) =
        e (match y with | .inl ⟨v, _⟩ => .inl v | .inr ⟨w, _⟩ => .inr w) := by
      rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;>
        simpa [toQ] using congrArg Subtype.val h
    have he := e.injective hval
    rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases y with ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all, fun ⟨z, hz⟩ ↦ by
    have hz' := (hQ (e.symm z)).mpr (by simpa using hz)
    rcases h : e.symm z with v | w
    exacts [⟨.inl ⟨v, fun hv ↦ hz'.1 (by simp [h, hv])⟩, Subtype.ext (by simp [toQ, ← h])⟩,
      ⟨.inr ⟨w, fun hw ↦ hz'.2 (by simp [h, hw])⟩, Subtype.ext (by simp [toQ, ← h])⟩]⟩
  { toEquiv := Equiv.ofBijective toQ hbij, map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨x₁, hx⟩ | ⟨_, _⟩ <;> rcases y with ⟨y₁, hy⟩ | ⟨_, _⟩
      · simp [toQ, e.map_rel_iff]
      · have : x₁ ≠ a := hx; simp [toQ, e.map_rel_iff, this]
      · have : y₁ ≠ a := hy; simp [toQ, e.map_rel_iff, this]
      · simp [toQ, e.map_rel_iff] }

/-- **Vertex expansion of tree characteristic polynomials**: for a finite tree `T` on `V`, any
vertex `v : V`, and any commutative ring `R`,
`χ(T) = X · χ(T - v) - ∑_{u ∈ N_T(v)} χ(T - {v, u})`. -/
theorem IsTree.charpoly_adjMatrix_eq_sub_sum_neighbors
    {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (v : V) (R : Type*) [CommRing R] :
    (T.adjMatrix R).charpoly =
      Polynomial.X * ((T.induce {w | w ≠ v}).adjMatrix R).charpoly -
        ∑ u ∈ T.neighborFinset v, ((T.induce {w | w ≠ v ∧ w ≠ u}).adjMatrix R).charpoly := by
  classical
  suffices h : ∀ (d : ℕ) {V : Type _} [Fintype V] [DecidableEq V]
      {T : SimpleGraph V} [DecidableRel T.Adj], T.IsTree → ∀ v : V, T.degree v = d →
      (T.adjMatrix R).charpoly =
        Polynomial.X * ((T.induce {w | w ≠ v}).adjMatrix R).charpoly -
          ∑ u ∈ T.neighborFinset v, ((T.induce {w | w ≠ v ∧ w ≠ u}).adjMatrix R).charpoly from
    h (T.degree v) hT v rfl
  intro d; induction d with
  | zero =>
    intro V _ _ T _ hT v hdeg
    have hnb : T.neighborFinset v = ∅ :=
      Finset.card_eq_zero.mp (by rw [T.card_neighborFinset_eq_degree, hdeg])
    have hall : ∀ w : V, w = v := fun w ↦ by
      by_contra hwv; obtain ⟨p⟩ := hT.connected v w; cases p with
      | nil => exact hwv rfl
      | @cons _ u _ hvu _ =>
        exact (Finset.notMem_empty u (hnb ▸ (mem_neighborFinset T v u).mpr hvu)).elim
    have : Unique V := ⟨⟨v⟩, hall⟩
    have : IsEmpty ↑({w : V | w ≠ v} : Set V) := ⟨fun ⟨w, hw⟩ ↦ hw (hall w)⟩
    rw [charpoly_adjMatrix_of_unique, charpoly_adjMatrix_of_isEmpty, hnb, Finset.sum_empty]; ring
  | succ k ih =>
    intro V _ _ T _ hT v hdeg
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [T.card_neighborFinset_eq_degree, hdeg]; omega)
    have hvu₀ : T.Adj v u₀ := (mem_neighborFinset T v u₀).mp hu₀
    have hbr : T.IsBridge s(v, u₀) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hvu₀
    let S₁ := T.bridgeReachSet v u₀; let S₂ := T.bridgeReachSet u₀ v
    let T₁ := T.induce S₁; let T₂ := T.induce S₂
    let v₁ : S₁ := ⟨v, T.self_mem_bridgeReachSet v u₀⟩
    let u₂ : S₂ := ⟨u₀, T.self_mem_bridgeReachSet u₀ v⟩
    have hT₁ : T₁.IsTree := ⟨T.connected_induce_bridgeReachSet v u₀,
      hT.isAcyclic.comap (Embedding.induce S₁).toHom Subtype.val_injective⟩
    let e := treeBridgeJoinIso hT hvu₀
    have hev : e (.inl v₁) = v := rfl; have heu : e (.inr u₂) = u₀ := rfl
    have hS₁_nb : ∀ u ∈ (T.neighborFinset v).erase u₀, u ∈ S₁ := fun u hu ↦ by
      obtain ⟨hune, huv_mem⟩ := Finset.mem_erase.mp hu
      have hne_sym2 : s(v, u) ≠ s(v, u₀) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩; exacts [hune rfl, hvu₀.ne h1]
      exact (((mem_neighborFinset T v u).mp huv_mem).mem_bridgeReachSet_iff hne_sym2).mp
        (T.self_mem_bridgeReachSet v u₀)
    have hT₁_deg : T₁.degree v₁ = k := by
      have himg : (T₁.neighborFinset v₁).image Subtype.val = (T.neighborFinset v).erase u₀ := by
        ext u; simp only [Finset.mem_image, mem_neighborFinset, Finset.mem_erase]
        refine ⟨fun ⟨⟨_, hx⟩, hvx, rfl⟩ ↦
            ⟨fun h ↦ hbr.notMem_bridgeReachSet (by subst h; exact hx), hvx⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨u, hS₁_nb u (Finset.mem_erase.mpr
            ⟨h1, (mem_neighborFinset T v u).mpr h2⟩)⟩, h2, rfl⟩⟩
      rw [← T₁.card_neighborFinset_eq_degree,
        show (T₁.neighborFinset v₁).card = ((T.neighborFinset v).erase u₀).card by
          rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective],
        Finset.card_erase_of_mem hu₀, T.card_neighborFinset_eq_degree, hdeg]; omega
    have h_del_v : ((T.induce {w | w ≠ v}).adjMatrix R).charpoly =
        ((T₁.induce {x | x ≠ v₁}).adjMatrix R).charpoly * (T₂.adjMatrix R).charpoly := by
      rw [← (bridgeJoinIsoInduceLeft e {x | x ≠ v₁} (fun h ↦ h rfl) {w | w ≠ v} fun z ↦ by
        rcases z with x | y
        · exact ⟨fun h1 h2 ↦ h1 (Sum.inl.inj (e.injective (h2.trans hev.symm))),
            fun h1 h2 ↦ h1 ((congrArg (fun a ↦ e (.inl a)) h2).trans hev)⟩
        · exact ⟨fun _ h ↦ hbr.notMem_bridgeReachSet_swap ((congrArg (· ∈ S₂) h).mp y.property),
            fun _ ↦ trivial⟩).charpoly_adjMatrix_eq R, charpoly_adjMatrix_sum]
    have h_del_vu₀ : ((T.induce {w | w ≠ v ∧ w ≠ u₀}).adjMatrix R).charpoly =
        ((T₁.induce {x | x ≠ v₁}).adjMatrix R).charpoly *
          ((T₂.induce {y | y ≠ u₂}).adjMatrix R).charpoly := by
      rw [← (bridgeJoinIsoInduceBoth e {w | w ≠ v ∧ w ≠ u₀} fun z ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (e.injective (h.trans hev.symm)),
            fun h ↦ h2 (e.injective (h.trans heu.symm))⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 ((congrArg e h).trans hev),
            fun h ↦ h2 ((congrArg e h).trans heu)⟩⟩).charpoly_adjMatrix_eq R,
        charpoly_adjMatrix_sum]
    have hsum_nb : ∑ u ∈ T.neighborFinset v, ((T.induce {w | w ≠ v ∧ w ≠ u}).adjMatrix R).charpoly =
        (∑ x ∈ T₁.neighborFinset v₁, ((T₁.induce {z | z ≠ v₁ ∧ z ≠ x}).adjMatrix R).charpoly) *
          (T₂.adjMatrix R).charpoly + ((T.induce {w | w ≠ v ∧ w ≠ u₀}).adjMatrix R).charpoly := by
      rw [← Finset.add_sum_erase _ _ hu₀, add_comm]; congr 1; rw [Finset.sum_mul]
      refine Finset.sum_bij (fun u hu ↦ ⟨u, hS₁_nb u hu⟩)
        (fun u hu ↦ (mem_neighborFinset T₁ v₁ _).mpr
          ((mem_neighborFinset T v u).mp (Finset.mem_erase.mp hu).2))
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨x, hx⟩ hx_nb ↦ ⟨x,
          Finset.mem_erase.mpr ⟨fun h ↦ hbr.notMem_bridgeReachSet (by subst h; exact hx),
            (mem_neighborFinset T v x).mpr ((mem_neighborFinset T₁ v₁ ⟨x, hx⟩).mp hx_nb)⟩, rfl⟩)
        fun u hu ↦ ?_
      let x : S₁ := ⟨u, hS₁_nb u hu⟩; have hex : e (.inl x) = x.val := rfl
      rw [← (bridgeJoinIsoInduceLeft e {z | z ≠ v₁ ∧ z ≠ x} (fun h ↦ h.1 rfl)
        {w | w ≠ v ∧ w ≠ x.val} fun z ↦ by
        rcases z with w | y
        · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (Sum.inl.inj (e.injective (h.trans hev.symm))),
              fun h ↦ h2 (Sum.inl.inj (e.injective (h.trans hex.symm)))⟩,
            fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 ((congrArg (fun a ↦ e (.inl a)) h).trans hev),
              fun h ↦ h2 ((congrArg (fun a ↦ e (.inl a)) h).trans hex)⟩⟩
        · exact ⟨fun _ ↦ ⟨fun h ↦ hbr.notMem_bridgeReachSet_swap ((congrArg
            (· ∈ S₂) h).mp y.property),
            fun h ↦ Set.disjoint_left.mp hbr.disjoint_bridgeReachSet x.property
              ((congrArg (· ∈ S₂) h).mp y.property)⟩, fun _ ↦ trivial⟩).charpoly_adjMatrix_eq R,
        charpoly_adjMatrix_sum]
    rw [← e.charpoly_adjMatrix_eq R, charpoly_adjMatrix_bridgeJoin, ih hT₁ v₁ hT₁_deg, h_del_v,
      hsum_nb, h_del_vu₀]; ring

private lemma card_ne_singleton {V : Type*} [Fintype V] [DecidableEq V] (c : V) :
    Fintype.card ↑({w : V | w ≠ c} : Set V) = Fintype.card V - 1 := by
  let e : ↑({w : V | w ≠ c} : Set V) ≃ {w : V // ¬ w ∈ ({c} : Finset V)} :=
    ⟨fun ⟨w, hw⟩ ↦ ⟨w, by simpa using hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, by simpa using hw⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_singleton]

/-- Over any commutative ring `R`, for `2 ≤ Fintype.card V`, the monic adjacency characteristic
polynomial of `starGraph c` equals `X ^ (|V| - 2) * (X ^ 2 - (|V| - 1))`. -/
theorem charpoly_adjMatrix_starGraph {V : Type*} [Fintype V] [DecidableEq V] (c : V)
    (R : Type*) [CommRing R] (hV : 2 ≤ Fintype.card V) :
    ((starGraph c).adjMatrix R).charpoly =
      Polynomial.X ^ (Fintype.card V - 2) *
        (Polynomial.X ^ 2 - Polynomial.C ((Fintype.card V - 1 : ℕ) : R)) := by
  classical
  rw [(isTree_starGraph c).charpoly_adjMatrix_eq_sub_sum_neighbors c R]
  have hc₁ : (((starGraph c).induce {w | w ≠ c}).adjMatrix R).charpoly =
      Polynomial.X ^ (Fintype.card V - 1) := by
    rw [show (((starGraph c).induce {w | w ≠ c}).adjMatrix R) =
        ((⊥ : SimpleGraph ↑({w : V | w ≠ c} : Set V)).adjMatrix R) by
      ext i j; simp [starGraph_adj, show i.val ≠ c from i.property, show j.val ≠ c from j.property],
      charpoly_adjMatrix_bot_eq, card_ne_singleton]
  have hc₂ : ∀ u ∈ (starGraph c).neighborFinset c,
      (((starGraph c).induce {w | w ≠ c ∧ w ≠ u}).adjMatrix R).charpoly =
        Polynomial.X ^ (Fintype.card V - 2) := fun u hu ↦ by
    have huc : u ≠ c := ((mem_neighborFinset _ c u).mp hu).ne.symm
    have hcard₂ : Fintype.card ↑({w : V | w ≠ c ∧ w ≠ u} : Set V) = Fintype.card V - 2 := by
      let e : ↑({w : V | w ≠ c ∧ w ≠ u} : Set V) ≃ {w : V // ¬ w ∈ ({c, u} : Finset V)} :=
        ⟨fun ⟨w, hw⟩ ↦ ⟨w, by simpa using hw⟩, fun ⟨w, hw⟩ ↦ ⟨w, by simpa using hw⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_coe,
        Finset.card_pair huc.symm]
    rw [show (((starGraph c).induce {w | w ≠ c ∧ w ≠ u}).adjMatrix R) =
        ((⊥ : SimpleGraph ↑({w : V | w ≠ c ∧ w ≠ u} : Set V)).adjMatrix R) by
      ext i j; simp [starGraph_adj, show i.val ≠ c from i.property.1, show j.val ≠ c from
          j.property.1],
      charpoly_adjMatrix_bot_eq, hcard₂]
  rw [hc₁, Finset.sum_congr rfl hc₂, Finset.sum_const, card_neighborFinset_eq_degree,
    degree_starGraph_center, nsmul_eq_mul, map_natCast,
    show (Polynomial.X : R[X]) ^ (Fintype.card V - 1) = Polynomial.X *
      Polynomial.X ^ (Fintype.card V - 2) by
      rw [← pow_succ', show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega]]; ring

/-- The real adjacency spectral radius of `starGraph c` on any nonempty finite vertex type `V`
equals `√(|V| - 1)`. -/
theorem adjSpectralRadius_starGraph {V : Type*} [Fintype V] [Nonempty V] (c : V)
    [DecidableRel (starGraph c).Adj] :
    (starGraph c).adjSpectralRadius = Real.sqrt ((Fintype.card V : ℝ) - 1) := by
  classical
  let e : starGraph c ≃g completeBipartiteGraph Unit {w : V // w ≠ c} :=
    { toEquiv :=
        { toFun := fun x ↦ if h : x = c then .inl () else .inr ⟨x, h⟩
          invFun := fun y ↦ match y with | .inl () => c | .inr w => w.val
          left_inv := fun x ↦ by by_cases h : x = c <;> simp [h]
          right_inv := fun y ↦ match y with | .inl () => by simp | .inr ⟨w, hw⟩ => by simp [hw] }
      map_rel_iff' := fun {x y} ↦ by
        by_cases hx : x = c <;> by_cases hy : y = c <;> simp [hx, hy, Ne.symm] }
  rw [e.adjSpectralRadius_eq, adjSpectralRadius_completeBipartiteGraph, Fintype.card_unit,
    Nat.cast_one, one_mul, show Fintype.card {w : V // w ≠ c} = Fintype.card V - 1 by
      rw [← card_ne_singleton c]; rfl, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end TreeVertexExpansionAndStars

/-! ### 3. Multi-Leaf Attachment and Lin–Guo Theorem -/

section AttachLeavesAndLinGuo

/-- Attaching `a` pendant leaves at vertex `u` of a simple graph `G`. -/
def attachPendantLeaves {V : Type*} (G : SimpleGraph V) (u : V) (a : ℕ) :
    SimpleGraph (V ⊕ Fin a) where
  Adj x y := match x, y with
    | .inl x₁, .inl y₁ => G.Adj x₁ y₁ | .inl x₁, .inr _ => x₁ = u
    | .inr _, .inl y₁ => y₁ = u | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by cases x with | inl a => exact G.loopless.irrefl a h | inr _ => exact h⟩

/-- Definitional expansion of `SimpleGraph.attachPendantLeaves`. -/
theorem attachPendantLeaves_def {V : Type*} (G : SimpleGraph V) (u : V) (a : ℕ) :
    (G.attachPendantLeaves u a).Adj = fun x y ↦ match x, y with
      | .inl x₁, .inl y₁ => G.Adj x₁ y₁ | .inl x₁, .inr _ => x₁ = u
      | .inr _, .inl y₁ => y₁ = u | .inr _, .inr _ => False := rfl

/-- Decidable adjacency for `SimpleGraph.attachPendantLeaves`. -/
instance instDecidableRelAttachPendantLeavesAdj {V : Type*} (G : SimpleGraph V) (u : V) (a : ℕ)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (G.attachPendantLeaves u a).Adj
  | .inl x₁, .inl y₁ => inferInstanceAs (Decidable (G.Adj x₁ y₁))
  | .inl x₁, .inr _ => inferInstanceAs (Decidable (x₁ = u))
  | .inr _, .inl y₁ => inferInstanceAs (Decidable (y₁ = u)) | .inr _, .inr _ => isFalse id

/-- Adjacency characterization of `SimpleGraph.attachPendantLeaves`. -/
@[simp, grind =]
theorem attachPendantLeaves_adj {V : Type*} (G : SimpleGraph V) (u : V) (a : ℕ) (x y : V ⊕ Fin a) :
    (G.attachPendantLeaves u a).Adj x y ↔ match x, y with
      | .inl x₁, .inl y₁ => G.Adj x₁ y₁ | .inl x₁, .inr _ => x₁ = u
      | .inr _, .inl y₁ => y₁ = u | .inr _, .inr _ => False := Iff.rfl

private def attachLeavesZeroIso {V : Type*} (G : SimpleGraph V) (u : V) :
    G.attachPendantLeaves u 0 ≃g G where
  toEquiv := Equiv.sumEmpty V (Fin 0); map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | i <;> rcases y with _ | j; exacts [by simp, j.elim0, i.elim0, i.elim0]

private def attachLeavesSuccIsoBridgeJoin {V : Type*} (G : SimpleGraph V) (u : V) (a : ℕ) :
    G.attachPendantLeaves u (a + 1) ≃g
      bridgeJoin (G.attachPendantLeaves u a) (⊥ : SimpleGraph Unit) (.inl u) () where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | .inl v => .inl (.inl v)
        | .inr i => if h : i.val < a then .inl (.inr ⟨i.val, h⟩) else .inr ()
      invFun := fun y ↦ match y with
        | .inl (.inl v) => .inl v | .inl (.inr j) => .inr j.castSucc | .inr () => .inr (Fin.last a)
      left_inv := fun x ↦ by
        rcases x with _ | i; · rfl
        · by_cases h : i.val < a
          exacts [by simp [h], by simp [Fin.ext_iff, show i.val = a by omega]]
      right_inv := fun y ↦ by rcases y with (_ | j) | ⟨⟩; exacts [rfl, by simp [j.isLt], by simp] }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | i <;> rcases y with _ | j
    exacts [by simp, by by_cases hj : j.val < a <;> simp [hj],
      by by_cases hi : i.val < a <;> simp [hi],
      by by_cases hi : i.val < a <;> by_cases hj : j.val < a <;> simp [hi, hj]]

/-- Graph isomorphisms transfer `attachLeaves`. -/
def Iso.attachPendantLeaves {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) (a : ℕ) : G.attachPendantLeaves u a ≃g H.attachPendantLeaves (e u) a where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl (Fin a))
  map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | _ <;> rcases y with _ | _ <;> simp [e.map_rel_iff]

@[simp, grind =] theorem Iso.attachPendantLeaves_apply_inl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V) (a : ℕ) (x : V) :
    e.attachPendantLeaves u a (.inl x) = .inl (e x) := rfl

@[simp, grind =] theorem Iso.attachPendantLeaves_apply_inr {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V) (a : ℕ) (i : Fin a) :
    e.attachPendantLeaves u a (.inr i) = .inr i := rfl

/-- Attaching pendant leaves to a connected graph preserves connectedness. -/
theorem Connected.attachPendantLeaves {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (u : V)
    (a : ℕ) : (G.attachPendantLeaves u a).Connected := by
  induction a with
  | zero => exact (attachLeavesZeroIso G u).connected_iff.mpr hG
  | succ a ih =>
    refine (attachLeavesSuccIsoBridgeJoin G u a).connected_iff.mpr ?_
    rw [bridgeJoin_def]; exact ih.sum_sup_edge isTree_bot_unit.connected

/-- Attaching pendant leaves to a tree yields a tree. -/
theorem IsTree.attachPendantLeaves {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u : V) (a : ℕ) :
    (T.attachPendantLeaves u a).IsTree := by
  induction a with
  | zero => exact (attachLeavesZeroIso T u).isTree_iff.mpr hT
  | succ a ih =>
    exact (attachLeavesSuccIsoBridgeJoin T u a).isTree_iff.mpr
      (bridgeJoin_isTree ih isTree_bot_unit (.inl u) ())

private def attachLeavesInduceNeInlIso {V : Type*} (G : SimpleGraph V) (u : V) (a : ℕ) :
    (G.attachPendantLeaves u a).induce {w | w ≠ .inl u} ≃g
      (G.induce {w | w ≠ u}) ⊕g (⊥ : SimpleGraph (Fin a)) where
  toEquiv :=
    { toFun := fun ⟨w, hw⟩ ↦ match w with
        | .inl x => .inl ⟨x, fun h ↦ hw (congrArg Sum.inl h)⟩ | .inr i => .inr i
      invFun := fun y ↦ match y with
        | .inl ⟨x, hx⟩ => ⟨.inl x, fun h ↦ hx (Sum.inl.inj h)⟩ | .inr i => ⟨.inr i, Sum.inr_ne_inl⟩
      left_inv := fun ⟨w, _⟩ ↦ by cases w <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | _ <;> rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨x₁ | _, hx⟩ <;> rcases y with ⟨y₁ | _, hy⟩
    exacts [by simp, by have : x₁ ≠ u := fun h ↦ hx (congrArg Sum.inl h); simp [this],
      by have : y₁ ≠ u := fun h ↦ hy (congrArg Sum.inl h); simp [this], by simp]

/-- Characteristic polynomial of `G.attachPendantLeaves u 0`. -/
theorem charpoly_adjMatrix_attachPendantLeaves_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (R : Type*) [CommRing R] :
    ((G.attachPendantLeaves u 0).adjMatrix R).charpoly = (G.adjMatrix R).charpoly :=
  (attachLeavesZeroIso G u).charpoly_adjMatrix_eq R

/-- Characteristic polynomial formula for attaching `a ≥ 1` pendant leaves at `u`:
`χ(G.attachPendantLeaves u a) = X^a · χ(G) - a · X^(a - 1) · χ(G - u)`. -/
theorem charpoly_adjMatrix_attachPendantLeaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {a : ℕ} (ha : 1 ≤ a) (R : Type*)
    [CommRing R] :
    ((G.attachPendantLeaves u a).adjMatrix R).charpoly =
      Polynomial.X ^ a * (G.adjMatrix R).charpoly -
        (a : R[X]) * Polynomial.X ^ (a - 1) * ((G.induce {w | w ≠ u}).adjMatrix R).charpoly := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hempty : IsEmpty ↑({y : Unit | y ≠ ()} : Set Unit) :=
    ⟨fun ⟨y, hy⟩ ↦ hy (Subsingleton.elim y ())⟩
  induction k with
  | zero =>
    rw [(attachLeavesSuccIsoBridgeJoin G u 0).charpoly_adjMatrix_eq R,
      charpoly_adjMatrix_bridgeJoin, charpoly_adjMatrix_attachPendantLeaves_zero,
      charpoly_adjMatrix_of_unique (⊥ : SimpleGraph Unit) R,
      charpoly_adjMatrix_of_isEmpty ((⊥ : SimpleGraph Unit).induce {y | y ≠ ()}) R,
      (attachLeavesInduceNeInlIso G u 0).charpoly_adjMatrix_eq R, charpoly_adjMatrix_sum,
      charpoly_adjMatrix_of_isEmpty (⊥ : SimpleGraph (Fin 0)) R, mul_one]; simp; ring
  | succ k ih =>
    rw [(attachLeavesSuccIsoBridgeJoin G u (k + 1)).charpoly_adjMatrix_eq R,
      charpoly_adjMatrix_bridgeJoin, ih (by omega),
      charpoly_adjMatrix_of_unique (⊥ : SimpleGraph Unit) R,
      charpoly_adjMatrix_of_isEmpty ((⊥ : SimpleGraph Unit).induce {y | y ≠ ()}) R,
      (attachLeavesInduceNeInlIso G u (k + 1)).charpoly_adjMatrix_eq R, charpoly_adjMatrix_sum,
      charpoly_adjMatrix_bot_eq, Fintype.card_fin, mul_one, show k + 1 + 1 - 1 = k + 1 by omega,
      show ((k + 1 + 1 : ℕ) : R[X]) = k + 2 by push_cast; ring,
      show ((k + 1 : ℕ) : R[X]) = k + 1 by push_cast; ring]
    linear_combination -((k : R[X]) + 1) * ((G.induce {w | w ≠ u}).adjMatrix R).charpoly *
      (by rw [← pow_succ, show k + 1 - 1 + 1 = k + 1 by omega] :
        (Polynomial.X : R[X]) ^ (k + 1 - 1) * Polynomial.X = Polynomial.X ^ (k + 1))

/-- Attaching `a` pendant leaves at `u` and `b` pendant leaves at `v` on `V ⊕ Fin a ⊕ Fin b`. -/
def attachTwoLeaves {V : Type*} (G : SimpleGraph V) (u v : V) (a b : ℕ) :
    SimpleGraph (V ⊕ Fin a ⊕ Fin b) where
  Adj x y := match x, y with
    | .inl x₁, .inl y₁ => G.Adj x₁ y₁ | .inl x₁, .inr (.inl _) => x₁ = u
    | .inr (.inl _), .inl y₁ => y₁ = u | .inl x₁, .inr (.inr _) => x₁ = v
    | .inr (.inr _), .inl y₁ => y₁ = v | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with x₁ | (_ | _); exacts [G.loopless.irrefl x₁ h, h, h]⟩

/-- Definitional expansion of `SimpleGraph.attachTwoLeaves`. -/
theorem attachTwoLeaves_def {V : Type*} (G : SimpleGraph V) (u v : V) (a b : ℕ) :
    (G.attachTwoLeaves u v a b).Adj = fun x y ↦ match x, y with
      | .inl x₁, .inl y₁ => G.Adj x₁ y₁ | .inl x₁, .inr (.inl _) => x₁ = u
      | .inr (.inl _), .inl y₁ => y₁ = u | .inl x₁, .inr (.inr _) => x₁ = v
      | .inr (.inr _), .inl y₁ => y₁ = v | .inr _, .inr _ => False := rfl

/-- Decidable adjacency for `SimpleGraph.attachTwoLeaves`. -/
instance instDecidableRelAttachTwoLeavesAdj {V : Type*} (G : SimpleGraph V) (u v : V) (a b : ℕ)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (G.attachTwoLeaves u v a b).Adj
  | .inl x₁, .inl y₁ => inferInstanceAs (Decidable (G.Adj x₁ y₁))
  | .inl x₁, .inr (.inl _) => inferInstanceAs (Decidable (x₁ = u))
  | .inr (.inl _), .inl y₁ => inferInstanceAs (Decidable (y₁ = u))
  | .inl x₁, .inr (.inr _) => inferInstanceAs (Decidable (x₁ = v))
  | .inr (.inr _), .inl y₁ => inferInstanceAs (Decidable (y₁ = v))
  | .inr (.inl _), .inr (.inl _) => isFalse id | .inr (.inl _), .inr (.inr _) => isFalse id
  | .inr (.inr _), .inr (.inl _) => isFalse id | .inr (.inr _), .inr (.inr _) => isFalse id

/-- Adjacency characterization of `SimpleGraph.attachTwoLeaves`. -/
@[simp, grind =]
theorem attachTwoLeaves_adj {V : Type*} (G : SimpleGraph V) (u v : V) (a b : ℕ)
    (x y : V ⊕ Fin a ⊕ Fin b) :
    (G.attachTwoLeaves u v a b).Adj x y ↔ match x, y with
      | .inl x₁, .inl y₁ => G.Adj x₁ y₁ | .inl x₁, .inr (.inl _) => x₁ = u
      | .inr (.inl _), .inl y₁ => y₁ = u | .inl x₁, .inr (.inr _) => x₁ = v
      | .inr (.inr _), .inl y₁ => y₁ = v | .inr _, .inr _ => False := Iff.rfl

private def attachTwoLeavesIsoAttachLeaves {V : Type*} (G : SimpleGraph V) (u v : V) (a b : ℕ) :
    G.attachTwoLeaves u v a b ≃g (G.attachPendantLeaves u a).attachPendantLeaves (.inl v) b where
  toEquiv := (Equiv.sumAssoc V (Fin a) (Fin b)).symm
  map_rel_iff' := fun {x y} ↦ by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp

/-- Swapping the two attachment vertices and leaf counts in `attachTwoLeaves`. -/
def attachTwoLeavesSymmIso {V : Type*} (G : SimpleGraph V) (u v : V) (a b : ℕ) :
    G.attachTwoLeaves u v a b ≃g G.attachTwoLeaves v u b a where
  toEquiv := Equiv.sumCongr (Equiv.refl V) (Equiv.sumComm (Fin a) (Fin b))
  map_rel_iff' := fun {x y} ↦ by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp

@[simp, grind =] theorem attachTwoLeavesSymmIso_apply_inl {V : Type*} (G : SimpleGraph V)
    (u v : V) (a b : ℕ) (x : V) : G.attachTwoLeavesSymmIso u v a b (.inl x) = .inl x := rfl

/-- When `u = v`, `attachTwoLeaves G u u a b` is isomorphic to `attachPendantLeaves G u (a + b)`. -/
def attachTwoLeavesSelfIso {V : Type*} (G : SimpleGraph V) (u : V) (a b : ℕ) :
    G.attachTwoLeaves u u a b ≃g G.attachPendantLeaves u (a + b) where
  toEquiv := Equiv.sumCongr (Equiv.refl V) finSumFinEquiv
  map_rel_iff' := fun {x y} ↦ by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp

@[simp, grind =] theorem attachTwoLeavesSelfIso_apply_inl {V : Type*} (G : SimpleGraph V) (u : V)
    (a b : ℕ) (x : V) : G.attachTwoLeavesSelfIso u a b (.inl x) = .inl x := rfl

/-- Graph isomorphisms transfer `attachTwoLeaves`. -/
def Iso.attachTwoLeaves {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u v : V) (a b : ℕ) : G.attachTwoLeaves u v a b ≃g H.attachTwoLeaves (e u) (e v) a b where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl (Fin a ⊕ Fin b))
  map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp [e.map_rel_iff]

@[simp, grind =] theorem Iso.attachTwoLeaves_apply_inl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u v : V) (a b : ℕ) (x : V) :
    e.attachTwoLeaves u v a b (.inl x) = .inl (e x) := rfl

/-- Attaching two leaf stars to a connected graph preserves connectedness. -/
theorem Connected.attachTwoLeaves {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) (a b : ℕ) : (G.attachTwoLeaves u v a b).Connected :=
  (attachTwoLeavesIsoAttachLeaves G u v a b).connected_iff.mpr
    ((hG.attachPendantLeaves u a).attachPendantLeaves (.inl v) b)

/-- Attaching two leaf stars to a tree yields a tree. -/
theorem IsTree.attachTwoLeaves {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) (a b : ℕ) : (T.attachTwoLeaves u v a b).IsTree :=
  (attachTwoLeavesIsoAttachLeaves T u v a b).isTree_iff.mpr
    ((hT.attachPendantLeaves u a).attachPendantLeaves (.inl v) b)

private def attachLeavesInduceNeInlOtherIso {V : Type*} (G : SimpleGraph V) {u v : V}
    (huv : u ≠ v) (a : ℕ) :
    (G.attachPendantLeaves u a).induce {w | w ≠ .inl v} ≃g
      (G.induce {w | w ≠ v}).attachPendantLeaves ⟨u, huv⟩ a where
  toEquiv :=
    { toFun := fun ⟨w, hw⟩ ↦ match w with
        | .inl x => .inl ⟨x, fun h ↦ hw (congrArg Sum.inl h)⟩ | .inr i => .inr i
      invFun := fun y ↦ match y with
        | .inl ⟨x, hx⟩ => ⟨.inl x, fun h ↦ hx (Sum.inl.inj h)⟩ | .inr i => ⟨.inr i, Sum.inr_ne_inl⟩
      left_inv := fun ⟨w, _⟩ ↦ by cases w <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | _ <;> rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨_ | _, _⟩ <;> rcases y with ⟨_ | _, _⟩ <;> simp [Subtype.ext_iff]

private def induceComplTwoIso {V : Type*} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    (G.induce {w | w ≠ v}).induce {x | x ≠ (⟨u, huv⟩ : ↑({w : V | w ≠ v} : Set V))} ≃g
      G.induce {w | w ≠ u ∧ w ≠ v} where
  toEquiv :=
    { toFun := fun ⟨⟨x, hxv⟩, hxu⟩ ↦ ⟨x, fun h ↦ hxu (Subtype.ext h), hxv⟩
      invFun := fun ⟨x, hxu, hxv⟩ ↦ ⟨⟨x, hxv⟩, fun h ↦ hxu (congrArg Subtype.val h)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := Iff.rfl

/-- Characteristic polynomial of `G.attachTwoLeaves u v a b` for `u ≠ v` and `1 ≤ a, 1 ≤ b`. -/
theorem charpoly_adjMatrix_attachTwoLeaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (R : Type*) [CommRing R] :
    ((G.attachTwoLeaves u v a b).adjMatrix R).charpoly =
      Polynomial.X ^ (a + b) * (G.adjMatrix R).charpoly -
        (a : R[X]) * Polynomial.X ^ (a + b - 1) * ((G.induce {w | w ≠ u}).adjMatrix R).charpoly -
        (b : R[X]) * Polynomial.X ^ (a + b - 1) * ((G.induce {w | w ≠ v}).adjMatrix R).charpoly +
        (a : R[X]) * (b : R[X]) * Polynomial.X ^ (a + b - 2) *
          ((G.induce {w | w ≠ u ∧ w ≠ v}).adjMatrix R).charpoly := by
  rw [(attachTwoLeavesIsoAttachLeaves G u v a b).charpoly_adjMatrix_eq R,
    charpoly_adjMatrix_attachPendantLeaves (G.attachPendantLeaves u a) (.inl v) hb R,
    charpoly_adjMatrix_attachPendantLeaves G u ha R,
    (attachLeavesInduceNeInlOtherIso G huv a).charpoly_adjMatrix_eq R,
    charpoly_adjMatrix_attachPendantLeaves (G.induce {w | w ≠ v}) ⟨u, huv⟩ ha R,
    (induceComplTwoIso G huv).charpoly_adjMatrix_eq R]
  linear_combination (G.adjMatrix R).charpoly * (by rw [← pow_add, add_comm] :
      (Polynomial.X : R[X]) ^ b * Polynomial.X ^ a = Polynomial.X ^ (a + b)) -
    (a : R[X]) * ((G.induce {w | w ≠ u}).adjMatrix R).charpoly * (by
      rw [← pow_add, show b + (a - 1) = a + b - 1 by omega] :
      (Polynomial.X : R[X]) ^ b * Polynomial.X ^ (a - 1) = Polynomial.X ^ (a + b - 1)) -
    (b : R[X]) * ((G.induce {w | w ≠ v}).adjMatrix R).charpoly * (by
      rw [← pow_add, show b - 1 + a = a + b - 1 by omega] :
      (Polynomial.X : R[X]) ^ (b - 1) * Polynomial.X ^ a = Polynomial.X ^ (a + b - 1)) +
    (a : R[X]) * (b : R[X]) * ((G.induce {w | w ≠ u ∧ w ≠ v}).adjMatrix R).charpoly * (by
      rw [← pow_add, show b - 1 + (a - 1) = a + b - 2 by omega] :
      (Polynomial.X : R[X]) ^ (b - 1) * Polynomial.X ^ (a - 1) = Polynomial.X ^ (a + b - 2))

/-- Symmetry of the characteristic polynomial of `G.attachTwoLeaves u v a b` when
`G - u ≃g G - v`. -/
theorem charpoly_adjMatrix_attachTwoLeaves_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hiso : Nonempty (G.induce {w | w ≠ u} ≃g G.induce {w | w ≠ v}))
    (a b : ℕ) (R : Type*) [CommRing R] :
    ((G.attachTwoLeaves u v a b).adjMatrix R).charpoly =
      ((G.attachTwoLeaves u v b a).adjMatrix R).charpoly := by
  obtain ⟨φ⟩ := hiso; have hchar_uv := φ.charpoly_adjMatrix_eq R
  rcases eq_or_ne u v with rfl | huv
  · let iso : G.attachPendantLeaves u (a + b) ≃g G.attachPendantLeaves u (b + a) :=
      { toEquiv := Equiv.sumCongr (Equiv.refl V) (finCongr (Nat.add_comm a b))
        map_rel_iff' := fun {x y} ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp }
    exact SimpleGraph.Iso.charpoly_adjMatrix_eq (R := R)
      ((G.attachTwoLeavesSelfIso u a b).trans (iso.trans (G.attachTwoLeavesSelfIso u b a).symm))
  · have hzero : ∀ c : ℕ, 1 ≤ c → ((G.attachTwoLeaves u v 0 c).adjMatrix R).charpoly =
        ((G.attachTwoLeaves u v c 0).adjMatrix R).charpoly := fun c hc ↦ by
      rw [SimpleGraph.Iso.charpoly_adjMatrix_eq (R := R)
          ((G.attachTwoLeavesSymmIso u v 0 c).trans
            ((attachTwoLeavesIsoAttachLeaves G v u c 0).trans (attachLeavesZeroIso _ _))),
        SimpleGraph.Iso.charpoly_adjMatrix_eq (R := R)
          ((attachTwoLeavesIsoAttachLeaves G u v c 0).trans (attachLeavesZeroIso _ _)),
        charpoly_adjMatrix_attachPendantLeaves G v hc R,
        charpoly_adjMatrix_attachPendantLeaves G u hc R, hchar_uv]
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
    exacts [rfl, hzero b hb, (hzero a ha).symm, by
      rw [charpoly_adjMatrix_attachTwoLeaves G huv ha hb R,
        charpoly_adjMatrix_attachTwoLeaves G huv hb ha R, hchar_uv, add_comm a b]; ring]

/-- Difference of characteristic polynomials under transferring one leaf from `v` to `u` when
`u ≠ v` and `G - u ≃g G - v`. -/
theorem charpoly_adjMatrix_attachTwoLeaves_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v)
    (hiso : Nonempty (G.induce {w | w ≠ u} ≃g G.induce {w | w ≠ v}))
    {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) (R : Type*) [CommRing R] :
    ((G.attachTwoLeaves u v (a + 1) (b - 1)).adjMatrix R).charpoly -
        ((G.attachTwoLeaves u v a b).adjMatrix R).charpoly =
      -((a - b + 1 : ℕ) : R[X]) * Polynomial.X ^ (a + b - 2) *
        ((G.induce {w | w ≠ u ∧ w ≠ v}).adjMatrix R).charpoly := by
  obtain ⟨φ⟩ := hiso; have hchar_uv := φ.charpoly_adjMatrix_eq R; have ha : 1 ≤ a := hb.trans hba
  have hcab : (a - b + 1 : R[X]) = ((a - b + 1 : ℕ) : R[X]) := by
    rw [Nat.cast_add, Nat.cast_sub hba, Nat.cast_one]
  rcases eq_or_lt_of_le hb with rfl | hb2
  · rw [SimpleGraph.Iso.charpoly_adjMatrix_eq (R := R)
        ((attachTwoLeavesIsoAttachLeaves G u v (a + 1) 0).trans (attachLeavesZeroIso _ _)),
          charpoly_adjMatrix_attachPendantLeaves G u (by omega) R,
      charpoly_adjMatrix_attachTwoLeaves G huv ha hb R, hchar_uv]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, one_mul,
      show a + 1 - 2 = a - 1 by omega, ← hcab]; ring
  · rw [charpoly_adjMatrix_attachTwoLeaves G huv (by omega) (by omega) R,
      charpoly_adjMatrix_attachTwoLeaves G huv ha hb R, hchar_uv,
      show a + 1 + (b - 1) = a + b by omega, Nat.cast_add, Nat.cast_sub hb, Nat.cast_one, ← hcab]
    ring

/-- **Lin–Guo symmetric leaf-transfer theorem (`lemsymm`)**: if `G` is connected, `u ≠ v`,
`G - u ≃g G - v`, and `1 ≤ b ≤ a`, then shifting one pendant leaf from `v` to `u` strictly
increases the adjacency spectral radius. -/
theorem Connected.adjSpectralRadius_attachTwoLeaves_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u v : V} (huv : u ≠ v)
    (hiso : Nonempty (G.induce {w | w ≠ u} ≃g G.induce {w | w ≠ v}))
    {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (G.attachTwoLeaves u v a b).adjSpectralRadius <
      (G.attachTwoLeaves u v (a + 1) (b - 1)).adjSpectralRadius := by
  have : Nonempty V := hG.nonempty
  let G₁ := G.attachTwoLeaves u v a b; let x := G₁.adjSpectralRadius
  have hx_root : ((G₁.adjMatrix ℝ).charpoly).eval x = 0 := by
    rw [show x = G₁.adjSpectralRadius from rfl, adjSpectralRadius_eq_adjEigenvalues_zero]
    exact G₁.eval_charpoly_adjMatrix_adjEigenvalues ⟨0, Fintype.card_pos⟩
  have hx_pos : 0 < x := by
    have : G₁.Adj (.inl u) (.inr (.inl ⟨0, by omega⟩)) := by simp [G₁]
    linarith [adjSpectralRadius_pos_of_adj this]
  let f : G.induce {w | w ≠ u ∧ w ≠ v} →g G₁ :=
    ⟨fun w ↦ .inl w.val, fun {_ _} h ↦ by simpa [G₁] using h⟩
  have hQ_pos : 0 < (((G.induce {w | w ≠ u ∧ w ≠ v}).adjMatrix ℝ).charpoly).eval x :=
    charpoly_induce_pos_of_connected (hG.attachTwoLeaves u v a b) f
      (fun _ _ h ↦ Subtype.ext (Sum.inl.inj h)) fun hsurj ↦ by
      obtain ⟨⟨w, hw⟩, hweq⟩ := hsurj (.inl u); exact hw.1 (Sum.inl.inj hweq)
  have hsub := congrArg (Polynomial.eval x)
    (charpoly_adjMatrix_attachTwoLeaves_sub G huv hiso hb hba ℝ)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X] at hsub
  rw [hx_root, sub_zero] at hsub
  exact adjSpectralRadius_lt_of_eval_charpoly_neg (hsub ▸ mul_neg_of_neg_of_pos (by
    rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
      (pow_pos hx_pos (a + b - 2)))) hQ_pos)

private lemma adjSpectralRadius_attachTwoLeaves_comm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u v : V}
    (hiso : Nonempty (G.induce {w | w ≠ u} ≃g G.induce {w | w ≠ v})) (x y : ℕ) :
    (G.attachTwoLeaves u v x y).adjSpectralRadius =
      (G.attachTwoLeaves u v y x).adjSpectralRadius := by
  have : Nonempty V := hG.nonempty
  exact adjSpectralRadius_eq_of_charpoly_eq (G.charpoly_adjMatrix_attachTwoLeaves_comm hiso x y ℝ)

/-- Iterated Lin–Guo minimality: for `a + b = n`, `(n / 2, (n + 1) / 2)` minimizes the adjacency
spectral radius among all `(a, b)` with `a + b = n`. -/
theorem Connected.adjSpectralRadius_attachTwoLeaves_balanced_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u v : V} (huv : u ≠ v)
    (hiso : Nonempty (G.induce {w | w ≠ u} ≃g G.induce {w | w ≠ v}))
    {a b n : ℕ} (hab : a + b = n) :
    (G.attachTwoLeaves u v (n / 2) ((n + 1) / 2)).adjSpectralRadius ≤
      (G.attachTwoLeaves u v a b).adjSpectralRadius := by
  suffices h : ∀ k a b : ℕ, a + b = n → b ≤ a → a - (n + 1) / 2 = k →
      (G.attachTwoLeaves u v (n / 2) ((n + 1) / 2)).adjSpectralRadius ≤
        (G.attachTwoLeaves u v a b).adjSpectralRadius by
    rcases le_total b a with hba | hab_le; · exact h (a - (n + 1) / 2) a b hab hba rfl
    · rw [adjSpectralRadius_attachTwoLeaves_comm hG hiso a b]
      exact h (b - (n + 1) / 2) b a (by omega) hab_le rfl
  intro k; induction k with
  | zero =>
    intro a b hab hba hk; have ha : a = (n + 1) / 2 := by omega
    have hb : b = n / 2 := by omega
    rw [ha, hb, adjSpectralRadius_attachTwoLeaves_comm hG hiso (n / 2) ((n + 1) / 2)]
  | succ k ih =>
    intro a b hab hba hk
    have hlt := hG.adjSpectralRadius_attachTwoLeaves_lt huv hiso (a := a - 1) (b := b + 1)
      (by omega) (by omega)
    rw [show a - 1 + 1 = a by omega, show b + 1 - 1 = b by omega] at hlt
    exact (ih (a - 1) (b + 1) (by omega) (by omega) (by omega)).trans hlt.le

/-- Strict iterated Lin–Guo minimality: whenever `a + b = n` and `{a, b} ≠ {n / 2, (n + 1) / 2}`,
the balanced attachment has strictly smaller adjacency spectral radius. -/
theorem Connected.adjSpectralRadius_attachTwoLeaves_balanced_lt
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u v : V} (huv : u ≠ v)
    (hiso : Nonempty (G.induce {w | w ≠ u} ≃g G.induce {w | w ≠ v}))
    {a b n : ℕ} (hab : a + b = n)
    (hne : ¬ ((a = n / 2 ∧ b = (n + 1) / 2) ∨ (a = (n + 1) / 2 ∧ b = n / 2))) :
    (G.attachTwoLeaves u v (n / 2) ((n + 1) / 2)).adjSpectralRadius <
      (G.attachTwoLeaves u v a b).adjSpectralRadius := by
  wlog hba : b ≤ a
  · rw [adjSpectralRadius_attachTwoLeaves_comm hG hiso a b]
    exact this hG huv hiso (by omega) (fun h ↦ hne (by tauto)) (by omega)
  have ha_gt : (n + 1) / 2 < a := by by_contra hle; exact hne (Or.inr ⟨by omega, by omega⟩)
  have hstep := hG.adjSpectralRadius_attachTwoLeaves_lt huv hiso (a := a - 1) (b := b + 1)
    (by omega) (by omega)
  rw [show a - 1 + 1 = a by omega, show b + 1 - 1 = b by omega] at hstep
  exact (hG.adjSpectralRadius_attachTwoLeaves_balanced_le huv hiso (by omega)).trans_lt hstep

/-- Sharpness witness for `u ≠ v` in `Connected.adjSpectralRadius_attachTwoLeaves_lt`. -/
theorem exists_attachTwoLeaves_eq_self_adjSpectralRadius_eq :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (u v : Fin 2) (a b : ℕ),
      G.Connected ∧ Nonempty (G.induce {w | w ≠ u} ≃g G.induce {w | w ≠ v}) ∧
      1 ≤ b ∧ b ≤ a ∧
      (G.attachTwoLeaves u v a b).adjSpectralRadius =
        (G.attachTwoLeaves u v (a + 1) (b - 1)).adjSpectralRadius :=
  ⟨pathGraph 2, inferInstance, 0, 0, 1, 1, connected_pathGraph_add_one 1, ⟨Iso.refl⟩,
    le_rfl, le_rfl, Iso.adjSpectralRadius_eq (((pathGraph 2).attachTwoLeavesSelfIso 0 1 1).trans
      ((pathGraph 2).attachTwoLeavesSelfIso 0 2 0).symm)⟩

end AttachLeavesAndLinGuo

/-! ### 4. Chebyshev Casorati Identities, Path-Sprout Attachment, and Li–Feng Theorem -/

section ChebyshevCasoratiAndLiFeng

/-- **Casorati determinant identity** for rescaled Chebyshev polynomials of the second kind:
`S_{s - 1}(X) · S_{t + 1}(X) - S_s(X) · S_t(X) = -S_{t - s}(X)`. -/
theorem chebyshev_S_sub_one_mul_add_one_sub_S_mul (R : Type*) [CommRing R] (s t : ℤ) :
    Polynomial.Chebyshev.S R (s - 1) * Polynomial.Chebyshev.S R (t + 1) -
        Polynomial.Chebyshev.S R s * Polynomial.Chebyshev.S R t =
      -Polynomial.Chebyshev.S R (t - s) := by
  have h := Polynomial.Chebyshev.S_add R (t + 1) (-s - 1)
  rw [show t + 1 + (-s - 1) = t - s by ring, show t + 1 - 1 = t by ring,
    show -s - 1 - 1 = -s - 2 by ring, Polynomial.Chebyshev.S_neg_sub_one,
    Polynomial.Chebyshev.S_neg_sub_two] at h; rw [h]; ring

/-- **Shifted Casorati identity** for rescaled Chebyshev polynomials of the second kind:
`S_{s - 2}(X) · S_{t + 1}(X) - S_s(X) · S_{t - 1}(X) = -X · S_{t - s}(X)`. -/
theorem chebyshev_S_sub_two_mul_add_one_sub_S_mul_sub_one (R : Type*) [CommRing R] (s t : ℤ) :
    Polynomial.Chebyshev.S R (s - 2) * Polynomial.Chebyshev.S R (t + 1) -
        Polynomial.Chebyshev.S R s * Polynomial.Chebyshev.S R (t - 1) =
      -Polynomial.X * Polynomial.Chebyshev.S R (t - s) := by
  have h1 := Polynomial.Chebyshev.S_eq R s; have h2 := Polynomial.Chebyshev.S_sub_one R t
  have h3 := chebyshev_S_sub_one_mul_add_one_sub_S_mul R s t
  have h1' : Polynomial.Chebyshev.S R (s - 2) =
      Polynomial.X * Polynomial.Chebyshev.S R (s - 1) - Polynomial.Chebyshev.S R s := by
    rw [h1]; ring
  rw [h1', h2]; linear_combination Polynomial.X * h3

/-- Attaching a pendant path of `s` new vertices `0 ~ 1 ~ ... ~ s - 1` to vertex `v` of `G`. -/
def attachPath {V : Type*} (G : SimpleGraph V) (v : V) (s : ℕ) : SimpleGraph (V ⊕ Fin s) where
  Adj x y := match x, y with
    | .inl x₁, .inl y₁ => G.Adj x₁ y₁ | .inl x₁, .inr i => x₁ = v ∧ i.val = 0
    | .inr i, .inl y₁ => y₁ = v ∧ i.val = 0 | .inr i, .inr j => (pathGraph s).Adj i j
  symm := ⟨fun x y h ↦ by
    rcases x with _ | _ <;> rcases y with _ | _ <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x₁ | i; exacts [G.loopless.irrefl x₁ h, (pathGraph s).loopless.irrefl i h]⟩

/-- Definitional expansion of `SimpleGraph.attachPath`. -/
theorem attachPath_def {V : Type*} (G : SimpleGraph V) (v : V) (s : ℕ) :
    (G.attachPath v s).Adj = fun x y ↦ match x, y with
      | .inl x₁, .inl y₁ => G.Adj x₁ y₁ | .inl x₁, .inr i => x₁ = v ∧ i.val = 0
      | .inr i, .inl y₁ => y₁ = v ∧ i.val = 0 | .inr i, .inr j => (pathGraph s).Adj i j := rfl

/-- Decidable adjacency for `SimpleGraph.attachPath`. -/
instance instDecidableRelAttachPathAdj {V : Type*} (G : SimpleGraph V) (v : V) (s : ℕ)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (G.attachPath v s).Adj
  | .inl x₁, .inl y₁ => inferInstanceAs (Decidable (G.Adj x₁ y₁))
  | .inl x₁, .inr i => inferInstanceAs (Decidable (x₁ = v ∧ i.val = 0))
  | .inr i, .inl y₁ => inferInstanceAs (Decidable (y₁ = v ∧ i.val = 0))
  | .inr i, .inr j => inferInstanceAs (Decidable ((pathGraph s).Adj i j))

/-- Adjacency characterization of `SimpleGraph.attachPath`. -/
@[simp, grind =]
theorem attachPath_adj {V : Type*} (G : SimpleGraph V) (v : V) (s : ℕ) (x y : V ⊕ Fin s) :
    (G.attachPath v s).Adj x y ↔ match x, y with
      | .inl x₁, .inl y₁ => G.Adj x₁ y₁ | .inl x₁, .inr i => x₁ = v ∧ i.val = 0
      | .inr i, .inl y₁ => y₁ = v ∧ i.val = 0 | .inr i, .inr j => (pathGraph s).Adj i j := Iff.rfl

private def attachPathZeroIso {V : Type*} (G : SimpleGraph V) (v : V) : G.attachPath v 0 ≃g G where
  toEquiv := Equiv.sumEmpty V (Fin 0); map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | i <;> rcases y with _ | j; exacts [by simp, j.elim0, i.elim0, i.elim0]

private def attachPathIsoBridgeJoin {V : Type*} (G : SimpleGraph V) (v : V) {s : ℕ}
    (hs : 1 ≤ s) : G.attachPath v s ≃g bridgeJoin G (pathGraph s) v ⟨0, hs⟩ where
  toEquiv := Equiv.refl (V ⊕ Fin s)
  map_rel_iff' := fun {x y} ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp [Fin.ext_iff]

/-- Graph isomorphisms transfer `attachPath`. -/
def Iso.attachPath {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (s : ℕ) : G.attachPath v s ≃g H.attachPath (e v) s where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl (Fin s))
  map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | _ <;> rcases y with _ | _ <;> simp [e.map_rel_iff]

@[simp, grind =] theorem Iso.attachPath_apply_inl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) (s : ℕ) (x : V) :
    e.attachPath v s (.inl x) = .inl (e x) := rfl

/-- Attaching a pendant path to a connected graph preserves connectedness. -/
theorem Connected.attachPath {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (v : V) (s : ℕ) :
    (G.attachPath v s).Connected := by
  cases s with
  | zero => exact (attachPathZeroIso G v).connected_iff.mpr hG
  | succ s =>
    refine (attachPathIsoBridgeJoin G v (Nat.succ_pos s)).connected_iff.mpr ?_
    rw [bridgeJoin_def]; exact hG.sum_sup_edge (connected_pathGraph_add_one s)

/-- Attaching a pendant path to a tree yields a tree. -/
theorem IsTree.attachPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v : V) (s : ℕ) :
    (T.attachPath v s).IsTree := by
  cases s with
  | zero => exact (attachPathZeroIso T v).isTree_iff.mpr hT
  | succ s =>
    exact (attachPathIsoBridgeJoin T v (Nat.succ_pos s)).isTree_iff.mpr
      (bridgeJoin_isTree hT (isTree_pathGraph_add_one s) v ⟨0, Nat.succ_pos s⟩)

private def pathGraphInduceNeZeroIso {s : ℕ} (hs : 1 ≤ s) :
    (pathGraph s).induce {i : Fin s | i ≠ ⟨0, hs⟩} ≃g pathGraph (s - 1) where
  toEquiv :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i.val - 1, by have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega⟩
      invFun := fun j ↦ ⟨⟨j.val + 1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel
        (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))))
      right_inv := fun _ ↦ Fin.ext rfl }
  map_rel_iff' := fun {i j} ↦ by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.coe_subtype, pathGraph_adj]; omega

private def attachPathInduceNeInlIso {V : Type*} (G : SimpleGraph V) (v : V) (s : ℕ) :
    (G.attachPath v s).induce {w | w ≠ .inl v} ≃g (G.induce {w | w ≠ v}) ⊕g pathGraph s where
  toEquiv :=
    { toFun := fun ⟨w, hw⟩ ↦ match w with
        | .inl x => .inl ⟨x, fun h ↦ hw (congrArg Sum.inl h)⟩ | .inr i => .inr i
      invFun := fun y ↦ match y with
        | .inl ⟨x, hx⟩ => ⟨.inl x, fun h ↦ hx (Sum.inl.inj h)⟩ | .inr i => ⟨.inr i, Sum.inr_ne_inl⟩
      left_inv := fun ⟨w, _⟩ ↦ by cases w <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨_, _⟩ | _ <;> rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨x₁ | _, hx⟩ <;> rcases y with ⟨y₁ | _, hy⟩
    exacts [by simp, by have : x₁ ≠ v := fun h ↦ hx (congrArg Sum.inl h); simp [this],
      by have : y₁ ≠ v := fun h ↦ hy (congrArg Sum.inl h); simp [this], by simp]

/-- Characteristic polynomial of `G.attachPath v s` for all `s : ℕ`:
`χ(G.attachPath v s) = S_s(X) · χ(G) - S_{s - 1}(X) · χ(G - v)`. -/
theorem charpoly_adjMatrix_attachPath {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (s : ℕ) (R : Type*) [CommRing R] :
    ((G.attachPath v s).adjMatrix R).charpoly =
      Polynomial.Chebyshev.S R s * (G.adjMatrix R).charpoly -
        Polynomial.Chebyshev.S R ((s : ℤ) - 1) * ((G.induce {w | w ≠ v}).adjMatrix R).charpoly := by
  cases s with
  | zero => rw [(attachPathZeroIso G v).charpoly_adjMatrix_eq R]; simp
  | succ k =>
    rw [(attachPathIsoBridgeJoin G v (Nat.succ_pos k)).charpoly_adjMatrix_eq R,
      charpoly_adjMatrix_bridgeJoin,
      (pathGraphInduceNeZeroIso (Nat.succ_pos k)).charpoly_adjMatrix_eq R,
      Nat.succ_sub_one, Nat.succ_eq_add_one, charpoly_adjMatrix_pathGraph_eq_chebyshev_S,
      charpoly_adjMatrix_pathGraph_eq_chebyshev_S]
    push_cast; rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring]; ring

/-- Attaching two pendant paths of lengths `s` and `t` to vertex `v` of `G`. -/
def attachTwoPaths {V : Type*} (G : SimpleGraph V) (v : V) (s t : ℕ) :
    SimpleGraph (V ⊕ Fin s ⊕ Fin t) where
  Adj x y := match x, y with
    | .inl x₁, .inl y₁ => G.Adj x₁ y₁
    | .inl x₁, .inr (.inl i) => x₁ = v ∧ i.val = 0 | .inr (.inl i), .inl y₁ => y₁ = v ∧ i.val = 0
    | .inl x₁, .inr (.inr j) => x₁ = v ∧ j.val = 0 | .inr (.inr j), .inl y₁ => y₁ = v ∧ j.val = 0
    | .inr (.inl i₁), .inr (.inl i₂) => (pathGraph s).Adj i₁ i₂
    | .inr (.inr j₁), .inr (.inr j₂) => (pathGraph t).Adj j₁ j₂
    | .inr (.inl _), .inr (.inr _) => False | .inr (.inr _), .inr (.inl _) => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with x₁ | (i | i)
    exacts [G.loopless.irrefl x₁ h, (pathGraph s).loopless.irrefl i h,
      (pathGraph t).loopless.irrefl i h]⟩

/-- Definitional expansion of `SimpleGraph.attachTwoPaths`. -/
theorem attachTwoPaths_def {V : Type*} (G : SimpleGraph V) (v : V) (s t : ℕ) :
    (G.attachTwoPaths v s t).Adj = fun x y ↦ match x, y with
      | .inl x₁, .inl y₁ => G.Adj x₁ y₁
      | .inl x₁, .inr (.inl i) => x₁ = v ∧ i.val = 0 | .inr (.inl i), .inl y₁ => y₁ = v ∧ i.val = 0
      | .inl x₁, .inr (.inr j) => x₁ = v ∧ j.val = 0 | .inr (.inr j), .inl y₁ => y₁ = v ∧ j.val = 0
      | .inr (.inl i₁), .inr (.inl i₂) => (pathGraph s).Adj i₁ i₂
      | .inr (.inr j₁), .inr (.inr j₂) => (pathGraph t).Adj j₁ j₂
      | .inr (.inl _), .inr (.inr _) => False | .inr (.inr _), .inr (.inl _) => False := rfl

/-- Decidable adjacency for `SimpleGraph.attachTwoPaths`. -/
instance instDecidableRelAttachTwoPathsAdj {V : Type*} (G : SimpleGraph V) (v : V) (s t : ℕ)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (G.attachTwoPaths v s t).Adj
  | .inl x₁, .inl y₁ => inferInstanceAs (Decidable (G.Adj x₁ y₁))
  | .inl x₁, .inr (.inl i) => inferInstanceAs (Decidable (x₁ = v ∧ i.val = 0))
  | .inr (.inl i), .inl y₁ => inferInstanceAs (Decidable (y₁ = v ∧ i.val = 0))
  | .inl x₁, .inr (.inr j) => inferInstanceAs (Decidable (x₁ = v ∧ j.val = 0))
  | .inr (.inr j), .inl y₁ => inferInstanceAs (Decidable (y₁ = v ∧ j.val = 0))
  | .inr (.inl i₁), .inr (.inl i₂) => inferInstanceAs (Decidable ((pathGraph s).Adj i₁ i₂))
  | .inr (.inr j₁), .inr (.inr j₂) => inferInstanceAs (Decidable ((pathGraph t).Adj j₁ j₂))
  | .inr (.inl _), .inr (.inr _) => isFalse id | .inr (.inr _), .inr (.inl _) => isFalse id

/-- Adjacency characterization of `SimpleGraph.attachTwoPaths`. -/
@[simp, grind =]
theorem attachTwoPaths_adj {V : Type*} (G : SimpleGraph V) (v : V) (s t : ℕ)
    (x y : V ⊕ Fin s ⊕ Fin t) :
    (G.attachTwoPaths v s t).Adj x y ↔ match x, y with
      | .inl x₁, .inl y₁ => G.Adj x₁ y₁
      | .inl x₁, .inr (.inl i) => x₁ = v ∧ i.val = 0 | .inr (.inl i), .inl y₁ => y₁ = v ∧ i.val = 0
      | .inl x₁, .inr (.inr j) => x₁ = v ∧ j.val = 0 | .inr (.inr j), .inl y₁ => y₁ = v ∧ j.val = 0
      | .inr (.inl i₁), .inr (.inl i₂) => (pathGraph s).Adj i₁ i₂
      | .inr (.inr j₁), .inr (.inr j₂) => (pathGraph t).Adj j₁ j₂
      | .inr (.inl _), .inr (.inr _) => False | .inr (.inr _), .inr (.inl _) => False := Iff.rfl

private def attachTwoPathsIsoAttachPath {V : Type*} (G : SimpleGraph V) (v : V) (s t : ℕ) :
    G.attachTwoPaths v s t ≃g (G.attachPath v s).attachPath (.inl v) t where
  toEquiv := (Equiv.sumAssoc V (Fin s) (Fin t)).symm
  map_rel_iff' := fun {x y} ↦ by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp

/-- Swapping the two attached path lengths in `attachTwoPaths`. -/
def attachTwoPathsSymmIso {V : Type*} (G : SimpleGraph V) (v : V) (s t : ℕ) :
    G.attachTwoPaths v s t ≃g G.attachTwoPaths v t s where
  toEquiv := Equiv.sumCongr (Equiv.refl V) (Equiv.sumComm (Fin s) (Fin t))
  map_rel_iff' := fun {x y} ↦ by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp

@[simp, grind =] theorem attachTwoPathsSymmIso_apply_inl {V : Type*} (G : SimpleGraph V) (v : V)
    (s t : ℕ) (x : V) : G.attachTwoPathsSymmIso v s t (.inl x) = .inl x := rfl

/-- Graph isomorphisms transfer `attachTwoPaths`. -/
def Iso.attachTwoPaths {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (s t : ℕ) : G.attachTwoPaths v s t ≃g H.attachTwoPaths (e v) s t where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl (Fin s ⊕ Fin t))
  map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> simp [e.map_rel_iff]

@[simp, grind =] theorem Iso.attachTwoPaths_apply_inl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (v : V) (s t : ℕ) (x : V) :
    e.attachTwoPaths v s t (.inl x) = .inl (e x) := rfl

/-- Attaching two pendant paths to a connected graph preserves connectedness. -/
theorem Connected.attachTwoPaths {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (v : V)
    (s t : ℕ) : (G.attachTwoPaths v s t).Connected :=
  (attachTwoPathsIsoAttachPath G v s t).connected_iff.mpr
    ((hG.attachPath v s).attachPath (.inl v) t)

/-- Attaching two pendant paths to a tree yields a tree. -/
theorem IsTree.attachTwoPaths {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (v : V) (s t : ℕ) :
    (T.attachTwoPaths v s t).IsTree :=
  (attachTwoPathsIsoAttachPath T v s t).isTree_iff.mpr ((hT.attachPath v s).attachPath (.inl v) t)

/-- Characteristic polynomial of `G.attachTwoPaths v s t` for all `s, t : ℕ`:
`χ(G_{s, t}) = S_s S_t χ(G) - (S_{s - 1} S_t + S_s S_{t - 1}) χ(G - v)`. -/
theorem charpoly_adjMatrix_attachTwoPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (s t : ℕ) (R : Type*) [CommRing R] :
    ((G.attachTwoPaths v s t).adjMatrix R).charpoly =
      Polynomial.Chebyshev.S R s * Polynomial.Chebyshev.S R t * (G.adjMatrix R).charpoly -
        (Polynomial.Chebyshev.S R ((s : ℤ) - 1) * Polynomial.Chebyshev.S R t +
          Polynomial.Chebyshev.S R s * Polynomial.Chebyshev.S R ((t : ℤ) - 1)) *
            ((G.induce {w | w ≠ v}).adjMatrix R).charpoly := by
  rw [(attachTwoPathsIsoAttachPath G v s t).charpoly_adjMatrix_eq R,
    charpoly_adjMatrix_attachPath (G.attachPath v s) (.inl v) t R,
    charpoly_adjMatrix_attachPath G v s R,
    (attachPathInduceNeInlIso G v s).charpoly_adjMatrix_eq R, charpoly_adjMatrix_sum,
    charpoly_adjMatrix_pathGraph_eq_chebyshev_S]; ring

/-- **Path-sprout characteristic polynomial difference**: for `1 ≤ s ≤ t`,
`χ(G.attachTwoPaths v (s - 1) (t + 1)) - χ(G.attachTwoPaths v s t) =`
`S_{t - s}(X) · (X · χ(G - v) - χ(G))`. -/
theorem charpoly_adjMatrix_attachTwoPaths_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    (R : Type*) [CommRing R] :
    ((G.attachTwoPaths v (s - 1) (t + 1)).adjMatrix R).charpoly -
        ((G.attachTwoPaths v s t).adjMatrix R).charpoly =
      Polynomial.Chebyshev.S R ((t - s : ℕ) : ℤ) *
        (Polynomial.X * ((G.induce {w | w ≠ v}).adjMatrix R).charpoly -
          (G.adjMatrix R).charpoly) := by
  rw [charpoly_adjMatrix_attachTwoPaths G v (s - 1) (t + 1) R,
    charpoly_adjMatrix_attachTwoPaths G v s t R,
    show ((s - 1 : ℕ) : ℤ) - 1 = (s : ℤ) - 2 by rw [Nat.cast_sub hs, Nat.cast_one]; ring,
    show ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) by push_cast; ring,
    show ((t - s : ℕ) : ℤ) = (t : ℤ) - (s : ℤ) by rw [Nat.cast_sub hst],
    show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by rw [Nat.cast_sub hs, Nat.cast_one],
    show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 by push_cast; ring]
  linear_combination (G.adjMatrix R).charpoly * chebyshev_S_sub_one_mul_add_one_sub_S_mul R s t -
    ((G.induce {w | w ≠ v}).adjMatrix R).charpoly *
      chebyshev_S_sub_two_mul_add_one_sub_S_mul_sub_one R s t

private lemma schur_eval_pos_of_connected_nontrivial {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V) {x : ℝ}
    (hx : (G.induce {w | w ≠ v}).adjSpectralRadius < x) :
    0 < x * (((G.induce {w | w ≠ v}).adjMatrix ℝ).charpoly).eval x -
      ((G.adjMatrix ℝ).charpoly).eval x := by
  let V' := ↑({w : V | w ≠ v} : Set V); let G' : SimpleGraph V' := G.induce {w | w ≠ v}
  let M : Matrix V V ℝ := x • 1 - G.adjMatrix ℝ; let M' : Matrix V' V' ℝ := x • 1 - G'.adjMatrix ℝ
  have hM'_pos : 0 < M'.det :=
    (eval_charpoly_eq_det G' x).symm ▸ eval_charpoly_pos_of_adjSpectralRadius_lt hx
  let r : V' → ℝ := fun w ↦ if G.Adj v w.val then 1 else 0
  have hr_ne : r ≠ 0 := by
    obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hG v u; cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hvw _ => exact Function.ne_iff.mpr ⟨⟨w, hvw.ne.symm⟩, by simp [r, hvw]⟩
  let y : V' → ℝ := M'⁻¹ *ᵥ r; have hMy : M' *ᵥ y = r := by
    rw [show y = M'⁻¹ *ᵥ r from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M' (isUnit_iff_ne_zero.mpr hM'_pos.ne'), Matrix.one_mulVec]
  have hy_ne : y ≠ 0 := fun hy0 ↦ hr_ne (by rw [← hMy, hy0, Matrix.mulVec_zero])
  have hyM' : ∀ j : V', ∑ i : V', y i * M' i j = r j := fun j ↦ by
    have h1 := congrFun hMy j; simp only [Matrix.mulVec, dotProduct] at h1; rw [← h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; have hsym : M' i j = M' j i := by
      simp [M', Matrix.one_apply, eq_comm, adjMatrix_apply, G', G.adj_comm]
    rw [hsym, mul_comm]
  let eV : Unit ⊕ V' ≃ V :=
    { toFun := fun z ↦ match z with | .inl () => v | .inr w => w.val
      invFun := fun z ↦ if hz : z = v then .inl () else .inr ⟨z, hz⟩
      left_inv := fun z ↦ by
        rcases z with ⟨⟩ | ⟨w, hw⟩
        · simp
        · simp [show w ≠ v from hw]
      right_inv := fun z ↦ by by_cases hz : z = v <;> simp [hz] }
  have hsub : M.submatrix eV eV = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ x)
      (Matrix.of fun _ j ↦ -r j) (Matrix.of fun i _ ↦ -r i) M' := by
    ext (⟨⟩ | i) (⟨⟩ | j); · simp [M, eV]
    · simp [M, eV, r, Matrix.one_apply_ne j.property.symm, adjMatrix_apply]
    · simp [M, eV, r, Matrix.one_apply_ne i.property, adjMatrix_apply, G.adj_comm]
    · rcases eq_or_ne i j with rfl | hij; · simp [M, M', eV]
      · simp [M, M', eV, Matrix.one_apply_ne (fun h ↦ hij (Subtype.ext h)), hij,
          adjMatrix_apply, G']
  let L : Matrix (Unit ⊕ V') (Unit ⊕ V') ℝ := Matrix.fromBlocks 1 (Matrix.of fun _ j ↦ y j) 0 1
  have hLM : L * (M.submatrix eV eV) = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ x - r ⬝ᵥ y) 0
      (Matrix.of fun i _ ↦ -r i) M' := by
    dsimp only [L]; rw [hsub, Matrix.fromBlocks_multiply]; congr 1
    · ext ⟨⟩ ⟨⟩; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_mul, Matrix.mul_apply,
        dotProduct, sub_eq_add_neg, mul_neg]; simp_rw [Finset.sum_neg_distrib, mul_comm (y _) (r _)]
    · ext ⟨⟩ j; simp only [Matrix.add_apply, Matrix.one_mul, Matrix.mul_apply, Matrix.of_apply,
        Matrix.zero_apply]; rw [hyM' j, neg_add_cancel]
    · ext i ⟨⟩; simp
    · ext i j; simp
  have hdet_eq : M.det = (x - r ⬝ᵥ y) * M'.det := by
    have hL_det : L.det = 1 := by simp [L]
    have h1 := congrArg Matrix.det hLM
    have hsub_det : (M.submatrix eV eV).det = M.det :=
      (Matrix.det_reindex_self eV.symm M : (Matrix.reindex eV.symm eV.symm M).det = M.det)
    rw [Matrix.det_mul, hL_det, one_mul, hsub_det, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_unique (Matrix.of fun _ _ : Unit ↦ x - r ⬝ᵥ y)] at h1; exact h1
  have hyy_pos : 0 < y ⬝ᵥ y := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := y)).mpr hy_ne
  have hry_pos : 0 < r ⬝ᵥ y := by
    have hray := G'.adjSpectralRadius_dotProduct_mulVec_le y
    rw [show r ⬝ᵥ y = x * (y ⬝ᵥ y) - y ⬝ᵥ (G'.adjMatrix ℝ *ᵥ y) by
      rw [← hMy, dotProduct_comm]; simp [M', Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec]]
    nlinarith
  rw [eval_charpoly_eq_det G' x, eval_charpoly_eq_det G x]; change 0 < x * M'.det - M.det
  rw [hdet_eq]; nlinarith

/-- **Li–Feng path-sprout theorem (`lemlong`)**: for any connected graph `G` on a nontrivial finite
vertex type `V`, vertex `v : V`, and `1 ≤ s ≤ t`, lengthening the longer path sprout by moving one
vertex from the shorter path sprout strictly decreases the adjacency spectral radius. -/
theorem Connected.adjSpectralRadius_attachTwoPaths_lt {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (v : V) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    (G.attachTwoPaths v (s - 1) (t + 1)).adjSpectralRadius <
      (G.attachTwoPaths v s t).adjSpectralRadius := by
  let G₁ := G.attachTwoPaths v (s - 1) (t + 1); let x := G₁.adjSpectralRadius
  have hG₁ : G₁.Connected := hG.attachTwoPaths v (s - 1) (t + 1)
  have hx_root : ((G₁.adjMatrix ℝ).charpoly).eval x = 0 := by
    rw [show x = G₁.adjSpectralRadius from rfl, adjSpectralRadius_eq_adjEigenvalues_zero]
    exact G₁.eval_charpoly_adjMatrix_adjEigenvalues ⟨0, Fintype.card_pos⟩
  have hGv_lt : (G.induce {w | w ≠ v}).adjSpectralRadius < x := by
    obtain ⟨w₀, hw₀⟩ := exists_ne v; have : Nonempty ↑({w : V | w ≠ v} : Set V) := ⟨⟨w₀, hw₀⟩⟩
    let f : G.induce {w | w ≠ v} →g G₁ :=
        ⟨fun w ↦ .inl w.val, fun {w₁ w₂} h ↦ by simpa [G₁] using h⟩
    refine hG₁.adjSpectralRadius_lt_of_hom_injective_of_not_iso f
      (fun _ _ h ↦ Subtype.ext (Sum.inl.inj h)) fun ⟨hbij, _⟩ ↦ ?_
    obtain ⟨⟨w, hw⟩, hweq⟩ := hbij.2 (.inl v); exact hw (Sum.inl.inj hweq)
  have hschur := schur_eval_pos_of_connected_nontrivial hG v hGv_lt
  have hS_pos : 0 < (Polynomial.Chebyshev.S ℝ ((t - s : ℕ) : ℤ)).eval x := by
    rcases Nat.eq_zero_or_pos (t - s) with h0 | hk
    · rw [h0, Nat.cast_zero, Polynomial.Chebyshev.S_zero, Polynomial.eval_one]; exact zero_lt_one
    · rw [← charpoly_adjMatrix_pathGraph_eq_chebyshev_S ℝ (t - s)]
      let f : pathGraph (t - s) →g G₁ := ⟨fun i ↦ .inr (.inr ⟨i.val, by omega⟩),
        fun {i j} h ↦ by simpa [G₁, pathGraph_adj] using pathGraph_adj.mp h⟩
      refine charpoly_induce_pos_of_connected hG₁ f (fun i j h ↦ ?_) fun hsurj ↦ ?_
      · exact Fin.ext (Fin.mk.inj (Sum.inr.inj (Sum.inr.inj h)))
      · obtain ⟨_, hi⟩ := hsurj (.inl v); cases hi
  have hsub := congrArg (Polynomial.eval x) (charpoly_adjMatrix_attachTwoPaths_sub G v hs hst ℝ)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hsub
  rw [hx_root, zero_sub] at hsub; exact adjSpectralRadius_lt_of_eval_charpoly_neg (by nlinarith)

private def attachTwoPathsBotUnitIsoPathGraph (s t : ℕ) :
    (⊥ : SimpleGraph Unit).attachTwoPaths () s t ≃g pathGraph (s + t + 1) where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | .inl () => ⟨s, by omega⟩
        | .inr (.inl i) => ⟨s - 1 - i.val, by omega⟩ | .inr (.inr j) => ⟨s + 1 + j.val, by omega⟩
      invFun := fun k ↦ if hk1 : k.val < s then .inr (.inl ⟨s - 1 - k.val, by omega⟩)
        else if hk2 : k.val = s then .inl () else .inr (.inr ⟨k.val - (s + 1), by omega⟩)
      left_inv := fun x ↦ by
        rcases x with ⟨⟩ | (⟨i, hi⟩ | ⟨j, hj⟩)
        · simp
        · simp [show s - 1 - i < s by omega, Fin.ext_iff]; omega
        · simp [show ¬ s + 1 + j < s by omega, show ¬ s + 1 + j = s by omega]
      right_inv := fun ⟨k, hk⟩ ↦ by
        by_cases hk1 : k < s
        · simp [hk1, Fin.ext_iff]; omega
        · by_cases hk2 : k = s <;> simp [hk1, hk2, Fin.ext_iff]; omega }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨⟩ | (⟨i, hi⟩ | ⟨j, hj⟩) <;> rcases y with ⟨⟩ | (⟨i', hi'⟩ | ⟨j', hj'⟩) <;>
      simp [pathGraph_adj] <;> omega

/-- Sharpness witness for `[Nontrivial V]` in `Connected.adjSpectralRadius_attachTwoPaths_lt`:
on `Unit`, both configurations are isomorphic to `pathGraph (s + t + 1)`. -/
theorem attachTwoPaths_bot_unit_adjSpectralRadius_eq {s t : ℕ} (hs : 1 ≤ s) :
    ((⊥ : SimpleGraph Unit).attachTwoPaths () (s - 1) (t + 1)).adjSpectralRadius =
      ((⊥ : SimpleGraph Unit).attachTwoPaths () s t).adjSpectralRadius :=
  Iso.adjSpectralRadius_eq ((attachTwoPathsBotUnitIsoPathGraph (s - 1) (t + 1)).trans
    ((pathGraphCongr (by omega : s - 1 + (t + 1) + 1 = s + t + 1)).trans
      (attachTwoPathsBotUnitIsoPathGraph s t).symm))

end ChebyshevCasoratiAndLiFeng

/-! ### 5. Unit-Leaf Corona Characteristic Polynomial, Spectral Radius, and Tree Minimality -/

section CoronaK1Spectrum

/-- Graph isomorphisms transfer `SimpleGraph.coronaK1`. -/
def Iso.coronaK1 {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.coronaK1 ≃g H.coronaK1 where
  toEquiv := Equiv.sumCongr e.toEquiv e.toEquiv; map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | _ <;> rcases y with _ | _ <;> simp [e.map_rel_iff]

@[simp, grind =] theorem Iso.coronaK1_apply_inl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (x : V) : e.coronaK1 (.inl x) = .inl (e x) := rfl

@[simp, grind =] theorem Iso.coronaK1_apply_inr {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (x : V) : e.coronaK1 (.inr x) = .inr (e x) := rfl

private def coronaK1ProjWalkDeleteEdges {V : Type*} {G : SimpleGraph V} {a b : V} :
    ∀ {x y : V ⊕ V}, (G.coronaK1.deleteEdges {s(.inl a, .inl b)}).Walk x y →
      (G.deleteEdges {s(a, b)}).Walk (Sum.elim id id x) (Sum.elim id id y)
  | _, _, .nil => .nil | x, _, .cons (v := z) h p => by
    have ih := coronaK1ProjWalkDeleteEdges p; obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp h
    rcases x with x₁ | x₂ <;> rcases z with z₁ | z₂
    · refine .cons (deleteEdges_adj.mpr ⟨(coronaK1_adj_inl_inl G x₁ z₁).mp hadj, fun heq ↦ hne ?_⟩)
        ih; rw [Set.mem_singleton_iff] at heq ⊢
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]
    · obtain rfl : x₁ = z₂ := (coronaK1_adj_inl_inr G x₁ z₂).mp hadj; exact ih
    · obtain rfl : x₂ = z₁ := (coronaK1_adj_inr_inl G x₂ z₁).mp hadj; exact ih
    · exact (not_coronaK1_adj_inr_inr G x₂ z₂ hadj).elim

/-- The unit-leaf corona `T.coronaK1` of any tree `T` is a tree. -/
theorem IsTree.coronaK1 {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) : T.coronaK1.IsTree := by
  refine ⟨hT.connected.coronaK1, isAcyclic_iff_forall_adj_isBridge.mpr fun x y hadj ↦ ?_⟩
  rcases x with a | a <;> rcases y with b | b
  · exact isBridge_iff.mpr fun ⟨p⟩ ↦ isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp
      hT.isAcyclic ((coronaK1_adj_inl_inl T a b).mp hadj)) ⟨coronaK1ProjWalkDeleteEdges p⟩
  · obtain rfl : a = b := (coronaK1_adj_inl_inr T a b).mp hadj
    refine isBridge_iff.mpr fun ⟨p⟩ ↦ ?_; cases p.reverse with | @cons _ z _ hz _ =>
      obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hz; cases z with
      | inl c =>
        obtain rfl : a = c := (coronaK1_adj_inr_inl T a c).mp h1; exact h2 (by simp [Sym2.eq_swap])
      | inr c => exact not_coronaK1_adj_inr_inr T a c h1
  · obtain rfl : a = b := (coronaK1_adj_inr_inl T a b).mp hadj
    refine isBridge_iff.mpr fun ⟨p⟩ ↦ ?_; cases p with | @cons _ z _ hz _ =>
      obtain ⟨h1, h2⟩ := deleteEdges_adj.mp hz; cases z with
      | inl c => obtain rfl : a = c := (coronaK1_adj_inr_inl T a c).mp h1; exact h2 (by simp)
      | inr c => exact not_coronaK1_adj_inr_inr T a c h1
  · exact (not_coronaK1_adj_inr_inr T a b hadj).elim

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `G.coronaK1`
equals `det ((X^2 - 1) · I - X · A(G))`. -/
theorem charpoly_adjMatrix_coronaK1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (G.coronaK1.adjMatrix R).charpoly = ((Polynomial.X ^ 2 - 1 : R[X]) • (1 : Matrix V V R[X]) -
        (Polynomial.X : R[X]) • (G.adjMatrix R).map Polynomial.C).det := by
  have hcm : (G.coronaK1.adjMatrix R).charmatrix =
      Matrix.fromBlocks (G.adjMatrix R).charmatrix (-1) (-1) ((Polynomial.X : R[X]) • 1) := by
    ext (a | a) (b | b)
    · by_cases hab : a = b
      · subst hab; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hab, adjMatrix_apply]
    · by_cases hab : a = b <;> simp [hab, adjMatrix_apply, Matrix.one_apply_ne]
    · by_cases hab : a = b <;> simp [hab, adjMatrix_apply, Matrix.one_apply_ne]
    · by_cases hab : a = b
      · subst hab; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hab, adjMatrix_apply]
  have hcomm : Commute (-1 : Matrix V V R[X]) ((Polynomial.X : R[X]) • 1) :=
    (Commute.one_left ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]))).neg_left
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_of_commute_bottom hcomm,
    Matrix.mul_smul, Matrix.mul_one, neg_mul_neg, one_mul]
  congr 1; refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]; ring
  · simp [hij]

/-- Over `ℝ`, `(G.coronaK1.adjMatrix ℝ).charpoly` factors over `G.adjEigenvalues` as
`∏ i, (X^2 - λᵢ(G) X - 1)`. -/
theorem charpoly_adjMatrix_coronaK1_eq_prod_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (G.coronaK1.adjMatrix ℝ).charpoly =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X ^ 2 - Polynomial.C (G.adjEigenvalues i) * Polynomial.X - 1) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0 : ℝ)).mono fun x hx ↦ ?_)
  change ((G.coronaK1.adjMatrix ℝ).charpoly).eval x = _; have hx_ne : x ≠ 0 := (hx : 0 < x).ne'
  have hLHS : ((G.coronaK1.adjMatrix ℝ).charpoly).eval x =
      ((x ^ 2 - 1) • (1 : Matrix V V ℝ) - x • G.adjMatrix ℝ).det := by
    rw [charpoly_adjMatrix_coronaK1, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; by_cases hij : i = j
    · simp [hij]
    · simp [hij]; split_ifs <;> simp
  have hmat : (x ^ 2 - 1) • (1 : Matrix V V ℝ) - x • G.adjMatrix ℝ =
      x • ((x - x⁻¹) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]; field_simp
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
        mul_zero, zero_sub]; ring
  rw [hLHS, hmat, Matrix.det_smul, (eval_charpoly_eq_det G (x - x⁻¹)).symm,
    charpoly_adjMatrix_real_eq_prod, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_one]
  rw [show x ^ Fintype.card V = ∏ _ : Fin (Fintype.card V), x by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; field_simp; ring

/-- The real adjacency spectral radius of `G.coronaK1` on any nonempty finite vertex type `V`
equals `(G.adjSpectralRadius + √(G.adjSpectralRadius ^ 2 + 4)) / 2`. -/
theorem adjSpectralRadius_coronaK1 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.coronaK1.adjSpectralRadius =
      (G.adjSpectralRadius + Real.sqrt (G.adjSpectralRadius ^ 2 + 4)) / 2 := by
  let ρ := G.adjSpectralRadius; let r := (ρ + Real.sqrt (ρ ^ 2 + 4)) / 2
  have hr_root : r ^ 2 - ρ * r - 1 = 0 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ ρ ^ 2 + 4 by positivity); dsimp [r]; nlinarith [hsq]
  have hr_mem : r ∈ G.coronaK1.spectrumMultiset := by
    rw [mem_spectrumMultiset_iff_eval_charpoly_eq_zero,
      charpoly_adjMatrix_coronaK1_eq_prod_adjEigenvalues, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, Fintype.card_pos⟩) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_one]
    rw [show G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = ρ from
      (G.adjSpectralRadius_eq_adjEigenvalues_zero).symm]; exact hr_root
  have hr_le : r ≤ G.coronaK1.adjSpectralRadius := by
    rw [spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hr_mem
    obtain ⟨j, _, hj⟩ := hr_mem; exact hj ▸ G.coronaK1.adjEigenvalues_le_adjSpectralRadius j
  let μ := G.coronaK1.adjSpectralRadius
  have hμ_root : ((G.coronaK1.adjMatrix ℝ).charpoly).eval μ = 0 := by
    rw [show μ = G.coronaK1.adjSpectralRadius from rfl, adjSpectralRadius_eq_adjEigenvalues_zero]
    exact G.coronaK1.eval_charpoly_adjMatrix_adjEigenvalues ⟨0, Fintype.card_pos⟩
  rw [charpoly_adjMatrix_coronaK1_eq_prod_adjEigenvalues, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hμ_root; obtain ⟨i, -, hi⟩ := hμ_root
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one] at hi
  have hμ_nonneg := G.coronaK1.adjSpectralRadius_nonneg
  have hi_le : G.adjEigenvalues i ≤ ρ := G.adjEigenvalues_le_adjSpectralRadius i
  have hle_r : μ ≤ r := by
    have hsqrt := Real.le_sqrt_of_sq_le (by nlinarith : (2 * μ - ρ) ^ 2 ≤ ρ ^ 2 + 4)
    dsimp [r]; linarith
  exact le_antisymm hle_r hr_le

/-- Strict monotonicity of the spectral radius under taking the unit-leaf corona `coronaK1`. -/
theorem adjSpectralRadius_coronaK1_lt_iff {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype W] [DecidableEq W] [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.coronaK1.adjSpectralRadius < H.coronaK1.adjSpectralRadius ↔
      G.adjSpectralRadius < H.adjSpectralRadius := by
  rw [adjSpectralRadius_coronaK1, adjSpectralRadius_coronaK1]
  have hG0 := G.adjSpectralRadius_nonneg; have hH0 := H.adjSpectralRadius_nonneg; constructor
  · intro hlt; by_contra hle; push Not at hle
    have := Real.sqrt_le_sqrt (by nlinarith : H.adjSpectralRadius ^ 2 + 4 ≤
      G.adjSpectralRadius ^ 2 + 4); linarith
  · intro hlt; have := Real.sqrt_lt_sqrt (by positivity) (by nlinarith : G.adjSpectralRadius ^ 2 +
      4 < H.adjSpectralRadius ^ 2 + 4); linarith

/-- Among `m`-vertex trees `H`, `(pathGraph m).coronaK1` minimizes the adjacency spectral radius. -/
theorem IsTree.adjSpectralRadius_pathGraph_coronaK1_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.IsTree) :
    (pathGraph (Fintype.card V)).coronaK1.adjSpectralRadius ≤ H.coronaK1.adjSpectralRadius := by
  have : Nonempty V := hH.connected.nonempty
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, Fintype.card_pos⟩⟩
  rw [← not_lt, adjSpectralRadius_coronaK1_lt_iff, not_lt]; exact hH.adjSpectralRadius_pathGraph_le

/-- Equality characterization for `IsTree.adjSpectralRadius_pathGraph_coronaK1_le`: an `m`-vertex
tree `H` attains `(pathGraph m).coronaK1.adjSpectralRadius` if and only if `H ≃g pathGraph m`. -/
theorem IsTree.adjSpectralRadius_coronaK1_eq_pathGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : H.IsTree) :
    H.coronaK1.adjSpectralRadius = (pathGraph (Fintype.card V)).coronaK1.adjSpectralRadius ↔
      Nonempty (H ≃g pathGraph (Fintype.card V)) := by
  have : Nonempty V := hH.connected.nonempty
  have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, Fintype.card_pos⟩⟩
  rw [← hH.adjSpectralRadius_eq_pathGraph_iff_nonempty_iso, le_antisymm_iff, le_antisymm_iff,
    ← not_lt (b := H.coronaK1.adjSpectralRadius),
    ← not_lt (b := (pathGraph _).coronaK1.adjSpectralRadius),
    ← not_lt (b := H.adjSpectralRadius), ← not_lt (b := (pathGraph _).adjSpectralRadius),
    adjSpectralRadius_coronaK1_lt_iff, adjSpectralRadius_coronaK1_lt_iff]

end CoronaK1Spectrum

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete star characteristic polynomial on `Fin 4` (`K_{1,3}`): `X^2 · (X^2 - 3)`. -/
theorem charpoly_adjMatrix_starGraph_fin_four (R : Type*) [CommRing R] :
    ((starGraph (0 : Fin 4)).adjMatrix R).charpoly = Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 3) := by
  rw [charpoly_adjMatrix_starGraph (0 : Fin 4) R (by decide), Fintype.card_fin]
  norm_num [map_ofNat]

/-- Concrete star spectral radius on `Fin 4` (`K_{1,3}`): `√3`. -/
theorem adjSpectralRadius_starGraph_fin_four : (starGraph (0 : Fin 4)).adjSpectralRadius = √3 := by
  rw [adjSpectralRadius_starGraph, Fintype.card_fin]; norm_num

/-- Positive Lin–Guo strict-increase witness on `pathGraph 2`. -/
theorem adjSpectralRadius_attachTwoLeaves_pathGraph_two_lt :
    ((pathGraph 2).attachTwoLeaves 0 1 1 1).adjSpectralRadius <
      ((pathGraph 2).attachTwoLeaves 0 1 2 0).adjSpectralRadius := by
  let φ : (pathGraph 2).induce {w | w ≠ (0 : Fin 2)} ≃g
      (pathGraph 2).induce {w | w ≠ (1 : Fin 2)} :=
    { toEquiv :=
        { toFun := fun ⟨w, _⟩ ↦ ⟨1 - w, by fin_cases w <;> simp_all⟩
          invFun := fun ⟨w, _⟩ ↦ ⟨1 - w, by fin_cases w <;> simp_all⟩
          left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by fin_cases w <;> rfl)
          right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by fin_cases w <;> rfl) }
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
        fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] }
  exact (connected_pathGraph_add_one 1).adjSpectralRadius_attachTwoLeaves_lt (by decide) ⟨φ⟩
    le_rfl le_rfl

/-- Positive Li–Feng strict-decrease witness on `pathGraph 2`. -/
theorem adjSpectralRadius_attachTwoPaths_pathGraph_two_lt :
    ((pathGraph 2).attachTwoPaths 0 0 2).adjSpectralRadius <
      ((pathGraph 2).attachTwoPaths 0 1 1).adjSpectralRadius :=
  (connected_pathGraph.mpr (by decide)).adjSpectralRadius_attachTwoPaths_lt 0 (s := 1) (t := 1)
    le_rfl le_rfl

/-- Positive unit-leaf corona witness comparing `(pathGraph 4).coronaK1` and
`(starGraph (0 : Fin 4)).coronaK1`. -/
theorem adjSpectralRadius_pathGraph_coronaK1_lt_starGraph :
    (pathGraph 4).coronaK1.adjSpectralRadius <
      (starGraph (0 : Fin 4)).coronaK1.adjSpectralRadius := by
  rw [adjSpectralRadius_coronaK1_lt_iff]
  have hle : (pathGraph 4).adjSpectralRadius ≤ (starGraph (0 : Fin 4)).adjSpectralRadius := by
    rw [adjSpectralRadius_pathGraph (by decide)]
    simpa [Fintype.card_fin] using
      (isTree_starGraph (0 : Fin 4)).two_mul_cos_pi_div_le_adjSpectralRadius
  have hne : (starGraph (0 : Fin 4)).adjSpectralRadius ≠ (pathGraph 4).adjSpectralRadius := by
    intro heq; rw [adjSpectralRadius_pathGraph (by decide)] at heq
    obtain ⟨φ⟩ :=
      (isTree_starGraph (0 : Fin 4)).adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso.mp
        (by simpa [Fintype.card_fin] using heq)
    have hdegP : (pathGraph (Fintype.card (Fin 4))).degree (φ 0) ≤ 2 := by
      have : ∀ x : Fin 4, (pathGraph 4).degree x ≤ 2 := fun x ↦ by fin_cases x <;> decide
      exact this (φ 0)
    have hdegS : (starGraph (0 : Fin 4)).degree 0 = 3 := by simp [degree_starGraph_center]
    have hdeg_eq := φ.degree_eq 0; omega
  exact hle.lt_of_ne hne.symm

end Witnesses

end SimpleGraph
