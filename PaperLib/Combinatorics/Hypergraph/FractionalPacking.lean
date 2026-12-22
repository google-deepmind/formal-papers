module

public import PaperLib.Combinatorics.Hypergraph.FractionalDuality

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Incidence-Matrix Agreement, Füredi's Fractional Duality, and `Fin 3` Triangle Benchmark

This module builds on `PaperLib.Combinatorics.Hypergraph.FractionalDuality` to prove exact
agreement between hypergraph fractional linear programs and `{0, 1}` incidence-matrix programs,
establish Füredi's fractional matching–transversal theorem (1981) and fractional
anticlique–set-cover duality under standard Lean axioms, construct the finite-set-family
hypergraph `Hypergraph.ofFinsetFamily`, and verify the integral/fractional duality benchmark on
the `2`-uniform triangle hypergraph on `Fin 3` alongside hypothesis-sharpness witnesses.

## Main declarations

- `Hypergraph.edgeEquivOfRange`, `Hypergraph.vertexEquivOfRange`, `Hypergraph.edgePullback`,
  `Hypergraph.vertexPullback`, `Hypergraph.fracMatchingNum_eq_incidenceMatrix`,
  `Hypergraph.fracVertexCoverNum_eq_incidenceMatrix`,
  `Hypergraph.fracSetCoverNum_eq_incidenceMatrix`,
  `Hypergraph.fracAnticliqueNum_eq_incidenceMatrix`: agreement of hypergraph and incidence-matrix
  fractional LP optima.
- `Hypergraph.exists_isFracMatching_and_isFracVertexCoverOn_eq`,
  `Hypergraph.fracMatchingNum_eq_fracVertexCoverNum`,
  `Hypergraph.exists_isFracMatching_eq_fracMatchingNum`,
  `Hypergraph.exists_isFracVertexCoverOn_eq_fracVertexCoverNum`,
  `Hypergraph.exists_isFracVertexCover_eq_fracVertexCoverNum`: Füredi's theorem (1981) and
  attainment for hypergraph matchings and vertex covers.
- `Hypergraph.exists_isFracAnticlique_and_isFracSetCover_eq`,
  `Hypergraph.fracAnticliqueNum_eq_fracSetCoverNum`,
  `Hypergraph.exists_isFracAnticlique_eq_fracAnticliqueNum`,
  `Hypergraph.exists_isFracSetCover_eq_fracSetCoverNum`,
  `Hypergraph.isFracSetCover_iff_isFracVertexCoverOn_setDual`,
  `Hypergraph.fracSetCoverNum_eq_setDual_fracVertexCoverNum`,
  `Hypergraph.fracAnticliqueNum_eq_setDual_fracMatchingNum`: fractional anticlique–set-cover
  duality and `H.setDual` transposition.
- `Hypergraph.ofFinsetFamily`, `Hypergraph.hasNonemptyEdges_ofFinsetFamily`,
  `Hypergraph.sUnion_edgeSet_ofFinsetFamily_eq`,
  `Hypergraph.one_le_fracAnticliqueNum_ofFinsetFamily`,
  `Hypergraph.IsMatching.ncard_le_fracMatchingNum`,
  `Hypergraph.IsAnticlique.ncard_le_fracAnticliqueNum`: finite-set-family hypergraphs and discrete
  packing lower bounds.
- `Hypergraph.triangleFinThree`, `Hypergraph.triangleFinThree_fractional_benchmark`,
  `Hypergraph.exists_isFracVertexCover_not_isFracVertexCoverOn_fin_three`,
  `Hypergraph.exists_not_hasNonemptyEdges_unbounded_fracMatching_fin_two`,
  `Hypergraph.exists_not_covering_unbounded_fracAnticlique_fin_two`: `Fin 3` benchmark and
  hypothesis-sharpness witnesses.

## References

* Jacek Gulgowski, Paweł Sawicki, *Compactness in Combinatorial Banach Spaces and Beyond*,
  arXiv:2610.09810 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

private lemma indicator_nonneg_aux {α : Type*} (s : Set α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : α) : 0 ≤ s.indicator f x := by
  classical
  rw [Set.indicator_apply]
  split_ifs
  · exact hf x
  · exact le_rfl

private lemma sum_indicator_one_eq_ncard_aux {α : Type*} [Finite α]
    (s : Finset α) (A : Set α) (hA : A ⊆ s) :
    ∑ x ∈ s, A.indicator (1 : α → ℝ) x = (A.ncard : ℝ) := by
  classical
  rw [Set.ncard_eq_toFinset_card A (Set.toFinite A),
    ← Finset.sum_filter_add_sum_filter_not s (· ∈ A)]
  have hz : ∑ x ∈ s.filter (· ∉ A), A.indicator (1 : α → ℝ) x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hx).2 1
  have hf : s.filter (· ∈ A) = (Set.toFinite A).toFinset := by
    ext x; simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA h, h⟩⟩
  have hcongr : ∑ x ∈ s.filter (· ∈ A), A.indicator (1 : α → ℝ) x =
      ∑ _ ∈ (Set.toFinite A).toFinset, (1 : ℝ) :=
    Finset.sum_congr hf fun x hx ↦ Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx) 1
  rw [hz, add_zero, hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]

namespace Hypergraph

section MatrixAgreement

variable {V : Type*}

private lemma sum_univ_eq_sum_toFinset {α β : Type*} [Fintype α]
    (f : α → β) (hf_inj : Function.Injective f) (S : Set β) (hS : S.Finite)
    (hrng : Set.range f = S) (g : β → ℝ) : ∑ i : α, g (f i) = ∑ b ∈ hS.toFinset, g b := by
  classical
  have himg : (Finset.univ : Finset α).image f = hS.toFinset := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.Finite.mem_toFinset, ← hrng,
      Set.mem_range, eq_comm]
  rw [← himg]
  exact (Finset.sum_image (s := (Finset.univ : Finset α)) (f := g) (g := f)
    fun _ _ _ _ h ↦ hf_inj h).symm

private lemma incidenceMatrix_mulVec_eq {n m : ℕ} [Finite V] (H : Hypergraph V)
    {e : Fin m → Set V} (he_inj : Function.Injective e) (he_rng : Set.range e = E(H))
    (v : Fin n → V) (y : Set V → ℝ) (i : Fin n) :
    (incidenceMatrix v e *ᵥ (fun j ↦ y (e j))) i =
      ∑ f ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
        f.indicator (fun _ ↦ y f) (v i) := by
  rw [Matrix.mulVec, dotProduct]
  calc ∑ j : Fin m, incidenceMatrix v e i j * y (e j)
      = ∑ j : Fin m, (e j).indicator (fun _ ↦ y (e j)) (v i) :=
        Finset.sum_congr rfl fun j _ ↦ by
          classical
          by_cases hv : v i ∈ e j
          · simp [incidenceMatrix_apply, hv]
          · simp [incidenceMatrix_apply, hv]
    _ = ∑ f ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
          f.indicator (fun _ ↦ y f) (v i) :=
        sum_univ_eq_sum_toFinset e he_inj E(H) _ he_rng (fun f ↦ f.indicator (fun _ ↦ y f) (v i))

private lemma incidenceMatrix_transpose_mulVec_eq {n m : ℕ} [Finite V] (H : Hypergraph V)
    {v : Fin n → V} (hv_inj : Function.Injective v) (hv_rng : Set.range v = V(H))
    {e : Fin m → Set V} (he_rng : Set.range e = E(H)) (x : V → ℝ) (j : Fin m) :
    ((incidenceMatrix v e)ᵀ *ᵥ (fun i ↦ x (v i))) j = ∑ u ∈ (Set.toFinite (e j)).toFinset, x u := by
  classical
  have hsub : (Set.toFinite (e j)).toFinset ⊆ (Set.toFinite V(H)).toFinset := fun u hu ↦ by
    rw [Set.Finite.mem_toFinset] at hu ⊢
    exact H.mem_vertexSet_of_mem_edgeSet (he_rng ▸ Set.mem_range_self j) hu
  rw [Matrix.mulVec, dotProduct]
  calc ∑ i : Fin n, (incidenceMatrix v e)ᵀ j i * x (v i)
      = ∑ i : Fin n, (e j).indicator (1 : V → ℝ) (v i) * x (v i) := by simp [incidenceMatrix_apply]
    _ = ∑ u ∈ (Set.toFinite V(H)).toFinset, (e j).indicator (1 : V → ℝ) u * x u :=
        sum_univ_eq_sum_toFinset v hv_inj V(H) (Set.toFinite V(H)) hv_rng
          (fun u ↦ (e j).indicator (1 : V → ℝ) u * x u)
    _ = ∑ u ∈ (Set.toFinite V(H)).toFinset, if u ∈ (Set.toFinite (e j)).toFinset then x u else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ e j <;> simp [hu]
    _ = ∑ u ∈ (Set.toFinite (e j)).toFinset, x u := by
        rw [← Finset.sum_filter]; congr 1; ext u
        simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hu ↦ hsub hu

/-- Equivalence between `Fin m` and `E(H)` induced by an injective enumeration `e`. -/
noncomputable def edgeEquivOfRange {m : ℕ} (H : Hypergraph V)
    {e : Fin m → Set V} (he_inj : Function.Injective e) (he_rng : Set.range e = E(H)) :
    Fin m ≃ E(H) :=
  Equiv.ofBijective (fun j ↦ ⟨e j, he_rng ▸ Set.mem_range_self j⟩)
    ⟨fun _ _ h ↦ he_inj (congrArg Subtype.val h), fun f ↦
      let ⟨j, hj⟩ := he_rng.symm.subset f.property; ⟨j, Subtype.ext hj⟩⟩

/-- Equivalence between `Fin n` and `V(H)` induced by an injective enumeration `v`. -/
noncomputable def vertexEquivOfRange {n : ℕ} (H : Hypergraph V)
    {v : Fin n → V} (hv_inj : Function.Injective v) (hv_rng : Set.range v = V(H)) :
    Fin n ≃ V(H) :=
  Equiv.ofBijective (fun i ↦ ⟨v i, hv_rng ▸ Set.mem_range_self i⟩)
    ⟨fun _ _ h ↦ hv_inj (congrArg Subtype.val h), fun u ↦
      let ⟨i, hi⟩ := hv_rng.symm.subset u.property; ⟨i, Subtype.ext hi⟩⟩

/-- Transport a hyperedge-indexed weight vector `y : Fin m → ℝ` to `Set V → ℝ`. -/
noncomputable def edgePullback {m : ℕ} (H : Hypergraph V)
    {e : Fin m → Set V} (he_inj : Function.Injective e) (he_rng : Set.range e = E(H))
    (y : Fin m → ℝ) : Set V → ℝ := by
  classical
  exact fun f ↦ if hf : f ∈ E(H) then y ((edgeEquivOfRange H he_inj he_rng).symm ⟨f, hf⟩) else 0

lemma edgePullback_apply {m : ℕ} (H : Hypergraph V)
    {e : Fin m → Set V} (he_inj : Function.Injective e) (he_rng : Set.range e = E(H))
    (y : Fin m → ℝ) (j : Fin m) : edgePullback H he_inj he_rng y (e j) = y j := by
  classical
  let eE := edgeEquivOfRange H he_inj he_rng
  have hej : e j ∈ E(H) := he_rng ▸ Set.mem_range_self j
  rw [edgePullback, dite_eq_left_of_eq_true (eq_true hej)]
  change y (eE.symm (eE j)) = y j; exact congrArg y (eE.symm_apply_apply j)

/-- Transport a vertex-indexed weight vector `x : Fin n → ℝ` to `V → ℝ`. -/
noncomputable def vertexPullback {n : ℕ} (H : Hypergraph V)
    {v : Fin n → V} (hv_inj : Function.Injective v) (hv_rng : Set.range v = V(H))
    (x : Fin n → ℝ) : V → ℝ := by
  classical
  exact fun u ↦ if hu : u ∈ V(H) then x ((vertexEquivOfRange H hv_inj hv_rng).symm ⟨u, hu⟩) else 0

lemma vertexPullback_apply {n : ℕ} (H : Hypergraph V)
    {v : Fin n → V} (hv_inj : Function.Injective v) (hv_rng : Set.range v = V(H))
    (x : Fin n → ℝ) (i : Fin n) : vertexPullback H hv_inj hv_rng x (v i) = x i := by
  classical
  let eV := vertexEquivOfRange H hv_inj hv_rng
  have hvi : v i ∈ V(H) := hv_rng ▸ Set.mem_range_self i
  rw [vertexPullback, dite_eq_left_of_eq_true (eq_true hvi)]
  change x (eV.symm (eV i)) = x i; exact congrArg x (eV.symm_apply_apply i)

private lemma edgePullback_props {n m : ℕ} [Finite V] (H : Hypergraph V)
    {v : Fin n → V} {e : Fin m → Set V}
    (he_inj : Function.Injective e) (he_rng : Set.range e = E(H)) (y : Fin m → ℝ) :
    let w := edgePullback H he_inj he_rng y
    ((∀ j, 0 ≤ y j) → ∀ f, 0 ≤ w f) ∧ (∀ f ∉ E(H), w f = 0) ∧
      (∀ i, ∑ f ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset,
        f.indicator (fun _ ↦ w f) (v i) = (incidenceMatrix v e *ᵥ y) i) ∧
      (∑ f ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, w f =
        ∑ j : Fin m, y j) := by
  classical
  let w := edgePullback H he_inj he_rng y
  have hw_e := edgePullback_apply H he_inj he_rng y
  refine ⟨fun hy f ↦ by dsimp only [w, edgePullback]; split_ifs <;> [exact hy _; exact le_rfl],
    fun f hf ↦ by dsimp only [w, edgePullback]; exact dite_eq_right_of_eq_false (eq_false hf),
    fun i ↦ ?_, ?_⟩
  · rw [← incidenceMatrix_mulVec_eq H he_inj he_rng v w i]
    exact congrArg (fun fn ↦ (incidenceMatrix v e *ᵥ fn) i) (funext hw_e)
  · rw [← sum_univ_eq_sum_toFinset e he_inj E(H) _ he_rng w]
    exact Finset.sum_congr rfl fun j _ ↦ hw_e j

variable [Fintype V]

private lemma sum_vertex_eval_eq_sum_univ (H : Hypergraph V)
    {n : ℕ} {v : Fin n → V} (hv_inj : Function.Injective v) (hv_rng : Set.range v = V(H))
    {x : V → ℝ} (hx : ∀ u ∉ V(H), x u = 0) : ∑ i : Fin n, x (v i) = ∑ u : V, x u := by
  classical
  rw [sum_univ_eq_sum_toFinset v hv_inj V(H) (Set.toFinite V(H)) hv_rng x,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ (Set.toFinite V(H)).toFinset)]
  have hz : ∑ u ∈ Finset.univ.filter (· ∉ (Set.toFinite V(H)).toFinset), x u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ hx u (by simpa using (Finset.mem_filter.mp hu).2)
  rw [hz, add_zero]; congr 1; ext u; simp

private lemma vertexPullback_props {n m : ℕ} (H : Hypergraph V)
    {v : Fin n → V} (hv_inj : Function.Injective v) (hv_rng : Set.range v = V(H))
    {e : Fin m → Set V} (he_rng : Set.range e = E(H)) (x : Fin n → ℝ) :
    let w := vertexPullback H hv_inj hv_rng x
    ((∀ i, 0 ≤ x i) → ∀ u, 0 ≤ w u) ∧ (∀ u ∉ V(H), w u = 0) ∧
      (∀ j, ∑ u ∈ (Set.toFinite (e j)).toFinset, w u = ((incidenceMatrix v e)ᵀ *ᵥ x) j) ∧
      (∑ u : V, w u = ∑ i : Fin n, x i) := by
  classical
  let w := vertexPullback H hv_inj hv_rng x
  have hw_v := vertexPullback_apply H hv_inj hv_rng x
  have hw_supp : ∀ u ∉ V(H), w u = 0 := fun u hu ↦ by
    dsimp only [w, vertexPullback]; exact dite_eq_right_of_eq_false (eq_false hu)
  refine ⟨fun hx u ↦ by dsimp only [w, vertexPullback]; split_ifs <;> [exact hx _; exact le_rfl],
    hw_supp, fun j ↦ ?_, ?_⟩
  · rw [← incidenceMatrix_transpose_mulVec_eq H hv_inj hv_rng he_rng w j, funext hw_v]
  · rw [← sum_vertex_eval_eq_sum_univ H hv_inj hv_rng hw_supp]
    exact Finset.sum_congr rfl fun i _ ↦ hw_v i

/-- Fractional matching number of `H` agrees with that of any bijective incidence matrix. -/
theorem fracMatchingNum_eq_incidenceMatrix {n m : ℕ} {H : Hypergraph V}
    {v : Fin n → V} (hv_rng : Set.range v = V(H))
    {e : Fin m → Set V} (he_inj : Function.Injective e) (he_rng : Set.range e = E(H)) :
    H.fracMatchingNum = (incidenceMatrix v e).fracMatchingNum := by
  have hsets : {c : ℝ | ∃ w : Set V → ℝ, H.IsFracMatching w ∧ H.fracMatchingCost w = c} =
      {c : ℝ | ∃ y : Fin m → ℝ, (incidenceMatrix v e).IsFracMatching y ∧ ∑ j, y j = c} := by
    ext c; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨w, hw, hc⟩ ↦ ⟨fun j ↦ w (e j), ⟨fun j ↦ hw.1 _, fun i ↦ ?_⟩, ?_⟩,
      fun ⟨y, hy, hc⟩ ↦ ?_⟩
    · rw [incidenceMatrix_mulVec_eq H he_inj he_rng v w i]
      exact hw.2.2 (v i) (hv_rng ▸ Set.mem_range_self i)
    · rw [← hc, fracMatchingCost_def]; exact sum_univ_eq_sum_toFinset e he_inj E(H) _ he_rng w
    · obtain ⟨hn, hs, hm, hcost⟩ := edgePullback_props H (v := v) he_inj he_rng y
      refine ⟨_, ⟨hn hy.1, hs, fun u hu ↦ ?_⟩, hcost.trans hc⟩
      obtain ⟨i, rfl⟩ := hv_rng.symm.subset hu; rw [hm i]; exact hy.2 i
  rw [fracMatchingNum_def, Matrix.fracMatchingNum_def, hsets]

/-- Fractional vertex-cover number of `H` agrees with that of any bijective incidence matrix. -/
theorem fracVertexCoverNum_eq_incidenceMatrix {n m : ℕ} {H : Hypergraph V}
    {v : Fin n → V} (hv_inj : Function.Injective v) (hv_rng : Set.range v = V(H))
    {e : Fin m → Set V} (he_rng : Set.range e = E(H)) :
    H.fracVertexCoverNum = (incidenceMatrix v e).fracVertexCoverNum := by
  have hsets : {c : ℝ | ∃ w : V → ℝ, H.IsFracVertexCoverOn w ∧ fracVertexCoverCost w = c} =
      {c : ℝ | ∃ x : Fin n → ℝ, (incidenceMatrix v e).IsFracVertexCover x ∧ ∑ i, x i = c} := by
    ext c; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨w, hw, hc⟩ ↦ ⟨fun i ↦ w (v i), ⟨fun i ↦ hw.1 _, fun j ↦ ?_⟩, ?_⟩,
      fun ⟨x, hx, hc⟩ ↦ ?_⟩
    · rw [incidenceMatrix_transpose_mulVec_eq H hv_inj hv_rng he_rng w j]
      exact hw.2.2 (e j) (he_rng ▸ Set.mem_range_self j)
    · rw [← hc, fracVertexCoverCost_def]; exact sum_vertex_eval_eq_sum_univ H hv_inj hv_rng hw.2.1
    · obtain ⟨hn, hs, hm, hcost⟩ := vertexPullback_props H hv_inj hv_rng he_rng x
      refine ⟨_, ⟨hn hx.1, hs, fun f hf ↦ ?_⟩, hcost.trans hc⟩
      obtain ⟨j, rfl⟩ := he_rng.symm.subset hf; rw [hm j]; exact hx.2 j
  rw [fracVertexCoverNum_eq_sInf_on, Matrix.fracVertexCoverNum_def, hsets]

/-- Fractional set-cover number of `H` agrees with that of any bijective incidence matrix. -/
theorem fracSetCoverNum_eq_incidenceMatrix {n m : ℕ} {H : Hypergraph V}
    {v : Fin n → V} (hv_rng : Set.range v = V(H))
    {e : Fin m → Set V} (he_inj : Function.Injective e) (he_rng : Set.range e = E(H)) :
    H.fracSetCoverNum = (incidenceMatrix v e).fracSetCoverNum := by
  have hsets : {c : ℝ | ∃ w : Set V → ℝ, H.IsFracSetCover w ∧
      ∑ f ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, w f = c} =
      {c : ℝ | ∃ y : Fin m → ℝ, (incidenceMatrix v e).IsFracSetCover y ∧ ∑ j, y j = c} := by
    ext c; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨w, hw, hc⟩ ↦ ⟨fun j ↦ w (e j), ⟨fun j ↦ hw.1 _, fun i ↦ ?_⟩, ?_⟩,
      fun ⟨y, hy, hc⟩ ↦ ?_⟩
    · rw [incidenceMatrix_mulVec_eq H he_inj he_rng v w i]
      exact hw.2.2 (v i) (hv_rng ▸ Set.mem_range_self i)
    · rw [← hc]; exact sum_univ_eq_sum_toFinset e he_inj E(H) _ he_rng w
    · obtain ⟨hn, hs, hm, hcost⟩ := edgePullback_props H (v := v) he_inj he_rng y
      refine ⟨_, ⟨hn hy.1, hs, fun u hu ↦ ?_⟩, hcost.trans hc⟩
      obtain ⟨i, rfl⟩ := hv_rng.symm.subset hu; rw [hm i]; exact hy.2 i
  rw [fracSetCoverNum_def, Matrix.fracSetCoverNum_def, hsets]

/-- Fractional anticlique number of `H` agrees with that of any bijective incidence matrix. -/
theorem fracAnticliqueNum_eq_incidenceMatrix {n m : ℕ} {H : Hypergraph V}
    {v : Fin n → V} (hv_inj : Function.Injective v) (hv_rng : Set.range v = V(H))
    {e : Fin m → Set V} (he_rng : Set.range e = E(H)) :
    H.fracAnticliqueNum = (incidenceMatrix v e).fracAnticliqueNum := by
  have hsets : {c : ℝ | ∃ w : V → ℝ, H.IsFracAnticlique w ∧ ∑ u : V, w u = c} =
      {c : ℝ | ∃ x : Fin n → ℝ, (incidenceMatrix v e).IsFracAnticlique x ∧ ∑ i, x i = c} := by
    ext c; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨w, hw, hc⟩ ↦ ⟨fun i ↦ w (v i), ⟨fun i ↦ hw.1 _, fun j ↦ ?_⟩, ?_⟩,
      fun ⟨x, hx, hc⟩ ↦ ?_⟩
    · rw [incidenceMatrix_transpose_mulVec_eq H hv_inj hv_rng he_rng w j]
      exact hw.2.2 (e j) (he_rng ▸ Set.mem_range_self j)
    · rw [← hc]; exact sum_vertex_eval_eq_sum_univ H hv_inj hv_rng hw.2.1
    · obtain ⟨hn, hs, hm, hcost⟩ := vertexPullback_props H hv_inj hv_rng he_rng x
      refine ⟨_, ⟨hn hx.1, hs, fun f hf ↦ ?_⟩, hcost.trans hc⟩
      obtain ⟨j, rfl⟩ := he_rng.symm.subset hf; rw [hm j]; exact hx.2 j
  rw [fracAnticliqueNum_def, Matrix.fracAnticliqueNum_def, hsets]

end MatrixAgreement

section StrongDuality

variable {V : Type*}

private lemma exists_inj_range_vertexSet [Finite V] (H : Hypergraph V) :
    ∃ (n : ℕ) (v : Fin n → V), Function.Injective v ∧ Set.range v = V(H) := by
  classical
  let _ : Fintype V(H) := Fintype.ofFinite V(H); let eV := Fintype.equivFin V(H)
  refine ⟨_, fun i ↦ (eV.symm i).val, fun _ _ h ↦ eV.symm.injective (Subtype.ext h), ?_⟩
  ext u; simp only [Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eV.symm i).property, fun hu ↦ ⟨eV ⟨u, hu⟩, by simp⟩⟩

private lemma exists_inj_range_edgeSet [Finite V] (H : Hypergraph V) :
    ∃ (m : ℕ) (e : Fin m → Set V), Function.Injective e ∧ Set.range e = E(H) := by
  classical
  let _ : Fintype E(H) := Fintype.ofFinite E(H); let eE := Fintype.equivFin E(H)
  refine ⟨_, fun j ↦ (eE.symm j).val, fun _ _ h ↦ eE.symm.injective (Subtype.ext h), ?_⟩
  ext f; simp only [Set.mem_range]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eE.symm j).property, fun hf ↦ ⟨eE ⟨f, hf⟩, by simp⟩⟩

variable [Fintype V]

/-- **Füredi's Fractional Matching–Transversal Duality (attainment form).** -/
theorem exists_isFracMatching_and_isFracVertexCoverOn_eq {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) :
    ∃ (wM : Set V → ℝ) (wT : V → ℝ), H.IsFracMatching wM ∧ H.IsFracVertexCoverOn wT ∧
      H.fracMatchingCost wM = H.fracMatchingNum ∧ fracVertexCoverCost wT = H.fracVertexCoverNum ∧
      H.fracMatchingNum = H.fracVertexCoverNum := by
  obtain ⟨n, v, hv_inj, hv_rng⟩ := exists_inj_range_vertexSet H
  obtain ⟨m, e, he_inj, he_rng⟩ := exists_inj_range_edgeSet H
  have hcol_pos : ∀ j : Fin m, 0 < ∑ i : Fin n, incidenceMatrix v e i j := fun j ↦ by
    obtain ⟨u, hu⟩ := hne (e j) (he_rng ▸ Set.mem_range_self j)
    obtain ⟨i, rfl⟩ := hv_rng.symm.subset
      (H.mem_vertexSet_of_mem_edgeSet (he_rng ▸ Set.mem_range_self j) hu)
    exact (zero_lt_one.trans_eq ((incidenceMatrix_apply_eq_one_iff v e i j).mpr hu).symm).trans_le
      (Finset.single_le_sum (fun i' _ ↦ incidenceMatrix_nonneg v e i' j) (Finset.mem_univ i))
  obtain ⟨y, x, hy, hx, hy_eq, hx_eq, hnum_eq⟩ :=
    Matrix.exists_isFracMatching_and_isFracVertexCover_eq_of_feasible
      (Matrix.exists_isFracVertexCover_of_colSum_pos hcol_pos)
  obtain ⟨hMn, hMs, hMm, hMc⟩ := edgePullback_props H (v := v) he_inj he_rng y
  obtain ⟨hTn, hTs, hTm, hTc⟩ := vertexPullback_props H hv_inj hv_rng he_rng x
  refine ⟨_, _, ⟨hMn hy.1, hMs, fun u hu ↦ ?_⟩, ⟨hTn hx.1, hTs, fun f hf ↦ ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hv_rng.symm.subset hu; rw [hMm i]; exact hy.2 i
  · obtain ⟨j, rfl⟩ := he_rng.symm.subset hf; rw [hTm j]; exact hx.2 j
  · rw [fracMatchingCost_def, hMc, hy_eq, fracMatchingNum_eq_incidenceMatrix hv_rng he_inj he_rng]
  · rw [fracVertexCoverCost_def, hTc, hx_eq,
      fracVertexCoverNum_eq_incidenceMatrix hv_inj hv_rng he_rng]
  · rw [fracMatchingNum_eq_incidenceMatrix hv_rng he_inj he_rng,
      fracVertexCoverNum_eq_incidenceMatrix hv_inj hv_rng he_rng]; exact hnum_eq

/-- **Füredi's Fractional Matching–Transversal Theorem (1981).** -/
theorem fracMatchingNum_eq_fracVertexCoverNum {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    H.fracMatchingNum = H.fracVertexCoverNum :=
  (exists_isFracMatching_and_isFracVertexCoverOn_eq hne).choose_spec.choose_spec.2.2.2.2

/-- Attainment of `H.fracMatchingNum` for hypergraphs with nonempty edges. -/
theorem exists_isFracMatching_eq_fracMatchingNum {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    ∃ w : Set V → ℝ, H.IsFracMatching w ∧ H.fracMatchingCost w = H.fracMatchingNum := by
  obtain ⟨wM, _, hwM, _, hc, -, -⟩ := exists_isFracMatching_and_isFracVertexCoverOn_eq hne
  exact ⟨wM, hwM, hc⟩

/-- Attainment of `H.fracVertexCoverNum` by a supported fractional vertex cover. -/
theorem exists_isFracVertexCoverOn_eq_fracVertexCoverNum {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) :
    ∃ w : V → ℝ, H.IsFracVertexCoverOn w ∧ fracVertexCoverCost w = H.fracVertexCoverNum := by
  obtain ⟨_, wT, _, hwT, -, hc, -⟩ := exists_isFracMatching_and_isFracVertexCoverOn_eq hne
  exact ⟨wT, hwT, hc⟩

/-- Attainment of `H.fracVertexCoverNum` by a fractional vertex cover. -/
theorem exists_isFracVertexCover_eq_fracVertexCoverNum {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) :
    ∃ w : V → ℝ, H.IsFracVertexCover w ∧ fracVertexCoverCost w = H.fracVertexCoverNum := by
  obtain ⟨wT, hwT, hc⟩ := exists_isFracVertexCoverOn_eq_fracVertexCoverNum hne
  exact ⟨wT, hwT.isFracVertexCover, hc⟩

/-- **Fractional Anticlique–Set-Cover Duality (attainment form).** -/
theorem exists_isFracAnticlique_and_isFracSetCover_eq {H : Hypergraph V}
    (hcov : ⋃₀ E(H) = V(H)) :
    ∃ (wA : V → ℝ) (wS : Set V → ℝ), H.IsFracAnticlique wA ∧ H.IsFracSetCover wS ∧
      ∑ v : V, wA v = H.fracAnticliqueNum ∧
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, wS e =
        H.fracSetCoverNum ∧
      H.fracAnticliqueNum = H.fracSetCoverNum := by
  obtain ⟨n, v, hv_inj, hv_rng⟩ := exists_inj_range_vertexSet H
  obtain ⟨m, e, he_inj, he_rng⟩ := exists_inj_range_edgeSet H
  have hrow_pos : ∀ i : Fin n, 0 < ∑ j : Fin m, incidenceMatrix v e i j := fun i ↦ by
    obtain ⟨f, hfE, hvf⟩ := Set.mem_sUnion.mp (hcov.symm.subset (hv_rng ▸ Set.mem_range_self i))
    obtain ⟨j, rfl⟩ := he_rng.symm.subset hfE
    exact (zero_lt_one.trans_eq ((incidenceMatrix_apply_eq_one_iff v e i j).mpr hvf).symm).trans_le
      (Finset.single_le_sum (fun j' _ ↦ incidenceMatrix_nonneg v e i j') (Finset.mem_univ j))
  obtain ⟨y₀, hy₀⟩ := Matrix.exists_isFracVertexCover_of_colSum_pos
    (M := (incidenceMatrix v e)ᵀ) hrow_pos
  obtain ⟨x, y, hx, hy, hx_eq, hy_eq, hnum_eq⟩ :=
    Matrix.exists_isFracAnticlique_and_isFracSetCover_eq_of_feasible
      ⟨y₀, (Matrix.isFracVertexCover_transpose_iff _ y₀).mp hy₀⟩
  obtain ⟨hAn, hAs, hAm, hAc⟩ := vertexPullback_props H hv_inj hv_rng he_rng x
  obtain ⟨hSn, hSs, hSm, hSc⟩ := edgePullback_props H (v := v) he_inj he_rng y
  refine ⟨_, _, ⟨hAn hx.1, hAs, fun f hf ↦ ?_⟩, ⟨hSn hy.1, hSs, fun u hu ↦ ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := he_rng.symm.subset hf; rw [hAm j]; exact hx.2 j
  · obtain ⟨i, rfl⟩ := hv_rng.symm.subset hu; rw [hSm i]; exact hy.2 i
  · rw [hAc, hx_eq, fracAnticliqueNum_eq_incidenceMatrix hv_inj hv_rng he_rng]
  · rw [hSc, hy_eq, fracSetCoverNum_eq_incidenceMatrix hv_rng he_inj he_rng]
  · rw [fracAnticliqueNum_eq_incidenceMatrix hv_inj hv_rng he_rng,
      fracSetCoverNum_eq_incidenceMatrix hv_rng he_inj he_rng]; exact hnum_eq

/-- **Fractional Anticlique–Set-Cover Duality.** -/
theorem fracAnticliqueNum_eq_fracSetCoverNum {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H)) :
    H.fracAnticliqueNum = H.fracSetCoverNum :=
  (exists_isFracAnticlique_and_isFracSetCover_eq hcov).choose_spec.choose_spec.2.2.2.2

/-- Attainment of `H.fracAnticliqueNum` when `⋃₀ E(H) = V(H)`. -/
theorem exists_isFracAnticlique_eq_fracAnticliqueNum {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H)) :
    ∃ w : V → ℝ, H.IsFracAnticlique w ∧ ∑ v : V, w v = H.fracAnticliqueNum := by
  obtain ⟨wA, _, hwA, _, hc, -, -⟩ := exists_isFracAnticlique_and_isFracSetCover_eq hcov
  exact ⟨wA, hwA, hc⟩

/-- Attainment of `H.fracSetCoverNum` when `⋃₀ E(H) = V(H)`. -/
theorem exists_isFracSetCover_eq_fracSetCoverNum {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H)) :
    ∃ w : Set V → ℝ, H.IsFracSetCover w ∧
      ∑ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset, w e =
        H.fracSetCoverNum := by
  obtain ⟨_, wS, _, hwS, -, hc, -⟩ := exists_isFracAnticlique_and_isFracSetCover_eq hcov
  exact ⟨wS, hwS, hc⟩

/-- Fractional set covers of `H` coincide with supported fractional vertex covers of `H.setDual`. -/
theorem isFracSetCover_iff_isFracVertexCoverOn_setDual {H : Hypergraph V} {w : Set V → ℝ} :
    H.IsFracSetCover w ↔ H.setDual.IsFracVertexCoverOn w := by
  classical
  let E₀ := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset
  rw [isFracSetCover_iff, isFracVertexCoverOn_iff, setDual_vertexSet]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [setDual_edgeSet, Set.mem_image, forall_exists_index, and_imp]
  have hsum_eq : ∀ v : V, ∑ e ∈ E₀, e.indicator (fun _ ↦ w e) v =
      ∑ e ∈ (Set.toFinite {e ∈ E(H) | v ∈ e}).toFinset, w e := fun v ↦ by
    calc ∑ e ∈ E₀, e.indicator (fun _ ↦ w e) v
        = ∑ e ∈ E₀, if e ∈ (Set.toFinite {e ∈ E(H) | v ∈ e}).toFinset then w e else 0 :=
          Finset.sum_congr rfl fun e he ↦ by
            have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp he
            by_cases hve : v ∈ e <;> simp [heE, hve]
      _ = _ := by
          rw [← Finset.sum_filter]; congr 1; ext e
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, E₀, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  refine ⟨fun hsc f v hv heq ↦ ?_, fun hvc v hv ↦ ?_⟩
  · subst heq
    refine (hsc v hv).trans_eq ?_
    rw [hsum_eq v]
  · rw [hsum_eq v]
    exact hvc {e ∈ E(H) | v ∈ e} v hv rfl

/-- **Fractional set-cover duality with `H.setDual`.** -/
theorem fracSetCoverNum_eq_setDual_fracVertexCoverNum (H : Hypergraph V) :
    H.fracSetCoverNum = H.setDual.fracVertexCoverNum := by
  classical
  let E₀ := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset
  have hsets : {c : ℝ | ∃ w : Set V → ℝ, H.IsFracSetCover w ∧ ∑ e ∈ E₀, w e = c} =
      {c : ℝ | ∃ w : Set V → ℝ, H.setDual.IsFracVertexCoverOn w ∧ fracVertexCoverCost w = c} := by
    ext c; simp only [Set.mem_ofPred_eq]
    have hcost : ∀ w : Set V → ℝ, (∀ e ∉ E(H), w e = 0) →
        fracVertexCoverCost w = ∑ e ∈ E₀, w e := fun w hsupp ↦ by
      rw [fracVertexCoverCost_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E₀)]
      have hz : ∑ e ∈ Finset.univ.filter (· ∉ E₀), w e = 0 :=
        Finset.sum_eq_zero fun e he ↦ hsupp e (by simpa [E₀] using (Finset.mem_filter.mp he).2)
      rw [hz, add_zero]; congr 1; ext e; simp [E₀]
    exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, isFracSetCover_iff_isFracVertexCoverOn_setDual.mp hw,
        (hcost w hw.2.1).trans h⟩,
      fun ⟨w, hw, h⟩ ↦ ⟨w, isFracSetCover_iff_isFracVertexCoverOn_setDual.mpr hw,
        (hcost w hw.2.1).symm.trans h⟩⟩
  rw [fracSetCoverNum_def, fracVertexCoverNum_eq_sInf_on, hsets]

/-- **Fractional anticlique duality with `H.setDual`.** -/
theorem fracAnticliqueNum_eq_setDual_fracMatchingNum {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H)) :
    H.fracAnticliqueNum = H.setDual.fracMatchingNum := by
  rw [fracAnticliqueNum_eq_fracSetCoverNum hcov, fracSetCoverNum_eq_setDual_fracVertexCoverNum,
    fracMatchingNum_eq_fracVertexCoverNum ((setDual_hasNonemptyEdges_iff H).mpr hcov)]

end StrongDuality

section FinsetFamilyAndDiscreteBounds

variable {V : Type*}

/-- The simple hypergraph associated with `C : Finset V` and `ℰ : Set (Finset V)`, with
`V(H) = (C : Set V)` and `E(H) = { (E : Set V) | E ∈ ℰ ∧ E ⊆ C }`. -/
def ofFinsetFamily (C : Finset V) (ℰ : Set (Finset V)) : Hypergraph V where
  vertexSet := (C : Set V)
  edgeSet := (fun E : Finset V ↦ (E : Set V)) '' {E ∈ ℰ | E ⊆ C}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨E, hmem, rfl⟩
    exact Finset.coe_subset.mpr hmem.2

@[simp] theorem ofFinsetFamily_vertexSet (C : Finset V) (ℰ : Set (Finset V)) :
    V(ofFinsetFamily C ℰ) = (C : Set V) := by rfl

theorem ofFinsetFamily_edgeSet (C : Finset V) (ℰ : Set (Finset V)) :
    E(ofFinsetFamily C ℰ) = (fun E : Finset V ↦ (E : Set V)) '' {E ∈ ℰ | E ⊆ C} := by rfl

theorem mem_ofFinsetFamily_edgeSet_iff {C : Finset V} {ℰ : Set (Finset V)} {e : Set V} :
    e ∈ E(ofFinsetFamily C ℰ) ↔ ∃ E ∈ ℰ, E ⊆ C ∧ (E : Set V) = e := by
  simp only [ofFinsetFamily_edgeSet, Set.mem_image, Set.mem_ofPred_eq, and_assoc]

@[simp, grind =]
theorem coe_mem_ofFinsetFamily_edgeSet_iff {C : Finset V} {ℰ : Set (Finset V)} {E : Finset V} :
    (E : Set V) ∈ E(ofFinsetFamily C ℰ) ↔ E ∈ ℰ ∧ E ⊆ C := by
  rw [mem_ofFinsetFamily_edgeSet_iff]
  exact ⟨fun ⟨F, hF, hFC, hFE⟩ ↦ Finset.coe_injective hFE ▸ ⟨hF, hFC⟩,
    fun ⟨hE, hEC⟩ ↦ ⟨E, hE, hEC, rfl⟩⟩

theorem ofFinsetFamily_edgeSet_of_subset (C : Finset V) {ℰ : Set (Finset V)}
    (hsub : ∀ E ∈ ℰ, E ⊆ C) :
    E(ofFinsetFamily C ℰ) = (fun E : Finset V ↦ (E : Set V)) '' ℰ := by
  ext e; simp only [ofFinsetFamily_edgeSet, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨E, hmem, he⟩ ↦ ⟨E, hmem.1, he⟩, fun ⟨E, hE, he⟩ ↦ ⟨E, ⟨hE, hsub E hE⟩, he⟩⟩

theorem hasNonemptyEdges_ofFinsetFamily {C : Finset V} {ℰ : Set (Finset V)}
    (hne : ∀ E ∈ ℰ, E.Nonempty) : (ofFinsetFamily C ℰ).HasNonemptyEdges := by
  rintro _ ⟨E, hmem, rfl⟩
  exact Finset.coe_nonempty.mpr (hne E hmem.1)

theorem sUnion_edgeSet_ofFinsetFamily_eq {C : Finset V} {ℰ : Set (Finset V)}
    (hcov : ∀ v ∈ C, ∃ E ∈ ℰ, E ⊆ C ∧ v ∈ E) :
    ⋃₀ E(ofFinsetFamily C ℰ) = V(ofFinsetFamily C ℰ) := by
  refine Set.Subset.antisymm (ofFinsetFamily C ℰ).sUnion_edgeSet_subset_vertexSet fun v hv ↦ ?_
  obtain ⟨E, hE, hEC, hvE⟩ := hcov v (Finset.mem_coe.mp hv)
  exact Set.mem_sUnion.mpr ⟨(E : Set V), coe_mem_ofFinsetFamily_edgeSet_iff.mpr ⟨hE, hEC⟩, hvE⟩

section FiniteBounds

variable [Fintype V]

/-- Boundedness above of fractional anticlique objectives when `⋃₀ E(H) = V(H)`. -/
theorem bddAbove_fracAnticlique_of_covering {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H)) :
    BddAbove {c : ℝ | ∃ w : V → ℝ, H.IsFracAnticlique w ∧ ∑ v : V, w v = c} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  calc ∑ v : V, w v ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
        by_cases hv : v ∈ V(H)
        · obtain ⟨e, he, hve⟩ := Set.mem_sUnion.mp (hcov.symm.subset hv)
          exact (Finset.single_le_sum (fun u _ ↦ hw.1 u)
            ((Set.Finite.mem_toFinset _).mpr hve)).trans (hw.2.2 e he)
        · rw [hw.2.1 v hv]; exact zero_le_one
    _ = (Fintype.card V : ℝ) := by simp

/-- On a nonempty finite covered ground set `C`, `(ofFinsetFamily C ℰ).fracAnticliqueNum ≥ 1`. -/
theorem one_le_fracAnticliqueNum_ofFinsetFamily {C : Finset V} (hC : C.Nonempty)
    {ℰ : Set (Finset V)} (hcov : ∀ v ∈ C, ∃ E ∈ ℰ, E ⊆ C ∧ v ∈ E) :
    1 ≤ (ofFinsetFamily C ℰ).fracAnticliqueNum := by
  classical
  obtain ⟨v₀, hv₀⟩ := hC
  let w₀ : V → ℝ := ({v₀} : Set V).indicator 1
  have hsum : ∑ v : V, w₀ v = 1 := by
    rw [Finset.sum_eq_single v₀] <;> [simp [w₀]; exact fun v _ hne ↦ Set.indicator_of_notMem hne 1;
      exact fun hmem ↦ False.elim (hmem (Finset.mem_univ v₀))]
  have hw₀ : (ofFinsetFamily C ℰ).IsFracAnticlique w₀ :=
    ⟨indicator_nonneg_aux {v₀} fun _ ↦ zero_le_one,
      fun v hv ↦ Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun h ↦ by
        rw [h] at hv; exact hv (Finset.mem_coe.mpr hv₀)) 1,
      fun _ _ ↦ (Finset.sum_le_univ_sum_of_nonneg
        (indicator_nonneg_aux {v₀} fun _ ↦ zero_le_one)).trans_eq hsum⟩
  rw [← hsum]
  exact le_csSup (bddAbove_fracAnticlique_of_covering (sUnion_edgeSet_ofFinsetFamily_eq hcov))
    ⟨w₀, hw₀, rfl⟩

/-- Every discrete matching has cardinality at most `H.fracMatchingNum` when `∅ ∉ E(H)`. -/
theorem IsMatching.ncard_le_fracMatchingNum {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    {M : Set (Set V)} (hM : H.IsMatching M) : (M.ncard : ℝ) ≤ H.fracMatchingNum := by
  classical
  let E₀ := (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))).toFinset
  let w : Set V → ℝ := M.indicator 1
  have hw : H.IsFracMatching w :=
    ⟨indicator_nonneg_aux M fun _ ↦ zero_le_one,
      fun e he ↦ Set.indicator_of_notMem (fun h ↦ he (hM.1 h)) 1, fun v _ ↦ by
      have hcongr : ∑ e ∈ E₀, e.indicator (fun _ ↦ w e) v =
          ∑ e ∈ E₀, {f ∈ M | v ∈ f}.indicator (1 : Set V → ℝ) e :=
        Finset.sum_congr rfl fun e _ ↦ by
          dsimp only [w]; by_cases hve : v ∈ e <;> by_cases heM : e ∈ M <;> simp [hve, heM]
      rw [hcongr, sum_indicator_one_eq_ncard_aux E₀ {f ∈ M | v ∈ f}
        fun f hf ↦ (Set.Finite.mem_toFinset _).mpr (hM.1 hf.1)]
      have hsub : {f ∈ M | v ∈ f}.Subsingleton := fun e₁ he₁ e₂ he₂ ↦ by
        by_contra hne_e
        exact Set.disjoint_left.mp (hM.2 he₁.1 he₂.1 hne_e) he₁.2 he₂.2
      exact_mod_cast (Set.ncard_le_one (Set.toFinite _)).mpr hsub⟩
  have hcost : H.fracMatchingCost w = (M.ncard : ℝ) := by
    rw [fracMatchingCost_def]
    exact sum_indicator_one_eq_ncard_aux E₀ M fun e he ↦ (Set.Finite.mem_toFinset _).mpr (hM.1 he)
  have hbdd :
      BddAbove {c : ℝ | ∃ w' : Set V → ℝ, H.IsFracMatching w' ∧ H.fracMatchingCost w' = c} :=
    ⟨(Fintype.card V : ℝ), fun _ ⟨w', hw', hc⟩ ↦ by
      have hcov1 : H.IsFracVertexCover (fun _ ↦ 1) :=
        isFracVertexCover_iff_sum_toFinset.mpr ⟨fun _ ↦ zero_le_one, fun e he ↦ by
          obtain ⟨u, hu⟩ := hne e he
          exact (show (1 : ℝ) ≤ (1 : V → ℝ) u from le_rfl).trans
            (Finset.single_le_sum (fun _ _ ↦ zero_le_one) ((Set.Finite.mem_toFinset _).mpr hu))⟩
      exact hc ▸ (by simpa [fracVertexCoverCost_def] using
        hw'.fracMatchingCost_le_fracVertexCoverCost hcov1)⟩
  rw [fracMatchingNum_def]
  exact hcost ▸ le_csSup hbdd ⟨w, hw, rfl⟩

/-- Every discrete anticlique has cardinality at most `H.fracAnticliqueNum` when
`⋃₀ E(H) = V(H)`. -/
theorem IsAnticlique.ncard_le_fracAnticliqueNum {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H))
    {S : Set V} (hS : H.IsAnticlique S) : (S.ncard : ℝ) ≤ H.fracAnticliqueNum := by
  classical
  let w : V → ℝ := S.indicator 1
  have hw : H.IsFracAnticlique w :=
    ⟨indicator_nonneg_aux S fun _ ↦ zero_le_one,
      fun v hv ↦ Set.indicator_of_notMem (fun hvS ↦ hv (hS.1 hvS)) 1, fun e he ↦ by
      have hcongr : ∑ v ∈ (Set.toFinite e).toFinset, w v =
          ∑ v ∈ (Set.toFinite e).toFinset, (e ∩ S).indicator (1 : V → ℝ) v :=
        Finset.sum_congr rfl fun v hv ↦ by
          have hve : v ∈ e := (Set.Finite.mem_toFinset _).mp hv
          dsimp only [w]; by_cases hvS : v ∈ S <;> simp [hve, hvS]
      rw [hcongr, sum_indicator_one_eq_ncard_aux _ (e ∩ S)
        fun v hv ↦ (Set.Finite.mem_toFinset _).mpr hv.1]
      exact_mod_cast (Set.ncard_le_one (Set.toFinite (e ∩ S))).mpr (hS.2 e he)⟩
  have hsum : ∑ v : V, w v = (S.ncard : ℝ) := by
    rw [← sum_indicator_one_eq_ncard_aux Finset.univ S (by simp)]
  rw [← hsum]; exact le_csSup (bddAbove_fracAnticlique_of_covering hcov) ⟨w, hw, rfl⟩

end FiniteBounds

end FinsetFamilyAndDiscreteBounds

section BenchmarkAndSharpness

/-- The complete `2`-uniform triangle hypergraph on `Fin 3`. -/
def triangleFinThree : Hypergraph (Fin 3) :=
  ofFinsetFamily Finset.univ {B : Finset (Fin 3) | B ⊆ Finset.univ ∧ B.card = 2}

@[simp] theorem triangleFinThree_vertexSet : V(triangleFinThree) = Set.univ := by
  simp [triangleFinThree]

@[simp] theorem triangleFinThree_edgeSet :
    E(triangleFinThree) = {{0, 1}, {1, 2}, {0, 2}} := by
  ext e
  simp only [triangleFinThree, mem_ofFinsetFamily_edgeSet_iff, Set.mem_ofPred_eq,
    Finset.subset_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hB
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inl (by ext z; fin_cases z <;> simp)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (by ext z; fin_cases z <;> simp))
    · exact Or.inr (Or.inl (by ext z; fin_cases z <;> simp))
    · exact absurd rfl hxy
  · rintro (rfl | rfl | rfl) <;>
      [exact ⟨{0, 1}, by decide, by simp⟩; exact ⟨{1, 2}, by decide, by simp⟩;
       exact ⟨{0, 2}, by decide, by simp⟩]

private lemma hasNonemptyEdges_triangleFinThree : triangleFinThree.HasNonemptyEdges := by
  rintro e he; rw [triangleFinThree_edgeSet] at he
  rcases he with rfl | rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]

private lemma sUnion_edgeSet_triangleFinThree : ⋃₀ E(triangleFinThree) = V(triangleFinThree) := by
  rw [triangleFinThree_vertexSet]; refine Set.Subset.antisymm (Set.subset_univ _) fun v _ ↦ ?_
  fin_cases v <;> [exact Set.mem_sUnion.mpr ⟨{0, 1}, by simp, by simp⟩;
    exact Set.mem_sUnion.mpr ⟨{0, 1}, by simp, by simp⟩;
    exact Set.mem_sUnion.mpr ⟨{1, 2}, by simp, by simp⟩]

private lemma sum_edgeFinset_triangleFinThree (g : Set (Fin 3) → ℝ) :
    ∑ e ∈ (triangleFinThree.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).toFinset, g e =
      g {0, 1} + (g {1, 2} + g {0, 2}) := by
  have hE0 : (triangleFinThree.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).toFinset =
      ({({0, 1} : Set (Fin 3)), {1, 2}, {0, 2}} : Finset (Set (Fin 3))) := by
    ext e; simp [triangleFinThree_edgeSet]
  have h01_12 : ({0, 1} : Set (Fin 3)) ≠ {1, 2} := fun h ↦ by
    have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) :=
      h ▸ (by simp : (0 : Fin 3) ∈ ({0, 1} : Set _))
    simp at h0
  have h01_02 : ({0, 1} : Set (Fin 3)) ≠ {0, 2} := fun h ↦ by
    have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
      h ▸ (by simp : (1 : Fin 3) ∈ ({0, 1} : Set _))
    simp at h1
  have h12_02 : ({1, 2} : Set (Fin 3)) ≠ {0, 2} := fun h ↦ by
    have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
      h ▸ (by simp : (1 : Fin 3) ∈ ({1, 2} : Set _))
    simp at h1
  rw [hE0, Finset.sum_insert (by simp [h01_12, h01_02]),
    Finset.sum_insert (by simp [h12_02]), Finset.sum_singleton]

private lemma sum_pair_half_eq_one {a b : Fin 3} (hab : a ≠ b) :
    ∑ _ ∈ (Set.toFinite ({a, b} : Set (Fin 3))).toFinset, (1 / 2 : ℝ) = 1 := by
  have hs : (Set.toFinite ({a, b} : Set (Fin 3))).toFinset = {a, b} := by ext x; simp
  rw [hs, Finset.sum_pair hab]; norm_num

@[simp] theorem matchingNum_triangleFinThree : triangleFinThree.matchingNum = 1 := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨M, hM, rfl⟩
    refine Set.encard_le_one_iff_subsingleton.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    by_contra hne
    have hdisj := hM.2 he₁ he₂ hne
    have h1 := hM.1 he₁; have h2 := hM.1 he₂; rw [triangleFinThree_edgeSet] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    · exact hne rfl
    · exact Set.disjoint_left.mp hdisj (by simp : (1 : Fin 3) ∈ ({0, 1} : Set _)) (by simp)
    · exact Set.disjoint_left.mp hdisj (by simp : (0 : Fin 3) ∈ ({0, 1} : Set _)) (by simp)
    · exact Set.disjoint_left.mp hdisj (by simp : (1 : Fin 3) ∈ ({1, 2} : Set _)) (by simp)
    · exact hne rfl
    · exact Set.disjoint_left.mp hdisj (by simp : (2 : Fin 3) ∈ ({1, 2} : Set _)) (by simp)
    · exact Set.disjoint_left.mp hdisj (by simp : (0 : Fin 3) ∈ ({0, 2} : Set _)) (by simp)
    · exact Set.disjoint_left.mp hdisj (by simp : (2 : Fin 3) ∈ ({0, 2} : Set _)) (by simp)
    · exact hne rfl
  · have hM : triangleFinThree.IsMatching {{0, 1}} :=
      ⟨Set.singleton_subset_iff.mpr (by simp), Set.pairwise_singleton _ _⟩
    simpa using hM.encard_le_matchingNum

@[simp] theorem vertexCoverNum_triangleFinThree : triangleFinThree.vertexCoverNum = 2 := by
  refine le_antisymm ?_ ?_
  · have hcov : triangleFinThree.IsVertexCover {0, 1} := by
      rw [isVertexCover_iff, triangleFinThree_edgeSet]
      rintro e (rfl | rfl | rfl) <;>
        [exact ⟨0, by simp, by simp⟩; exact ⟨1, by simp, by simp⟩; exact ⟨0, by simp, by simp⟩]
    exact (Set.encard_pair (by decide) : ({0, 1} : Set (Fin 3)).encard = 2) ▸
      hcov.vertexCoverNum_le_encard
  · refine le_sInf fun _ ⟨T, hT, hm⟩ ↦ hm ▸ ?_
    by_contra! hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    have hk1 : k ≤ 1 := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hk.symm ▸ hlt))
    rcases Set.Subsingleton.eq_empty_or_singleton
        (Set.encard_le_one_iff_subsingleton.mp (hk ▸ Nat.cast_le.mpr hk1)) with rfl | ⟨v, rfl⟩
    · obtain ⟨_, -, hx⟩ := hT {0, 1} (by simp); exact hx
    · fin_cases v
      · obtain ⟨x, hx, h0⟩ := hT {1, 2} (by simp)
        rw [Set.mem_singleton_iff.mp h0] at hx; simp at hx
      · obtain ⟨x, hx, h1⟩ := hT {0, 2} (by simp)
        rw [Set.mem_singleton_iff.mp h1] at hx; simp at hx
      · obtain ⟨x, hx, h2⟩ := hT {0, 1} (by simp)
        rw [Set.mem_singleton_iff.mp h2] at hx; simp at hx

@[simp] theorem fracMatchingNum_triangleFinThree : triangleFinThree.fracMatchingNum = 3 / 2 := by
  classical
  let wM : Set (Fin 3) → ℝ := E(triangleFinThree).indicator fun _ ↦ (1 / 2 : ℝ)
  have hM_feas : triangleFinThree.IsFracMatching wM := by
    refine ⟨indicator_nonneg_aux E(triangleFinThree) fun _ ↦ by norm_num,
      fun e he ↦ Set.indicator_of_notMem he _, fun v _ ↦ ?_⟩
    rw [sum_edgeFinset_triangleFinThree]; fin_cases v <;> simp [wM] <;> norm_num
  have hM_cost : triangleFinThree.fracMatchingCost wM = 3 / 2 := by
    rw [fracMatchingCost_def, sum_edgeFinset_triangleFinThree]; simp [wM]; norm_num
  have hT_feas : triangleFinThree.IsFracVertexCover (fun _ ↦ (1 / 2 : ℝ)) :=
    isFracVertexCover_iff_sum_toFinset.mpr ⟨fun _ ↦ by norm_num, fun e he ↦ by
      rw [triangleFinThree_edgeSet] at he
      rcases he with rfl | rfl | rfl <;> exact (sum_pair_half_eq_one (by decide)).ge⟩
  have hT_cost : fracVertexCoverCost (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) = 3 / 2 := by
    rw [fracVertexCoverCost_def, Fin.sum_univ_three]; norm_num
  have hbdd : BddAbove {c : ℝ | ∃ w : Set (Fin 3) → ℝ,
      triangleFinThree.IsFracMatching w ∧ triangleFinThree.fracMatchingCost w = c} :=
    ⟨3 / 2, fun _ ⟨w, hw, hc⟩ ↦ hc ▸ hT_cost ▸ hw.fracMatchingCost_le_fracVertexCoverCost hT_feas⟩
  have hle : 3 / 2 ≤ triangleFinThree.fracMatchingNum := hM_cost ▸ le_csSup hbdd ⟨_, hM_feas, rfl⟩
  have hge : triangleFinThree.fracVertexCoverNum ≤ 3 / 2 :=
    hT_cost ▸ csInf_le ⟨0, fun _ ⟨_, hw, hc⟩ ↦ hc ▸ hw.fracVertexCoverCost_nonneg⟩ ⟨_, hT_feas, rfl⟩
  rw [fracMatchingNum_eq_fracVertexCoverNum hasNonemptyEdges_triangleFinThree] at hle ⊢
  exact le_antisymm hge hle

@[simp] theorem fracVertexCoverNum_triangleFinThree :
    triangleFinThree.fracVertexCoverNum = 3 / 2 := by
  rw [← fracMatchingNum_eq_fracVertexCoverNum hasNonemptyEdges_triangleFinThree,
    fracMatchingNum_triangleFinThree]

@[simp] theorem fracAnticliqueNum_triangleFinThree :
    triangleFinThree.fracAnticliqueNum = 3 / 2 := by
  classical
  let wA : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hwA : triangleFinThree.IsFracAnticlique wA :=
    ⟨fun _ ↦ by norm_num, fun _ hv ↦ by simp at hv, fun e he ↦ by
      rw [triangleFinThree_edgeSet] at he
      rcases he with rfl | rfl | rfl <;> exact (sum_pair_half_eq_one (by decide)).le⟩
  have hAcost : ∑ v : Fin 3, wA v = 3 / 2 := by rw [Fin.sum_univ_three]; norm_num
  let wS : Set (Fin 3) → ℝ := E(triangleFinThree).indicator fun _ ↦ (1 / 2 : ℝ)
  have hwS : triangleFinThree.IsFracSetCover wS := by
    refine ⟨indicator_nonneg_aux E(triangleFinThree) fun _ ↦ by norm_num,
      fun e he ↦ Set.indicator_of_notMem he _, fun v _ ↦ ?_⟩
    rw [sum_edgeFinset_triangleFinThree]; fin_cases v <;> simp [wS] <;> norm_num
  have hScost :
      ∑ e ∈ (triangleFinThree.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).toFinset, wS e =
        3 / 2 := by rw [sum_edgeFinset_triangleFinThree]; simp [wS]; norm_num
  have hle : 3 / 2 ≤ triangleFinThree.fracAnticliqueNum :=
    hAcost ▸ le_csSup (bddAbove_fracAnticlique_of_covering sUnion_edgeSet_triangleFinThree)
      ⟨wA, hwA, rfl⟩
  have hge : triangleFinThree.fracSetCoverNum ≤ 3 / 2 :=
    hScost ▸ csInf_le ⟨0, fun _ ⟨w, hw, hc⟩ ↦ hc ▸ Finset.sum_nonneg fun e _ ↦ hw.1 e⟩
      ⟨wS, hwS, rfl⟩
  rw [fracAnticliqueNum_eq_fracSetCoverNum sUnion_edgeSet_triangleFinThree] at hle ⊢
  exact le_antisymm hge hle

@[simp] theorem fracSetCoverNum_triangleFinThree : triangleFinThree.fracSetCoverNum = 3 / 2 := by
  rw [← fracAnticliqueNum_eq_fracSetCoverNum sUnion_edgeSet_triangleFinThree,
    fracAnticliqueNum_triangleFinThree]

/-- **Complete `2`-uniform triangle benchmark on `Fin 3`.** -/
theorem triangleFinThree_fractional_benchmark :
    triangleFinThree.matchingNum = 1 ∧ triangleFinThree.vertexCoverNum = 2 ∧
      triangleFinThree.fracMatchingNum = 3 / 2 ∧ triangleFinThree.fracVertexCoverNum = 3 / 2 ∧
      triangleFinThree.fracAnticliqueNum = 3 / 2 ∧ triangleFinThree.fracSetCoverNum = 3 / 2 :=
  ⟨matchingNum_triangleFinThree, vertexCoverNum_triangleFinThree,
    fracMatchingNum_triangleFinThree, fracVertexCoverNum_triangleFinThree,
    fracAnticliqueNum_triangleFinThree, fracSetCoverNum_triangleFinThree⟩

/-- Negative witness separating `IsFracVertexCover` from `IsFracVertexCoverOn`. -/
theorem exists_isFracVertexCover_not_isFracVertexCoverOn_fin_three :
    ∃ (H : Hypergraph (Fin 3)) (w : Fin 3 → ℝ),
      H.IsFracVertexCover w ∧ ¬ H.IsFracVertexCoverOn w := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := {0, 1}, edgeSet := {{0, 1}},
      subset_vertexSet_of_mem_edgeSet' := by rintro _ rfl; exact Set.Subset.rfl }
  refine ⟨H, fun _ ↦ 1, isFracVertexCover_iff_sum_toFinset.mpr ⟨fun _ ↦ zero_le_one, ?_⟩, ?_⟩
  · rintro _ rfl
    have hs : (Set.toFinite ({0, 1} : Set (Fin 3))).toFinset = {0, 1} := by ext x; simp
    rw [hs, Finset.sum_pair (by decide)]; norm_num
  · intro hon; have hzero := hon.2.1 2 (by simp [H]); norm_num at hzero

/-- Negative witness showing the necessity of `H.HasNonemptyEdges` in Füredi's duality. -/
theorem exists_not_hasNonemptyEdges_unbounded_fracMatching_fin_two :
    ∃ H : Hypergraph (Fin 2), ¬ H.HasNonemptyEdges ∧ (¬ ∃ w, H.IsFracVertexCover w) ∧
      ¬ BddAbove {c : ℝ | ∃ w, H.IsFracMatching w ∧ H.fracMatchingCost w = c} := by
  let H : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ, edgeSet := {∅, {0}},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, fun hne ↦ (hne ∅ (Or.inl rfl)).ne_empty rfl, ?_, ?_⟩
  · rintro ⟨w, hw⟩; have h1 := hw.one_le_sum_toFinset (Or.inl rfl); simp at h1; norm_num at h1
  · rintro ⟨M, hM⟩
    let w : Set (Fin 2) → ℝ := fun e ↦ if e = ∅ then |M| + 1 else 0
    have hw_feas : H.IsFracMatching w :=
      ⟨fun e ↦ by dsimp only [w]; split_ifs <;> positivity,
        fun e he ↦ by
          have hne0 : e ≠ ∅ := fun h0 ↦ he (h0 ▸ Or.inl rfl)
          exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne0,
        fun v _ ↦ by
          have hz : ∀ e ∈ (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).toFinset,
              e.indicator (fun _ ↦ w e) v = 0 := fun e _ ↦ by
            by_cases h0 : e = ∅
            · subst h0; simp
            · simp [w, h0]
          rw [Finset.sum_eq_zero hz]; exact zero_le_one⟩
    have hcost : H.fracMatchingCost w = |M| + 1 := by
      classical
      have hE0 : (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).toFinset =
          ({(∅ : Set (Fin 2)), {0}} : Finset (Set (Fin 2))) := by ext e; simp [H]
      have hne0 : (∅ : Set (Fin 2)) ≠ {0} := (Set.singleton_nonempty 0).ne_empty.symm
      rw [fracMatchingCost_def, hE0, Finset.sum_pair hne0]; simp [w, hne0.symm]
    linarith [hM ⟨w, hw_feas, hcost⟩, le_abs_self M]

/-- Negative witness showing the necessity of `⋃₀ E(H) = V(H)` in fractional anticlique–set-cover
duality, even when `H.HasNonemptyEdges` holds. -/
theorem exists_not_covering_unbounded_fracAnticlique_fin_two :
    ∃ H : Hypergraph (Fin 2), H.HasNonemptyEdges ∧ ⋃₀ E(H) ≠ V(H) ∧
      (¬ ∃ w, H.IsFracSetCover w) ∧
      ¬ BddAbove {c : ℝ | ∃ w, H.IsFracAnticlique w ∧ ∑ v : Fin 2, w v = c} := by
  let H : Hypergraph (Fin 2) :=
    { vertexSet := Set.univ, edgeSet := {{0}},
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, fun e he ↦ Set.mem_singleton_iff.mp he ▸ ⟨0, Set.mem_singleton 0⟩, fun hcov ↦ ?_, ?_,
    ?_⟩
  · have h1 : (1 : Fin 2) ∈ ⋃₀ E(H) := hcov.symm ▸ Set.mem_univ 1
    simp [H] at h1
  · rintro ⟨w, hw⟩
    have h1 := hw.2.2 1 (Set.mem_univ 1)
    have hE0 : (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite _)).toFinset =
        ({({0} : Set (Fin 2))} : Finset (Set (Fin 2))) := by ext e; simp [H]
    rw [hE0, Finset.sum_singleton, Set.indicator_of_notMem (by simp)] at h1
    norm_num at h1
  · rintro ⟨M, hM⟩
    let w : Fin 2 → ℝ := fun v ↦ if v = 1 then |M| + 1 else 0
    have hw_feas : H.IsFracAnticlique w :=
      ⟨fun v ↦ by dsimp only [w]; split_ifs <;> positivity,
        fun _ hv ↦ (hv (Set.mem_univ _)).elim,
        fun e he ↦ by
          rw [Set.mem_singleton_iff.mp he]
          have hs : (Set.toFinite ({0} : Set (Fin 2))).toFinset = {0} := by ext x; simp
          rw [hs, Finset.sum_singleton]; simp [w]⟩
    have hcost : ∑ v : Fin 2, w v = |M| + 1 := by
      rw [Fin.sum_univ_two]; simp [w]
    linarith [hM ⟨w, hw_feas, hcost⟩, le_abs_self M]

end BenchmarkAndSharpness

end Hypergraph
