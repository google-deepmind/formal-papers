/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.EdgeWeightColoring

/-!
# Weighted-Degree Parity Calculus, Single-Edge Modification, and Subgraph Gluing

Algebraic and structural calculus for weighted vertex degrees `SimpleGraph.inducedWeight` and
bounded edge-weightings `SimpleGraph.EdgeLabeling.IsKWeighting` under standard Lean axioms.

## Main definitions

- `SimpleGraph.EdgeLabeling.glue`: glue edge labelings across an edge-disjoint union
  `G = G₁ ⊔ G₂`.
- `SimpleGraph.EdgeLabeling.liftSpanningCoe`: lift an edge labeling on `H : SimpleGraph s` to its
  spanning graph `H.spanningCoe : SimpleGraph V`.

## Main results

- **Weighted-degree and parity calculus**: `SimpleGraph.inducedWeight_congr`,
  `SimpleGraph.inducedWeight_mono`, `SimpleGraph.EdgeLabeling.IsKWeighting.degree_le_inducedWeight`,
  `SimpleGraph.EdgeLabeling.IsKWeighting.inducedWeight_le_mul_degree`,
  `SimpleGraph.even_card_odd_inducedWeight_finset`, `SimpleGraph.even_card_odd_inducedWeight`,
  `SimpleGraph.inducedWeight_mod_two`, `SimpleGraph.odd_inducedWeight_iff_odd_ncard`,
  `SimpleGraph.even_inducedWeight_iff_even_ncard`.
- **Single-edge modification**: `SimpleGraph.inducedWeight_eq_of_ne_of_eq_on_compl`,
  `SimpleGraph.inducedWeight_add_eq_of_mem_of_eq_on_compl`,
  `SimpleGraph.intCast_inducedWeight_sub_eq_of_mem_of_eq_on_compl`,
  `SimpleGraph.inducedWeight_update_of_notMem`, `SimpleGraph.inducedWeight_update_add_of_mem`,
  together with endpoint-pair specializations.
- **Subgraph gluing, spanning lifts, and independent-set decomposition**:
  `SimpleGraph.inducedWeight_sup_pullback`, `SimpleGraph.EdgeLabeling.isKWeighting_glue_iff`,
  `SimpleGraph.inducedWeight_glue`, `SimpleGraph.EdgeLabeling.isKWeighting_liftSpanningCoe_iff`,
  `SimpleGraph.inducedWeight_liftSpanningCoe_of_mem`,
  `SimpleGraph.inducedWeight_liftSpanningCoe_of_notMem`,
  `SimpleGraph.eq_spanningCoe_induce_sup_between`,
  `SimpleGraph.disjoint_edgeSet_spanningCoe_induce_between`, and concrete finite examples on $P_3$
  and $K_3$.

## References

- M. Karoński, T. Łuczak, and A. Thomason, *Edge weights and vertex colours*, J. Combin. Theory
  Ser. B **91** (2004), 151–157, doi:10.1016/j.jctb.2003.12.001.
- M. Kalkowski, M. Karoński, and F. Pfender, *Vertex-coloring edge-weightings: Towards the
  1-2-3-conjecture*, J. Combin. Theory Ser. B **100** (2010), 347–349,
  doi:10.1016/j.jctb.2009.06.002.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer,
  2007, doi:10.1007/978-1-84628-970-5.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, CRC Press, 2008,
  doi:10.1201/9780429438868.
* Ralph Keusch, *A solution to the 1-2-3 conjecture*, arXiv:2303.02611 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Weighted-Degree and Parity Calculus -/

section WeightCalculus

variable {V M : Type*} {G : SimpleGraph V}

/-- Congruence of `inducedWeight` when two edge labelings agree on all edges incident to `v`. -/
theorem inducedWeight_congr [AddCommMonoid M] [Finite G.edgeSet] {ω₁ ω₂ : G.EdgeLabeling M}
    {v : V} (h : ∀ e : G.edgeSet, v ∈ (e : Sym2 V) → ω₁ e = ω₂ e) :
    G.inducedWeight ω₁ v = G.inducedWeight ω₂ v := by
  rw [inducedWeight_def, inducedWeight_def]
  refine Finset.sum_congr rfl fun e he ↦ h e ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
  exact he.2

/-- Monotonicity of `inducedWeight` under pointwise inequality of edge labelings. -/
@[gcongr]
theorem inducedWeight_mono [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    [Finite G.edgeSet] {ω₁ ω₂ : G.EdgeLabeling M} (h : ∀ e : G.edgeSet, ω₁ e ≤ ω₂ e) (v : V) :
    G.inducedWeight ω₁ v ≤ G.inducedWeight ω₂ v := by
  rw [inducedWeight_def, inducedWeight_def]
  exact Finset.sum_le_sum fun e _ ↦ h e

/-- For a `k`-edge-weighting `ω`, the induced weight of `v` is at least `G.degree v`. -/
theorem EdgeLabeling.IsKWeighting.degree_le_inducedWeight [Finite G.edgeSet] {k : ℕ}
    {ω : G.EdgeLabeling ℕ} (hω : ω.IsKWeighting k) (v : V)
    [Fintype (G.neighborSet v)] : G.degree v ≤ G.inducedWeight ω v := by
  have hle : G.inducedWeight (fun _ ↦ 1 : G.EdgeLabeling ℕ) v ≤ G.inducedWeight ω v :=
    inducedWeight_mono (fun e ↦ hω.one_le e) v
  rwa [inducedWeight_const, one_mul] at hle

/-- For a `k`-edge-weighting `ω`, the induced weight of `v` is at most `k * G.degree v`. -/
theorem EdgeLabeling.IsKWeighting.inducedWeight_le_mul_degree [Finite G.edgeSet] {k : ℕ}
    {ω : G.EdgeLabeling ℕ} (hω : ω.IsKWeighting k) (v : V)
    [Fintype (G.neighborSet v)] : G.inducedWeight ω v ≤ k * G.degree v := by
  have hle : G.inducedWeight ω v ≤ G.inducedWeight (fun _ ↦ k : G.EdgeLabeling ℕ) v :=
    inducedWeight_mono (fun e ↦ hω.le e) v
  rwa [inducedWeight_const] at hle

private lemma sum_mod_two_eq_card_filter_odd {α : Type*} (s : Finset α) (f : α → ℕ)
    [DecidablePred fun x ↦ Odd (f x)] :
    ∑ x ∈ s, f x % 2 = (s.filter fun x ↦ Odd (f x)).card := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Odd (f x)
  · simp [hx, Nat.odd_iff.mp hx]
  · simp [hx, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hx)]

/-- In any finite graph, the number of vertices with odd induced weight (as a `Finset`) is
even. -/
theorem even_card_odd_inducedWeight_finset [Fintype V] (ω : G.EdgeLabeling ℕ) :
    Even (Finset.univ.filter fun v : V ↦ Odd (G.inducedWeight ω v)).card := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hsum : ∑ v : V, G.inducedWeight ω v = 2 * ∑ e : G.edgeSet, ω e := sum_inducedWeight ω
  have hmod : (∑ v : V, G.inducedWeight ω v) % 2 = 0 := by omega
  rw [Finset.sum_nat_mod, sum_mod_two_eq_card_filter_odd] at hmod
  exact Nat.even_iff.mpr hmod

/-- In any finite graph, the set `{v : V | Odd (G.inducedWeight ω v)}` has even cardinality. -/
theorem even_card_odd_inducedWeight [Finite V] (ω : G.EdgeLabeling ℕ) :
    Even {v : V | Odd (G.inducedWeight ω v)}.ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  have heq : {v : V | Odd (G.inducedWeight ω v)}.ncard =
      (Finset.univ.filter fun v : V ↦ Odd (G.inducedWeight ω v)).card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext v
    simp
  rw [heq]
  exact even_card_odd_inducedWeight_finset ω

/-- Modulo-`2` congruence of induced weight: `G.inducedWeight ω v % 2` equals the number of
odd-weighted edges incident to `v` modulo `2`. -/
theorem inducedWeight_mod_two [Finite G.edgeSet] (ω : G.EdgeLabeling ℕ) (v : V) :
    G.inducedWeight ω v % 2 = {e : G.edgeSet | v ∈ (e : Sym2 V) ∧ Odd (ω e)}.ncard % 2 := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [inducedWeight_def, Finset.sum_nat_mod _ _ (fun e ↦ ω e),
    sum_mod_two_eq_card_filter_odd _ (fun e ↦ ω e)]
  congr 1
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext e
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    G.edge_mem_incidenceSet_iff, Set.mem_toFinset]

/-- Parity equivalence: `G.inducedWeight ω v` is odd if and only if an odd number of edges
incident to `v` carry odd weight. -/
theorem odd_inducedWeight_iff_odd_ncard [Finite G.edgeSet] (ω : G.EdgeLabeling ℕ) (v : V) :
    Odd (G.inducedWeight ω v) ↔ Odd {e : G.edgeSet | v ∈ (e : Sym2 V) ∧ Odd (ω e)}.ncard := by
  rw [Nat.odd_iff, Nat.odd_iff, inducedWeight_mod_two]

/-- Parity equivalence: `G.inducedWeight ω v` is even if and only if an even number of edges
incident to `v` carry odd weight. -/
theorem even_inducedWeight_iff_even_ncard [Finite G.edgeSet] (ω : G.EdgeLabeling ℕ) (v : V) :
    Even (G.inducedWeight ω v) ↔ Even {e : G.edgeSet | v ∈ (e : Sym2 V) ∧ Odd (ω e)}.ncard := by
  rw [Nat.even_iff, Nat.even_iff, inducedWeight_mod_two]

end WeightCalculus

/-! ### 2. Single-Edge Modification and Subgraph Gluing Calculus -/

section UpdateAndGluing

variable {V K M : Type*} {G : SimpleGraph V}

/-- If `ω'` agrees with `ω` away from `e₀` and `v ∉ (e₀ : Sym2 V)`, then `v` has the same induced
weight under `ω'` and `ω`. -/
theorem inducedWeight_eq_of_ne_of_eq_on_compl [AddCommMonoid M] [Finite G.edgeSet]
    {ω ω' : G.EdgeLabeling M} {e₀ : G.edgeSet} {v : V} (hv : v ∉ (e₀ : Sym2 V))
    (heq : ∀ e ≠ e₀, ω' e = ω e) :
    G.inducedWeight ω' v = G.inducedWeight ω v :=
  inducedWeight_congr fun e he ↦ heq e (fun h ↦ hv (h ▸ he))

/-- If `ω'` agrees with `ω` away from `e₀` and `v ∈ (e₀ : Sym2 V)`, then
`G.inducedWeight ω' v + ω e₀ = G.inducedWeight ω v + ω' e₀`. -/
theorem inducedWeight_add_eq_of_mem_of_eq_on_compl [AddCommMonoid M] [Finite G.edgeSet]
    {ω ω' : G.EdgeLabeling M} {e₀ : G.edgeSet} {v : V} (hv : v ∈ (e₀ : Sym2 V))
    (heq : ∀ e ≠ e₀, ω' e = ω e) :
    G.inducedWeight ω' v + ω e₀ = G.inducedWeight ω v + ω' e₀ := by
  classical
  let S := (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet v}).toFinset
  have hmem : e₀ ∈ S := by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, G.edge_mem_incidenceSet_iff, hv]
  have hsum : ∀ f : G.EdgeLabeling M,
      G.inducedWeight f v = f e₀ + ∑ e ∈ S.erase e₀, f e := fun f ↦ by
    rw [inducedWeight_def]
    exact (Finset.add_sum_erase S (f : G.edgeSet → M) hmem).symm
  have herase : ∑ e ∈ S.erase e₀, ω' e = ∑ e ∈ S.erase e₀, ω e :=
    Finset.sum_congr rfl fun e he ↦ heq e (Finset.ne_of_mem_erase he)
  rw [hsum ω', hsum ω, herase]
  abel

/-- If `ω'` agrees with `ω` away from `e₀ = s(x, y)` and `v ≠ x`, `v ≠ y`, then
`G.inducedWeight ω' v = G.inducedWeight ω v`. -/
theorem inducedWeight_eq_of_ne_of_eq_on_compl_pair [AddCommMonoid M] [Finite G.edgeSet]
    {ω ω' : G.EdgeLabeling M} {e₀ : G.edgeSet} {x y v : V} (he₀ : (e₀ : Sym2 V) = s(x, y))
    (hvx : v ≠ x) (hvy : v ≠ y) (heq : ∀ e ≠ e₀, ω' e = ω e) :
    G.inducedWeight ω' v = G.inducedWeight ω v :=
  inducedWeight_eq_of_ne_of_eq_on_compl (by simp [he₀, hvx, hvy]) heq

/-- If `ω'` agrees with `ω` away from `e₀ = s(x, y)`, then
`G.inducedWeight ω' x + ω e₀ = G.inducedWeight ω x + ω' e₀`. -/
theorem inducedWeight_add_eq_of_eq_on_compl_left [AddCommMonoid M] [Finite G.edgeSet]
    {ω ω' : G.EdgeLabeling M} {e₀ : G.edgeSet} {x y : V} (he₀ : (e₀ : Sym2 V) = s(x, y))
    (heq : ∀ e ≠ e₀, ω' e = ω e) :
    G.inducedWeight ω' x + ω e₀ = G.inducedWeight ω x + ω' e₀ :=
  inducedWeight_add_eq_of_mem_of_eq_on_compl (by simp [he₀]) heq

/-- If `ω'` agrees with `ω` away from `e₀ = s(x, y)`, then
`G.inducedWeight ω' y + ω e₀ = G.inducedWeight ω y + ω' e₀`. -/
theorem inducedWeight_add_eq_of_eq_on_compl_right [AddCommMonoid M] [Finite G.edgeSet]
    {ω ω' : G.EdgeLabeling M} {e₀ : G.edgeSet} {x y : V} (he₀ : (e₀ : Sym2 V) = s(x, y))
    (heq : ∀ e ≠ e₀, ω' e = ω e) :
    G.inducedWeight ω' y + ω e₀ = G.inducedWeight ω y + ω' e₀ :=
  inducedWeight_add_eq_of_mem_of_eq_on_compl (by simp [he₀]) heq

/-- Integer-valued difference identity for a single-edge change at an incident vertex `v ∈ e₀`. -/
theorem intCast_inducedWeight_sub_eq_of_mem_of_eq_on_compl [Finite G.edgeSet]
    {ω ω' : G.EdgeLabeling ℕ} {e₀ : G.edgeSet} {v : V} (hv : v ∈ (e₀ : Sym2 V))
    (heq : ∀ e ≠ e₀, ω' e = ω e) :
    ((G.inducedWeight ω' v : ℕ) : ℤ) - ((G.inducedWeight ω v : ℕ) : ℤ) =
      (ω' e₀ : ℤ) - ω e₀ := by
  have h := congrArg (Nat.cast (R := ℤ))
    (inducedWeight_add_eq_of_mem_of_eq_on_compl (ω := ω) (ω' := ω') hv heq)
  push_cast at h
  omega

/-- Integer-valued difference identity at the left endpoint `x` of `e₀ = s(x, y)`. -/
theorem intCast_inducedWeight_sub_eq_of_eq_on_compl_left [Finite G.edgeSet]
    {ω ω' : G.EdgeLabeling ℕ} {e₀ : G.edgeSet} {x y : V} (he₀ : (e₀ : Sym2 V) = s(x, y))
    (heq : ∀ e ≠ e₀, ω' e = ω e) :
    ((G.inducedWeight ω' x : ℕ) : ℤ) - ((G.inducedWeight ω x : ℕ) : ℤ) =
      (ω' e₀ : ℤ) - ω e₀ :=
  intCast_inducedWeight_sub_eq_of_mem_of_eq_on_compl (by simp [he₀]) heq

/-- Integer-valued difference identity at the right endpoint `y` of `e₀ = s(x, y)`. -/
theorem intCast_inducedWeight_sub_eq_of_eq_on_compl_right [Finite G.edgeSet]
    {ω ω' : G.EdgeLabeling ℕ} {e₀ : G.edgeSet} {x y : V} (he₀ : (e₀ : Sym2 V) = s(x, y))
    (heq : ∀ e ≠ e₀, ω' e = ω e) :
    ((G.inducedWeight ω' y : ℕ) : ℤ) - ((G.inducedWeight ω y : ℕ) : ℤ) =
      (ω' e₀ : ℤ) - ω e₀ :=
  intCast_inducedWeight_sub_eq_of_mem_of_eq_on_compl (by simp [he₀]) heq

/-- Induced weight after `EdgeLabeling.update` at a vertex not incident to `e₀`. -/
theorem inducedWeight_update_of_notMem [AddCommMonoid M] [DecidableEq V] [Finite G.edgeSet]
    (ω : G.EdgeLabeling M) (e₀ : G.edgeSet) (c : M) {v : V} (hv : v ∉ (e₀ : Sym2 V)) :
    G.inducedWeight (ω.update e₀ c) v = G.inducedWeight ω v :=
  inducedWeight_eq_of_ne_of_eq_on_compl hv fun _ he ↦ EdgeLabeling.update_of_ne ω he c

/-- Induced-weight sum relation after `EdgeLabeling.update` at a vertex incident to `e₀`. -/
theorem inducedWeight_update_add_of_mem [AddCommMonoid M] [DecidableEq V] [Finite G.edgeSet]
    (ω : G.EdgeLabeling M) (e₀ : G.edgeSet) (c : M) {v : V} (hv : v ∈ (e₀ : Sym2 V)) :
    G.inducedWeight (ω.update e₀ c) v + ω e₀ = G.inducedWeight ω v + c := by
  simpa using inducedWeight_add_eq_of_mem_of_eq_on_compl (ω' := ω.update e₀ c) hv
    fun _ he ↦ EdgeLabeling.update_of_ne ω he c

/-- When `G = G₁ ⊔ G₂` and `G₁, G₂` are edge-disjoint, the induced weight under `ω` splits as
the sum of the induced weights on `G₁` and `G₂`. -/
theorem inducedWeight_sup_pullback [AddCommMonoid M] {G₁ G₂ : SimpleGraph V}
    (hsup : G = G₁ ⊔ G₂) (hdisj : Disjoint G₁.edgeSet G₂.edgeSet)
    [Finite G.edgeSet] [Finite G₁.edgeSet] [Finite G₂.edgeSet]
    (ω : G.EdgeLabeling M) (v : V) :
    G.inducedWeight ω v =
      G₁.inducedWeight (ω.pullback (Hom.ofLE (hsup ▸ le_sup_left))) v +
        G₂.inducedWeight (ω.pullback (Hom.ofLE (hsup ▸ le_sup_right))) v := by
  classical
  let S := (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet v}).toFinset
  let S₁ := (Set.toFinite {e : G₁.edgeSet | e.val ∈ G₁.incidenceSet v}).toFinset
  let S₂ := (Set.toFinite {e : G₂.edgeSet | e.val ∈ G₂.incidenceSet v}).toFinset
  let ι₁ : G₁.edgeSet → G.edgeSet := (Hom.ofLE (hsup ▸ le_sup_left)).mapEdgeSet
  let ι₂ : G₂.edgeSet → G.edgeSet := (Hom.ofLE (hsup ▸ le_sup_right)).mapEdgeSet
  have hι₁ : Function.Injective ι₁ := Hom.mapEdgeSet.injective _ Function.injective_id
  have hι₂ : Function.Injective ι₂ := Hom.mapEdgeSet.injective _ Function.injective_id
  have hpart : S = S₁.image ι₁ ∪ S₂.image ι₂ := by
    ext e
    simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, G.edge_mem_incidenceSet_iff, G₁.edge_mem_incidenceSet_iff,
      G₂.edge_mem_incidenceSet_iff]
    constructor
    · intro hv
      have he : e.val ∈ (G₁ ⊔ G₂).edgeSet := hsup ▸ e.property
      rw [edgeSet_sup] at he
      rcases he with h1 | h2
      · exact Or.inl ⟨⟨e.val, h1⟩, hv, Subtype.ext (congrFun Sym2.map_id' e.val)⟩
      · exact Or.inr ⟨⟨e.val, h2⟩, hv, Subtype.ext (congrFun Sym2.map_id' e.val)⟩
    · rintro (⟨e₁, hv, rfl⟩ | ⟨e₂, hv, rfl⟩) <;> simpa [ι₁, ι₂] using hv
  have hdisj_img : Disjoint (S₁.image ι₁) (S₂.image ι₂) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e₂, _, heq⟩
    have hval : (e₁ : Sym2 V) = e₂ := by
      simpa [ι₁, ι₂] using (congrArg Subtype.val heq).symm
    exact Set.disjoint_left.mp hdisj e₁.property (hval ▸ e₂.property)
  rw [inducedWeight_def, inducedWeight_def, inducedWeight_def]
  let f : G.edgeSet → M := ω
  change ∑ e ∈ S, f e = ∑ e ∈ S₁, f (ι₁ e) + ∑ e ∈ S₂, f (ι₂ e)
  rw [hpart, Finset.sum_union hdisj_img, Finset.sum_image (fun _ _ _ _ h ↦ hι₁ h),
    Finset.sum_image (fun _ _ _ _ h ↦ hι₂ h)]

private noncomputable def edgeSetSupEquiv {G G₁ G₂ : SimpleGraph V}
    (hsup : G = G₁ ⊔ G₂) (hdisj : Disjoint G₁.edgeSet G₂.edgeSet) :
    G₁.edgeSet ⊕ G₂.edgeSet ≃ G.edgeSet :=
  Equiv.ofBijective
    (Sum.elim (Hom.ofLE (hsup ▸ le_sup_left)).mapEdgeSet
      (Hom.ofLE (hsup ▸ le_sup_right)).mapEdgeSet)
    ⟨by
      rintro (e₁ | e₂) (e₁' | e₂') h
      · exact congrArg Sum.inl (Hom.mapEdgeSet.injective _ Function.injective_id h)
      · have hval : (e₁ : Sym2 V) = e₂' := by simpa using congrArg Subtype.val h
        exact False.elim (Set.disjoint_left.mp hdisj e₁.property (hval ▸ e₂'.property))
      · have hval : (e₂ : Sym2 V) = e₁' := by simpa using congrArg Subtype.val h
        exact False.elim (Set.disjoint_left.mp hdisj e₁'.property (hval ▸ e₂.property))
      · exact congrArg Sum.inr (Hom.mapEdgeSet.injective _ Function.injective_id h),
     by
      intro e
      have he : e.val ∈ (G₁ ⊔ G₂).edgeSet := hsup ▸ e.property
      rw [edgeSet_sup] at he
      rcases he with h1 | h2
      · exact ⟨Sum.inl ⟨e.val, h1⟩, Subtype.ext (congrFun Sym2.map_id' e.val)⟩
      · exact ⟨Sum.inr ⟨e.val, h2⟩, Subtype.ext (congrFun Sym2.map_id' e.val)⟩⟩

namespace EdgeLabeling

/-- Glue two edge labelings `ω₁ : G₁.EdgeLabeling K` and `ω₂ : G₂.EdgeLabeling K` on
edge-disjoint subgraphs satisfying `G = G₁ ⊔ G₂` into an edge labeling of `G`. -/
noncomputable def glue {G G₁ G₂ : SimpleGraph V} (hsup : G = G₁ ⊔ G₂)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet)
    (ω₁ : G₁.EdgeLabeling K) (ω₂ : G₂.EdgeLabeling K) : G.EdgeLabeling K :=
  fun e ↦ Sum.elim ω₁ ω₂ ((edgeSetSupEquiv hsup hdisj).symm e)

/-- Evaluating `EdgeLabeling.glue` on an edge coming from the left subgraph `G₁` recovers `ω₁`. -/
@[simp]
lemma glue_apply_left {G G₁ G₂ : SimpleGraph V} (hsup : G = G₁ ⊔ G₂)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet) (ω₁ : G₁.EdgeLabeling K) (ω₂ : G₂.EdgeLabeling K)
    (e : G₁.edgeSet) :
    EdgeLabeling.glue hsup hdisj ω₁ ω₂
      ((Hom.ofLE (hsup ▸ le_sup_left)).mapEdgeSet e) = ω₁ e := by
  have he : ((Hom.ofLE (hsup ▸ le_sup_left)).mapEdgeSet e) =
      edgeSetSupEquiv hsup hdisj (Sum.inl e) := rfl
  rw [EdgeLabeling.glue, he, Equiv.symm_apply_apply]
  rfl

/-- Evaluating `EdgeLabeling.glue` on an edge coming from the right subgraph `G₂` recovers `ω₂`. -/
@[simp]
lemma glue_apply_right {G G₁ G₂ : SimpleGraph V} (hsup : G = G₁ ⊔ G₂)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet) (ω₁ : G₁.EdgeLabeling K) (ω₂ : G₂.EdgeLabeling K)
    (e : G₂.edgeSet) :
    EdgeLabeling.glue hsup hdisj ω₁ ω₂
      ((Hom.ofLE (hsup ▸ le_sup_right)).mapEdgeSet e) = ω₂ e := by
  have he : ((Hom.ofLE (hsup ▸ le_sup_right)).mapEdgeSet e) =
      edgeSetSupEquiv hsup hdisj (Sum.inr e) := rfl
  rw [EdgeLabeling.glue, he, Equiv.symm_apply_apply]
  rfl

/-- Gluing two edge-weightings is a `k`-edge-weighting if and only if both constituent weightings
are `k`-edge-weightings. -/
theorem isKWeighting_glue_iff {G G₁ G₂ : SimpleGraph V} (hsup : G = G₁ ⊔ G₂)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet) {k : ℕ}
    (ω₁ : G₁.EdgeLabeling ℕ) (ω₂ : G₂.EdgeLabeling ℕ) :
    (EdgeLabeling.glue hsup hdisj ω₁ ω₂).IsKWeighting k ↔
      ω₁.IsKWeighting k ∧ ω₂.IsKWeighting k := by
  simp only [isKWeighting_iff]
  constructor
  · intro h
    refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
    · simpa using h ((Hom.ofLE (hsup ▸ le_sup_left)).mapEdgeSet e)
    · simpa using h ((Hom.ofLE (hsup ▸ le_sup_right)).mapEdgeSet e)
  · rintro ⟨h1, h2⟩ e
    rcases (edgeSetSupEquiv hsup hdisj).surjective e with ⟨e₁ | e₂, rfl⟩
    · simp only [glue, Equiv.symm_apply_apply]
      exact h1 e₁
    · simp only [glue, Equiv.symm_apply_apply]
      exact h2 e₂

end EdgeLabeling

/-- Pullback of `EdgeLabeling.glue` to `G₁` recovers `ω₁`. -/
@[simp]
lemma pullback_glue_left {G G₁ G₂ : SimpleGraph V} (hsup : G = G₁ ⊔ G₂)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet) (ω₁ : G₁.EdgeLabeling K) (ω₂ : G₂.EdgeLabeling K) :
    (EdgeLabeling.glue hsup hdisj ω₁ ω₂).pullback (Hom.ofLE (hsup ▸ le_sup_left)) = ω₁ := by
  funext ⟨e, he⟩
  exact EdgeLabeling.glue_apply_left hsup hdisj ω₁ ω₂ ⟨e, he⟩

/-- Pullback of `EdgeLabeling.glue` to `G₂` recovers `ω₂`. -/
@[simp]
lemma pullback_glue_right {G G₁ G₂ : SimpleGraph V} (hsup : G = G₁ ⊔ G₂)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet) (ω₁ : G₁.EdgeLabeling K) (ω₂ : G₂.EdgeLabeling K) :
    (EdgeLabeling.glue hsup hdisj ω₁ ω₂).pullback (Hom.ofLE (hsup ▸ le_sup_right)) = ω₂ := by
  funext ⟨e, he⟩
  exact EdgeLabeling.glue_apply_right hsup hdisj ω₁ ω₂ ⟨e, he⟩

/-- The induced weight under `EdgeLabeling.glue` equals the sum of the constituent induced
weights. -/
theorem inducedWeight_glue [AddCommMonoid M] {G G₁ G₂ : SimpleGraph V} (hsup : G = G₁ ⊔ G₂)
    (hdisj : Disjoint G₁.edgeSet G₂.edgeSet)
    [Finite G.edgeSet] [Finite G₁.edgeSet] [Finite G₂.edgeSet]
    (ω₁ : G₁.EdgeLabeling M) (ω₂ : G₂.EdgeLabeling M) (v : V) :
    G.inducedWeight (EdgeLabeling.glue hsup hdisj ω₁ ω₂) v =
      G₁.inducedWeight ω₁ v + G₂.inducedWeight ω₂ v := by
  rw [inducedWeight_sup_pullback hsup hdisj, pullback_glue_left, pullback_glue_right]

private lemma mem_of_mem_edgeSet_spanningCoe {s : Set V} {H : SimpleGraph s} {e : Sym2 V}
    (he : e ∈ H.spanningCoe.edgeSet) : ∀ a ∈ e, a ∈ s := by
  intro a ha
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : H.spanningCoe.Adj x y := H.spanningCoe.mem_edgeSet.mp he
    rw [map_adj] at hxy
    obtain ⟨x', y', _, hx', hy'⟩ := hxy
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact hx' ▸ x'.property
    · exact hy' ▸ y'.property

/-- Lift an edge labeling on `H : SimpleGraph s` (in particular, `G.induce s`) to the spanning
graph `H.spanningCoe : SimpleGraph V`. -/
noncomputable def EdgeLabeling.liftSpanningCoe {s : Set V} {H : SimpleGraph s}
    (ω : H.EdgeLabeling K) : H.spanningCoe.EdgeLabeling K := fun e ↦
  ω ⟨Sym2.pmap Subtype.mk e.val (mem_of_mem_edgeSet_spanningCoe e.property), by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.spanningCoe.Adj x y := H.spanningCoe.mem_edgeSet.mp he
      rw [map_adj] at hxy
      obtain ⟨x', y', h', hx', hy'⟩ := hxy
      have hsub : ∀ p : x ∈ s, (⟨x, p⟩ : s) = x' := fun _ ↦ Subtype.ext hx'.symm
      have hsub2 : ∀ p : y ∈ s, (⟨y, p⟩ : s) = y' := fun _ ↦ Subtype.ext hy'.symm
      change H.Adj ⟨x, _⟩ ⟨y, _⟩
      rw [hsub _, hsub2 _]
      exact h'⟩

/-- Evaluating `EdgeLabeling.liftSpanningCoe` on the image of an edge under
`(Embedding.spanningCoe H).toHom` recovers the original label. -/
@[simp]
lemma EdgeLabeling.liftSpanningCoe_mapEdgeSet_toHom {s : Set V} {H : SimpleGraph s}
    (ω : H.EdgeLabeling K) (e : H.edgeSet) :
    ω.liftSpanningCoe ((Embedding.spanningCoe H).toHom.mapEdgeSet e) = ω e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    dsimp [liftSpanningCoe]
    exact congrArg ω (Subtype.ext rfl)

/-- Evaluating `EdgeLabeling.liftSpanningCoe` on the image of an edge under
`Embedding.spanningCoe H` recovers the original label. -/
lemma EdgeLabeling.liftSpanningCoe_apply {s : Set V} {H : SimpleGraph s} (ω : H.EdgeLabeling K)
    (e : H.edgeSet) :
    ω.liftSpanningCoe ((Embedding.spanningCoe H).mapEdgeSet e) = ω e :=
  EdgeLabeling.liftSpanningCoe_mapEdgeSet_toHom ω e

/-- Lifting an edge labeling to `H.spanningCoe` preserves `EdgeLabeling.IsKWeighting`. -/
theorem EdgeLabeling.isKWeighting_liftSpanningCoe_iff {s : Set V} {H : SimpleGraph s} {k : ℕ}
    (ω : H.EdgeLabeling ℕ) :
    ω.liftSpanningCoe.IsKWeighting k ↔ ω.IsKWeighting k := by
  simp only [isKWeighting_iff]
  constructor
  · intro h e
    have h' := h ((Embedding.spanningCoe H).mapEdgeSet e)
    rwa [EdgeLabeling.liftSpanningCoe_apply] at h'
  · intro h e
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.spanningCoe.Adj x y := H.spanningCoe.mem_edgeSet.mp he
      rw [map_adj] at hxy
      obtain ⟨x', y', h', hx', hy'⟩ := hxy
      have heq : (⟨s(x, y), he⟩ : H.spanningCoe.edgeSet) =
          (Embedding.spanningCoe H).mapEdgeSet ⟨s(x', y'), H.mem_edgeSet.mpr h'⟩ :=
        Subtype.ext (by simp [hx', hy'])
      rw [heq, EdgeLabeling.liftSpanningCoe_apply]
      exact h ⟨s(x', y'), H.mem_edgeSet.mpr h'⟩

/-- For `v ∈ s`, the induced weight in `H.spanningCoe` under `ω.liftSpanningCoe` equals the
induced weight of `⟨v, hv⟩` in `H`. -/
theorem inducedWeight_liftSpanningCoe_of_mem [AddCommMonoid M] {s : Set V} {H : SimpleGraph s}
    [Finite H.edgeSet] [Finite H.spanningCoe.edgeSet] (ω : H.EdgeLabeling M) {v : V}
    (hv : v ∈ s) :
    H.spanningCoe.inducedWeight ω.liftSpanningCoe v = H.inducedWeight ω ⟨v, hv⟩ := by
  rw [inducedWeight_def, inducedWeight_def]
  refine (Finset.sum_bij (fun e _ ↦ (Embedding.spanningCoe H).mapEdgeSet e)
    (fun e he ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he ⊢
      exact ⟨((Embedding.spanningCoe H).mapEdgeSet e).property,
        Sym2.mem_map.mpr ⟨⟨v, hv⟩, he.2, rfl⟩⟩)
    (fun _ _ _ _ h ↦ (Embedding.spanningCoe H).mapEdgeSet.injective h)
    (fun e he ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
      have hvw : H.spanningCoe.Adj v w := H.spanningCoe.mem_edgeSet.mp (hw ▸ e.property)
      have hw_mem : w ∈ s :=
          mem_of_mem_edgeSet_spanningCoe e.property w (hw ▸ Sym2.mem_mk_right v w)
      have hvw' : H.Adj ⟨v, hv⟩ ⟨w, hw_mem⟩ := by
        rwa [← Embedding.map_adj_iff (Embedding.spanningCoe H)]
      refine ⟨⟨s(⟨v, hv⟩, ⟨w, hw_mem⟩), H.mem_edgeSet.mpr hvw'⟩, ?_, Subtype.ext (by simp [hw])⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨H.mem_edgeSet.mpr hvw', Sym2.mem_mk_left _ _⟩)
    (fun e _ ↦ (EdgeLabeling.liftSpanningCoe_apply ω e).symm)).symm

/-- For `v ∉ s`, `v` is isolated in `H.spanningCoe` and has induced weight `0`. -/
theorem inducedWeight_liftSpanningCoe_of_notMem [AddCommMonoid M] {s : Set V} {H : SimpleGraph s}
    [Finite H.spanningCoe.edgeSet] (ω : H.EdgeLabeling M) {v : V} (hv : v ∉ s) :
    H.spanningCoe.inducedWeight ω.liftSpanningCoe v = 0 := by
  refine inducedWeight_eq_zero_of_forall_not_adj _ fun w hvw ↦ hv ?_
  rw [map_adj] at hvw
  obtain ⟨u', _, _, hu', _⟩ := hvw
  exact hu' ▸ u'.property

/-- If `R` is an independent set of `G` and `B = Rᶜ`, then `G` decomposes as the edge-disjoint
union of `(G.induce B).spanningCoe` and `G.between R B`. -/
theorem eq_spanningCoe_induce_sup_between {R : Set V} (hR : G.IsIndepSet R) :
    G = (G.induce Rᶜ).spanningCoe ⊔ G.between R Rᶜ := by
  ext u v
  simp only [sup_adj, map_adj, Function.Embedding.coe_subtype, Subtype.exists, comap_adj,
    between_adj, Set.mem_compl_iff]
  constructor
  · intro huv
    by_cases hu : u ∈ R
    · by_cases hv : v ∈ R
      · exact absurd huv (hR hu hv huv.ne)
      · exact Or.inr ⟨huv, Or.inl ⟨hu, hv⟩⟩
    · by_cases hv : v ∈ R
      · exact Or.inr ⟨huv, Or.inr ⟨hu, hv⟩⟩
      · exact Or.inl ⟨u, hu, v, hv, huv, rfl, rfl⟩
  · rintro (⟨_, _, _, _, huv, rfl, rfl⟩ | ⟨huv, _⟩) <;> exact huv

/-- When `R` is an independent set (indeed for any set `R`), `(G.induce Rᶜ).spanningCoe` and
`G.between R Rᶜ` are edge-disjoint. -/
theorem disjoint_edgeSet_spanningCoe_induce_between (G : SimpleGraph V) (R : Set V) :
    Disjoint (G.induce Rᶜ).spanningCoe.edgeSet (G.between R Rᶜ).edgeSet := by
  rw [Set.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, map_adj] at h1
    rw [mem_edgeSet, between_adj] at h2
    obtain ⟨u', v', _, hu', hv'⟩ := h1
    rcases h2.2 with ⟨huR, _⟩ | ⟨_, hvR⟩
    · have h' : (u' : V) = u := hu'
      exact u'.property (h' ▸ huR)
    · have h' : (v' : V) = v := hv'
      exact v'.property (h' ▸ hvR)

end UpdateAndGluing

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Concrete witness on `P₃ = pathGraph 3`: updating the constant `1`-weighting at edge `s(0, 1)`
to weight `2` produces a vertex-coloring `2`-edge-weighting with distinct induced weights `2, 3, 1`
at vertices `0, 1, 2`. -/
theorem exists_isVertexColoring_update_pathGraph_three :
    let ω₀ : (pathGraph 3).EdgeLabeling ℕ := fun _ ↦ 1
    let e₀ : (pathGraph 3).edgeSet := ⟨s(0, 1), by decide⟩
    let ω := ω₀.update e₀ 2
    ω.IsKWeighting 2 ∧ ω.IsVertexColoring ∧
      (pathGraph 3).inducedWeight ω 0 = 2 ∧
      (pathGraph 3).inducedWeight ω 1 = 3 ∧
      (pathGraph 3).inducedWeight ω 2 = 1 := by
  intro ω₀ e₀ ω
  have hbdd₀ : ω₀.IsKWeighting 2 :=
    EdgeLabeling.isKWeighting_const le_rfl (by omega)
  have hbdd : ω.IsKWeighting 2 :=
    hbdd₀.update e₀ (by omega) le_rfl
  have hw₀0 : (pathGraph 3).inducedWeight ω₀ 0 = 1 := by
    rw [inducedWeight_const]; decide
  have hw₀1 : (pathGraph 3).inducedWeight ω₀ 1 = 2 := by
    rw [inducedWeight_const]; decide
  have hw₀2 : (pathGraph 3).inducedWeight ω₀ 2 = 1 := by
    rw [inducedWeight_const]; decide
  have hw0 : (pathGraph 3).inducedWeight ω 0 = 2 := by
    have h := inducedWeight_update_add_of_mem ω₀ e₀ 2 (v := 0) (by simp [e₀])
    change (pathGraph 3).inducedWeight ω 0 + 1 = (pathGraph 3).inducedWeight ω₀ 0 + 2 at h
    rw [hw₀0] at h; omega
  have hw1 : (pathGraph 3).inducedWeight ω 1 = 3 := by
    have h := inducedWeight_update_add_of_mem ω₀ e₀ 2 (v := 1) (by simp [e₀])
    change (pathGraph 3).inducedWeight ω 1 + 1 = (pathGraph 3).inducedWeight ω₀ 1 + 2 at h
    rw [hw₀1] at h; omega
  have hw2 : (pathGraph 3).inducedWeight ω 2 = 1 := by
    change (pathGraph 3).inducedWeight (ω₀.update e₀ 2) 2 = 1
    rw [inducedWeight_update_of_notMem ω₀ e₀ 2 (by decide), hw₀2]
  have hcol : ω.IsVertexColoring := by
    rw [EdgeLabeling.isVertexColoring_iff]
    intro u v huv
    rw [← inducedWeight_eq_weightedDegree, ← inducedWeight_eq_weightedDegree]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | simp_all
  exact ⟨hbdd, hcol, hw0, hw1, hw2⟩

/-- Concrete witness on `K₃ = (⊤ : SimpleGraph (Fin 3))`: decomposing along the independent
singleton `R = {0}` via `eq_spanningCoe_induce_sup_between` and gluing a lifted `3`-weighting on
`(G.induce Rᶜ).spanningCoe` with a cut weighting on `G.between R Rᶜ` produces a vertex-coloring
`3`-edge-weighting of `K₃`. -/
theorem exists_isVertexColoring_glue_top_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let R : Set (Fin 3) := {0}
    ∃ (hR : G.IsIndepSet R) (ω₁ : (G.induce Rᶜ).EdgeLabeling ℕ)
      (ω₂ : (G.between R Rᶜ).EdgeLabeling ℕ),
      let ω := EdgeLabeling.glue (eq_spanningCoe_induce_sup_between hR)
        (disjoint_edgeSet_spanningCoe_induce_between G R) ω₁.liftSpanningCoe ω₂
      ω.IsKWeighting 3 ∧ ω.IsVertexColoring := by
  intro G R
  -- Step 1: Decompose `K₃` along the independent singleton `R = {0}` and verify `3`-boundedness.
  have hR : G.IsIndepSet R := by
    intro u hu v hv huv
    rw [Set.mem_singleton_iff] at hu hv
    exact absurd (hu.trans hv.symm) huv
  let ω₁ : (G.induce Rᶜ).EdgeLabeling ℕ := fun _ ↦ 2
  let ω₂ : (G.between R Rᶜ).EdgeLabeling ℕ := fun e ↦ if e.val = s(0, 1) then 1 else 3
  refine ⟨hR, ω₁, ω₂, ?_⟩
  let hsup := eq_spanningCoe_induce_sup_between hR
  let hdisj := disjoint_edgeSet_spanningCoe_induce_between G R
  let ω := EdgeLabeling.glue hsup hdisj ω₁.liftSpanningCoe ω₂
  have hbdd₁ : ω₁.liftSpanningCoe.IsKWeighting 3 :=
    (EdgeLabeling.isKWeighting_liftSpanningCoe_iff ω₁).mpr
      (EdgeLabeling.isKWeighting_const (by omega) (by omega))
  have hbdd₂ : ω₂.IsKWeighting 3 := by
    rw [EdgeLabeling.isKWeighting_iff]
    intro e; dsimp [ω₂]; split_ifs <;> omega
  have hbdd : ω.IsKWeighting 3 :=
    (EdgeLabeling.isKWeighting_glue_iff hsup hdisj ω₁.liftSpanningCoe ω₂).mpr ⟨hbdd₁, hbdd₂⟩
  -- Step 2: Evaluate induced weights on the lifted subgraph `(G.induce Rᶜ).spanningCoe`.
  have h1R : (1 : Fin 3) ∈ Rᶜ := by simp [R]
  have h2R : (2 : Fin 3) ∈ Rᶜ := by simp [R]
  have h0nR : (0 : Fin 3) ∉ Rᶜ := by simp [R]
  have hadj12 : (G.induce Rᶜ).Adj ⟨1, h1R⟩ ⟨2, h2R⟩ := by
    change (1 : Fin 3) ≠ 2; decide
  have hspan0 : (G.induce Rᶜ).spanningCoe.inducedWeight ω₁.liftSpanningCoe 0 = 0 :=
    inducedWeight_liftSpanningCoe_of_notMem ω₁ h0nR
  have hleaf1 : (G.induce Rᶜ).IsLeaf ⟨1, h1R⟩ := by
    refine ⟨⟨2, h2R⟩, hadj12, fun ⟨w, hw⟩ h1w ↦ Subtype.ext ?_⟩
    fin_cases w
    · exact absurd hw h0nR
    · exact absurd rfl h1w.ne
    · rfl
  have hleaf2 : (G.induce Rᶜ).IsLeaf ⟨2, h2R⟩ := by
    refine ⟨⟨1, h1R⟩, hadj12.symm, fun ⟨w, hw⟩ h2w ↦ Subtype.ext ?_⟩
    fin_cases w
    · exact absurd hw h0nR
    · rfl
    · exact absurd rfl h2w.ne
  have hspan1 : (G.induce Rᶜ).spanningCoe.inducedWeight ω₁.liftSpanningCoe 1 = 2 := by
    rw [inducedWeight_liftSpanningCoe_of_mem ω₁ h1R, inducedWeight_of_isLeaf ω₁ hleaf1 hadj12]
  have hspan2 : (G.induce Rᶜ).spanningCoe.inducedWeight ω₁.liftSpanningCoe 2 = 2 := by
    rw [inducedWeight_liftSpanningCoe_of_mem ω₁ h2R,
      inducedWeight_of_isLeaf ω₁ hleaf2 hadj12.symm]
  -- Step 3: Evaluate induced weights on the cut subgraph `G.between R Rᶜ`.
  have hbet_adj01 : (G.between R Rᶜ).Adj 0 1 := ⟨by decide, Or.inl ⟨by simp [R], h1R⟩⟩
  have hbet_adj02 : (G.between R Rᶜ).Adj 0 2 := ⟨by decide, Or.inl ⟨by simp [R], h2R⟩⟩
  have hbet_leaf : ∀ {v : Fin 3}, v ∈ Rᶜ → (G.between R Rᶜ).Adj 0 v →
      (G.between R Rᶜ).IsLeaf v := fun {v} hv hadj ↦ by
    refine ⟨0, hadj.symm, fun w hvw ↦ ?_⟩
    rcases hvw.2 with ⟨hvin, _⟩ | ⟨_, hwR⟩
    · exact absurd hvin hv
    · exact Set.mem_singleton_iff.mp hwR
  have hbet1 : (G.between R Rᶜ).inducedWeight ω₂ 1 = 1 := by
    rw [inducedWeight_of_isLeaf ω₂ (hbet_leaf h1R hbet_adj01) hbet_adj01.symm]
    simp [ω₂, Sym2.eq_swap]
  have hbet2 : (G.between R Rᶜ).inducedWeight ω₂ 2 = 3 := by
    rw [inducedWeight_of_isLeaf ω₂ (hbet_leaf h2R hbet_adj02) hbet_adj02.symm]
    have hne : (s((2 : Fin 3), 0) : Sym2 (Fin 3)) ≠ s(0, 1) := by decide
    simp [ω₂, hne]
  have hbet0 : (G.between R Rᶜ).inducedWeight ω₂ 0 = 4 := by
    let _ : DecidableRel (G.between R Rᶜ).Adj := Classical.decRel _
    rw [inducedWeight_eq_sum_neighborFinset]
    have hN : (G.between R Rᶜ).neighborFinset 0 = {1, 2} := by
      ext x
      rw [mem_neighborFinset]
      fin_cases x
      · simp
      · simp [hbet_adj01]
      · simp [hbet_adj02]
    have hattach : ((G.between R Rᶜ).neighborFinset 0).attach =
        {⟨1, by rw [hN]; simp⟩, ⟨2, by rw [hN]; simp⟩} := by
      ext ⟨x, hx⟩; fin_cases x
      · exact absurd hx (by rw [hN]; decide)
      · simp
      · simp
    rw [hattach, Finset.sum_pair (fun h ↦ by cases congrArg Subtype.val h)]
    have he1 : ω₂ ⟨s(0, 1), (G.between R Rᶜ).mem_edgeSet.mpr hbet_adj01⟩ = 1 := by simp [ω₂]
    have he2 : ω₂ ⟨s(0, 2), (G.between R Rᶜ).mem_edgeSet.mpr hbet_adj02⟩ = 3 := by
      have hne : (s((0 : Fin 3), 2) : Sym2 (Fin 3)) ≠ s(0, 1) := by decide
      simp [ω₂, hne]
    exact congrArg₂ (· + ·) he1 he2
  -- Step 4: Combine glued weights `(4, 3, 5)` and conclude proper vertex coloring.
  have hw0 : G.inducedWeight ω 0 = 4 := by
    rw [inducedWeight_glue hsup hdisj, hspan0, hbet0]
  have hw1 : G.inducedWeight ω 1 = 3 := by
    rw [inducedWeight_glue hsup hdisj, hspan1, hbet1]
  have hw2 : G.inducedWeight ω 2 = 5 := by
    rw [inducedWeight_glue hsup hdisj, hspan2, hbet2]
  have hcol : ω.IsVertexColoring := by
    rw [EdgeLabeling.isVertexColoring_iff]
    intro u v huv
    rw [← inducedWeight_eq_weightedDegree, ← inducedWeight_eq_weightedDegree]
    fin_cases u <;> fin_cases v <;> simp_all [G]
  exact ⟨hbdd, hcol⟩

end Witnesses

end SimpleGraph
