module

public import PaperLib.Combinatorics.GraphFactor.FractionalMatching
public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import Mathlib.Combinatorics.SimpleGraph.Tutte

import PaperLib.Combinatorics.GraphFactor.ParityFactor

/-!
# $k$-Factor-Critical and Fractional $k$-Factor-Critical Graphs

This module develops $k$-factor-critical graphs (`SimpleGraph.IsKFactorCritical`) and fractional
$k$-factor-critical graphs (`SimpleGraph.IsFractionalKFactorCritical`) on `SimpleGraph V`, proves
their equivalence with `SimpleGraph.IsFactorCritical` at $k = 1$, establishes spanning-subgraph
monotonicity and graph-isomorphism invariance, proves Favaron's odd-component characterization of
$k$-factor-critical graphs via Tutte's theorem and Ma's isolated-vertex characterization of
fractional $k$-factor-critical graphs via the Scheinerman–Ullman criterion, and constructs
concrete `[Nontrivial]` witnesses separating the two notions.

## Main declarations

- `SimpleGraph.IsKFactorCritical`, `SimpleGraph.isKFactorCritical_def`,
  `SimpleGraph.isKFactorCritical_iff`, `SimpleGraph.isKFactorCritical_one_iff_isFactorCritical`,
  `SimpleGraph.IsKFactorCritical.mono`, `SimpleGraph.Iso.isKFactorCritical_iff`:
  graphs $G$ of order $n > k$ such that $G - S$ admits a perfect matching for every $S \subseteq V$
  of cardinality $k$.
- `SimpleGraph.IsFractionalKFactorCritical`, `SimpleGraph.isFractionalKFactorCritical_def`,
  `SimpleGraph.isFractionalKFactorCritical_iff`,
  `SimpleGraph.IsKFactorCritical.isFractionalKFactorCritical`,
  `SimpleGraph.IsFractionalKFactorCritical.mono`,
  `SimpleGraph.Iso.isFractionalKFactorCritical_iff`:
  graphs $G$ of order $n > k$ such that $G - S$ admits a fractional perfect matching for every
  $S \subseteq V$ of cardinality $k$.
- `SimpleGraph.Iso.oddComponents_ncard_eq`,
  `SimpleGraph.isKFactorCritical_iff_forall_oddComponents_le`:
  Favaron's characterization of $k$-factor-critical graphs ($k < n$): $n - k$ is even and
  $o(G - S) \le |S| - k$ for every $S \subseteq V$ with $|S| \ge k$.
- `SimpleGraph.isFractionalKFactorCritical_iff_forall_isolatedVertsCard_le`:
  Ma's characterization of fractional $k$-factor-critical graphs ($1 \le k \le n - 2$):
  $i(G - S) \le |S| - k$ for every $S \subseteq V$ with $|S| \ge k$.
- Concrete `[Nontrivial]` witnesses: `SimpleGraph.isKFactorCritical_top_fin_four`,
  `SimpleGraph.isFractionalKFactorCritical_join_one_two_triangles`,
  `SimpleGraph.not_isKFactorCritical_join_one_two_triangles`.

## References

* Jiaxu Zhong, Yong Lu, *Sufficient conditions for fractional $k$-factor-critical graphs with
  minimum degree to be $k$-factor-critical*, arXiv:2605.27173 (2026) (source licensed under CC0
  1.0).
-/

@[expose] public section

namespace SimpleGraph

section Definitions

variable {V W : Type*}

private def induceCongrIso (G : SimpleGraph V) {s₁ s₂ : Set V} (hs : s₁ = s₂) :
    G.induce s₁ ≃g G.induce s₂ where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.val, hs ▸ x.property⟩
      invFun := fun y ↦ ⟨y.val, hs.symm ▸ y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private def induceComplFinsetIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Finset V) :
    G.induce (Sᶜ : Set V) ≃g H.induce ((S.map e.toEquiv.toEmbedding)ᶜ : Set W) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.val, by
        simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_compl_iff, Set.mem_image,
          Finset.mem_coe, not_exists, not_and]
        intro u hu heq
        exact x.property (e.injective heq ▸ hu)⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        have hy := y.property
        simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_compl_iff, Set.mem_image,
          Finset.mem_coe, not_exists, not_and] at hy
        intro hmem
        exact hy (e.symm y.val) hmem (e.apply_symm_apply y.val)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  map_rel_iff' := e.map_rel_iff

private lemma exists_isPerfectMatching_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M.map e.toHom, (Subgraph.Iso.isMatching_map e).mpr hM.1, fun w ↦ ?_⟩
  exact ⟨e.symm w, hM.2 (e.symm w), e.apply_symm_apply w⟩

/-- A simple graph `G` on `V` is **`k`-factor-critical** if `k < Nat.card V` and deleting any
`k`-element vertex subset `S : Finset V` leaves an induced subgraph `G.induce (Sᶜ : Set V)`
admitting a perfect matching. -/
def IsKFactorCritical (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Nat.card V ∧
    ∀ S : Finset V, S.card = k → ∃ M : (G.induce (Sᶜ : Set V)).Subgraph, M.IsPerfectMatching

/-- Definitional unfolding of `SimpleGraph.IsKFactorCritical`. -/
theorem isKFactorCritical_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKFactorCritical k =
      (k < Nat.card V ∧
        ∀ S : Finset V, S.card = k → ∃ M : (G.induce (Sᶜ : Set V)).Subgraph, M.IsPerfectMatching) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsKFactorCritical`. -/
@[simp, grind =]
theorem isKFactorCritical_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsKFactorCritical k ↔
      k < Nat.card V ∧
        ∀ S : Finset V, S.card = k → ∃ M : (G.induce (Sᶜ : Set V)).Subgraph, M.IsPerfectMatching :=
  Iff.rfl

/-- On a vertex type with `1 < Nat.card V`, `1`-factor-criticality coincides with
`SimpleGraph.IsFactorCritical`. -/
theorem isKFactorCritical_one_iff_isFactorCritical (hV : 1 < Nat.card V)
    (G : SimpleGraph V) :
    G.IsKFactorCritical 1 ↔ G.IsFactorCritical := by
  classical
  refine ⟨fun ⟨_, h⟩ v ↦ ?_, fun h ↦ ⟨hV, fun S hS ↦ ?_⟩⟩
  · have hcoe : (({v} : Finset V)ᶜ : Set V) = ({v}ᶜ : Set V) := by simp
    exact exists_isPerfectMatching_of_iso (induceCongrIso G hcoe) (h {v} (Finset.card_singleton v))
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
    have hcoe : ({v}ᶜ : Set V) = (({v} : Finset V)ᶜ : Set V) := by simp
    exact exists_isPerfectMatching_of_iso (induceCongrIso G hcoe) (h v)

/-- A finite simple graph `G` is **fractional `k`-factor-critical** if `k < Fintype.card V` and
deleting any `k`-element vertex subset `S : Finset V` leaves an induced subgraph admitting a
fractional perfect matching. -/
def IsFractionalKFactorCritical [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  let _ := Classical.decEq V
  k < Fintype.card V ∧
    ∀ S : Finset V, S.card = k → (G.induce (Sᶜ : Set V)).HasFractionalPerfectMatching

/-- Definitional unfolding of `SimpleGraph.IsFractionalKFactorCritical`. -/
theorem isFractionalKFactorCritical_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.IsFractionalKFactorCritical k =
      (let _ := Classical.decEq V
      k < Fintype.card V ∧
        ∀ S : Finset V, S.card = k → (G.induce (Sᶜ : Set V)).HasFractionalPerfectMatching) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsFractionalKFactorCritical`. -/
@[simp, grind =]
theorem isFractionalKFactorCritical_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.IsFractionalKFactorCritical k ↔
      let _ := Classical.decEq V
      k < Fintype.card V ∧
        ∀ S : Finset V, S.card = k → (G.induce (Sᶜ : Set V)).HasFractionalPerfectMatching :=
  Iff.rfl

/-- Every `k`-factor-critical finite graph is fractional `k`-factor-critical. -/
theorem IsKFactorCritical.isFractionalKFactorCritical [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.IsKFactorCritical k) :
    G.IsFractionalKFactorCritical k := by
  classical
  refine ⟨by simpa [Nat.card_eq_fintype_card] using h.1, fun S hS ↦ ?_⟩
  obtain ⟨M, hM⟩ := h.2 S hS
  exact HasFractionalPerfectMatching.of_isPerfectMatching hM

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsKFactorCritical`. -/
theorem IsKFactorCritical.mono {G' G : SimpleGraph V} {k : ℕ} (hle : G' ≤ G)
    (h : G'.IsKFactorCritical k) :
    G.IsKFactorCritical k := by
  refine ⟨h.1, fun S hS ↦ ?_⟩
  obtain ⟨M, hM⟩ := h.2 S hS
  let f : G'.induce (Sᶜ : Set V) →g G.induce (Sᶜ : Set V) := Hom.ofLE (comap_monotone _ hle)
  rw [Subgraph.isPerfectMatching_iff] at hM
  refine ⟨M.map f, Subgraph.isPerfectMatching_iff.mpr fun x ↦ ?_⟩
  obtain ⟨y, hy, huniq⟩ := hM x
  refine ⟨y, (M.map_adj f x y).mpr ⟨x, y, hy, rfl, rfl⟩, fun z hz ↦ ?_⟩
  obtain ⟨u, v, huv, hux, hvz⟩ := (M.map_adj f x z).mp hz
  have hux' : u = x := hux
  rw [← hux'] at huniq
  have hvy : v = y := huniq v huv
  rw [← hvz, hvy]
  rfl

/-- Spanning-subgraph monotonicity of `SimpleGraph.IsFractionalKFactorCritical`. -/
theorem IsFractionalKFactorCritical.mono [Fintype V] {G' G : SimpleGraph V} {k : ℕ} (hle : G' ≤ G)
    (h : G'.IsFractionalKFactorCritical k) :
    G.IsFractionalKFactorCritical k := by
  classical
  exact ⟨h.1, fun S hS ↦ (h.2 S hS).mono (comap_monotone _ hle)⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsKFactorCritical`. -/
theorem Iso.isKFactorCritical_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.IsKFactorCritical k ↔ H.IsKFactorCritical k := by
  refine ⟨fun ⟨hcard, h⟩ ↦ ⟨Nat.card_congr e.toEquiv ▸ hcard, fun T hT ↦ ?_⟩,
    fun ⟨hcard, h⟩ ↦ ⟨(Nat.card_congr e.toEquiv).symm ▸ hcard, fun S hS ↦ ?_⟩⟩
  · let S : Finset V := T.map e.symm.toEquiv.toEmbedding
    have hS : S.card = k := by simpa [S] using hT
    have hmap : ((S.map e.toEquiv.toEmbedding)ᶜ : Set W) = (Tᶜ : Set W) := by
      ext w
      simp [S, e.apply_symm_apply]
    have hiso : G.induce (Sᶜ : Set V) ≃g H.induce (Tᶜ : Set W) :=
      (induceComplFinsetIso e S).trans (induceCongrIso H hmap)
    exact exists_isPerfectMatching_of_iso hiso (h S hS)
  · exact exists_isPerfectMatching_of_iso (induceComplFinsetIso e S).symm
      (h (S.map e.toEquiv.toEmbedding) (by simpa using hS))

/-- Graph isomorphisms preserve `SimpleGraph.IsFractionalKFactorCritical`. -/
theorem Iso.isFractionalKFactorCritical_iff [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.IsFractionalKFactorCritical k ↔ H.IsFractionalKFactorCritical k := by
  classical
  refine ⟨fun ⟨hcard, h⟩ ↦ ⟨Fintype.card_congr e.toEquiv ▸ hcard, fun T hT ↦ ?_⟩,
    fun ⟨hcard, h⟩ ↦ ⟨(Fintype.card_congr e.toEquiv).symm ▸ hcard, fun S hS ↦ ?_⟩⟩
  · let S : Finset V := T.map e.symm.toEquiv.toEmbedding
    have hS : S.card = k := by simpa [S] using hT
    have hmap : ((S.map e.toEquiv.toEmbedding)ᶜ : Set W) = (Tᶜ : Set W) := by
      ext w
      simp [S, e.apply_symm_apply]
    have hiso : G.induce (Sᶜ : Set V) ≃g H.induce (Tᶜ : Set W) :=
      (induceComplFinsetIso e S).trans (induceCongrIso H hmap)
    exact hiso.hasFractionalPerfectMatching_iff.mp (h S hS)
  · exact (induceComplFinsetIso e S).hasFractionalPerfectMatching_iff.mpr
      (h (S.map e.toEquiv.toEmbedding) (by simpa using hS))

end Definitions

/-! ### Favaron's and Ma's Characterizations -/

section Characterizations

variable {V W : Type*}

/-- Graph isomorphisms preserve the number of odd connected components. -/
theorem Iso.oddComponents_ncard_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  let ec : G.ConnectedComponent ≃ H.ConnectedComponent :=
    { toFun := ConnectedComponent.map e.toHom
      invFun := ConnectedComponent.map e.symm.toHom
      left_inv := fun c ↦ by
        obtain ⟨v, rfl⟩ := c.exists_rep
        change G.connectedComponentMk (e.symm (e v)) = G.connectedComponentMk v
        rw [e.symm_apply_apply]
      right_inv := fun c ↦ by
        obtain ⟨w, rfl⟩ := c.exists_rep
        change H.connectedComponentMk (e (e.symm w)) = H.connectedComponentMk w
        rw [e.apply_symm_apply] }
  have himg : ec '' G.oddComponents = H.oddComponents := by
    ext c
    simp only [Set.mem_image, oddComponents, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hsupp : e '' d.supp = (ec d).supp := by
        ext w
        simp only [ConnectedComponent.mem_supp_iff, Set.mem_image, ec]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ConnectedComponent.map_mk e.toHom v ▸ congrArg (ConnectedComponent.map e.toHom) hv
        · intro hw
          refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
          have hmap := congrArg (ConnectedComponent.map e.symm.toHom) hw
          simpa using hmap
      rwa [← hsupp, Set.ncard_image_of_injective _ e.injective]
    · intro hc
      refine ⟨ec.symm c, ?_, ec.apply_symm_apply c⟩
      have hsupp : e.symm '' c.supp = (ec.symm c).supp := by
        ext v
        simp only [ConnectedComponent.mem_supp_iff, Set.mem_image, ec]
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ConnectedComponent.map_mk e.symm.toHom w ▸
            congrArg (ConnectedComponent.map e.symm.toHom) hw
        · intro hv
          refine ⟨e v, ?_, e.symm_apply_apply v⟩
          have hmap := congrArg (ConnectedComponent.map e.toHom) hv
          simpa using hmap
      rwa [← hsupp, Set.ncard_image_of_injective _ e.symm.injective]
  rw [← himg, Set.ncard_image_of_injective _ ec.injective]

private def deleteDeleteIso {G : SimpleGraph V} (T : Finset V) (U : Set (Tᶜ : Set V)) :
    ((⊤ : (G.induce (Tᶜ : Set V)).Subgraph).deleteVerts U).coe ≃g
      ((⊤ : G.Subgraph).deleteVerts ((T : Set V) ∪ Subtype.val '' U)).coe where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.val.val, by
        have hx1 : x.val.val ∉ T := x.val.property
        have hx2 : x.val ∉ U := by
          have hx := x.property
          simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
            true_and] at hx
          exact hx
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and, Set.mem_union, Finset.mem_coe, Set.mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, not_or]
        refine ⟨hx1, ?_⟩
        rintro ⟨_, hU⟩
        exact hx2 hU⟩
      invFun := fun y ↦ ⟨⟨y.val, by
        have hy := y.property
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and, Set.mem_union, Finset.mem_coe, not_or] at hy
        exact hy.1⟩, by
        have hy := y.property
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and, Set.mem_union, Finset.mem_coe, Set.mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, not_or] at hy
        simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
          true_and]
        intro hU
        exact hy.2 ⟨hy.1, hU⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by
    intro a b
    have haT : a.val.val ∉ T := a.val.property
    have hbT : b.val.val ∉ T := b.val.property
    simp only [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj, Set.mem_union,
      Finset.mem_coe, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right, not_or]
    tauto

private def induceInduceIso [DecidableEq V] {G : SimpleGraph V} (T : Finset V)
    (U : Finset (Tᶜ : Set V)) :
    (G.induce (Tᶜ : Set V)).induce (Uᶜ : Set (Tᶜ : Set V)) ≃g
      G.induce (((T ∪ U.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)ᶜ) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.val.val, by
        have hx1 : x.val.val ∉ T := x.val.property
        have hx2 : x.val ∉ U := x.property
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right, not_or]
        refine ⟨hx1, ?_⟩
        rintro ⟨_, hU⟩
        exact hx2 hU⟩
      invFun := fun y ↦ ⟨⟨y.val, by
        have hy := y.property
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] at hy
        exact hy.1⟩, by
        have hy := y.property
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right, not_or]
          at hy
        simp only [Set.mem_compl_iff, Finset.mem_coe]
        intro hU
        exact hy.2 ⟨hy.1, hU⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := Iff.rfl

/-- **Favaron's characterization of `k`-factor-critical graphs** (Favaron 1996): a finite graph `G`
of order `n > k` is `k`-factor-critical if and only if `n - k` is even and
`o(G - S) ≤ |S| - k` for every `S : Finset V` with `|S| ≥ k`. -/
theorem isKFactorCritical_iff_forall_oddComponents_le [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hkn : k < Fintype.card V) :
    G.IsKFactorCritical k ↔
      Even (Fintype.card V - k) ∧
      ∀ S : Finset V, k ≤ S.card →
        ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard ≤ S.card - k := by
  classical
  have hcard : k < Nat.card V := by simpa [Nat.card_eq_fintype_card] using hkn
  constructor
  · intro ⟨_, hfc⟩
    obtain ⟨T₀, _, hT₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa using hkn.le)
    obtain ⟨M₀, hM₀⟩ := hfc T₀ hT₀
    have heven : Even (Fintype.card V - k) := by
      have hev : Even (Fintype.card (T₀ᶜ : Set V)) := hM₀.even_card
      rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Finset.coe_compl,
        Set.ncard_coe_finset, Finset.card_compl, hT₀] at hev
    refine ⟨heven, fun S hS ↦ ?_⟩
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
    obtain ⟨M, hM⟩ := hfc T hT
    let U : Set (Tᶜ : Set V) := {x : (Tᶜ : Set V) | x.val ∈ S \ T}
    have hnot_viol : ¬ (G.induce (Tᶜ : Set V)).IsTutteViolator U :=
      not_isTutteViolator_of_isPerfectMatching hM U
    simp only [IsTutteViolator, not_lt] at hnot_viol
    have hU_card : U.ncard = S.card - k := by
      have hsub : (Subtype.val '' U) = ((S \ T : Finset V) : Set V) := by
        ext v
        simp [U, and_comm]
      rw [← Set.ncard_image_of_injective U Subtype.val_injective, hsub, Set.ncard_coe_finset,
        Finset.card_sdiff_of_subset hTS, hT]
    have hset_eq : (T : Set V) ∪ Subtype.val '' U = (S : Set V) := by
      ext v
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Subtype.exists, exists_and_right,
        exists_eq_right, U, Set.mem_ofPred_eq, Finset.mem_sdiff]
      by_cases hvT : v ∈ T
      · simp [hvT, hTS hvT]
      · simp [hvT]
    have hiso :
        ((⊤ : (G.induce (Tᶜ : Set V)).Subgraph).deleteVerts U).coe.oddComponents.ncard =
          ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard := by
      rw [(deleteDeleteIso T U).oddComponents_ncard_eq, hset_eq]
    omega
  · rintro ⟨_, hodd⟩
    refine ⟨hcard, fun T hT ↦ ?_⟩
    rw [tutte]
    intro U hviol
    simp only [IsTutteViolator] at hviol
    let UFin : Finset (Tᶜ : Set V) := U.toFinset
    let S : Finset V := T ∪ UFin.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint T (UFin.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      rw [Finset.disjoint_left]
      intro v hvT hvU
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hvU
      exact x.property hvT
    have hS_card : S.card = k + U.ncard := by
      rw [Finset.card_union_of_disjoint hdisj, hT, Finset.card_map, Set.ncard_eq_toFinset_card']
    have hset_eq : (T : Set V) ∪ Subtype.val '' U = (S : Set V) := by
      ext v
      simp [S, UFin]
    have hiso :
        ((⊤ : (G.induce (Tᶜ : Set V)).Subgraph).deleteVerts U).coe.oddComponents.ncard =
          ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.oddComponents.ncard := by
      rw [(deleteDeleteIso T U).oddComponents_ncard_eq, hset_eq]
    have hle := hodd S (by omega)
    omega

/-- **Ma's characterization of fractional `k`-factor-critical graphs** (Ma 2002): for
`k ≤ n - 2`, a finite graph `G` of order `n` is fractional `k`-factor-critical if and only if
`i(G - S) ≤ |S| - k` for every `S : Finset V` with `|S| ≥ k`. -/
theorem isFractionalKFactorCritical_iff_forall_isolatedVertsCard_le [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hkn : k + 2 ≤ Fintype.card V) :
    G.IsFractionalKFactorCritical k ↔
      ∀ S : Finset V, k ≤ S.card →
        (G.induce (Sᶜ : Set V)).isolatedVertsCard ≤ S.card - k := by
  classical
  constructor
  · intro ⟨_, hfc⟩ S hS
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
    obtain ⟨h, hh⟩ := hfc T hT
    let U : Finset (Tᶜ : Set V) := Finset.univ.filter fun x : (Tᶜ : Set V) ↦ x.val ∈ S \ T
    have hU_card : U.card = S.card - k := by
      have himg : U.map ⟨Subtype.val, Subtype.val_injective⟩ = S \ T := by
        ext v
        simp [U, and_comm]
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, himg,
        Finset.card_sdiff_of_subset hTS, hT]
    have hTU_eq : T ∪ U.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
      ext v
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
        exists_and_right, exists_eq_right, U, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff]
      by_cases hvT : v ∈ T
      · simp [hvT, hTS hvT]
      · simp [hvT]
    have hle := HasFractionalPerfectMatching.isolatedVertsCard_le ⟨h, hh⟩ U
    have hiso :
        ((G.induce (Tᶜ : Set V)).induce (Uᶜ : Set (Tᶜ : Set V))).isolatedVertsCard =
          (G.induce (Sᶜ : Set V)).isolatedVertsCard := by
      have hiso' := (@induceInduceIso _ _ G T U).isolatedVertsCard_preimage ∅
      have h0l : ((@induceInduceIso _ _ G T U) ⁻¹' (∅ : Set _)) = ∅ := rfl
      rw [h0l] at hiso'
      have hemp_iso : ∀ {W : Type _} [Finite W] (H : SimpleGraph W),
          (H.induce ((∅ : Set W)ᶜ)).isolatedVertsCard = H.isolatedVertsCard := by
        intro W _ H
        rw [isolatedVertsCard_def, isolatedVertsCard_def,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
        congr 1
        ext w
        simp [mem_isolatedVerts_iff]
      have hiso'' :
          ((G.induce (Tᶜ : Set V)).induce (Uᶜ : Set (Tᶜ : Set V))).isolatedVertsCard =
            (G.induce
              (((T ∪ U.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) :
                Set V)ᶜ)).isolatedVertsCard :=
        (hemp_iso _).symm.trans (hiso'.trans (hemp_iso _))
      rwa [hTU_eq] at hiso''
    omega
  · intro hiso
    refine ⟨by omega, fun T hT ↦ ?_⟩
    rw [(G.induce (Tᶜ : Set V)).hasFractionalPerfectMatching_iff_forall_isolatedVertsCard_le]
    intro U
    let S : Finset V := T ∪ U.map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj : Disjoint T (U.map ⟨Subtype.val, Subtype.val_injective⟩) := by
      rw [Finset.disjoint_left]
      intro v hvT hvU
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hvU
      exact x.property hvT
    have hS_card : S.card = k + U.card := by
      rw [Finset.card_union_of_disjoint hdisj, hT, Finset.card_map]
    have hiso' :
        ((G.induce (Tᶜ : Set V)).induce (Uᶜ : Set (Tᶜ : Set V))).isolatedVertsCard =
          (G.induce (Sᶜ : Set V)).isolatedVertsCard := by
      have h0 := (@induceInduceIso _ _ G T U).isolatedVertsCard_preimage ∅
      have h0l : ((@induceInduceIso _ _ G T U) ⁻¹' (∅ : Set _)) = ∅ := rfl
      rw [h0l] at h0
      have hemp_iso : ∀ {W : Type _} [Finite W] (H : SimpleGraph W),
          (H.induce ((∅ : Set W)ᶜ)).isolatedVertsCard = H.isolatedVertsCard := by
        intro W _ H
        rw [isolatedVertsCard_def, isolatedVertsCard_def,
          ← Set.ncard_image_of_injective _ Subtype.val_injective]
        congr 1
        ext w
        simp [mem_isolatedVerts_iff]
      exact (hemp_iso _).symm.trans (h0.trans (hemp_iso _))
    have hle := hiso S (by omega)
    omega

end Characterizations

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness: the complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`)
is `2`-factor-critical. -/
theorem isKFactorCritical_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsKFactorCritical 2 := by
  classical
  refine ⟨by simp, fun S hS ↦ ?_⟩
  have hcomp_card : (Finset.univ \ S : Finset (Fin 4)).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcomp_card
  have haS : a ∉ S := (Finset.mem_sdiff.mp (hpair ▸ Finset.mem_insert_self a {b})).2
  have hbS : b ∉ S :=
    (Finset.mem_sdiff.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  let va : ((Sᶜ : Set (Fin 4))) := ⟨a, haS⟩
  let vb : ((Sᶜ : Set (Fin 4))) := ⟨b, hbS⟩
  have hvab : va ≠ vb := fun h ↦ hab (congrArg Subtype.val h)
  let M : ((⊤ : SimpleGraph (Fin 4)).induce (Sᶜ : Set (Fin 4))).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ (u = va ∧ v = vb) ∨ (u = vb ∧ v = va)
      adj_sub := by
        rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · simp [hvab]
        · simp [hvab.symm]
      edge_vert := fun _ ↦ trivial
      symm := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩ }
  refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun x ↦ ?_⟩
  have hxmem : x.val ∈ ({a, b} : Finset (Fin 4)) := by
    rw [← hpair]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.val, x.property⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
  rcases hxmem with hxa | hxb
  · have hxeq : x = va := Subtype.ext hxa
    subst hxeq
    refine ⟨vb, Or.inl ⟨rfl, rfl⟩, fun z hz ↦ ?_⟩
    rcases hz with ⟨_, rfl⟩ | ⟨h1, _⟩
    · rfl
    · exact absurd h1 hvab
  · have hxeq : x = vb := Subtype.ext hxb
    subst hxeq
    refine ⟨va, Or.inr ⟨rfl, rfl⟩, fun z hz ↦ ?_⟩
    rcases hz with ⟨h1, _⟩ | ⟨_, rfl⟩
    · exact absurd h1 hvab.symm
    · rfl

/-- Concrete `[Nontrivial]` separation witness: the bowtie-like join $K_1 \vee (K_3 \cup K_3)$ on
`Fin 7` (vertex `0` universal, `{1,2,3}` a triangle, `{4,5,6}` a triangle) is fractional
`1`-factor-critical... -/
theorem isFractionalKFactorCritical_join_one_two_triangles :
    let G : SimpleGraph (Fin 7) :=
      { Adj := fun u v ↦ u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u.val ≤ 3 ∧ v.val ≤ 3) ∨ (4 ≤ u.val ∧ 4 ≤ v.val))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    G.IsFractionalKFactorCritical 1 := by
  intro G
  have hkn : 1 + 2 ≤ Fintype.card (Fin 7) := by simp
  rw [isFractionalKFactorCritical_iff_forall_isolatedVertsCard_le G hkn]
  intro S hS
  classical
  have hle7 : S.card ≤ 7 := by simpa using S.card_le_univ
  have hiso_le_compl : (G.induce (Sᶜ : Set (Fin 7))).isolatedVertsCard ≤ 7 - S.card := by
    rw [isolatedVertsCard_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    have hsub : Subtype.val '' (G.induce (Sᶜ : Set (Fin 7))).isolatedVerts ⊆
        ((Finset.univ \ S : Finset (Fin 7)) : Set (Fin 7)) := by
      rintro _ ⟨⟨v, hvS⟩, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin] at hle
    exact hle
  by_cases h0 : (0 : Fin 7) ∈ S
  · rw [isolatedVertsCard_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    by_cases hS1 : S.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
      simp only [Finset.mem_singleton] at h0
      subst h0
      have hemp : Subtype.val '' (G.induce (({0} : Finset (Fin 7))ᶜ : Set (Fin 7))).isolatedVerts =
          ∅ := by
        ext v
        simp only [Set.mem_image, mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
          Subtype.forall, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton, Subtype.exists,
          exists_and_right, exists_eq_right, Set.mem_empty_iff_false, iff_false, not_exists,
          not_forall, not_not]
        intro hv0
        fin_cases v
        · exact absurd rfl hv0
        · exact ⟨2, by decide, by simp [G]⟩
        · exact ⟨1, by decide, by simp [G]⟩
        · exact ⟨1, by decide, by simp [G]⟩
        · exact ⟨5, by decide, by simp [G]⟩
        · exact ⟨4, by decide, by simp [G]⟩
        · exact ⟨4, by decide, by simp [G]⟩
      rw [hemp, Set.ncard_empty]
      simp
    · let I := Subtype.val '' (G.induce (Sᶜ : Set (Fin 7))).isolatedVerts
      have hI_le2 : I.ncard ≤ 2 := by
        have hdecomp : I = (I ∩ ({1, 2, 3} : Set (Fin 7))) ∪ (I ∩ ({4, 5, 6} : Set (Fin 7))) := by
          ext v
          simp only [I, Set.mem_union, Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨v, hvS⟩, hiso, rfl⟩
            fin_cases v
            · exact absurd h0 hvS
            · left; exact ⟨⟨⟨1, hvS⟩, hiso, rfl⟩, Or.inl rfl⟩
            · left; exact ⟨⟨⟨2, hvS⟩, hiso, rfl⟩, Or.inr (Or.inl rfl)⟩
            · left; exact ⟨⟨⟨3, hvS⟩, hiso, rfl⟩, Or.inr (Or.inr rfl)⟩
            · right; exact ⟨⟨⟨4, hvS⟩, hiso, rfl⟩, Or.inl rfl⟩
            · right; exact ⟨⟨⟨5, hvS⟩, hiso, rfl⟩, Or.inr (Or.inl rfl)⟩
            · right; exact ⟨⟨⟨6, hvS⟩, hiso, rfl⟩, Or.inr (Or.inr rfl)⟩
          · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        have h1_le : (I ∩ ({1, 2, 3} : Set (Fin 7))).ncard ≤ 1 := by
          rw [Set.ncard_le_one_iff]
          rintro a b ⟨⟨⟨va, hvaS⟩, hisoa, rfl⟩, ha123⟩ ⟨⟨⟨vb, hvbS⟩, hisob, rfl⟩, hb123⟩
          by_contra hab
          rw [mem_isolatedVerts_iff] at hisoa
          have hadj : G.Adj va vb := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha123 hb123
            rcases ha123 with rfl | rfl | rfl <;> rcases hb123 with rfl | rfl | rfl <;>
              simp [G, hab] at *
          exact hisoa ⟨vb, hvbS⟩ hadj
        have h2_le : (I ∩ ({4, 5, 6} : Set (Fin 7))).ncard ≤ 1 := by
          rw [Set.ncard_le_one_iff]
          rintro a b ⟨⟨⟨va, hvaS⟩, hisoa, rfl⟩, ha456⟩ ⟨⟨⟨vb, hvbS⟩, hisob, rfl⟩, hb456⟩
          by_contra hab
          rw [mem_isolatedVerts_iff] at hisoa
          have hadj : G.Adj va vb := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha456 hb456
            rcases ha456 with rfl | rfl | rfl <;> rcases hb456 with rfl | rfl | rfl <;>
              simp [G, hab] at *
          exact hisoa ⟨vb, hvbS⟩ hadj
        rw [hdecomp]
        exact (Set.ncard_union_le _ _).trans (by omega)
      by_cases hS2 : S.card = 2
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hS2
        have hnot_both : ¬ ((1 : Fin 7) ∈ I ∧ (4 : Fin 7) ∈ I) := by
          rintro ⟨⟨⟨v1, hv1⟩, hiso1, rfl⟩, ⟨⟨v4, hv4⟩, hiso4, rfl⟩⟩
          rw [mem_isolatedVerts_iff] at hiso1 hiso4
          have h2in : (2 : Fin 7) ∈ ({x, y} : Finset (Fin 7)) := by
            by_contra h2; exact hiso1 ⟨2, h2⟩ (by simp [G])
          have h3in : (3 : Fin 7) ∈ ({x, y} : Finset (Fin 7)) := by
            by_contra h3; exact hiso1 ⟨3, h3⟩ (by simp [G])
          have h5in : (5 : Fin 7) ∈ ({x, y} : Finset (Fin 7)) := by
            by_contra h5; exact hiso4 ⟨5, h5⟩ (by simp [G])
          have hsub4 : ({0, 2, 3, 5} : Finset (Fin 7)) ⊆ ({x, y} : Finset (Fin 7)) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have hle4 := Finset.card_le_card hsub4
          rw [Finset.card_pair hxy] at hle4
          simp at hle4
        have hI_sub14 : I ⊆ ({1, 4} : Set (Fin 7)) := by
          rintro _ ⟨⟨z, hzS⟩, hisoz, rfl⟩
          rw [mem_isolatedVerts_iff] at hisoz
          fin_cases z
          · exact absurd h0 hzS
          · simp
          · exfalso
            by_cases h1s : (1 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
            · by_cases h3s : (3 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
              · have hS3 : ({0, 1, 3} : Finset (Fin 7)) ⊆ ({x, y} : Finset (Fin 7)) := by
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl <;> assumption
                have hc3 := Finset.card_le_card hS3
                rw [Finset.card_pair hxy] at hc3; simp at hc3
              · exact hisoz ⟨3, h3s⟩ (by simp [G])
            · exact hisoz ⟨1, h1s⟩ (by simp [G])
          · exfalso
            by_cases h1s : (1 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
            · by_cases h2s : (2 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
              · have hS3 : ({0, 1, 2} : Finset (Fin 7)) ⊆ ({x, y} : Finset (Fin 7)) := by
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl <;> assumption
                have hc3 := Finset.card_le_card hS3
                rw [Finset.card_pair hxy] at hc3; simp at hc3
              · exact hisoz ⟨2, h2s⟩ (by simp [G])
            · exact hisoz ⟨1, h1s⟩ (by simp [G])
          · simp
          · exfalso
            by_cases h4s : (4 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
            · by_cases h6s : (6 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
              · have hS3 : ({0, 4, 6} : Finset (Fin 7)) ⊆ ({x, y} : Finset (Fin 7)) := by
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl <;> assumption
                have hc3 := Finset.card_le_card hS3
                rw [Finset.card_pair hxy] at hc3; simp at hc3
              · exact hisoz ⟨6, h6s⟩ (by simp [G])
            · exact hisoz ⟨4, h4s⟩ (by simp [G])
          · exfalso
            by_cases h4s : (4 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
            · by_cases h5s : (5 : Fin 7) ∈ ({x, y} : Finset (Fin 7))
              · have hS3 : ({0, 4, 5} : Finset (Fin 7)) ⊆ ({x, y} : Finset (Fin 7)) := by
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl <;> assumption
                have hc3 := Finset.card_le_card hS3
                rw [Finset.card_pair hxy] at hc3; simp at hc3
              · exact hisoz ⟨5, h5s⟩ (by simp [G])
            · exact hisoz ⟨4, h4s⟩ (by simp [G])
        have hsub_single : ∃ w : Fin 7, I ⊆ ({w} : Set (Fin 7)) := by
          by_cases h1 : (1 : Fin 7) ∈ I
          · refine ⟨1, fun z hz ↦ ?_⟩
            have hz14 := hI_sub14 hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz14 ⊢
            rcases hz14 with rfl | rfl
            · exact rfl
            · exact absurd hz fun h4 ↦ hnot_both ⟨h1, h4⟩
          · refine ⟨4, fun z hz ↦ ?_⟩
            have hz14 := hI_sub14 hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz14 ⊢
            rcases hz14 with rfl | rfl
            · exact absurd hz h1
            · exact rfl
        obtain ⟨w, hwsub⟩ := hsub_single
        have hle1 : I.ncard ≤ 1 := (Set.ncard_le_ncard hwsub (Set.toFinite _)).trans (by simp)
        rw [Finset.card_pair hxy]
        omega
      · change I.ncard ≤ S.card - 1
        omega
  · by_cases hex : ∃ w : Fin 7, w ∉ S ∧ w ≠ 0
    · obtain ⟨w₀, hw₀S, hw₀0⟩ := hex
      have hiso0 : (G.induce (Sᶜ : Set (Fin 7))).isolatedVertsCard = 0 := by
        rw [isolatedVertsCard_def, Set.ncard_eq_zero (Set.toFinite _)]
        ext ⟨v, hv⟩
        simp only [mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype, Subtype.forall,
          Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
        by_cases hv0 : v = 0
        · subst hv0
          exact ⟨w₀, hw₀S, by simp [G, Ne.symm hw₀0]⟩
        · exact ⟨0, h0, by simp [G, hv0]⟩
      omega
    · push Not at hex
      have hsub6 : (Finset.univ.erase (0 : Fin 7)) ⊆ S := by
        intro w hw
        by_contra hwS
        exact Finset.ne_of_mem_erase hw (hex w hwS)
      have hcard6 : 6 ≤ S.card := by
        have hle := Finset.card_le_card hsub6
        simpa using hle
      omega

/-- ...yet $K_1 \vee (K_3 \cup K_3)$ is not `1`-factor-critical (deleting vertex `0` leaves two
odd components of order `3`). -/
theorem not_isKFactorCritical_join_one_two_triangles :
    let G : SimpleGraph (Fin 7) :=
      { Adj := fun u v ↦ u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u.val ≤ 3 ∧ v.val ≤ 3) ∨ (4 ≤ u.val ∧ 4 ≤ v.val))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    ¬ G.IsKFactorCritical 1 := by
  intro G hfc
  obtain ⟨M, hM⟩ := hfc.2 ({0} : Finset (Fin 7)) (Finset.card_singleton 0)
  have hcomp :
      ¬ ∃ N : (G.induce (({0} : Finset (Fin 7))ᶜ : Set (Fin 7))).Subgraph, N.IsPerfectMatching := by
    rw [tutte]
    push Not
    refine ⟨∅, ?_⟩
    simp only [IsTutteViolator, Set.ncard_empty]
    have hpos : 0 <
        ((⊤ : (G.induce (({0} : Finset (Fin 7))ᶜ : Set (Fin 7))).Subgraph).deleteVerts
          ∅).coe.oddComponents.ncard := by
      rw [Set.ncard_pos]
      let K := (⊤ : (G.induce (({0} : Finset (Fin 7))ᶜ : Set (Fin 7))).Subgraph).deleteVerts ∅
      let H := K.coe
      let v₀ : K.verts := ⟨⟨1, by decide⟩, by simp [K]⟩
      refine ⟨H.connectedComponentMk v₀, ?_⟩
      simp only [oddComponents, Set.mem_ofPred_eq]
      have hcard3 : (H.connectedComponentMk v₀).supp.ncard = 3 := by
        have hsupp : (H.connectedComponentMk v₀).supp =
            (({⟨⟨1, by decide⟩, by simp [K]⟩, ⟨⟨2, by decide⟩, by simp [K]⟩,
              ⟨⟨3, by decide⟩, by simp [K]⟩} : Finset K.verts) : Set K.verts) := by
          ext ⟨⟨x, hx0⟩, hxK⟩
          simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Finset.coe_insert,
            Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq,
            v₀]
          constructor
          · intro hreach
            have hwalk : ∀ z₁ z₂ : K.verts, H.Walk z₁ z₂ → z₂ = v₀ →
                z₁.val.val = 1 ∨ z₁.val.val = 2 ∨ z₁.val.val = 3 := by
              intro z₁ z₂ p
              induction p with
              | nil =>
                rintro rfl
                simp [v₀]
              | @cons b c d hadj _ ih =>
                intro hd
                have hc3 := ih hd
                rcases b with ⟨⟨⟨b, hb0⟩, hb0'⟩, _⟩
                rcases c with ⟨⟨⟨c, hc0⟩, hc0'⟩, _⟩
                simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton, Fin.ext_iff,
                  Fin.val_zero] at hb0' hc0'
                have hadj' : G.Adj ⟨b, hb0⟩ ⟨c, hc0⟩ := hadj.2.2
                simp only [G, ne_eq, Fin.ext_iff, Fin.val_zero] at hadj' hc3
                dsimp only
                by_cases hb1 : b = 1
                · exact Or.inl (Fin.ext hb1)
                · by_cases hb2 : b = 2
                  · exact Or.inr (Or.inl (Fin.ext hb2))
                  · exact Or.inr (Or.inr (Fin.ext (by simp only; omega)))
            rcases hreach with ⟨p⟩
            exact hwalk ⟨⟨x, hx0⟩, hxK⟩ v₀ p rfl
          · rintro (rfl | rfl | rfl)
            · exact Reachable.rfl
            · exact Adj.reachable (by simp [H, K, G])
            · exact Adj.reachable (by simp [H, K, G])
        rw [hsupp, Set.ncard_coe_finset]
        decide
      rw [hcard3]
      decide
    exact hpos
  exact hcomp ⟨M, hM⟩

end Witnesses

end SimpleGraph
