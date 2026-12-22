module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Size Ramsey Numbers, Chvátal's Clique Theorem, and Edge-Minimal Ramsey Graphs

This module develops two-color size Ramsey numbers and restricted size Ramsey numbers on top of
`SimpleGraph.IsEdgeRamsey₂`, `SimpleGraph.edgeRamseyNumber₂`, and `SimpleGraph.cliqueRamsey`:

1. **Size Ramsey and restricted size Ramsey numbers**: `SimpleGraph.sizeRamseyNumber₂` and
   `SimpleGraph.restrictedSizeRamseyNumber₂`, attainment on `Fin N`, threshold characterizations,
   symmetry, isomorphism invariance, monotonicity, and the binomial upper bound
   `r̂(H₀, H₁) ≤ r*(H₀, H₁) ≤ (edgeRamseyNumber₂ H₀ H₁).choose 2`.
2. **Chvátal's clique size Ramsey theorem**: the chromatic-number edge lower bound
   `(r + 1).choose 2 ≤ #G.edgeFinset` for non-`r`-colorable finite graphs, yielding
   `r̂(K_s, K_t) = r*(K_s, K_t) = (cliqueRamsey s t).choose 2`.
3. **Edge-minimal Ramsey host graphs and clique membership**: `SimpleGraph.IsEdgeMinimalRamsey₂`,
   existence of edge-minimal spanning subgraphs, isolate-free support reduction, and the
   clique-membership property for `(H₀, K_n)`.
4. **Exact small values and `[Nontrivial]` witnesses**: `r̂(K₂, K₂) = r*(K₂, K₂) = 1`,
   `r̂(K₃, K₃) = 15`, and positive/negative `IsEdgeMinimalRamsey₂` witnesses on `Fin 3`.

## Main declarations

- `SimpleGraph.sizeRamseyNumber₂`, `SimpleGraph.restrictedSizeRamseyNumber₂`: two-color size and
  restricted size Ramsey numbers, with attainment (`exists_isEdgeRamsey₂_*`), threshold
  equivalences (`sizeRamseyNumber₂_le_iff`, `restrictedSizeRamseyNumber₂_le_iff`,
  `le_sizeRamseyNumber₂_iff`, `le_sizeRamseyNumber₂_of_forall_card_edgeFinset`), symmetry
  (`*_comm`), isomorphism invariance (`*_congr`), monotonicity (`sizeRamseyNumber₂_mono`), and
  binomial upper bounds (`sizeRamseyNumber₂_le_restrictedSizeRamseyNumber₂`, `*_le_choose`).
- `SimpleGraph.choose_two_le_card_edgeFinset_of_not_colorable`,
  `SimpleGraph.sizeRamseyNumber₂_top_top_eq_choose`,
  `SimpleGraph.restrictedSizeRamseyNumber₂_top_top_eq_choose`: chromatic edge bound and Chvátal's
  clique size Ramsey theorem.
- `SimpleGraph.IsEdgeMinimalRamsey₂`, `SimpleGraph.exists_isEdgeMinimalRamsey₂_le`,
  `SimpleGraph.isEdgeRamsey₂_induce_support`, `SimpleGraph.isEdgeMinimalRamsey₂_induce_support`,
  `SimpleGraph.exists_isEdgeMinimalRamsey₂_support_univ`,
  `SimpleGraph.exists_isNClique_mem_of_isEdgeMinimalRamsey₂`: edge-minimal Ramsey host graphs and
  clique membership.
- `SimpleGraph.sizeRamseyNumber₂_top_fin_two`,
  `SimpleGraph.restrictedSizeRamseyNumber₂_top_fin_two`,
  `SimpleGraph.sizeRamseyNumber₂_top_fin_three_three`,
  `SimpleGraph.isEdgeMinimalRamsey₂_fromEdgeSet_fin_three`,
  `SimpleGraph.not_isEdgeMinimalRamsey₂_top_fin_three`,
  `SimpleGraph.exists_nontrivial_isEdgeMinimalRamsey₂_separation`: exact values and witnesses.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Size Ramsey Numbers and Restricted Size Ramsey Numbers -/

section DefsAndBounds

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

private lemma Iso.ncard_edgeSet_eq {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : G.edgeSet.ncard = G'.edgeSet.ncard := by
  rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr e.mapEdgeSet

variable {W₀ W₁ : Type*}

/-- The two-color size Ramsey number `r̂(H₀, H₁)`: the minimum edge count of a finite graph
`F : SimpleGraph (Fin N)` satisfying `F.IsEdgeRamsey₂ H₀ H₁`. -/
noncomputable def sizeRamseyNumber₂ (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : ℕ :=
  sInf {m : ℕ | ∃ (N : ℕ) (F : SimpleGraph (Fin N)), F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.sizeRamseyNumber₂`. -/
lemma sizeRamseyNumber₂_def (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    sizeRamseyNumber₂ H₀ H₁ =
      sInf {m : ℕ | ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
        F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard = m} := by rfl

/-- The two-color restricted size Ramsey number `r*(H₀, H₁)`: the minimum edge count of a graph
`F : SimpleGraph (Fin (edgeRamseyNumber₂ H₀ H₁))` satisfying `F.IsEdgeRamsey₂ H₀ H₁`. -/
noncomputable def restrictedSizeRamseyNumber₂ (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : ℕ :=
  sInf {m : ℕ | ∃ F : SimpleGraph (Fin (edgeRamseyNumber₂ H₀ H₁)),
    F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.restrictedSizeRamseyNumber₂`. -/
lemma restrictedSizeRamseyNumber₂_def (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    restrictedSizeRamseyNumber₂ H₀ H₁ =
      sInf {m : ℕ | ∃ F : SimpleGraph (Fin (edgeRamseyNumber₂ H₀ H₁)),
        F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard = m} := by rfl

/-- Attainment of `SimpleGraph.sizeRamseyNumber₂` on `Fin N` via `Set.ncard`. -/
theorem exists_isEdgeRamsey₂_ncard_edgeSet_eq_sizeRamseyNumber₂ [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard = sizeRamseyNumber₂ H₀ H₁ := by
  rw [sizeRamseyNumber₂_def]
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard = m})
    ⟨_, edgeRamseyNumber₂ H₀ H₁, ⊤, isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁, rfl⟩

/-- Attainment of `SimpleGraph.sizeRamseyNumber₂` stated with `Finset.card` of `edgeFinset`. -/
theorem exists_isEdgeRamsey₂_card_edgeFinset_eq_sizeRamseyNumber₂ [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∃ (N : ℕ) (F : SimpleGraph (Fin N)),
      F.IsEdgeRamsey₂ H₀ H₁ ∧ ∀ [DecidableRel F.Adj], #F.edgeFinset = sizeRamseyNumber₂ H₀ H₁ := by
  obtain ⟨N, F, hF, hcard⟩ := exists_isEdgeRamsey₂_ncard_edgeSet_eq_sizeRamseyNumber₂ H₀ H₁
  exact ⟨N, F, hF, (ncard_edgeSet_eq_card_edgeFinset F).symm.trans hcard⟩

/-- Attainment of `SimpleGraph.restrictedSizeRamseyNumber₂` via `Set.ncard`. -/
theorem exists_isEdgeRamsey₂_ncard_edgeSet_eq_restrictedSizeRamseyNumber₂ [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∃ F : SimpleGraph (Fin (edgeRamseyNumber₂ H₀ H₁)),
      F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard = restrictedSizeRamseyNumber₂ H₀ H₁ := by
  rw [restrictedSizeRamseyNumber₂_def]
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ F : SimpleGraph (Fin (edgeRamseyNumber₂ H₀ H₁)),
      F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard = m})
    ⟨_, ⊤, isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁, rfl⟩

/-- Attainment of `SimpleGraph.restrictedSizeRamseyNumber₂` via `Finset.card` of `edgeFinset`. -/
theorem exists_isEdgeRamsey₂_card_edgeFinset_eq_restrictedSizeRamseyNumber₂ [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∃ F : SimpleGraph (Fin (edgeRamseyNumber₂ H₀ H₁)),
      F.IsEdgeRamsey₂ H₀ H₁ ∧
        ∀ [DecidableRel F.Adj], #F.edgeFinset = restrictedSizeRamseyNumber₂ H₀ H₁ := by
  obtain ⟨F, hF, hcard⟩ := exists_isEdgeRamsey₂_ncard_edgeSet_eq_restrictedSizeRamseyNumber₂ H₀ H₁
  exact ⟨F, hF, (ncard_edgeSet_eq_card_edgeFinset F).symm.trans hcard⟩

/-- Upper bound for `SimpleGraph.sizeRamseyNumber₂` from any finite edge-Ramsey host graph `F`. -/
theorem sizeRamseyNumber₂_le_ncard_edgeSet {V : Type*} [Finite V] {F : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hF : F.IsEdgeRamsey₂ H₀ H₁) :
    sizeRamseyNumber₂ H₀ H₁ ≤ F.edgeSet.ncard := by
  cases nonempty_fintype V
  let e : F ≃g F.overFin rfl := F.overFinIso rfl
  rw [sizeRamseyNumber₂_def]
  exact Nat.sInf_le
    ⟨Fintype.card V, F.overFin rfl, e.isEdgeRamsey₂_iff.mp hF, e.ncard_edgeSet_eq.symm⟩

/-- Upper bound for `SimpleGraph.sizeRamseyNumber₂` in terms of `#F.edgeFinset`. -/
theorem sizeRamseyNumber₂_le_card_edgeFinset {V : Type*} [Fintype V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (hF : F.IsEdgeRamsey₂ H₀ H₁) : sizeRamseyNumber₂ H₀ H₁ ≤ #F.edgeFinset :=
  ncard_edgeSet_eq_card_edgeFinset F ▸ sizeRamseyNumber₂_le_ncard_edgeSet hF

/-- Upper bound for `SimpleGraph.restrictedSizeRamseyNumber₂` from a host graph of order
`edgeRamseyNumber₂ H₀ H₁`. -/
theorem restrictedSizeRamseyNumber₂_le_ncard_edgeSet {V : Type*} [Finite V] {F : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (hcard : Nat.card V = edgeRamseyNumber₂ H₀ H₁) (hF : F.IsEdgeRamsey₂ H₀ H₁) :
    restrictedSizeRamseyNumber₂ H₀ H₁ ≤ F.edgeSet.ncard := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard
  let e : F ≃g F.overFin hcard := F.overFinIso hcard
  rw [restrictedSizeRamseyNumber₂_def]
  exact Nat.sInf_le ⟨F.overFin hcard, e.isEdgeRamsey₂_iff.mp hF, e.ncard_edgeSet_eq.symm⟩

/-- Upper bound for `SimpleGraph.restrictedSizeRamseyNumber₂` in terms of `#F.edgeFinset`. -/
theorem restrictedSizeRamseyNumber₂_le_card_edgeFinset {V : Type*} [Fintype V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (hcard : Fintype.card V = edgeRamseyNumber₂ H₀ H₁) (hF : F.IsEdgeRamsey₂ H₀ H₁) :
    restrictedSizeRamseyNumber₂ H₀ H₁ ≤ #F.edgeFinset :=
  ncard_edgeSet_eq_card_edgeFinset F ▸
    restrictedSizeRamseyNumber₂_le_ncard_edgeSet (by rwa [Nat.card_eq_fintype_card]) hF

/-- Upper threshold characterization of `SimpleGraph.sizeRamseyNumber₂` for finite targets. -/
theorem sizeRamseyNumber₂_le_iff [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {m : ℕ} :
    sizeRamseyNumber₂ H₀ H₁ ≤ m ↔
      ∃ (N : ℕ) (F : SimpleGraph (Fin N)), F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard ≤ m := by
  refine ⟨fun hle ↦ ?_, fun ⟨_, _, hF, hle⟩ ↦ (sizeRamseyNumber₂_le_ncard_edgeSet hF).trans hle⟩
  obtain ⟨N, F, hF, hcard⟩ := exists_isEdgeRamsey₂_ncard_edgeSet_eq_sizeRamseyNumber₂ H₀ H₁
  exact ⟨N, F, hF, hcard ▸ hle⟩

/-- Upper threshold characterization of `SimpleGraph.restrictedSizeRamseyNumber₂`. -/
theorem restrictedSizeRamseyNumber₂_le_iff [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {m : ℕ} :
    restrictedSizeRamseyNumber₂ H₀ H₁ ≤ m ↔
      ∃ F : SimpleGraph (Fin (edgeRamseyNumber₂ H₀ H₁)),
        F.IsEdgeRamsey₂ H₀ H₁ ∧ F.edgeSet.ncard ≤ m := by
  refine ⟨fun hle ↦ ?_, fun ⟨F, hF, hle⟩ ↦
    (restrictedSizeRamseyNumber₂_le_ncard_edgeSet (by simp) hF).trans hle⟩
  obtain ⟨F, hF, hcard⟩ := exists_isEdgeRamsey₂_ncard_edgeSet_eq_restrictedSizeRamseyNumber₂ H₀ H₁
  exact ⟨F, hF, hcard ▸ hle⟩

/-- Lower threshold characterization of `SimpleGraph.sizeRamseyNumber₂` for finite targets. -/
theorem le_sizeRamseyNumber₂_iff [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {m : ℕ} :
    m ≤ sizeRamseyNumber₂ H₀ H₁ ↔
      ∀ (N : ℕ) (F : SimpleGraph (Fin N)), F.IsEdgeRamsey₂ H₀ H₁ → m ≤ F.edgeSet.ncard := by
  refine ⟨fun hm _ _ hF ↦ hm.trans (sizeRamseyNumber₂_le_ncard_edgeSet hF), fun h ↦ ?_⟩
  obtain ⟨N, F, hF, hcard⟩ := exists_isEdgeRamsey₂_ncard_edgeSet_eq_sizeRamseyNumber₂ H₀ H₁
  exact hcard ▸ h N F hF

/-- Convenience lower-bound criterion for `SimpleGraph.sizeRamseyNumber₂` via `#F.edgeFinset`. -/
theorem le_sizeRamseyNumber₂_of_forall_card_edgeFinset [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {m : ℕ}
    (h : ∀ (N : ℕ) (F : SimpleGraph (Fin N)) [DecidableRel F.Adj],
      F.IsEdgeRamsey₂ H₀ H₁ → m ≤ #F.edgeFinset) :
    m ≤ sizeRamseyNumber₂ H₀ H₁ := by
  refine le_sizeRamseyNumber₂_iff.mpr fun N F hF ↦ ?_
  classical
  rw [ncard_edgeSet_eq_card_edgeFinset]
  exact h N F hF

/-- Symmetry of `SimpleGraph.sizeRamseyNumber₂` under swapping the two target graphs. -/
theorem sizeRamseyNumber₂_comm (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    sizeRamseyNumber₂ H₀ H₁ = sizeRamseyNumber₂ H₁ H₀ := by
  rw [sizeRamseyNumber₂_def, sizeRamseyNumber₂_def]; congr 1; ext m
  exact exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_left' ⟨IsEdgeRamsey₂.symm, IsEdgeRamsey₂.symm⟩

/-- Symmetry of `SimpleGraph.restrictedSizeRamseyNumber₂` for finite target graphs. -/
theorem restrictedSizeRamseyNumber₂_comm [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    restrictedSizeRamseyNumber₂ H₀ H₁ = restrictedSizeRamseyNumber₂ H₁ H₀ := by
  rw [restrictedSizeRamseyNumber₂_def, restrictedSizeRamseyNumber₂_def, edgeRamseyNumber₂_comm]
  congr 1; ext m
  exact exists_congr fun _ ↦ and_congr_left' ⟨IsEdgeRamsey₂.symm, IsEdgeRamsey₂.symm⟩

/-- Invariance of `SimpleGraph.sizeRamseyNumber₂` under target graph isomorphisms. -/
theorem sizeRamseyNumber₂_congr {W₀' W₁' : Type*}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') : sizeRamseyNumber₂ H₀ H₁ = sizeRamseyNumber₂ H₀' H₁' := by
  rw [sizeRamseyNumber₂_def, sizeRamseyNumber₂_def]
  congr 1; ext m; simp_rw [isEdgeRamsey₂_iff_of_target_iso e₀ e₁]

/-- Invariance of `SimpleGraph.restrictedSizeRamseyNumber₂` under target graph isomorphisms. -/
theorem restrictedSizeRamseyNumber₂_congr {W₀' W₁' : Type*}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    restrictedSizeRamseyNumber₂ H₀ H₁ = restrictedSizeRamseyNumber₂ H₀' H₁' := by
  have hR : edgeRamseyNumber₂ H₀ H₁ = edgeRamseyNumber₂ H₀' H₁' := by
    rw [edgeRamseyNumber₂_def, edgeRamseyNumber₂_def]
    congr 1; ext N; exact isEdgeRamsey₂_iff_of_target_iso e₀ e₁
  rw [restrictedSizeRamseyNumber₂_def, restrictedSizeRamseyNumber₂_def, hR]
  congr 1; ext m; simp_rw [isEdgeRamsey₂_iff_of_target_iso e₀ e₁]

/-- Monotonicity of `SimpleGraph.sizeRamseyNumber₂` in both target graphs under `⊑`. -/
theorem sizeRamseyNumber₂_mono {W₀' W₁' : Type*} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (h₀ : H₀' ⊑ H₀) (h₁ : H₁' ⊑ H₁) : sizeRamseyNumber₂ H₀' H₁' ≤ sizeRamseyNumber₂ H₀ H₁ := by
  obtain ⟨_, _, hF, hcard⟩ := exists_isEdgeRamsey₂_ncard_edgeSet_eq_sizeRamseyNumber₂ H₀ H₁
  exact hcard ▸ sizeRamseyNumber₂_le_ncard_edgeSet (hF.mono_target h₀ h₁)

/-- The unrestricted size Ramsey number is at most the restricted size Ramsey number. -/
theorem sizeRamseyNumber₂_le_restrictedSizeRamseyNumber₂ [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    sizeRamseyNumber₂ H₀ H₁ ≤ restrictedSizeRamseyNumber₂ H₀ H₁ := by
  obtain ⟨_, hF, hcard⟩ := exists_isEdgeRamsey₂_ncard_edgeSet_eq_restrictedSizeRamseyNumber₂ H₀ H₁
  exact hcard ▸ sizeRamseyNumber₂_le_ncard_edgeSet hF

/-- Universal binomial upper bound for `SimpleGraph.restrictedSizeRamseyNumber₂`. -/
theorem restrictedSizeRamseyNumber₂_le_choose [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    restrictedSizeRamseyNumber₂ H₀ H₁ ≤ (edgeRamseyNumber₂ H₀ H₁).choose 2 := by
  have hle := restrictedSizeRamseyNumber₂_le_card_edgeFinset (Fintype.card_fin _)
    (isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁)
  rwa [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hle

/-- Universal binomial upper bound for `SimpleGraph.sizeRamseyNumber₂`. -/
theorem sizeRamseyNumber₂_le_choose [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    sizeRamseyNumber₂ H₀ H₁ ≤ (edgeRamseyNumber₂ H₀ H₁).choose 2 :=
  (sizeRamseyNumber₂_le_restrictedSizeRamseyNumber₂ H₀ H₁).trans
    (restrictedSizeRamseyNumber₂_le_choose H₀ H₁)

end DefsAndBounds

/-! ### 2. Chromatic Edge Bound and Chvátal's Clique Size Ramsey Theorem -/

section Chvatal

/-- **Chromatic-number edge lower bound.** Any finite simple graph `G` that is not properly
`r`-colorable has at least `(r + 1).choose 2` edges. -/
theorem choose_two_le_card_edgeFinset_of_not_colorable {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (h : ¬ G.Colorable r) :
    (r + 1).choose 2 ≤ #G.edgeFinset := by
  classical
  have hne : {n : ℕ | G.Colorable n}.Nonempty := ⟨Fintype.card V, G.colorable_of_fintype⟩
  set m := sInf {n : ℕ | G.Colorable n}
  have hm_col : G.Colorable m := Nat.sInf_mem hne
  have hrm : r + 1 ≤ m := by by_contra! hlt; exact h (hm_col.mono (by omega))
  refine (Nat.choose_le_choose 2 hrm).trans ?_
  let c : G.Coloring (Fin m) := hm_col.some
  have hpair : ∀ i j : Fin m, i ≠ j → ∃ u v : V, G.Adj u v ∧ c u = i ∧ c v = j := by
    intro i j hij; by_contra! hno
    let f : Fin m → {x : Fin m // x ≠ j} := fun x ↦ if hx : x = j then ⟨i, hij⟩ else ⟨x, hx⟩
    have hf_valid : ∀ {u v : V}, G.Adj u v → f (c u) ≠ f (c v) := by
      intro u v huv heq
      have hne_c : c u ≠ c v := c.valid huv
      have hval : (f (c u)).val = (f (c v)).val := congrArg Subtype.val heq
      by_cases hu : c u = j
      · have hv : c v ≠ j := fun h' ↦ hne_c (hu.trans h'.symm)
        simp only [f, hu, hv, ↓reduceDIte] at hval; exact hno v u huv.symm hval.symm hu
      · by_cases hv : c v = j
        · simp only [f, hu, hv, ↓reduceDIte] at hval; exact hno u v huv hval hv
        · simp only [f, hu, hv, ↓reduceDIte] at hval; exact hne_c hval
    have hcol : G.Colorable (m - 1) := by
      have hcard : Fintype.card {x : Fin m // x ≠ j} = m - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      exact hcard ▸ (Coloring.mk (fun v ↦ f (c v)) hf_valid).colorable
    have hm_le : m ≤ m - 1 := Nat.sInf_le hcol
    have hm_pos : 1 ≤ m := Fin.pos i
    omega
  have hsub : (⊤ : SimpleGraph (Fin m)).edgeFinset ⊆ G.edgeFinset.image (Sym2.map c) := by
    intro e he; rw [mem_edgeFinset] at he
    induction e using Sym2.inductionOn with | mk i j =>
    obtain ⟨u, v, huv, hcu, hcv⟩ := hpair i j he
    exact Finset.mem_image.mpr ⟨s(u, v), mem_edgeFinset.mpr huv, by simp [hcu, hcv]⟩
  calc m.choose 2
      = #(⊤ : SimpleGraph (Fin m)).edgeFinset := by
          rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    _ ≤ #(G.edgeFinset.image (Sym2.map c)) := Finset.card_le_card hsub
    _ ≤ #G.edgeFinset := Finset.card_image_le

/-- **Chvátal's clique size Ramsey theorem.** For all `s, t : ℕ`, the two-color size Ramsey number
of complete graphs `(K_s, K_t)` equals `(cliqueRamsey s t).choose 2`. -/
theorem sizeRamseyNumber₂_top_top_eq_choose (s t : ℕ) :
    sizeRamseyNumber₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) =
      (cliqueRamsey s t).choose 2 := by
  apply le_antisymm
  · rw [cliqueRamsey_def]; exact sizeRamseyNumber₂_le_choose _ _
  · by_cases hr : cliqueRamsey s t ≤ 1
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    · set r := cliqueRamsey s t - 1
      have hr1 : r + 1 = cliqueRamsey s t := by omega
      have hnotR : ¬ (⊤ : SimpleGraph (Fin r)).IsEdgeRamsey₂
          (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) :=
        lt_cliqueRamsey_iff.mp (by omega)
      rw [isEdgeRamsey₂_iff] at hnotR; push Not at hnotR
      obtain ⟨C₀, hno0, hno1⟩ := hnotR
      refine le_sizeRamseyNumber₂_of_forall_card_edgeFinset fun N F _ hF ↦ ?_
      have hnc : ¬ F.Colorable r := by
        rintro ⟨φ⟩
        have hpull : ∀ (k : ℕ) (i : Fin 2),
            (⊤ : SimpleGraph (Fin k)) ⊑ (C₀.pullback φ).labelGraph i →
              (⊤ : SimpleGraph (Fin k)) ⊑ C₀.labelGraph i := by
          rintro k i ⟨g⟩
          have hadj : ∀ {x y : Fin k}, x ≠ y → (C₀.labelGraph i).Adj (φ (g x)) (φ (g y)) := by
            intro x y hxy
            obtain ⟨hFadj, hC⟩ := (EdgeLabeling.labelGraph_adj (g x) (g y)).mp (g.toHom.map_adj hxy)
            exact (EdgeLabeling.labelGraph_adj (φ (g x)) (φ (g y))).mpr ⟨φ.map_adj hFadj, hC⟩
          exact ⟨⟨⟨fun x ↦ φ (g x), fun hxy ↦ hadj hxy⟩,
            fun x y hxy ↦ by_contra fun hne ↦ (hadj hne).ne hxy⟩⟩
        rcases isEdgeRamsey₂_iff.mp hF (C₀.pullback φ) with h0 | h1
        · obtain ⟨g⟩ := hpull s 0 h0; exact hno0.false g
        · obtain ⟨g⟩ := hpull t 1 h1; exact hno1.false g
      rw [← hr1]
      exact choose_two_le_card_edgeFinset_of_not_colorable F hnc

/-- **Chvátal's theorem for restricted size Ramsey numbers.** For all `s, t : ℕ`,
`restrictedSizeRamseyNumber₂ K_s K_t = (cliqueRamsey s t).choose 2`. -/
theorem restrictedSizeRamseyNumber₂_top_top_eq_choose (s t : ℕ) :
    restrictedSizeRamseyNumber₂ (⊤ : SimpleGraph (Fin s)) (⊤ : SimpleGraph (Fin t)) =
      (cliqueRamsey s t).choose 2 := by
  apply le_antisymm
  · rw [cliqueRamsey_def]; exact restrictedSizeRamseyNumber₂_le_choose _ _
  · rw [← sizeRamseyNumber₂_top_top_eq_choose]
    exact sizeRamseyNumber₂_le_restrictedSizeRamseyNumber₂ _ _

end Chvatal

/-! ### 3. Edge-Minimal Ramsey Host Graphs and Clique Membership -/

section EdgeMinimal

private lemma isContained_induce_support_labelGraph {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hH : H.support = Set.univ) (C : (G.induce G.support).EdgeLabeling (Fin 2))
    (i : Fin 2)
    (h : H ⊑ (EdgeLabeling.mk
      (fun u v huv ↦ C.get ⟨u, (mem_support G).mpr ⟨v, huv⟩⟩
        ⟨v, (mem_support G).mpr ⟨u, huv.symm⟩⟩ huv)
      (fun _ _ _ ↦ C.get_comm _ _ _)).labelGraph i) : H ⊑ C.labelGraph i := by
  obtain ⟨f⟩ := h
  have hf_supp : ∀ w : W, f w ∈ G.support := fun w ↦ by
    obtain ⟨w', hww'⟩ := (mem_support H).mp (hH.symm ▸ Set.mem_univ w)
    exact (mem_support G).mpr ⟨f w', EdgeLabeling.labelGraph_le _ (f.toHom.map_adj hww')⟩
  refine ⟨⟨⟨fun w ↦ ⟨f w, hf_supp w⟩, fun {x y} hxy ↦ ?_⟩,
    fun x y hxy ↦ f.injective (congrArg Subtype.val hxy)⟩⟩
  obtain ⟨hadj, hC'⟩ := (EdgeLabeling.labelGraph_adj (f x) (f y)).mp (f.toHom.map_adj hxy)
  exact (EdgeLabeling.labelGraph_adj (⟨f x, hf_supp x⟩ : G.support)
    (⟨f y, hf_supp y⟩ : G.support)).mpr ⟨hadj, hC'⟩

private lemma ncard_edgeSet_induce_of_support_subset {V : Type*} [Finite V] (G : SimpleGraph V)
    {s : Set V} (hs : G.support ⊆ s) : (G.induce s).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  cases nonempty_fintype V
  rw [ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset]
  exact card_edgeFinset_induce_of_support_subset hs

variable {V W₀ W₁ : Type*}

/-- A simple graph `G` is edge-minimal two-color Ramsey for `(H₀, H₁)` if `G` satisfies
`IsEdgeRamsey₂ H₀ H₁` and no proper spanning subgraph `G' < G` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
def IsEdgeMinimalRamsey₂ (G : SimpleGraph V) (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : Prop :=
  G.IsEdgeRamsey₂ H₀ H₁ ∧ ∀ G' < G, ¬ G'.IsEdgeRamsey₂ H₀ H₁

/-- Definitional unfolding of `SimpleGraph.IsEdgeMinimalRamsey₂`. -/
lemma isEdgeMinimalRamsey₂_def (G : SimpleGraph V) (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    G.IsEdgeMinimalRamsey₂ H₀ H₁ =
      (G.IsEdgeRamsey₂ H₀ H₁ ∧ ∀ G' < G, ¬ G'.IsEdgeRamsey₂ H₀ H₁) := by rfl

/-- Characterization of `SimpleGraph.IsEdgeMinimalRamsey₂`. -/
@[simp, grind =]
lemma isEdgeMinimalRamsey₂_iff {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    G.IsEdgeMinimalRamsey₂ H₀ H₁ ↔
      G.IsEdgeRamsey₂ H₀ H₁ ∧ ∀ G' < G, ¬ G'.IsEdgeRamsey₂ H₀ H₁ := by rfl

/-- Symmetry of `SimpleGraph.IsEdgeMinimalRamsey₂` under swapping the two target graphs. -/
theorem IsEdgeMinimalRamsey₂.symm {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h : G.IsEdgeMinimalRamsey₂ H₀ H₁) : G.IsEdgeMinimalRamsey₂ H₁ H₀ :=
  ⟨h.1.symm, fun G' hlt hR ↦ h.2 G' hlt hR.symm⟩

private lemma isEdgeMinimalRamsey₂_of_iso {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (e : G ≃g G') (hG : G.IsEdgeMinimalRamsey₂ H₀ H₁) : G'.IsEdgeMinimalRamsey₂ H₀ H₁ := by
  refine ⟨e.isEdgeRamsey₂_iff.mp hG.1, fun G₁ hlt hR ↦ ?_⟩
  let G₀ : SimpleGraph V := G₁.comap e
  have hle : G₀ ≤ G := fun x y hxy ↦ e.map_rel_iff.mp (hlt.le hxy)
  have hne : G₀ ≠ G := fun heq ↦ hlt.ne <| by
    ext u v
    have h1 := congrArg (fun H : SimpleGraph V ↦ H.Adj (e.symm u) (e.symm v)) heq
    simpa [G₀, e.symm.map_rel_iff] using h1
  have hf₀ : G₀ ≃g G₁ := { toEquiv := e.toEquiv, map_rel_iff' := Iff.rfl }
  exact hG.2 G₀ (lt_of_le_of_ne hle hne) (hf₀.isEdgeRamsey₂_iff.mpr hR)

/-- Invariance of `SimpleGraph.IsEdgeMinimalRamsey₂` under host graph isomorphism. -/
theorem Iso.isEdgeMinimalRamsey₂_iff {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (e : G ≃g G') :
    G.IsEdgeMinimalRamsey₂ H₀ H₁ ↔ G'.IsEdgeMinimalRamsey₂ H₀ H₁ :=
  ⟨isEdgeMinimalRamsey₂_of_iso e, isEdgeMinimalRamsey₂_of_iso e.symm⟩

/-- Every finite two-color edge-Ramsey host graph `G` contains an edge-minimal spanning subgraph
`G' ≤ G` that is still edge-Ramsey for `(H₀, H₁)`. -/
theorem exists_isEdgeMinimalRamsey₂_le [Finite V] {G : SimpleGraph V} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} (hG : G.IsEdgeRamsey₂ H₀ H₁) :
    ∃ G' ≤ G, G'.IsEdgeMinimalRamsey₂ H₀ H₁ := by
  classical
  cases nonempty_fintype V
  suffices haux : ∀ n : ℕ, ∀ G : SimpleGraph V, #G.edgeFinset = n →
      G.IsEdgeRamsey₂ H₀ H₁ → ∃ G' ≤ G, G'.IsEdgeMinimalRamsey₂ H₀ H₁ from haux _ G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hn hG
    by_cases hmin : ∀ G' < G, ¬ G'.IsEdgeRamsey₂ H₀ H₁
    · exact ⟨G, le_rfl, hG, hmin⟩
    · push Not at hmin; obtain ⟨G₁, hlt, hR₁⟩ := hmin
      have hssub : G₁.edgeFinset ⊂ G.edgeFinset := Finset.ssubset_iff_subset_ne.mpr
        ⟨edgeFinset_mono hlt.le, fun heq ↦ hlt.ne (edgeFinset_inj.mp heq)⟩
      obtain ⟨G', hle, hmin'⟩ := ih #G₁.edgeFinset (hn ▸ Finset.card_lt_card hssub) G₁ rfl hR₁
      exact ⟨G', hle.trans hlt.le, hmin'⟩

/-- If neither target graph has isolated vertices (`H₀.support = Set.univ` and
`H₁.support = Set.univ`), restricting `G` to `G.support` preserves `IsEdgeRamsey₂`. -/
theorem isEdgeRamsey₂_induce_support {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h₀ : H₀.support = Set.univ) (h₁ : H₁.support = Set.univ) (hG : G.IsEdgeRamsey₂ H₀ H₁) :
    (G.induce G.support).IsEdgeRamsey₂ H₀ H₁ := by
  rw [isEdgeRamsey₂_iff] at hG ⊢; intro C
  let C' : G.EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk
      (fun u v huv ↦ C.get ⟨u, (mem_support G).mpr ⟨v, huv⟩⟩
        ⟨v, (mem_support G).mpr ⟨u, huv.symm⟩⟩ huv)
      (fun _ _ _ ↦ C.get_comm _ _ _)
  rcases hG C' with hc₀ | hc₁
  exacts [Or.inl (isContained_induce_support_labelGraph h₀ C 0 hc₀),
    Or.inr (isContained_induce_support_labelGraph h₁ C 1 hc₁)]

/-- If neither target graph has isolated vertices, restricting an edge-minimal Ramsey host graph
`G` to `G.support` preserves `IsEdgeMinimalRamsey₂`. -/
theorem isEdgeMinimalRamsey₂_induce_support {G : SimpleGraph V} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} (h₀ : H₀.support = Set.univ) (h₁ : H₁.support = Set.univ)
    (hG : G.IsEdgeMinimalRamsey₂ H₀ H₁) : (G.induce G.support).IsEdgeMinimalRamsey₂ H₀ H₁ := by
  refine ⟨isEdgeRamsey₂_induce_support h₀ h₁ hG.1, fun G' hlt hR' ↦ ?_⟩
  let G₁ : SimpleGraph V := G'.map (Function.Embedding.subtype (· ∈ G.support))
  have hle : G₁ ≤ G := fun u v huv ↦ by
    obtain ⟨_, _, hab, rfl, rfl⟩ := (map_adj (Function.Embedding.subtype _) G' u v).mp huv
    exact hlt.le hab
  have hne : G₁ ≠ G := fun heq ↦ hlt.ne <| by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    have h1 := congrArg (fun K : SimpleGraph V ↦ K.Adj u v) heq
    change (G'.map (Function.Embedding.subtype (· ∈ G.support))).Adj u v = G.Adj u v at h1
    rw [map_adj] at h1
    change G'.Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔ G.Adj u v; rw [← h1]
    exact ⟨fun huv ↦ ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, rfl, rfl⟩,
      fun ⟨⟨_, _⟩, ⟨_, _⟩, hab, h1, h2⟩ ↦ by cases h1; cases h2; exact hab⟩
  have hsub : G' ⊑ G₁ :=
    ⟨⟨⟨Subtype.val, fun {u v} huv ↦
      (map_adj (Function.Embedding.subtype _) G' u.val v.val).mpr ⟨u, v, huv, rfl, rfl⟩⟩,
      Subtype.val_injective⟩⟩
  exact hG.2 G₁ (lt_of_le_of_ne hle hne) (hsub.isEdgeRamsey₂ hR')

/-- Every finite two-color edge-Ramsey host graph `G` for isolate-free target graphs `(H₀, H₁)`
admits `S : Finset V` and an edge-minimal isolate-free Ramsey host graph `G' ≤ G.induce (S : Set V)`
with at most `#G.edgeFinset` edges. -/
theorem exists_isEdgeMinimalRamsey₂_support_univ [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h₀ : H₀.support = Set.univ) (h₁ : H₁.support = Set.univ) (hG : G.IsEdgeRamsey₂ H₀ H₁) :
    ∃ (S : Finset V) (G' : SimpleGraph S),
      G' ≤ G.induce (S : Set V) ∧ G'.IsEdgeMinimalRamsey₂ H₀ H₁ ∧ G'.support = Set.univ ∧
        ∀ [DecidableRel G'.Adj], #G'.edgeFinset ≤ #G.edgeFinset := by
  classical
  obtain ⟨G₀, hle, hmin⟩ := exists_isEdgeMinimalRamsey₂_le hG
  let S : Finset V := G₀.support.toFinset
  have hS : (S : Set V) = G₀.support := Set.coe_toFinset G₀.support
  let e : G₀.induce G₀.support ≃g G₀.induce (S : Set V) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hS.symm ▸ hx⟩, invFun := fun ⟨x, hx⟩ ↦ ⟨x, hS ▸ hx⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  refine ⟨S, G₀.induce (S : Set V), fun _ _ h ↦ hle h,
    e.isEdgeMinimalRamsey₂_iff.mp (isEdgeMinimalRamsey₂_induce_support h₀ h₁ hmin), ?_, ?_⟩
  · ext ⟨v, hv⟩
    simp only [Set.mem_univ, iff_true, mem_support]
    obtain ⟨w, hvw⟩ := (mem_support G₀).mp (Set.mem_toFinset.mp hv)
    exact ⟨⟨w, Set.mem_toFinset.mpr ((mem_support G₀).mpr ⟨v, hvw.symm⟩)⟩, hvw⟩
  · intro _
    rw [← ncard_edgeSet_eq_card_edgeFinset, ← ncard_edgeSet_eq_card_edgeFinset]
    exact (ncard_edgeSet_induce_of_support_subset G₀ hS.symm.subset).le.trans
      (Set.ncard_le_ncard (edgeSet_mono hle))

end EdgeMinimal

section CliqueMembership

/-- **Clique-membership lemma for edge-minimal Ramsey host graphs.** If `G` is edge-minimal
two-color Ramsey for `(H₀, K_n)` where `H₀` has no isolated vertices (`H₀.support = Set.univ`),
then every non-isolated vertex `v ∈ G.support` lies in an `n`-clique of `G`. -/
theorem exists_isNClique_mem_of_isEdgeMinimalRamsey₂ {V W₀ : Type*}
    {G : SimpleGraph V} {H₀ : SimpleGraph W₀} {n : ℕ}
    (hG : G.IsEdgeMinimalRamsey₂ H₀ (⊤ : SimpleGraph (Fin n)))
    (h₀ : H₀.support = Set.univ) {v : V} (hv : v ∈ G.support) :
    ∃ C : Finset V, v ∈ C ∧ G.IsNClique n C := by
  classical
  by_contra! hno
  let G' : SimpleGraph V := G.deleteIncidenceSet v
  have hlt : G' < G := lt_of_le_of_ne (G.deleteIncidenceSet_le v) fun heq ↦ by
    obtain ⟨u, huv⟩ := (mem_support G).mp hv
    exact (deleteIncidenceSet_adj.mp (heq ▸ huv)).2.1 rfl
  refine hG.2 G' hlt (isEdgeRamsey₂_iff.mpr fun C' ↦ ?_)
  let C : G.EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk
      (fun x y hxy ↦ if h : x ≠ v ∧ y ≠ v then
        C'.get x y (deleteIncidenceSet_adj.mpr ⟨hxy, h.1, h.2⟩) else 1)
      (fun x y hxy ↦ by
        split_ifs with h₁ h₂ h₂
        · exact C'.get_comm _ _ _
        · exact (h₂ ⟨h₁.2, h₁.1⟩).elim
        · exact (h₁ ⟨h₂.2, h₂.1⟩).elim
        · rfl)
  have hC_proj : ∀ {x y : V} {c : Fin 2}, x ≠ v → y ≠ v →
      (C.labelGraph c).Adj x y → (C'.labelGraph c).Adj x y := by
    intro x y c hx hy hxy
    obtain ⟨hadj, hCc⟩ := (EdgeLabeling.labelGraph_adj x y).mp hxy
    have hne : x ≠ v ∧ y ≠ v := ⟨hx, hy⟩
    change C.get x y hadj = c at hCc
    rw [EdgeLabeling.get_mk] at hCc; split_ifs at hCc
    exact (EdgeLabeling.labelGraph_adj x y).mpr
      ⟨deleteIncidenceSet_adj.mpr ⟨hadj, hx, hy⟩, hCc⟩
  rcases isEdgeRamsey₂_iff.mp hG.1 C with h0 | h1
  · obtain ⟨f⟩ := h0
    have hf_ne : ∀ w : W₀, f w ≠ v := fun w hfw ↦ by
      obtain ⟨w', hww'⟩ := (mem_support H₀).mp (h₀.symm ▸ Set.mem_univ w)
      obtain ⟨hadj, hC0⟩ := (EdgeLabeling.labelGraph_adj (f w) (f w')).mp (f.toHom.map_adj hww')
      have hne : ¬ (f w ≠ v ∧ f w' ≠ v) := fun ⟨h1, _⟩ ↦ h1 hfw
      change C.get (f w) (f w') hadj = 0 at hC0
      rw [EdgeLabeling.get_mk] at hC0; split_ifs at hC0
      exact one_ne_zero hC0
    exact Or.inl ⟨⟨⟨f, fun hxy ↦ hC_proj (hf_ne _) (hf_ne _) (f.toHom.map_adj hxy)⟩, f.injective⟩⟩
  · obtain ⟨g⟩ := h1
    have hg_ne : ∀ i : Fin n, g i ≠ v := fun i hgi ↦ by
      let K : Finset V := Finset.univ.image g
      have hvK : v ∈ K := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hgi⟩
      have hK_clique : G.IsClique (K : Set V) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_image] at ha hb
        obtain ⟨i₁, -, rfl⟩ := ha; obtain ⟨i₂, -, rfl⟩ := hb
        exact C.labelGraph_le (g.toHom.map_adj (fun h ↦ hab (congrArg g h)))
      have hK_card : #K = n :=
        (Finset.card_image_of_injective Finset.univ (f := fun x : Fin n ↦ g x)
          (fun _ _ h ↦ g.injective h)).trans (Finset.card_fin n)
      exact hno K hvK ⟨hK_clique, hK_card⟩
    exact Or.inr ⟨⟨⟨g, fun hij ↦ hC_proj (hg_ne _) (hg_ne _) (g.toHom.map_adj hij)⟩, g.injective⟩⟩

end CliqueMembership

/-! ### 4. Exact Small Values and `[Nontrivial]` Witnesses -/

section Witnesses

/-- Exact size Ramsey number `sizeRamseyNumber₂ K₂ K₂ = 1`. -/
theorem sizeRamseyNumber₂_top_fin_two :
    sizeRamseyNumber₂ (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [sizeRamseyNumber₂_top_top_eq_choose, cliqueRamsey_two_left (by decide)]; rfl

/-- Exact restricted size Ramsey number `restrictedSizeRamseyNumber₂ K₂ K₂ = 1`. -/
theorem restrictedSizeRamseyNumber₂_top_fin_two :
    restrictedSizeRamseyNumber₂ (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) = 1 := by
  rw [restrictedSizeRamseyNumber₂_top_top_eq_choose, cliqueRamsey_two_left (by decide)]; rfl

/-- Exact size Ramsey number `sizeRamseyNumber₂ K₃ K₃ = 15`. -/
theorem sizeRamseyNumber₂_top_fin_three_three :
    sizeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) = 15 := by
  rw [sizeRamseyNumber₂_top_top_eq_choose, cliqueRamsey_three_three]; rfl

/-- Positive witness on `Fin 3`: a single-edge subgraph (`K₂` plus an isolated vertex) is
edge-minimal two-color Ramsey for `(K₂, K₂)`. -/
theorem isEdgeMinimalRamsey₂_fromEdgeSet_fin_three :
    (SimpleGraph.fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))).IsEdgeMinimalRamsey₂
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
  have h01 : G.Adj 0 1 := by simp [G, fromEdgeSet_adj]
  refine ⟨isEdgeRamsey₂_iff.mpr fun C ↦ ?_, fun G' hlt hR' ↦ ?_⟩
  · have hcopy : ∀ (i : Fin 2), C ⟨s(0, 1), h01⟩ = i →
        (⊤ : SimpleGraph (Fin 2)) ⊑ C.labelGraph i := fun i hi ↦ by
      refine ⟨⟨⟨Fin.castLEEmb (by decide), fun {x y} hxy ↦ ?_⟩,
        (Fin.castLEEmb (by decide)).injective⟩⟩
      fin_cases x <;> fin_cases y
      · exact (hxy rfl).elim
      · exact (EdgeLabeling.labelGraph_adj 0 1).mpr ⟨h01, hi⟩
      · exact ((EdgeLabeling.labelGraph_adj 0 1).mpr ⟨h01, hi⟩).symm
      · exact (hxy rfl).elim
    cases hc : C ⟨s(0, 1), h01⟩ using Fin.cases with
    | zero => exact Or.inl (hcopy 0 hc)
    | succ j => rw [Subsingleton.elim j 0] at hc; exact Or.inr (hcopy 1 hc)
  · have hnot01 : ¬ G'.Adj 0 1 := fun hG'01 ↦ hlt.ne <| by
      ext x y; refine ⟨fun h ↦ hlt.le h, fun h ↦ ?_⟩
      rcases Sym2.eq_iff.mp (by simpa [G, fromEdgeSet_adj] using h.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hG'01, hG'01.symm]
    have hbot : G' = ⊥ := by
      ext x y; simp only [bot_adj, iff_false]; intro hG'xy
      rcases Sym2.eq_iff.mp (by simpa [G, fromEdgeSet_adj] using (hlt.le hG'xy).1) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hnot01 hG'xy, hnot01 hG'xy.symm]
    exact not_isEdgeRamsey₂_bot_fin_three (hbot ▸ hR')

/-- Negative witness on `Fin 3`: `K₃` is not edge-minimal two-color Ramsey for `(K₂, K₂)`. -/
theorem not_isEdgeMinimalRamsey₂_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsEdgeMinimalRamsey₂
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) := by
  intro h
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1)}
  have hlt : G < (⊤ : SimpleGraph (Fin 3)) := lt_of_le_of_ne le_top fun heq ↦ by
    have h02 : G.Adj 0 2 := heq.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
    have hmem : s((0 : Fin 3), 2) = s(0, 1) := by simpa [G, fromEdgeSet_adj] using h02.1
    rcases Sym2.eq_iff.mp hmem with ⟨_, h21⟩ | ⟨h01, _⟩
    · exact (by decide : (2 : Fin 3) ≠ 1) h21
    · exact (by decide : (0 : Fin 3) ≠ 1) h01
  exact h.2 G hlt isEdgeMinimalRamsey₂_fromEdgeSet_fin_three.1

/-- Positive and negative separation witness for `SimpleGraph.IsEdgeMinimalRamsey₂` on `Fin 3`. -/
theorem exists_nontrivial_isEdgeMinimalRamsey₂_separation :
    Nontrivial (Fin 3) ∧
      (∃ G : SimpleGraph (Fin 3),
        G.IsEdgeMinimalRamsey₂ (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) ∧
      (∃ G : SimpleGraph (Fin 3),
        ¬ G.IsEdgeMinimalRamsey₂ (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) :=
  ⟨inferInstance, ⟨_, isEdgeMinimalRamsey₂_fromEdgeSet_fin_three⟩,
    ⟨⊤, not_isEdgeMinimalRamsey₂_top_fin_three⟩⟩

end Witnesses

end SimpleGraph
