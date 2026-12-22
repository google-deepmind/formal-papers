module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Pippenger--Golumbic Graph Inducibility

This module develops Pippenger--Golumbic (1975) graph inducibility theory for finite simple graphs.
For finite graphs `H` on `U` and `G` on `V`, `SimpleGraph.inducedSubgraphCount H G` counts the
`|U|`-element subsets `S ⊆ V` with `G.induce S ≃g H`, and
`SimpleGraph.inducedSubgraphDensity H G` normalizes by `|V|.choose |U|`. Double counting over
`m`-element subsets gives exact averaging identities, proving `SimpleGraph.maxInducedDensity H`
is antitone on `Set.Ici |U|` and hence converges to `SimpleGraph.inducibility H`. We also
formalize complement invariance, `SimpleGraph.IsSelfComplementary`, asymptotic criteria, exact
values for `⊤`/`⊥`, and concrete separation witnesses (`pathGraph 4`, `⊤` on `Fin 4`, and
`pathGraph 3`).

## Main declarations

- `SimpleGraph.inducedSubgraphCount`, `SimpleGraph.inducedSubgraphDensity`: induced copy count and
  density of `H` in `G`.
- `SimpleGraph.sum_inducedSubgraphCount_induce_powersetCard`,
  `SimpleGraph.sum_inducedSubgraphDensity_induce_powersetCard`,
  `SimpleGraph.sum_inducedSubgraphDensity_induce_fin_succ`: `m`-subset and `(n + 1)`-to-`n`
  averaging identities.
- `SimpleGraph.maxInducedCount`, `SimpleGraph.maxInducedDensity`,
  `SimpleGraph.maxInducedDensity_succ_le`, `SimpleGraph.antitoneOn_maxInducedDensity`,
  `SimpleGraph.inducibility`, `SimpleGraph.tendsto_maxInducedDensity_inducibility`: extremal
  density, Pippenger--Golumbic monotonicity, and inducibility limit.
- `SimpleGraph.inducibility_compl`, `SimpleGraph.inducibility_top`, `SimpleGraph.inducibility_bot`,
  `SimpleGraph.le_inducibility_of_seq`, `SimpleGraph.inducibility_le_of_eventually`: invariance,
  exact values, and asymptotic bounds.
- `SimpleGraph.IsSelfComplementary`,
  `SimpleGraph.IsSelfComplementary.inducedSubgraphDensity_compl_eq`,
  `SimpleGraph.isSelfComplementary_pathGraph_four`,
  `SimpleGraph.not_isSelfComplementary_top_fin_four`,
  `SimpleGraph.inducibility_pathGraph_three_le`,
  `SimpleGraph.inducibility_pathGraph_three_lt_one`: self-complementarity and witnesses.
-/

public section

namespace SimpleGraph

open Filter
open scoped Topology

/-! ### Internal graph-isomorphism helpers -/

private def isoCompl {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    simp only [compl_adj, RelIso.coe_fn_toEquiv, e.injective.ne_iff, e.map_adj_iff]

private lemma induce_compl_eq {V : Type*} (G : SimpleGraph V) (s : Set V) :
    Gᶜ.induce s = (G.induce s)ᶜ := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [comap_adj, Function.Embedding.coe_subtype, compl_adj, ne_eq, Subtype.mk.injEq]

private lemma mem_map_subtype_iff {V : Type*} {T : Finset V} {S' : Finset (T : Set V)} {x : V} :
    x ∈ ((S'.map (Function.Embedding.subtype _)) : Set V) ↔
      ∃ hx : x ∈ T, ⟨x, hx⟩ ∈ S' := by
  simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe,
    Subtype.exists, exists_and_right, exists_eq_right]

private def induceSubsetIso {V : Type*} (G : SimpleGraph V) {T : Finset V}
    (S' : Finset (T : Set V)) :
    (G.induce (T : Set V)).induce (S' : Set (T : Set V)) ≃g
      G.induce ((S'.map (Function.Embedding.subtype _)) : Set V) where
  toFun x := ⟨x.val.val, mem_map_subtype_iff.mpr ⟨x.val.property, x.property⟩⟩
  invFun y := ⟨⟨y.val, (mem_map_subtype_iff.mp y.property).1⟩,
    (mem_map_subtype_iff.mp y.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := fun {_ _} ↦ Iff.rfl

private lemma card_coe_set_eq {V : Type*} (T : Finset V) : Fintype.card (T : Set V) = T.card := by
  simp only [Finset.coe_sort_coe, Fintype.card_coe]

private lemma bijOn_map_finset {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (S : Finset V₁) :
    Set.BijOn e (S : Set V₁) ((S.map e.toEmbedding) : Set V₂) := by
  refine ⟨fun x hx ↦ ?_, e.injective.injOn, fun y hy ↦ ?_⟩
  · exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact ⟨x, Finset.mem_coe.mpr hx, rfl⟩

/-! ### Induced subgraph count and density -/

section CountAndDensity

variable {U V : Type*} [Fintype U] [Fintype V]

/-- The number of `|U|`-element subsets `S ⊆ V` whose induced subgraph `G.induce S` is isomorphic
to `H`. -/
noncomputable def inducedSubgraphCount (H : SimpleGraph U) (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decPred fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))
  (((Finset.univ : Finset V).powersetCard (Fintype.card U)).filter
    fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))).card

/-- Defining cardinality formula for `SimpleGraph.inducedSubgraphCount`. -/
theorem inducedSubgraphCount_def (H : SimpleGraph U) (G : SimpleGraph V)
    [DecidablePred fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))] :
    inducedSubgraphCount H G =
      (((Finset.univ : Finset V).powersetCard (Fintype.card U)).filter
        fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))).card := by
  unfold inducedSubgraphCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- The induced copy count of `H` in `G` is at most `(|V|).choose |U|`. -/
theorem inducedSubgraphCount_le_choose (H : SimpleGraph U) (G : SimpleGraph V) :
    inducedSubgraphCount H G ≤ (Fintype.card V).choose (Fintype.card U) := by
  classical
  rw [inducedSubgraphCount_def]
  exact (Finset.card_filter_le _ _).trans
    (by rw [Finset.card_powersetCard, Finset.card_univ])

/-- If `|V| < |U|`, then `G` contains no induced copies of `H`. -/
theorem inducedSubgraphCount_eq_zero_of_lt (H : SimpleGraph U) (G : SimpleGraph V)
    (h : Fintype.card V < Fintype.card U) : inducedSubgraphCount H G = 0 :=
  Nat.eq_zero_of_le_zero <|
    (inducedSubgraphCount_le_choose H G).trans (Nat.choose_eq_zero_of_lt h).le

/-- Graph isomorphisms on the pattern and host graphs preserve `inducedSubgraphCount`. -/
theorem inducedSubgraphCount_congr {U₁ U₂ V₁ V₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) :
    inducedSubgraphCount H₁ G₁ = inducedSubgraphCount H₂ G₂ := by
  classical
  rw [inducedSubgraphCount_def, inducedSubgraphCount_def]
  have hcardU : Fintype.card U₁ = Fintype.card U₂ := Fintype.card_congr eH.toEquiv
  refine Finset.card_bij (fun (S : Finset V₁) _ ↦ S.map eG.toEquiv.toEmbedding) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    obtain ⟨φ⟩ := hS.2
    exact ⟨by rw [Finset.card_map, hS.1, hcardU],
      ⟨eH.symm.trans (φ.trans (eG.induce (bijOn_map_finset eG.toEquiv S)))⟩⟩
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
    refine ⟨T.map eG.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      obtain ⟨ψ⟩ := hT.2
      exact ⟨by rw [Finset.card_map, hT.1, hcardU],
        ⟨eH.trans (ψ.trans (eG.symm.induce (bijOn_map_finset eG.symm.toEquiv T)))⟩⟩
    · ext y
      simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk,
        exists_exists_and_eq_and, RelIso.apply_symm_apply, exists_eq_right]

/-- Complementation preserves the induced subgraph count. -/
@[simp]
theorem inducedSubgraphCount_compl (H : SimpleGraph U) (G : SimpleGraph V) :
    inducedSubgraphCount Hᶜ Gᶜ = inducedSubgraphCount H G := by
  classical
  rw [inducedSubgraphCount_def, inducedSubgraphCount_def]
  congr 1
  refine Finset.filter_congr fun S _ ↦ ?_
  rw [induce_compl_eq]
  refine ⟨fun ⟨φ⟩ ↦ ⟨?_⟩, fun ⟨φ⟩ ↦ ⟨isoCompl φ⟩⟩
  simpa only [compl_compl] using isoCompl φ

/-- Every `|U|`-subset of a complete graph induces a complete graph on `|U|` vertices. -/
theorem inducedSubgraphCount_top :
    inducedSubgraphCount (⊤ : SimpleGraph U) (⊤ : SimpleGraph V) =
      (Fintype.card V).choose (Fintype.card U) := by
  classical
  rw [inducedSubgraphCount_def]
  have hfilt :
      ((Finset.univ : Finset V).powersetCard (Fintype.card U)).filter
        (fun S : Finset V ↦
          Nonempty ((⊤ : SimpleGraph U) ≃g (⊤ : SimpleGraph V).induce (S : Set V))) =
      (Finset.univ : Finset V).powersetCard (Fintype.card U) := by
    refine Finset.filter_true_of_mem fun S hS ↦ ?_
    obtain ⟨e⟩ : Nonempty (U ≃ (S : Set V)) :=
      Fintype.card_eq.mp (by rw [card_coe_set_eq, (Finset.mem_powersetCard.mp hS).2])
    have hind : (⊤ : SimpleGraph V).induce (S : Set V) = (⊤ : SimpleGraph (S : Set V)) := by
      ext ⟨_, _⟩ ⟨_, _⟩
      simp only [comap_adj, Function.Embedding.coe_subtype, top_adj, ne_eq, Subtype.mk.injEq]
    exact hind ▸ ⟨Iso.completeGraph e⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ]

/-- Every `|U|`-subset of an empty graph induces an empty graph on `|U|` vertices. -/
theorem inducedSubgraphCount_bot :
    inducedSubgraphCount (⊥ : SimpleGraph U) (⊥ : SimpleGraph V) =
      (Fintype.card V).choose (Fintype.card U) := by
  rw [← compl_top, ← compl_top, inducedSubgraphCount_compl, inducedSubgraphCount_top]

private theorem inducedSubgraphCount_induce_eq_card_filter (H : SimpleGraph U) (G : SimpleGraph V)
    (T : Finset V)
    [DecidablePred fun S : Finset V ↦ S ⊆ T ∧ Nonempty (H ≃g G.induce (S : Set V))] :
    inducedSubgraphCount H (G.induce (T : Set V)) =
      (((Finset.univ : Finset V).powersetCard (Fintype.card U)).filter
        fun S : Finset V ↦ S ⊆ T ∧ Nonempty (H ≃g G.induce (S : Set V))).card := by
  classical
  rw [inducedSubgraphCount_def]
  refine Finset.card_bij (fun (S' : Finset (T : Set V)) _ ↦ S'.map (Function.Embedding.subtype _))
    ?_ (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_
  · intro S' hS'
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS' ⊢
    obtain ⟨φ⟩ := hS'.2
    refine ⟨by rw [Finset.card_map, hS'.1], ?_, ⟨φ.trans (induceSubsetIso G S')⟩⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    let S' : Finset (T : Set V) := S.attach.map
      ⟨fun x ↦ ⟨x.val, hS.2.1 x.property⟩, fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)⟩
    have hmap : S'.map (Function.Embedding.subtype _) = S := by
      ext x
      simp only [S', Finset.mem_map, Finset.mem_attach, Function.Embedding.coe_subtype,
        true_and, Subtype.exists]
      refine ⟨?_, fun hx ↦ ⟨x, hS.2.1 hx, ⟨x, hx, rfl⟩, rfl⟩⟩
      rintro ⟨_, _, ⟨b, hb, hab⟩, rfl⟩
      cases hab; exact hb
    refine ⟨S', ?_, hmap⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    obtain ⟨φ⟩ := hS.2.2
    have hψ : G.induce (S : Set V) ≃g (G.induce (T : Set V)).induce (S' : Set (T : Set V)) :=
      hmap ▸ (induceSubsetIso G S').symm
    refine ⟨?_, ⟨φ.trans hψ⟩⟩
    rw [← Finset.card_map (Function.Embedding.subtype _), hmap, hS.1]

/-- Exact double-counting identity: summing `inducedSubgraphCount H (G.induce T)` over all
`m`-element vertex subsets `T ⊆ V` multiplies `inducedSubgraphCount H G` by
`(|V| - |U|).choose (m - |U|)`. -/
theorem sum_inducedSubgraphCount_induce_powersetCard (H : SimpleGraph U) (G : SimpleGraph V)
    {m : ℕ} (hUm : Fintype.card U ≤ m) :
    ∑ T ∈ (Finset.univ : Finset V).powersetCard m,
      inducedSubgraphCount H (G.induce (T : Set V)) =
        (Fintype.card V - Fintype.card U).choose (m - Fintype.card U) *
          inducedSubgraphCount H G := by
  classical
  let copies : Finset (Finset V) :=
    ((Finset.univ : Finset V).powersetCard (Fintype.card U)).filter
      fun S : Finset V ↦ Nonempty (H ≃g G.induce (S : Set V))
  have hcount : inducedSubgraphCount H G = copies.card := inducedSubgraphCount_def H G
  have hterm : ∀ T : Finset V,
      inducedSubgraphCount H (G.induce (T : Set V)) =
        ∑ S ∈ copies, if S ⊆ T then 1 else 0 := by
    intro T
    rw [inducedSubgraphCount_induce_eq_card_filter, Finset.sum_boole, Nat.cast_id]
    congr 1; ext S; simp only [copies, Finset.mem_filter]; tauto
  calc
    ∑ T ∈ (Finset.univ : Finset V).powersetCard m, inducedSubgraphCount H (G.induce (T : Set V))
      = ∑ T ∈ (Finset.univ : Finset V).powersetCard m,
          ∑ S ∈ copies, if S ⊆ T then 1 else 0 :=
        Finset.sum_congr rfl fun T _ ↦ hterm T
    _ = ∑ S ∈ copies,
          ∑ T ∈ (Finset.univ : Finset V).powersetCard m, if S ⊆ T then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ _S ∈ copies, (Fintype.card V - Fintype.card U).choose (m - Fintype.card U) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hScard : S.card = Fintype.card U :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        rw [Finset.sum_boole, Nat.cast_id,
          Finset.card_filter_powersetCard_subset S Finset.univ m (Finset.subset_univ S)
            (hScard.symm ▸ hUm),
          Finset.card_univ, hScard]
    _ = (Fintype.card V - Fintype.card U).choose (m - Fintype.card U) *
          inducedSubgraphCount H G := by
        rw [Finset.sum_const, smul_eq_mul, hcount, Nat.mul_comm]

/-- The induced subgraph density of `H` in `G`, defined as the fraction of `|U|`-element vertex
subsets of `V` inducing a copy of `H`. -/
noncomputable def inducedSubgraphDensity (H : SimpleGraph U) (G : SimpleGraph V) : ℝ :=
  (inducedSubgraphCount H G : ℝ) / ((Fintype.card V).choose (Fintype.card U) : ℝ)

/-- Defining ratio formula for `SimpleGraph.inducedSubgraphDensity`. -/
theorem inducedSubgraphDensity_def (H : SimpleGraph U) (G : SimpleGraph V) :
    inducedSubgraphDensity H G =
      (inducedSubgraphCount H G : ℝ) / ((Fintype.card V).choose (Fintype.card U) : ℝ) := by rfl

/-- Induced subgraph density is always nonnegative. -/
theorem inducedSubgraphDensity_nonneg (H : SimpleGraph U) (G : SimpleGraph V) :
    0 ≤ inducedSubgraphDensity H G := by
  rw [inducedSubgraphDensity_def]; positivity

/-- Induced subgraph density is always at most `1`. -/
theorem inducedSubgraphDensity_le_one (H : SimpleGraph U) (G : SimpleGraph V) :
    inducedSubgraphDensity H G ≤ 1 := by
  rw [inducedSubgraphDensity_def]
  rcases Nat.eq_zero_or_pos ((Fintype.card V).choose (Fintype.card U)) with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero, zero_le_one]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact_mod_cast inducedSubgraphCount_le_choose H G

/-- Graph isomorphisms on the pattern and host graphs preserve `inducedSubgraphDensity`. -/
theorem inducedSubgraphDensity_congr {U₁ U₂ V₁ V₂ : Type*}
    [Fintype U₁] [Fintype U₂] [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) :
    inducedSubgraphDensity H₁ G₁ = inducedSubgraphDensity H₂ G₂ := by
  rw [inducedSubgraphDensity_def, inducedSubgraphDensity_def,
    inducedSubgraphCount_congr eH eG, Fintype.card_congr eH.toEquiv, Fintype.card_congr eG.toEquiv]

/-- Complementation preserves induced subgraph density. -/
@[simp]
theorem inducedSubgraphDensity_compl (H : SimpleGraph U) (G : SimpleGraph V) :
    inducedSubgraphDensity Hᶜ Gᶜ = inducedSubgraphDensity H G := by
  rw [inducedSubgraphDensity_def, inducedSubgraphDensity_def, inducedSubgraphCount_compl]

/-- A complete graph has induced density `1` of any smaller or equal complete graph. -/
theorem inducedSubgraphDensity_top (hUV : Fintype.card U ≤ Fintype.card V) :
    inducedSubgraphDensity (⊤ : SimpleGraph U) (⊤ : SimpleGraph V) = 1 := by
  rw [inducedSubgraphDensity_def, inducedSubgraphCount_top]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hUV).ne')

/-- An empty graph has induced density `1` of any smaller or equal empty graph. -/
theorem inducedSubgraphDensity_bot (hUV : Fintype.card U ≤ Fintype.card V) :
    inducedSubgraphDensity (⊥ : SimpleGraph U) (⊥ : SimpleGraph V) = 1 := by
  rw [← compl_top, ← compl_top, inducedSubgraphDensity_compl, inducedSubgraphDensity_top hUV]

/-- Exact averaging identity for induced subgraph density over all `m`-element vertex subsets
whenever `|U| ≤ m ≤ |V|`. -/
theorem sum_inducedSubgraphDensity_induce_powersetCard (H : SimpleGraph U) (G : SimpleGraph V)
    {m : ℕ} (hUm : Fintype.card U ≤ m) (hmV : m ≤ Fintype.card V) :
    (∑ T ∈ (Finset.univ : Finset V).powersetCard m,
      inducedSubgraphDensity H (G.induce (T : Set V))) / ((Fintype.card V).choose m : ℝ) =
        inducedSubgraphDensity H G := by
  have hpos_mU : (0 : ℝ) < (m.choose (Fintype.card U) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hUm)
  have hpos_Vm : (0 : ℝ) < ((Fintype.card V).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hmV)
  have hpos_VU : (0 : ℝ) < ((Fintype.card V).choose (Fintype.card U) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hUm.trans hmV))
  have hsum :
      ∑ T ∈ (Finset.univ : Finset V).powersetCard m,
        inducedSubgraphDensity H (G.induce (T : Set V)) =
      ((∑ T ∈ (Finset.univ : Finset V).powersetCard m,
        inducedSubgraphCount H (G.induce (T : Set V)) : ℕ) : ℝ) /
          (m.choose (Fintype.card U) : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [inducedSubgraphDensity_def, card_coe_set_eq, (Finset.mem_powersetCard.mp hT).2]
  rw [hsum, sum_inducedSubgraphCount_induce_powersetCard H G hUm, Nat.cast_mul,
    div_div, inducedSubgraphDensity_def, div_eq_div_iff (mul_pos hpos_mU hpos_Vm).ne' hpos_VU.ne']
  have hchoose :
      ((Fintype.card V).choose m : ℝ) * (m.choose (Fintype.card U) : ℝ) =
        ((Fintype.card V).choose (Fintype.card U) : ℝ) *
          ((Fintype.card V - Fintype.card U).choose (m - Fintype.card U) : ℝ) := by
    exact_mod_cast Nat.choose_mul hUm (n := Fintype.card V)
  rw [mul_comm (m.choose (Fintype.card U) : ℝ), hchoose]
  ring

/-- Averaging upper bound: if every `m`-vertex induced subgraph of `G` has `H`-density at most `c`,
then `G` itself has `H`-density at most `c`. -/
theorem inducedSubgraphDensity_le_of_forall_induce_powersetCard (H : SimpleGraph U)
    (G : SimpleGraph V) {m : ℕ} {c : ℝ}
    (hUm : Fintype.card U ≤ m) (hmV : m ≤ Fintype.card V)
    (hbound : ∀ T ∈ (Finset.univ : Finset V).powersetCard m,
      inducedSubgraphDensity H (G.induce (T : Set V)) ≤ c) :
    inducedSubgraphDensity H G ≤ c := by
  rw [← sum_inducedSubgraphDensity_induce_powersetCard H G hUm hmV,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hmV))]
  calc
    ∑ T ∈ (Finset.univ : Finset V).powersetCard m,
        inducedSubgraphDensity H (G.induce (T : Set V))
      ≤ ∑ _T ∈ (Finset.univ : Finset V).powersetCard m, c := Finset.sum_le_sum hbound
    _ = c * ((Fintype.card V).choose m : ℝ) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- One-step `(n + 1)`-to-`n` averaging identity on `Fin (n + 1)`: the `H`-density of `G` is the
arithmetic mean of the `H`-densities of its `n + 1` vertex-deleted induced subgraphs. -/
theorem sum_inducedSubgraphDensity_induce_fin_succ (H : SimpleGraph U) {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) (hUn : Fintype.card U ≤ n) :
    (∑ T ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard n,
      inducedSubgraphDensity H (G.induce (T : Set (Fin (n + 1))))) / ((n + 1 : ℕ) : ℝ) =
        inducedSubgraphDensity H G := by
  have h := sum_inducedSubgraphDensity_induce_powersetCard H G hUn
    (by rw [Fintype.card_fin]; exact Nat.le_succ n)
  simpa only [Fintype.card_fin, Nat.choose_succ_self_right] using h

end CountAndDensity

/-! ### Extremal induced density and Pippenger--Golumbic inducibility -/

section Inducibility

variable {U : Type*} [Fintype U]

/-- The maximum number of induced copies of `H` over all simple graphs on `Fin n`. -/
noncomputable def maxInducedCount (H : SimpleGraph U) (n : ℕ) : ℕ :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).sup (inducedSubgraphCount H)

/-- Defining supremum formula for `SimpleGraph.maxInducedCount`. -/
theorem maxInducedCount_def (H : SimpleGraph U) (n : ℕ) :
    maxInducedCount H n =
      (Finset.univ : Finset (SimpleGraph (Fin n))).sup (inducedSubgraphCount H) := by rfl

/-- Every graph on `Fin n` has at most `maxInducedCount H n` induced copies of `H`. -/
theorem inducedSubgraphCount_le_maxInducedCount (H : SimpleGraph U) {n : ℕ}
    (G : SimpleGraph (Fin n)) : inducedSubgraphCount H G ≤ maxInducedCount H n :=
  Finset.le_sup (f := inducedSubgraphCount H) (Finset.mem_univ G)

/-- Every graph on a finite vertex type `V` has at most `maxInducedCount H |V|` induced copies of
`H`. -/
theorem inducedSubgraphCount_le_maxInducedCount_of_fintype {V : Type*} [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) :
    inducedSubgraphCount H G ≤ maxInducedCount H (Fintype.card V) := by
  rw [inducedSubgraphCount_congr (Iso.refl : H ≃g H) (Iso.map (Fintype.equivFin V) G)]
  exact inducedSubgraphCount_le_maxInducedCount H _

/-- There exists a graph on `Fin n` attaining `maxInducedCount H n`. -/
theorem exists_inducedSubgraphCount_eq_maxInducedCount (H : SimpleGraph U) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), inducedSubgraphCount H G = maxInducedCount H n := by
  obtain ⟨G, -, hG⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (SimpleGraph (Fin n))) ⟨⊥, Finset.mem_univ _⟩
    (inducedSubgraphCount H)
  exact ⟨G, hG.symm⟩

/-- The maximal induced copy count on `n` vertices is at most `n.choose |U|`. -/
theorem maxInducedCount_le_choose (H : SimpleGraph U) (n : ℕ) :
    maxInducedCount H n ≤ n.choose (Fintype.card U) := by
  obtain ⟨G, hG⟩ := exists_inducedSubgraphCount_eq_maxInducedCount H n
  simpa only [hG, Fintype.card_fin] using inducedSubgraphCount_le_choose H G

/-- Isomorphic pattern graphs have the same `maxInducedCount`. -/
theorem maxInducedCount_congr {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂) (n : ℕ) :
    maxInducedCount H₁ n = maxInducedCount H₂ n := by
  simp only [maxInducedCount_def]
  exact Finset.sup_congr rfl fun G _ ↦ inducedSubgraphCount_congr e (Iso.refl : G ≃g G)

/-- Complementation preserves `maxInducedCount`. -/
@[simp]
theorem maxInducedCount_compl (H : SimpleGraph U) (n : ℕ) :
    maxInducedCount Hᶜ n = maxInducedCount H n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨G, hG⟩ := exists_inducedSubgraphCount_eq_maxInducedCount Hᶜ n
    rw [← hG, ← compl_compl G, inducedSubgraphCount_compl]
    exact inducedSubgraphCount_le_maxInducedCount H Gᶜ
  · obtain ⟨G, hG⟩ := exists_inducedSubgraphCount_eq_maxInducedCount H n
    rw [← hG, ← inducedSubgraphCount_compl H G]
    exact inducedSubgraphCount_le_maxInducedCount Hᶜ Gᶜ

/-- The maximal induced copy count of a complete graph on `n` vertices is `n.choose |U|`. -/
theorem maxInducedCount_top (n : ℕ) :
    maxInducedCount (⊤ : SimpleGraph U) n = n.choose (Fintype.card U) := by
  refine le_antisymm (maxInducedCount_le_choose ⊤ n) ?_
  simpa only [inducedSubgraphCount_top, Fintype.card_fin] using
    inducedSubgraphCount_le_maxInducedCount (⊤ : SimpleGraph U) (⊤ : SimpleGraph (Fin n))

/-- The maximal induced copy count of an empty graph on `n` vertices is `n.choose |U|`. -/
theorem maxInducedCount_bot (n : ℕ) :
    maxInducedCount (⊥ : SimpleGraph U) n = n.choose (Fintype.card U) := by
  rw [← compl_top, maxInducedCount_compl, maxInducedCount_top]

/-- The maximum induced subgraph density of `H` over all `n`-vertex simple graphs. -/
noncomputable def maxInducedDensity (H : SimpleGraph U) (n : ℕ) : ℝ :=
  (maxInducedCount H n : ℝ) / (n.choose (Fintype.card U) : ℝ)

/-- Defining ratio formula for `SimpleGraph.maxInducedDensity`. -/
theorem maxInducedDensity_def (H : SimpleGraph U) (n : ℕ) :
    maxInducedDensity H n = (maxInducedCount H n : ℝ) / (n.choose (Fintype.card U) : ℝ) := by
  rfl

/-- Every finite graph `G` has `H`-density at most `maxInducedDensity H |V|`. -/
theorem inducedSubgraphDensity_le_maxInducedDensity {V : Type*} [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) :
    inducedSubgraphDensity H G ≤ maxInducedDensity H (Fintype.card V) := by
  rw [inducedSubgraphDensity_def, maxInducedDensity_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast inducedSubgraphCount_le_maxInducedCount_of_fintype H G

/-- There exists a graph on `Fin n` attaining `maxInducedDensity H n`. -/
theorem exists_inducedSubgraphDensity_eq_maxInducedDensity (H : SimpleGraph U) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), inducedSubgraphDensity H G = maxInducedDensity H n := by
  obtain ⟨G, hG⟩ := exists_inducedSubgraphCount_eq_maxInducedCount H n
  exact ⟨G, by rw [inducedSubgraphDensity_def, maxInducedDensity_def, hG, Fintype.card_fin]⟩

/-- Maximal induced density is nonnegative. -/
theorem maxInducedDensity_nonneg (H : SimpleGraph U) (n : ℕ) : 0 ≤ maxInducedDensity H n := by
  rw [maxInducedDensity_def]; positivity

/-- Maximal induced density is at most `1`. -/
theorem maxInducedDensity_le_one (H : SimpleGraph U) (n : ℕ) : maxInducedDensity H n ≤ 1 := by
  obtain ⟨G, hG⟩ := exists_inducedSubgraphDensity_eq_maxInducedDensity H n
  exact hG ▸ inducedSubgraphDensity_le_one H G

/-- Isomorphic pattern graphs have the same `maxInducedDensity`. -/
theorem maxInducedDensity_congr {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂) (n : ℕ) :
    maxInducedDensity H₁ n = maxInducedDensity H₂ n := by
  rw [maxInducedDensity_def, maxInducedDensity_def, maxInducedCount_congr e n,
    Fintype.card_congr e.toEquiv]

/-- Complementation preserves `maxInducedDensity`. -/
@[simp]
theorem maxInducedDensity_compl (H : SimpleGraph U) (n : ℕ) :
    maxInducedDensity Hᶜ n = maxInducedDensity H n := by
  rw [maxInducedDensity_def, maxInducedDensity_def, maxInducedCount_compl]

/-- A complete graph has maximal induced density `1` on every `n ≥ |U|`. -/
theorem maxInducedDensity_top {n : ℕ} (hn : Fintype.card U ≤ n) :
    maxInducedDensity (⊤ : SimpleGraph U) n = 1 := by
  rw [maxInducedDensity_def, maxInducedCount_top]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne')

/-- An empty graph has maximal induced density `1` on every `n ≥ |U|`. -/
theorem maxInducedDensity_bot {n : ℕ} (hn : Fintype.card U ≤ n) :
    maxInducedDensity (⊥ : SimpleGraph U) n = 1 := by
  rw [← compl_top, maxInducedDensity_compl, maxInducedDensity_top hn]

/-- Pippenger--Golumbic one-step monotonicity:
`maxInducedDensity H (n + 1) ≤ maxInducedDensity H n` for all `n ≥ |U|`. -/
theorem maxInducedDensity_succ_le (H : SimpleGraph U) {n : ℕ} (hn : Fintype.card U ≤ n) :
    maxInducedDensity H (n + 1) ≤ maxInducedDensity H n := by
  obtain ⟨G, hG⟩ := exists_inducedSubgraphDensity_eq_maxInducedDensity H (n + 1)
  rw [← hG]
  refine inducedSubgraphDensity_le_of_forall_induce_powersetCard H G hn
    (by rw [Fintype.card_fin]; exact Nat.le_succ n) fun T hT ↦ ?_
  have hcardT : Fintype.card (T : Set (Fin (n + 1))) = n := by
    rw [card_coe_set_eq, (Finset.mem_powersetCard.mp hT).2]
  simpa only [hcardT] using inducedSubgraphDensity_le_maxInducedDensity H (G.induce (T : Set _))

/-- Pippenger--Golumbic monotonicity: `maxInducedDensity H` is antitone on `Set.Ici |U|`. -/
theorem antitoneOn_maxInducedDensity (H : SimpleGraph U) :
    AntitoneOn (maxInducedDensity H) (Set.Ici (Fintype.card U)) := by
  intro a ha b hb hab
  have hshift : Antitone fun k ↦ maxInducedDensity H (k + Fintype.card U) :=
    antitone_nat_of_succ_le fun k ↦ by
      simpa only [Nat.succ_add] using maxInducedDensity_succ_le H (Nat.le_add_left _ _)
  obtain ⟨ka, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨kb, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_comm (Fintype.card U) ka, Nat.add_comm (Fintype.card U) kb]
  exact hshift (Nat.add_le_add_iff_left.mp hab)

/-- The Pippenger--Golumbic inducibility of a finite graph `H`, defined as the infimum of
`maxInducedDensity H n` over `n ≥ |U|`. -/
noncomputable def inducibility (H : SimpleGraph U) : ℝ :=
  sInf (maxInducedDensity H '' Set.Ici (Fintype.card U))

/-- Defining infimum formula for `SimpleGraph.inducibility`. -/
theorem inducibility_def (H : SimpleGraph U) :
    inducibility H = sInf (maxInducedDensity H '' Set.Ici (Fintype.card U)) := by rfl

private lemma bddBelow_image_maxInducedDensity (H : SimpleGraph U) :
    BddBelow (maxInducedDensity H '' Set.Ici (Fintype.card U)) :=
  ⟨0, by rintro _ ⟨n, _, rfl⟩; exact maxInducedDensity_nonneg H n⟩

/-- Pippenger--Golumbic limit theorem: `maxInducedDensity H n` converges to `inducibility H` as
`n → ∞`. -/
theorem tendsto_maxInducedDensity_inducibility (H : SimpleGraph U) :
    Tendsto (maxInducedDensity H) atTop (𝓝 (inducibility H)) := by
  let f : ℕ → ℝ := fun k ↦ maxInducedDensity H (k + Fintype.card U)
  have hf_anti : Antitone f :=
    antitone_nat_of_succ_le fun k ↦ by
      simpa only [f, Nat.succ_add] using maxInducedDensity_succ_le H (Nat.le_add_left _ _)
  have hrange : Set.range f = maxInducedDensity H '' Set.Ici (Fintype.card U) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Set.mem_Ici, f]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + Fintype.card U, Nat.le_add_left _ _, hk⟩, ?_⟩
    rintro ⟨n, hn, hy⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ⟨k, by rwa [Nat.add_comm]⟩
  have htend : Tendsto f atTop (𝓝 (⨅ k, f k)) :=
    tendsto_atTop_ciInf hf_anti (hrange ▸ bddBelow_image_maxInducedDensity H)
  rw [show (⨅ k, f k) = inducibility H by rw [iInf, hrange, inducibility_def]] at htend
  exact (tendsto_add_atTop_iff_nat (Fintype.card U)).mp htend

/-- Graph inducibility is nonnegative. -/
theorem inducibility_nonneg (H : SimpleGraph U) : 0 ≤ inducibility H := by
  rw [inducibility_def]
  refine le_csInf
    ⟨maxInducedDensity H (Fintype.card U), Fintype.card U, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact maxInducedDensity_nonneg H n

/-- For every `n ≥ |U|`, `inducibility H ≤ maxInducedDensity H n`. -/
theorem inducibility_le_maxInducedDensity (H : SimpleGraph U) {n : ℕ}
    (hn : Fintype.card U ≤ n) :
    inducibility H ≤ maxInducedDensity H n :=
  csInf_le (bddBelow_image_maxInducedDensity H) ⟨n, hn, rfl⟩

/-- Graph inducibility is at most `1`. -/
theorem inducibility_le_one (H : SimpleGraph U) : inducibility H ≤ 1 :=
  (inducibility_le_maxInducedDensity H le_rfl).trans (maxInducedDensity_le_one H _)

/-- Isomorphic finite graphs have equal inducibility. -/
theorem inducibility_congr {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂) :
    inducibility H₁ = inducibility H₂ := by
  rw [inducibility_def, inducibility_def, Fintype.card_congr e.toEquiv]
  exact congrArg sInf (Set.image_congr fun n _ ↦ maxInducedDensity_congr e n)

/-- A graph and its complement have equal inducibility. -/
@[simp]
theorem inducibility_compl (H : SimpleGraph U) : inducibility Hᶜ = inducibility H := by
  rw [inducibility_def, inducibility_def]
  exact congrArg sInf (Set.image_congr fun n _ ↦ maxInducedDensity_compl H n)

/-- Every finite complete graph has inducibility `1`. -/
@[simp]
theorem inducibility_top : inducibility (⊤ : SimpleGraph U) = 1 := by
  refine le_antisymm (inducibility_le_one ⊤) ?_
  rw [inducibility_def]
  refine le_csInf ⟨maxInducedDensity (⊤ : SimpleGraph U) (Fintype.card U),
    Fintype.card U, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [maxInducedDensity_top hn]

/-- Every finite empty graph has inducibility `1`. -/
@[simp]
theorem inducibility_bot : inducibility (⊥ : SimpleGraph U) = 1 := by
  rw [← compl_top, inducibility_compl, inducibility_top]

/-- Asymptotic lower-bound criterion: the limit of `H`-densities along any sequence of finite graphs
whose vertex counts tend to infinity is at most `inducibility H`. -/
theorem le_inducibility_of_seq (H : SimpleGraph U) {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) {c : ℝ}
    (hcard : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    (hdens : Tendsto (fun k ↦ inducedSubgraphDensity H (G k)) atTop (𝓝 c)) :
    c ≤ inducibility H :=
  le_of_tendsto_of_tendsto hdens ((tendsto_maxInducedDensity_inducibility H).comp hcard) <|
    Eventually.of_forall fun k ↦ inducedSubgraphDensity_le_maxInducedDensity H (G k)

/-- Asymptotic upper-bound criterion: if every sufficiently large finite graph on `Fin n` has
`H`-density at most `c`, then `inducibility H ≤ c`. -/
theorem inducibility_le_of_eventually (H : SimpleGraph U) {c : ℝ}
    (hc : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), inducedSubgraphDensity H G ≤ c) :
    inducibility H ≤ c := by
  refine le_of_tendsto (tendsto_maxInducedDensity_inducibility H) ?_
  filter_upwards [hc] with n hn
  obtain ⟨G, hG⟩ := exists_inducedSubgraphDensity_eq_maxInducedDensity H n
  exact hG ▸ hn G

end Inducibility

/-! ### Self-complementary graphs and concrete witnesses -/

section SelfComplementary

/-- A simple graph `H` is self-complementary if it is isomorphic to its complement `Hᶜ`. -/
def IsSelfComplementary {U : Type*} (H : SimpleGraph U) : Prop :=
  Nonempty (H ≃g Hᶜ)

/-- Defining equivalence for `SimpleGraph.IsSelfComplementary`. -/
theorem isSelfComplementary_def {U : Type*} (H : SimpleGraph U) :
    H.IsSelfComplementary ↔ Nonempty (H ≃g Hᶜ) := by rfl

/-- The complement of a self-complementary graph is self-complementary. -/
theorem IsSelfComplementary.compl {U : Type*} {H : SimpleGraph U}
    (hH : H.IsSelfComplementary) : Hᶜ.IsSelfComplementary := by
  obtain ⟨e⟩ := hH; exact ⟨isoCompl e⟩

/-- A graph is self-complementary iff its complement is self-complementary. -/
@[simp]
theorem isSelfComplementary_compl_iff {U : Type*} (H : SimpleGraph U) :
    Hᶜ.IsSelfComplementary ↔ H.IsSelfComplementary :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl, IsSelfComplementary.compl⟩

/-- Self-complementarity is preserved by graph isomorphisms. -/
theorem IsSelfComplementary.congr {U₁ U₂ : Type*}
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (h₁ : H₁.IsSelfComplementary) (e : H₁ ≃g H₂) : H₂.IsSelfComplementary := by
  obtain ⟨φ⟩ := h₁; exact ⟨e.symm.trans (φ.trans (isoCompl e))⟩

/-- Isomorphic graphs have equivalent self-complementarity. -/
theorem isSelfComplementary_congr {U₁ U₂ : Type*}
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
    (e : H₁ ≃g H₂) : H₁.IsSelfComplementary ↔ H₂.IsSelfComplementary :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- For a self-complementary pattern graph `H`, host complementation preserves
`inducedSubgraphCount H`. -/
theorem IsSelfComplementary.inducedSubgraphCount_compl_eq {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} (hH : H.IsSelfComplementary) (G : SimpleGraph V) :
    inducedSubgraphCount H Gᶜ = inducedSubgraphCount H G := by
  obtain ⟨e⟩ := hH
  rw [inducedSubgraphCount_congr e (Iso.refl : Gᶜ ≃g Gᶜ), inducedSubgraphCount_compl]

/-- For a self-complementary pattern graph `H`, host complementation preserves
`inducedSubgraphDensity H`. -/
theorem IsSelfComplementary.inducedSubgraphDensity_compl_eq {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} (hH : H.IsSelfComplementary) (G : SimpleGraph V) :
    inducedSubgraphDensity H Gᶜ = inducedSubgraphDensity H G := by
  rw [inducedSubgraphDensity_def, inducedSubgraphDensity_def, hH.inducedSubgraphCount_compl_eq]

/-- Positive witness: `pathGraph 4` (`P₄`) is self-complementary via
`0 ↦ 1, 1 ↦ 3, 2 ↦ 0, 3 ↦ 2`. -/
theorem isSelfComplementary_pathGraph_four : (pathGraph 4).IsSelfComplementary :=
  ⟨{ toFun := fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
     invFun := fun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
     left_inv := fun i ↦ by fin_cases i <;> rfl
     right_inv := fun i ↦ by fin_cases i <;> rfl
     map_rel_iff' := fun {i j} ↦ by fin_cases i <;> fin_cases j <;> decide }⟩

/-- No nontrivial complete graph is self-complementary. -/
theorem not_isSelfComplementary_top {U : Type*} [Nontrivial U] :
    ¬ (⊤ : SimpleGraph U).IsSelfComplementary := by
  rintro ⟨e⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne U
  have hadj : (⊤ : SimpleGraph U)ᶜ.Adj (e u) (e v) := e.map_adj_iff.mpr huv
  exact hadj.2 (e.injective.ne huv)

/-- Concrete negative witness: the complete graph `⊤` on `Fin 4` (`K₄`) is not
self-complementary. -/
theorem not_isSelfComplementary_top_fin_four :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsSelfComplementary :=
  not_isSelfComplementary_top

private lemma inducedSubgraphCount_top_fin_two_pathGraph_three :
    inducedSubgraphCount (⊤ : SimpleGraph (Fin 2)) (pathGraph 3) = 2 := by
  classical
  rw [inducedSubgraphCount_def, Fintype.card_fin]
  have hiff : ∀ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2,
      Nonempty ((⊤ : SimpleGraph (Fin 2)) ≃g (pathGraph 3).induce (S : Set (Fin 3))) ↔
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (pathGraph 3).Adj u v := by
    intro S hS
    have hcardS : Fintype.card (S : Set (Fin 3)) = 2 := by
      rw [card_coe_set_eq, (Finset.mem_powersetCard.mp hS).2]
    constructor
    · rintro ⟨φ⟩ u hu v hv huv
      have hne : φ.symm ⟨u, hu⟩ ≠ φ.symm ⟨v, hv⟩ :=
        φ.symm.injective.ne (fun h ↦ huv (congrArg Subtype.val h))
      simpa only [RelIso.apply_symm_apply, comap_adj, Function.Embedding.coe_subtype] using
        φ.map_adj_iff.mpr hne
    · intro hadj
      obtain ⟨e⟩ : Nonempty (Fin 2 ≃ (S : Set (Fin 3))) :=
        Fintype.card_eq.mp (by rw [Fintype.card_fin, hcardS])
      exact ⟨{
        toEquiv := e
        map_rel_iff' := fun {a b} ↦ by
          refine ⟨fun h heq ↦ SimpleGraph.ne_of_adj _ h (congrArg e heq), fun hne ↦ ?_⟩
          exact hadj (e a).val (e a).property (e b).val (e b).property
            (fun heq ↦ hne (e.injective (Subtype.ext heq)))
      }⟩
  rw [Finset.filter_congr hiff]
  convert (by decide :
    (((Finset.univ : Finset (Fin 3)).powersetCard 2).filter fun S : Finset (Fin 3) ↦
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (pathGraph 3).Adj u v).card = 2)

/-- Concrete upper bound: `pathGraph 3` (`P₃`) has inducibility at most `9 / 10`. Double-counting
induced `K₂` copies across all `10` three-subsets of any `5`-vertex graph `G` yields
`3 * inducedSubgraphCount ⊤ G = 20` if every `3`-subset induces `P₃`,
contradicting `3 ∤ 20`. -/
theorem inducibility_pathGraph_three_le : inducibility (pathGraph 3) ≤ 9 / 10 := by
  have hcount_le : ∀ G : SimpleGraph (Fin 5), inducedSubgraphCount (pathGraph 3) G ≤ 9 := by
    intro G
    by_contra hgt
    have hle := inducedSubgraphCount_le_choose (pathGraph 3) G
    have hchoose : (Fintype.card (Fin 5)).choose (Fintype.card (Fin 3)) = 10 := by decide
    have heq : inducedSubgraphCount (pathGraph 3) G = 10 := by omega
    classical
    rw [inducedSubgraphCount_def, Fintype.card_fin] at heq
    have hcard_all : ((Finset.univ : Finset (Fin 5)).powersetCard 3).card = 10 := by decide
    have hfilt_eq :
        ((Finset.univ : Finset (Fin 5)).powersetCard 3).filter
          (fun S : Finset (Fin 5) ↦ Nonempty (pathGraph 3 ≃g G.induce (S : Set (Fin 5)))) =
        (Finset.univ : Finset (Fin 5)).powersetCard 3 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hall : ∀ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
        inducedSubgraphCount (⊤ : SimpleGraph (Fin 2)) (G.induce (S : Set (Fin 5))) = 2 := by
      intro S hS
      rw [← hfilt_eq] at hS
      obtain ⟨φ⟩ := (Finset.mem_filter.mp hS).2
      rw [← inducedSubgraphCount_congr (Iso.refl : (⊤ : SimpleGraph (Fin 2)) ≃g ⊤) φ,
        inducedSubgraphCount_top_fin_two_pathGraph_three]
    have hsum := sum_inducedSubgraphCount_induce_powersetCard
      (⊤ : SimpleGraph (Fin 2)) G (m := 3) (by decide)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, hcard_all, smul_eq_mul] at hsum
    have h3 : (Fintype.card (Fin 5) - Fintype.card (Fin 2)).choose (3 - Fintype.card (Fin 2)) = 3 :=
      by decide
    rw [h3] at hsum
    omega
  have hmax : maxInducedCount (pathGraph 3) 5 ≤ 9 := by
    obtain ⟨G, hG⟩ := exists_inducedSubgraphCount_eq_maxInducedCount (pathGraph 3) 5
    exact hG ▸ hcount_le G
  calc
    inducibility (pathGraph 3) ≤ maxInducedDensity (pathGraph 3) 5 :=
      inducibility_le_maxInducedDensity (pathGraph 3) (by decide)
    _ = (maxInducedCount (pathGraph 3) 5 : ℝ) / (10 : ℝ) := by
        rw [maxInducedDensity_def]
        have h10 : (5 : ℕ).choose (Fintype.card (Fin 3)) = 10 := by decide
        rw [h10, Nat.cast_ofNat]
    _ ≤ 9 / 10 := by gcongr; exact_mod_cast hmax

/-- Concrete negative witness: `pathGraph 3` has inducibility strictly less than `1`. -/
theorem inducibility_pathGraph_three_lt_one : inducibility (pathGraph 3) < 1 :=
  lt_of_le_of_lt inducibility_pathGraph_three_le (by norm_num)

end SelfComplementary

end SimpleGraph
