module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran

import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.MoonMoser
import PaperLib.Combinatorics.ExtremalGraphTheory.ZykovSymmetrization
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Generalized Edge Turán Numbers and Clique Copy Counts

This module develops the extremal theory of the generalized edge Turán number
$\mathrm{mex}(m, H, F)$ (`SimpleGraph.generalizedEdgeExtremalNumber`), counting the maximum number
of unlabelled copies of a pattern graph $H$ across all $F$-free finite simple graphs with $m$
edges, together with the unlabelled `K₁` copy-count identity on finite simple graphs.

## Main declarations

* Unlabelled `K₁` copy count: `SimpleGraph.copyCount_top_fin_one`.
* Generalized edge Turán number and basic API:
  `SimpleGraph.generalizedEdgeExtremalNumber`,
  `SimpleGraph.generalizedEdgeExtremalNumber_def`,
  `SimpleGraph.copyCount_le_generalizedEdgeExtremalNumber`,
  `SimpleGraph.bddAbove_generalizedEdgeExtremalNumber_set_of_forall_exists_adj`,
  `SimpleGraph.copyCount_le_generalizedEdgeExtremalNumber_of_forall_exists_adj`,
  `SimpleGraph.generalizedEdgeExtremalNumber_le_of_forall`,
  `SimpleGraph.exists_free_copyCount_eq_generalizedEdgeExtremalNumber`.
* Isomorphism invariance, containment monotonicity, and specializations:
  `SimpleGraph.generalizedEdgeExtremalNumber_iso_congr`,
  `SimpleGraph.IsContained.generalizedEdgeExtremalNumber_le`,
  `SimpleGraph.generalizedEdgeExtremalNumber_self`,
  `SimpleGraph.generalizedEdgeExtremalNumber_top_fin_two`.
* Non-vacuity and hypothesis-sharpness witnesses:
  `SimpleGraph.generalizedEdgeExtremalNumber_three_top_fin_three_self`,
  `SimpleGraph.generalizedEdgeExtremalNumber_three_top_fin_three_top_fin_four`,
  `SimpleGraph.not_bddAbove_generalizedEdgeExtremalNumber_set_top_fin_one`.

## References

* Rachel Kirsch, JD Nir, *A Localized Approach to Generalized Turán Problems*, arXiv:2301.05678
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### Unlabelled `K₁` Copy-Count Identity -/

section CliqueCopyCount

variable {V : Type*}

/-- The number of unlabelled copies of `K₁` (`⊤ : SimpleGraph (Fin 1)`) in any finite simple graph
`G` equals `Fintype.card V`. -/
theorem copyCount_top_fin_one [Fintype V] (G : SimpleGraph V) :
    G.copyCount (⊤ : SimpleGraph (Fin 1)) = Fintype.card V := by
  classical
  rw [copyCount_top_eq_card_cliqueFinset]
  have heq : G.cliqueFinset 1 = univ.powersetCard 1 := by
    ext S
    rw [mem_cliqueFinset_iff, mem_powersetCard, G.isNClique_iff]
    refine ⟨fun h ↦ ⟨subset_univ S, h.2⟩, fun ⟨_, hc⟩ ↦ ⟨?_, hc⟩⟩
    obtain ⟨v, rfl⟩ := card_eq_one.mp hc
    simp
  rw [heq, card_powersetCard, card_univ, Nat.choose_one_right]

end CliqueCopyCount

/-! ### Generalized Edge Turán Number -/

section GeneralizedEdgeExtremalNumber

/-- The generalized edge Turán number $\mathrm{mex}(m, H, F)$: the supremum of `G.copyCount H`
over all finite `F`-free simple graphs `G` (across all vertex orders `Fin n`) having `m` edges. -/
noncomputable def generalizedEdgeExtremalNumber (m : ℕ) {W U : Type*}
    (H : SimpleGraph W) (F : SimpleGraph U) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.edgeSet.ncard = m ∧ F.Free G ∧ G.copyCount H = k}

/-- Definitional unfolding of `SimpleGraph.generalizedEdgeExtremalNumber`. -/
theorem generalizedEdgeExtremalNumber_def (m : ℕ) {W U : Type*}
    (H : SimpleGraph W) (F : SimpleGraph U) :
    generalizedEdgeExtremalNumber m H F =
      sSup {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.edgeSet.ncard = m ∧ F.Free G ∧ G.copyCount H = k} := by rfl

/-- When the defining copy-count set of `generalizedEdgeExtremalNumber m H F` is bounded above,
every `m`-edge `F`-free finite simple graph `G` satisfies
`G.copyCount H ≤ generalizedEdgeExtremalNumber m H F`. -/
theorem copyCount_le_generalizedEdgeExtremalNumber {V W U : Type*} [Fintype V]
    {G : SimpleGraph V} {m : ℕ} {H : SimpleGraph W} {F : SimpleGraph U}
    (hm : G.edgeSet.ncard = m) (hF : F.Free G)
    (hbdd : BddAbove {k : ℕ | ∃ (n : ℕ) (G' : SimpleGraph (Fin n)),
      G'.edgeSet.ncard = m ∧ F.Free G' ∧ G'.copyCount H = k}) :
    G.copyCount H ≤ generalizedEdgeExtremalNumber m H F := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : G ≃g G.map e.toEmbedding := Iso.map e G
  have hedge : (G.map e.toEmbedding).edgeSet.ncard = G.edgeSet.ncard := by
    rw [Set.ncard, Set.ncard]
    exact Nat.card_congr
      { toFun := iso.symm.toCopy.mapEdgeSet
        invFun := iso.toCopy.mapEdgeSet
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
          induction x using Sym2.ind with | _ a b =>
          change s(e (e.symm a), e (e.symm b)) = s(a, b); simp
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
          induction x using Sym2.ind with | _ a b =>
          change s(e.symm (e a), e.symm (e b)) = s(a, b); simp }
  exact le_csSup hbdd ⟨Fintype.card V, G.map e.toEmbedding, hedge.trans hm,
    (free_congr .refl iso).mp hF, (copyCount_iso_congr iso .refl).symm⟩

/-- Whenever every vertex of a finite graph `H` has at least one incident edge, the defining
copy-count set of `generalizedEdgeExtremalNumber m H F` is bounded above. -/
theorem bddAbove_generalizedEdgeExtremalNumber_set_of_forall_exists_adj {W U : Type*} [Finite W]
    {H : SimpleGraph W} (hH : ∀ w : W, ∃ w', H.Adj w w') (m : ℕ) (F : SimpleGraph U) :
    BddAbove {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = m ∧ F.Free G ∧ G.copyCount H = k} := by
  classical
  let _ := Fintype.ofFinite W
  refine ⟨max 1 ((2 * m) ^ Fintype.card W), ?_⟩
  rintro k ⟨n, G, hm, _, rfl⟩
  by_cases hW : IsEmpty W
  · have hle : G.copyCount H ≤ G.labelledCopyCount H := copyCount_le_labelledCopyCount
    rw [labelledCopyCount_of_isEmpty] at hle
    exact hle.trans (le_max_left _ _)
  · let S : Finset (Fin n) := univ.filter fun v ↦ 1 ≤ G.degree v
    have hS : #S ≤ 2 * m := by
      have hm' : #G.edgeFinset = m := by
        rw [← hm, Set.ncard_eq_toFinset_card' G.edgeSet]
        congr 1
      calc #S = ∑ _v ∈ S, 1 := by simp
        _ ≤ ∑ v ∈ S, G.degree v := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
        _ ≤ ∑ v : Fin n, G.degree v := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = 2 * m := by rw [G.sum_degrees_eq_twice_card_edges, hm']
    let toMap : {φ : H →g G // Function.Injective φ} → (W → S) := fun φ w ↦
      ⟨φ.val w, mem_filter.mpr ⟨mem_univ _, by
        obtain ⟨w', hww'⟩ := hH w
        exact Finset.card_pos.mpr ⟨φ.val w', (G.mem_neighborFinset _ _).mpr (φ.val.map_rel hww')⟩⟩⟩
    have hinj : Function.Injective toMap := fun _ _ h ↦
      Subtype.ext <| RelHom.ext fun w ↦ congrArg Subtype.val (congrFun h w)
    have hlab : G.labelledCopyCount H ≤ (2 * m) ^ Fintype.card W := by
      rw [← card_injective_hom_eq_labelledCopyCount]
      calc Nat.card {φ : H →g G // Function.Injective φ}
          ≤ Nat.card (W → S) := Nat.card_le_card_of_injective toMap hinj
        _ = #S ^ Fintype.card W := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]
        _ ≤ (2 * m) ^ Fintype.card W := Nat.pow_le_pow_left hS _
    exact (copyCount_le_labelledCopyCount.trans hlab).trans (le_max_right _ _)

/-- Whenever every vertex of a finite graph `H` has at least one incident edge, every `m`-edge
`F`-free finite simple graph `G` satisfies
`G.copyCount H ≤ generalizedEdgeExtremalNumber m H F`. -/
theorem copyCount_le_generalizedEdgeExtremalNumber_of_forall_exists_adj {V W U : Type*}
    [Fintype V] [Finite W] {G : SimpleGraph V} {m : ℕ} {H : SimpleGraph W} {F : SimpleGraph U}
    (hH : ∀ w : W, ∃ w', H.Adj w w') (hm : G.edgeSet.ncard = m) (hF : F.Free G) :
    G.copyCount H ≤ generalizedEdgeExtremalNumber m H F :=
  copyCount_le_generalizedEdgeExtremalNumber hm hF
    (bddAbove_generalizedEdgeExtremalNumber_set_of_forall_exists_adj hH m F)

/-- Upper-bound rule for `SimpleGraph.generalizedEdgeExtremalNumber`: if every `m`-edge `F`-free
simple graph on `Fin n` has at most `B` unlabelled copies of `H`, then
`generalizedEdgeExtremalNumber m H F ≤ B`. -/
theorem generalizedEdgeExtremalNumber_le_of_forall {m B : ℕ} {W U : Type*}
    {H : SimpleGraph W} {F : SimpleGraph U}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = m → F.Free G →
      G.copyCount H ≤ B) :
    generalizedEdgeExtremalNumber m H F ≤ B := by
  rw [generalizedEdgeExtremalNumber_def]
  by_cases hne : {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = m ∧ F.Free G ∧ G.copyCount H = k}.Nonempty
  · exact csSup_le hne fun _ ⟨n, G, hm, hF, hk⟩ ↦ hk ▸ h n G hm hF
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le B

/-- Attainment for `SimpleGraph.generalizedEdgeExtremalNumber`: when `H` is finite without
isolated vertices and at least one `m`-edge `F`-free finite graph exists, the supremum
`generalizedEdgeExtremalNumber m H F` is attained by an `m`-edge `F`-free graph on `Fin n`. -/
theorem exists_free_copyCount_eq_generalizedEdgeExtremalNumber {m : ℕ} {W U : Type*} [Finite W]
    {H : SimpleGraph W} {F : SimpleGraph U} (hH : ∀ w : W, ∃ w', H.Adj w w')
    (hex : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = m ∧ F.Free G) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = m ∧ F.Free G ∧ G.copyCount H = generalizedEdgeExtremalNumber m H F := by
  obtain ⟨n₀, G₀, hm₀, hF₀⟩ := hex
  exact Nat.sSup_mem
    (s := {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = m ∧ F.Free G ∧ G.copyCount H = k})
    ⟨G₀.copyCount H, n₀, G₀, hm₀, hF₀, rfl⟩
    (bddAbove_generalizedEdgeExtremalNumber_set_of_forall_exists_adj hH m F)

/-- `SimpleGraph.generalizedEdgeExtremalNumber` is invariant under graph isomorphisms of the
target graph `H` and the forbidden graph `F`. -/
theorem generalizedEdgeExtremalNumber_iso_congr (m : ℕ) {W₁ W₂ U₁ U₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (eH : H₁ ≃g H₂) (eF : F₁ ≃g F₂) :
    generalizedEdgeExtremalNumber m H₁ F₁ = generalizedEdgeExtremalNumber m H₂ F₂ := by
  rw [generalizedEdgeExtremalNumber_def, generalizedEdgeExtremalNumber_def]
  congr 1; ext k
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr (free_congr eF .refl) (by rw [copyCount_iso_congr .refl eH])

/-- Monotonicity of `SimpleGraph.generalizedEdgeExtremalNumber` in the forbidden graph: if
`F₁ ⊑ F₂` and `H` is a finite graph with no isolated vertices, then
`generalizedEdgeExtremalNumber m H F₁ ≤ generalizedEdgeExtremalNumber m H F₂`. -/
theorem IsContained.generalizedEdgeExtremalNumber_le {m : ℕ} {W U₁ U₂ : Type*} [Finite W]
    {H : SimpleGraph W} {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (h : F₁ ⊑ F₂) (hH : ∀ w : W, ∃ w', H.Adj w w') :
    generalizedEdgeExtremalNumber m H F₁ ≤ generalizedEdgeExtremalNumber m H F₂ :=
  generalizedEdgeExtremalNumber_le_of_forall fun _ _ hm hF₁ ↦
    copyCount_le_generalizedEdgeExtremalNumber_of_forall_exists_adj hH hm
      fun hF₂ ↦ hF₁ (h.trans hF₂)

/-- Forbidding `H` itself forces every `H`-free graph to contain zero copies of `H`, so
`generalizedEdgeExtremalNumber m H H = 0`. -/
@[simp]
theorem generalizedEdgeExtremalNumber_self (m : ℕ) {W : Type*} (H : SimpleGraph W) :
    generalizedEdgeExtremalNumber m H H = 0 :=
  Nat.eq_zero_of_le_zero <| generalizedEdgeExtremalNumber_le_of_forall fun _ _ _ hH ↦
    (copyCount_eq_zero.mpr hH).le

/-- Counting unlabelled copies of `K₂` (`⊤ : SimpleGraph (Fin 2)`) across `m`-edge `F`-free graphs
yields `m` whenever at least one `m`-edge `F`-free finite graph exists. -/
theorem generalizedEdgeExtremalNumber_top_fin_two {m : ℕ} {U : Type*} {F : SimpleGraph U}
    (hex : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = m ∧ F.Free G) :
    generalizedEdgeExtremalNumber m (⊤ : SimpleGraph (Fin 2)) F = m := by
  have hcard : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeSet.ncard = m → #G.edgeFinset = m := fun G _ hm ↦ by
    rw [← hm, Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1
  refine le_antisymm ?_ ?_
  · refine generalizedEdgeExtremalNumber_le_of_forall fun n G hm _ ↦ ?_
    classical
    rw [copyCount_top_fin_two, hcard G hm]
  · obtain ⟨n, G, hm, hF⟩ := hex
    classical
    have hH : ∀ w : Fin 2, ∃ w', (⊤ : SimpleGraph (Fin 2)).Adj w w' := fun w ↦
      ⟨w + 1, by fin_cases w <;> decide⟩
    have hle := copyCount_le_generalizedEdgeExtremalNumber_of_forall_exists_adj hH hm hF
    rwa [copyCount_top_fin_two, hcard G hm] at hle

end GeneralizedEdgeExtremalNumber

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Forbidding triangles among `3`-edge graphs leaves zero triangles:
`generalizedEdgeExtremalNumber 3 K₃ K₃ = 0`. -/
theorem generalizedEdgeExtremalNumber_three_top_fin_three_self :
    generalizedEdgeExtremalNumber 3 (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) = 0 :=
  generalizedEdgeExtremalNumber_self 3 (⊤ : SimpleGraph (Fin 3))

/-- Among `K₄`-free finite graphs with `3` edges, the maximum number of triangles is `1` (attained
uniquely up to isolated vertices by `K₃`):
`generalizedEdgeExtremalNumber 3 K₃ K₄ = 1`. -/
theorem generalizedEdgeExtremalNumber_three_top_fin_three_top_fin_four :
    generalizedEdgeExtremalNumber 3 (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 4)) = 1 := by
  have hH : ∀ w : Fin 3, ∃ w', (⊤ : SimpleGraph (Fin 3)).Adj w w' := fun w ↦
    ⟨w + 1, by fin_cases w <;> decide⟩
  refine le_antisymm ?_ ?_
  · refine generalizedEdgeExtremalNumber_le_of_forall fun n G hm _ ↦ ?_
    classical
    rw [copyCount_top_eq_card_cliqueFinset]
    have hm' : #G.edgeFinset = 3 := by
      rw [← hm, Set.ncard_eq_toFinset_card' G.edgeSet]; congr 1
    refine Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ ↦ ?_
    have hE : ∀ S ∈ G.cliqueFinset 3,
        G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ S) = G.edgeFinset := fun S hS ↦ by
      rcases G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hS) with ⟨hcl, hc3⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hc3
      have hsub : ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) ⊆
          G.edgeFinset.filter (fun e ↦ ∀ x ∈ e, x ∈ ({a, b, c} : Finset (Fin n))) := by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨mem_edgeFinset.mpr (hcl (by simp) (by simp) hab),
            fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
        · exact mem_filter.mpr ⟨mem_edgeFinset.mpr (hcl (by simp) (by simp) hac),
            fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
        · exact mem_filter.mpr ⟨mem_edgeFinset.mpr (hcl (by simp) (by simp) hbc),
            fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
      have hpair_card : #({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))) = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp only [mem_singleton, Sym2.eq_iff]; grind
        · simp only [mem_insert, mem_singleton, Sym2.eq_iff]; grind
      exact eq_of_subset_of_card_le (filter_subset _ _)
        (hm' ▸ hpair_card ▸ card_le_card hsub)
    have hmem : ∀ S ∈ G.cliqueFinset 3, ∀ v : Fin n,
        v ∈ S ↔ ∃ e ∈ G.edgeFinset, v ∈ e := fun S hS v ↦ by
      rw [← hE S hS]
      refine ⟨fun hv ↦ ?_, fun ⟨e, he, hve⟩ ↦ (mem_filter.mp he).2 v hve⟩
      rcases G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hS) with ⟨hcl, hc3⟩
      obtain ⟨a, b, c, hab, hac, _, rfl⟩ := card_eq_three.mp hc3
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨s(v, b), mem_filter.mpr ⟨mem_edgeFinset.mpr (hcl (by simp) (by simp) hab),
          fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩,
          Sym2.mem_mk_left v b⟩
      · exact ⟨s(a, v), mem_filter.mpr ⟨mem_edgeFinset.mpr (hcl (by simp) (by simp) hab),
          fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩,
          Sym2.mem_mk_right a v⟩
      · exact ⟨s(a, v), mem_filter.mpr ⟨mem_edgeFinset.mpr (hcl (by simp) (by simp) hac),
          fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩,
          Sym2.mem_mk_right a v⟩
    ext v
    exact (hmem S₁ hS₁ v).trans (hmem S₂ hS₂ v).symm
  · have hm3 : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
      rw [Set.ncard_eq_toFinset_card' (⊤ : SimpleGraph (Fin 3)).edgeSet]
      have heq : (⊤ : SimpleGraph (Fin 3)).edgeSet.toFinset =
          (⊤ : SimpleGraph (Fin 3)).edgeFinset := by ext e; simp
      rw [heq]
      decide
    have hfree : (⊤ : SimpleGraph (Fin 4)).Free (⊤ : SimpleGraph (Fin 3)) := by
      rintro ⟨f⟩
      have hle := Fintype.card_le_of_injective f f.injective
      simp at hle
    have hcc : (⊤ : SimpleGraph (Fin 3)).copyCount (⊤ : SimpleGraph (Fin 3)) = 1 := by
      rw [copyCount_top_eq_card_cliqueFinset, PaperLib.SimpleGraph.card_cliqueFinset_top,
        Fintype.card_fin]
      decide
    have hle := copyCount_le_generalizedEdgeExtremalNumber_of_forall_exists_adj hH hm3 hfree
    rwa [hcc] at hle

/-- Sharpness of the no-isolated-vertices hypothesis `∀ w : W, ∃ w', H.Adj w w'` in
`bddAbove_generalizedEdgeExtremalNumber_set_of_forall_exists_adj`: for `H = K₁`
(`⊤ : SimpleGraph (Fin 1)`), `m = 0`, and `F = K₂`, adding isolated vertices yields arbitrarily
many copies of `K₁` with `0` edges, so the defining copy-count set is unbounded above. -/
theorem not_bddAbove_generalizedEdgeExtremalNumber_set_top_fin_one :
    ¬ BddAbove {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = 0 ∧ (⊤ : SimpleGraph (Fin 2)).Free G ∧
        G.copyCount (⊤ : SimpleGraph (Fin 1)) = k} := by
  rintro ⟨B, hB⟩
  have hmem : B + 1 ∈ {k : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = 0 ∧ (⊤ : SimpleGraph (Fin 2)).Free G ∧
        G.copyCount (⊤ : SimpleGraph (Fin 1)) = k} := by
    refine ⟨B + 1, ⊥, by simp, ?_, by rw [copyCount_top_fin_one, Fintype.card_fin]⟩
    rintro ⟨f⟩
    exact absurd (f.toHom.map_rel (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)) (by simp)
  exact Nat.not_succ_le_self B (hB hmem)

end Witnesses

end SimpleGraph
