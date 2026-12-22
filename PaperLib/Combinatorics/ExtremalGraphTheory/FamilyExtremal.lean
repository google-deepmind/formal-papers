/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import PaperLib.Combinatorics.MinDegreeThreshold.NeighborhoodVC
public import PaperLib.Combinatorics.SpectralGraph.AlphaMatrix

import PaperLib.Combinatorics.SpectralGraph.Nosal

/-!
# Forbidden-Family Extremal and Spectral Extremal Sets

Develops forbidden-family extremal and spectral extremal sets on finite simple graphs, reusing
`SimpleGraph.FamilyFree` (`PaperLib.Combinatorics.MinDegreeThreshold.NeighborhoodVC`),
`SimpleGraph.IsFamilySaturated` (`PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation`),
`SimpleGraph.extremalNumber` (`Mathlib.Combinatorics.SimpleGraph.Extremal.Basic`), and
`SimpleGraph.adjSpectralRadius` / `SimpleGraph.convexAdjSpectralRadius`
(`PaperLib.Combinatorics.SpectralGraph.AlphaMatrix`):

1. **Finite realizations and `FamilyFree` calculus**:
   `SimpleGraph.toFinGraphSigma`, `SimpleGraph.familyMaxOrder`, and `FamilyFree` monotonicity,
   hereditary, and Boolean API.
2. **Extremal functions and sets on `Fin n`**:
   `exFamily`/`EXFamily`, `exConnected`/`EXConnected`, `exContains`/`EXContains`,
   `exConnectedContains`/`EXConnectedContains`, `spexFamily`/`SPEXFamily`, and
   `spexAlphaFamily`/`SPEXAlphaFamily`, with upper bounds, attainment, isomorphism invariance, and
   `extremalNumber` correspondence.
3. **Structural bridges**:
   connected-to-general linear growth bridge (`ex_c = O(n) → ex = O(n)` over `ℕ` and `ℝ`, uniform
   and asymptotic), `IsFamilySaturated` for connected spectral and $\alpha$-spectral extremals
   (`0 ≤ α < 1`), and containment-restricted bridges.
4. **Concrete `[Nontrivial]` witnesses and sharpness barriers**:
   `K₂`-free `Fin 3`, `K₃`-free `Fin 4` (Turán + Nosal), `α < 1` sharpness (`P₄` at `α = 1`), and
   mixed connected containment barriers (`K₄ ⊔ K₁` vs `P₅` and `C₅` vs `T(5, 2)`).

## Main declarations

- **Families & realizations**: `SimpleGraph.toFinGraphSigma`, `SimpleGraph.toFinGraphSigma_def`,
  `SimpleGraph.toFinGraphSigma_fst`, `SimpleGraph.toFinGraphSigmaIso`,
  `SimpleGraph.free_toFinGraphSigma_iff`, `SimpleGraph.isContained_toFinGraphSigma_iff`,
  `SimpleGraph.familyMaxOrder`, `SimpleGraph.familyMaxOrder_def`,
  `SimpleGraph.fst_le_familyMaxOrder`, `SimpleGraph.familyMaxOrder_le_iff`,
  `SimpleGraph.FamilyFree.of_forall_isContained`, `SimpleGraph.FamilyFree.of_le`,
  `SimpleGraph.FamilyFree.of_isContained`, `SimpleGraph.FamilyFree.induce`,
  `SimpleGraph.familyFree_empty`, `SimpleGraph.familyFree_insert`,
  `SimpleGraph.familyFree_union`, `SimpleGraph.familyFree_singleton_toFinGraphSigma`,
  `SimpleGraph.familyFree_bot`, `SimpleGraph.familyFree_setOf_exists_iso_iff`.
- **Extremal functions & sets**: `SimpleGraph.exFamily`, `SimpleGraph.EXFamily`,
  `SimpleGraph.exConnected`, `SimpleGraph.EXConnected`, `SimpleGraph.exContains`,
  `SimpleGraph.EXContains`, `SimpleGraph.exConnectedContains`, `SimpleGraph.EXConnectedContains`,
  `SimpleGraph.spexFamily`, `SimpleGraph.SPEXFamily`, `SimpleGraph.spexAlphaFamily`,
  `SimpleGraph.SPEXAlphaFamily`, `SimpleGraph.card_edgeFinset_le_exFamily`,
  `SimpleGraph.card_edgeFinset_le_exFamily_of_fintype`, `SimpleGraph.ncard_edgeSet_le_exFamily`,
  `SimpleGraph.exFamily_le_iff`, `SimpleGraph.exFamily_le_iff_of_fintype`,
  `SimpleGraph.lt_exFamily_iff`, `SimpleGraph.exFamily_anti`, `SimpleGraph.exFamily_congr`,
  `SimpleGraph.exFamily_eq_sSup_card_of_fintypeCard_eq`, `SimpleGraph.exFamily_eq_sSup_ncard`,
  `SimpleGraph.card_edgeFinset_le_exConnected`,
  `SimpleGraph.card_edgeFinset_le_exContains`, `SimpleGraph.card_edgeFinset_le_exConnectedContains`,
  `SimpleGraph.exConnected_le_exFamily`, `SimpleGraph.exContains_le_exFamily`,
  `SimpleGraph.exConnectedContains_le_exConnected`, `SimpleGraph.exConnectedContains_le_exContains`,
  `SimpleGraph.adjSpectralRadius_le_spexFamily`,
  `SimpleGraph.convexAdjSpectralRadius_le_spexAlphaFamily`, `SimpleGraph.spexFamily_nonneg`,
  `SimpleGraph.spexAlphaFamily_nonneg`, `SimpleGraph.spexAlphaFamily_zero`,
  `SimpleGraph.SPEXAlphaFamily_zero`, `SimpleGraph.spexFamily_eq_sSup`,
  `SimpleGraph.exists_mem_EXFamily`, `SimpleGraph.exists_mem_EXFamily_of_ne_bot`,
  `SimpleGraph.exists_mem_EXConnected`, `SimpleGraph.exists_mem_EXContains`,
  `SimpleGraph.exists_mem_EXConnectedContains`, `SimpleGraph.exists_mem_SPEXFamily`,
  `SimpleGraph.exists_mem_SPEXAlphaFamily`, `SimpleGraph.mem_EXFamily_of_iso`,
  `SimpleGraph.mem_EXConnected_of_iso`, `SimpleGraph.mem_EXContains_of_iso`,
  `SimpleGraph.mem_EXConnectedContains_of_iso`, `SimpleGraph.mem_SPEXFamily_of_iso`,
  `SimpleGraph.mem_SPEXAlphaFamily_of_iso`, `SimpleGraph.exFamily_singleton`,
  `SimpleGraph.exFamily_singleton_toFinGraphSigma`, `SimpleGraph.isExtremal_familyFree_iff`.
- **Structural bridges**: `SimpleGraph.exFamily_le_mul_of_forall_exConnected_le`,
  `SimpleGraph.exists_forall_exFamily_le_mul_of_exists_exConnected_le`,
  `SimpleGraph.exFamily_real_le_mul_of_forall_exConnected_le`,
  `SimpleGraph.exists_real_forall_exFamily_le_mul_of_exists_exConnected_le`,
  `SimpleGraph.card_edgeFinset_real_le_mul_of_exFamily_le`,
  `SimpleGraph.IsFamilySaturated.of_mem_SPEXFamily`,
  `SimpleGraph.IsFamilySaturated.of_mem_SPEXAlphaFamily`,
  `SimpleGraph.exContains_eq_exFamily_of_mem_EXFamily`,
  `SimpleGraph.mem_EXContains_of_mem_EXFamily`, `SimpleGraph.EXContains_subset_EXFamily`,
  `SimpleGraph.exConnectedContains_eq_exConnected_of_mem_EXConnected`,
  `SimpleGraph.mem_EXConnectedContains_of_mem_EXConnected`,
  `SimpleGraph.EXConnectedContains_subset_EXConnected`,
  `SimpleGraph.exConnected_le_exContains_of_mem_EXConnected`,
  `SimpleGraph.exContains_eq_exConnected_of_exists_connected`,
  `SimpleGraph.exContains_eq_exConnected_of_exFamily_eq`,
  `SimpleGraph.mem_EXContains_of_mem_EXConnected_of_le`,
  `SimpleGraph.mem_EXConnected_of_mem_EXContains_of_le`.
- **Witnesses & sharpness**: `SimpleGraph.exFamily_fin_three_k2`,
  `SimpleGraph.EXFamily_fin_three_k2`, `SimpleGraph.exConnected_fin_three_k2`,
  `SimpleGraph.EXConnected_fin_three_k2`, `SimpleGraph.spexFamily_fin_three_k2`,
  `SimpleGraph.SPEXFamily_fin_three_k2`, `SimpleGraph.spexAlphaFamily_fin_three_k2`,
  `SimpleGraph.SPEXAlphaFamily_fin_three_k2`, `SimpleGraph.isFamilySaturated_bot_fin_three_k2`,
  `SimpleGraph.exFamily_fin_four_k3`, `SimpleGraph.exConnected_fin_four_k3`,
  `SimpleGraph.spexFamily_fin_four_k3`, `SimpleGraph.turanGraph_four_two_mem_extremal_k3`,
  `SimpleGraph.isFamilySaturated_turanGraph_four_two_k3`,
  `SimpleGraph.exists_connected_mem_SPEXAlphaFamily_one_not_isFamilySaturated`,
  `SimpleGraph.exists_exConnected_lt_exContains`,
  `SimpleGraph.exists_connected_mem_EXContains_not_mem_EXConnected`.

## References

* John Byrne, Dheer Noal Desai, Michael Tait, *A general theorem in spectral extremal graph
  theory*, arXiv:2401.07266 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Finite Realizations and `FamilyFree` Calculus -/

section FamilyFreeAndRealizations

/-- Canonical `Fin`-indexed realization `⟨|W|, G.comap (Fintype.equivFin W).symm⟩` of `G`. -/
@[expose] noncomputable def toFinGraphSigma {W : Type*} [Fintype W] (G : SimpleGraph W) :
    Σ m : ℕ, SimpleGraph (Fin m) := ⟨Fintype.card W, G.comap (Fintype.equivFin W).symm⟩

/-- Definitional expansion of `SimpleGraph.toFinGraphSigma`. -/
theorem toFinGraphSigma_def {W : Type*} [Fintype W] (G : SimpleGraph W) :
    toFinGraphSigma G = ⟨Fintype.card W, G.comap (Fintype.equivFin W).symm⟩ := rfl

/-- The vertex order `(toFinGraphSigma G).1` equals `Fintype.card W`. -/
@[simp, grind =]
theorem toFinGraphSigma_fst {W : Type*} [Fintype W] (G : SimpleGraph W) :
    (toFinGraphSigma G).1 = Fintype.card W := rfl

/-- Canonical graph isomorphism `(toFinGraphSigma G).2 ≃g G`. -/
@[expose] noncomputable def toFinGraphSigmaIso {W : Type*} [Fintype W] (G : SimpleGraph W) :
    (toFinGraphSigma G).2 ≃g G := Iso.comap (Fintype.equivFin W).symm G

/-- Freeness with respect to `toFinGraphSigma G` coincides with `G.Free`. -/
@[grind =]
theorem free_toFinGraphSigma_iff {W V : Type*} [Fintype W] (G : SimpleGraph W)
    (H : SimpleGraph V) : (toFinGraphSigma G).2.Free H ↔ G.Free H :=
  free_congr_left (toFinGraphSigmaIso G)

/-- Containment of `(toFinGraphSigma G).2` coincides with containment of `G`. -/
@[simp, grind =]
theorem isContained_toFinGraphSigma_iff {W V : Type*} [Fintype W] (G : SimpleGraph W)
    (H : SimpleGraph V) : (toFinGraphSigma G).2 ⊑ H ↔ G ⊑ H :=
  isContained_congr_left (toFinGraphSigmaIso G)

/-- Maximum vertex order `Finset.sup` among members of a finite family `ℱ` (`0` if empty). -/
@[expose] noncomputable def familyMaxOrder (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (hℱ : ℱ.Finite) : ℕ := hℱ.toFinset.sup Sigma.fst

/-- Definitional expansion of `SimpleGraph.familyMaxOrder`. -/
theorem familyMaxOrder_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (hℱ : ℱ.Finite) :
    familyMaxOrder ℱ hℱ = hℱ.toFinset.sup Sigma.fst := rfl

/-- Every member of a finite family `ℱ` has vertex order at most `familyMaxOrder ℱ hℱ`. -/
theorem fst_le_familyMaxOrder {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hℱ : ℱ.Finite)
    {F : Σ m : ℕ, SimpleGraph (Fin m)} (hF : F ∈ ℱ) : F.1 ≤ familyMaxOrder ℱ hℱ :=
  Finset.le_sup (f := Sigma.fst) (hℱ.mem_toFinset.mpr hF)

/-- Characterization of upper bounds on `familyMaxOrder ℱ hℱ`. -/
theorem familyMaxOrder_le_iff {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hℱ : ℱ.Finite)
    {M : ℕ} : familyMaxOrder ℱ hℱ ≤ M ↔ ∀ F ∈ ℱ, F.1 ≤ M := by
  simp only [familyMaxOrder_def, Finset.sup_le_iff, Set.Finite.mem_toFinset]

/-- Containment monotonicity of `FamilyFree`: if every `F₁ ∈ ℱ₁` contains some `F₂ ∈ ℱ₂`,
then every `ℱ₂`-free graph is `ℱ₁`-free. -/
theorem FamilyFree.of_forall_isContained {V : Type*} {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph V} (hG : FamilyFree ℱ₂ G)
    (hdom : ∀ F₁ ∈ ℱ₁, ∃ F₂ ∈ ℱ₂, F₂.2 ⊑ F₁.2) : FamilyFree ℱ₁ G :=
  fun F₁ hF₁ ⟨c₁⟩ ↦ let ⟨F₂, hF₂, ⟨c₂⟩⟩ := hdom F₁ hF₁; hG F₂ hF₂ ⟨c₁.comp c₂⟩

/-- `FamilyFree` is inherited by spanning subgraphs (`H ≤ G`). -/
theorem FamilyFree.of_le {V : Type*} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {H G : SimpleGraph V} (hG : FamilyFree ℱ G) (hHG : H ≤ G) : FamilyFree ℱ H :=
  hG.of_hom (Hom.ofLE hHG) Function.injective_id

/-- `FamilyFree` is inherited along subgraph containment (`H ⊑ G`). -/
theorem FamilyFree.of_isContained {V W : Type*} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {H : SimpleGraph W} {G : SimpleGraph V} (hG : FamilyFree ℱ G) (hHG : H ⊑ G) :
    FamilyFree ℱ H := let ⟨c⟩ := hHG; hG.of_hom c.toHom c.injective

/-- `FamilyFree` is inherited by induced subgraphs `G.induce S`. -/
theorem FamilyFree.induce {V : Type*} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph V} (hG : FamilyFree ℱ G) (S : Set V) : FamilyFree ℱ (G.induce S) :=
  hG.of_hom (Embedding.induce S).toHom Subtype.val_injective

/-- Every graph is `∅`-free. -/
theorem familyFree_empty {V : Type*} (G : SimpleGraph V) :
    FamilyFree (∅ : Set (Σ m : ℕ, SimpleGraph (Fin m))) G := fun _ h ↦ False.elim h

/-- `FamilyFree` on `insert F ℱ` splits as `F.2.Free G ∧ FamilyFree ℱ G`. -/
@[grind =]
theorem familyFree_insert {V : Type*} (F : Σ m : ℕ, SimpleGraph (Fin m))
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph V) :
    FamilyFree (insert F ℱ) G ↔ F.2.Free G ∧ FamilyFree ℱ G := by
  simp only [familyFree_iff, Set.mem_insert_iff, forall_eq_or_imp]

/-- `FamilyFree` on `ℱ₁ ∪ ℱ₂` splits as `FamilyFree ℱ₁ G ∧ FamilyFree ℱ₂ G`. -/
@[grind =]
theorem familyFree_union {V : Type*} (ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m)))
    (G : SimpleGraph V) : FamilyFree (ℱ₁ ∪ ℱ₂) G ↔ FamilyFree ℱ₁ G ∧ FamilyFree ℱ₂ G := by
  simp only [familyFree_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun F hF ↦ h F (Or.inl hF), fun F hF ↦ h F (Or.inr hF)⟩,
    fun ⟨h₁, h₂⟩ F hF ↦ hF.elim (h₁ F) (h₂ F)⟩

/-- `FamilyFree` on `{toFinGraphSigma H}` is equivalent to `H.Free G`. -/
theorem familyFree_singleton_toFinGraphSigma {V W : Type*} [Fintype W]
    (H : SimpleGraph W) (G : SimpleGraph V) : FamilyFree {toFinGraphSigma H} G ↔ H.Free G := by
  rw [familyFree_singleton, free_toFinGraphSigma_iff]

/-- The edgeless graph `⊥` is `ℱ`-free whenever every member of `ℱ` has at least one edge. -/
theorem familyFree_bot {V : Type*} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : ∀ F ∈ ℱ, F.2 ≠ ⊥) : FamilyFree ℱ (⊥ : SimpleGraph V) :=
  fun F hF ↦ free_bot (hℱ F hF)

/-- For a finite host graph `G`, forbidding all finite canonical copies of an indexed family
`F : ∀ i, SimpleGraph (W i)` is equivalent to `(F i).Free G` for every `i`. -/
theorem familyFree_setOf_exists_iso_iff {V : Type*} [Finite V] {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (G : SimpleGraph V) :
    FamilyFree { P : Σ m : ℕ, SimpleGraph (Fin m) | ∃ i, Nonempty (P.2 ≃g F i) } G ↔
      ∀ i, (F i).Free G := by
  rw [familyFree_iff]
  refine ⟨fun h i ⟨f⟩ ↦ ?_, fun h P ⟨i, ⟨e⟩⟩ ↦ (free_congr_left e).mpr (h i)⟩
  have : Finite (W i) := Finite.of_injective f f.injective
  have : Fintype (W i) := Fintype.ofFinite (W i)
  exact ((free_toFinGraphSigma_iff (F i) G).mp
    (h (toFinGraphSigma (F i)) ⟨i, ⟨toFinGraphSigmaIso (F i)⟩⟩)) ⟨f⟩

end FamilyFreeAndRealizations

/-! ### 2. Extremal Functions and Extremal Sets on `Fin n` -/

section ExtremalDefsAndAPI

private lemma card_edgeFinset_congr_fintype {V : Type*} {G : SimpleGraph V}
    (f₁ f₂ : Fintype G.edgeSet) :
    @Finset.card (Sym2 V) (@SimpleGraph.edgeFinset V G f₁) =
      @Finset.card (Sym2 V) (@SimpleGraph.edgeFinset V G f₂) := by
  rw [Subsingleton.elim f₁ f₂]

private lemma card_edgeFinset_le_sup_pred {n : ℕ} (P : SimpleGraph (Fin n) → Prop)
    [DecidablePred P] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : P G) :
    G.edgeFinset.card ≤ (Finset.univ.filter P).sup fun H ↦
      @Finset.card (Sym2 (Fin n)) (@SimpleGraph.edgeFinset (Fin n) H
        (@fintypeEdgeSet (Fin n) H _ fun _ _ ↦ Classical.propDecidable _)) :=
  (card_edgeFinset_congr_fintype _ _).trans_le
    (Finset.le_sup (f := fun H : SimpleGraph (Fin n) ↦
      @Finset.card (Sym2 (Fin n)) (@SimpleGraph.edgeFinset (Fin n) H
        (@fintypeEdgeSet (Fin n) H _ fun _ _ ↦ Classical.propDecidable _)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩))

private lemma exists_max_edgeFinset_filter {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (h : ∃ G : SimpleGraph (Fin n), P G) :
    ∃ G : SimpleGraph (Fin n), P G ∧ (by classical exact G.edgeFinset.card) =
      (by classical exact (Finset.univ.filter P).sup fun H ↦ H.edgeFinset.card) := by
  classical
  obtain ⟨G₀, hG₀⟩ := h
  have hS : (Finset.univ.filter P).Nonempty := ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ G₀, hG₀⟩⟩
  obtain ⟨G, hGS, hmax⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter P) hS
    fun H : SimpleGraph (Fin n) ↦ H.edgeFinset.card
  exact ⟨G, (Finset.mem_filter.mp hGS).2, hmax.symm⟩

private lemma exists_max_real_filter {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    (f : SimpleGraph (Fin n) → ℝ) (h : ∃ G : SimpleGraph (Fin n), P G) :
    ∃ G : SimpleGraph (Fin n), P G ∧ f G = (by
      classical
      exact if hs : (Finset.univ.filter P).Nonempty
        then (Finset.univ.filter P).sup' hs f else 0) := by
  classical
  obtain ⟨G₀, hG₀⟩ := h
  have hS : (Finset.univ.filter P).Nonempty := ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ G₀, hG₀⟩⟩
  obtain ⟨G, hGS, hmax⟩ := Finset.exists_mem_eq_sup' hS f
  refine ⟨G, (Finset.mem_filter.mp hGS).2, ?_⟩
  rw [dite_eq_left_of_eq_true (eq_true hS), hmax]

/-- Maximum number of edges in an `ℱ`-free simple graph on `Fin n` (`0` if none exists). -/
@[expose] noncomputable def exFamily (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).sup
    fun G ↦ G.edgeFinset.card

/-- Set of `ℱ`-free simple graphs on `Fin n` attaining `exFamily n ℱ` edges. -/
@[expose] def EXFamily (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    Set (SimpleGraph (Fin n)) :=
  { G | FamilyFree ℱ G ∧ (by classical exact G.edgeFinset.card) = exFamily n ℱ }

/-- Maximum number of edges in a connected `ℱ`-free simple graph on `Fin n` (`0` if none). -/
@[expose] noncomputable def exConnected (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ G.Connected ∧ FamilyFree ℱ G).sup
    fun G ↦ G.edgeFinset.card

/-- Set of connected `ℱ`-free simple graphs on `Fin n` attaining `exConnected n ℱ` edges. -/
@[expose] def EXConnected (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    Set (SimpleGraph (Fin n)) :=
  { G | G.Connected ∧ FamilyFree ℱ G ∧ (by classical exact G.edgeFinset.card) = exConnected n ℱ }

/-- Maximum number of edges in an `ℱ`-free simple graph on `Fin n` containing `H₀`. -/
@[expose] noncomputable def exContains (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ H₀ ⊑ G ∧ FamilyFree ℱ G).sup
    fun G ↦ G.edgeFinset.card

/-- Set of `ℱ`-free simple graphs on `Fin n` containing `H₀` with `exContains n H₀ ℱ` edges. -/
@[expose] def EXContains (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : Set (SimpleGraph (Fin n)) :=
  { G | H₀ ⊑ G ∧ FamilyFree ℱ G ∧ (by classical exact G.edgeFinset.card) = exContains n H₀ ℱ }

/-- Maximum number of edges in a connected `ℱ`-free simple graph on `Fin n` containing `H₀`. -/
@[expose] noncomputable def exConnectedContains (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
    G.Connected ∧ H₀ ⊑ G ∧ FamilyFree ℱ G).sup fun G ↦ G.edgeFinset.card

/-- Set of connected `ℱ`-free graphs on `Fin n` containing `H₀` with
`exConnectedContains n H₀ ℱ` edges. -/
@[expose] def EXConnectedContains (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : Set (SimpleGraph (Fin n)) :=
  { G | G.Connected ∧ H₀ ⊑ G ∧ FamilyFree ℱ G ∧
      (by classical exact G.edgeFinset.card) = exConnectedContains n H₀ ℱ }

/-- Maximum adjacency spectral radius among `ℱ`-free simple graphs on `Fin n` (`0` if empty). -/
@[expose] noncomputable def spexFamily (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).Nonempty
    then (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).sup' h
      fun G ↦ G.adjSpectralRadius else 0

/-- Set of `ℱ`-free simple graphs on `Fin n` attaining `spexFamily n ℱ`. -/
@[expose] def SPEXFamily (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    Set (SimpleGraph (Fin n)) :=
  { G | FamilyFree ℱ G ∧ (by classical exact G.adjSpectralRadius) = spexFamily n ℱ }

/-- Maximum `α`-spectral radius among `ℱ`-free simple graphs on `Fin n` (`0` if empty). -/
@[expose] noncomputable def spexAlphaFamily (n : ℕ) (α : ℝ)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).Nonempty
    then (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).sup' h
      fun G ↦ G.convexAdjSpectralRadius α else 0

/-- Set of `ℱ`-free simple graphs on `Fin n` attaining `spexAlphaFamily n α ℱ`. -/
@[expose] def SPEXAlphaFamily (n : ℕ) (α : ℝ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    Set (SimpleGraph (Fin n)) :=
  { G | FamilyFree ℱ G ∧
      (by classical exact G.convexAdjSpectralRadius α) = spexAlphaFamily n α ℱ }

/-- Definitional expansion of `SimpleGraph.exFamily`. -/
theorem exFamily_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    exFamily n ℱ = (by
      classical
      exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).sup
        fun G ↦ G.edgeFinset.card) := rfl

/-- Definitional expansion of `SimpleGraph.EXFamily`. -/
theorem EXFamily_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    EXFamily n ℱ = { G | FamilyFree ℱ G ∧ (by classical exact G.edgeFinset.card) =
      exFamily n ℱ } := rfl

/-- Membership characterization for `SimpleGraph.EXFamily`. -/
theorem mem_EXFamily_iff {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G ∈ EXFamily n ℱ ↔ FamilyFree ℱ G ∧ G.edgeFinset.card = exFamily n ℱ := by
  classical
  exact and_congr_right fun _ ↦ by rw [card_edgeFinset_congr_fintype]

/-- Definitional expansion of `SimpleGraph.exConnected`. -/
theorem exConnected_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    exConnected n ℱ = (by
      classical
      exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
        G.Connected ∧ FamilyFree ℱ G).sup fun G ↦ G.edgeFinset.card) := rfl

/-- Definitional expansion of `SimpleGraph.EXConnected`. -/
theorem EXConnected_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    EXConnected n ℱ = { G | G.Connected ∧ FamilyFree ℱ G ∧
      (by classical exact G.edgeFinset.card) = exConnected n ℱ } := rfl

/-- Membership characterization for `SimpleGraph.EXConnected`. -/
theorem mem_EXConnected_iff {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G ∈ EXConnected n ℱ ↔ G.Connected ∧ FamilyFree ℱ G ∧ G.edgeFinset.card = exConnected n ℱ := by
  classical
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [card_edgeFinset_congr_fintype]

/-- Definitional expansion of `SimpleGraph.exContains`. -/
theorem exContains_def (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    exContains n H₀ ℱ = (by
      classical
      exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
        H₀ ⊑ G ∧ FamilyFree ℱ G).sup fun G ↦ G.edgeFinset.card) := rfl

/-- Definitional expansion of `SimpleGraph.EXContains`. -/
theorem EXContains_def (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    EXContains n H₀ ℱ = { G | H₀ ⊑ G ∧ FamilyFree ℱ G ∧
      (by classical exact G.edgeFinset.card) = exContains n H₀ ℱ } := rfl

/-- Membership characterization for `SimpleGraph.EXContains`. -/
theorem mem_EXContains_iff {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G ∈ EXContains n H₀ ℱ ↔ H₀ ⊑ G ∧ FamilyFree ℱ G ∧ G.edgeFinset.card = exContains n H₀ ℱ := by
  classical
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [card_edgeFinset_congr_fintype]

/-- Definitional expansion of `SimpleGraph.exConnectedContains`. -/
theorem exConnectedContains_def (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    exConnectedContains n H₀ ℱ = (by
      classical
      exact (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦
        G.Connected ∧ H₀ ⊑ G ∧ FamilyFree ℱ G).sup fun G ↦ G.edgeFinset.card) := rfl

/-- Definitional expansion of `SimpleGraph.EXConnectedContains`. -/
theorem EXConnectedContains_def (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    EXConnectedContains n H₀ ℱ = { G | G.Connected ∧ H₀ ⊑ G ∧ FamilyFree ℱ G ∧
      (by classical exact G.edgeFinset.card) = exConnectedContains n H₀ ℱ } := rfl

/-- Membership characterization for `SimpleGraph.EXConnectedContains`. -/
theorem mem_EXConnectedContains_iff {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G ∈ EXConnectedContains n H₀ ℱ ↔
      G.Connected ∧ H₀ ⊑ G ∧ FamilyFree ℱ G ∧
        G.edgeFinset.card = exConnectedContains n H₀ ℱ := by
  classical
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    rw [card_edgeFinset_congr_fintype]

/-- Definitional expansion of `SimpleGraph.spexFamily`. -/
theorem spexFamily_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    spexFamily n ℱ = (by
      classical
      exact if h : (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).Nonempty
        then (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).sup' h
          fun G ↦ G.adjSpectralRadius else 0) := rfl

/-- Definitional expansion of `SimpleGraph.SPEXFamily`. -/
theorem SPEXFamily_def (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    SPEXFamily n ℱ = { G | FamilyFree ℱ G ∧ (by classical exact G.adjSpectralRadius) =
      spexFamily n ℱ } := rfl

/-- Membership characterization for `SimpleGraph.SPEXFamily`. -/
theorem mem_SPEXFamily_iff {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G ∈ SPEXFamily n ℱ ↔ FamilyFree ℱ G ∧ G.adjSpectralRadius = spexFamily n ℱ := by
  classical
  exact and_congr_right fun _ ↦ by rw [adjSpectralRadius_congr]

/-- Definitional expansion of `SimpleGraph.spexAlphaFamily`. -/
theorem spexAlphaFamily_def (n : ℕ) (α : ℝ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    spexAlphaFamily n α ℱ = (by
      classical
      exact if h : (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).Nonempty
        then (Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ FamilyFree ℱ G).sup' h
          fun G ↦ G.convexAdjSpectralRadius α else 0) := rfl

/-- Definitional expansion of `SimpleGraph.SPEXAlphaFamily`. -/
theorem SPEXAlphaFamily_def (n : ℕ) (α : ℝ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    SPEXAlphaFamily n α ℱ = { G | FamilyFree ℱ G ∧
      (by classical exact G.convexAdjSpectralRadius α) = spexAlphaFamily n α ℱ } := rfl

/-- Membership characterization for `SimpleGraph.SPEXAlphaFamily`. -/
theorem mem_SPEXAlphaFamily_iff {n : ℕ} {α : ℝ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G ∈ SPEXAlphaFamily n α ℱ ↔
      FamilyFree ℱ G ∧ G.convexAdjSpectralRadius α = spexAlphaFamily n α ℱ := by
  classical
  exact and_congr_right fun _ ↦ by rw [convexAdjSpectralRadius_congr_decidable]

/-- Every `ℱ`-free simple graph on `Fin n` has at most `exFamily n ℱ` edges. -/
theorem card_edgeFinset_le_exFamily {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : FamilyFree ℱ G) :
    G.edgeFinset.card ≤ exFamily n ℱ := by
  classical
  rw [exFamily_def]
  exact card_edgeFinset_le_sup_pred _ hG

/-- Every `ℱ`-free simple graph on any finite type `V` has at most
`exFamily (Fintype.card V) ℱ` edges. -/
theorem card_edgeFinset_le_exFamily_of_fintype {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : FamilyFree ℱ G) : G.edgeFinset.card ≤ exFamily (Fintype.card V) ℱ := by
  classical
  let hiso := Iso.map (Fintype.equivFin V) G
  rw [hiso.card_edgeFinset_eq]
  exact card_edgeFinset_le_exFamily ((hiso.familyFree_iff).mp hG)

/-- `exFamily n ℱ ≤ m` iff every `ℱ`-free simple graph on `Fin n` has at most `m` edges. -/
theorem exFamily_le_iff {n m : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} :
    exFamily n ℱ ≤ m ↔
      ∀ ⦃G : SimpleGraph (Fin n)⦄ [DecidableRel G.Adj], FamilyFree ℱ G → G.edgeFinset.card ≤ m := by
  classical
  refine ⟨fun h G _ hG ↦ (card_edgeFinset_le_exFamily hG).trans h, fun h ↦ ?_⟩
  rw [exFamily_def, Finset.sup_le_iff]
  exact fun G hG ↦ h (Finset.mem_filter.mp hG).2

/-- `m < exFamily n ℱ` iff there exists an `ℱ`-free graph on `Fin n` with `> m` edges. -/
theorem lt_exFamily_iff {n m : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} :
    m < exFamily n ℱ ↔ ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      FamilyFree ℱ G ∧ m < G.edgeFinset.card := by
  classical
  rw [exFamily_def, Finset.lt_sup_iff]
  refine ⟨fun ⟨G, hG, hlt⟩ ↦ ⟨G, inferInstance, (Finset.mem_filter.mp hG).2, hlt⟩,
    fun ⟨G, _, hG, hlt⟩ ↦ ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩, ?_⟩⟩
  rwa [← card_edgeFinset_congr_fintype]

/-- Every `ℱ`-free simple graph on any finite type `V` satisfies
`G.edgeSet.ncard ≤ exFamily (Fintype.card V) ℱ`. -/
theorem ncard_edgeSet_le_exFamily {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph V} (hG : FamilyFree ℱ G) :
    G.edgeSet.ncard ≤ exFamily (Fintype.card V) ℱ := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_exFamily_of_fintype hG

/-- `exFamily (Fintype.card V) ℱ ≤ m` iff every `ℱ`-free graph on `V` has at most `m` edges. -/
theorem exFamily_le_iff_of_fintype {V : Type*} [Fintype V] {m : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} :
    exFamily (Fintype.card V) ℱ ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj], FamilyFree ℱ G → G.edgeFinset.card ≤ m := by
  refine ⟨fun h G _ hG ↦ (card_edgeFinset_le_exFamily_of_fintype hG).trans h,
    fun h ↦ exFamily_le_iff.mpr fun G _ hG ↦ ?_⟩
  classical
  let e := Iso.map (Fintype.equivFin V).symm G
  rw [e.card_edgeFinset_eq]
  exact h (e.familyFree_iff.mp hG)

/-- Antitonicity of `SimpleGraph.exFamily`: enlarging `ℱ` cannot increase `exFamily n ℱ`. -/
theorem exFamily_anti {n : ℕ} {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (hsub : ℱ₁ ⊆ ℱ₂) :
    exFamily n ℱ₂ ≤ exFamily n ℱ₁ :=
  exFamily_le_iff.mpr fun _ _ hG ↦ card_edgeFinset_le_exFamily (hG.anti hsub)

/-- Two forbidden families admitting the same `FamilyFree` graphs on `Fin n` have equal
`exFamily`. -/
theorem exFamily_congr {n : ℕ} {ℱ₁ ℱ₂ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∀ G : SimpleGraph (Fin n), FamilyFree ℱ₁ G ↔ FamilyFree ℱ₂ G) :
    exFamily n ℱ₁ = exFamily n ℱ₂ :=
  le_antisymm
    (exFamily_le_iff.mpr fun G _ hG ↦ card_edgeFinset_le_exFamily ((h G).mp hG))
    (exFamily_le_iff.mpr fun G _ hG ↦ card_edgeFinset_le_exFamily ((h G).mpr hG))

/-- `sSup` characterization of `SimpleGraph.exFamily` over any finite vertex type `V` of
cardinality `n`. -/
theorem exFamily_eq_sSup_card_of_fintypeCard_eq {V : Type*} [Fintype V] {n : ℕ}
    (hc : Fintype.card V = n) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    exFamily n ℱ = sSup {m : ℕ | ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      FamilyFree ℱ G ∧ G.edgeFinset.card = m} := by
  subst hc
  have hbdd : BddAbove {m : ℕ | ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      FamilyFree ℱ G ∧ G.edgeFinset.card = m} :=
    ⟨exFamily (Fintype.card V) ℱ, fun _ ⟨_, _, hG, hm⟩ ↦
      hm ▸ card_edgeFinset_le_exFamily_of_fintype hG⟩
  refine le_antisymm ?_ ((csSup_le_iff' hbdd).mpr fun _ ⟨_, _, hG, hm⟩ ↦
    hm ▸ card_edgeFinset_le_exFamily_of_fintype hG)
  exact exFamily_le_iff_of_fintype.mpr fun G _ hG ↦ le_csSup hbdd ⟨G, inferInstance, hG, rfl⟩

/-- `sSup` characterization of `SimpleGraph.exFamily` via `edgeSet.ncard`. -/
theorem exFamily_eq_sSup_ncard (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    exFamily n ℱ = sSup {e : ℕ | ∃ G : SimpleGraph (Fin n),
      FamilyFree ℱ G ∧ G.edgeSet.ncard = e} := by
  rw [exFamily_eq_sSup_card_of_fintypeCard_eq (Fintype.card_fin n) ℱ]
  congr 1; ext e
  refine ⟨fun ⟨G, _, hG, he⟩ ↦ ⟨G, hG, by rw [← coe_edgeFinset, Set.ncard_coe_finset, he]⟩,
    fun ⟨G, hG, he⟩ ↦ ?_⟩
  classical
  exact ⟨G, inferInstance, hG, by rw [← Set.ncard_coe_finset, coe_edgeFinset, he]⟩

/-- Every connected `ℱ`-free simple graph on `Fin n` has at most `exConnected n ℱ` edges. -/
theorem card_edgeFinset_le_exConnected {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) (hG : FamilyFree ℱ G) :
    G.edgeFinset.card ≤ exConnected n ℱ := by
  classical
  rw [exConnected_def]
  exact card_edgeFinset_le_sup_pred _ ⟨hconn, hG⟩

/-- Every `ℱ`-free simple graph on `Fin n` containing `H₀` has at most `exContains n H₀ ℱ` edges. -/
theorem card_edgeFinset_le_exContains {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hsub : H₀ ⊑ G) (hG : FamilyFree ℱ G) : G.edgeFinset.card ≤ exContains n H₀ ℱ := by
  classical
  rw [exContains_def]
  exact card_edgeFinset_le_sup_pred _ ⟨hsub, hG⟩

/-- Every connected `ℱ`-free graph on `Fin n` containing `H₀` has at most
`exConnectedContains n H₀ ℱ` edges. -/
theorem card_edgeFinset_le_exConnectedContains {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hsub : H₀ ⊑ G) (hG : FamilyFree ℱ G) :
    G.edgeFinset.card ≤ exConnectedContains n H₀ ℱ := by
  classical
  rw [exConnectedContains_def]
  exact card_edgeFinset_le_sup_pred _ ⟨hconn, hsub, hG⟩

/-- `exConnected n ℱ ≤ exFamily n ℱ`. -/
theorem exConnected_le_exFamily (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    exConnected n ℱ ≤ exFamily n ℱ := by
  classical
  rw [exConnected_def, Finset.sup_le_iff]
  exact fun G hG ↦ card_edgeFinset_le_exFamily (Finset.mem_filter.mp hG).2.2

/-- `exContains n H₀ ℱ ≤ exFamily n ℱ`. -/
theorem exContains_le_exFamily (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : exContains n H₀ ℱ ≤ exFamily n ℱ := by
  classical
  rw [exContains_def, Finset.sup_le_iff]
  exact fun G hG ↦ card_edgeFinset_le_exFamily (Finset.mem_filter.mp hG).2.2

/-- `exConnectedContains n H₀ ℱ ≤ exConnected n ℱ`. -/
theorem exConnectedContains_le_exConnected (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : exConnectedContains n H₀ ℱ ≤ exConnected n ℱ := by
  classical
  rw [exConnectedContains_def, Finset.sup_le_iff]
  exact fun G hG ↦ card_edgeFinset_le_exConnected (Finset.mem_filter.mp hG).2.1
    (Finset.mem_filter.mp hG).2.2.2

/-- `exConnectedContains n H₀ ℱ ≤ exContains n H₀ ℱ`. -/
theorem exConnectedContains_le_exContains (n : ℕ) {W : Type*} (H₀ : SimpleGraph W)
    (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : exConnectedContains n H₀ ℱ ≤ exContains n H₀ ℱ := by
  classical
  rw [exConnectedContains_def, Finset.sup_le_iff]
  exact fun G hG ↦ card_edgeFinset_le_exContains (Finset.mem_filter.mp hG).2.2.1
    (Finset.mem_filter.mp hG).2.2.2

/-- Every `ℱ`-free simple graph on `Fin n` has adjacency spectral radius `≤ spexFamily n ℱ`. -/
theorem adjSpectralRadius_le_spexFamily {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : FamilyFree ℱ G) :
    G.adjSpectralRadius ≤ spexFamily n ℱ := by
  classical
  have hmem : G ∈ Finset.univ.filter fun H : SimpleGraph (Fin n) ↦ FamilyFree ℱ H :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩
  rw [spexFamily_def, dite_eq_left_of_eq_true (eq_true ⟨G, hmem⟩)]
  exact (adjSpectralRadius_congr _ _).trans_le (Finset.le_sup' (fun H : SimpleGraph (Fin n) ↦
    @adjSpectralRadius (Fin n) _ H fun _ _ ↦ Classical.propDecidable _) hmem)

/-- Nonnegativity of `SimpleGraph.spexFamily`. -/
theorem spexFamily_nonneg (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    0 ≤ spexFamily n ℱ := by
  classical
  rw [spexFamily_def]
  split_ifs with h
  · obtain ⟨G, hG⟩ := h
    exact (adjSpectralRadius_nonneg G).trans
      (Finset.le_sup' (fun H : SimpleGraph (Fin n) ↦ H.adjSpectralRadius) hG)
  · exact le_rfl

/-- Every `ℱ`-free graph on `Fin n` has `α`-spectral radius `≤ spexAlphaFamily n α ℱ`. -/
theorem convexAdjSpectralRadius_le_spexAlphaFamily {n : ℕ} {α : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : FamilyFree ℱ G) : G.convexAdjSpectralRadius α ≤ spexAlphaFamily n α ℱ := by
  classical
  have hmem : G ∈ Finset.univ.filter fun H : SimpleGraph (Fin n) ↦ FamilyFree ℱ H :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩
  rw [spexAlphaFamily_def, dite_eq_left_of_eq_true (eq_true ⟨G, hmem⟩)]
  exact (convexAdjSpectralRadius_congr_decidable _ _ _ _ α).trans_le
    (Finset.le_sup' (fun H : SimpleGraph (Fin n) ↦
      @convexAdjSpectralRadius (Fin n) _ _ H (fun _ _ ↦ Classical.propDecidable _) α) hmem)

/-- Nonnegativity of `SimpleGraph.spexAlphaFamily`. -/
theorem spexAlphaFamily_nonneg (n : ℕ) (α : ℝ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    0 ≤ spexAlphaFamily n α ℱ := by
  classical
  rw [spexAlphaFamily_def]
  split_ifs with h
  · obtain ⟨G, hG⟩ := h
    exact (convexAdjSpectralRadius_nonneg G α).trans
      (Finset.le_sup' (fun H : SimpleGraph (Fin n) ↦ H.convexAdjSpectralRadius α) hG)
  · exact le_rfl

/-- At `α = 0`, `spexAlphaFamily n 0 ℱ` equals `spexFamily n ℱ`. -/
@[simp]
theorem spexAlphaFamily_zero (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    spexAlphaFamily n 0 ℱ = spexFamily n ℱ := by
  classical
  rw [spexAlphaFamily_def, spexFamily_def]
  split_ifs with h
  · exact congrArg (Finset.sup' _ h) (funext fun G ↦ convexAdjSpectralRadius_zero G)
  · rfl

/-- At `α = 0`, `SPEXAlphaFamily n 0 ℱ` equals `SPEXFamily n ℱ`. -/
@[simp]
theorem SPEXAlphaFamily_zero (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    SPEXAlphaFamily n 0 ℱ = SPEXFamily n ℱ := by
  classical
  ext G
  simp only [SPEXAlphaFamily_def, SPEXFamily_def, Set.mem_ofPred_eq, convexAdjSpectralRadius_zero,
    spexAlphaFamily_zero]

/-- `sSup` characterization of `spexFamily n ℱ`. -/
theorem spexFamily_eq_sSup (n : ℕ) (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    spexFamily n ℱ = sSup { r : ℝ | ∃ G : SimpleGraph (Fin n),
      FamilyFree ℱ G ∧ (by classical exact G.adjSpectralRadius) = r } := by
  classical
  rw [spexFamily_def]
  split_ifs with hS
  · obtain ⟨G₀, hG₀, hmax⟩ := Finset.exists_mem_eq_sup' hS fun G ↦ G.adjSpectralRadius
    rw [hmax]
    refine (IsGreatest.csSup_eq ?_).symm
    refine ⟨⟨G₀, (Finset.mem_filter.mp hG₀).2, rfl⟩, ?_⟩
    rintro r ⟨G, hG, rfl⟩
    rw [← hmax]
    exact Finset.le_sup' (fun H : SimpleGraph (Fin n) ↦ H.adjSpectralRadius)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩)
  · have hT : { r : ℝ | ∃ G : SimpleGraph (Fin n),
        FamilyFree ℱ G ∧ G.adjSpectralRadius = r } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨G, hG, _⟩
      exact hS ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG⟩⟩
    rw [hT, Real.sSup_empty]

/-- Attainment in `EXFamily n ℱ` whenever an `ℱ`-free graph on `Fin n` exists. -/
theorem exists_mem_EXFamily {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n), G ∈ EXFamily n ℱ := by
  obtain ⟨G, hG, hmax⟩ := exists_max_edgeFinset_filter h
  exact ⟨G, hG, hmax.trans (exFamily_def n ℱ).symm⟩

/-- Attainment in `EXFamily n ℱ` whenever every member of `ℱ` has at least one edge. -/
theorem exists_mem_EXFamily_of_ne_bot {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (hℱ : ∀ F ∈ ℱ, F.2 ≠ ⊥) : ∃ G : SimpleGraph (Fin n), G ∈ EXFamily n ℱ :=
  exists_mem_EXFamily ⟨⊥, familyFree_bot hℱ⟩

/-- Attainment in `EXConnected n ℱ` whenever a connected `ℱ`-free graph on `Fin n` exists. -/
theorem exists_mem_EXConnected {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ G : SimpleGraph (Fin n), G.Connected ∧ FamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n), G ∈ EXConnected n ℱ := by
  obtain ⟨G, hG, hmax⟩ := exists_max_edgeFinset_filter h
  exact ⟨G, hG.1, hG.2, by rw [exConnected_def]; convert hmax⟩

/-- Attainment in `EXContains n H₀ ℱ` whenever an `ℱ`-free graph on `Fin n` containing `H₀`
exists. -/
theorem exists_mem_EXContains {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ G : SimpleGraph (Fin n), H₀ ⊑ G ∧ FamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n), G ∈ EXContains n H₀ ℱ := by
  obtain ⟨G, hG, hmax⟩ := exists_max_edgeFinset_filter h
  exact ⟨G, hG.1, hG.2, by rw [exContains_def]; convert hmax⟩

/-- Attainment in `EXConnectedContains n H₀ ℱ` whenever a connected `ℱ`-free graph on `Fin n`
containing `H₀` exists. -/
theorem exists_mem_EXConnectedContains {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ G : SimpleGraph (Fin n), G.Connected ∧ H₀ ⊑ G ∧ FamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n), G ∈ EXConnectedContains n H₀ ℱ := by
  obtain ⟨G, hG, hmax⟩ := exists_max_edgeFinset_filter h
  exact ⟨G, hG.1, hG.2.1, hG.2.2, by rw [exConnectedContains_def]; convert hmax⟩

/-- Attainment in `SPEXFamily n ℱ` whenever an `ℱ`-free graph on `Fin n` exists. -/
theorem exists_mem_SPEXFamily {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n), G ∈ SPEXFamily n ℱ := by
  classical
  obtain ⟨G, hG, hmax⟩ := exists_max_real_filter
    (fun H : SimpleGraph (Fin n) ↦ H.adjSpectralRadius) h
  exact ⟨G, hG, hmax.trans (spexFamily_def n ℱ).symm⟩

/-- Attainment in `SPEXAlphaFamily n α ℱ` whenever an `ℱ`-free graph on `Fin n` exists. -/
theorem exists_mem_SPEXAlphaFamily {n : ℕ} {α : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ G : SimpleGraph (Fin n), FamilyFree ℱ G) :
    ∃ G : SimpleGraph (Fin n), G ∈ SPEXAlphaFamily n α ℱ := by
  classical
  obtain ⟨G, hG, hmax⟩ :=
    exists_max_real_filter (fun H : SimpleGraph (Fin n) ↦ H.convexAdjSpectralRadius α) h
  exact ⟨G, hG, hmax.trans (spexAlphaFamily_def n α ℱ).symm⟩

/-- Isomorphism invariance of `SimpleGraph.EXFamily`. -/
theorem mem_EXFamily_of_iso {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G H : SimpleGraph (Fin n)} (hG : G ∈ EXFamily n ℱ) (e : G ≃g H) : H ∈ EXFamily n ℱ := by
  classical
  rw [mem_EXFamily_iff] at hG ⊢
  exact ⟨(e.familyFree_iff).mp hG.1, e.card_edgeFinset_eq.symm.trans hG.2⟩

/-- Isomorphism invariance of `SimpleGraph.EXConnected`. -/
theorem mem_EXConnected_of_iso {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G H : SimpleGraph (Fin n)} (hG : G ∈ EXConnected n ℱ) (e : G ≃g H) :
    H ∈ EXConnected n ℱ := by
  classical
  rw [mem_EXConnected_iff] at hG ⊢
  exact ⟨(e.connected_iff).mp hG.1, (e.familyFree_iff).mp hG.2.1,
    e.card_edgeFinset_eq.symm.trans hG.2.2⟩

/-- Isomorphism invariance of `SimpleGraph.EXContains`. -/
theorem mem_EXContains_of_iso {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G H : SimpleGraph (Fin n)}
    (hG : G ∈ EXContains n H₀ ℱ) (e : G ≃g H) : H ∈ EXContains n H₀ ℱ := by
  classical
  rw [mem_EXContains_iff] at hG ⊢
  exact ⟨(isContained_congr_right e).mp hG.1, (e.familyFree_iff).mp hG.2.1,
    e.card_edgeFinset_eq.symm.trans hG.2.2⟩

/-- Isomorphism invariance of `SimpleGraph.EXConnectedContains`. -/
theorem mem_EXConnectedContains_of_iso {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G H : SimpleGraph (Fin n)}
    (hG : G ∈ EXConnectedContains n H₀ ℱ) (e : G ≃g H) : H ∈ EXConnectedContains n H₀ ℱ := by
  classical
  rw [mem_EXConnectedContains_iff] at hG ⊢
  exact ⟨(e.connected_iff).mp hG.1, (isContained_congr_right e).mp hG.2.1,
    (e.familyFree_iff).mp hG.2.2.1, e.card_edgeFinset_eq.symm.trans hG.2.2.2⟩

/-- Isomorphism invariance of `SimpleGraph.SPEXFamily`. -/
theorem mem_SPEXFamily_of_iso {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G H : SimpleGraph (Fin n)} (hG : G ∈ SPEXFamily n ℱ) (e : G ≃g H) : H ∈ SPEXFamily n ℱ := by
  classical
  rw [mem_SPEXFamily_iff] at hG ⊢
  exact ⟨(e.familyFree_iff).mp hG.1, e.adjSpectralRadius_eq.symm.trans hG.2⟩

/-- Isomorphism invariance of `SimpleGraph.SPEXAlphaFamily`. -/
theorem mem_SPEXAlphaFamily_of_iso {n : ℕ} {α : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G H : SimpleGraph (Fin n)}
    (hG : G ∈ SPEXAlphaFamily n α ℱ) (e : G ≃g H) : H ∈ SPEXAlphaFamily n α ℱ := by
  classical
  rw [mem_SPEXAlphaFamily_iff] at hG ⊢
  exact ⟨(e.familyFree_iff).mp hG.1, (e.convexAdjSpectralRadius_eq α).symm.trans hG.2⟩

/-- On a singleton `{⟨m, H⟩}`, `exFamily n {⟨m, H⟩}` equals Mathlib's `extremalNumber n H`. -/
@[simp]
theorem exFamily_singleton {n m : ℕ} (H : SimpleGraph (Fin m)) :
    exFamily n {⟨m, H⟩} = extremalNumber n H := by
  classical
  refine le_antisymm ?_ ?_
  · rw [exFamily_le_iff]; intro G _ hG
    simpa using card_edgeFinset_le_extremalNumber (familyFree_singleton.mp hG)
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]; intro G _ hG
    simpa using card_edgeFinset_le_exFamily (familyFree_singleton.mpr hG)

/-- On `{toFinGraphSigma H}`, `exFamily n {toFinGraphSigma H}` equals `extremalNumber n H`. -/
@[simp]
theorem exFamily_singleton_toFinGraphSigma {n : ℕ} {W : Type*} [Fintype W] (H : SimpleGraph W) :
    exFamily n {toFinGraphSigma H} = extremalNumber n H := by
  rw [toFinGraphSigma_def, exFamily_singleton]
  exact extremalNumber_congr_right (toFinGraphSigmaIso H)

/-- Equivalence between `G.IsExtremal (FamilyFree ℱ)` and `G ∈ EXFamily n ℱ`. -/
theorem isExtremal_familyFree_iff {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    G.IsExtremal (FamilyFree ℱ) ↔ G ∈ EXFamily n ℱ := by
  rw [IsExtremal, mem_EXFamily_iff, and_congr_right_iff]
  exact fun hG ↦ ⟨fun hmax ↦ le_antisymm (card_edgeFinset_le_exFamily hG)
    (exFamily_le_iff.mpr hmax), fun heq H _ hH ↦ heq ▸ card_edgeFinset_le_exFamily hH⟩

end ExtremalDefsAndAPI

/-! ### 3. Linear Growth Bridge, Spectral Saturation, and Containment Bridges -/

section StructuralBridges

private lemma card_edgeFinset_connectedComponent_le {n : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)} (hG : FamilyFree ℱ G)
    (c : G.ConnectedComponent) [Fintype c] [Fintype c.toSimpleGraph.edgeSet] :
    c.toSimpleGraph.edgeFinset.card ≤ exConnected (Fintype.card c) ℱ := by
  classical
  let hiso := Iso.map (Fintype.equivFin c) c.toSimpleGraph
  rw [hiso.card_edgeFinset_eq]
  exact card_edgeFinset_le_exConnected ((hiso.connected_iff).mp c.connected_toSimpleGraph)
    ((hiso.familyFree_iff).mp (hG.induce c.supp))

private lemma card_edgeFinset_eq_sum_connectedComponent {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [f : Fintype G.ConnectedComponent] :
    G.edgeFinset.card =
      ∑ c : G.ConnectedComponent, (by classical exact c.toSimpleGraph.edgeFinset.card) := by
  classical
  rw [← Set.ncard_coe_finset G.edgeFinset, coe_edgeFinset,
    ← @sum_connectedComponent_ncard_edgeSet (Fin n) G _ f]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Set.ncard_coe_finset c.toSimpleGraph.edgeFinset, coe_edgeFinset]

private lemma sum_card_connectedComponent_eq {n : ℕ} (G : SimpleGraph (Fin n))
    [f : Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, (by classical exact Fintype.card c) = n := by
  classical
  have h := @sum_connectedComponent_ncard_supp (Fin n) G _ f
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card]

private lemma card_edgeFinset_component_le_max {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (C N : ℕ) (hN : Fintype.card V < N) :
    G.edgeFinset.card ≤ max C N * Fintype.card V := by
  have hle_choose : G.edgeFinset.card ≤ (Fintype.card V).choose 2 :=
    card_edgeFinset_le_card_choose_two
  have hchoose_le : (Fintype.card V).choose 2 ≤ Fintype.card V * Fintype.card V := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact hle_choose.trans (hchoose_le.trans
    ((Nat.mul_le_mul_left _ (hN.le.trans (le_max_right C N))).trans_eq (Nat.mul_comm _ _)))

private lemma card_edgeFinset_real_le_sum_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {B : ℝ}
    (hc : ∀ c : G.ConnectedComponent,
      (by classical exact (c.toSimpleGraph.edgeFinset.card : ℝ)) ≤
        B * (by classical exact (Fintype.card c : ℝ))) :
    (G.edgeFinset.card : ℝ) ≤ B * (n : ℝ) := by
  classical
  calc
    (G.edgeFinset.card : ℝ)
        = ∑ c : G.ConnectedComponent, (c.toSimpleGraph.edgeFinset.card : ℝ) := by
          exact_mod_cast card_edgeFinset_eq_sum_connectedComponent G
    _ ≤ ∑ c : G.ConnectedComponent, B * (Fintype.card c : ℝ) := Finset.sum_le_sum fun c _ ↦ hc c
    _ = B * (n : ℝ) := by
          rw [← Finset.mul_sum]; congr 1; exact_mod_cast sum_card_connectedComponent_eq G

/-- **Connected-to-general linear growth bridge (uniform `ℕ` form)**: if
`exConnected m ℱ ≤ C * m` for all `m : ℕ`, then `exFamily n ℱ ≤ C * n` for all `n : ℕ`. -/
theorem exFamily_le_mul_of_forall_exConnected_le {C : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (h : ∀ m : ℕ, exConnected m ℱ ≤ C * m) (n : ℕ) :
    exFamily n ℱ ≤ C * n := by
  classical
  rw [exFamily_le_iff]
  intro G _ hG
  calc
    G.edgeFinset.card = ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card :=
          card_edgeFinset_eq_sum_connectedComponent G
    _ ≤ ∑ c : G.ConnectedComponent, C * Fintype.card c :=
          Finset.sum_le_sum fun c _ ↦ (card_edgeFinset_connectedComponent_le hG c).trans (h _)
    _ = C * n := by rw [← Finset.mul_sum, sum_card_connectedComponent_eq G]

/-- **Connected-to-general linear growth bridge (asymptotic `ℕ` form)**: if there exist `C N : ℕ`
with `exConnected m ℱ ≤ C * m` for all `m ≥ N`, then `∃ C' : ℕ, ∀ n : ℕ, exFamily n ℱ ≤ C' * n`. -/
theorem exists_forall_exFamily_le_mul_of_exists_exConnected_le
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ C N : ℕ, ∀ m : ℕ, N ≤ m → exConnected m ℱ ≤ C * m) :
    ∃ C' : ℕ, ∀ n : ℕ, exFamily n ℱ ≤ C' * n := by
  classical
  obtain ⟨C, N, hCN⟩ := h
  refine ⟨max C N, fun n ↦ exFamily_le_iff.mpr fun G _ hG ↦ ?_⟩
  calc
    G.edgeFinset.card = ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeFinset.card :=
          card_edgeFinset_eq_sum_connectedComponent G
    _ ≤ ∑ c : G.ConnectedComponent, max C N * Fintype.card c := Finset.sum_le_sum fun c _ ↦ by
          by_cases hN : N ≤ Fintype.card c
          · exact (card_edgeFinset_connectedComponent_le hG c).trans
              ((hCN _ hN).trans (Nat.mul_le_mul_right _ (le_max_left C N)))
          · exact card_edgeFinset_component_le_max _ C N (Nat.lt_of_not_ge hN)
    _ = max C N * n := by rw [← Finset.mul_sum, sum_card_connectedComponent_eq G]

private lemma exFamily_real_le_of_component_bound {n : ℕ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ (G : SimpleGraph (Fin n)), FamilyFree ℱ G → ∀ c : G.ConnectedComponent,
      (by classical exact (c.toSimpleGraph.edgeFinset.card : ℝ)) ≤
        B * (by classical exact (Fintype.card c : ℝ))) :
    (exFamily n ℱ : ℝ) ≤ B * (n : ℝ) := by
  classical
  rcases eq_or_ne (exFamily n ℱ) 0 with h0 | hne
  · rw [h0, Nat.cast_zero]; exact mul_nonneg hB (Nat.cast_nonneg n)
  · obtain ⟨G, _, hG, _⟩ := lt_exFamily_iff.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨G', hG'⟩ := exists_mem_EXFamily ⟨G, hG⟩
    rw [mem_EXFamily_iff] at hG'; rw [← hG'.2]
    exact card_edgeFinset_real_le_sum_bound G' (hc G' hG'.1)

/-- **Connected-to-general linear growth bridge (uniform `ℝ` form)**: if
`(exConnected m ℱ : ℝ) ≤ C * m` for all `m : ℕ`, then `(exFamily n ℱ : ℝ) ≤ C * n` for all
`n : ℕ`. -/
theorem exFamily_real_le_mul_of_forall_exConnected_le {C : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∀ m : ℕ, (exConnected m ℱ : ℝ) ≤ C * (m : ℝ)) (n : ℕ) :
    (exFamily n ℱ : ℝ) ≤ C * (n : ℝ) := by
  classical
  exact exFamily_real_le_of_component_bound
    (by have h1 := h 1; simp only [Nat.cast_one, mul_one] at h1; exact (Nat.cast_nonneg _).trans h1)
    fun _ hG c ↦ (Nat.cast_le.mpr (card_edgeFinset_connectedComponent_le hG c)).trans (h _)

/-- **Connected-to-general linear growth bridge (asymptotic `ℝ` form)**: if there exist `C : ℝ`
and `N : ℕ` with `(exConnected m ℱ : ℝ) ≤ C * m` for all `m ≥ N`, then there exists `C' ≥ 0`
with `(exFamily n ℱ : ℝ) ≤ C' * n` for all `n : ℕ`. -/
theorem exists_real_forall_exFamily_le_mul_of_exists_exConnected_le
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    (h : ∃ (C : ℝ) (N : ℕ), ∀ m : ℕ, N ≤ m → (exConnected m ℱ : ℝ) ≤ C * (m : ℝ)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ n : ℕ, (exFamily n ℱ : ℝ) ≤ C' * (n : ℝ) := by
  classical
  obtain ⟨C, N, hCN⟩ := h
  have hC' : 0 ≤ max C (N : ℝ) := le_trans (Nat.cast_nonneg N) (le_max_right C (N : ℝ))
  refine ⟨max C (N : ℝ), hC', fun n ↦ exFamily_real_le_of_component_bound hC' fun _ hG c ↦ ?_⟩
  by_cases hN : N ≤ Fintype.card c
  · exact (Nat.cast_le.mpr (card_edgeFinset_connectedComponent_le hG c)).trans
      ((hCN _ hN).trans (mul_le_mul_of_nonneg_right (le_max_left C (N : ℝ)) (Nat.cast_nonneg _)))
  · have hnat := card_edgeFinset_component_le_max c.toSimpleGraph 0 N (Nat.lt_of_not_ge hN)
    rw [Nat.zero_max] at hnat
    exact ((Nat.cast_le.mpr hnat).trans_eq (Nat.cast_mul _ _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right C (N : ℝ)) (Nat.cast_nonneg _))

/-- Real linear edge bound for arbitrary finite `ℱ`-free simple graphs from a real linear bound
on `exFamily`. -/
theorem card_edgeFinset_real_le_mul_of_exFamily_le {V : Type*} [Fintype V]
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {C : ℝ}
    (hex : (exFamily (Fintype.card V) ℱ : ℝ) ≤ C * (Fintype.card V : ℝ))
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : FamilyFree ℱ G) :
    (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) :=
  (Nat.cast_le.mpr (card_edgeFinset_le_exFamily_of_fintype hG)).trans hex

/-- **Saturation of connected spectral extremals**: every connected `G ∈ SPEXFamily n ℱ` is
`ℱ`-saturated. -/
theorem IsFamilySaturated.of_mem_SPEXFamily {n : ℕ} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {G : SimpleGraph (Fin n)} (hG : G ∈ SPEXFamily n ℱ) (hconn : G.Connected) :
    IsFamilySaturated ℱ G := by
  classical
  rw [mem_SPEXFamily_iff] at hG
  refine ⟨hG.1, fun u v huv hadj hfree ↦ ?_⟩
  have hlt := hconn.adjSpectralRadius_lt_of_lt_left (G.lt_sup_edge u v huv hadj)
  have hle := adjSpectralRadius_le_spexFamily hfree
  linarith [hG.2]

/-- **Saturation of connected `α`-spectral extremals (`0 ≤ α < 1`)**: every connected
`G ∈ SPEXAlphaFamily n α ℱ` with `0 ≤ α` and `α < 1` is `ℱ`-saturated. -/
theorem IsFamilySaturated.of_mem_SPEXAlphaFamily {n : ℕ} {α : ℝ}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)}
    (hG : G ∈ SPEXAlphaFamily n α ℱ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hconn : G.Connected) :
    IsFamilySaturated ℱ G := by
  classical
  rw [mem_SPEXAlphaFamily_iff] at hG
  refine ⟨hG.1, fun u v huv hadj hfree ↦ ?_⟩
  have hlt := (hconn.mono le_sup_left).convexAdjSpectralRadius_lt_of_lt_right
    (G.lt_sup_edge u v huv hadj) hα0 hα1
  have hle := convexAdjSpectralRadius_le_spexAlphaFamily (α := α) hfree
  linarith [hG.2]

/-- If `H ∈ EXFamily n ℱ` and `H₀ ⊑ H`, then `exContains n H₀ ℱ = exFamily n ℱ`. -/
theorem exContains_eq_exFamily_of_mem_EXFamily {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph (Fin n)}
    (hH : H ∈ EXFamily n ℱ) (hsub : H₀ ⊑ H) : exContains n H₀ ℱ = exFamily n ℱ := by
  classical
  rw [mem_EXFamily_iff] at hH
  exact le_antisymm (exContains_le_exFamily n H₀ ℱ) (hH.2 ▸ card_edgeFinset_le_exContains hsub hH.1)

/-- If `H ∈ EXFamily n ℱ` and `H₀ ⊑ H`, then `H ∈ EXContains n H₀ ℱ`. -/
theorem mem_EXContains_of_mem_EXFamily {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph (Fin n)}
    (hH : H ∈ EXFamily n ℱ) (hsub : H₀ ⊑ H) : H ∈ EXContains n H₀ ℱ := by
  classical
  have heq := exContains_eq_exFamily_of_mem_EXFamily hH hsub
  rw [mem_EXFamily_iff] at hH; exact mem_EXContains_iff.mpr ⟨hsub, hH.1, hH.2.trans heq.symm⟩

/-- If some `H ∈ EXFamily n ℱ` contains `H₀`, then `EXContains n H₀ ℱ ⊆ EXFamily n ℱ`. -/
theorem EXContains_subset_EXFamily {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph (Fin n)}
    (hH : H ∈ EXFamily n ℱ) (hsub : H₀ ⊑ H) : EXContains n H₀ ℱ ⊆ EXFamily n ℱ := by
  classical
  have heq := exContains_eq_exFamily_of_mem_EXFamily hH hsub
  intro G hG; rw [mem_EXContains_iff] at hG; exact mem_EXFamily_iff.mpr ⟨hG.2.1, hG.2.2.trans heq⟩

/-- If `H ∈ EXConnected n ℱ` and `H₀ ⊑ H`, then `exConnectedContains n H₀ ℱ = exConnected n ℱ`. -/
theorem exConnectedContains_eq_exConnected_of_mem_EXConnected {n : ℕ} {W : Type*}
    {H₀ : SimpleGraph W} {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph (Fin n)}
    (hH : H ∈ EXConnected n ℱ) (hsub : H₀ ⊑ H) :
    exConnectedContains n H₀ ℱ = exConnected n ℱ := by
  classical
  rw [mem_EXConnected_iff] at hH
  exact le_antisymm (exConnectedContains_le_exConnected n H₀ ℱ)
    (hH.2.2 ▸ card_edgeFinset_le_exConnectedContains hH.1 hsub hH.2.1)

/-- If `H ∈ EXConnected n ℱ` and `H₀ ⊑ H`, then `H ∈ EXConnectedContains n H₀ ℱ`. -/
theorem mem_EXConnectedContains_of_mem_EXConnected {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph (Fin n)}
    (hH : H ∈ EXConnected n ℱ) (hsub : H₀ ⊑ H) : H ∈ EXConnectedContains n H₀ ℱ := by
  classical
  have heq := exConnectedContains_eq_exConnected_of_mem_EXConnected hH hsub
  rw [mem_EXConnected_iff] at hH
  exact mem_EXConnectedContains_iff.mpr ⟨hH.1, hsub, hH.2.1, hH.2.2.trans heq.symm⟩

/-- If some `H ∈ EXConnected n ℱ` contains `H₀`, then
`EXConnectedContains n H₀ ℱ ⊆ EXConnected n ℱ`. -/
theorem EXConnectedContains_subset_EXConnected {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph (Fin n)}
    (hH : H ∈ EXConnected n ℱ) (hsub : H₀ ⊑ H) :
    EXConnectedContains n H₀ ℱ ⊆ EXConnected n ℱ := by
  classical
  have heq := exConnectedContains_eq_exConnected_of_mem_EXConnected hH hsub
  intro G hG; rw [mem_EXConnectedContains_iff] at hG
  exact mem_EXConnected_iff.mpr ⟨hG.1, hG.2.2.1, hG.2.2.2.trans heq⟩

/-- If `H ∈ EXConnected n ℱ` and `H₀ ⊑ H`, then `exConnected n ℱ ≤ exContains n H₀ ℱ`. -/
theorem exConnected_le_exContains_of_mem_EXConnected {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph (Fin n)}
    (hH : H ∈ EXConnected n ℱ) (hsub : H₀ ⊑ H) : exConnected n ℱ ≤ exContains n H₀ ℱ := by
  classical
  rw [mem_EXConnected_iff] at hH; exact hH.2.2 ▸ card_edgeFinset_le_exContains hsub hH.2.1

/-- If `H ∈ EXConnected n ℱ` with `H₀ ⊑ H` and `G₀ ∈ EXContains n H₀ ℱ` is connected, then
`exContains n H₀ ℱ = exConnected n ℱ`. -/
theorem exContains_eq_exConnected_of_exists_connected {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H G₀ : SimpleGraph (Fin n)}
    (hH : H ∈ EXConnected n ℱ) (hsub : H₀ ⊑ H) (hG₀ : G₀ ∈ EXContains n H₀ ℱ)
    (hconn : G₀.Connected) : exContains n H₀ ℱ = exConnected n ℱ := by
  classical
  have hle₁ := exConnected_le_exContains_of_mem_EXConnected hH hsub
  rw [mem_EXContains_iff] at hG₀
  exact le_antisymm (hG₀.2.2 ▸ card_edgeFinset_le_exConnected hconn hG₀.2.1) hle₁

/-- If `exFamily n ℱ = exConnected n ℱ` and `H ∈ EXConnected n ℱ` with `H₀ ⊑ H`, then
`exContains n H₀ ℱ = exConnected n ℱ`. -/
theorem exContains_eq_exConnected_of_exFamily_eq {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph (Fin n)}
    (heq : exFamily n ℱ = exConnected n ℱ) (hH : H ∈ EXConnected n ℱ) (hsub : H₀ ⊑ H) :
    exContains n H₀ ℱ = exConnected n ℱ :=
  le_antisymm ((exContains_le_exFamily n H₀ ℱ).trans_eq heq)
    (exConnected_le_exContains_of_mem_EXConnected hH hsub)

/-- If `H ∈ EXConnected n ℱ`, `H₀ ⊑ H`, and `exContains n H₀ ℱ ≤ exConnected n ℱ`, then
`H ∈ EXContains n H₀ ℱ`. -/
theorem mem_EXContains_of_mem_EXConnected_of_le {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {H : SimpleGraph (Fin n)}
    (hH : H ∈ EXConnected n ℱ) (hsub : H₀ ⊑ H) (hle : exContains n H₀ ℱ ≤ exConnected n ℱ) :
    H ∈ EXContains n H₀ ℱ := by
  classical
  have heq := le_antisymm hle (exConnected_le_exContains_of_mem_EXConnected hH hsub)
  rw [mem_EXConnected_iff] at hH; exact mem_EXContains_iff.mpr ⟨hsub, hH.2.1, hH.2.2.trans heq.symm⟩

/-- If `G ∈ EXContains n H₀ ℱ` is connected and `exConnected n ℱ ≤ exContains n H₀ ℱ`, then
`G ∈ EXConnected n ℱ`. -/
theorem mem_EXConnected_of_mem_EXContains_of_le {n : ℕ} {W : Type*} {H₀ : SimpleGraph W}
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {G : SimpleGraph (Fin n)}
    (hG : G ∈ EXContains n H₀ ℱ) (hconn : G.Connected)
    (hle : exConnected n ℱ ≤ exContains n H₀ ℱ) : G ∈ EXConnected n ℱ := by
  classical
  rw [mem_EXContains_iff] at hG
  have hle₂ : exContains n H₀ ℱ ≤ exConnected n ℱ :=
    hG.2.2 ▸ card_edgeFinset_le_exConnected hconn hG.2.1
  exact mem_EXConnected_iff.mpr ⟨hconn, hG.2.1, hG.2.2.trans (le_antisymm hle₂ hle)⟩

end StructuralBridges

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness Barriers -/

section Witnesses

private lemma eq_bot_of_free_top_fin_two {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : (⊤ : SimpleGraph (Fin 2)).Free G) : G = ⊥ := by
  ext u v; refine ⟨fun huv ↦ ?_, False.elim⟩
  have hne : u ≠ v := G.ne_of_adj huv
  exact hG ⟨⟨⟨![u, v], fun {a b} hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [huv.symm]⟩,
    fun {a b} hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩⟩

private lemma familyFree_k2_iff_eq_bot {n : ℕ} (G : SimpleGraph (Fin n)) :
    FamilyFree {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} G ↔ G = ⊥ := by
  rw [familyFree_singleton]
  refine ⟨eq_bot_of_free_top_fin_two, fun h ↦ h ▸ free_bot fun hbot ↦ ?_⟩
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  rw [hbot] at hadj; exact hadj

/-- `K₂`-free `Fin 3` witness: `exFamily 3 {⟨2, ⊤⟩} = 0`. -/
theorem exFamily_fin_three_k2 : exFamily 3 {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} = 0 := by
  refine le_antisymm (exFamily_le_iff.mpr fun G _ hG ↦ ?_) (Nat.zero_le _)
  rw [familyFree_k2_iff_eq_bot] at hG; subst hG; simp

/-- `K₂`-free `Fin 3` witness: `EXFamily 3 {⟨2, ⊤⟩} = {⊥}`. -/
theorem EXFamily_fin_three_k2 :
    EXFamily 3 {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} = {(⊥ : SimpleGraph (Fin 3))} := by
  classical
  ext G; rw [mem_EXFamily_iff, familyFree_k2_iff_eq_bot, exFamily_fin_three_k2,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- `K₂`-free `Fin 3` witness: `exConnected 3 {⟨2, ⊤⟩} = 0`. -/
theorem exConnected_fin_three_k2 : exConnected 3 {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} = 0 :=
  Nat.eq_zero_of_le_zero ((exConnected_le_exFamily 3 _).trans_eq exFamily_fin_three_k2)

/-- `K₂`-free `Fin 3` witness: `EXConnected 3 {⟨2, ⊤⟩} = ∅`. -/
theorem EXConnected_fin_three_k2 : EXConnected 3 {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} = ∅ := by
  classical
  ext G; simp only [Set.mem_empty_iff_false, iff_false]; intro hG
  rw [mem_EXConnected_iff, familyFree_k2_iff_eq_bot] at hG
  rcases hG with ⟨hconn, rfl, -⟩; obtain ⟨w⟩ := hconn 0 1
  cases w with | cons h _ => exact h

/-- `K₂`-free `Fin 3` witness: `spexAlphaFamily 3 α {⟨2, ⊤⟩} = 0` for all `α : ℝ`. -/
theorem spexAlphaFamily_fin_three_k2 (α : ℝ) :
    spexAlphaFamily 3 α {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} = 0 := by
  classical
  refine le_antisymm ?_ (spexAlphaFamily_nonneg 3 α _)
  rw [spexAlphaFamily_def]; split_ifs with h
  · refine Finset.sup'_le h _ fun G hG ↦ ?_
    have hbot := (familyFree_k2_iff_eq_bot G).mp (Finset.mem_filter.mp hG).2
    subst hbot
    exact ((convexAdjSpectralRadius_congr_decidable _ _ _ _ α).trans
      (convexAdjSpectralRadius_bot α)).le
  · exact le_rfl

/-- `K₂`-free `Fin 3` witness: `SPEXAlphaFamily 3 α {⟨2, ⊤⟩} = {⊥}` for all `α : ℝ`. -/
theorem SPEXAlphaFamily_fin_three_k2 (α : ℝ) :
    SPEXAlphaFamily 3 α {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} = {(⊥ : SimpleGraph (Fin 3))} := by
  classical
  ext G; rw [mem_SPEXAlphaFamily_iff, familyFree_k2_iff_eq_bot, spexAlphaFamily_fin_three_k2,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by
    subst h
    exact (convexAdjSpectralRadius_congr_decidable _ _ _ _ α).trans
      (convexAdjSpectralRadius_bot α)⟩⟩

/-- `K₂`-free `Fin 3` witness: `spexFamily 3 {⟨2, ⊤⟩} = 0`. -/
theorem spexFamily_fin_three_k2 : spexFamily 3 {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} = 0 := by
  simpa using spexAlphaFamily_fin_three_k2 0

/-- `K₂`-free `Fin 3` witness: `SPEXFamily 3 {⟨2, ⊤⟩} = {⊥}`. -/
theorem SPEXFamily_fin_three_k2 :
    SPEXFamily 3 {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} = {(⊥ : SimpleGraph (Fin 3))} := by
  simpa using SPEXAlphaFamily_fin_three_k2 0

/-- `⊥ : SimpleGraph (Fin 3)` is `{⟨2, ⊤⟩}`-saturated. -/
theorem isFamilySaturated_bot_fin_three_k2 :
    IsFamilySaturated {⟨2, (⊤ : SimpleGraph (Fin 2))⟩} (⊥ : SimpleGraph (Fin 3)) := by
  refine ⟨(familyFree_k2_iff_eq_bot _).mpr rfl, fun u v huv _ hfree ↦ ?_⟩
  rw [familyFree_k2_iff_eq_bot] at hfree
  have hadj : ((⊥ : SimpleGraph (Fin 3)) ⊔ SimpleGraph.edge u v).Adj u v := by
    simp [edge_adj, huv]
  rw [hfree] at hadj; exact hadj

private lemma familyFree_k3_iff {V : Type*} (G : SimpleGraph V) :
    FamilyFree {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} G ↔ G.CliqueFree 3 := by
  have h := @cliqueFree_card_iff_free_top V G (Fin 3) _
  rw [Fintype.card_fin] at h
  exact familyFree_singleton.trans h.symm

private lemma k2_isContained_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (huv : G.Adj u v) : (⊤ : SimpleGraph (Fin 2)) ⊑ G :=
  ⟨⟨⟨![u, v], fun {a b} hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [huv.symm]⟩,
    fun {a b} hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [huv.ne, huv.ne.symm]⟩⟩

private lemma turanGraph_two_connected {m : ℕ} (hm : 2 ≤ m) : (turanGraph m 2).Connected := by
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have h01 : (turanGraph m 2).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    simp [turanGraph_adj]
  have hreach0 : ∀ w : Fin m, (turanGraph m 2).Reachable ⟨0, by omega⟩ w := fun w ↦ by
    by_cases hw : w.val % 2 = 0
    · exact h01.reachable.trans (Adj.reachable (by simp [turanGraph_adj, hw]))
    · exact Adj.reachable (by simp [turanGraph_adj, Ne.symm hw])
  exact (hreach0 u).symm.trans (hreach0 v)

private lemma turanGraph_four_two_regular : (turanGraph 4 2).IsRegularOfDegree 2 := by
  intro v; fin_cases v <;> decide

private lemma cycleGraph_cliqueFree_three {k : ℕ}
    (h2 : -(1 + 1 : Fin (k + 4)) ≠ 1 ∧ (1 + 1 : Fin (k + 4)) ≠ 1) :
    (cycleGraph (k + 4)).CliqueFree 3 := by
  intro t ht; rw [isNClique_iff] at ht
  rcases Finset.card_eq_three.mp ht.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hb : b ∈ (cycleGraph (k + 4)).neighborFinset a :=
    (mem_neighborFinset _ _ _).mpr (ht.1 (by simp) (by simp) hab)
  have hc : c ∈ (cycleGraph (k + 4)).neighborFinset a :=
    (mem_neighborFinset _ _ _).mpr (ht.1 (by simp) (by simp) hac)
  rw [cycleGraph_neighborFinset] at hb hc
  have hadj_bc : (cycleGraph (k + 4)).Adj b c := ht.1 (by simp) (by simp) hbc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact hbc rfl
  · rw [cycleGraph_adj] at hadj_bc
    rcases hadj_bc with h | h
    · rw [show (a - 1) - (a + 1) = -(1 + 1 : Fin (k + 4)) by abel] at h; exact h2.1 h
    · rw [show (a + 1) - (a - 1) = (1 + 1 : Fin (k + 4)) by abel] at h; exact h2.2 h
  · rw [cycleGraph_adj] at hadj_bc
    rcases hadj_bc with h | h
    · rw [show (a + 1) - (a - 1) = (1 + 1 : Fin (k + 4)) by abel] at h; exact h2.2 h
    · rw [show (a - 1) - (a + 1) = -(1 + 1 : Fin (k + 4)) by abel] at h; exact h2.1 h
  · exact hbc rfl

/-- `K₃`-free `Fin 4` witness: `exFamily 4 {⟨3, ⊤⟩} = 4`. -/
theorem exFamily_fin_four_k3 : exFamily 4 {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} = 4 := by
  rw [exFamily_singleton, extremalNumber_top (α := Fin 3), Fintype.card_fin]
  change turanNumber 4 2 = 4; rw [turanNumber_two]; norm_num

/-- `K₃`-free `Fin 4` witness: `exConnected 4 {⟨3, ⊤⟩} = 4`. -/
theorem exConnected_fin_four_k3 : exConnected 4 {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} = 4 := by
  refine le_antisymm ((exConnected_le_exFamily 4 _).trans_eq exFamily_fin_four_k3) ?_
  have hfree := (familyFree_k3_iff (turanGraph 4 2)).mpr (turanGraph_cliqueFree (by decide))
  exact (by decide : (turanGraph 4 2).edgeFinset.card = 4) ▸
    card_edgeFinset_le_exConnected (turanGraph_two_connected (by decide)) hfree

/-- `K₃`-free `Fin 4` spectral witness via Nosal's theorem: `spexFamily 4 {⟨3, ⊤⟩} = 2`. -/
theorem spexFamily_fin_four_k3 : spexFamily 4 {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} = 2 := by
  classical
  have hfree := (familyFree_k3_iff (turanGraph 4 2)).mpr (turanGraph_cliqueFree (by decide))
  have hρ : (turanGraph 4 2).adjSpectralRadius = 2 := by
    rw [← convexAdjSpectralRadius_zero,
      turanGraph_four_two_regular.convexAdjSpectralRadius_eq le_rfl zero_le_one]
    norm_num
  refine le_antisymm ?_ (hρ ▸ adjSpectralRadius_le_spexFamily hfree)
  rw [spexFamily_def]; split_ifs with h
  · refine Finset.sup'_le h _ fun G hG ↦ ?_
    have hGfree := (Finset.mem_filter.mp hG).2
    have hcf : G.CliqueFree 3 := (familyFree_k3_iff G).mp hGfree
    have hcard : (G.edgeFinset.card : ℝ) ≤ 4 := by
      exact_mod_cast (card_edgeFinset_le_exFamily hGfree).trans_eq exFamily_fin_four_k3
    have hsq : G.adjSpectralRadius ^ 2 ≤ (2 : ℝ) ^ 2 :=
      hcf.adjSpectralRadius_sq_le_card_edgeFinset.trans (by linarith)
    nlinarith [adjSpectralRadius_nonneg G]
  · norm_num

/-- Concrete `[Nontrivial]` `Fin 4` witness: `turanGraph 4 2` belongs to `EXFamily`, `EXConnected`,
`EXContains 4 (⊤ : SimpleGraph (Fin 2))`, `SPEXFamily`, and `SPEXAlphaFamily 4 0` for
`{⟨3, (⊤ : SimpleGraph (Fin 3))⟩}`. -/
theorem turanGraph_four_two_mem_extremal_k3 :
    turanGraph 4 2 ∈ EXFamily 4 {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} ∧
      turanGraph 4 2 ∈ EXConnected 4 {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} ∧
      turanGraph 4 2 ∈ EXContains 4 (⊤ : SimpleGraph (Fin 2)) {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} ∧
      turanGraph 4 2 ∈ SPEXFamily 4 {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} ∧
      turanGraph 4 2 ∈ SPEXAlphaFamily 4 0 {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} := by
  have hfree := (familyFree_k3_iff (turanGraph 4 2)).mpr (turanGraph_cliqueFree (by decide))
  have hcard : (turanGraph 4 2).edgeFinset.card = 4 := by decide
  have hEX := mem_EXFamily_iff.mpr ⟨hfree, hcard.trans exFamily_fin_four_k3.symm⟩
  have hEXc := mem_EXConnected_iff.mpr ⟨turanGraph_two_connected (by decide), hfree,
    hcard.trans exConnected_fin_four_k3.symm⟩
  have hk2 := k2_isContained_of_adj (by decide : (turanGraph 4 2).Adj 0 1)
  have hρ : (turanGraph 4 2).adjSpectralRadius = 2 := by
    rw [← convexAdjSpectralRadius_zero,
      turanGraph_four_two_regular.convexAdjSpectralRadius_eq le_rfl zero_le_one]
    norm_num
  have hSPEX := mem_SPEXFamily_iff.mpr ⟨hfree, hρ.trans spexFamily_fin_four_k3.symm⟩
  exact ⟨hEX, hEXc, mem_EXContains_of_mem_EXFamily hEX hk2, hSPEX, by rwa [SPEXAlphaFamily_zero]⟩

/-- `turanGraph 4 2` is `{⟨3, ⊤⟩}`-saturated (by `IsFamilySaturated.of_mem_SPEXFamily`). -/
theorem isFamilySaturated_turanGraph_four_two_k3 :
    IsFamilySaturated {⟨3, (⊤ : SimpleGraph (Fin 3))⟩} (turanGraph 4 2) :=
  IsFamilySaturated.of_mem_SPEXFamily turanGraph_four_two_mem_extremal_k3.2.2.2.1
    (turanGraph_two_connected (by decide))

/-- Sharpness of `α < 1` in `IsFamilySaturated.of_mem_SPEXAlphaFamily`: at `α = 1`, `pathGraph 4`
is connected and lies in `SPEXAlphaFamily 4 1 {K₁,₃, K₃}`, yet is not saturated because adjoining
`(0, 3)` yields `C₄`. -/
theorem exists_connected_mem_SPEXAlphaFamily_one_not_isFamilySaturated :
    ∃ (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (G : SimpleGraph (Fin 4)),
      G ∈ SPEXAlphaFamily 4 1 ℱ ∧ G.Connected ∧ ¬ IsFamilySaturated ℱ G := by
  let K13 : SimpleGraph (Fin 4) :=
    { Adj := fun a b ↦ (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun a h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩ }
  let ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)) := {⟨4, K13⟩, ⟨3, (⊤ : SimpleGraph (Fin 3))⟩}
  have hmax_le_two : ∀ (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj],
      FamilyFree ℱ G → G.maxDegree ≤ 2 := by
    intro G _ hG; refine G.maxDegree_le_of_forall_degree_le 2 fun v ↦ ?_; by_contra! hgt
    have hcard : 3 ≤ (G.neighborFinset v).card := by rwa [card_neighborFinset_eq_degree]
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht_card
    have ha : G.Adj v a := (mem_neighborFinset G v a).mp (ht_sub (by simp))
    have hb : G.Adj v b := (mem_neighborFinset G v b).mp (ht_sub (by simp))
    have hc : G.Adj v c := (mem_neighborFinset G v c).mp (ht_sub (by simp))
    refine (familyFree_insert _ _ _ |>.mp hG).1 ⟨⟨⟨![v, a, b, c], fun {x y} hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all [K13, ha.symm, hb.symm, hc.symm]⟩,
      fun {x y} hxy ↦ by
      fin_cases x <;> fin_cases y <;>
        simp_all [G.ne_of_adj ha, G.ne_of_adj hb, G.ne_of_adj hc, (G.ne_of_adj ha).symm,
          (G.ne_of_adj hb).symm, (G.ne_of_adj hc).symm, hab.symm, hac.symm, hbc.symm]⟩⟩
  have hfree_max2 : ∀ (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj],
      G.maxDegree ≤ 2 → G.CliqueFree 3 → FamilyFree ℱ G := by
    intro G _ hdeg hcf
    rw [familyFree_insert, familyFree_singleton, show (3 : ℕ) = Fintype.card (Fin 3) from rfl,
      ← cliqueFree_card_iff_free_top]
    refine ⟨fun ⟨f⟩ ↦ ?_, hcf⟩
    have hdeg0 : K13.degree 0 = 3 := by
      have hset : K13.neighborFinset 0 = {1, 2, 3} := by
        ext x; fin_cases x <;> simp [mem_neighborFinset, K13]
      rw [← card_neighborFinset_eq_degree, hset]; decide
    have h1 : K13.degree 0 ≤ G.degree (f 0) := f.degree_le 0
    have h2 : G.degree (f 0) ≤ G.maxDegree := G.degree_le_maxDegree (f 0)
    omega
  have hP4_max : (pathGraph 4).maxDegree = 2 := le_antisymm
    ((pathGraph 4).maxDegree_le_of_forall_degree_le 2 fun v ↦ by fin_cases v <;> decide)
    ((by decide : (2 : ℕ) = (pathGraph 4).degree 1) ▸ (pathGraph 4).degree_le_maxDegree 1)
  have hP4_free : FamilyFree ℱ (pathGraph 4) := hfree_max2 (pathGraph 4) hP4_max.le
    (isTree_pathGraph.mpr (by decide : 4 ≠ 0)).isAcyclic.cliqueFree_three
  have hsp : spexAlphaFamily 4 1 ℱ = 2 := by
    classical
    refine le_antisymm ?_ ?_
    · rw [spexAlphaFamily_def]; split_ifs with h
      · exact Finset.sup'_le h _ fun G hG ↦ by
          rw [convexAdjSpectralRadius_one]
          exact_mod_cast hmax_le_two G (Finset.mem_filter.mp hG).2
      · norm_num
    · have h2 : (pathGraph 4).convexAdjSpectralRadius 1 = 2 := by
        rw [convexAdjSpectralRadius_one, hP4_max]; norm_num
      exact h2 ▸ convexAdjSpectralRadius_le_spexAlphaFamily hP4_free
  refine ⟨ℱ, pathGraph 4, mem_SPEXAlphaFamily_iff.mpr ⟨hP4_free, ?_⟩,
    connected_pathGraph_add_one 3, fun hsat ↦ ?_⟩
  · rw [convexAdjSpectralRadius_one, hP4_max, hsp]; norm_num
  · have hC4 : pathGraph 4 ⊔ SimpleGraph.edge 0 3 = cycleGraph 4 := by
      ext u v
      fin_cases u <;> fin_cases v <;> rw [sup_adj, pathGraph_adj, edge_adj, cycleGraph_adj] <;>
        decide
    have hC4_max : (cycleGraph 4).maxDegree = 2 :=
      ((cycleGraph 4).maxDegree_le_of_forall_degree_le 2 fun v ↦
        (cycleGraph_degree_three_le (n := 1) (v := v)).le).antisymm
        ((cycleGraph_degree_three_le (n := 1) (v := (0 : Fin 4))).symm.le.trans
          ((cycleGraph 4).degree_le_maxDegree 0))
    have hsup_free : FamilyFree ℱ (pathGraph 4 ⊔ SimpleGraph.edge 0 3) := by
      rw [hC4]; exact hfree_max2 (cycleGraph 4) hC4_max.le (cycleGraph_cliqueFree_three (by decide))
    exact hsat.2 (by decide) (by simp [pathGraph_adj]) hsup_free

/-- Sharpness barrier for mixed connected containment: `P₅ ∈ EXConnected 5 ℱ` with `K₂ ⊑ P₅`,
yet `exConnected 5 ℱ < exContains 5 K₂ ℱ` and `P₅ ∉ EXContains 5 K₂ ℱ` (witnessed by `K₄ ⊔ K₁`). -/
theorem exists_exConnected_lt_exContains :
    ∃ (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (H : SimpleGraph (Fin 5)),
      H ∈ EXConnected 5 ℱ ∧ (⊤ : SimpleGraph (Fin 2)) ⊑ H ∧
        exConnected 5 ℱ < exContains 5 (⊤ : SimpleGraph (Fin 2)) ℱ ∧
        H ∉ EXContains 5 (⊤ : SimpleGraph (Fin 2)) ℱ := by
  let ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
    { F | F.1 = 5 ∧ F.2.Connected ∧ 5 ≤ (by classical exact F.2.edgeFinset.card) }
  have hP5_card : (pathGraph 5).edgeFinset.card = 4 := by decide
  have hP5_free : FamilyFree ℱ (pathGraph 5) := by
    classical
    rintro ⟨m, F⟩ ⟨hm, _, hcard⟩ ⟨f⟩
    subst hm; dsimp only at hcard
    have hle_e : F.edgeFinset.card ≤ (pathGraph 5).edgeFinset.card := by
      rw [edgeFinset_card, edgeFinset_card]; exact Fintype.card_le_of_embedding f.mapEdgeSet
    omega
  have hex_c : exConnected 5 ℱ = 4 := by
    classical
    refine le_antisymm ?_ (hP5_card ▸ card_edgeFinset_le_exConnected
      (connected_pathGraph_add_one 4) hP5_free)
    rw [exConnected_def, Finset.sup_le_iff]; intro G hG
    have hmem := (Finset.mem_filter.mp hG).2; by_contra! hgt
    exact hmem.2 ⟨5, G⟩ ⟨rfl, hmem.1, hgt⟩ IsContained.rfl
  have hk2_P5 : (⊤ : SimpleGraph (Fin 2)) ⊑ pathGraph 5 :=
    k2_isContained_of_adj (by simp [pathGraph_adj] : (pathGraph 5).Adj 0 1)
  let D : SimpleGraph (Fin 5) :=
    { Adj := fun a b ↦ a ≠ b ∧ a.val < 4 ∧ b.val < 4
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hD_free : FamilyFree ℱ D := by
    rintro ⟨m, F⟩ ⟨hm, hFconn, _⟩ ⟨f⟩; subst hm
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩
    obtain ⟨x, hx⟩ := hbij.2 (4 : Fin 5)
    obtain ⟨y, hxy⟩ := @Preconnected.exists_adj_of_nontrivial _ _ F hFconn.preconnected x
    have hadj := f.toHom.map_adj hxy; simp only [Copy.toHom_apply, hx] at hadj
    exact absurd hadj.2.1 (by decide)
  have hk2_D : (⊤ : SimpleGraph (Fin 2)) ⊑ D :=
    k2_isContained_of_adj (by decide : D.Adj 0 1)
  have hD_card : D.edgeFinset.card = 6 := by decide
  have hlt : exConnected 5 ℱ < exContains 5 (⊤ : SimpleGraph (Fin 2)) ℱ := by
    have hle : 6 ≤ exContains 5 (⊤ : SimpleGraph (Fin 2)) ℱ := by
      have h := card_edgeFinset_le_exContains hk2_D hD_free
      rw [← hD_card]; exact h
    omega
  refine ⟨ℱ, pathGraph 5, mem_EXConnected_iff.mpr
    ⟨connected_pathGraph_add_one 4, hP5_free, hP5_card.trans hex_c.symm⟩, hk2_P5, hlt,
    fun hmem ↦ ?_⟩
  rcases mem_EXContains_iff.mp hmem with ⟨_, _, hcard⟩
  rw [hP5_card] at hcard; omega

/-- Sharpness barrier for mixed connected containment: `C₅ ∈ EXContains 5 C₅ {K₃}` and
`C₅.Connected`, yet `C₅ ∉ EXConnected 5 {K₃}` (since `T(5, 2) ≃ K₂,₃` has `6` edges). -/
theorem exists_connected_mem_EXContains_not_mem_EXConnected :
    ∃ (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) (H₀ : SimpleGraph (Fin 5))
      (G : SimpleGraph (Fin 5)), G ∈ EXContains 5 H₀ ℱ ∧ G.Connected ∧ G ∉ EXConnected 5 ℱ := by
  let ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)) := {⟨3, (⊤ : SimpleGraph (Fin 3))⟩}
  let C5 := cycleGraph 5
  have hC5_free : FamilyFree ℱ C5 :=
    (familyFree_k3_iff C5).mpr (cycleGraph_cliqueFree_three (by decide))
  have hC5_card : C5.edgeFinset.card = 5 := by decide
  have hex_C5 : exContains 5 C5 ℱ = 5 := by
    classical
    refine le_antisymm ?_ ?_
    · rw [exContains_def, Finset.sup_le_iff]; intro G hG
      obtain ⟨⟨f⟩, hGfree⟩ := (Finset.mem_filter.mp hG).2
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩
      have hle_comap : C5 ≤ G.comap f := f.toHom.le_comap
      have hcf : (G.comap f).CliqueFree 3 := by
        let φ : G.comap f →g G := ⟨⇑f, fun h ↦ h⟩
        exact (familyFree_k3_iff (G.comap f)).mp (hGfree.of_hom φ f.injective)
      have hle_eq : G.comap f = C5 := by
        refine le_antisymm (fun u v huv ↦ ?_) hle_comap; by_contra hnC5
        have hcommon : ∀ a b : Fin 5, a ≠ b → ¬ C5.Adj a b →
            ∃ w : Fin 5, C5.Adj a w ∧ C5.Adj b w := by decide
        obtain ⟨w, huw, hvw⟩ := hcommon u v ((G.comap f).ne_of_adj huv) hnC5
        exact hcf {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, hle_comap huw, hle_comap hvw⟩)
      let iso : C5 ≃g G :=
        { toEquiv := Equiv.ofBijective f hbij
          map_rel_iff' := fun {a b} ↦ by
            change G.Adj (f a) (f b) ↔ C5.Adj a b; rw [← comap_adj (f := f), hle_eq] }
      rw [← iso.card_edgeFinset_eq, hC5_card]
    · have hle := card_edgeFinset_le_exContains (H₀ := C5) IsContained.rfl hC5_free
      omega
  have hT5_free : FamilyFree ℱ (turanGraph 5 2) :=
    (familyFree_k3_iff (turanGraph 5 2)).mpr (turanGraph_cliqueFree (by decide))
  have hT5_card : (turanGraph 5 2).edgeFinset.card = 6 := by decide
  have hex_c_ge : 6 ≤ exConnected 5 ℱ :=
    hT5_card ▸ card_edgeFinset_le_exConnected (turanGraph_two_connected (by decide)) hT5_free
  refine ⟨ℱ, C5, C5, mem_EXContains_iff.mpr ⟨IsContained.rfl, hC5_free,
    hC5_card.trans hex_C5.symm⟩, connected_cycleGraph_add_one, fun hmem ↦ ?_⟩
  rcases mem_EXConnected_iff.mp hmem with ⟨_, _, hcard⟩; omega

end Witnesses

end SimpleGraph
