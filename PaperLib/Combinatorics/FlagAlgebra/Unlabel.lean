module

public import PaperLib.Combinatorics.FlagAlgebra.Algebra

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flag Algebras: Unlabeling Operator and Finite-Graph Averaging

Defines Razborov's linear unlabeling operator `unlabel : FlagAlg σ →ₗ[ℝ] FlagAlg emptyType`,
its combinatorial unlabeling probability `unlabelProb`, the exact finite-graph averaging identity
`unlabelProb_mul_density_eq`, and the identity law `unlabel_emptyType`.

## Main declarations

- `FlagAlgebra.Flag.IsTypeEmbed`, `FlagAlgebra.Flag.unlabelGraph`,
  `FlagAlgebra.FlagClass.unlabelClass`
- `FlagAlgebra.unlabelCount`, `FlagAlgebra.unlabelCount_pos`, `FlagAlgebra.unlabelProb`,
  `FlagAlgebra.unlabelProb_pos`, `FlagAlgebra.FlagClass.unlabelProb`,
  `FlagAlgebra.FlagClass.unlabelProb_pos`, `FlagAlgebra.unlabelOfFlag`
- `FlagAlgebra.unlabelProb_mul_density_eq`, `FlagAlgebra.unlabel`, `FlagAlgebra.unlabel_ofFlag`,
  `FlagAlgebra.unlabel_unique`, `FlagAlgebra.unlabel_emptyType`
- `FlagAlgebra.unlabelProb_edgeFlagOne`, `FlagAlgebra.unlabelProb_nonEdgeFlagOne`,
  `FlagAlgebra.unlabelProb_isolatedRootFlag`
-/

public section

noncomputable section

open Finset Function SimpleGraph

namespace FlagAlgebra

/-! ### 3. Unlabeling operator `unlabel : FlagAlg σ →ₗ[ℝ] FlagAlg emptyType` -/

section Unlabel

variable {k : ℕ} {σ : SimpleGraph (Fin k)}

/-- Predicate asserting that an embedding `ι : Fin k ↪ V` induces a copy of `σ` in `G`. -/
@[expose] def Flag.IsTypeEmbed (σ : SimpleGraph (Fin k)) {V : Type*} (G : SimpleGraph V)
    (ι : Fin k ↪ V) : Prop :=
  ∀ i j : Fin k, G.Adj (ι i) (ι j) ↔ σ.Adj i j

/-- Forgetting the root labeling of a `σ`-flag on `Fin (k + n)`, yielding an `emptyType`-flag
on `Fin (0 + (k + n))`. -/
@[expose] def Flag.unlabelGraph {n : ℕ} (F : Flag σ (Fin (k + n))) :
    Flag emptyType (Fin (0 + (k + n))) :=
  ⟨F.graph.comap (finCongr (Nat.zero_add (k + n))), Function.Embedding.ofIsEmpty,
    fun i ↦ Fin.elim0 i⟩

lemma Flag.unlabelGraph_congr {n : ℕ} {F₁ F₂ : Flag σ (Fin (k + n))} (h : F₁.IsIso F₂) :
    F₁.unlabelGraph.IsIso F₂.unlabelGraph := by
  rcases h with ⟨φ⟩
  let e : Fin (0 + (k + n)) ≃ Fin (0 + (k + n)) :=
    (finCongr (Nat.zero_add (k + n))).trans
      (φ.toIso.toEquiv.trans (finCongr (Nat.zero_add (k + n)).symm))
  exact ⟨⟨{
    toEquiv := e
    map_rel_iff' := fun {a b} ↦ by
      simp only [Flag.unlabelGraph, comap_adj, e, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
        finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      exact φ.toIso.map_rel_iff }, fun i ↦ Fin.elim0 i⟩⟩

/-- The unlabeled graph isomorphism class `FlagClass emptyType (k + n)` of a `FlagClass σ n`. -/
@[expose] def FlagClass.unlabelClass {n : ℕ} (F : FlagClass σ n) : FlagClass emptyType (k + n) :=
  F.lift (fun f ↦ FlagClass.mk f.unlabelGraph)
    (fun _ _ h ↦ FlagClass.sound (Flag.unlabelGraph_congr h))

@[simp]
lemma FlagClass.unlabelClass_mk {n : ℕ} (F : Flag σ (Fin (k + n))) :
    (FlagClass.mk F).unlabelClass = FlagClass.mk F.unlabelGraph := rfl

/-- The number of embeddings `ι : Fin k ↪ Fin (k + n)` whose labeled copy of `σ` on `F.graph`
is `Flag`-isomorphic to `F`. -/
def unlabelCount {n : ℕ} (F : Flag σ (Fin (k + n))) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin k ↪ Fin (k + n))).filter fun ι ↦
    ∃ h : Flag.IsTypeEmbed σ F.graph ι, (⟨F.graph, ι, h⟩ : Flag σ (Fin (k + n))).IsIso F).card

lemma unlabelCount_def {n : ℕ} (F : Flag σ (Fin (k + n))) :
    unlabelCount F = by
      classical
      exact ((Finset.univ : Finset (Fin k ↪ Fin (k + n))).filter fun ι ↦
        ∃ h : Flag.IsTypeEmbed σ F.graph ι,
          (⟨F.graph, ι, h⟩ : Flag σ (Fin (k + n))).IsIso F).card := by
  classical unfold unlabelCount; convert rfl

lemma unlabelCount_congr {n : ℕ} {F₁ F₂ : Flag σ (Fin (k + n))} (h : F₁.IsIso F₂) :
    unlabelCount F₁ = unlabelCount F₂ := by
  classical
  rcases h with ⟨φ⟩
  rw [unlabelCount_def, unlabelCount_def]
  refine Finset.card_bij (fun ι _ ↦ ι.trans φ.toIso.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro ι hι
    rcases (Finset.mem_filter.mp hι).2 with ⟨hT, ⟨ψ⟩⟩
    have hT' : Flag.IsTypeEmbed σ F₂.graph (ι.trans φ.toIso.toEquiv.toEmbedding) := fun i j ↦ by
      simp [φ.toIso.map_rel_iff, hT i j]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT', ⟨?_⟩⟩
    let α : Flag.Iso ⟨F₂.graph, ι.trans φ.toIso.toEquiv.toEmbedding, hT'⟩ ⟨F₁.graph, ι, hT⟩ :=
      ⟨φ.toIso.symm, fun i ↦ by simp⟩
    exact α.trans (ψ.trans φ)
  · intro ι₁ _ ι₂ _ h; ext i : 1; exact φ.toIso.injective (DFunLike.congr_fun h i)
  · intro ι' hι'
    rcases (Finset.mem_filter.mp hι').2 with ⟨hT', ⟨ψ⟩⟩
    refine ⟨ι'.trans φ.toIso.symm.toEquiv.toEmbedding, ?_, by ext i; simp⟩
    have hT : Flag.IsTypeEmbed σ F₁.graph (ι'.trans φ.toIso.symm.toEquiv.toEmbedding) :=
      fun i j ↦ by
        simp [φ.toIso.symm.map_rel_iff, hT' i j]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, ⟨?_⟩⟩
    let α : Flag.Iso ⟨F₁.graph, ι'.trans φ.toIso.symm.toEquiv.toEmbedding, hT⟩
        ⟨F₂.graph, ι', hT'⟩ := ⟨φ.toIso, fun i ↦ by simp⟩
    exact α.trans (ψ.trans φ.symm)

lemma unlabelCount_pos {n : ℕ} (F : Flag σ (Fin (k + n))) : 0 < unlabelCount F := by
  classical
  rw [unlabelCount_def, Finset.card_pos]
  exact ⟨F.embed, Finset.mem_filter.mpr ⟨Finset.mem_univ _, F.map_adj_iff, Flag.IsIso.refl F⟩⟩

/-- The unlabeling probability `q_σ(F) ∈ (0, 1]`: the fraction of injective labelings of `k`
vertices in `F` producing a `σ`-flag isomorphic to `F`. -/
@[expose] def unlabelProb {n : ℕ} (F : Flag σ (Fin (k + n))) : ℝ :=
  (unlabelCount F : ℝ) / ((k + n).descFactorial k : ℝ)

lemma unlabelProb_def {n : ℕ} (F : Flag σ (Fin (k + n))) :
    unlabelProb F = (unlabelCount F : ℝ) / ((k + n).descFactorial k : ℝ) := rfl

lemma unlabelProb_congr {n : ℕ} {F₁ F₂ : Flag σ (Fin (k + n))} (h : F₁.IsIso F₂) :
    unlabelProb F₁ = unlabelProb F₂ := by
  rw [unlabelProb_def, unlabelProb_def, unlabelCount_congr h]

lemma unlabelProb_pos {n : ℕ} (F : Flag σ (Fin (k + n))) : 0 < unlabelProb F := by
  rw [unlabelProb_def]
  have hnum : (0 : ℝ) < (unlabelCount F : ℝ) := Nat.cast_pos.mpr (unlabelCount_pos F)
  have hden : (0 : ℝ) < ((k + n).descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_right k n))
  exact div_pos hnum hden

/-- The unlabeling probability descended to `FlagClass σ n`. -/
@[expose] def FlagClass.unlabelProb {n : ℕ} (F : FlagClass σ n) : ℝ :=
  F.lift (fun f ↦ _root_.FlagAlgebra.unlabelProb f) (fun _ _ h ↦ unlabelProb_congr h)

@[simp]
lemma FlagClass.unlabelProb_mk {n : ℕ} (F : Flag σ (Fin (k + n))) :
    (FlagClass.mk F).unlabelProb = _root_.FlagAlgebra.unlabelProb F := rfl

lemma FlagClass.unlabelProb_pos {n : ℕ} (F : FlagClass σ n) : 0 < F.unlabelProb := by
  refine FlagClass.ind (fun f ↦ ?_) F
  rw [FlagClass.unlabelProb_mk]
  exact _root_.FlagAlgebra.unlabelProb_pos f

lemma FlagClass.unlabelProb_nonneg {n : ℕ} (F : FlagClass σ n) : 0 ≤ F.unlabelProb :=
  F.unlabelProb_pos.le

lemma FlagClass.unlabelProb_le_one {n : ℕ} (F : FlagClass σ n) : F.unlabelProb ≤ 1 := by
  classical
  refine FlagClass.ind (fun f ↦ ?_) F
  rw [FlagClass.unlabelProb_mk]
  unfold _root_.FlagAlgebra.unlabelProb
  rw [unlabelCount_def]
  have hpos : (0 : ℝ) < ((k + n).descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (Nat.le_add_right k n))
  rw [div_le_one hpos]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin])

/-- The unlabeling image of a single `σ`-flag class `F` in `FlagAlg emptyType`. -/
@[expose] def unlabelOfFlag {n : ℕ} (F : FlagClass σ n) : FlagAlg emptyType :=
  F.unlabelProb • ofFlag F.unlabelClass

lemma unlabelOfFlag_def {n : ℕ} (F : FlagClass σ n) :
    unlabelOfFlag F = F.unlabelProb • ofFlag F.unlabelClass := rfl

private lemma graphIso_of_matches_unlabelGraph {n : ℕ} {V : Type*} [Fintype V]
    (F : Flag σ (Fin (k + n))) (G : Flag emptyType V) {W : Finset V}
    (hW : W ⊆ G.unlabeled) (hm : F.unlabelGraph.Matches G W) :
    Nonempty (F.graph ≃g G.graph.induce (W : Set V)) := by
  rw [F.unlabelGraph.matches_iff_of_subset hW] at hm
  rcases hm with ⟨ψ⟩
  refine ⟨{
    toEquiv := (finCongr (Nat.zero_add (k + n)).symm).trans
      (ψ.toIso.toEquiv.trans
        { toFun := fun | Sum.inl i => Fin.elim0 i | Sum.inr w => w
          invFun := Sum.inr
          left_inv := fun | Sum.inl i => Fin.elim0 i | Sum.inr _ => rfl
          right_inv := fun _ => rfl })
    map_rel_iff' := fun {a b} ↦ by
      rcases h1a : ψ.toIso (finCongr (Nat.zero_add (k + n)).symm a) with i | wa
      · exact Fin.elim0 i
      · rcases h1b : ψ.toIso (finCongr (Nat.zero_add (k + n)).symm b) with j | wb
        · exact Fin.elim0 j
        · have h1 : (G.induce W (G.subset_unlabeled_iff.mp hW)).graph.Adj
              (ψ.toIso (finCongr (Nat.zero_add (k + n)).symm a))
              (ψ.toIso (finCongr (Nat.zero_add (k + n)).symm b)) ↔ F.graph.Adj a b := by
            rw [ψ.toIso.map_rel_iff]
            simp [Flag.unlabelGraph]
          rw [h1a, h1b, Flag.induce_adj_iff] at h1
          dsimp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
          change (G.graph.induce (W : Set V)).Adj
              (match ψ.toIso ((finCongr (Nat.zero_add (k + n)).symm) a) with
                | Sum.inl i => Fin.elim0 i
                | Sum.inr w => w)
              (match ψ.toIso ((finCongr (Nat.zero_add (k + n)).symm) b) with
                | Sum.inl i => Fin.elim0 i
                | Sum.inr w => w) ↔ F.graph.Adj a b
          rw [h1a, h1b]
          exact h1 }⟩

private lemma matches_unlabelGraph_of_embed_iso {n : ℕ} {V : Type*} [Fintype V]
    (F : Flag σ (Fin (k + n))) (G : Flag emptyType V) {W : Finset V}
    (hW : W ⊆ G.unlabeled) (ι : Fin k ↪ ↥W) (hι : Flag.IsTypeEmbed σ (G.graph.induce (W : Set V)) ι)
    (hiso : (⟨G.graph.induce (W : Set V), ι, hι⟩ : Flag σ ↥W).IsIso F) :
    F.unlabelGraph.Matches G W := by
  rw [F.unlabelGraph.matches_iff_of_subset hW]
  rcases hiso with ⟨φ⟩
  refine ⟨{
    toIso :=
      { toEquiv := (finCongr (Nat.zero_add (k + n))).trans
          (φ.toIso.symm.toEquiv.trans
            { toFun := Sum.inr
              invFun := fun | Sum.inl i => Fin.elim0 i | Sum.inr w => w
              left_inv := fun _ => rfl
              right_inv := fun | Sum.inl i => Fin.elim0 i | Sum.inr _ => rfl })
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, Equiv.coe_fn_mk,
            Flag.induce_adj_iff, Sum.elim_inr, Flag.unlabelGraph, comap_adj, finCongr_apply]
          exact φ.toIso.symm.map_rel_iff }
    map_embed := fun i ↦ Fin.elim0 i }⟩

private lemma iso_induce_union_of_embed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ι : Fin k ↪ V)
    (hι : Flag.IsTypeEmbed σ G ι) {W U : Finset V} (ι₁ : Fin k ↪ ↥W)
    (h₁ : Flag.IsTypeEmbed σ (G.induce (W : Set V)) ι₁)
    (hι_eq : ∀ i, (ι₁ i).val = ι i)
    (hW_eq : W = Finset.univ.image ι ∪ U) (hdisj : Disjoint (Finset.univ.image ι) U)
    (hU_sub : U ⊆ (⟨G, ι, hι⟩ : Flag σ V).unlabeled) :
    (⟨G.induce (W : Set V), ι₁, h₁⟩ : Flag σ ↥W).IsIso
      ((⟨G, ι, hι⟩ : Flag σ V).induce U
        ((⟨G, ι, hι⟩ : Flag σ V).subset_unlabeled_iff.mp hU_sub)) := by
  classical
  let Gι : Flag σ V := ⟨G, ι, hι⟩
  refine ⟨{
    toIso :=
      { toFun := fun ⟨w, hw⟩ ↦ by
          by_cases hmem : w ∈ Finset.univ.image ι
          · exact Sum.inl (Classical.choose (Finset.mem_image.mp hmem))
          · exact Sum.inr ⟨w, by rw [hW_eq, Finset.mem_union] at hw; exact hw.resolve_left hmem⟩
        invFun := fun
          | Sum.inl i => ι₁ i
          | Sum.inr ⟨u, hu⟩ => ⟨u, by rw [hW_eq]; exact Finset.mem_union_right _ hu⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          by_cases hmem : w ∈ Finset.univ.image ι
          · simp only [hmem, ↓reduceDIte]
            exact Subtype.ext ((hι_eq _).trans
              (Classical.choose_spec (Finset.mem_image.mp hmem)).2)
          · simp [hmem]
        right_inv := by
          rintro (i | ⟨u, hu⟩)
          · have hmem : ι i ∈ Finset.univ.image ι :=
              Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
            simp only [hι_eq, hmem, ↓reduceDIte, Sum.inl.injEq]
            exact ι.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2
          · have hmem : u ∉ Finset.univ.image ι := fun h ↦ Finset.disjoint_left.mp hdisj h hu
            simp [hmem]
        map_rel_iff' := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩
          simp only [Flag.induce_adj_iff]
          by_cases ha_mem : a ∈ Finset.univ.image ι <;>
            by_cases hb_mem : b ∈ Finset.univ.image ι <;>
            simp only [Equiv.coe_fn_mk, ha_mem, hb_mem, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
          · rw [(Classical.choose_spec (Finset.mem_image.mp ha_mem)).2,
              (Classical.choose_spec (Finset.mem_image.mp hb_mem)).2]; rfl
          · rw [(Classical.choose_spec (Finset.mem_image.mp ha_mem)).2]; rfl
          · rw [(Classical.choose_spec (Finset.mem_image.mp hb_mem)).2]; rfl
          · rfl }
    map_embed := fun i ↦ by
      have hmem : ι i ∈ Finset.univ.image ι := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [Flag.induce_embed]
      change (if h : (ι₁ i).val ∈ Finset.univ.image ι then _ else _) = Sum.inl i
      split_ifs with hmem'
      · exact congrArg Sum.inl
          (ι.injective ((Classical.choose_spec (Finset.mem_image.mp hmem')).2.trans (hι_eq i)))
      · exact absurd (hι_eq i ▸ hmem) hmem' }⟩

/-- Exact finite-graph averaging identity for unlabeling: for any `emptyType`-flag `G`
of order `k + m`, `F.unlabelProb * F.unlabelClass.density (FlagClass.mk G)` equals the average of
`F.densityIn ⟨G.graph, ι, hι⟩` over all embeddings `ι : Fin k ↪ Fin (0 + (k + m))` (counting
`0` when `ι` does not induce `σ`). -/
theorem unlabelProb_mul_density_eq {n m : ℕ} (F : FlagClass σ n)
    (G : Flag emptyType (Fin (0 + (k + m))))
    [DecidablePred fun ι : Fin k ↪ Fin (0 + (k + m)) ↦ Flag.IsTypeEmbed σ G.graph ι] :
    F.unlabelProb * F.unlabelClass.density (FlagClass.mk G) =
      (∑ ι : Fin k ↪ Fin (0 + (k + m)),
        if hι : Flag.IsTypeEmbed σ G.graph ι then F.densityIn ⟨G.graph, ι, hι⟩ else 0) /
          ((k + m).descFactorial k : ℝ) := by
  classical
  refine FlagClass.ind (fun F ↦ ?_) F
  have hsub_dens :
      subflagDensity F.unlabelGraph G =
        (subflagCount F.unlabelGraph G : ℝ) / ((k + m).choose (k + n) : ℝ) := by
    rw [subflagDensity_def, subflagCount_def]
    simp only [Fintype.card_fin, Nat.zero_add, tsub_zero]
    congr 2; congr 1
    ext W
    simp only [Finset.mem_filter, Flag.matches_def]
  rw [FlagClass.unlabelProb_mk, FlagClass.unlabelClass_mk, FlagClass.density_mk]
  change _root_.FlagAlgebra.unlabelProb F * subflagDensity F.unlabelGraph G = _
  rw [hsub_dens]
  unfold _root_.FlagAlgebra.unlabelProb
  have hcount :
      unlabelCount F * subflagCount F.unlabelGraph G =
      ∑ ι : Fin k ↪ Fin (0 + (k + m)),
        if hι : Flag.IsTypeEmbed σ G.graph ι then subflagCount F ⟨G.graph, ι, hι⟩ else 0 := by
    let V := Fin (0 + (k + m))
    let goodW := (G.unlabeled.powersetCard (k + n)).filter (F.unlabelGraph.Matches G)
    let goodEmb (W : Finset V) := (Finset.univ : Finset (Fin k ↪ ↥W)).filter fun ι₁ ↦
      ∃ h₁ : Flag.IsTypeEmbed σ (G.graph.induce (W : Set V)) ι₁,
        (⟨G.graph.induce (W : Set V), ι₁, h₁⟩ : Flag σ ↥W).IsIso F
    have hW_card : ∀ W ∈ goodW, (goodEmb W).card = unlabelCount F := fun W hW ↦ by
      have hsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).1
      rcases graphIso_of_matches_unlabelGraph F G hsub (Finset.mem_filter.mp hW).2 with ⟨eW⟩
      rw [unlabelCount_def]
      refine Finset.card_bij (fun ι₁ _ ↦ ι₁.trans eW.symm.toEquiv.toEmbedding) ?_ ?_ ?_
      · intro ι₁ hι₁
        rcases (Finset.mem_filter.mp hι₁).2 with ⟨h₁, ⟨φ⟩⟩
        have h₀ : Flag.IsTypeEmbed σ F.graph (ι₁.trans eW.symm.toEquiv.toEmbedding) := fun i j ↦ by
          simpa [eW.symm.map_adj_iff] using h₁ i j
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀, ⟨?_⟩⟩
        exact ⟨eW.trans φ.toIso, fun i ↦ by simpa using φ.map_embed i⟩
      · intro ι₁ _ ι₂ _ h; ext i : 1; exact eW.symm.injective (DFunLike.congr_fun h i)
      · intro ι₀ hι₀
        rcases (Finset.mem_filter.mp hι₀).2 with ⟨h₀, ⟨φ⟩⟩
        refine ⟨ι₀.trans eW.toEquiv.toEmbedding, ?_, by ext i; simp⟩
        have h₁ : Flag.IsTypeEmbed σ (G.graph.induce (W : Set V))
            (ι₀.trans eW.toEquiv.toEmbedding) := fun i j ↦ by
          rw [SimpleGraph.induce_adj, ← h₀ i j]
          exact eW.map_rel_iff
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, ⟨?_⟩⟩
        exact ⟨eW.symm.trans φ.toIso, fun i ↦ by simpa using φ.map_embed i⟩
    have hbad : ∀ W ∈ G.unlabeled.powersetCard (k + n), W ∉ goodW → goodEmb W = ∅ := by
      intro W hW hnot; rw [Finset.eq_empty_iff_forall_notMem]
      rintro ι₁ hι₁; rcases (Finset.mem_filter.mp hι₁).2 with ⟨h₁, hiso⟩
      exact hnot (Finset.mem_filter.mpr ⟨hW,
        matches_unlabelGraph_of_embed_iso F G (Finset.mem_powersetCard.mp hW).1 ι₁ h₁ hiso⟩)
    have hLHS : unlabelCount F * subflagCount F.unlabelGraph G =
        ∑ W ∈ G.unlabeled.powersetCard (k + n), (goodEmb W).card := by
      rw [subflagCount_def, Fintype.card_fin, show 0 + (k + n) - 0 = k + n by omega,
        Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      change ∑ W ∈ goodW, unlabelCount F = ∑ W ∈ G.unlabeled.powersetCard (k + n), (goodEmb W).card
      rw [← Finset.sum_congr rfl hW_card,
        ← Finset.sum_filter_add_sum_filter_not (G.unlabeled.powersetCard (k + n))
          (F.unlabelGraph.Matches G) (fun W ↦ (goodEmb W).card)]
      have h0 : ∑ W ∈ (G.unlabeled.powersetCard (k + n)).filter
          (fun W ↦ ¬ F.unlabelGraph.Matches G W), (goodEmb W).card = 0 :=
        Finset.sum_eq_zero fun W hW ↦ by
          rw [hbad W (Finset.mem_filter.mp hW).1 (fun h ↦ (Finset.mem_filter.mp hW).2
            (Finset.mem_filter.mp h).2), Finset.card_empty]
      rw [h0, add_zero]
    have hRHS : (∑ ι : Fin k ↪ V,
        if hι : Flag.IsTypeEmbed σ G.graph ι then subflagCount F ⟨G.graph, ι, hι⟩ else 0) =
        ((Finset.univ : Finset (Fin k ↪ V)).sigma fun ι ↦
          if hι : Flag.IsTypeEmbed σ G.graph ι then
            ((⟨G.graph, ι, hι⟩ : Flag σ V).unlabeled.powersetCard n).filter
              (F.Matches ⟨G.graph, ι, hι⟩)
          else ∅).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      split_ifs with hι
      · rw [subflagCount_def, Fintype.card_fin, add_tsub_cancel_left]
      · simp
    rw [hLHS, ← Finset.sum_attach (G.unlabeled.powersetCard (k + n)), ← Finset.card_sigma, hRHS]
    refine Finset.card_bij
      (fun x _ ↦ ⟨x.2.trans (Function.Embedding.subtype _),
        x.1.val \ Finset.univ.image (x.2.trans (Function.Embedding.subtype _))⟩) ?_ ?_ ?_
    · rintro ⟨⟨W, hW⟩, ι₁⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_attach, true_and, goodEmb, Finset.mem_filter,
        Finset.mem_univ] at hx
      rcases hx with ⟨h₁, hiso⟩
      have hWmem := Finset.mem_powersetCard.mp hW
      let ι : Fin k ↪ V := ι₁.trans (Function.Embedding.subtype _)
      have hι : Flag.IsTypeEmbed σ G.graph ι := fun i j ↦ h₁ i j
      have hU_sub : W \ Finset.univ.image ι ⊆ (⟨G.graph, ι, hι⟩ : Flag σ V).unlabeled := by
        intro v hv; rw [Finset.mem_sdiff, Finset.mem_image] at hv
        rw [Flag.mem_unlabeled_iff]; rintro ⟨i, hi⟩; exact hv.2 ⟨i, Finset.mem_univ i, hi⟩
      have him_sub : Finset.univ.image ι ⊆ W := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (ι₁ i).property
      have hU_card : (W \ Finset.univ.image ι).card = n := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr him_sub,
          Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin,
          hWmem.2]; omega
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      split_ifs with h'
      swap
      · exact absurd (fun i j ↦ hι i j) h'
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hU_sub, hU_card⟩, ?_⟩
      rw [F.matches_iff_of_subset hU_sub]
      exact hiso.symm.trans (iso_induce_union_of_embed G.graph ι hι ι₁ h₁ (fun _ ↦ rfl)
        (Finset.union_sdiff_of_subset him_sub).symm disjoint_sdiff_self_right hU_sub)
    · rintro ⟨⟨W₁, hW₁⟩, ι₁⟩ _ ⟨⟨W₂, hW₂⟩, ι₂⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨hι, hdiff⟩
      have hW : W₁ = W₂ := by
        ext v; constructor
        · intro hv
          by_cases him : v ∈ Finset.univ.image (ι₁.trans (Function.Embedding.subtype _))
          · have him' : v ∈ Finset.univ.image (ι₂.trans (Function.Embedding.subtype _)) := by
              simpa [hι] using him
            rcases Finset.mem_image.mp him' with ⟨i, _, rfl⟩
            exact (ι₂ i).property
          · have hv' : v ∈ W₂ \ Finset.univ.image (ι₂.trans (Function.Embedding.subtype _)) := by
              rw [← hdiff]; exact Finset.mem_sdiff.mpr ⟨hv, him⟩
            exact (Finset.mem_sdiff.mp hv').1
        · intro hv
          by_cases him : v ∈ Finset.univ.image (ι₂.trans (Function.Embedding.subtype _))
          · have him' : v ∈ Finset.univ.image (ι₁.trans (Function.Embedding.subtype _)) := by
              simpa [← hι] using him
            rcases Finset.mem_image.mp him' with ⟨i, _, rfl⟩
            exact (ι₁ i).property
          · have hv' : v ∈ W₁ \ Finset.univ.image (ι₁.trans (Function.Embedding.subtype _)) := by
              rw [hdiff]; exact Finset.mem_sdiff.mpr ⟨hv, him⟩
            exact (Finset.mem_sdiff.mp hv').1
      subst hW; congr 2; ext i : 1; exact Subtype.ext (DFunLike.congr_fun hι i)
    · rintro ⟨ι, U⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hy
      split_ifs at hy with hι
      swap
      · exact False.elim (Finset.notMem_empty _ hy)
      rcases Finset.mem_filter.mp hy with ⟨hUmem, hm⟩
      rcases Finset.mem_powersetCard.mp hUmem with ⟨hU_sub, hU_card⟩
      let Gι : Flag σ V := ⟨G.graph, ι, hι⟩
      let W : Finset V := Finset.univ.image ι ∪ U
      have hdisj : Disjoint (Finset.univ.image ι) U := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨i, _, rfl⟩
        exact ((Flag.mem_unlabeled_iff Gι).mp (hU_sub hv2)) ⟨i, rfl⟩
      have hW_unlab : W ⊆ G.unlabeled := fun v _ ↦ by
        rw [Flag.mem_unlabeled_iff]; rintro ⟨i, _⟩; exact Fin.elim0 i
      have hW_card : W.card = k + n := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ ι.injective,
          Finset.card_univ, Fintype.card_fin, hU_card]
      let ι₁ : Fin k ↪ ↥W :=
        ⟨fun i ↦ ⟨ι i, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩,
          fun i j h ↦ ι.injective (congrArg Subtype.val h)⟩
      have h₁ : Flag.IsTypeEmbed σ (G.graph.induce (W : Set V)) ι₁ := fun i j ↦ hι i j
      rw [F.matches_iff_of_subset hU_sub] at hm
      have hisoW := iso_induce_union_of_embed G.graph ι hι ι₁ h₁ (fun _ ↦ rfl) rfl hdisj hU_sub
      refine ⟨⟨⟨W, Finset.mem_powersetCard.mpr ⟨hW_unlab, hW_card⟩⟩, ι₁⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, hisoW.trans hm.symm⟩⟩, ?_⟩
      have himg_eq :
          Finset.univ.image (ι₁.trans (Function.Embedding.subtype fun x ↦ x ∈ (W : Set V))) =
            Finset.univ.image ι := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
          Function.Embedding.coe_subtype]
        rfl
      exact Sigma.ext (by ext i; rfl) (heq_of_eq (by
        dsimp only; rw [himg_eq, Finset.union_sdiff_cancel_left hdisj]))
  have hdenom :
      ((k + n).descFactorial k : ℝ) * ((k + m).choose (k + n) : ℝ) =
        ((k + m).descFactorial k : ℝ) * (m.choose n : ℝ) := by
    norm_cast
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      mul_assoc, mul_comm ((k + n).choose k) _,
      Nat.choose_mul (n := k + m) (k := k + n) (s := k) (Nat.le_add_right k n),
      show k + m - k = m by omega, show k + n - k = n by omega]
    ring
  have hRHS_num :
      (∑ ι : Fin k ↪ Fin (0 + (k + m)),
        if hι : Flag.IsTypeEmbed σ G.graph ι then
          (subflagCount F ⟨G.graph, ι, hι⟩ : ℝ) / (m.choose n : ℝ)
        else 0) =
      ((∑ ι : Fin k ↪ Fin (0 + (k + m)),
        if hι : Flag.IsTypeEmbed σ G.graph ι then subflagCount F ⟨G.graph, ι, hι⟩ else 0 : ℕ) : ℝ) /
          (m.choose n : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    split_ifs
    · rfl
    · simp
  have hRHS_rew :
      (∑ ι : Fin k ↪ Fin (0 + (k + m)),
        if hι : Flag.IsTypeEmbed σ G.graph ι then
          (FlagClass.mk F).densityIn ⟨G.graph, ι, hι⟩
        else 0) =
      ∑ ι : Fin k ↪ Fin (0 + (k + m)),
        if hι : Flag.IsTypeEmbed σ G.graph ι then
          (subflagCount F ⟨G.graph, ι, hι⟩ : ℝ) / (m.choose n : ℝ)
        else 0 := by
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    split_ifs with hι
    · rw [FlagClass.densityIn_mk, subflagDensity_def, subflagCount_def]
      simp only [Fintype.card_fin, Nat.zero_add, add_tsub_cancel_left]
      congr 2; congr 1
      ext W
      simp only [Finset.mem_filter, Flag.matches_def]
    · rfl
  rw [hRHS_rew, hRHS_num, div_div, ← hcount, Nat.cast_mul, div_mul_div_comm, hdenom]
  ring

private lemma unlabelOfFlag_chain_rule {n : ℕ} (F : FlagClass σ n) :
    unlabelOfFlag F = ∑ H : FlagClass σ (n + 1), F.density H • unlabelOfFlag H := by
  classical
  have hL : unlabelOfFlag F =
      ∑ G : FlagClass emptyType (k + (n + 1)),
        (F.unlabelProb * F.unlabelClass.density G) • ofFlag G := by
    rw [unlabelOfFlag_def, ofFlag_eq_sum_density F.unlabelClass (by omega : k + n ≤ k + (n + 1)),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun G _ ↦ smul_smul _ _ _
  have hR : ∑ H : FlagClass σ (n + 1), F.density H • unlabelOfFlag H =
      ∑ G : FlagClass emptyType (k + (n + 1)),
        (∑ H ∈ Finset.univ.filter (fun H : FlagClass σ (n + 1) ↦ H.unlabelClass = G),
          F.density H * H.unlabelProb) • ofFlag G := by
    simp_rw [unlabelOfFlag_def, smul_smul]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (FlagClass σ (n + 1)))
      FlagClass.unlabelClass (fun H ↦ (F.density H * H.unlabelProb) • ofFlag H.unlabelClass)]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    have hconst : ∀ H ∈ Finset.univ.filter (fun H : FlagClass σ (n + 1) ↦ H.unlabelClass = G),
        (F.density H * H.unlabelProb) • ofFlag H.unlabelClass =
          (F.density H * H.unlabelProb) • ofFlag G := fun H hH ↦ by
      rw [(Finset.mem_filter.mp hH).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_smul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun G _ ↦ ?_; congr 1
  have havg := unlabelProb_mul_density_eq F G.out
  rw [G.mk_out] at havg; rw [havg]
  let cls : ∀ ι : Fin k ↪ Fin (0 + (k + (n + 1))),
      Flag.IsTypeEmbed σ G.out.graph ι → FlagClass σ (n + 1) := fun ι hι ↦
    (⟨G.out.graph, ι, hι⟩ : Flag σ (Fin (0 + (k + (n + 1))))).toFlagClass (by simp)
  have hcls_unlab : ∀ ι (hι : Flag.IsTypeEmbed σ G.out.graph ι),
      (cls ι hι).unlabelClass = G := fun ι hι ↦ by
    have hiso : (⟨G.out.graph, ι, hι⟩ : Flag σ (Fin (0 + (k + (n + 1))))).IsIso
        (cls ι hι).out := by
      have hmk := Flag.toFlagClass_eq_mk_iff
        (⟨G.out.graph, ι, hι⟩ : Flag σ (Fin (0 + (k + (n + 1))))) (by simp) (cls ι hι).out
      rw [(cls ι hι).mk_out] at hmk; exact hmk.mp rfl
    have hgr : ((cls ι hι).out).unlabelGraph.IsIso G.out := by
      rcases hiso with ⟨φ⟩
      refine ⟨⟨{
        toEquiv := (finCongr (Nat.zero_add (k + (n + 1)))).trans φ.toIso.symm.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, Flag.unlabelGraph, comap_adj,
            finCongr_apply]
          exact φ.toIso.symm.map_rel_iff }, fun i ↦ Fin.elim0 i⟩⟩
    rw [← (cls ι hι).mk_out, FlagClass.unlabelClass_mk, ← G.mk_out, FlagClass.mk_eq_mk_iff]
    exact hgr
  have hsum_split :
      ∑ ι : Fin k ↪ Fin (0 + (k + (n + 1))),
        (if hι : Flag.IsTypeEmbed σ G.out.graph ι then F.densityIn ⟨G.out.graph, ι, hι⟩ else 0) =
      ∑ H ∈ Finset.univ.filter (fun H : FlagClass σ (n + 1) ↦ H.unlabelClass = G),
        ∑ ι ∈ (Finset.univ : Finset (Fin k ↪ Fin (0 + (k + (n + 1))))).filter
          (fun ι ↦ ∃ hι : Flag.IsTypeEmbed σ G.out.graph ι, cls ι hι = H),
          F.density H := by
    let Good : Type := {ι : Fin k ↪ Fin (0 + (k + (n + 1))) // Flag.IsTypeEmbed σ G.out.graph ι}
    have hsub_sum :
        (∑ ι : Fin k ↪ Fin (0 + (k + (n + 1))),
          if hι : Flag.IsTypeEmbed σ G.out.graph ι then
            F.densityIn ⟨G.out.graph, ι, hι⟩
          else 0) =
        ∑ ι : Good, F.densityIn ⟨G.out.graph, ι.val, ι.property⟩ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ι : Fin k ↪ Fin (0 + (k + (n + 1))) ↦ Flag.IsTypeEmbed σ G.out.graph ι)]
      have h0 : ∑ ι ∈ Finset.univ.filter
          (fun ι : Fin k ↪ Fin (0 + (k + (n + 1))) ↦ ¬ Flag.IsTypeEmbed σ G.out.graph ι),
          (if hι : Flag.IsTypeEmbed σ G.out.graph ι then
            F.densityIn ⟨G.out.graph, ι, hι⟩ else 0) = 0 :=
        Finset.sum_eq_zero fun ι hι ↦ by simp [(Finset.mem_filter.mp hι).2]
      rw [h0, add_zero]
      refine Finset.sum_bij (fun ι hι ↦ (⟨ι, (Finset.mem_filter.mp hι).2⟩ : Good))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨ι, hι⟩ _ ↦ ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hι⟩, rfl⟩)
        (fun ι hι ↦ by
          have hT : Flag.IsTypeEmbed σ G.out.graph ι := (Finset.mem_filter.mp hι).2
          dsimp only; simp only [hT, ↓reduceDIte])
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset Good))
      (t := Finset.univ.filter (fun H : FlagClass σ (n + 1) ↦ H.unlabelClass = G))
      (g := fun ι : Good ↦ cls ι.val ι.property)
      (fun ι _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcls_unlab ι.val ι.property⟩)
      (fun ι : Good ↦ F.densityIn ⟨G.out.graph, ι.val, ι.property⟩)
    rw [hsub_sum, ← hfiber]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    refine Finset.sum_bij (fun ι _ ↦ ι.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
    · intro ι hι
      have heq := (Finset.mem_filter.mp hι).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ι.property, heq⟩
    · intro ι hι
      rcases (Finset.mem_filter.mp hι).2 with ⟨hT, hcls⟩
      exact ⟨⟨ι, hT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcls⟩, rfl⟩
    · intro ι hι
      have hT := ι.property
      have hcls := (Finset.mem_filter.mp hι).2
      have hiso : (⟨G.out.graph, ι.val, hT⟩ : Flag σ (Fin (0 + (k + (n + 1))))).IsIso H.out := by
        have hmk := Flag.toFlagClass_eq_mk_iff
          (⟨G.out.graph, ι.val, hT⟩ : Flag σ (Fin (0 + (k + (n + 1))))) (by simp) H.out
        dsimp only [cls] at hcls
        rw [hcls, H.mk_out] at hmk; exact hmk.mp rfl
      rw [F.densityIn_congr hiso]
      conv_rhs => rw [← H.mk_out]
      rfl
  rw [hsum_split, Finset.sum_div]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hHG : H.unlabelClass = G := (Finset.mem_filter.mp hH).2
  have hfiber_card :
      (Finset.univ.filter (fun ι : Fin k ↪ Fin (0 + (k + (n + 1))) ↦
        ∃ hι : Flag.IsTypeEmbed σ G.out.graph ι, cls ι hι = H)).card = unlabelCount H.out := by
    rw [← H.mk_out, FlagClass.unlabelClass_mk, ← G.mk_out, FlagClass.mk_eq_mk_iff] at hHG
    rcases hHG with ⟨ψ⟩
    let eHG : H.out.graph ≃g G.out.graph :=
      { toEquiv := (finCongr (Nat.zero_add (k + (n + 1))).symm).trans ψ.toIso.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          have h1 := ψ.toIso.map_rel_iff (a := finCongr (Nat.zero_add (k + (n + 1))).symm a)
            (b := finCongr (Nat.zero_add (k + (n + 1))).symm b)
          simp only [Flag.unlabelGraph, comap_adj, finCongr_apply, Fin.cast_cast,
            Fin.cast_eq_self] at h1
          exact h1 }
    rw [unlabelCount_def]
    refine Finset.card_bij (fun ι _ ↦ ι.trans eHG.symm.toEquiv.toEmbedding) ?_ ?_ ?_
    · intro ι hι
      rcases (Finset.mem_filter.mp hι).2 with ⟨hT, hcls⟩
      have hT' : Flag.IsTypeEmbed σ H.out.graph (ι.trans eHG.symm.toEquiv.toEmbedding) :=
        fun i j ↦ by simpa [eHG.symm.map_adj_iff] using hT i j
      have hiso : (⟨G.out.graph, ι, hT⟩ : Flag σ (Fin (0 + (k + (n + 1))))).IsIso H.out := by
        have hmk := Flag.toFlagClass_eq_mk_iff
          (⟨G.out.graph, ι, hT⟩ : Flag σ (Fin (0 + (k + (n + 1))))) (by simp) H.out
        dsimp only [cls] at hcls
        rw [hcls, H.mk_out] at hmk; exact hmk.mp rfl
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hT', Flag.IsIso.trans ⟨⟨eHG, fun i ↦ by simp⟩⟩ hiso⟩
    · intro ι₁ _ ι₂ _ h
      exact Function.Embedding.ext fun i ↦ eHG.symm.injective (DFunLike.congr_fun h i)
    · intro ι₀ hι₀
      rcases (Finset.mem_filter.mp hι₀).2 with ⟨h₀, hiso₀⟩
      refine ⟨ι₀.trans eHG.toEquiv.toEmbedding, ?_, by ext i; simp⟩
      have hT : Flag.IsTypeEmbed σ G.out.graph (ι₀.trans eHG.toEquiv.toEmbedding) :=
        fun i j ↦ by simpa [eHG.map_adj_iff] using h₀ i j
      have hiso : (⟨G.out.graph, ι₀.trans eHG.toEquiv.toEmbedding, hT⟩ :
          Flag σ (Fin (0 + (k + (n + 1))))).IsIso H.out :=
        Flag.IsIso.trans (F₂ := (⟨H.out.graph, ι₀, h₀⟩ : Flag σ (Fin (k + (n + 1)))))
          ⟨⟨eHG.symm, fun i ↦ eHG.symm_apply_apply (ι₀ i)⟩⟩ hiso₀
      have hcls : cls (ι₀.trans eHG.toEquiv.toEmbedding) hT = H := by
        have hmk := Flag.toFlagClass_eq_mk_iff
          (⟨G.out.graph, ι₀.trans eHG.toEquiv.toEmbedding, hT⟩ :
            Flag σ (Fin (0 + (k + (n + 1))))) (by simp) H.out
        rw [H.mk_out] at hmk; exact hmk.mpr hiso
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hcls⟩
  have hprob : H.unlabelProb =
      (unlabelCount H.out : ℝ) / ((k + (n + 1)).descFactorial k : ℝ) := by
    conv_lhs => rw [← H.mk_out, FlagClass.unlabelProb_mk]
    rfl
  rw [Finset.sum_const, nsmul_eq_mul, hfiber_card, hprob]
  ring

/-- The unlabeling linear operator `unlabel : FlagAlg σ →ₗ[ℝ] FlagAlg emptyType` sending
`ofFlag F` to `F.unlabelProb • ofFlag F.unlabelClass`. -/
def unlabel : FlagAlg σ →ₗ[ℝ] FlagAlg emptyType :=
  FlagAlg.lift unlabelOfFlag unlabelOfFlag_chain_rule

/-- The unlabeling operator maps each generator `ofFlag F` to
`F.unlabelProb • ofFlag F.unlabelClass`. -/
@[simp]
theorem unlabel_ofFlag {n : ℕ} (F : FlagClass σ n) :
    unlabel (ofFlag F) = F.unlabelProb • ofFlag F.unlabelClass :=
  FlagAlg.lift_ofFlag unlabelOfFlag unlabelOfFlag_chain_rule F

/-- Uniqueness of the unlabeling operator `unlabel`: any `ℝ`-linear map
`FlagAlg σ →ₗ[ℝ] FlagAlg emptyType` agreeing with `F.unlabelProb • ofFlag F.unlabelClass` on
every generator `ofFlag F` equals `unlabel`. -/
theorem unlabel_unique (f : FlagAlg σ →ₗ[ℝ] FlagAlg emptyType)
    (hf : ∀ {n : ℕ} (F : FlagClass σ n),
      f (ofFlag F) = F.unlabelProb • ofFlag F.unlabelClass) :
    f = unlabel :=
  FlagAlg.linearMap_ext fun F ↦ (hf F).trans (unlabel_ofFlag F).symm

private lemma flagClass_cast_eq_mk_of_iso {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (F₁ : Flag σ (Fin (k + m₁))) (F₂ : Flag σ (Fin (k + m₂)))
    (hiso : F₁.IsIso F₂) : (h ▸ FlagClass.mk F₁) = FlagClass.mk F₂ := by
  subst h; exact FlagClass.sound hiso

/-- On the empty type `emptyType`, `unlabel` is the identity operator. -/
theorem unlabel_emptyType (f : FlagAlg emptyType) : unlabel f = f := by
  classical
  have h : (unlabel : FlagAlg emptyType →ₗ[ℝ] FlagAlg emptyType) = LinearMap.id := by
    refine FlagAlg.linearMap_ext fun {n} F ↦ ?_
    rw [unlabel_ofFlag, LinearMap.id_apply]
    refine FlagClass.ind (fun F ↦ ?_) F
    have hprob : (FlagClass.mk F).unlabelProb = 1 := by
      rw [FlagClass.unlabelProb_mk]
      unfold unlabelProb
      rw [unlabelCount_def]
      have huniq : Finset.univ.filter (fun ι : Fin 0 ↪ Fin (0 + n) ↦
          ∃ h : Flag.IsTypeEmbed emptyType F.graph ι,
            (⟨F.graph, ι, h⟩ : Flag emptyType (Fin (0 + n))).IsIso F) = Finset.univ := by
        refine Finset.filter_true_of_mem fun ι _ ↦ ?_
        have hT : Flag.IsTypeEmbed emptyType F.graph ι := fun i ↦ Fin.elim0 i
        exact ⟨hT, ⟨⟨SimpleGraph.Iso.refl, fun i ↦ Fin.elim0 i⟩⟩⟩
      rw [huniq, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_zero]
      simp
    have hiso : F.unlabelGraph.IsIso F :=
      ⟨⟨{ toEquiv := finCongr (Nat.zero_add (0 + n))
          map_rel_iff' := fun {a b} ↦ by simp [Flag.unlabelGraph] }, fun i ↦ Fin.elim0 i⟩⟩
    rw [hprob, one_smul, FlagClass.unlabelClass_mk,
      ← ofFlag_cast (Nat.zero_add n) (FlagClass.mk F.unlabelGraph),
      flagClass_cast_eq_mk_of_iso (Nat.zero_add n) F.unlabelGraph F hiso]
  exact DFunLike.congr_fun h f

/-- Concrete $k = 1$ unlabeling witness: the edge flag `edgeFlagOne` ($E_1$) has unlabeling
probability `1`. -/
theorem unlabelProb_edgeFlagOne : (FlagClass.mk edgeFlagOne).unlabelProb = 1 := by
  classical
  rw [FlagClass.unlabelProb_mk, unlabelProb_def, unlabelCount_def]
  have huniq : Finset.univ.filter (fun ι : Fin 1 ↪ Fin (1 + 1) ↦
      ∃ h : Flag.IsTypeEmbed singleVertexType edgeFlagOne.graph ι,
        (⟨edgeFlagOne.graph, ι, h⟩ :
          Flag singleVertexType (Fin (1 + 1))).IsIso edgeFlagOne) = Finset.univ := by
    refine Finset.filter_true_of_mem fun ι _ ↦ ?_
    have hT : Flag.IsTypeEmbed singleVertexType edgeFlagOne.graph ι := fun i j ↦ by
      rw [Subsingleton.elim i j]; simp
    refine ⟨hT, ⟨⟨{
      toEquiv := Equiv.swap (edgeFlagOne.embed 0) (ι 0)
      map_rel_iff' := fun {a b} ↦ by simp [edgeFlagOne_graph] }, fun i ↦ ?_⟩⟩⟩
    rw [Subsingleton.elim i 0]
    exact Equiv.swap_apply_right (edgeFlagOne.embed 0) (ι 0)
  rw [huniq, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_one]
  norm_num

/-- Concrete $k = 1$ unlabeling witness: the non-edge flag `nonEdgeFlagOne` ($\overline{E}_1$)
has unlabeling probability `1`. -/
theorem unlabelProb_nonEdgeFlagOne : (FlagClass.mk nonEdgeFlagOne).unlabelProb = 1 := by
  classical
  rw [FlagClass.unlabelProb_mk, unlabelProb_def, unlabelCount_def]
  have huniq : Finset.univ.filter (fun ι : Fin 1 ↪ Fin (1 + 1) ↦
      ∃ h : Flag.IsTypeEmbed singleVertexType nonEdgeFlagOne.graph ι,
        (⟨nonEdgeFlagOne.graph, ι, h⟩ :
          Flag singleVertexType (Fin (1 + 1))).IsIso nonEdgeFlagOne) = Finset.univ := by
    refine Finset.filter_true_of_mem fun ι _ ↦ ?_
    have hT : Flag.IsTypeEmbed singleVertexType nonEdgeFlagOne.graph ι := fun i j ↦ by
      rw [Subsingleton.elim i j]; simp
    refine ⟨hT, ⟨⟨{
      toEquiv := Equiv.swap (nonEdgeFlagOne.embed 0) (ι 0)
      map_rel_iff' := fun {a b} ↦ by simp [nonEdgeFlagOne_graph] }, fun i ↦ ?_⟩⟩⟩
    rw [Subsingleton.elim i 0]
    exact Equiv.swap_apply_right (nonEdgeFlagOne.embed 0) (ι 0)
  rw [huniq, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_one]
  norm_num

/-- Concrete fractional unlabeling witness: the isolated-root flag `isolatedRootFlag` ($R_1$)
has unlabeling probability `1 / 3`. -/
theorem unlabelProb_isolatedRootFlag :
    (FlagClass.mk isolatedRootFlag).unlabelProb = 1 / 3 := by
  classical
  rw [FlagClass.unlabelProb_mk, unlabelProb_def, unlabelCount_def]
  have hsing : Finset.univ.filter (fun ι : Fin 1 ↪ Fin (1 + 2) ↦
      ∃ h : Flag.IsTypeEmbed singleVertexType isolatedRootFlag.graph ι,
        (⟨isolatedRootFlag.graph, ι, h⟩ :
          Flag singleVertexType (Fin (1 + 2))).IsIso isolatedRootFlag) =
      {isolatedRootFlag.embed} := by
    ext ι
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨φ⟩⟩
      have himg : φ.toIso (ι 0) = 0 := by
        simpa [isolatedRootFlag_embed] using φ.map_embed 0
      have h0 : ι 0 = 0 := by
        rcases hι0 : ι 0 with ⟨_ | _ | _ | k, hk⟩
        · rfl
        · have h := φ.toIso.map_adj_iff.mpr isolatedRootFlag_adj_one_two
          rw [show (1 : Fin (1 + 2)) = ⟨1, by omega⟩ from rfl, ← hι0, himg] at h
          exact False.elim (isolatedRootFlag_not_adj_zero _ h)
        · have h := φ.toIso.map_adj_iff.mpr isolatedRootFlag_adj_one_two.symm
          rw [show (2 : Fin (1 + 2)) = ⟨2, by omega⟩ from rfl, ← hι0, himg] at h
          exact False.elim (isolatedRootFlag_not_adj_zero _ h)
        · omega
      ext i
      rw [Subsingleton.elim i 0, h0, isolatedRootFlag_embed]
    · rintro rfl
      exact ⟨isolatedRootFlag.map_adj_iff, Flag.IsIso.refl isolatedRootFlag⟩
  rw [hsing, Finset.card_singleton, Nat.descFactorial_one]
  norm_num

end Unlabel

end FlagAlgebra
