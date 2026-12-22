module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Graph H-Factors, Complete-Graph Divisibility, and Subfactor Embeddings

This module develops reusable graph $H$-factor theory on `SimpleGraph`, the equivalence between
$K_2$-factors and $1$-factors on arbitrary vertex types, finite copy decompositions and counting
identities, the complete-graph divisibility characterization for existence of $H$-factors,
subfactor embeddings into disjoint unions of complete copies via within-copy permutations, and
connected-component characterizations for clique factors.

## Main declarations

- **Graph $H$-factors**: `SimpleGraph.IsSpanningHFactor`, `SimpleGraph.HasHFactor`,
  `SimpleGraph.isSpanningHFactor_def`, `SimpleGraph.isSpanningHFactor_iff`,
  `SimpleGraph.IsSpanningHFactor.le`,
  `SimpleGraph.IsSpanningHFactor.mono_graph`, `SimpleGraph.IsSpanningHFactor.of_le_top`,
  `SimpleGraph.isSpanningHFactor_bot_of_isEmpty`, `SimpleGraph.IsSpanningHFactor.congr`,
  `SimpleGraph.IsSpanningHFactor.map_perm`, `SimpleGraph.IsSpanningHFactor.map_swap`,
  `SimpleGraph.hasHFactor_def`, `SimpleGraph.hasHFactor_iff`,
  `SimpleGraph.HasHFactor.mono_graph`, `SimpleGraph.Iso.hasHFactor_iff`.
- **Bridge to $1$-factors**: `SimpleGraph.isSpanningHFactor_fin_two_iff_isKFactor_one`,
  `SimpleGraph.isSpanningHFactor_top_fin_two_iff_isKFactor_one`.
- **Finite counting & complete-graph existence**:
  `SimpleGraph.IsSpanningHFactor.exists_finset_copies`,
  `SimpleGraph.card_mul_card_eq_of_hFactor_witness`, `SimpleGraph.IsSpanningHFactor.card_dvd_card`,
  `SimpleGraph.HasHFactor.card_dvd_card`, `SimpleGraph.edgeFinset_eq_biUnion_of_hFactor_witness`,
  `SimpleGraph.card_edgeFinset_eq_of_hFactor_witness`,
  `SimpleGraph.ncard_edgeSet_eq_of_isSpanningHFactor`,
  `SimpleGraph.sum_edgeFinset_eq_of_hFactor_witness`, `SimpleGraph.hasHFactor_top_prod`,
  `SimpleGraph.hasHFactor_top_of_card_mul_eq`, `SimpleGraph.hasHFactor_top_iff_card_dvd_card`.
- **Subfactor embeddings**: `SimpleGraph.subfactorGraph`, `SimpleGraph.subfactorGraph_def`,
  `SimpleGraph.subfactorGraph_adj`, `SimpleGraph.subfactorGraph_bot`,
  `SimpleGraph.subfactorGraph_empty`, `SimpleGraph.subfactorGraph_mono`,
  `SimpleGraph.isSpanningHFactor_subfactorGraph`, `SimpleGraph.subfactorGraph_le`,
  `SimpleGraph.sum_edgeFinset_subfactorGraph`.
- **Clique-factor components & witnesses**: `SimpleGraph.adj_iff_of_top_hFactor_witness`,
  `SimpleGraph.reachable_iff_of_top_hFactor_witness`,
  `SimpleGraph.support_eq_univ_of_top_fin_isSpanningHFactor`,
  `SimpleGraph.witness_hasHFactor_top_fin_four_fin_two`,
  `SimpleGraph.witness_not_hasHFactor_top_fin_three_fin_two`.

## References

* Agnijo Banerjee, Lawrence Hollom, *Uniformly balanced $H$-factors in multicoloured complete
  graphs*, arXiv:2601.18789 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

section HFactor

variable {V W : Type*}

/-- A spanning subgraph `F : SimpleGraph V` is an **`H`-factor** of `G : SimpleGraph V` (for a
pattern graph `H : SimpleGraph W`) if `F ≤ G` and there exists a set `S` of copies of `H` in `G`
whose vertex ranges partition `V` and whose mapped graphs have supremum `F`. -/
def IsSpanningHFactor (G F : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  F ≤ G ∧ ∃ S : Set (H.Copy G),
    S.Pairwise (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)) ∧
    (⋃ f ∈ S, Set.range f) = Set.univ ∧ F = ⨆ f ∈ S, H.map f.toEmbedding

/-- Definitional expansion of `SimpleGraph.IsSpanningHFactor`. -/
theorem isSpanningHFactor_def (G F : SimpleGraph V) (H : SimpleGraph W) :
    G.IsSpanningHFactor F H = (F ≤ G ∧ ∃ S : Set (H.Copy G),
      S.Pairwise (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)) ∧
      (⋃ f ∈ S, Set.range f) = Set.univ ∧ F = ⨆ f ∈ S, H.map f.toEmbedding) := by rfl

/-- Logical characterization of `SimpleGraph.IsSpanningHFactor`. -/
@[simp, grind =]
theorem isSpanningHFactor_iff {G F : SimpleGraph V} {H : SimpleGraph W} :
    G.IsSpanningHFactor F H ↔ F ≤ G ∧ ∃ S : Set (H.Copy G),
      S.Pairwise (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)) ∧
      (⋃ f ∈ S, Set.range f) = Set.univ ∧ F = ⨆ f ∈ S, H.map f.toEmbedding := by rfl

/-- An `H`-factor `F` of `G` is a spanning subgraph (`F ≤ G`). -/
theorem IsSpanningHFactor.le {G F : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsSpanningHFactor F H) : F ≤ G :=
  h.1

private def copyCompEmbedding {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (e : G₁ →g G₂) (he : Injective e) (f : H.Copy G₁) : H.Copy G₂ :=
  ⟨e.comp f.toHom, he.comp f.injective⟩

private lemma copyCompEmbedding_coe {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : SimpleGraph W} (e : G₁ →g G₂) (he : Injective e) (f : H.Copy G₁) :
    ⇑(copyCompEmbedding e he f) = e ∘ f := rfl

/-- Monotonicity of `SimpleGraph.IsSpanningHFactor` in the ambient graph: any `H`-factor of `G` is
also an `H`-factor of any supergraph `G' ≥ G`. -/
theorem IsSpanningHFactor.mono_graph {G G' F : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsSpanningHFactor F H) (hGG' : G ≤ G') : G'.IsSpanningHFactor F H := by
  obtain ⟨hFG, S, hpair, hcov, hF⟩ := h
  refine ⟨hFG.trans hGG', (fun f : H.Copy G ↦ (Copy.ofLE G G' hGG').comp f) '' S, ?_, ?_, ?_⟩
  · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne
    simpa [Copy.coe_comp] using hpair hf₁ hf₂ (fun heq ↦ hne (congrArg _ heq))
  · ext v
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨f, hf, hvf⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ v)
    exact ⟨(Copy.ofLE G G' hGG').comp f, ⟨f, hf, rfl⟩, by simpa [Copy.coe_comp] using hvf⟩
  · rw [hF]; ext u v
    simp only [iSup_adj, Set.mem_image]
    exact ⟨fun ⟨f, hf, hadj⟩ ↦ ⟨(Copy.ofLE G G' hGG').comp f, ⟨f, hf, rfl⟩,
        by simpa [Copy.toEmbedding, Copy.coe_comp] using hadj⟩,
      fun ⟨_, ⟨f, hf, rfl⟩, hadj⟩ ↦ ⟨f, hf,
        by simpa [Copy.toEmbedding, Copy.coe_comp] using hadj⟩⟩

/-- Every `H`-factor of `G` is an `H`-factor of the complete graph `⊤`. -/
theorem IsSpanningHFactor.of_le_top {G F : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsSpanningHFactor F H) : (⊤ : SimpleGraph V).IsSpanningHFactor F H := h.mono_graph le_top

/-- On an empty vertex type, the edgeless graph `⊥` is vacuously an `H`-factor of every graph `G`
(with the empty copy family). -/
theorem isSpanningHFactor_bot_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsSpanningHFactor ⊥ H :=
  ⟨bot_le, ∅, Set.pairwise_empty _, Set.ext isEmptyElim, Subsingleton.elim _ _⟩

/-- Transporting an `H`-factor along a graph isomorphism `e : G ≃g G'`. -/
theorem IsSpanningHFactor.congr {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {F : SimpleGraph V} {H : SimpleGraph W} (h : G.IsSpanningHFactor F H) (e : G ≃g G') :
    G'.IsSpanningHFactor (F.map e.toEquiv.toEmbedding) H := by
  obtain ⟨hFG, S, hpair, hcov, hF⟩ := h
  let lift : H.Copy G → H.Copy G' := copyCompEmbedding e.toHom e.injective
  have hle : F.map e.toEquiv.toEmbedding ≤ G' := fun x y hxy ↦ by
    obtain ⟨u, v, huv, rfl, rfl⟩ := (F.map_adj e.toEquiv.toEmbedding x y).mp hxy
    exact e.map_adj_iff.mpr (hFG huv)
  refine ⟨hle, lift '' S, ?_, ?_, ?_⟩
  · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne
    have hdisj := hpair hf₁ hf₂ (fun heq ↦ hne (congrArg lift heq))
    have hr (f : H.Copy G) : Set.range (lift f) = e '' Set.range f := by
      ext y; simp [lift, copyCompEmbedding_coe, Set.mem_range]
    rw [hr f₁, hr f₂]; exact Set.disjoint_image_of_injective e.injective hdisj
  · ext w; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := e.surjective w
    obtain ⟨f, hf, x, hfx⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ v)
    exact ⟨lift f, ⟨f, hf, rfl⟩, x, by simp [lift, copyCompEmbedding_coe, hfx]⟩
  · ext x y
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    change (F.map e.toEquiv.toEmbedding).Adj
      (e.toEquiv.toEmbedding u) (e.toEquiv.toEmbedding v) ↔ _
    rw [map_adj_apply, hF]; simp only [iSup_adj, Set.mem_image, map_adj]
    exact ⟨fun ⟨f, hf, a, b, hab, ha, hb⟩ ↦
        ⟨lift f, ⟨f, hf, rfl⟩, a, b, hab, congrArg e ha, congrArg e hb⟩,
      fun ⟨_, ⟨f, hf, rfl⟩, a, b, hab, ha, hb⟩ ↦
        ⟨f, hf, a, b, hab, e.injective ha, e.injective hb⟩⟩

/-- Permuting the vertex set preserves `H`-factors of the complete graph `⊤`. -/
theorem IsSpanningHFactor.map_perm {F : SimpleGraph V} {H : SimpleGraph W}
    (h : (⊤ : SimpleGraph V).IsSpanningHFactor F H) (σ : Equiv.Perm V) :
    (⊤ : SimpleGraph V).IsSpanningHFactor (F.map σ.toEmbedding) H := h.congr (Iso.completeGraph σ)

/-- Swapping two vertices preserves `H`-factors of the complete graph `⊤`. -/
theorem IsSpanningHFactor.map_swap {F : SimpleGraph V} {H : SimpleGraph W}
    (h : (⊤ : SimpleGraph V).IsSpanningHFactor F H) [DecidableEq V] (u v : V) :
    (⊤ : SimpleGraph V).IsSpanningHFactor (F.map (Equiv.swap u v).toEmbedding) H :=
  h.map_perm (Equiv.swap u v)

/-- A simple graph `G` **has an `H`-factor** if it admits a spanning subgraph `F` with
`G.IsSpanningHFactor F H`. -/
def HasHFactor (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ F : SimpleGraph V, G.IsSpanningHFactor F H

/-- Definitional expansion of `SimpleGraph.HasHFactor`. -/
theorem hasHFactor_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasHFactor H = ∃ F : SimpleGraph V, G.IsSpanningHFactor F H := by rfl

/-- Logical characterization of `SimpleGraph.HasHFactor`. -/
@[simp, grind =]
theorem hasHFactor_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.HasHFactor H ↔ ∃ F : SimpleGraph V, G.IsSpanningHFactor F H := by rfl

/-- Monotonicity of `SimpleGraph.HasHFactor` in the ambient graph `G ≤ G'`. -/
theorem HasHFactor.mono_graph {G G' : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HasHFactor H) (hGG' : G ≤ G') : G'.HasHFactor H :=
  let ⟨F, hF⟩ := h; ⟨F, hF.mono_graph hGG'⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasHFactor`. -/
theorem Iso.hasHFactor_iff {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} (e : G ≃g G') : G.HasHFactor H ↔ G'.HasHFactor H :=
  ⟨fun ⟨_, hF⟩ ↦ ⟨_, hF.congr e⟩, fun ⟨_, hF'⟩ ↦ ⟨_, hF'.congr e.symm⟩⟩

end HFactor

section K2FactorBridge

variable {V : Type*}

private def oneFactorSetoid {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ) :
    Setoid V where
  r u v := u = v ∨ μ u = v
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro u v (rfl | h)
        · exact Or.inl rfl
        · exact Or.inr (by rw [← h, hμ.apply_apply])
      trans := by
        rintro u v w (rfl | huv) (rfl | hvw)
        · exact Or.inl rfl
        · exact Or.inr hvw
        · exact Or.inr huv
        · exact Or.inl (by rw [← hvw, ← huv, hμ.apply_apply]) }

private noncomputable def oneFactorClassCopy {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ)
    (q : Quotient (oneFactorSetoid hμ)) : (⊤ : SimpleGraph (Fin 2)).Copy G :=
  let v := Quotient.out q
  { toHom :=
      { toFun := fun i ↦ if i = 0 then v else μ v
        map_rel' := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hμ.adj v
          · exact (hμ.adj v).symm
          · exact absurd rfl hij }
    injective' := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij.symm (hμ.ne v)
      · exact absurd hij (hμ.ne v)
      · rfl }

private lemma oneFactorClassCopy_zero {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ)
    (q : Quotient (oneFactorSetoid hμ)) : oneFactorClassCopy hμ q 0 = Quotient.out q := rfl

private lemma oneFactorClassCopy_one {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ)
    (q : Quotient (oneFactorSetoid hμ)) : oneFactorClassCopy hμ q 1 = μ (Quotient.out q) := rfl

private lemma oneFactorClassCopy_mem_range {G : SimpleGraph V} {μ : V → V} (hμ : G.IsOneFactor μ)
    (q : Quotient (oneFactorSetoid hμ)) (w : V) :
    w ∈ Set.range (oneFactorClassCopy hμ q) ↔ Quotient.mk (oneFactorSetoid hμ) w = q := by
  let v := Quotient.out q
  have hvq : Quotient.mk (oneFactorSetoid hμ) v = q := Quotient.out_eq q
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = 0
    · exact hi ▸ hvq
    · have hi1 : i = 1 := Fin.ext (by omega)
      rw [hi1, oneFactorClassCopy_one]
      exact (Quotient.sound (Or.inr (hμ.apply_apply v))).trans hvq
  · intro hw
    rcases Quotient.exact (hvq.trans hw.symm) with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- On any vertex type `V` (finite or infinite), a spanning subgraph `F` is a `K₂`-factor of `G`
(`G.IsSpanningHFactor F (⊤ : SimpleGraph (Fin 2))`) if and only if `F` is a `1`-factor of `G`
(`G.IsKFactor F 1`). -/
theorem isSpanningHFactor_fin_two_iff_isKFactor_one {G F : SimpleGraph V} :
    G.IsSpanningHFactor F (⊤ : SimpleGraph (Fin 2)) ↔ G.IsKFactor F 1 := by
  classical
  constructor
  · rintro ⟨hFG, S, hpair, hcov, rfl⟩
    rw [isKFactor_iff]
    refine ⟨hFG, fun v ↦ ?_⟩
    obtain ⟨f, hfS, i, rfl⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ v)
    let j : Fin 2 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    have hns : (⨆ f' ∈ S, (⊤ : SimpleGraph (Fin 2)).map f'.toEmbedding).neighborSet (f i) =
        {f j} := by
      ext w
      simp only [mem_neighborSet, iSup_adj, map_adj, top_adj, ne_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨f', hf'S, x, y, hxy, hfx, rfl⟩
        have hff' : f = f' := by
          by_contra hne
          exact Set.disjoint_left.mp (hpair hfS hf'S hne) ⟨i, rfl⟩ ⟨x, hfx⟩
        subst hff'
        have hxi : x = i := f.injective hfx
        have hyj : y = j := by rw [hxi] at hxy; fin_cases i <;> fin_cases y <;> simp_all [j]
        rw [hyj]; rfl
      · rintro rfl; exact ⟨f, hfS, i, j, hij, rfl, rfl⟩
    simp [hns]
  · intro hK
    obtain ⟨μ, hμ, rfl⟩ := isKFactor_one_iff_exists_isOneFactor.mp hK
    refine ⟨hμ.isKFactor_toSimpleGraph.le, Set.range (oneFactorClassCopy hμ), ?_, ?_, ?_⟩
    · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      rw [oneFactorClassCopy_mem_range] at hw₁ hw₂
      exact hne (congrArg (oneFactorClassCopy hμ) (hw₁.symm.trans hw₂))
    · ext w
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨oneFactorClassCopy hμ (Quotient.mk (oneFactorSetoid hμ) w),
        ⟨Quotient.mk (oneFactorSetoid hμ) w, rfl⟩,
        (oneFactorClassCopy_mem_range hμ _ w).mpr rfl⟩
    · ext x y
      simp only [IsOneFactor.toSimpleGraph_adj, iSup_adj, Set.mem_range, map_adj, top_adj, ne_eq]
      constructor
      · intro hxy
        let q := Quotient.mk (oneFactorSetoid hμ) x
        refine ⟨oneFactorClassCopy hμ q, ⟨q, rfl⟩, ?_⟩
        rcases Quotient.exact (Quotient.out_eq q) with hq | hq
        · exact ⟨0, 1, by decide, (oneFactorClassCopy_zero hμ q).trans hq,
            (oneFactorClassCopy_one hμ q).trans (by rw [hq, hxy])⟩
        · exact ⟨1, 0, by decide, (oneFactorClassCopy_one hμ q).trans hq,
            (oneFactorClassCopy_zero hμ q).trans (by rw [← hxy, ← hq, hμ.apply_apply])⟩
      · rintro ⟨_, ⟨q, rfl⟩, i, j, hij, hx, hy⟩
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · rw [← (oneFactorClassCopy_zero hμ q).symm.trans hx,
            ← (oneFactorClassCopy_one hμ q).symm.trans hy]
        · rw [← (oneFactorClassCopy_one hμ q).symm.trans hx,
            ← (oneFactorClassCopy_zero hμ q).symm.trans hy, hμ.apply_apply]
        · exact absurd rfl hij

/-- Specialization of `SimpleGraph.isSpanningHFactor_fin_two_iff_isKFactor_one` to the complete
graph `⊤`. -/
theorem isSpanningHFactor_top_fin_two_iff_isKFactor_one {F : SimpleGraph V} :
    (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin 2)) ↔
      (⊤ : SimpleGraph V).IsKFactor F 1 :=
  isSpanningHFactor_fin_two_iff_isKFactor_one

end K2FactorBridge

section FiniteHFactor

variable {V W : Type*}

private lemma pairwise_disjoint_image_edgeFinset_of_pairwise_disjoint_range
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableEq V] [Fintype H.edgeSet]
    {S : Finset (H.Copy G)}
    (hpair : (S : Set (H.Copy G)).Pairwise (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂))) :
    (S : Set (H.Copy G)).Pairwise
      (fun f₁ f₂ ↦ Disjoint (H.edgeFinset.image (Sym2.map f₁))
        (H.edgeFinset.image (Sym2.map f₂))) := by
  intro f₁ hf₁ f₂ hf₂ hne
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.mp he₁
  obtain ⟨e₂, -, heq⟩ := Finset.mem_image.mp he₂
  induction e₁ using Sym2.ind with | _ x₁ y₁
  induction e₂ using Sym2.ind with | _ x₂ y₂
  have hmem : f₁ x₁ ∈ s(f₂ x₂, f₂ y₂) := by
    rw [← Sym2.map_mk f₂, heq, Sym2.map_mk]; exact Sym2.mem_mk_left _ _
  rcases Sym2.mem_iff.mp hmem with h | h
  · exact Set.disjoint_left.mp (hpair hf₁ hf₂ hne) ⟨x₁, rfl⟩ ⟨x₂, h.symm⟩
  · exact Set.disjoint_left.mp (hpair hf₁ hf₂ hne) ⟨x₁, rfl⟩ ⟨y₂, h.symm⟩

/-- Any `H`-factor of a finite graph admits a `Finset` witness of pairwise vertex-disjoint copies
covering every vertex uniquely and summing to `F`. -/
theorem IsSpanningHFactor.exists_finset_copies [Finite V] [Finite W]
    {G F : SimpleGraph V} {H : SimpleGraph W} (h : G.IsSpanningHFactor F H) :
    ∃ S : Finset (H.Copy G),
      (S : Set (H.Copy G)).Pairwise (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)) ∧
      (∀ v : V, ∃! f ∈ S, v ∈ Set.range f) ∧
      F = ⨆ f ∈ S, H.map f.toEmbedding := by
  classical
  have : Finite (H.Copy G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  obtain ⟨_, S, hpair, hcov, hF⟩ := h
  let Sf : Finset (H.Copy G) := (Set.toFinite S).toFinset
  have hmem : ∀ f : H.Copy G, f ∈ Sf ↔ f ∈ S := fun f ↦ Set.Finite.mem_toFinset _
  refine ⟨Sf, fun f₁ hf₁ f₂ hf₂ hne ↦ hpair ((hmem f₁).mp hf₁) ((hmem f₂).mp hf₂) hne, ?_, ?_⟩
  · intro v
    obtain ⟨f, hf, hvf⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ v)
    refine ⟨f, ⟨(hmem f).mpr hf, hvf⟩, fun f' ⟨hf', hvf'⟩ ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hpair ((hmem f').mp hf') hf hne) hvf' hvf
  · rw [hF]; ext u v; simp [hmem]

/-- Counting vertices across a pairwise vertex-disjoint covering copy family `S`:
`#S * Fintype.card W = Fintype.card V`. -/
theorem card_mul_card_eq_of_hFactor_witness [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset (H.Copy G)}
    (hpair : (S : Set (H.Copy G)).Pairwise (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (hcov : ∀ v : V, ∃ f ∈ S, v ∈ Set.range f) :
    #S * Fintype.card W = Fintype.card V := by
  classical
  let img : H.Copy G → Finset V := fun f ↦ Finset.univ.image f
  have hbi : S.biUnion img = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, img, Finset.mem_image, true_and]
    obtain ⟨f, hf, w, rfl⟩ := hcov v
    exact ⟨f, hf, w, rfl⟩
  have hdisj : (S : Set (H.Copy G)).Pairwise (fun f₁ f₂ ↦ Disjoint (img f₁) (img f₂)) := by
    intro f₁ hf₁ f₂ hf₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [img, Finset.mem_image, Finset.mem_univ, true_and] at hv₁ hv₂
    exact Set.disjoint_left.mp (hpair hf₁ hf₂ hne) hv₁ hv₂
  have hcard : Fintype.card V = ∑ f ∈ S, #(img f) := by
    rw [← Finset.card_univ, ← hbi, Finset.card_biUnion hdisj]
  have heach : ∀ f ∈ S, #(img f) = Fintype.card W := fun f _ ↦ by
    dsimp [img]
    rw [Finset.card_image_of_injective _ (show Injective f from f.injective), Finset.card_univ]
  rw [hcard, Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]

/-- The pattern vertex cardinality divides the host vertex cardinality when
`G.IsSpanningHFactor F H`. -/
theorem IsSpanningHFactor.card_dvd_card [Fintype V] [Fintype W]
    {G F : SimpleGraph V} {H : SimpleGraph W} (h : G.IsSpanningHFactor F H) :
    Fintype.card W ∣ Fintype.card V := by
  obtain ⟨S, hpair, hcov, -⟩ := h.exists_finset_copies
  exact ⟨#S, (card_mul_card_eq_of_hFactor_witness hpair fun v ↦ (hcov v).exists).symm.trans
    (Nat.mul_comm _ _)⟩

/-- The pattern vertex cardinality divides the host vertex cardinality whenever `G.HasHFactor H`. -/
theorem HasHFactor.card_dvd_card [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.HasHFactor H) :
    Fintype.card W ∣ Fintype.card V :=
  let ⟨_, hF⟩ := h
  hF.card_dvd_card

/-- Expressing `F.edgeFinset` as the `Finset.biUnion` of copy edge images for an `H`-factor
witness `S`. -/
theorem edgeFinset_eq_biUnion_of_hFactor_witness [DecidableEq V]
    {G F : SimpleGraph V} {H : SimpleGraph W} [Fintype F.edgeSet] [Fintype H.edgeSet]
    {S : Finset (H.Copy G)} (hF : F = ⨆ f ∈ S, H.map f.toEmbedding) :
    F.edgeFinset = S.biUnion (fun f ↦ H.edgeFinset.image (Sym2.map f)) := by
  ext e
  induction e using Sym2.ind with | _ u v
  rw [mem_edgeFinset, mem_edgeSet, hF, Finset.mem_biUnion]
  simp only [iSup_adj, map_adj, Finset.mem_image, mem_edgeFinset]
  constructor
  · rintro ⟨f, hf, x, y, hxy, rfl, rfl⟩
    exact ⟨f, hf, s(x, y), hxy, rfl⟩
  · rintro ⟨f, hf, e', he', heq⟩
    induction e' using Sym2.ind with | _ x y
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨f, hf, x, y, he', rfl, rfl⟩
    · exact ⟨f, hf, y, x, he'.symm, rfl, rfl⟩

/-- Counting edges across a pairwise vertex-disjoint copy witness `S` for `F`:
`#F.edgeFinset = #S * #H.edgeFinset`. -/
theorem card_edgeFinset_eq_of_hFactor_witness
    {G F : SimpleGraph V} {H : SimpleGraph W} [Fintype F.edgeSet] [Fintype H.edgeSet]
    {S : Finset (H.Copy G)}
    (hpair : (S : Set (H.Copy G)).Pairwise (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (hF : F = ⨆ f ∈ S, H.map f.toEmbedding) :
    #F.edgeFinset = #S * #H.edgeFinset := by
  classical
  rw [edgeFinset_eq_biUnion_of_hFactor_witness hF,
    Finset.card_biUnion (pairwise_disjoint_image_edgeFinset_of_pairwise_disjoint_range hpair)]
  have heach : ∀ f ∈ S, #(H.edgeFinset.image (Sym2.map f)) = #H.edgeFinset := fun f _ ↦
    Finset.card_image_of_injective _ (Sym2.map.injective f.injective)
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]

/-- Edge-count identity for any `H`-factor `F` of `G` on finite vertex types:
`F.edgeSet.ncard = (Fintype.card V / Fintype.card W) * H.edgeSet.ncard`. -/
theorem ncard_edgeSet_eq_of_isSpanningHFactor [Fintype V] [Fintype W]
    {G F : SimpleGraph V} {H : SimpleGraph W} (h : G.IsSpanningHFactor F H) :
    F.edgeSet.ncard = (Fintype.card V / Fintype.card W) * H.edgeSet.ncard := by
  classical
  obtain ⟨S, hpair, hcov, hF⟩ := h.exists_finset_copies
  rw [← coe_edgeFinset (G := F), Set.ncard_coe_finset,
    ← coe_edgeFinset (G := H), Set.ncard_coe_finset,
    card_edgeFinset_eq_of_hFactor_witness hpair hF]
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW0 | hWpos
  · have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW0
    simp [Subsingleton.elim H ⊥]
  · rw [Nat.eq_div_of_mul_eq_left hWpos.ne'
      (card_mul_card_eq_of_hFactor_witness hpair fun v ↦ (hcov v).exists)]

/-- Summing a function `φ : Sym2 V → M` over `F.edgeFinset` decomposes across a pairwise
vertex-disjoint copy witness `S`. -/
theorem sum_edgeFinset_eq_of_hFactor_witness {M : Type*} [AddCommMonoid M]
    {G F : SimpleGraph V} {H : SimpleGraph W} [Fintype F.edgeSet] [Fintype H.edgeSet]
    {S : Finset (H.Copy G)}
    (hpair : (S : Set (H.Copy G)).Pairwise (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (hF : F = ⨆ f ∈ S, H.map f.toEmbedding) (φ : Sym2 V → M) :
    ∑ e ∈ F.edgeFinset, φ e = ∑ f ∈ S, ∑ e ∈ H.edgeFinset, φ (Sym2.map f e) := by
  classical
  rw [edgeFinset_eq_biUnion_of_hFactor_witness hF,
    Finset.sum_biUnion (pairwise_disjoint_image_edgeFinset_of_pairwise_disjoint_range hpair)]
  exact Finset.sum_congr rfl fun f _ ↦
    Finset.sum_image fun _ _ _ _ heq ↦ Sym2.map.injective f.injective heq

private def prodCopy {ι W : Type*} (H : SimpleGraph W) (i : ι) :
    H.Copy (⊤ : SimpleGraph (ι × W)) where
  toHom := { toFun := fun w ↦ (i, w), map_rel' := fun hxy ↦ by simp [hxy.ne] }
  injective' := Prod.mk_right_injective i

/-- On a product vertex type `ι × W`, the complete graph `⊤` admits an `H`-factor by embedding a
copy of `H` onto each fiber `{i} × W`. -/
theorem hasHFactor_top_prod (ι : Type*) {W : Type*} (H : SimpleGraph W) :
    (⊤ : SimpleGraph (ι × W)).HasHFactor H := by
  let S : Set (H.Copy (⊤ : SimpleGraph (ι × W))) := Set.range (prodCopy H)
  refine ⟨⨆ f ∈ S, H.map f.toEmbedding, le_top, S, ?_, ?_, rfl⟩
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, rfl⟩ ⟨w₂, heq⟩
    exact hne (congrArg (prodCopy H) (congrArg Prod.fst heq).symm)
  · ext ⟨i, w⟩
    simp only [Set.mem_iUnion, S, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨prodCopy H i, ⟨i, rfl⟩, w, rfl⟩

/-- If `Fintype.card V = n * Fintype.card W`, then the complete graph `⊤` on `V` has an
`H`-factor. -/
theorem hasHFactor_top_of_card_mul_eq [Fintype V] [Fintype W] {n : ℕ}
    (H : SimpleGraph W) (hcard : Fintype.card V = n * Fintype.card W) :
    (⊤ : SimpleGraph V).HasHFactor H := by
  have heq : Fintype.card (Fin n × W) = Fintype.card V := by simp [hcard]
  exact (Iso.completeGraph (Fintype.equivOfCardEq heq)).hasHFactor_iff.mp
    (hasHFactor_top_prod (Fin n) H)

/-- On finite vertex types, the complete graph `⊤` on `V` admits an `H`-factor if and only if
`Fintype.card W ∣ Fintype.card V`. -/
theorem hasHFactor_top_iff_card_dvd_card [Fintype V] [Fintype W] (H : SimpleGraph W) :
    (⊤ : SimpleGraph V).HasHFactor H ↔ Fintype.card W ∣ Fintype.card V :=
  ⟨HasHFactor.card_dvd_card, fun ⟨n, hn⟩ ↦
    hasHFactor_top_of_card_mul_eq (n := n) H (hn.trans (Nat.mul_comm _ n))⟩

end FiniteHFactor

section Subfactor

variable {V W : Type*}

/-- Given a finite set `S` of complete-graph copies `(⊤ : SimpleGraph W).Copy G`, a family of
within-copy vertex permutations `σ : S → Equiv.Perm W`, and a pattern graph `H : SimpleGraph W`,
`subfactorGraph S σ H` embeds `H` inside each copy `f ∈ S` via `f ∘ σ f`. -/
def subfactorGraph {G : SimpleGraph V}
    (S : Finset ((⊤ : SimpleGraph W).Copy G))
    (σ : S → Equiv.Perm W) (H : SimpleGraph W) : SimpleGraph V :=
  ⨆ f : S, H.map ((σ f).toEmbedding.trans f.val.toEmbedding)

/-- Definitional expansion of `SimpleGraph.subfactorGraph`. -/
theorem subfactorGraph_def {G : SimpleGraph V}
    (S : Finset ((⊤ : SimpleGraph W).Copy G))
    (σ : S → Equiv.Perm W) (H : SimpleGraph W) :
    subfactorGraph S σ H = ⨆ f : S, H.map ((σ f).toEmbedding.trans f.val.toEmbedding) := by rfl

/-- Adjacency characterization for `SimpleGraph.subfactorGraph`. -/
@[simp]
theorem subfactorGraph_adj {G : SimpleGraph V}
    (S : Finset ((⊤ : SimpleGraph W).Copy G))
    (σ : S → Equiv.Perm W) (H : SimpleGraph W) (u v : V) :
    (subfactorGraph S σ H).Adj u v ↔
      ∃ f : S, ∃ x y : W, H.Adj x y ∧ f.val (σ f x) = u ∧ f.val (σ f y) = v := by
  simp_rw [subfactorGraph_def, iSup_adj, map_adj]; simp [Copy.toEmbedding]

/-- `subfactorGraph` of the edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem subfactorGraph_bot {G : SimpleGraph V}
    (S : Finset ((⊤ : SimpleGraph W).Copy G)) (σ : S → Equiv.Perm W) :
    subfactorGraph S σ (⊥ : SimpleGraph W) = ⊥ := by ext u v; simp

/-- `subfactorGraph` over an empty copy family is `⊥`. -/
@[simp]
theorem subfactorGraph_empty {G : SimpleGraph V}
    (σ : (∅ : Finset ((⊤ : SimpleGraph W).Copy G)) → Equiv.Perm W) (H : SimpleGraph W) :
    subfactorGraph (∅ : Finset ((⊤ : SimpleGraph W).Copy G)) σ H = ⊥ := by ext u v; simp

/-- Monotonicity of `SimpleGraph.subfactorGraph` in the pattern graph `H`. -/
theorem subfactorGraph_mono {G : SimpleGraph V}
    (S : Finset ((⊤ : SimpleGraph W).Copy G)) (σ : S → Equiv.Perm W)
    {H₁ H₂ : SimpleGraph W} (hH : H₁ ≤ H₂) :
    subfactorGraph S σ H₁ ≤ subfactorGraph S σ H₂ := by
  intro u v huv; rw [subfactorGraph_adj] at huv ⊢
  obtain ⟨f, x, y, hxy, rfl, rfl⟩ := huv; exact ⟨f, x, y, hH hxy, rfl, rfl⟩

private def subfactorCopy {G : SimpleGraph V} {S : Finset ((⊤ : SimpleGraph W).Copy G)}
    (σ : S → Equiv.Perm W) (H : SimpleGraph W) (f : S) : H.Copy G where
  toHom :=
    { toFun := fun w ↦ f.val (σ f w)
      map_rel' := fun hxy ↦ f.val.toHom.map_adj ((σ f).injective.ne hxy.ne) }
  injective' := f.val.injective.comp (σ f).injective

private lemma subfactorCopy_range {G : SimpleGraph V} {S : Finset ((⊤ : SimpleGraph W).Copy G)}
    (σ : S → Equiv.Perm W) (H : SimpleGraph W) (f : S) :
    Set.range (subfactorCopy σ H f) = Set.range f.val := by
  ext v
  exact ⟨fun ⟨w, h⟩ ↦ ⟨σ f w, h⟩, fun ⟨w, h⟩ ↦ ⟨(σ f).symm w, by simp [subfactorCopy, h]⟩⟩

private lemma subfactorCopy_pairwise {G : SimpleGraph V}
    {S : Finset ((⊤ : SimpleGraph W).Copy G)}
    (hpair : (S : Set ((⊤ : SimpleGraph W).Copy G)).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (σ : S → Equiv.Perm W) (H : SimpleGraph W) :
    (Set.range (subfactorCopy σ H)).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)) := by
  rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩ hne
  rw [subfactorCopy_range, subfactorCopy_range]
  exact hpair f₁.property f₂.property (fun h ↦ hne (congrArg (subfactorCopy σ H) (Subtype.ext h)))

private lemma subfactorGraph_eq_biSup {G : SimpleGraph V}
    (S : Finset ((⊤ : SimpleGraph W).Copy G)) (σ : S → Equiv.Perm W) (H : SimpleGraph W) :
    subfactorGraph S σ H = ⨆ f ∈ Set.range (subfactorCopy σ H), H.map f.toEmbedding := by
  ext u v; rw [subfactorGraph_adj]; simp only [iSup_adj, Set.mem_range, map_adj]
  exact ⟨fun ⟨f, x, y, hxy, hu, hv⟩ ↦ ⟨subfactorCopy σ H f, ⟨f, rfl⟩, x, y, hxy, hu, hv⟩,
    fun ⟨_, ⟨f, rfl⟩, x, y, hxy, hu, hv⟩ ↦ ⟨f, x, y, hxy, hu, hv⟩⟩

/-- Whenever `S` is a pairwise vertex-disjoint covering family of complete copies in `G`,
`subfactorGraph S σ H` is an `H`-factor of `G`. -/
theorem isSpanningHFactor_subfactorGraph {G : SimpleGraph V}
    {S : Finset ((⊤ : SimpleGraph W).Copy G)}
    (hpair : (S : Set ((⊤ : SimpleGraph W).Copy G)).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (hcov : ∀ v : V, ∃ f ∈ S, v ∈ Set.range f)
    (σ : S → Equiv.Perm W) (H : SimpleGraph W) :
    G.IsSpanningHFactor (subfactorGraph S σ H) H := by
  have hle : subfactorGraph S σ H ≤ G := fun u v huv ↦ by
    obtain ⟨f, x, y, hxy, rfl, rfl⟩ := (subfactorGraph_adj S σ H u v).mp huv
    exact f.val.toHom.map_adj ((σ f).injective.ne hxy.ne)
  refine ⟨hle, Set.range (subfactorCopy σ H), subfactorCopy_pairwise hpair σ H, ?_,
    subfactorGraph_eq_biSup S σ H⟩
  ext v; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨f, hfS, x, rfl⟩ := hcov v
  exact ⟨subfactorCopy σ H ⟨f, hfS⟩, ⟨⟨f, hfS⟩, rfl⟩, (σ ⟨f, hfS⟩).symm x,
    by simp [subfactorCopy]⟩

/-- `subfactorGraph S σ H` is a spanning subgraph of the union of the underlying complete
copies. -/
theorem subfactorGraph_le {G : SimpleGraph V}
    (S : Finset ((⊤ : SimpleGraph W).Copy G)) (σ : S → Equiv.Perm W) (H : SimpleGraph W) :
    subfactorGraph S σ H ≤ ⨆ f ∈ S, (⊤ : SimpleGraph W).map f.toEmbedding := by
  intro u v huv
  obtain ⟨f, x, y, hxy, rfl, rfl⟩ := (subfactorGraph_adj S σ H u v).mp huv
  simp only [iSup_adj, map_adj, top_adj, ne_eq]
  exact ⟨f.val, f.property, σ f x, σ f y, (σ f).injective.ne hxy.ne, rfl, rfl⟩

/-- Summing a function `φ : Sym2 V → M` over the edges of `subfactorGraph S σ H` decomposes over
`f : S` and `e ∈ H.edgeFinset`. -/
theorem sum_edgeFinset_subfactorGraph {M : Type*} [AddCommMonoid M] {G : SimpleGraph V}
    {S : Finset ((⊤ : SimpleGraph W).Copy G)}
    (hpair : (S : Set ((⊤ : SimpleGraph W).Copy G)).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (σ : S → Equiv.Perm W) (H : SimpleGraph W)
    [Fintype (subfactorGraph S σ H).edgeSet] [Fintype H.edgeSet] (φ : Sym2 V → M) :
    ∑ e ∈ (subfactorGraph S σ H).edgeFinset, φ e =
      ∑ f : S, ∑ e ∈ H.edgeFinset, φ (Sym2.map (fun w ↦ f.val (σ f w)) e) := by
  classical
  have hemb_inj : Injective (subfactorCopy σ H) := fun f₁ f₂ h ↦ by
    by_contra hne
    have hdisj := hpair f₁.property f₂.property (fun heq ↦ hne (Subtype.ext heq))
    rcases isEmpty_or_nonempty W with _ | ⟨⟨x₀⟩⟩
    · exact hne (Subtype.ext (Copy.ext isEmptyElim))
    · exact Set.disjoint_left.mp hdisj ⟨σ f₁ x₀, rfl⟩
        ⟨σ f₂ x₀, (DFunLike.congr_fun h x₀).symm⟩
  let Sf : Finset (H.Copy G) := Finset.univ.image (subfactorCopy σ H)
  have hSf : (Sf : Set (H.Copy G)) = Set.range (subfactorCopy σ H) := by simp [Sf]
  have hpair_Sf := hSf.symm ▸ subfactorCopy_pairwise hpair σ H
  have hF_Sf := hSf.symm ▸ subfactorGraph_eq_biSup S σ H
  rw [sum_edgeFinset_eq_of_hFactor_witness hpair_Sf hF_Sf φ,
    Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
  rfl

end Subfactor

section CliqueComponents

variable {V W : Type*}

/-- Adjacency characterization for a `(⊤ : SimpleGraph W)`-factor witness `S`: two vertices are
adjacent in `F` iff they are distinct and belong to the range of a common copy `f ∈ S`. -/
theorem adj_iff_of_top_hFactor_witness {G F : SimpleGraph V}
    {S : Finset ((⊤ : SimpleGraph W).Copy G)}
    (hF : F = ⨆ f ∈ S, (⊤ : SimpleGraph W).map f.toEmbedding) {u v : V} :
    F.Adj u v ↔ u ≠ v ∧ ∃ f ∈ S, u ∈ Set.range f ∧ v ∈ Set.range f := by
  rw [hF]
  simp only [iSup_adj, map_adj, top_adj, ne_eq]
  exact ⟨fun ⟨f, hf, x, y, hxy, hu, hv⟩ ↦ ⟨hu ▸ hv ▸ f.injective.ne hxy, f, hf, ⟨x, hu⟩, ⟨y, hv⟩⟩,
    fun ⟨huv, f, hf, ⟨x, hu⟩, ⟨y, hv⟩⟩ ↦
      ⟨f, hf, x, y, fun h ↦ huv (hu ▸ hv ▸ congrArg f h), hu, hv⟩⟩

/-- Reachability characterization for a pairwise vertex-disjoint covering witness `S` of a
`(⊤ : SimpleGraph W)`-factor `F`: `F.Reachable u v` holds if and only if `u` and `v` lie in the
range of a common copy `f ∈ S`. -/
theorem reachable_iff_of_top_hFactor_witness {G F : SimpleGraph V}
    {S : Finset ((⊤ : SimpleGraph W).Copy G)}
    (hpair : (S : Set ((⊤ : SimpleGraph W).Copy G)).Pairwise
      (fun f₁ f₂ ↦ Disjoint (Set.range f₁) (Set.range f₂)))
    (hcov : ∀ v : V, ∃ f ∈ S, v ∈ Set.range f)
    (hF : F = ⨆ f ∈ S, (⊤ : SimpleGraph W).map f.toEmbedding) {u v : V} :
    F.Reachable u v ↔ ∃ f ∈ S, u ∈ Set.range f ∧ v ∈ Set.range f := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | @nil u =>
      obtain ⟨f, hf, hu⟩ := hcov u
      exact ⟨f, hf, hu, hu⟩
    | @cons a b c hab _ ih =>
      obtain ⟨-, f₁, hf₁, ha, hb₁⟩ := (adj_iff_of_top_hFactor_witness hF).mp hab
      obtain ⟨f₂, hf₂, hb₂, hc⟩ := ih
      have hfeq : f₁ = f₂ := by
        by_contra hne; exact Set.disjoint_left.mp (hpair hf₁ hf₂ hne) hb₁ hb₂
      exact ⟨f₂, hf₂, hfeq ▸ ha, hc⟩
  · rintro ⟨f, hf, hu, hv⟩
    obtain rfl | huv := eq_or_ne u v
    · exact Reachable.rfl
    · exact ((adj_iff_of_top_hFactor_witness hF).mpr ⟨huv, f, hf, hu, hv⟩).reachable

/-- Every vertex in a `K_r`-factor (`r ≥ 2`) has positive degree (`F.support = Set.univ`). -/
theorem support_eq_univ_of_top_fin_isSpanningHFactor {G F : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r)
    (h : G.IsSpanningHFactor F (⊤ : SimpleGraph (Fin r))) : F.support = Set.univ := by
  ext v
  simp only [mem_support, Set.mem_univ, iff_true]
  obtain ⟨-, S, -, hcov, hF⟩ := h
  obtain ⟨f, hf, x, rfl⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ v)
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨y, hyx⟩ := exists_ne x
  refine ⟨f y, ?_⟩
  rw [hF]
  simp only [iSup_adj, map_adj, top_adj, ne_eq]
  exact ⟨f, hf, x, y, hyx.symm, rfl, rfl⟩

end CliqueComponents

section Witnesses

/-- Positive witness: `⊤ : SimpleGraph (Fin 4)` admits a `K₂`-factor. -/
theorem witness_hasHFactor_top_fin_four_fin_two :
    (⊤ : SimpleGraph (Fin 4)).HasHFactor (⊤ : SimpleGraph (Fin 2)) :=
  (hasHFactor_top_iff_card_dvd_card (⊤ : SimpleGraph (Fin 2))).mpr (by decide)

/-- Negative witness: no graph on `Fin 3` (in particular `⊤ : SimpleGraph (Fin 3)`) admits a
`K₂`-factor. -/
theorem witness_not_hasHFactor_top_fin_three_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).HasHFactor (⊤ : SimpleGraph (Fin 2)) := by
  intro h
  have hdvd := h.card_dvd_card
  norm_num at hdvd

end Witnesses

end SimpleGraph
