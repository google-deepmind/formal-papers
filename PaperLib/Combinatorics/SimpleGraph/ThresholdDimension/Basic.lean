module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Mathlib.Tactic.Linarith

/-!
# Non-Strict Threshold Graphs, Sequential Construction, and Four-Way Characterization

This module develops the non-strict weighted threshold-graph API and the four-way weighted/build
characterization of finite threshold graphs on canonical `SimpleGraph` carriers (building on
`PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition`):

1. **Non-strict weighted threshold graphs and threshold normalization (`def:td_threshold`)**:
   - `SimpleGraph.weightedThresholdGraphLe` over arbitrary commutative additive magmas equipped
     with `≤`, with decidable adjacency, pullback under induced embeddings, complementation duality
     with strict `weightedThresholdGraph`, finite equivalence
     `SimpleGraph.isThresholdGraph_iff_exists_weightedThresholdGraphLe`, and unit-threshold
     normalizations (`SimpleGraph.isThresholdGraph_iff_exists_weightedThresholdGraphLe_one`,
     `SimpleGraph.isThresholdGraph_iff_exists_weightedThresholdGraph_one`).
2. **Symmetric isolated/universal extensions and stars (`sec:td_basic`)**:
   - Prepending isolated vertices (`SimpleGraph.isThresholdGraph_bot_sum_iff`), prepending
     universal cliques (`SimpleGraph.isThresholdGraph_top_join_iff`), star graphs
     (`SimpleGraph.isThresholdGraph_starGraph`), and all graphs on at most three vertices
     (`SimpleGraph.isThresholdGraph_of_card_le_three`).
3. **Sequential construction and four-way equivalence (`thm:td_threshold_tfae`)**:
   - Universe-polymorphic inductive predicate `SimpleGraph.IsThresholdBuild` generating finite
     threshold graphs from empty graphs by iteratively adding isolated or universal vertices up to
     graph isomorphism, closed under complementation (`SimpleGraph.IsThresholdBuild.compl`,
     `SimpleGraph.isThresholdBuild_compl_iff`).
   - Four-way `List.TFAE` characterization `SimpleGraph.tfae_isThresholdGraph_weighted_build`
     equating `IsThresholdGraph`, non-strict weighted representation, `IsThresholdBuild`, and
     `{C₄, P₄, 2K₂}`-freeness, and the triangle-free threshold star characterization
     (`SimpleGraph.IsThresholdGraph.eq_bot_or_exists_star_center`,
     `SimpleGraph.IsThresholdGraph.exists_star_center`).

## Main declarations

- `SimpleGraph.weightedThresholdGraphLe`, `SimpleGraph.weightedThresholdGraphLe_adj`,
  `SimpleGraph.isThresholdGraph_iff_exists_weightedThresholdGraphLe`,
  `SimpleGraph.isThresholdGraph_iff_exists_weightedThresholdGraphLe_one`,
  `SimpleGraph.isThresholdGraph_iff_exists_weightedThresholdGraph_one`
- `SimpleGraph.isThresholdGraph_bot_sum_iff`, `SimpleGraph.isThresholdGraph_top_join_iff`,
  `SimpleGraph.isThresholdGraph_starGraph`, `SimpleGraph.isThresholdGraph_of_card_le_three`
- `SimpleGraph.IsThresholdBuild`, `SimpleGraph.Iso.isThresholdBuild_iff`,
  `SimpleGraph.IsThresholdBuild.compl`, `SimpleGraph.isThresholdBuild_compl_iff`,
  `SimpleGraph.IsThresholdBuild.isThresholdGraph`
- `SimpleGraph.tfae_isThresholdGraph_weighted_build`,
  `SimpleGraph.isThresholdGraph_iff_isThresholdBuild`,
  `SimpleGraph.isThresholdGraph_iff_isEmpty_c4_p4_2k2`,
  `SimpleGraph.IsThresholdGraph.eq_bot_or_exists_star_center`,
  `SimpleGraph.IsThresholdGraph.exists_star_center`

## References

* Sean Bailey, David Brown, Michael Snyder, Nicole Turner, *Dot Product Representations of
  Graphs Using Tropical Arithmetic*, arXiv:2402.14953 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace SimpleGraph

/-! ### Non-strict weighted threshold graphs and threshold normalization -/

section WeightedThresholdLe

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The non-strict weighted threshold simple graph on vertex type `V` induced by a weight function
`w : V → α` and threshold `t : α`: distinct vertices `u ≠ v` are adjacent if and only if
`t ≤ w u + w v`. -/
@[expose]
def weightedThresholdGraphLe [AddCommMagma α] [LE α] (w : V → α) (t : α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ t ≤ w u + w v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, add_comm (w _) (w _) ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `SimpleGraph.weightedThresholdGraphLe`. -/
instance instDecidableRelWeightedThresholdGraphLe [AddCommMagma α] [LE α] [DecidableEq V]
    [DecidableLE α] (w : V → α) (t : α) : DecidableRel (weightedThresholdGraphLe w t).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ t ≤ w u + w v))

/-- Definitional expansion of `SimpleGraph.weightedThresholdGraphLe`. -/
lemma weightedThresholdGraphLe_def [AddCommMagma α] [LE α] (w : V → α) (t : α) :
    weightedThresholdGraphLe w t =
      { Adj := fun u v ↦ u ≠ v ∧ t ≤ w u + w v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, add_comm (w _) (w _) ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.weightedThresholdGraphLe`. -/
@[simp, grind =]
theorem weightedThresholdGraphLe_adj [AddCommMagma α] [LE α] {w : V → α} {t : α} {u v : V} :
    (weightedThresholdGraphLe w t).Adj u v ↔ u ≠ v ∧ t ≤ w u + w v := Iff.rfl

/-- Pulling back a non-strict weighted threshold graph along an induced graph embedding
`f : G ↪g H` yields the non-strict weighted threshold graph for `w ∘ f` with the same threshold. -/
theorem Embedding.eq_weightedThresholdGraphLe_comp [AddCommMagma α] [LE α] {w : W → α} {t : α}
    (f : G ↪g weightedThresholdGraphLe w t) : G = weightedThresholdGraphLe (w ∘ f) t := by
  ext u v
  rw [← f.map_adj_iff, weightedThresholdGraphLe_adj, weightedThresholdGraphLe_adj,
    f.injective.ne_iff]
  rfl

/-- The complement of a non-strict real-weighted threshold graph is the strict weighted threshold
graph with negated weights and negated threshold. -/
theorem compl_weightedThresholdGraphLe (w : V → ℝ) (t : ℝ) :
    (weightedThresholdGraphLe w t)ᶜ = weightedThresholdGraph (-w) (-t) := by
  ext u v
  simp only [compl_adj, weightedThresholdGraphLe_adj, weightedThresholdGraph_adj, Pi.neg_apply]
  refine and_congr_right fun huv ↦ ?_
  simp only [huv, ne_eq, not_false_eq_true, true_and, not_le]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The complement of a strict real-weighted threshold graph is the non-strict weighted threshold
graph with negated weights and negated threshold. -/
theorem compl_weightedThresholdGraph (w : V → ℝ) (t : ℝ) :
    (weightedThresholdGraph w t)ᶜ = weightedThresholdGraphLe (-w) (-t) := by
  rw [← compl_inj_iff, compl_compl, compl_weightedThresholdGraphLe]
  simp only [neg_neg]

private lemma weightedThresholdGraph_shift (w : V → ℝ) (t : ℝ) :
    weightedThresholdGraph w t = weightedThresholdGraph (fun u ↦ w u + (1 - t) / 2) 1 := by
  ext u v
  simp only [weightedThresholdGraph_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma weightedThresholdGraphLe_shift (w : V → ℝ) (t : ℝ) :
    weightedThresholdGraphLe w t = weightedThresholdGraphLe (fun u ↦ w u + (1 - t) / 2) 1 := by
  ext u v
  simp only [weightedThresholdGraphLe_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On a finite vertex type `V`, a simple graph `G` is a threshold graph (strict real-weighted
representation) if and only if it admits a non-strict real-weighted representation
`G = weightedThresholdGraphLe w t`. -/
theorem isThresholdGraph_iff_exists_weightedThresholdGraphLe [Finite V] :
    G.IsThresholdGraph ↔ ∃ (w : V → ℝ) (t : ℝ), G = weightedThresholdGraphLe w t := by
  let _ := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨w, t, rfl⟩
    let S : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ t < w p.1 + w p.2
    by_cases hS : S.Nonempty
    · let vals : Finset ℝ := S.image fun p ↦ w p.1 + w p.2
      have hvals : vals.Nonempty := hS.image _
      let t' : ℝ := vals.min' hvals
      refine ⟨w, t', ?_⟩
      ext u v
      simp only [weightedThresholdGraph_adj, weightedThresholdGraphLe_adj]
      refine and_congr_right fun huv ↦ ⟨fun hlt ↦ Finset.min'_le vals _ ?_, fun hle ↦ ?_⟩
      · exact Finset.mem_image.mpr
          ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩, rfl⟩
      · obtain ⟨p, hpS, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals)
        exact lt_of_lt_of_le (Finset.mem_filter.mp hpS).2.2 (hp_eq ▸ hle)
    · refine ⟨w, t + 1, ?_⟩
      ext u v
      simp only [weightedThresholdGraph_adj, weightedThresholdGraphLe_adj]
      refine and_congr_right fun huv ↦ ⟨fun hlt ↦ False.elim ?_, fun hle ↦ by linarith⟩
      exact hS ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt⟩⟩
  · rintro ⟨w, t, rfl⟩
    let N : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ w p.1 + w p.2 < t
    by_cases hN : N.Nonempty
    · let vals : Finset ℝ := N.image fun p ↦ w p.1 + w p.2
      have hvals : vals.Nonempty := hN.image _
      let t' : ℝ := vals.max' hvals
      refine ⟨w, t', ?_⟩
      ext u v
      simp only [weightedThresholdGraphLe_adj, weightedThresholdGraph_adj]
      refine and_congr_right fun huv ↦ ⟨fun hle ↦ ?_, fun hlt ↦ ?_⟩
      · obtain ⟨p, hpN, hp_eq⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals)
        change vals.max' hvals < w u + w v
        rw [← hp_eq]
        exact lt_of_lt_of_le (Finset.mem_filter.mp hpN).2.2 hle
      · by_contra! hlt_t
        have hmem : w u + w v ∈ vals :=
          Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt_t⟩, rfl⟩
        exact (Finset.le_max' vals _ hmem).not_gt hlt
    · refine ⟨w, t - 1, ?_⟩
      ext u v
      simp only [weightedThresholdGraphLe_adj, weightedThresholdGraph_adj]
      refine and_congr_right fun huv ↦ ⟨fun hle ↦ by linarith, fun _ ↦ ?_⟩
      by_contra! hlt_t
      exact hN ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hlt_t⟩⟩

/-- On a finite vertex type `V`, a simple graph `G` is a threshold graph if and only if there exist
real vertex weights `w : V → ℝ` such that `G = weightedThresholdGraphLe w 1`. -/
theorem isThresholdGraph_iff_exists_weightedThresholdGraphLe_one [Finite V] :
    G.IsThresholdGraph ↔ ∃ w : V → ℝ, G = weightedThresholdGraphLe w 1 := by
  rw [isThresholdGraph_iff_exists_weightedThresholdGraphLe]
  exact ⟨fun ⟨w, t, h⟩ ↦ ⟨fun u ↦ w u + (1 - t) / 2, h.trans (weightedThresholdGraphLe_shift w t)⟩,
    fun ⟨w, h⟩ ↦ ⟨w, 1, h⟩⟩

/-- On an arbitrary vertex type `V`, a simple graph `G` is a threshold graph if and only if there
exist real vertex weights `w : V → ℝ` such that `G = weightedThresholdGraph w 1`. -/
theorem isThresholdGraph_iff_exists_weightedThresholdGraph_one :
    G.IsThresholdGraph ↔ ∃ w : V → ℝ, G = weightedThresholdGraph w 1 :=
  ⟨fun ⟨w, t, h⟩ ↦ ⟨fun u ↦ w u + (1 - t) / 2, h.trans (weightedThresholdGraph_shift w t)⟩,
    fun ⟨w, h⟩ ↦ ⟨w, 1, h⟩⟩

end WeightedThresholdLe

/-! ### Symmetric isolated/universal extensions and star graphs -/

section ClosureAndSmall

variable {V W : Type*} {G : SimpleGraph V}

/-- Disjointly prepending an edgeless graph `⊥ : SimpleGraph W` preserves and reflects
`IsThresholdGraph` whenever `V` is finite. -/
@[simp]
theorem isThresholdGraph_bot_sum_iff [Finite V] :
    ((⊥ : SimpleGraph W) ⊕g G).IsThresholdGraph ↔ G.IsThresholdGraph :=
  Iso.sumComm.isThresholdGraph_iff.trans isThresholdGraph_sum_bot_iff

/-- Prepending a complete join with `⊤ : SimpleGraph W` preserves and reflects `IsThresholdGraph`
whenever `V` is finite. -/
@[simp]
theorem isThresholdGraph_top_join_iff [Finite V] :
    ((⊤ : SimpleGraph W).join G).IsThresholdGraph ↔ G.IsThresholdGraph :=
  Iso.joinComm.isThresholdGraph_iff.trans isThresholdGraph_join_top_iff

/-- Every star graph `starGraph r` on an arbitrary vertex type `V` is a threshold graph. -/
theorem isThresholdGraph_starGraph (r : V) : (starGraph r).IsThresholdGraph := by
  classical
  refine ⟨fun v ↦ if v = r then 1 else 0, 0, ?_⟩
  ext u v
  simp only [starGraph_adj, weightedThresholdGraph_adj]
  by_cases hu : u = r <;> by_cases hv : v = r <;> simp [hu, hv]

end ClosureAndSmall

/-! ### Inductive sequential threshold construction -/

section ThresholdBuild

/-- Universe-polymorphic inductive predicate generating finite threshold graphs in `Type u` from
graphs on empty vertex types by iteratively adding isolated vertices (`G ⊕g ⊥`), adding universal
vertices (`G.join ⊤`), and transporting along graph isomorphisms. -/
inductive IsThresholdBuild : ∀ {V : Type u}, SimpleGraph V → Prop
  | of_isEmpty {V : Type u} [IsEmpty V] (G : SimpleGraph V) : IsThresholdBuild G
  | add_isolated {V : Type u} {G : SimpleGraph V} :
      IsThresholdBuild G → IsThresholdBuild (G ⊕g (⊥ : SimpleGraph (Fin 1)))
  | add_universal {V : Type u} {G : SimpleGraph V} :
      IsThresholdBuild G → IsThresholdBuild (G.join (⊤ : SimpleGraph (Fin 1)))
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsThresholdBuild G → IsThresholdBuild H

/-- Graph isomorphisms within the same universe preserve and reflect `IsThresholdBuild`. -/
theorem Iso.isThresholdBuild_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsThresholdBuild ↔ H.IsThresholdBuild :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- Sequential threshold constructibility is closed under graph complementation. -/
theorem IsThresholdBuild.compl {V : Type u} {G : SimpleGraph V} (h : G.IsThresholdBuild) :
    Gᶜ.IsThresholdBuild := by
  induction h with
  | of_isEmpty G => exact .of_isEmpty Gᶜ
  | add_isolated _ ih => rw [compl_sum_eq_join_compl, compl_bot]; exact .add_universal ih
  | add_universal _ ih => rw [compl_join_eq_sum_compl, compl_top]; exact .add_isolated ih
  | of_iso e _ ih => exact .of_iso e.compl ih

/-- A graph's complement `Gᶜ` satisfies `IsThresholdBuild` if and only if `G` does. -/
@[simp]
theorem isThresholdBuild_compl_iff {V : Type u} {G : SimpleGraph V} :
    Gᶜ.IsThresholdBuild ↔ G.IsThresholdBuild :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsThresholdBuild.compl⟩

/-- Every graph satisfying `SimpleGraph.IsThresholdBuild` has a finite vertex type. -/
theorem IsThresholdBuild.finite {V : Type u} {G : SimpleGraph V} (h : G.IsThresholdBuild) :
    Finite V := by
  induction h with
  | of_isEmpty _ => infer_instance
  | add_isolated _ ih => have := ih; infer_instance
  | add_universal _ ih => have := ih; infer_instance
  | of_iso e _ ih => have := ih; exact Finite.of_equiv _ e.toEquiv

/-- Every sequentially constructed threshold graph satisfies `SimpleGraph.IsThresholdGraph`. -/
theorem IsThresholdBuild.isThresholdGraph {V : Type u} {G : SimpleGraph V}
    (h : G.IsThresholdBuild) : G.IsThresholdGraph := by
  induction h with
  | of_isEmpty G =>
    have hbot : G = ⊥ := by ext v; exact isEmptyElim v
    rw [hbot]
    exact isThresholdGraph_bot
  | add_isolated hG ih =>
    have := hG.finite
    exact ih.sum_bot _
  | add_universal hG ih =>
    have := hG.finite
    exact ih.join_top _
  | of_iso e _ ih =>
    exact e.isThresholdGraph_iff.mp ih

end ThresholdBuild

/-! ### Four-way weighted/build characterization and triangle-free threshold graphs -/

section Characterization

private lemma exists_isolated_of_not_preconnected_of_isEmpty_twoK2 {W : Type*}
    {H : SimpleGraph W} (hdisc : ¬ H.Preconnected) (h2K2 : IsEmpty (twoK2Graph ↪g H)) :
    ∃ v₀ : W, H.IsIsolated v₀ := by
  simp only [Preconnected, not_forall] at hdisc
  obtain ⟨u₀, v₀, hnr⟩ := hdisc
  let A : Set W := {w | H.Reachable u₀ w}
  have hu₀A : u₀ ∈ A := Reachable.rfl
  have hv₀A : v₀ ∉ A := hnr
  have hno : ∀ ⦃x y : W⦄, x ∈ A → y ∉ A → ¬ H.Adj x y :=
    fun _ _ hx hy hadj ↦ hy (hx.trans hadj.reachable)
  by_cases hA_edge : ∃ a₁ ∈ A, ∃ a₂ ∈ A, H.Adj a₁ a₂
  · obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := hA_edge
    have hAc_no : ∀ b₁ ∉ A, ∀ b₂ ∉ A, ¬ H.Adj b₁ b₂ := by
      intro b₁ hb₁ b₂ hb₂ hb₁₂
      exact h2K2.false (twoK2GraphEmbedding ha₁₂ hb₁₂
        (hno ha₁ hb₁) (hno ha₁ hb₂) (hno ha₂ hb₁) (hno ha₂ hb₂))
    refine ⟨v₀, fun w hadj ↦ ?_⟩
    by_cases hwA : w ∈ A
    · exact hno hwA hv₀A hadj.symm
    · exact hAc_no v₀ hv₀A w hwA hadj
  · push Not at hA_edge
    refine ⟨u₀, fun w hadj ↦ ?_⟩
    by_cases hwA : w ∈ A
    · exact hA_edge u₀ hu₀A w hwA hadj
    · exact hno hu₀A hwA hadj

private noncomputable def equivSumFinOne {W : Type u} (v₀ : W) :
    ({v₀}ᶜ : Set W) ⊕ Fin 1 ≃ W where
  toFun
    | .inl x => x.val
    | .inr _ => v₀
  invFun v := by classical exact if h : v = v₀ then .inr 0 else .inl ⟨v, h⟩
  left_inv x := by
    classical
    rcases x with ⟨x, hx⟩ | i
    · have hne : x ≠ v₀ := hx
      simp only [hne, ↓reduceDIte]
    · simp only [↓reduceDIte, Subsingleton.elim i 0]
  right_inv v := by
    classical
    by_cases h : v = v₀
    · simp [h]
    · simp [h]

private noncomputable def isoSumBotOfIsIsolated {W : Type u} (H : SimpleGraph W) {v₀ : W}
    (hv₀ : H.IsIsolated v₀) :
    (H.induce ({v₀}ᶜ : Set W)) ⊕g (⊥ : SimpleGraph (Fin 1)) ≃g H where
  toEquiv := equivSumFinOne v₀
  map_rel_iff' {x y} := by
    rcases x with ⟨x, hx⟩ | i <;> rcases y with ⟨y, hy⟩ | j <;>
      dsimp only [equivSumFinOne, Equiv.coe_fn_mk]
    · simp
    · simp only [not_adj_sum_inl_inr, iff_false]
      exact fun hadj ↦ hv₀ x hadj.symm
    · simp only [sum_adj, iff_false]
      exact fun hadj ↦ hv₀ y hadj
    · simp

private noncomputable def isoJoinTopOfIsUniversal {W : Type u} (H : SimpleGraph W) {v₀ : W}
    (hv₀ : H.IsUniversal v₀) :
    (H.induce ({v₀}ᶜ : Set W)).join (⊤ : SimpleGraph (Fin 1)) ≃g H where
  toEquiv := equivSumFinOne v₀
  map_rel_iff' {x y} := by
    rcases x with ⟨x, hx⟩ | i <;> rcases y with ⟨y, hy⟩ | j <;>
      dsimp only [equivSumFinOne, Equiv.coe_fn_mk]
    · simp
    · exact iff_of_true (hv₀ (Ne.symm hx)).symm trivial
    · exact iff_of_true (hv₀ (Ne.symm hy)) trivial
    · simp [Subsingleton.elim i j]

private lemma isThresholdBuild_of_isEmpty_c4_p4_2k2_aux :
    ∀ n : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n →
      IsEmpty (cycleGraph 4 ↪g H) → IsEmpty (pathGraph 4 ↪g H) → IsEmpty (twoK2Graph ↪g H) →
      H.IsThresholdBuild := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hcard hC4 hP4 h2K2
    classical
    by_cases hempty : IsEmpty W
    · exact .of_isEmpty H
    · have hne : Nonempty W := not_isEmpty_iff.mp hempty
      by_cases hsub : Subsingleton W
      · obtain ⟨v₀⟩ := hne
        have hv₀ : H.IsIsolated v₀ := IsIsolated.of_subsingleton H v₀
        have heq_empty : IsEmpty ({v₀}ᶜ : Set W) := ⟨fun ⟨x, hx⟩ ↦ hx (Subsingleton.elim x v₀)⟩
        exact .of_iso (isoSumBotOfIsIsolated H hv₀) (.add_isolated (.of_isEmpty _))
      · have hnontriv : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
        have hcograph : H.IsCograph := isCograph_iff.mpr hP4
        have step_induce (v₀ : W) : (H.induce ({v₀}ᶜ : Set W)).IsThresholdBuild := by
          have hcardU : Fintype.card ({v₀}ᶜ : Set W) < n := by
            subst hcard
            refine Fintype.card_lt_of_injective_of_notMem (Subtype.val : ({v₀}ᶜ : Set W) → W)
              Subtype.coe_injective (b := v₀) ?_
            rintro ⟨⟨_, hx⟩, hzv⟩
            exact hx hzv
          let emb : H.induce ({v₀}ᶜ : Set W) ↪g H := Embedding.induce ({v₀}ᶜ : Set W)
          exact ih _ hcardU (H.induce ({v₀}ᶜ : Set W)) rfl
            ⟨fun f ↦ hC4.false (emb.comp f)⟩
            ⟨fun f ↦ hP4.false (emb.comp f)⟩
            ⟨fun f ↦ h2K2.false (emb.comp f)⟩
        rcases hcograph.not_preconnected_or_not_preconnected_compl with hdisc | hdiscC
        · obtain ⟨v₀, hv₀⟩ := exists_isolated_of_not_preconnected_of_isEmpty_twoK2 hdisc h2K2
          exact .of_iso (isoSumBotOfIsIsolated H hv₀) (.add_isolated (step_induce v₀))
        · have h2K2C : IsEmpty (twoK2Graph ↪g Hᶜ) :=
            isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl.mpr
              (by simpa only [compl_compl] using hC4)
          obtain ⟨v₀, hv₀C⟩ := exists_isolated_of_not_preconnected_of_isEmpty_twoK2 hdiscC h2K2C
          have hv₀ : H.IsUniversal v₀ := isIsolated_compl_iff_isUniversal.mp hv₀C
          exact .of_iso (isoJoinTopOfIsUniversal H hv₀) (.add_universal (step_induce v₀))

/-- **Four-Way Characterization of Finite Threshold Graphs (Weighted and Sequential Build)**:
on a finite vertex type `V`, the following are equivalent for a simple graph `G`:
1. `G` is a threshold graph (`IsThresholdGraph`, strict real-weighted threshold representation);
2. `G` admits a non-strict real-weighted threshold representation `weightedThresholdGraphLe w t`;
3. `G` is sequentially constructible from an empty graph by adding isolated and universal vertices
   up to isomorphism (`IsThresholdBuild`);
4. `G` contains no induced `C₄`, `P₄`, or `2K₂`. -/
theorem tfae_isThresholdGraph_weighted_build {V : Type u} [Finite V] (G : SimpleGraph V) :
    List.TFAE [
      G.IsThresholdGraph,
      ∃ (w : V → ℝ) (t : ℝ), G = weightedThresholdGraphLe w t,
      G.IsThresholdBuild,
      IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G)] := by
  tfae_have 1 ↔ 2 := isThresholdGraph_iff_exists_weightedThresholdGraphLe
  tfae_have 3 → 1 := IsThresholdBuild.isThresholdGraph
  tfae_have 1 → 4 := fun hG ↦
    ⟨⟨fun f ↦ not_isThresholdGraph_cycleGraph_four (f.isThresholdGraph hG)⟩,
      ⟨fun f ↦ not_isThresholdGraph_pathGraph_four (f.isThresholdGraph hG)⟩,
      ⟨fun f ↦ not_isThresholdGraph_twoK2Graph (f.isThresholdGraph hG)⟩⟩
  tfae_have 4 → 3 := fun ⟨hC4, hP4, h2K2⟩ ↦ by
    let _ := Fintype.ofFinite V
    exact isThresholdBuild_of_isEmpty_c4_p4_2k2_aux (Fintype.card V) G rfl hC4 hP4 h2K2
  tfae_finish

/-- On a finite vertex type `V`, a simple graph is a threshold graph if and only if it is
sequentially constructible via `SimpleGraph.IsThresholdBuild`. -/
theorem isThresholdGraph_iff_isThresholdBuild {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.IsThresholdGraph ↔ G.IsThresholdBuild :=
  (tfae_isThresholdGraph_weighted_build G).out 1 3

/-- Every finite threshold graph is sequentially constructible via `SimpleGraph.IsThresholdBuild`.
-/
theorem IsThresholdGraph.isThresholdBuild {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) : G.IsThresholdBuild :=
  isThresholdGraph_iff_isThresholdBuild.mp hG

/-- On a finite vertex type `V`, a simple graph is a threshold graph if and only if it excludes
induced copies of `C₄`, `P₄`, and `2K₂`. -/
theorem isThresholdGraph_iff_isEmpty_c4_p4_2k2 {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.IsThresholdGraph ↔
      IsEmpty (cycleGraph 4 ↪g G) ∧ IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G) :=
  (tfae_isThresholdGraph_weighted_build G).out 1 4

private lemma isEmpty_embedding_of_card_le_three {V W : Type*} [Finite V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hV : Nat.card V ≤ 3) (hW : 4 ≤ Fintype.card W) :
    IsEmpty (H ↪g G) := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hV
  refine ⟨fun f ↦ ?_⟩
  have hle := Fintype.card_le_of_injective f f.injective
  omega

/-- Every simple graph on a finite vertex type of cardinality at most `3` is a threshold graph. -/
theorem isThresholdGraph_of_card_le_three {V : Type*} [Finite V] (h : Nat.card V ≤ 3)
    (G : SimpleGraph V) : G.IsThresholdGraph :=
  isThresholdGraph_iff_isEmpty_c4_p4_2k2.mpr
    ⟨isEmpty_embedding_of_card_le_three h (by decide),
      isEmpty_embedding_of_card_le_three h (by decide),
      isEmpty_embedding_of_card_le_three h (by decide)⟩

private lemma isThresholdBuild_eq_bot_or_exists_star_center :
    ∀ {V : Type u} {G : SimpleGraph V}, G.IsThresholdBuild → G.CliqueFree 3 →
      G = ⊥ ∨ ∃ c : V, ∀ ⦃u v : V⦄, G.Adj u v → u = c ∨ v = c
  | _, _, @IsThresholdBuild.of_isEmpty _ inst _, _ =>
    Or.inl (by let _ := inst; ext x; exact isEmptyElim x)
  | _, _, .add_isolated (G := G) hG, hcf => by
    have hcfG : G.CliqueFree 3 := hcf.comap Embedding.sumInl.isContained
    rcases isThresholdBuild_eq_bot_or_exists_star_center hG hcfG with rfl | ⟨c, hc⟩
    · left
      ext (u | u) (v | v) <;> simp
    · right
      refine ⟨.inl c, fun x y hadj ↦ ?_⟩
      rcases x with u | u <;> rcases y with v | v
      · exact (hc (sum_adj_inl.mp hadj)).imp (congrArg Sum.inl) (congrArg Sum.inl)
      · exact (not_adj_sum_inl_inr u v hadj).elim
      · exact (not_adj_sum_inl_inr v u hadj.symm).elim
      · simp at hadj
  | _, _, .add_universal (V := V) (G := G) _, hcf => by
    classical
    have hnadj : ∀ u v : V, ¬ G.Adj u v := fun u v hadj ↦
      hcf ({.inl u, .inl v, .inr (0 : Fin 1)} : Finset (V ⊕ Fin 1))
        (is3Clique_triple_iff.mpr ⟨join_adj_inl.mpr hadj, join_adj_inl_inr u 0,
          join_adj_inl_inr v 0⟩)
    right
    refine ⟨.inr 0, fun x y hadj ↦ ?_⟩
    rcases x with u | i <;> rcases y with v | j
    · exact (hnadj u v hadj).elim
    · exact Or.inr (congrArg Sum.inr (Subsingleton.elim j 0))
    · exact Or.inl (congrArg Sum.inr (Subsingleton.elim i 0))
    · exact ((join_adj_inr.mp hadj).ne (Subsingleton.elim i j)).elim
  | _, _, .of_iso e hG, hcf => by
    have hcfG := hcf.comap e.toEmbedding.isContained
    rcases isThresholdBuild_eq_bot_or_exists_star_center hG hcfG with rfl | ⟨c, hc⟩
    · left
      ext x y
      simp only [bot_adj, iff_false]
      rw [← e.symm.map_adj_iff]
      simp
    · right
      refine ⟨e c, fun x y hadj ↦ ?_⟩
      rcases hc (e.symm.map_adj_iff.mpr hadj) with hx | hy
      · exact Or.inl (by rw [← e.apply_symm_apply x, hx])
      · exact Or.inr (by rw [← e.apply_symm_apply y, hy])

/-- **Triangle-Free Threshold Graphs (general form)**: every finite triangle-free threshold graph
is either edgeless or a star (possibly together with isolated vertices), i.e. admits a center `c`
incident to every edge. -/
theorem IsThresholdGraph.eq_bot_or_exists_star_center {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) (hcf : G.CliqueFree 3) :
    G = ⊥ ∨ ∃ c : V, ∀ ⦃u v : V⦄, G.Adj u v → u = c ∨ v = c :=
  isThresholdBuild_eq_bot_or_exists_star_center hG.isThresholdBuild hcf

/-- **Triangle-Free Threshold Graphs (nonempty form)**: every finite nonempty triangle-free
threshold graph admits a vertex `c` incident to every edge of `G`. -/
theorem IsThresholdGraph.exists_star_center {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsThresholdGraph) (hcf : G.CliqueFree 3) :
    ∃ c : V, ∀ ⦃u v : V⦄, G.Adj u v → u = c ∨ v = c := by
  rcases hG.eq_bot_or_exists_star_center hcf with rfl | hstar
  · obtain ⟨c⟩ := ‹Nonempty V›
    exact ⟨c, fun _ _ hadj ↦ (bot_adj _ _ |>.mp hadj).elim⟩
  · exact hstar

end Characterization

end SimpleGraph
