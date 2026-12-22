module

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Transversal Numbers, Fractional Transversals, and Compactness Attainment

This module develops finite integral and fractional transversal numbers for finite set families
`ℋ : Finset (Finset α)`:

1. **Integral transversal numbers (`Finset.transversalENum`, `Finset.transversalNatNum`)**:
   extended-natural and natural-number transversal numbers for `Finset.IsTransversal`, minimum
   attainment when `∅ ∉ ℋ`, the `⊤` obstruction when `∅ ∈ ℋ`, and equivalence with
   `Hypergraph.vertexCoverNum` on `ℋ.toSimpleHypergraph`.
2. **Fractional transversals (`Finset.IsFracTransversal`, `Finset.fracTransversalNum`)**:
   $[0, 1]$-valued vertex weights hitting every member of `ℋ` with total weight at least `1`,
   equivalence with `Hypergraph.IsFracVertexCover` (via truncation `v ↦ min (w v) 1`),
   compactness attainment on `[0, 1]^α` when `∅ ∉ ℋ`, the lower bound `1 ≤ ℋ.fracTransversalNum`
   for nonempty families of nonempty sets, weak duality
   `ℋ.fracTransversalNum ≤ ℋ.transversalNatNum`, and the uniform constant-weight bound
   `ℋ.fracTransversalNum ≤ |α| / m`.

## Main declarations

- `Finset.transversalENum`, `Finset.transversalNatNum`, `Finset.IsFracTransversal`,
  `Finset.fracTransversalNum`.
- `Finset.exists_isTransversal_of_nonempty`, `Finset.exists_isTransversal_card_eq`,
  `Finset.transversalENum_eq_coe_transversalNatNum`, `Finset.transversalENum_eq_top_of_empty_mem`,
  `Finset.transversalENum_eq_top_iff`, `Finset.one_le_transversalNatNum`,
  `Finset.transversalNatNum_mono`, `Finset.vertexCoverNum_toSimpleHypergraph_eq_transversalENum`.
- `Finset.IsFracTransversal.mono`, `Finset.isFracTransversal_iff_isFracVertexCover`,
  `Finset.fracTransversalNum_eq_sInf_isFracVertexCover`, `Finset.IsFracTransversal.exists_min`,
  `Finset.fracTransversalNum_eq_zero_of_empty_mem`, `Finset.fracTransversalNum_nonneg`,
  `Finset.fracTransversalNum_mono`, `Finset.one_le_fracTransversalNum`,
  `Finset.fracTransversalNum_le_transversalNatNum`,
  `Finset.fracTransversalNum_le_card_div_of_forall_le_card`.

## References

* Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang Zhou, *Piercing Independent Sets in Graphs without
  Large Induced Matching*, arXiv:2403.19737 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### 1. Integral and Fractional Transversal Definitions -/

section TransversalDefs

variable {α : Type*} [DecidableEq α]

/-- The extended transversal number `τ∞(ℋ) : ℕ∞` of `ℋ : Finset (Finset α)`: the infimum of
`(T.card : ℕ∞)` over all transversals `T : Finset α` of `ℋ` (`⊤` when `∅ ∈ ℋ`). -/
noncomputable def transversalENum (ℋ : Finset (Finset α)) : ℕ∞ :=
  sInf ((fun T : Finset α ↦ (T.card : ℕ∞)) '' {T : Finset α | ℋ.IsTransversal T})

/-- Definitional unfolding of `Finset.transversalENum`. -/
lemma transversalENum_def (ℋ : Finset (Finset α)) :
    ℋ.transversalENum =
      sInf ((fun T : Finset α ↦ (T.card : ℕ∞)) '' {T : Finset α | ℋ.IsTransversal T}) := by
  rfl

/-- Every transversal `T` of `ℋ` satisfies `ℋ.transversalENum ≤ T.card`. -/
theorem IsTransversal.transversalENum_le_card {ℋ : Finset (Finset α)} {T : Finset α}
    (hT : ℋ.IsTransversal T) : ℋ.transversalENum ≤ (T.card : ℕ∞) := by
  exact sInf_le ⟨T, hT, rfl⟩

/-- The finite transversal number `τ(ℋ) : ℕ` of `ℋ : Finset (Finset α)`: the least cardinality of a
transversal `T : Finset α` of `ℋ` (defaulting to `0` if `∅ ∈ ℋ`, where no transversal exists). -/
noncomputable def transversalNatNum (ℋ : Finset (Finset α)) : ℕ :=
  sInf {k : ℕ | ∃ T : Finset α, ℋ.IsTransversal T ∧ T.card = k}

/-- Definitional unfolding of `Finset.transversalNatNum`. -/
lemma transversalNatNum_def (ℋ : Finset (Finset α)) :
    ℋ.transversalNatNum = sInf {k : ℕ | ∃ T : Finset α, ℋ.IsTransversal T ∧ T.card = k} := by
  rfl

/-- Every transversal `T` of `ℋ` satisfies `ℋ.transversalNatNum ≤ T.card`. -/
theorem IsTransversal.transversalNatNum_le_card {ℋ : Finset (Finset α)} {T : Finset α}
    (hT : ℋ.IsTransversal T) : ℋ.transversalNatNum ≤ T.card := by
  exact Nat.sInf_le ⟨T, hT, rfl⟩

/-- The empty family has extended transversal number `0`. -/
@[simp]
theorem transversalENum_empty : (∅ : Finset (Finset α)).transversalENum = 0 := by
  exact nonpos_iff_eq_zero.mp <|
    (IsTransversal.transversalENum_le_card (ℋ := ∅) (T := ∅) (fun _ h ↦ by simp at h)).trans_eq
      (by simp)

/-- The empty family has transversal number `0`. -/
@[simp]
theorem transversalNatNum_empty : (∅ : Finset (Finset α)).transversalNatNum = 0 := by
  exact Nat.eq_zero_of_le_zero <|
    (IsTransversal.transversalNatNum_le_card (ℋ := ∅) (T := ∅) (fun _ h ↦ by simp at h)).trans_eq
      card_empty

end TransversalDefs

section FracPredicate

variable {α : Type*}

/-- A function `g : α → ℝ` is a *fractional transversal* of `ℋ : Finset (Finset α)` if
`g v ∈ [0, 1]` for every `v : α` and `1 ≤ ∑ v ∈ F, g v` for every `F ∈ ℋ`. -/
def IsFracTransversal (ℋ : Finset (Finset α)) (g : α → ℝ) : Prop :=
  (∀ v, g v ∈ Set.Icc 0 1) ∧ ∀ F ∈ ℋ, 1 ≤ ∑ v ∈ F, g v

/-- Definitional unfolding of `Finset.IsFracTransversal`. -/
lemma isFracTransversal_def (ℋ : Finset (Finset α)) (g : α → ℝ) :
    ℋ.IsFracTransversal g = ((∀ v, g v ∈ Set.Icc 0 1) ∧ ∀ F ∈ ℋ, 1 ≤ ∑ v ∈ F, g v) := by
  rfl

/-- Logical characterization of `Finset.IsFracTransversal`. -/
@[simp, grind =]
theorem isFracTransversal_iff {ℋ : Finset (Finset α)} {g : α → ℝ} :
    ℋ.IsFracTransversal g ↔ (∀ v, g v ∈ Set.Icc 0 1) ∧ ∀ F ∈ ℋ, 1 ≤ ∑ v ∈ F, g v := by
  rfl

/-- Fractional transversality is downward closed under inclusion of set families. -/
theorem IsFracTransversal.mono {ℋ₁ ℋ₂ : Finset (Finset α)} {g : α → ℝ} (hsub : ℋ₁ ⊆ ℋ₂)
    (hg : ℋ₂.IsFracTransversal g) : ℋ₁.IsFracTransversal g := by
  exact ⟨hg.1, fun F hF ↦ hg.2 F (hsub hF)⟩

end FracPredicate

section FracNum

variable {α : Type*} [Fintype α]

/-- The *fractional transversal number* `τ*(ℋ) : ℝ` of `ℋ : Finset (Finset α)`: the infimum of
`∑ v : α, g v` over all fractional transversals `g : α → ℝ` of `ℋ` (`0` when `∅ ∈ ℋ`). -/
noncomputable def fracTransversalNum (ℋ : Finset (Finset α)) : ℝ :=
  sInf ((fun g : α → ℝ ↦ ∑ v : α, g v) '' {g : α → ℝ | ℋ.IsFracTransversal g})

/-- Definitional unfolding of `Finset.fracTransversalNum`. -/
lemma fracTransversalNum_def (ℋ : Finset (Finset α)) :
    ℋ.fracTransversalNum =
      sInf ((fun g : α → ℝ ↦ ∑ v : α, g v) '' {g : α → ℝ | ℋ.IsFracTransversal g}) := by
  rfl

/-- Every fractional transversal `g` of `ℋ` bounds `ℋ.fracTransversalNum` above by `∑ v, g v`. -/
theorem IsFracTransversal.fracTransversalNum_le_sum {ℋ : Finset (Finset α)} {g : α → ℝ}
    (hg : ℋ.IsFracTransversal g) : ℋ.fracTransversalNum ≤ ∑ v : α, g v := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, hg, rfl⟩
  rintro _ ⟨g', hg', rfl⟩
  exact sum_nonneg fun v _ ↦ (hg'.1 v).1

/-- The empty family has fractional transversal number `0`. -/
@[simp]
theorem fracTransversalNum_empty : (∅ : Finset (Finset α)).fracTransversalNum = 0 := by
  refine le_antisymm ?_ ?_
  · have hg : (∅ : Finset (Finset α)).IsFracTransversal (fun _ ↦ 0) :=
      ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ h ↦ by simp at h⟩
    simpa using hg.fracTransversalNum_le_sum
  · refine le_csInf ⟨0, fun _ ↦ 0, ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ h ↦ by simp at h⟩,
      by simp⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    exact sum_nonneg fun v _ ↦ (hg.1 v).1

end FracNum

/-! ### 2. Integral Transversal Properties and Hypergraph Bridge -/

section BasicProperties

variable {α : Type*} [DecidableEq α]

/-- When every set `F ∈ ℋ` is nonempty, `ℋ` admits a finite transversal of cardinality at most
`ℋ.card`. -/
theorem exists_isTransversal_of_nonempty {ℋ : Finset (Finset α)}
    (hne : ∀ F ∈ ℋ, F.Nonempty) : ∃ T : Finset α, ℋ.IsTransversal T ∧ T.card ≤ ℋ.card := by
  classical
  let pick : {F : Finset α // F ∈ ℋ} → α := fun F ↦ (hne F.val F.property).choose
  refine ⟨ℋ.attach.image pick, fun F hF ↦ ?_, (card_image_le).trans (by simp)⟩
  refine ⟨pick ⟨F, hF⟩, mem_inter.mpr ⟨mem_image_of_mem pick (mem_attach _ _), ?_⟩⟩
  exact (hne F hF).choose_spec

/-- If `∅ ∉ ℋ`, then `ℋ` admits a transversal attaining `ℋ.transversalNatNum`. -/
theorem exists_isTransversal_card_eq {ℋ : Finset (Finset α)} (hne : ∀ F ∈ ℋ, F.Nonempty) :
    ∃ T : Finset α, ℋ.IsTransversal T ∧ T.card = ℋ.transversalNatNum := by
  obtain ⟨T₀, hT₀, _⟩ := exists_isTransversal_of_nonempty hne
  have hS : {k : ℕ | ∃ T : Finset α, ℋ.IsTransversal T ∧ T.card = k}.Nonempty :=
    ⟨T₀.card, T₀, hT₀, rfl⟩
  exact Nat.sInf_mem hS

/-- If `∅ ∉ ℋ`, then `ℋ.transversalENum = (ℋ.transversalNatNum : ℕ∞)`. -/
theorem transversalENum_eq_coe_transversalNatNum {ℋ : Finset (Finset α)}
    (hne : ∀ F ∈ ℋ, F.Nonempty) : ℋ.transversalENum = (ℋ.transversalNatNum : ℕ∞) := by
  obtain ⟨T, hT, hcard⟩ := exists_isTransversal_card_eq hne
  refine le_antisymm ?_ ?_
  · exact hcard ▸ hT.transversalENum_le_card
  · refine le_sInf ?_
    rintro _ ⟨T', hT', rfl⟩
    exact Nat.cast_le.mpr hT'.transversalNatNum_le_card

/-- If `∅ ∈ ℋ`, then `ℋ` admits no transversal and `ℋ.transversalENum = ⊤`. -/
theorem transversalENum_eq_top_of_empty_mem {ℋ : Finset (Finset α)} (hemp : ∅ ∈ ℋ) :
    ℋ.transversalENum = ⊤ := by
  have hno : ∀ T : Finset α, ¬ ℋ.IsTransversal T := fun T hT ↦ by
    obtain ⟨v, hv⟩ := hT ∅ hemp
    simp at hv
  rw [transversalENum_def]
  have himg : ((fun T : Finset α ↦ (T.card : ℕ∞)) '' {T : Finset α | ℋ.IsTransversal T}) = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro T hT _
    exact hno T hT
  rw [himg, sInf_empty]

/-- `ℋ.transversalENum = ⊤` if and only if `∅ ∈ ℋ`. -/
@[simp]
theorem transversalENum_eq_top_iff {ℋ : Finset (Finset α)} :
    ℋ.transversalENum = ⊤ ↔ ∅ ∈ ℋ := by
  refine ⟨fun htop ↦ ?_, transversalENum_eq_top_of_empty_mem⟩
  by_contra hne
  have hne' : ∀ F ∈ ℋ, F.Nonempty := fun F hF ↦ ne_empty_iff_nonempty.mp fun h0 ↦ hne (h0 ▸ hF)
  rw [transversalENum_eq_coe_transversalNatNum hne'] at htop
  exact ENat.natCast_ne_top _ htop

/-- When `ℋ` is nonempty and every member is nonempty, `1 ≤ ℋ.transversalNatNum`. -/
theorem one_le_transversalNatNum {ℋ : Finset (Finset α)} (hℋ : ℋ.Nonempty)
    (hne : ∀ F ∈ ℋ, F.Nonempty) : 1 ≤ ℋ.transversalNatNum := by
  obtain ⟨T, hT, hcard⟩ := exists_isTransversal_card_eq hne
  obtain ⟨F, hF⟩ := hℋ
  obtain ⟨v, hv⟩ := hT F hF
  have hpos : 0 < T.card := card_pos.mpr ⟨v, (mem_inter.mp hv).1⟩
  omega

/-- Monotonicity of `Finset.transversalNatNum` when the larger family has no empty member. -/
theorem transversalNatNum_mono {ℋ₁ ℋ₂ : Finset (Finset α)} (hsub : ℋ₁ ⊆ ℋ₂)
    (hne : ∀ F ∈ ℋ₂, F.Nonempty) : ℋ₁.transversalNatNum ≤ ℋ₂.transversalNatNum := by
  obtain ⟨T, hT, hcard⟩ := exists_isTransversal_card_eq hne
  exact hcard ▸ IsTransversal.transversalNatNum_le_card (fun F hF ↦ hT F (hsub hF))

/-- Bridge to `Hypergraph.vertexCoverNum`:
`ℋ.toSimpleHypergraph.vertexCoverNum = ℋ.transversalENum`. -/
theorem vertexCoverNum_toSimpleHypergraph_eq_transversalENum (ℋ : Finset (Finset α)) :
    ℋ.toSimpleHypergraph.vertexCoverNum = ℋ.transversalENum := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨T, hT, rfl⟩
    have hcov := isVertexCover_toSimpleHypergraph_iff.mpr hT
    simpa [Set.encard_coe_eq_coe_finsetCard] using hcov.vertexCoverNum_le_encard
  · refine le_sInf ?_
    rintro _ ⟨S, hS, rfl⟩
    by_cases hfin : S.Finite
    · let T : Finset α := hfin.toFinset
      have hT : ℋ.IsTransversal T := by
        rw [← isVertexCover_toSimpleHypergraph_iff]
        simpa [T, hfin.coe_toFinset] using hS
      have hle := hT.transversalENum_le_card
      simpa [T, hfin.encard_eq_coe_toFinset_card] using hle
    · rw [Set.Infinite.encard_eq hfin]
      exact le_top

end BasicProperties

/-! ### 3. Fractional Transversal Attainment, Duality, and Hypergraph Bridge -/

section FractionalProperties

variable {α : Type*} [Fintype α]

/-- Bridge between `Finset.IsFracTransversal` and `Hypergraph.IsFracVertexCover`. -/
theorem isFracTransversal_iff_isFracVertexCover {ℋ : Finset (Finset α)} {g : α → ℝ} :
    ℋ.IsFracTransversal g ↔
      ℋ.toSimpleHypergraph.IsFracVertexCover g ∧ ∀ v, g v ≤ 1 := by
  classical
  rw [isFracTransversal_iff, Hypergraph.isFracVertexCover_iff_sum_toFinset]
  constructor
  · rintro ⟨hg, hsum⟩
    refine ⟨⟨fun v ↦ (hg v).1, ?_⟩, fun v ↦ (hg v).2⟩
    rintro e ⟨F, hF, rfl⟩
    simpa using hsum F hF
  · rintro ⟨⟨h0, hsum⟩, h1⟩
    refine ⟨fun v ↦ ⟨h0 v, h1 v⟩, fun F hF ↦ ?_⟩
    have := hsum (F : Set α) (coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hF)
    simpa using this

/-- Allowing arbitrary nonnegative vertex weights without upper bound `1` gives the exact same
fractional transversal number `ℋ.fracTransversalNum`. -/
theorem fracTransversalNum_eq_sInf_isFracVertexCover (ℋ : Finset (Finset α)) :
    ℋ.fracTransversalNum =
      sInf (Hypergraph.fracVertexCoverCost ''
        {w : α → ℝ | ℋ.toSimpleHypergraph.IsFracVertexCover w}) := by
  classical
  by_cases hne : ∅ ∈ ℋ
  · have h1 : {g : α → ℝ | ℋ.IsFracTransversal g} = ∅ := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hg; exact not_le_of_gt zero_lt_one (by simpa using hg.2 ∅ hne)
    have h2 : {w : α → ℝ | ℋ.toSimpleHypergraph.IsFracVertexCover w} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hw
      have hsum := (Hypergraph.isFracVertexCover_iff_sum_toFinset.mp hw).2 (∅ : Finset α)
        (coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hne)
      exact not_le_of_gt zero_lt_one (by simpa using hsum)
    rw [fracTransversalNum_def, h1, h2]
    simp
  · have hne' : ∀ F ∈ ℋ, F.Nonempty :=
      fun F hF ↦ ne_empty_iff_nonempty.mp fun h0 ↦ hne (h0 ▸ hF)
    refine le_antisymm ?_ ?_
    · have h1_ne : (Hypergraph.fracVertexCoverCost ''
          {w : α → ℝ | ℋ.toSimpleHypergraph.IsFracVertexCover w}).Nonempty := by
        refine ⟨∑ _ : α, (1 : ℝ), fun _ ↦ 1, ?_, rfl⟩
        exact (isFracTransversal_iff_isFracVertexCover.mp
          ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun F hF ↦ by
            have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (hne' F hF).card_pos
            simpa using hcard⟩).1
      refine le_csInf h1_ne ?_
      rintro _ ⟨w, hw, rfl⟩
      let w' : α → ℝ := fun v ↦ min (w v) 1
      have hw' : ℋ.IsFracTransversal w' := by
        refine ⟨fun v ↦ ⟨le_min (hw.1 v) zero_le_one, min_le_right _ _⟩, fun F hF ↦ ?_⟩
        by_cases hex : ∃ u ∈ F, 1 ≤ w u
        · obtain ⟨u, huF, hu1⟩ := hex
          have hle : w' u ≤ ∑ v ∈ F, w' v :=
            single_le_sum (fun v _ ↦ le_min (hw.1 v) zero_le_one) huF
          exact (le_min hu1 le_rfl).trans hle
        · push Not at hex
          have hsub : ∑ v ∈ F, w' v = ∑ v ∈ F, w v :=
            sum_congr rfl fun v hv ↦ min_eq_left (hex v hv).le
          rw [hsub]
          have := (Hypergraph.isFracVertexCover_iff_sum_toFinset.mp hw).2 (F : Set α)
            (coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hF)
          simpa using this
      calc ℋ.fracTransversalNum ≤ ∑ v : α, w' v := hw'.fracTransversalNum_le_sum
        _ ≤ ∑ v : α, w v := sum_le_sum fun v _ ↦ min_le_left _ _
        _ = Hypergraph.fracVertexCoverCost w := rfl
    · have h0_ne : ((fun g : α → ℝ ↦ ∑ v : α, g v) ''
          {g : α → ℝ | ℋ.IsFracTransversal g}).Nonempty := by
        refine ⟨∑ _ : α, (1 : ℝ), fun _ ↦ 1, ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun F hF ↦ ?_⟩, rfl⟩
        have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (hne' F hF).card_pos
        simpa using hcard
      refine le_csInf h0_ne ?_
      rintro _ ⟨g, hg, rfl⟩
      exact csInf_le ⟨0, by rintro _ ⟨w, hw, rfl⟩; exact hw.fracVertexCoverCost_nonneg⟩
        ⟨g, (isFracTransversal_iff_isFracVertexCover.mp hg).1, rfl⟩

/-- Compactness attainment: when every set in `ℋ` is nonempty, there exists a fractional transversal
`g : α → ℝ` of `ℋ` attaining `∑ v : α, g v = ℋ.fracTransversalNum`. -/
theorem IsFracTransversal.exists_min {ℋ : Finset (Finset α)} (hne : ∀ F ∈ ℋ, F.Nonempty) :
    ∃ g : α → ℝ, ℋ.IsFracTransversal g ∧ ∑ v : α, g v = ℋ.fracTransversalNum := by
  let S : Set (α → ℝ) := {g : α → ℝ | ℋ.IsFracTransversal g}
  have hS_ne : S.Nonempty :=
    ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun F hF ↦ by
      have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast (hne F hF).card_pos
      simpa using hcard⟩
  have hcube : IsCompact (Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_sub : S ⊆ Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) 1 :=
    fun g hg v _ ↦ hg.1 v
  have hS_closed : IsClosed S := by
    have heq : S = (Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) 1) ∩
        ⋂ F ∈ ℋ, {g : α → ℝ | 1 ≤ ∑ v ∈ F, g v} := by
      ext g
      simp only [S, Set.mem_ofPred_eq, isFracTransversal_iff, Set.mem_inter_iff, Set.mem_pi,
        Set.mem_univ, forall_true_left, Set.mem_iInter]
    rw [heq]
    refine (isClosed_set_pi fun _ _ ↦ isClosed_Icc).inter
      (isClosed_biInter fun F _ ↦ isClosed_le continuous_const (by fun_prop))
  have hS_comp : IsCompact S := hcube.of_isClosed_subset hS_closed hS_sub
  have hcont : Continuous fun g : α → ℝ ↦ ∑ v : α, g v := by fun_prop
  obtain ⟨g, hgS, hg_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  refine ⟨g, hgS, le_antisymm ?_ (hgS.fracTransversalNum_le_sum)⟩
  refine le_csInf ⟨∑ v, g v, g, hgS, rfl⟩ ?_
  rintro _ ⟨g', hg', rfl⟩
  exact hg_min hg'

/-- When `∅ ∈ ℋ`, no fractional transversal exists so `ℋ.fracTransversalNum = 0`. -/
theorem fracTransversalNum_eq_zero_of_empty_mem {ℋ : Finset (Finset α)} (hemp : ∅ ∈ ℋ) :
    ℋ.fracTransversalNum = 0 := by
  have h1 : {g : α → ℝ | ℋ.IsFracTransversal g} = ∅ := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hg; exact not_le_of_gt zero_lt_one (by simpa using hg.2 ∅ hemp)
  rw [fracTransversalNum_def, h1, Set.image_empty, Real.sInf_empty]

/-- The fractional transversal number is always nonnegative. -/
theorem fracTransversalNum_nonneg (ℋ : Finset (Finset α)) : 0 ≤ ℋ.fracTransversalNum := by
  by_cases hne : ∅ ∈ ℋ
  · exact (fracTransversalNum_eq_zero_of_empty_mem hne).ge
  · have hne' : ∀ F ∈ ℋ, F.Nonempty :=
      fun F hF ↦ ne_empty_iff_nonempty.mp fun h0 ↦ hne (h0 ▸ hF)
    obtain ⟨g, hg, heq⟩ := IsFracTransversal.exists_min hne'
    rw [← heq]
    exact sum_nonneg fun v _ ↦ (hg.1 v).1

/-- Monotonicity of `Finset.fracTransversalNum` when the larger family has no empty member. -/
theorem fracTransversalNum_mono {ℋ₁ ℋ₂ : Finset (Finset α)} (hsub : ℋ₁ ⊆ ℋ₂)
    (hne : ∀ F ∈ ℋ₂, F.Nonempty) : ℋ₁.fracTransversalNum ≤ ℋ₂.fracTransversalNum := by
  obtain ⟨g, hg, heq⟩ := IsFracTransversal.exists_min hne
  exact heq ▸ (hg.mono hsub).fracTransversalNum_le_sum

/-- When `ℋ` is nonempty and every member is nonempty, `1 ≤ ℋ.fracTransversalNum`. -/
theorem one_le_fracTransversalNum {ℋ : Finset (Finset α)} (hℋ : ℋ.Nonempty)
    (hne : ∀ F ∈ ℋ, F.Nonempty) : 1 ≤ ℋ.fracTransversalNum := by
  obtain ⟨g, hg, heq⟩ := IsFracTransversal.exists_min hne
  obtain ⟨F, hF⟩ := hℋ
  calc (1 : ℝ) ≤ ∑ v ∈ F, g v := hg.2 F hF
    _ ≤ ∑ v : α, g v := sum_le_univ_sum_of_nonneg fun v ↦ (hg.1 v).1
    _ = ℋ.fracTransversalNum := heq

/-- Weak LP duality: whenever every member of `ℋ` is nonempty,
`ℋ.fracTransversalNum ≤ (ℋ.transversalNatNum : ℝ)`. -/
theorem fracTransversalNum_le_transversalNatNum [DecidableEq α] {ℋ : Finset (Finset α)}
    (hne : ∀ F ∈ ℋ, F.Nonempty) : ℋ.fracTransversalNum ≤ (ℋ.transversalNatNum : ℝ) := by
  obtain ⟨T, hT, hcard⟩ := exists_isTransversal_card_eq hne
  let g : α → ℝ := fun v ↦ if v ∈ T then 1 else 0
  have hg : ℋ.IsFracTransversal g := by
    refine ⟨fun v ↦ by dsimp [g]; split_ifs <;> norm_num, fun F hF ↦ ?_⟩
    obtain ⟨u, hu⟩ := hT F hF
    rw [mem_inter] at hu
    have h1 : g u ≤ ∑ v ∈ F, g v :=
      single_le_sum (fun v _ ↦ by dsimp [g]; split_ifs <;> norm_num) hu.2
    simpa [g, hu.1] using h1
  calc ℋ.fracTransversalNum ≤ ∑ v : α, g v := hg.fracTransversalNum_le_sum
    _ = (T.card : ℝ) := by simp [g]
    _ = (ℋ.transversalNatNum : ℝ) := by exact_mod_cast hcard

/-- Uniform fractional transversal bound: if `1 ≤ m` and `m ≤ F.card` for every `F ∈ ℋ`, then
`ℋ.fracTransversalNum ≤ (Fintype.card α : ℝ) / (m : ℝ)`. -/
theorem fracTransversalNum_le_card_div_of_forall_le_card {ℋ : Finset (Finset α)} {m : ℕ}
    (hm : 1 ≤ m) (hcard : ∀ F ∈ ℋ, m ≤ F.card) :
    ℋ.fracTransversalNum ≤ (Fintype.card α : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let g : α → ℝ := fun _ ↦ 1 / (m : ℝ)
  have hg : ℋ.IsFracTransversal g := by
    refine ⟨fun _ ↦ ⟨div_nonneg zero_le_one hm_pos.le, div_le_one_of_le₀ hm_ge1 hm_pos.le⟩,
      fun F hF ↦ ?_⟩
    rw [sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ hm_pos, one_mul]
    exact_mod_cast hcard F hF
  calc ℋ.fracTransversalNum ≤ ∑ _ : α, (1 / (m : ℝ)) := hg.fracTransversalNum_le_sum
    _ = (Fintype.card α : ℝ) / (m : ℝ) := by simp [div_eq_mul_inv]

end FractionalProperties

end Finset
