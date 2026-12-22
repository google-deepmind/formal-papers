module

public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Clique Saturation Defect and Heavy-Light Degree Bounds

This module establishes the finite combinatorial core underlying edge bounds for
`s`-matching-saturated `k`-uniform hypergraphs below maximum clique size:

1. **Exterior subfamilies and clique link families**: `Finset.cliqueOutSubfamily` (`ℱ_out`, members
   of `ℱ` not contained in a clique `K`) and `Finset.cliqueLinkFamily` (`L_x`, `(k - 1)`-subsets
   `A ⊆ K` forming an edge with `x`), together with uniformity inheritance and the exact edge split
   `#ℱ = (#K).choose k + #(cliqueOutSubfamily K ℱ)`.
2. **Disjoint `k`-set partitions and matching defect bounds**: partitioning any finite set of size
   at least `k * m` into `m` pairwise-disjoint `k`-subsets, the universal clique-size bound
   `#K ≤ k * s + k - 1`, the exterior matching defect inequality
   `∑ F ∈ N, #(F \ K) ≤ k * s + k - 1 - #K`, and `setMatchingNum (cliqueOutSubfamily K ℱ) ≤ r`.
3. **Link vertex-cover and uniform exterior degree bounds**: for every `x ∉ K` outside a maximum
   `k`-clique `K` of an `s`-matching-saturated `k`-uniform family `ℱ`, constructing a vertex cover
   `S ⊆ K` of `cliqueLinkFamily k K x ℱ` of size at most `r * (k - 1)`, deducing
   `#(cliqueLinkFamily k K x ℱ) ≤ r * (k - 1) * (#K - 1).choose (k - 2)` and the uniform exterior
   vertex degree bound across all `x : α`.
4. **Heavy-light degree decomposition and combinatorial saturated clique inequality**: splitting a
   `k`-uniform family `𝒢` with `setMatchingNum 𝒢 ≤ r` at heavy-degree threshold
   `D = k * r * (n - 2).choose (k - 2)` and assembling the exact natural-number inequality
   `Finset.card_le_saturatedClique_combinatorial_bound`.
5. **Concrete non-vacuity witness**: an explicit `2`-matching-saturated `3`-uniform family on
   `Fin 10` with `3`-clique number `6` satisfying every hypothesis of the main theorem.

## Main declarations

- `Finset.cliqueOutSubfamily`, `Finset.cliqueOutSubfamily_def`, `Finset.mem_cliqueOutSubfamily`,
  `Finset.sized_cliqueOutSubfamily`, `Finset.card_eq_choose_add_card_cliqueOutSubfamily`.
- `Finset.cliqueLinkFamily`, `Finset.cliqueLinkFamily_def`, `Finset.mem_cliqueLinkFamily`.
- `Finset.exists_pairwiseDisjoint_powersetCard_of_mul_le_card`,
  `Finset.card_le_of_isSetClique_of_setMatchingNum_le`,
  `Finset.sum_card_sdiff_le_of_isSetMatching_cliqueOutSubfamily`,
  `Finset.setMatchingNum_cliqueOutSubfamily_le`.
- `Finset.exists_isSetVertexCover_cliqueLinkFamily`, `Finset.card_cliqueLinkFamily_le`,
  `Finset.card_filter_mem_cliqueOutSubfamily_le`.
- `Finset.card_le_of_setMatchingNum_le_heavy_light`, `Finset.choose_add_mul_choose_pred_le`,
  `Finset.card_le_saturatedClique_combinatorial_bound`.
- `Finset.exists_nontrivial_cliqueSaturationDefect_witness`.

## References

* Mingyang Guo, Hongliang Lu, *A stability result for almost perfect matchings*,
  arXiv:2404.09720 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Nat

namespace Finset

universe u

/-! ### 1. Exterior subfamilies and clique link families -/

section Definitions

/-- Given a subset `K : Finset α` and a finite set family `ℱ : Finset (Finset α)`, the *exterior
subfamily* `cliqueOutSubfamily K ℱ` consists of all members `F ∈ ℱ` not contained in `K`. -/
def cliqueOutSubfamily {α : Type*} [DecidableEq α] (K : Finset α)
    (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  ℱ.filter (fun F ↦ ¬ F ⊆ K)

/-- Definitional unfolding of `Finset.cliqueOutSubfamily`. -/
theorem cliqueOutSubfamily_def {α : Type*} [DecidableEq α] (K : Finset α)
    (ℱ : Finset (Finset α)) :
    cliqueOutSubfamily K ℱ = ℱ.filter (fun F ↦ ¬ F ⊆ K) := rfl

/-- Membership characterization for `Finset.cliqueOutSubfamily`. -/
@[simp, grind =]
theorem mem_cliqueOutSubfamily {α : Type*} [DecidableEq α] {K : Finset α}
    {ℱ : Finset (Finset α)} {F : Finset α} :
    F ∈ cliqueOutSubfamily K ℱ ↔ F ∈ ℱ ∧ ¬ F ⊆ K := by
  rw [cliqueOutSubfamily_def, mem_filter]

/-- Given a uniformity `k : ℕ`, a subset `K : Finset α`, a vertex `x : α`, and a finite set family
`ℱ : Finset (Finset α)`, the *clique link family* `cliqueLinkFamily k K x ℱ` consists of all
`(k - 1)`-subsets `A ⊆ K` such that `insert x A ∈ ℱ`. -/
def cliqueLinkFamily {α : Type*} [DecidableEq α] (k : ℕ) (K : Finset α) (x : α)
    (ℱ : Finset (Finset α)) : Finset (Finset α) :=
  (K.powersetCard (k - 1)).filter (fun A ↦ insert x A ∈ ℱ)

/-- Definitional unfolding of `Finset.cliqueLinkFamily`. -/
theorem cliqueLinkFamily_def {α : Type*} [DecidableEq α] (k : ℕ) (K : Finset α) (x : α)
    (ℱ : Finset (Finset α)) :
    cliqueLinkFamily k K x ℱ =
      (K.powersetCard (k - 1)).filter (fun A ↦ insert x A ∈ ℱ) := rfl

/-- Membership characterization for `Finset.cliqueLinkFamily`. -/
@[simp, grind =]
theorem mem_cliqueLinkFamily {α : Type*} [DecidableEq α] {k : ℕ} {K : Finset α} {x : α}
    {ℱ : Finset (Finset α)} {A : Finset α} :
    A ∈ cliqueLinkFamily k K x ℱ ↔ A ⊆ K ∧ #A = k - 1 ∧ insert x A ∈ ℱ := by
  rw [cliqueLinkFamily_def, mem_filter, mem_powersetCard, and_assoc]

/-- The exterior subfamily `cliqueOutSubfamily K ℱ` inherits `k`-uniformity from `ℱ`. -/
theorem sized_cliqueOutSubfamily {α : Type*} [DecidableEq α] {k : ℕ} {K : Finset α}
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    ((cliqueOutSubfamily K ℱ : Finset (Finset α)) : Set (Finset α)).Sized k :=
  fun _F hF ↦ hsz (mem_cliqueOutSubfamily.mp hF).1

private lemma card_filter_add_not {β : Type*} (s : Finset β) (p : β → Prop)
    [DecidablePred p] :
    #(s.filter p) + #(s.filter (fun x ↦ ¬ p x)) = #s := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter (fun x ↦ ¬ p x)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
    ext x
    simp only [mem_union, mem_filter]
    tauto
  rw [← card_union_of_disjoint hdisj, hunion]

/-- For any `k`-uniform family `ℱ` and any `k`-clique `K` in `ℱ`, the cardinality of `ℱ` splits
as `(#K).choose k + #(cliqueOutSubfamily K ℱ)`. -/
theorem card_eq_choose_add_card_cliqueOutSubfamily {α : Type*} [DecidableEq α] {k : ℕ}
    {K : Finset α} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hK : IsSetClique k ℱ K) :
    #ℱ = (#K).choose k + #(cliqueOutSubfamily K ℱ) := by
  have hpart := card_filter_add_not ℱ (fun F ↦ F ⊆ K)
  have hcl_eq : ℱ.filter (fun F ↦ F ⊆ K) = K.powersetCard k := by
    ext F
    rw [mem_filter, mem_powersetCard]
    refine ⟨fun ⟨hFℱ, hFK⟩ ↦ ⟨hFK, hsz hFℱ⟩, fun ⟨hFK, hFk⟩ ↦ ?_⟩
    exact ⟨isSetClique_iff.mp hK hFK hFk, hFK⟩
  rw [hcl_eq, card_powersetCard, ← cliqueOutSubfamily_def] at hpart
  exact hpart.symm

end Definitions

/-! ### 2. Disjoint `k`-set partitions and matching defect bounds -/

section MatchingDefect

/-- Every finite set `U` of cardinality at least `k * m` (`1 ≤ k`) contains `m` pairwise-disjoint
`k`-element subsets. -/
theorem exists_pairwiseDisjoint_powersetCard_of_mul_le_card {α : Type*} {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℕ, ∀ U : Finset α, k * m ≤ #U →
      ∃ M₀ : Finset (Finset α),
        M₀ ⊆ U.powersetCard k ∧ (M₀ : Set (Finset α)).PairwiseDisjoint id ∧ #M₀ = m := by
  classical
  intro m
  induction m with
  | zero =>
    intro U _
    refine ⟨∅, empty_subset _, ?_, card_empty⟩
    rw [coe_empty]
    exact Set.pairwiseDisjoint_empty
  | succ m ih =>
    intro U hU
    have hkU : k ≤ #U := by
      have hmul : k * (m + 1) = k * m + k := by ring
      omega
    obtain ⟨A, hAU, hAk⟩ := exists_subset_card_eq hkU
    have hUA : k * m ≤ #(U \ A) := by
      rw [card_sdiff_of_subset hAU, hAk]
      have hmul : k * (m + 1) = k * m + k := by ring
      omega
    obtain ⟨M₀, hM₀sub, hM₀disj, hM₀card⟩ := ih (U \ A) hUA
    have hAM₀ : A ∉ M₀ := fun hmem ↦ by
      have hsub := (mem_powersetCard.mp (hM₀sub hmem)).1
      obtain ⟨x, hxA⟩ := card_pos.mp (by omega : 0 < #A)
      exact Finset.disjoint_left.mp disjoint_sdiff_self_right hxA (hsub hxA)
    refine ⟨insert A M₀, ?_, ?_, ?_⟩
    · refine insert_subset (mem_powersetCard.mpr ⟨hAU, hAk⟩) ?_
      exact hM₀sub.trans (powersetCard_mono sdiff_subset)
    · rw [coe_insert]
      refine hM₀disj.insert fun B hB _ ↦ ?_
      exact disjoint_sdiff_self_right.mono_right (mem_powersetCard.mp (hM₀sub hB)).1
    · rw [card_insert_of_notMem hAM₀, hM₀card]

private lemma isSetMatching_union_of_cross_disjoint {α : Type*} [DecidableEq α]
    {M₁ M₂ ℱ : Finset (Finset α)} (h1 : IsSetMatching M₁ ℱ) (h2 : IsSetMatching M₂ ℱ)
    (hne : ∀ F ∈ M₁, F ≠ ∅) (hcross : ∀ F₁ ∈ M₁, ∀ F₂ ∈ M₂, Disjoint F₁ F₂) :
    IsSetMatching (M₁ ∪ M₂) ℱ ∧ #(M₁ ∪ M₂) = #M₁ + #M₂ := by
  have hdisjM : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro F hF1 hF2
    exact hne F hF1 (disjoint_self.mp (hcross F hF1 F hF2))
  refine ⟨?_, card_union_of_disjoint hdisjM⟩
  rw [isSetMatching_iff]
  refine ⟨union_subset (isSetMatching_iff.mp h1).1 (isSetMatching_iff.mp h2).1, ?_⟩
  intro A hA B hB hAB
  rcases mem_union.mp hA with hA1 | hA2
  · rcases mem_union.mp hB with hB1 | hB2
    · exact (isSetMatching_iff.mp h1).2 A hA1 B hB1 hAB
    · exact hcross A hA1 B hB2
  · rcases mem_union.mp hB with hB1 | hB2
    · exact (hcross B hB1 A hA2).symm
    · exact (isSetMatching_iff.mp h2).2 A hA2 B hB2 hAB

/-- Every `k`-clique `K` (`1 ≤ k`) in a family `ℱ` with `setMatchingNum ℱ ≤ s` has cardinality at
most `k * s + k - 1`. -/
theorem card_le_of_isSetClique_of_setMatchingNum_le {α : Type*} {k s : ℕ} (hk : 1 ≤ k)
    {K : Finset α} {ℱ : Finset (Finset α)} (hK : IsSetClique k ℱ K)
    (hν : setMatchingNum ℱ ≤ s) :
    #K ≤ k * s + k - 1 := by
  by_contra hgt
  have hmul : k * (s + 1) ≤ #K := by
    have heq : k * (s + 1) = k * s + k := by ring
    omega
  obtain ⟨M₀, hM₀sub, hM₀disj, hM₀card⟩ :=
    exists_pairwiseDisjoint_powersetCard_of_mul_le_card hk (s + 1) K hmul
  have hM₀ℱ : M₀ ⊆ ℱ := hM₀sub.trans (isSetClique_iff_powersetCard_subset.mp hK)
  have hle : #M₀ ≤ setMatchingNum ℱ :=
    le_setMatchingNum_of_isSetMatching (isSetMatching_def M₀ ℱ |>.mpr ⟨hM₀ℱ, hM₀disj⟩)
  omega

private lemma sum_card_sdiff_le_of_isSetMatching_aux {α : Type*} [DecidableEq α] {k s : ℕ}
    (hk : 1 ≤ k) {K : Finset α} {ℱ N : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hν : setMatchingNum ℱ ≤ s)
    (hK : IsSetClique k ℱ K) (hN : IsSetMatching N ℱ) :
    ∑ F ∈ N, #(F \ K) ≤ k * s + k - 1 - #K := by
  have hK_ub : #K ≤ k * s + k - 1 := card_le_of_isSetClique_of_setMatchingNum_le hk hK hν
  have hN_le_s : #N ≤ s := (le_setMatchingNum_of_isSetMatching hN).trans hν
  by_contra hgt
  let U := N.biUnion (fun F ↦ F ∩ K)
  have hUK : U ⊆ K := fun x hx ↦ by
    obtain ⟨F, _, hxFK⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hxFK).2
  have hUdisj : (N : Set (Finset α)).PairwiseDisjoint (fun F ↦ F ∩ K) := by
    intro F hF G hG hFG
    exact ((isSetMatching_iff.mp hN).2 F hF G hG hFG).mono inter_subset_left inter_subset_left
  have hUcard : #U = ∑ F ∈ N, #(F ∩ K) := card_biUnion hUdisj
  have hsum_parts : (∑ F ∈ N, #(F ∩ K)) + (∑ F ∈ N, #(F \ K)) = k * #N := by
    rw [← sum_add_distrib]
    have hcongr : ∑ F ∈ N, (#(F ∩ K) + #(F \ K)) = ∑ _F ∈ N, k := by
      refine sum_congr rfl fun F hFN ↦ ?_
      rw [add_comm, card_sdiff_add_card_inter]
      exact hsz ((isSetMatching_iff.mp hN).1 hFN)
    rw [hcongr, sum_const, Nat.nsmul_eq_mul, mul_comm]
  have hsdiff_K : #(K \ U) + #U = #K := card_sdiff_add_card_eq_card hUK
  have hmul_split : k * (s + 1 - #N) + k * #N = k * s + k := by
    rw [← Nat.mul_add]
    have hsub : s + 1 - #N + #N = s + 1 := Nat.sub_add_cancel (by omega)
    rw [hsub]
    ring
  have hKU_lb : k * (s + 1 - #N) ≤ #(K \ U) := by
    have h1 : 1 ≤ k * s + k := by
      have : 0 ≤ k * s := Nat.zero_le _
      omega
    omega
  obtain ⟨M₀, hM₀sub, hM₀disj, hM₀card⟩ :=
    exists_pairwiseDisjoint_powersetCard_of_mul_le_card hk (s + 1 - #N) (K \ U) hKU_lb
  have hM₀ℱ : IsSetMatching M₀ ℱ := by
    rw [isSetMatching_def]
    refine ⟨?_, hM₀disj⟩
    exact hM₀sub.trans ((powersetCard_mono sdiff_subset).trans
      (isSetClique_iff_powersetCard_subset.mp hK))
  have hNne : ∀ F ∈ N, F ≠ ∅ := fun F hFN hFe ↦ by
    have hFk := hsz ((isSetMatching_iff.mp hN).1 hFN)
    rw [hFe, card_empty] at hFk
    omega
  have hcross : ∀ F ∈ N, ∀ B ∈ M₀, Disjoint F B := by
    intro F hFN B hBM₀
    rw [Finset.disjoint_left]
    intro x hxF hxB
    have hxKU := (mem_powersetCard.mp (hM₀sub hBM₀)).1 hxB
    obtain ⟨hxK, hxnotU⟩ := mem_sdiff.mp hxKU
    exact hxnotU (mem_biUnion.mpr ⟨F, hFN, mem_inter.mpr ⟨hxF, hxK⟩⟩)
  obtain ⟨hunion_match, hunion_card⟩ :=
    isSetMatching_union_of_cross_disjoint hN hM₀ℱ hNne hcross
  have hle_ν : #(N ∪ M₀) ≤ setMatchingNum ℱ := le_setMatchingNum_of_isSetMatching hunion_match
  rw [hunion_card, hM₀card] at hle_ν
  omega

/-- **Matching Defect Bound**: for any `k`-uniform family `ℱ` (`1 ≤ k`) with
`setMatchingNum ℱ ≤ s`, any `k`-clique `K` in `ℱ`, and any set matching `N` in
`cliqueOutSubfamily K ℱ`, the total exterior vertex count satisfies
`∑ F ∈ N, #(F \ K) ≤ k * s + k - 1 - #K`. -/
theorem sum_card_sdiff_le_of_isSetMatching_cliqueOutSubfamily {α : Type*} [DecidableEq α]
    {k s : ℕ} (hk : 1 ≤ k) {K : Finset α} {ℱ N : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hν : setMatchingNum ℱ ≤ s)
    (hK : IsSetClique k ℱ K) (hN : IsSetMatching N (cliqueOutSubfamily K ℱ)) :
    ∑ F ∈ N, #(F \ K) ≤ k * s + k - 1 - #K :=
  sum_card_sdiff_le_of_isSetMatching_aux hk hsz hν hK (hN.mono_right (filter_subset _ _))

/-- For any `k`-uniform family `ℱ` (`1 ≤ k`) with `setMatchingNum ℱ ≤ s` and any `k`-clique `K`
in `ℱ`, the exterior subfamily satisfies
`setMatchingNum (cliqueOutSubfamily K ℱ) ≤ k * s + k - 1 - #K`. -/
theorem setMatchingNum_cliqueOutSubfamily_le {α : Type*} [DecidableEq α] {k s : ℕ}
    (hk : 1 ≤ k) {K : Finset α} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hν : setMatchingNum ℱ ≤ s)
    (hK : IsSetClique k ℱ K) :
    setMatchingNum (cliqueOutSubfamily K ℱ) ≤ k * s + k - 1 - #K := by
  rw [setMatchingNum_le_iff]
  intro N hN
  have hones : #N ≤ ∑ F ∈ N, #(F \ K) := by
    calc #N = ∑ _F ∈ N, 1 := by simp
      _ ≤ ∑ F ∈ N, #(F \ K) := by
          refine sum_le_sum fun F hFN ↦ ?_
          have hnot : ¬ F ⊆ K := (mem_cliqueOutSubfamily.mp ((isSetMatching_iff.mp hN).1 hFN)).2
          exact card_pos.mpr (sdiff_nonempty.mpr hnot)
  exact hones.trans (sum_card_sdiff_le_of_isSetMatching_cliqueOutSubfamily hk hsz hν hK hN)

end MatchingDefect

/-! ### 3. Link transversals and exterior vertex degrees under matching saturation -/

section SaturationLinkAndDegree

/-- For any `s`-matching-saturated `k`-uniform family `ℱ` (`2 ≤ k`), any maximum `k`-clique `K`
(`#K = setCliqueNum k ℱ`), and any vertex `x ∉ K`, the clique link family
`cliqueLinkFamily k K x ℱ` admits a vertex cover `S ⊆ K` of cardinality at most
`(k * s + k - 1 - #K) * (k - 1)`. -/
theorem exists_isSetVertexCover_cliqueLinkFamily {α : Type*} [Fintype α] [DecidableEq α]
    {k s : ℕ} (hk : 2 ≤ k) {ℱ : Finset (Finset α)} (hsat : IsSetMatchingSaturated k s ℱ)
    {K : Finset α} (hK : IsSetClique k ℱ K) (hK_max : #K = setCliqueNum k ℱ)
    {x : α} (hxK : x ∉ K) :
    ∃ S : Finset α, S ⊆ K ∧
      IsSetVertexCover (cliqueLinkFamily k K x ℱ) S ∧
      #S ≤ (k * s + k - 1 - #K) * (k - 1) := by
  obtain ⟨hsz, hν, hsat_ins⟩ := isSetMatchingSaturated_iff.mp hsat
  have hk1 : 1 ≤ k := by omega
  have hnot_cl : ¬ IsSetClique k ℱ (insert x K) := fun hcl ↦ by
    have hle := card_le_setCliqueNum_of_isSetClique hcl
    rw [card_insert_of_notMem hxK, ← hK_max] at hle
    omega
  rw [isSetClique_iff] at hnot_cl
  push Not at hnot_cl
  obtain ⟨E, hEsub, hEk, hEnot⟩ := hnot_cl
  have hxE : x ∈ E := by
    by_contra hxnotE
    have hEK : E ⊆ K := fun y hyE ↦ by
      rcases mem_insert.mp (hEsub hyE) with rfl | hyK
      · exact (hxnotE hyE).elim
      · exact hyK
    exact hEnot (isSetClique_iff.mp hK hEK hEk)
  let B := E.erase x
  have hBK : B ⊆ K := fun y hyB ↦ by
    obtain ⟨hyne, hyE⟩ := mem_erase.mp hyB
    exact (mem_insert.mp (hEsub hyE)).resolve_left hyne
  have hBcard : #B = k - 1 := by
    rw [card_erase_of_mem hxE, hEk]
  have hE_eq : insert x B = E := insert_erase hxE
  have hν_ins : setMatchingNum (insert E ℱ) = s + 1 := hsat_ins hEk hEnot
  obtain ⟨M_full, hM_full, hM_full_card⟩ :=
    exists_isSetMatching_card_eq_setMatchingNum (insert E ℱ)
  have hEM : E ∈ M_full := by
    by_contra hnotmem
    have hsubℱ : M_full ⊆ ℱ := fun F hFM ↦ by
      rcases mem_insert.mp ((isSetMatching_iff.mp hM_full).1 hFM) with rfl | hFℱ
      · exact (hnotmem hFM).elim
      · exact hFℱ
    have hM_in_ℱ : IsSetMatching M_full ℱ :=
      ⟨hsubℱ, (isSetMatching_def M_full (insert E ℱ) |>.mp hM_full).2⟩
    have hle := (le_setMatchingNum_of_isSetMatching hM_in_ℱ).trans hν
    omega
  let M := M_full.erase E
  have hMcard : #M = s := by
    rw [card_erase_of_mem hEM, hM_full_card, hν_ins]
    omega
  have hMsub : M ⊆ ℱ := fun F hFM ↦ by
    obtain ⟨hFE, hFM_full⟩ := mem_erase.mp hFM
    exact (mem_insert.mp ((isSetMatching_iff.mp hM_full).1 hFM_full)).resolve_left hFE
  have hM_match : IsSetMatching M ℱ :=
    ⟨hMsub, (isSetMatching_def M_full (insert E ℱ) |>.mp hM_full).2.subset (erase_subset _ _)⟩
  have hM_disjE : ∀ F ∈ M, Disjoint F E := fun F hFM ↦ by
    obtain ⟨hFE, hFM_full⟩ := mem_erase.mp hFM
    exact (isSetMatching_iff.mp hM_full).2 F hFM_full E hEM hFE
  let M₁ := M.filter (fun F ↦ ¬ F ⊆ K)
  let M₂ := M.filter (fun F ↦ F ⊆ K)
  let S := M₁.biUnion (fun F ↦ F ∩ K)
  have hSK : S ⊆ K := fun y hyS ↦ by
    obtain ⟨F, _, hyFK⟩ := mem_biUnion.mp hyS
    exact (mem_inter.mp hyFK).2
  have hM₁_out : IsSetMatching M₁ (cliqueOutSubfamily K ℱ) := by
    rw [isSetMatching_def]
    refine ⟨fun F hF ↦ ?_, (isSetMatching_def M ℱ |>.mp hM_match).2.subset (filter_subset _ _)⟩
    obtain ⟨hFM, hFnotK⟩ := mem_filter.mp hF
    exact mem_cliqueOutSubfamily.mpr ⟨hMsub hFM, hFnotK⟩
  have hM₁_le_r : #M₁ ≤ k * s + k - 1 - #K :=
    (le_setMatchingNum_of_isSetMatching hM₁_out).trans
      (setMatchingNum_cliqueOutSubfamily_le hk1 hsz hν hK)
  have hM_part : #M₂ + #M₁ = s := by
    have hp := card_filter_add_not M (fun F ↦ F ⊆ K)
    rw [hMcard] at hp
    exact hp
  have hM₁_disj : (M₁ : Set (Finset α)).PairwiseDisjoint (fun F ↦ F ∩ K) := by
    intro F hF G hG hFG
    exact ((isSetMatching_iff.mp hM_match).2 F (mem_filter.mp hF).1 G (mem_filter.mp hG).1 hFG).mono
      inter_subset_left inter_subset_left
  have hScard_eq : #S = ∑ F ∈ M₁, #(F ∩ K) := card_biUnion hM₁_disj
  have hScard_le : #S ≤ (k * s + k - 1 - #K) * (k - 1) := by
    have hsum1 : ∑ F ∈ M₁, #(F ∩ K) ≤ ∑ _F ∈ M₁, (k - 1) := by
      refine sum_le_sum fun F hF ↦ ?_
      obtain ⟨hFM, hnotK⟩ := mem_filter.mp hF
      have hFk : #F = k := hsz (hMsub hFM)
      have hsdiff_pos : 1 ≤ #(F \ K) := card_pos.mpr (sdiff_nonempty.mpr hnotK)
      have htot := card_sdiff_add_card_inter F K
      omega
    rw [sum_const, Nat.nsmul_eq_mul] at hsum1
    calc #S = ∑ F ∈ M₁, #(F ∩ K) := hScard_eq
      _ ≤ #M₁ * (k - 1) := hsum1
      _ ≤ (k * s + k - 1 - #K) * (k - 1) := Nat.mul_le_mul_right (k - 1) hM₁_le_r
  refine ⟨S, hSK, isSetVertexCover_iff.mpr fun A hAL hAS_disj ↦ ?_, hScard_le⟩
  obtain ⟨hAK, hAk, hxA_mem⟩ := mem_cliqueLinkFamily.mp hAL
  let V := M₂.biUnion id
  have hVcard : #V = k * (s - #M₁) := by
    have hVdisj : (M₂ : Set (Finset α)).PairwiseDisjoint id :=
      (isSetMatching_def M ℱ |>.mp hM_match).2.subset (filter_subset _ _)
    rw [card_biUnion hVdisj]
    have hcongr : ∑ F ∈ M₂, #(id F) = ∑ _F ∈ M₂, k :=
      sum_congr rfl fun F hF ↦ hsz (hMsub (mem_filter.mp hF).1)
    rw [hcongr, sum_const, Nat.nsmul_eq_mul]
    have hM₂_eq : #M₂ = s - #M₁ := by omega
    rw [hM₂_eq, mul_comm]
  have hVS_disj : Disjoint V S := by
    rw [Finset.disjoint_left]
    intro y hyV hyS
    obtain ⟨F₂, hF₂, hyF₂⟩ := mem_biUnion.mp hyV
    obtain ⟨F₁, hF₁, hyF₁K⟩ := mem_biUnion.mp hyS
    obtain ⟨hF₂M, hF₂K⟩ := mem_filter.mp hF₂
    obtain ⟨hF₁M, hF₁notK⟩ := mem_filter.mp hF₁
    have hne : F₂ ≠ F₁ := fun heq ↦ hF₁notK (heq ▸ hF₂K)
    exact Finset.disjoint_left.mp ((isSetMatching_iff.mp hM_match).2 F₂ hF₂M F₁ hF₁M hne)
      hyF₂ (mem_inter.mp hyF₁K).1
  have hVS_sub : V ∪ S ⊆ K \ B := by
    intro y hy
    rcases mem_union.mp hy with hyV | hyS
    · obtain ⟨F₂, hF₂, hyF₂⟩ := mem_biUnion.mp hyV
      obtain ⟨hF₂M, hF₂K⟩ := mem_filter.mp hF₂
      refine mem_sdiff.mpr ⟨hF₂K hyF₂, fun hyB ↦ ?_⟩
      exact Finset.disjoint_left.mp (hM_disjE F₂ hF₂M) hyF₂ (hE_eq ▸ mem_insert_of_mem hyB)
    · obtain ⟨F₁, hF₁, hyF₁K⟩ := mem_biUnion.mp hyS
      obtain ⟨hyF₁, hyK⟩ := mem_inter.mp hyF₁K
      refine mem_sdiff.mpr ⟨hyK, fun hyB ↦ ?_⟩
      exact Finset.disjoint_left.mp (hM_disjE F₁ (mem_filter.mp hF₁).1) hyF₁
        (hE_eq ▸ mem_insert_of_mem hyB)
  have hVS_le : k * (s - #M₁) + #S + (k - 1) ≤ #K := by
    have h1 : #(V ∪ S) ≤ #(K \ B) := card_le_card hVS_sub
    rw [card_union_of_disjoint hVS_disj, hVcard] at h1
    have h2 : #(K \ B) + #B = #K := card_sdiff_add_card_eq_card hBK
    rw [hBcard] at h2
    omega
  have hAS_sub : A ∪ S ⊆ K := union_subset hAK hSK
  have hKAS_eq : #(K \ (A ∪ S)) + ((k - 1) + #S) = #K := by
    have h1 := card_sdiff_add_card_eq_card hAS_sub
    rw [card_union_of_disjoint hAS_disj, hAk] at h1
    exact h1
  have hKAS_lb : k * (s - #M₁) ≤ #(K \ (A ∪ S)) := by omega
  obtain ⟨M₀, hM₀sub, hM₀disj, hM₀card⟩ :=
    exists_pairwiseDisjoint_powersetCard_of_mul_le_card hk1 (s - #M₁) (K \ (A ∪ S)) hKAS_lb
  have hM₀_match : IsSetMatching M₀ ℱ := by
    rw [isSetMatching_def]
    refine ⟨?_, hM₀disj⟩
    exact hM₀sub.trans ((powersetCard_mono sdiff_subset).trans
      (isSetClique_iff_powersetCard_subset.mp hK))
  have hM₁_match : IsSetMatching M₁ ℱ := hM_match.subset (filter_subset _ _)
  have hM₁_ne : ∀ F ∈ M₁, F ≠ ∅ := fun F hF hFe ↦ by
    have hFk := hsz (hMsub (mem_filter.mp hF).1)
    rw [hFe, card_empty] at hFk
    omega
  have hcross10 : ∀ F ∈ M₁, ∀ C ∈ M₀, Disjoint F C := by
    intro F hF C hC
    rw [Finset.disjoint_left]
    intro y hyF hyC
    have hyKAS := (mem_powersetCard.mp (hM₀sub hC)).1 hyC
    obtain ⟨hyK, hynotAS⟩ := mem_sdiff.mp hyKAS
    exact hynotAS (mem_union_right A (mem_biUnion.mpr ⟨F, hF, mem_inter.mpr ⟨hyF, hyK⟩⟩))
  obtain ⟨hM₁₀_match, hM₁₀_card⟩ :=
    isSetMatching_union_of_cross_disjoint hM₁_match hM₀_match hM₁_ne hcross10
  have hxnotA : x ∉ A := fun hxA ↦ hxK (hAK hxA)
  have hxA_ne : insert x A ≠ ∅ := (insert_nonempty x A).ne_empty
  have hdisj_xA : ∀ G ∈ M₁ ∪ M₀, Disjoint (insert x A) G := by
    intro G hG
    rcases mem_union.mp hG with hG1 | hG0
    · have hGM : G ∈ M := (mem_filter.mp hG1).1
      have hxnotG : x ∉ G := fun hxG ↦
        Finset.disjoint_left.mp (hM_disjE G hGM) hxG (hE_eq ▸ mem_insert_self x B)
      refine disjoint_insert_left.mpr ⟨hxnotG, ?_⟩
      rw [Finset.disjoint_left]
      intro y hyA hyG
      have hyS : y ∈ S := mem_biUnion.mpr ⟨G, hG1, mem_inter.mpr ⟨hyG, hAK hyA⟩⟩
      exact Finset.disjoint_left.mp hAS_disj hyA hyS
    · have hGsub : G ⊆ K \ (A ∪ S) := (mem_powersetCard.mp (hM₀sub hG0)).1
      have hxnotG : x ∉ G := fun hxG ↦ hxK (sdiff_subset (hGsub hxG))
      refine disjoint_insert_left.mpr ⟨hxnotG, ?_⟩
      rw [Finset.disjoint_left]
      intro y hyA hyG
      exact (mem_sdiff.mp (hGsub hyG)).2 (mem_union_left S hyA)
  have hxA_notmem : insert x A ∉ M₁ ∪ M₀ := fun hmem ↦
    hxA_ne (disjoint_self.mp (hdisj_xA (insert x A) hmem))
  have hfinal_match : IsSetMatching (insert (insert x A) (M₁ ∪ M₀)) ℱ := by
    rw [isSetMatching_def]
    refine ⟨insert_subset hxA_mem (isSetMatching_def _ _ |>.mp hM₁₀_match).1, ?_⟩
    rw [coe_insert]
    exact (isSetMatching_def _ _ |>.mp hM₁₀_match).2.insert fun G hG _ ↦ hdisj_xA G hG
  have hle_ν : #(insert (insert x A) (M₁ ∪ M₀)) ≤ setMatchingNum ℱ :=
    le_setMatchingNum_of_isSetMatching hfinal_match
  rw [card_insert_of_notMem hxA_notmem, hM₁₀_card, hM₀card] at hle_ν
  omega

/-- Upper bound on the cardinality of `cliqueLinkFamily k K x ℱ` for `x ∉ K` outside a maximum
`k`-clique `K` of an `s`-matching-saturated `k`-uniform family `ℱ` (`2 ≤ k`). -/
theorem card_cliqueLinkFamily_le {α : Type*} [Fintype α] [DecidableEq α]
    {k s : ℕ} (hk : 2 ≤ k) {ℱ : Finset (Finset α)} (hsat : IsSetMatchingSaturated k s ℱ)
    {K : Finset α} (hK : IsSetClique k ℱ K) (hK_max : #K = setCliqueNum k ℱ)
    {x : α} (hxK : x ∉ K) :
    #(cliqueLinkFamily k K x ℱ) ≤
      (k * s + k - 1 - #K) * (k - 1) * (#K - 1).choose (k - 2) := by
  obtain ⟨S, hSK, hScov, hScard⟩ :=
    exists_isSetVertexCover_cliqueLinkFamily hk hsat hK hK_max hxK
  let L := cliqueLinkFamily k K x ℱ
  have hcov_sub : L ⊆ S.biUnion (fun y ↦ L.filter (fun A ↦ y ∈ A)) := by
    intro A hAL
    obtain ⟨y, hyA, hyS⟩ := Finset.not_disjoint_iff.mp (isSetVertexCover_iff.mp hScov hAL)
    exact mem_biUnion.mpr ⟨y, hyS, mem_filter.mpr ⟨hAL, hyA⟩⟩
  have hstar_le : ∀ y ∈ S, #(L.filter (fun A ↦ y ∈ A)) ≤ (#K - 1).choose (k - 2) := by
    intro y hyS
    have hyK : y ∈ K := hSK hyS
    let Ly := L.filter (fun A ↦ y ∈ A)
    have hinj : Set.InjOn (fun A : Finset α ↦ A.erase y) (Ly : Set (Finset α)) := by
      intro A₁ hA₁ A₂ hA₂ heq
      dsimp only at heq
      have hy1 : y ∈ A₁ := (mem_filter.mp hA₁).2
      have hy2 : y ∈ A₂ := (mem_filter.mp hA₂).2
      rw [← insert_erase hy1, ← insert_erase hy2, heq]
    have himg : Ly.image (fun A ↦ A.erase y) ⊆ (K.erase y).powersetCard (k - 2) := by
      intro B hB
      obtain ⟨A, hALy, rfl⟩ := mem_image.mp hB
      obtain ⟨hAL, hyA⟩ := mem_filter.mp hALy
      obtain ⟨hAK, hAk, _⟩ := mem_cliqueLinkFamily.mp hAL
      refine mem_powersetCard.mpr ⟨erase_subset_erase y hAK, ?_⟩
      rw [card_erase_of_mem hyA, hAk]
      omega
    calc #Ly = #(Ly.image (fun A ↦ A.erase y)) := (card_image_of_injOn hinj).symm
      _ ≤ #((K.erase y).powersetCard (k - 2)) := card_le_card himg
      _ = (#K - 1).choose (k - 2) := by rw [card_powersetCard, card_erase_of_mem hyK]
  calc #L ≤ #(S.biUnion (fun y ↦ L.filter (fun A ↦ y ∈ A))) := card_le_card hcov_sub
    _ ≤ ∑ y ∈ S, #(L.filter (fun A ↦ y ∈ A)) := card_biUnion_le
    _ ≤ ∑ _y ∈ S, (#K - 1).choose (k - 2) := sum_le_sum hstar_le
    _ = #S * (#K - 1).choose (k - 2) := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ (k * s + k - 1 - #K) * (k - 1) * (#K - 1).choose (k - 2) :=
        Nat.mul_le_mul_right _ hScard

/-- **Uniform Exterior Vertex Degree Bound**: for every vertex `x : α` in an `s`-matching-saturated
`k`-uniform family `ℱ` (`2 ≤ k`) and every maximum `k`-clique `K` (`#K = setCliqueNum k ℱ`),
the degree of `x` in `cliqueOutSubfamily K ℱ` is at most
`(Fintype.card α - 1).choose (k - 1) - (#K - 1).choose (k - 1) +
(k * s + k - 1 - #K) * (k - 1) * (#K - 1).choose (k - 2)`. -/
theorem card_filter_mem_cliqueOutSubfamily_le {α : Type*} [Fintype α] [DecidableEq α]
    {k s : ℕ} (hk : 2 ≤ k) {ℱ : Finset (Finset α)} (hsat : IsSetMatchingSaturated k s ℱ)
    {K : Finset α} (hK : IsSetClique k ℱ K) (hK_max : #K = setCliqueNum k ℱ) (x : α) :
    #((cliqueOutSubfamily K ℱ).filter (fun F ↦ x ∈ F)) ≤
      (Fintype.card α - 1).choose (k - 1) - (#K - 1).choose (k - 1) +
        (k * s + k - 1 - #K) * (k - 1) * (#K - 1).choose (k - 2) := by
  obtain ⟨hsz, _, _⟩ := isSetMatchingSaturated_iff.mp hsat
  set Dx := (cliqueOutSubfamily K ℱ).filter (fun F ↦ x ∈ F)
  have hinj_all : Set.InjOn (fun F : Finset α ↦ F.erase x) (Dx : Set (Finset α)) := by
    intro F₁ hF₁ F₂ hF₂ heq
    dsimp only at heq
    have hx1 : x ∈ F₁ := (mem_filter.mp hF₁).2
    have hx2 : x ∈ F₂ := (mem_filter.mp hF₂).2
    rw [← insert_erase hx1, ← insert_erase hx2, heq]
  have hcard_univ_er : #((univ : Finset α).erase x) = Fintype.card α - 1 := by
    rw [card_erase_of_mem (mem_univ x), card_univ]
  by_cases hxK : x ∈ K
  · have himg : Dx.image (fun F ↦ F.erase x) ⊆
        ((univ : Finset α).erase x).powersetCard (k - 1) \ (K.erase x).powersetCard (k - 1) := by
      intro A hA
      obtain ⟨F, hFDx, rfl⟩ := mem_image.mp hA
      obtain ⟨hFout, hxF⟩ := mem_filter.mp hFDx
      obtain ⟨hFℱ, hFnotK⟩ := mem_cliqueOutSubfamily.mp hFout
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · refine mem_powersetCard.mpr ⟨erase_subset_erase x (subset_univ F), ?_⟩
        rw [card_erase_of_mem hxF, hsz hFℱ]
      · intro hmemK
        have hsubK : F.erase x ⊆ K := (mem_powersetCard.mp hmemK).1.trans (erase_subset x K)
        exact hFnotK (insert_erase hxF ▸ insert_subset hxK hsubK)
    have hpow_sub : (K.erase x).powersetCard (k - 1) ⊆
        ((univ : Finset α).erase x).powersetCard (k - 1) :=
      powersetCard_mono (erase_subset_erase x (subset_univ K))
    have hle1 : #Dx ≤ (Fintype.card α - 1).choose (k - 1) - (#K - 1).choose (k - 1) := by
      calc #Dx = #(Dx.image (fun F ↦ F.erase x)) := (card_image_of_injOn hinj_all).symm
        _ ≤ #(((univ : Finset α).erase x).powersetCard (k - 1) \
              (K.erase x).powersetCard (k - 1)) := card_le_card himg
        _ = (Fintype.card α - 1).choose (k - 1) - (#K - 1).choose (k - 1) := by
            rw [card_sdiff_of_subset hpow_sub, card_powersetCard, card_powersetCard,
              hcard_univ_er, card_erase_of_mem hxK]
    exact hle1.trans (Nat.le_add_right _ _)
  · let Dx₁ := Dx.filter (fun F ↦ F.erase x ⊆ K)
    let Dx₂ := Dx.filter (fun F ↦ ¬ F.erase x ⊆ K)
    have hsplit : #Dx₁ + #Dx₂ = #Dx := card_filter_add_not Dx (fun F ↦ F.erase x ⊆ K)
    have hinj₁ : Set.InjOn (fun F : Finset α ↦ F.erase x) (Dx₁ : Set (Finset α)) :=
      hinj_all.mono (filter_subset _ _)
    have hinj₂ : Set.InjOn (fun F : Finset α ↦ F.erase x) (Dx₂ : Set (Finset α)) :=
      hinj_all.mono (filter_subset _ _)
    have himg₁ : Dx₁.image (fun F ↦ F.erase x) ⊆ cliqueLinkFamily k K x ℱ := by
      intro A hA
      obtain ⟨F, hF1, rfl⟩ := mem_image.mp hA
      obtain ⟨hFDx, hFerK⟩ := mem_filter.mp hF1
      obtain ⟨hFout, hxF⟩ := mem_filter.mp hFDx
      obtain ⟨hFℱ, _⟩ := mem_cliqueOutSubfamily.mp hFout
      refine mem_cliqueLinkFamily.mpr ⟨hFerK, ?_, ?_⟩
      · rw [card_erase_of_mem hxF, hsz hFℱ]
      · rwa [insert_erase hxF]
    have hDx₁_le : #Dx₁ ≤ (k * s + k - 1 - #K) * (k - 1) * (#K - 1).choose (k - 2) := by
      calc #Dx₁ = #(Dx₁.image (fun F ↦ F.erase x)) := (card_image_of_injOn hinj₁).symm
        _ ≤ #(cliqueLinkFamily k K x ℱ) := card_le_card himg₁
        _ ≤ (k * s + k - 1 - #K) * (k - 1) * (#K - 1).choose (k - 2) :=
            card_cliqueLinkFamily_le hk hsat hK hK_max hxK
    have himg₂ : Dx₂.image (fun F ↦ F.erase x) ⊆
        ((univ : Finset α).erase x).powersetCard (k - 1) \ K.powersetCard (k - 1) := by
      intro A hA
      obtain ⟨F, hF2, rfl⟩ := mem_image.mp hA
      obtain ⟨hFDx, hnotK⟩ := mem_filter.mp hF2
      obtain ⟨hFout, hxF⟩ := mem_filter.mp hFDx
      obtain ⟨hFℱ, _⟩ := mem_cliqueOutSubfamily.mp hFout
      refine mem_sdiff.mpr ⟨?_, fun hmemK ↦ hnotK (mem_powersetCard.mp hmemK).1⟩
      refine mem_powersetCard.mpr ⟨erase_subset_erase x (subset_univ F), ?_⟩
      rw [card_erase_of_mem hxF, hsz hFℱ]
    have hK_sub_er : K ⊆ (univ : Finset α).erase x := fun y hyK ↦
      mem_erase.mpr ⟨fun hyx ↦ hxK (hyx ▸ hyK), mem_univ y⟩
    have hpow_sub₂ : K.powersetCard (k - 1) ⊆ ((univ : Finset α).erase x).powersetCard (k - 1) :=
      powersetCard_mono hK_sub_er
    have hDx₂_le : #Dx₂ ≤ (Fintype.card α - 1).choose (k - 1) - (#K - 1).choose (k - 1) := by
      have hchoose_mono : (#K - 1).choose (k - 1) ≤ (#K).choose (k - 1) :=
        Nat.choose_le_choose (k - 1) (Nat.sub_le #K 1)
      calc #Dx₂ = #(Dx₂.image (fun F ↦ F.erase x)) := (card_image_of_injOn hinj₂).symm
        _ ≤ #(((univ : Finset α).erase x).powersetCard (k - 1) \ K.powersetCard (k - 1)) :=
            card_le_card himg₂
        _ = (Fintype.card α - 1).choose (k - 1) - (#K).choose (k - 1) := by
            rw [card_sdiff_of_subset hpow_sub₂, card_powersetCard, card_powersetCard, hcard_univ_er]
        _ ≤ (Fintype.card α - 1).choose (k - 1) - (#K - 1).choose (k - 1) :=
            Nat.sub_le_sub_left hchoose_mono _
    omega

end SaturationLinkAndDegree

/-! ### 4. Heavy-light degree decomposition and main combinatorial bound -/

section HeavyLightAndMainBound

private lemma card_filter_mem_not_disjoint_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 2 ≤ k) {𝒢 : Finset (Finset α)} (hsz : (𝒢 : Set (Finset α)).Sized k)
    {x : α} {U : Finset α} (hxU : x ∉ U) :
    #((𝒢.filter (fun F ↦ x ∈ F)).filter (fun F ↦ ¬ Disjoint F U)) ≤
      #U * (Fintype.card α - 2).choose (k - 2) := by
  let B := (𝒢.filter (fun F ↦ x ∈ F)).filter (fun F ↦ ¬ Disjoint F U)
  have hcov : B ⊆ U.biUnion (fun y ↦ (𝒢.filter (fun F ↦ x ∈ F)).filter (fun F ↦ y ∈ F)) := by
    intro F hFB
    obtain ⟨hFx, hnotdisj⟩ := mem_filter.mp hFB
    obtain ⟨y, hyF, hyU⟩ := Finset.not_disjoint_iff.mp hnotdisj
    exact mem_biUnion.mpr ⟨y, hyU, mem_filter.mpr ⟨hFx, hyF⟩⟩
  have hpair_le : ∀ y ∈ U,
      #((𝒢.filter (fun F ↦ x ∈ F)).filter (fun F ↦ y ∈ F)) ≤
        (Fintype.card α - 2).choose (k - 2) := by
    intro y hyU
    have hyx : y ≠ x := fun heq ↦ hxU (heq ▸ hyU)
    let By := (𝒢.filter (fun F ↦ x ∈ F)).filter (fun F ↦ y ∈ F)
    have hinj : Set.InjOn (fun F : Finset α ↦ (F.erase x).erase y) (By : Set (Finset α)) := by
      intro F₁ hF₁ F₂ hF₂ heq
      dsimp only at heq
      obtain ⟨hF₁x, hyF₁⟩ := mem_filter.mp hF₁
      obtain ⟨hF₂x, hyF₂⟩ := mem_filter.mp hF₂
      have hxF₁ : x ∈ F₁ := (mem_filter.mp hF₁x).2
      have hxF₂ : x ∈ F₂ := (mem_filter.mp hF₂x).2
      have hyF₁er : y ∈ F₁.erase x := mem_erase.mpr ⟨hyx, hyF₁⟩
      have hyF₂er : y ∈ F₂.erase x := mem_erase.mpr ⟨hyx, hyF₂⟩
      have her_eq : F₁.erase x = F₂.erase x := by
        rw [← insert_erase hyF₁er, ← insert_erase hyF₂er, heq]
      rw [← insert_erase hxF₁, ← insert_erase hxF₂, her_eq]
    have himg : By.image (fun F ↦ (F.erase x).erase y) ⊆
        (((univ : Finset α).erase x).erase y).powersetCard (k - 2) := by
      intro C hC
      obtain ⟨F, hFBy, rfl⟩ := mem_image.mp hC
      obtain ⟨hFx, hyF⟩ := mem_filter.mp hFBy
      obtain ⟨hF𝒢, hxF⟩ := mem_filter.mp hFx
      have hyFer : y ∈ F.erase x := mem_erase.mpr ⟨hyx, hyF⟩
      refine mem_powersetCard.mpr ⟨erase_subset_erase y (erase_subset_erase x (subset_univ F)), ?_⟩
      rw [card_erase_of_mem hyFer, card_erase_of_mem hxF, hsz hF𝒢]
      omega
    have hy_univ_er : y ∈ (univ : Finset α).erase x := mem_erase.mpr ⟨hyx, mem_univ y⟩
    have hcard_er2 : #(((univ : Finset α).erase x).erase y) = Fintype.card α - 2 := by
      rw [card_erase_of_mem hy_univ_er, card_erase_of_mem (mem_univ x), card_univ]
      omega
    calc #By = #(By.image (fun F ↦ (F.erase x).erase y)) := (card_image_of_injOn hinj).symm
      _ ≤ #((((univ : Finset α).erase x).erase y).powersetCard (k - 2)) := card_le_card himg
      _ = (Fintype.card α - 2).choose (k - 2) := by rw [card_powersetCard, hcard_er2]
  calc #B ≤ #(U.biUnion (fun y ↦ (𝒢.filter (fun F ↦ x ∈ F)).filter (fun F ↦ y ∈ F))) :=
          card_le_card hcov
    _ ≤ ∑ y ∈ U, #((𝒢.filter (fun F ↦ x ∈ F)).filter (fun F ↦ y ∈ F)) := card_biUnion_le
    _ ≤ ∑ _y ∈ U, (Fintype.card α - 2).choose (k - 2) := sum_le_sum hpair_le
    _ = #U * (Fintype.card α - 2).choose (k - 2) := by rw [sum_const, Nat.nsmul_eq_mul]

/-- **Heavy-Light Degree Decomposition**: for any `k`-uniform family `𝒢` (`2 ≤ k`,
`2 ≤ Fintype.card α`) with `setMatchingNum 𝒢 ≤ r` and maximum vertex degree at most `Δ`, there
exists `t ≤ r` (the number of heavy vertices of degree strictly exceeding
`k * r * (Fintype.card α - 2).choose (k - 2)`) such that
`#𝒢 ≤ t * Δ + k ^ 2 * (r - t) * r * (Fintype.card α - 2).choose (k - 2)`. -/
theorem card_le_of_setMatchingNum_le_heavy_light {α : Type*} [Fintype α] [DecidableEq α]
    {k r Δ : ℕ} (hk : 2 ≤ k) (hn2 : 2 ≤ Fintype.card α)
    {𝒢 : Finset (Finset α)} (hsz : (𝒢 : Set (Finset α)).Sized k)
    (hν : setMatchingNum 𝒢 ≤ r) (hdeg : ∀ x : α, #(𝒢.filter (fun F ↦ x ∈ F)) ≤ Δ) :
    ∃ t : ℕ, t ≤ r ∧
      #𝒢 ≤ t * Δ + k ^ 2 * (r - t) * r * (Fintype.card α - 2).choose (k - 2) := by
  let _ := hn2
  let D := k * r * (Fintype.card α - 2).choose (k - 2)
  let H := (univ : Finset α).filter (fun x ↦ D < #(𝒢.filter (fun F ↦ x ∈ F)))
  have hmatch_add_le : ∀ S : Finset α, S ⊆ H →
      ∀ ⦃N : Finset (Finset α)⦄, IsSetMatching N 𝒢 → (∀ F ∈ N, Disjoint F S) →
        #N + #S ≤ r := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ N hN _
      rw [card_empty, add_zero]
      exact (le_setMatchingNum_of_isSetMatching hN).trans hν
    | @insert x S₀ hxS₀ ih =>
      intro hSH N hN hdisj
      have hxH : x ∈ H := hSH (mem_insert_self x S₀)
      have hS₀H : S₀ ⊆ H := (subset_insert x S₀).trans hSH
      have hdisj₀ : ∀ F ∈ N, Disjoint F S₀ := fun F hFN ↦
        (hdisj F hFN).mono_right (subset_insert x S₀)
      have hNS₀_le : #N + #S₀ ≤ r := ih hS₀H hN hdisj₀
      rw [card_insert_of_notMem hxS₀]
      by_cases hlt : #N + #S₀ < r
      · omega
      · have heq : #N + #S₀ = r := by omega
        let U_bad := (N.biUnion id) ∪ S₀
        have hxU : x ∉ U_bad := by
          intro hxmem
          rcases mem_union.mp hxmem with hxN | hx₀
          · obtain ⟨F, hFN, hxF⟩ := mem_biUnion.mp hxN
            exact Finset.disjoint_left.mp (hdisj F hFN) hxF (mem_insert_self x S₀)
          · exact hxS₀ hx₀
        have hU_le : #U_bad ≤ k * r := by
          have hN_union : #(N.biUnion id) ≤ k * #N := by
            calc #(N.biUnion id) ≤ ∑ F ∈ N, #(id F) := card_biUnion_le
              _ = ∑ _F ∈ N, k := sum_congr rfl fun F hFN ↦ hsz ((isSetMatching_iff.mp hN).1 hFN)
              _ = k * #N := by rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
          have hS₀_mul : #S₀ ≤ k * #S₀ := Nat.le_mul_of_pos_left #S₀ (by omega)
          calc #U_bad ≤ #(N.biUnion id) + #S₀ := card_union_le _ _
            _ ≤ k * #N + k * #S₀ := add_le_add hN_union hS₀_mul
            _ = k * (#N + #S₀) := (Nat.mul_add k #N #S₀).symm
            _ = k * r := by rw [heq]
        let Gx := 𝒢.filter (fun F ↦ x ∈ F)
        have hbad_le : #(Gx.filter (fun F ↦ ¬ Disjoint F U_bad)) ≤ D := by
          calc #(Gx.filter (fun F ↦ ¬ Disjoint F U_bad))
              ≤ #U_bad * (Fintype.card α - 2).choose (k - 2) :=
                card_filter_mem_not_disjoint_le hk hsz hxU
            _ ≤ (k * r) * (Fintype.card α - 2).choose (k - 2) :=
                Nat.mul_le_mul_right _ hU_le
            _ = D := rfl
        have hGx_gt : D < #Gx := (mem_filter.mp hxH).2
        have hsplit_Gx := card_filter_add_not Gx (fun F ↦ Disjoint F U_bad)
        have hgood_pos : 0 < #(Gx.filter (fun F ↦ Disjoint F U_bad)) := by omega
        obtain ⟨F₀, hF₀good⟩ := card_pos.mp hgood_pos
        obtain ⟨hF₀Gx, hF₀disjU⟩ := mem_filter.mp hF₀good
        obtain ⟨hF₀𝒢, hxF₀⟩ := mem_filter.mp hF₀Gx
        obtain ⟨hF₀disjN, hF₀disjS₀⟩ := disjoint_union_right.mp hF₀disjU
        have hF₀notN : F₀ ∉ N := fun hmem ↦
          hxU (mem_union_left S₀ (mem_biUnion.mpr ⟨F₀, hmem, hxF₀⟩))
        have hN'_match : IsSetMatching (insert F₀ N) 𝒢 := by
          rw [isSetMatching_def]
          refine ⟨insert_subset hF₀𝒢 (isSetMatching_def N 𝒢 |>.mp hN).1, ?_⟩
          rw [coe_insert]
          refine (isSetMatching_def N 𝒢 |>.mp hN).2.insert fun G hGN _ ↦ ?_
          exact hF₀disjN.mono_right (subset_biUnion_of_mem id hGN)
        have hN'_disj₀ : ∀ G ∈ insert F₀ N, Disjoint G S₀ := by
          intro G hG
          rcases mem_insert.mp hG with rfl | hGN
          · exact hF₀disjS₀
          · exact hdisj₀ G hGN
        have hcontra := ih hS₀H hN'_match hN'_disj₀
        rw [card_insert_of_notMem hF₀notN] at hcontra
        omega
  have ht_le : #H ≤ r := by
    have h0 := hmatch_add_le H Subset.rfl (isSetMatching_empty_left 𝒢)
      (fun _ hF ↦ (notMem_empty _ hF).elim)
    rw [card_empty, zero_add] at h0
    exact h0
  let 𝒢' := 𝒢.filter (fun F ↦ Disjoint F H)
  let 𝒢_heavy := 𝒢.filter (fun F ↦ ¬ Disjoint F H)
  have hν_light : setMatchingNum 𝒢' ≤ r - #H := by
    rw [setMatchingNum_le_iff]
    intro M' hM'
    have hM'_in_𝒢 : IsSetMatching M' 𝒢 := hM'.mono_right (filter_subset _ _)
    have hM'_disj : ∀ F ∈ M', Disjoint F H := fun F hFM' ↦
      (mem_filter.mp ((isSetMatching_iff.mp hM').1 hFM')).2
    have hsum := hmatch_add_le H Subset.rfl hM'_in_𝒢 hM'_disj
    omega
  obtain ⟨N_star, hN_star, hN_card, hN_max⟩ := exists_maximal_isSetMatching 𝒢'
  let W := N_star.biUnion id
  have hW_le : #W ≤ k * (r - #H) := by
    have hW_eq : #W = #N_star * k := by
      rw [card_biUnion (isSetMatching_def N_star 𝒢' |>.mp hN_star).2]
      have hcongr : ∑ B ∈ N_star, #(id B) = ∑ _B ∈ N_star, k := by
        refine sum_congr rfl fun B hB ↦ ?_
        exact hsz (mem_filter.mp ((isSetMatching_iff.mp hN_star).1 hB)).1
      rw [hcongr, sum_const, Nat.nsmul_eq_mul]
    rw [hW_eq, mul_comm]
    exact Nat.mul_le_mul_left k (hN_card.le.trans hν_light)
  have h𝒢'_cov : 𝒢' ⊆ W.biUnion (fun y ↦ 𝒢'.filter (fun F ↦ y ∈ F)) := by
    intro F hF𝒢'
    have hFk : #F = k := hsz (mem_filter.mp hF𝒢').1
    have hFne : F ≠ ∅ := by
      intro hFe
      rw [hFe, card_empty] at hFk
      omega
    obtain ⟨B, hBN, hnotdisj⟩ := hN_max F hF𝒢' hFne
    obtain ⟨y, hyF, hyB⟩ := Finset.not_disjoint_iff.mp hnotdisj
    exact mem_biUnion.mpr ⟨y, mem_biUnion.mpr ⟨B, hBN, hyB⟩, mem_filter.mpr ⟨hF𝒢', hyF⟩⟩
  have hW_deg : ∀ y ∈ W, #(𝒢'.filter (fun F ↦ y ∈ F)) ≤ D := by
    intro y hyW
    obtain ⟨B, hBN, hyB⟩ := mem_biUnion.mp hyW
    have hBdisjH : Disjoint B H := (mem_filter.mp ((isSetMatching_iff.mp hN_star).1 hBN)).2
    have hynotH : y ∉ H := Finset.disjoint_left.mp hBdisjH hyB
    have hdeg_y : #(𝒢.filter (fun F ↦ y ∈ F)) ≤ D := by
      by_contra hgt
      exact hynotH (mem_filter.mpr ⟨mem_univ y, Nat.lt_of_not_ge hgt⟩)
    have hsub : 𝒢'.filter (fun F ↦ y ∈ F) ⊆ 𝒢.filter (fun F ↦ y ∈ F) :=
      filter_subset_filter _ (filter_subset _ _)
    exact (card_le_card hsub).trans hdeg_y
  have h𝒢'_le : #𝒢' ≤ k ^ 2 * (r - #H) * r * (Fintype.card α - 2).choose (k - 2) := by
    calc #𝒢' ≤ #(W.biUnion (fun y ↦ 𝒢'.filter (fun F ↦ y ∈ F))) := card_le_card h𝒢'_cov
      _ ≤ ∑ y ∈ W, #(𝒢'.filter (fun F ↦ y ∈ F)) := card_biUnion_le
      _ ≤ ∑ _y ∈ W, D := sum_le_sum hW_deg
      _ = #W * D := by rw [sum_const, Nat.nsmul_eq_mul]
      _ ≤ (k * (r - #H)) * D := Nat.mul_le_mul_right D hW_le
      _ = k ^ 2 * (r - #H) * r * (Fintype.card α - 2).choose (k - 2) := by
          dsimp only [D]
          ring
  have hheavy_cov : 𝒢_heavy ⊆ H.biUnion (fun x ↦ 𝒢.filter (fun F ↦ x ∈ F)) := by
    intro F hFh
    obtain ⟨hF𝒢, hnotdisj⟩ := mem_filter.mp hFh
    obtain ⟨x, hxF, hxH⟩ := Finset.not_disjoint_iff.mp hnotdisj
    exact mem_biUnion.mpr ⟨x, hxH, mem_filter.mpr ⟨hF𝒢, hxF⟩⟩
  have hheavy_le : #𝒢_heavy ≤ #H * Δ := by
    calc #𝒢_heavy ≤ #(H.biUnion (fun x ↦ 𝒢.filter (fun F ↦ x ∈ F))) := card_le_card hheavy_cov
      _ ≤ ∑ x ∈ H, #(𝒢.filter (fun F ↦ x ∈ F)) := card_biUnion_le
      _ ≤ ∑ _x ∈ H, Δ := sum_le_sum fun x _ ↦ hdeg x
      _ = #H * Δ := by rw [sum_const, Nat.nsmul_eq_mul]
  have hsplit_𝒢 : #𝒢' + #𝒢_heavy = #𝒢 := card_filter_add_not 𝒢 (fun F ↦ Disjoint F H)
  refine ⟨#H, ht_le, ?_⟩
  omega

/-- Iterated Pascal lower bound on binomial coefficients: for `1 ≤ k` and all `a, b : ℕ`,
`a.choose k + b * a.choose (k - 1) ≤ (a + b).choose k`. -/
theorem choose_add_mul_choose_pred_le {k : ℕ} (hk : 1 ≤ k) (a b : ℕ) :
    a.choose k + b * a.choose (k - 1) ≤ (a + b).choose k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change a.choose (k' + 1) + b * a.choose k' ≤ (a + b).choose (k' + 1)
  induction b with
  | zero => simp
  | succ b ih =>
    have hab_eq : a + (b + 1) = (a + b) + 1 := by omega
    rw [hab_eq, Nat.choose_succ_succ (a + b) k', Nat.succ_eq_add_one]
    have hmono : a.choose k' ≤ (a + b).choose k' :=
      Nat.choose_le_choose k' (Nat.le_add_right a b)
    have hmul : (b + 1) * a.choose k' = b * a.choose k' + a.choose k' := by ring
    omega

/-- **Combinatorial Saturated Clique Bound**: for any `s`-matching-saturated `k`-uniform family
`ℱ` (`3 ≤ k`) on a finite type `α` (`2 ≤ Fintype.card α`) satisfying `k ≤ setCliqueNum k ℱ`,
`setCliqueNum k ℱ ≤ k * s + k - 3`, `k * s + k - 1 ≤ Fintype.card α`, and
`k * s + k - 1 - setCliqueNum k ℱ ≤ s`, there exists `t ≤ k * s + k - 1 - setCliqueNum k ℱ`
satisfying the exact binomial edge inequality. -/
theorem card_le_saturatedClique_combinatorial_bound
    {α : Type u} [Fintype α] [DecidableEq α]
    {k s : ℕ} (hk : 3 ≤ k) (hn2 : 2 ≤ Fintype.card α)
    {ℱ : Finset (Finset α)} (hsat : IsSetMatchingSaturated k s ℱ)
    (hkω : k ≤ setCliqueNum k ℱ)
    (hω_ub : setCliqueNum k ℱ ≤ k * s + k - 3)
    (hn_lb : k * s + k - 1 ≤ Fintype.card α)
    (hr_le_s : k * s + k - 1 - setCliqueNum k ℱ ≤ s) :
    ∃ t : ℕ, t ≤ k * s + k - 1 - setCliqueNum k ℱ ∧
      #ℱ + (k * s + k - 1 - setCliqueNum k ℱ) * (setCliqueNum k ℱ).choose (k - 1) +
          t * (setCliqueNum k ℱ - 1).choose (k - 1) ≤
        (k * s + k - 1).choose k +
          t * (Fintype.card α - 1).choose (k - 1) +
          k ^ 2 * (k * s + k - 1 - setCliqueNum k ℱ) ^ 2 *
            (Fintype.card α - 1).choose (k - 2) := by
  let _ := hkω
  let _ := hr_le_s
  obtain ⟨hsz, hν, _⟩ := isSetMatchingSaturated_iff.mp hsat
  obtain ⟨K, hK, hK_card⟩ := exists_isSetClique_card_eq_setCliqueNum (by omega : 1 ≤ k) ℱ
  set ω := setCliqueNum k ℱ
  set r := k * s + k - 1 - ω
  set n := Fintype.card α
  set 𝒢 := cliqueOutSubfamily K ℱ
  have hℱ_split : #ℱ = ω.choose k + #𝒢 := by
    rw [← hK_card]
    exact card_eq_choose_add_card_cliqueOutSubfamily hsz hK
  have hν_𝒢 : setMatchingNum 𝒢 ≤ r := by
    rw [show r = k * s + k - 1 - #K by rw [hK_card]]
    exact setMatchingNum_cliqueOutSubfamily_le (by omega) hsz hν hK
  set Δ := (n - 1).choose (k - 1) - (ω - 1).choose (k - 1) +
    r * (k - 1) * (ω - 1).choose (k - 2)
  have hdeg_𝒢 : ∀ x : α, #(𝒢.filter (fun F ↦ x ∈ F)) ≤ Δ := by
    intro x
    have h := card_filter_mem_cliqueOutSubfamily_le (by omega : 2 ≤ k) hsat hK hK_card x
    simpa only [𝒢, Δ, n, r, hK_card] using h
  obtain ⟨t, ht_le, h𝒢_le⟩ := card_le_of_setMatchingNum_le_heavy_light
    (by omega : 2 ≤ k) hn2 (sized_cliqueOutSubfamily hsz) hν_𝒢 hdeg_𝒢
  have h𝒢_le' : #𝒢 ≤ t * Δ + k ^ 2 * (r - t) * r * (n - 2).choose (k - 2) := h𝒢_le
  have hω_le_n : ω ≤ n := by omega
  have hch1 : (ω - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hΔ_cancel : t * Δ + t * (ω - 1).choose (k - 1) =
      t * (n - 1).choose (k - 1) + t * (r * (k - 1) * (ω - 1).choose (k - 2)) := by
    have hmul_add :
        t * ((n - 1).choose (k - 1) - (ω - 1).choose (k - 1)) + t * (ω - 1).choose (k - 1) =
          t * (n - 1).choose (k - 1) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hch1]
    dsimp only [Δ]
    rw [Nat.mul_add]
    omega
  have hch2_ω : (ω - 1).choose (k - 2) ≤ (n - 1).choose (k - 2) :=
    Nat.choose_le_choose (k - 2) (by omega)
  have hch2_n : (n - 2).choose (k - 2) ≤ (n - 1).choose (k - 2) :=
    Nat.choose_le_choose (k - 2) (by omega)
  have herr_le :
      t * (r * (k - 1) * (ω - 1).choose (k - 2)) +
          k ^ 2 * (r - t) * r * (n - 2).choose (k - 2) ≤
        k ^ 2 * r ^ 2 * (n - 1).choose (k - 2) := by
    have hterm1 :
        t * (r * (k - 1) * (ω - 1).choose (k - 2)) ≤
          (t * r * (k - 1)) * (n - 1).choose (k - 2) := by
      rw [show t * (r * (k - 1) * (ω - 1).choose (k - 2)) =
        (t * r * (k - 1)) * (ω - 1).choose (k - 2) by ring]
      exact Nat.mul_le_mul_left _ hch2_ω
    have hterm2 :
        k ^ 2 * (r - t) * r * (n - 2).choose (k - 2) ≤
          (k ^ 2 * (r - t) * r) * (n - 1).choose (k - 2) :=
      Nat.mul_le_mul_left _ hch2_n
    have hk_sq : k - 1 ≤ k ^ 2 := by
      have hself : k ≤ k * k := Nat.le_mul_self k
      have hsq : k ^ 2 = k * k := sq k
      omega
    have hcoeff1 : t * r * (k - 1) ≤ t * r * k ^ 2 :=
      Nat.mul_le_mul_left (t * r) hk_sq
    have hcoeff_eq : t * r * k ^ 2 + k ^ 2 * (r - t) * r = k ^ 2 * r ^ 2 := by
      have hring : t * r * k ^ 2 + k ^ 2 * (r - t) * r = k ^ 2 * (t + (r - t)) * r := by ring
      rw [hring, Nat.add_sub_of_le ht_le]
      ring
    have hcoeff : t * r * (k - 1) + k ^ 2 * (r - t) * r ≤ k ^ 2 * r ^ 2 := by omega
    calc t * (r * (k - 1) * (ω - 1).choose (k - 2)) +
            k ^ 2 * (r - t) * r * (n - 2).choose (k - 2)
        ≤ (t * r * (k - 1)) * (n - 1).choose (k - 2) +
            (k ^ 2 * (r - t) * r) * (n - 1).choose (k - 2) := add_le_add hterm1 hterm2
      _ = (t * r * (k - 1) + k ^ 2 * (r - t) * r) * (n - 1).choose (k - 2) :=
            (Nat.add_mul _ _ _).symm
      _ ≤ (k ^ 2 * r ^ 2) * (n - 1).choose (k - 2) := Nat.mul_le_mul_right _ hcoeff
  have hω_add_r : ω + r = k * s + k - 1 := by omega
  have hpascal_main : ω.choose k + r * ω.choose (k - 1) ≤ (k * s + k - 1).choose k := by
    rw [← hω_add_r]
    exact choose_add_mul_choose_pred_le (by omega) ω r
  refine ⟨t, ht_le, ?_⟩
  omega

end HeavyLightAndMainBound

/-! ### 5. Concrete non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness on `Fin 10` at `k = 3`, `s = 2`: the family of all `3`-subsets
of `Fin 10` that either contain `0` or lie inside `K = {0, 1, 2, 3, 4, 5}` is
`2`-matching-saturated, has `3`-clique number `6`, exterior subfamily size `26`, link size `5` at
vertex `6`, and satisfies all hypotheses and the conclusion of
`Finset.card_le_saturatedClique_combinatorial_bound`. -/
theorem exists_nontrivial_cliqueSaturationDefect_witness :
    ∃ (ℱ : Finset (Finset (Fin 10))) (K : Finset (Fin 10)),
      IsSetMatchingSaturated 3 2 ℱ ∧
      IsSetClique 3 ℱ K ∧
      #K = 6 ∧
      setCliqueNum 3 ℱ = 6 ∧
      #(cliqueOutSubfamily K ℱ) = 26 ∧
      #(cliqueLinkFamily 3 K (6 : Fin 10) ℱ) = 5 ∧
      ∃ t : ℕ, t ≤ 2 ∧
        #ℱ + 2 * Nat.choose 6 2 + t * Nat.choose 5 2 ≤
          Nat.choose 8 3 + t * Nat.choose 9 2 + 3 ^ 2 * 2 ^ 2 * Nat.choose 9 1 := by
  let K : Finset (Fin 10) := univ.filter (fun i : Fin 10 ↦ i.val < 6)
  let ℱ : Finset (Finset (Fin 10)) :=
    (univ.powersetCard 3).filter (fun F ↦ (0 : Fin 10) ∈ F ∨ F ⊆ K)
  have hK_card : #K = 6 := by decide
  have hout_card : #(cliqueOutSubfamily K ℱ) = 26 := by decide
  have hlink_card : #(cliqueLinkFamily 3 K (6 : Fin 10) ℱ) = 5 := by decide
  have hsz : (ℱ : Set (Finset (Fin 10))).Sized 3 := fun F hF ↦
    (mem_powersetCard.mp (mem_filter.mp hF).1).2
  have hK0_card : #(K.erase 0) = 5 := by decide
  have hν_le : setMatchingNum ℱ ≤ 2 := by
    rw [setMatchingNum_le_iff]
    intro M hM
    by_contra hgt
    set M' := M.filter (fun F ↦ (0 : Fin 10) ∉ F)
    have hM0_le : #(M.filter (fun F ↦ (0 : Fin 10) ∈ F)) ≤ 1 := by
      refine card_le_one.mpr fun A hA B hB ↦ ?_
      by_contra hne
      exact Finset.disjoint_left.mp
        ((isSetMatching_iff.mp hM).2 A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne)
        (mem_filter.mp hA).2 (mem_filter.mp hB).2
    have hpart : #(M.filter (fun F ↦ (0 : Fin 10) ∈ F)) + #M' = #M :=
      card_filter_add_not M (fun F ↦ (0 : Fin 10) ∈ F)
    have hM'_ge : 2 ≤ #M' := by omega
    have hM'_sub : M'.biUnion id ⊆ K.erase 0 := by
      intro x hx
      obtain ⟨F, hFM', hxF⟩ := mem_biUnion.mp hx
      obtain ⟨hFM, h0notF⟩ := mem_filter.mp hFM'
      have hFK : F ⊆ K :=
        ((mem_filter.mp ((isSetMatching_iff.mp hM).1 hFM)).2).resolve_left h0notF
      exact mem_erase.mpr ⟨fun hx0 ↦ h0notF (hx0 ▸ hxF), hFK hxF⟩
    have hM'_union : #(M'.biUnion id) = #M' * 3 := by
      have hdisj : (M' : Set (Finset (Fin 10))).PairwiseDisjoint id :=
        (isSetMatching_def M ℱ |>.mp hM).2.subset (filter_subset _ _)
      rw [card_biUnion hdisj]
      have hcongr : ∑ F ∈ M', #(id F) = ∑ _F ∈ M', 3 :=
        sum_congr rfl fun F hF ↦ hsz ((isSetMatching_iff.mp hM).1 (mem_filter.mp hF).1)
      rw [hcongr, sum_const, Nat.nsmul_eq_mul]
    have hle5 : #(M'.biUnion id) ≤ 5 := hK0_card ▸ card_le_card hM'_sub
    omega
  have hsat : IsSetMatchingSaturated 3 2 ℱ := by
    refine isSetMatchingSaturated_iff.mpr ⟨hsz, hν_le, fun F hFk hFnot ↦ ?_⟩
    refine le_antisymm ?_ ?_
    · have h1 := setMatchingNum_insert_le F ℱ
      omega
    · have h0notF : (0 : Fin 10) ∉ F := fun h0F ↦
        hFnot (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ F, hFk⟩, Or.inl h0F⟩)
      have hnotFK : ¬ F ⊆ K := fun hFK ↦
        hFnot (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ F, hFk⟩, Or.inr hFK⟩)
      obtain ⟨v, hvF, hvnotK⟩ := not_subset.mp hnotFK
      have hFK0_sub : (K.erase 0) ∩ F ⊆ F.erase v := by
        intro x hx
        obtain ⟨hxK0, hxF⟩ := mem_inter.mp hx
        exact mem_erase.mpr ⟨fun hxv ↦ hvnotK (hxv ▸ erase_subset 0 K hxK0), hxF⟩
      have hFK0_le : #((K.erase 0) ∩ F) ≤ 2 := by
        calc #((K.erase 0) ∩ F) ≤ #(F.erase v) := card_le_card hFK0_sub
          _ = 2 := by rw [card_erase_of_mem hvF, hFk]
      have hremK0 : 3 ≤ #((K.erase 0) \ F) := by
        have h := card_sdiff_add_card_inter (K.erase 0) F
        omega
      obtain ⟨A₁, hA₁sub, hA₁card⟩ := exists_subset_card_eq hremK0
      have hA₁K : A₁ ⊆ K := hA₁sub.trans (sdiff_subset.trans (erase_subset 0 K))
      have h0notA₁ : (0 : Fin 10) ∉ A₁ := fun h0A₁ ↦
        (mem_erase.mp (sdiff_subset (hA₁sub h0A₁))).1 rfl
      have hA₁disjF : Disjoint A₁ F := disjoint_sdiff_self_left.mono_left hA₁sub
      have hA₁ℱ : A₁ ∈ ℱ :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ A₁, hA₁card⟩, Or.inr hA₁K⟩
      let Z := F ∪ A₁ ∪ ({0} : Finset (Fin 10))
      have hZ_card : #Z = 7 := by
        have hdisj0 : Disjoint (F ∪ A₁) ({0} : Finset (Fin 10)) :=
          disjoint_singleton_right.mpr fun h0 ↦
            (mem_union.mp h0).elim h0notF h0notA₁
        rw [card_union_of_disjoint hdisj0, card_union_of_disjoint hA₁disjF.symm,
          hFk, hA₁card, card_singleton]
      have hremZ : 2 ≤ #(univ \ Z) := by
        rw [card_sdiff_of_subset (subset_univ Z), card_univ, Fintype.card_fin, hZ_card]
        omega
      obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq hremZ
      have h0notP : (0 : Fin 10) ∉ P := fun h0P ↦
        (mem_sdiff.mp (hPsub h0P)).2 (mem_union_right _ (mem_singleton_self 0))
      let A₀ := insert (0 : Fin 10) P
      have hA₀card : #A₀ = 3 := by rw [card_insert_of_notMem h0notP, hPcard]
      have hA₀ℱ : A₀ ∈ ℱ := mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ A₀, hA₀card⟩, Or.inl (mem_insert_self 0 P)⟩
      have hA₀disjF : Disjoint A₀ F := by
        refine disjoint_insert_left.mpr ⟨h0notF, ?_⟩
        rw [Finset.disjoint_left]
        intro x hxP hxF
        exact (mem_sdiff.mp (hPsub hxP)).2 (mem_union_left _ (mem_union_left _ hxF))
      have hA₀disjA₁ : Disjoint A₀ A₁ := by
        refine disjoint_insert_left.mpr ⟨h0notA₁, ?_⟩
        rw [Finset.disjoint_left]
        intro x hxP hxA₁
        exact (mem_sdiff.mp (hPsub hxP)).2 (mem_union_left _ (mem_union_right _ hxA₁))
      have hFA₁_ne : F ≠ A₁ := fun heq ↦ hvnotK (hA₁K (heq ▸ hvF))
      have hFA₀_ne : F ≠ A₀ := fun heq ↦ h0notF (heq ▸ mem_insert_self 0 P)
      have hA₁A₀_ne : A₁ ≠ A₀ := fun heq ↦ h0notA₁ (heq ▸ mem_insert_self 0 P)
      let M₃ : Finset (Finset (Fin 10)) := {F, A₁, A₀}
      have hM₃_card : #M₃ = 3 := by
        have hnot1 : F ∉ ({A₁, A₀} : Finset (Finset (Fin 10))) := by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨hFA₁_ne, hFA₀_ne⟩
        rw [card_insert_of_notMem hnot1, card_pair hA₁A₀_ne]
      have hM₃_match : IsSetMatching M₃ (insert F ℱ) := by
        rw [isSetMatching_iff]
        refine ⟨?_, ?_⟩
        · intro X hX
          rcases mem_insert.mp hX with hXF | hX'
          · rw [hXF]
            exact mem_insert_self F ℱ
          · rcases mem_insert.mp hX' with hXA₁ | hX''
            · rw [hXA₁]
              exact mem_insert_of_mem hA₁ℱ
            · rw [mem_singleton.mp hX'']
              exact mem_insert_of_mem hA₀ℱ
        · intro X hX Y hY hXY
          rcases mem_insert.mp hX with hXF | hX'
          · rw [hXF] at hXY ⊢
            rcases mem_insert.mp hY with hYF | hY'
            · exact (hXY hYF.symm).elim
            · rcases mem_insert.mp hY' with hYA₁ | hY''
              · rw [hYA₁]
                exact hA₁disjF.symm
              · rw [mem_singleton.mp hY'']
                exact hA₀disjF.symm
          · rcases mem_insert.mp hX' with hXA₁ | hX''
            · rw [hXA₁] at hXY ⊢
              rcases mem_insert.mp hY with hYF | hY'
              · rw [hYF]
                exact hA₁disjF
              · rcases mem_insert.mp hY' with hYA₁ | hY''
                · exact (hXY hYA₁.symm).elim
                · rw [mem_singleton.mp hY'']
                  exact hA₀disjA₁.symm
            · rw [mem_singleton.mp hX''] at hXY ⊢
              rcases mem_insert.mp hY with hYF | hY'
              · rw [hYF]
                exact hA₀disjF
              · rcases mem_insert.mp hY' with hYA₁ | hY''
                · rw [hYA₁]
                  exact hA₀disjA₁
                · exact (hXY (mem_singleton.mp hY'').symm).elim
      calc 3 = #M₃ := hM₃_card.symm
        _ ≤ setMatchingNum (insert F ℱ) := le_setMatchingNum_of_isSetMatching hM₃_match
  have hK_cl : IsSetClique 3 ℱ K := isSetClique_iff.mpr fun A hAK hAk ↦
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ A, hAk⟩, Or.inr hAK⟩
  have hcl_eq : setCliqueNum 3 ℱ = 6 := by
    refine le_antisymm ?_ (hK_card ▸ card_le_setCliqueNum_of_isSetClique hK_cl)
    rw [setCliqueNum_le_iff]
    intro U hU
    by_contra hgt
    let U' := U.erase 0
    have hU'_ge : 6 ≤ #U' := by
      change 6 ≤ #(U.erase 0)
      by_cases h0U : (0 : Fin 10) ∈ U
      · rw [card_erase_of_mem h0U]
        omega
      · rw [erase_eq_of_notMem h0U]
        omega
    have hnot_sub : ¬ U' ⊆ K.erase 0 := fun hsub ↦ by
      have hc := card_le_card hsub
      omega
    obtain ⟨v, hvU', hvnotK0⟩ := not_subset.mp hnot_sub
    obtain ⟨hv0, hvU⟩ := mem_erase.mp hvU'
    have hvnotK : v ∉ K := fun hvK ↦ hvnotK0 (mem_erase.mpr ⟨hv0, hvK⟩)
    have hremU' : 2 ≤ #(U'.erase v) := by
      rw [card_erase_of_mem hvU']
      omega
    obtain ⟨P, hPU', hPcard⟩ := exists_subset_card_eq hremU'
    have hvnotP : v ∉ P := fun hvP ↦ (mem_erase.mp (hPU' hvP)).1 rfl
    let E := insert v P
    have hEU : E ⊆ U :=
      insert_subset hvU (hPU'.trans ((erase_subset v U').trans (erase_subset 0 U)))
    have hEk : #E = 3 := by rw [card_insert_of_notMem hvnotP, hPcard]
    have hEℱ := isSetClique_iff.mp hU hEU hEk
    have h0notE : (0 : Fin 10) ∉ E := by
      intro h0E
      rcases mem_insert.mp h0E with h0v | h0P
      · exact hv0 h0v.symm
      · exact (mem_erase.mp ((erase_subset v U') (hPU' h0P))).1 rfl
    have hEK : E ⊆ K := ((mem_filter.mp hEℱ).2).resolve_left h0notE
    exact hvnotK (hEK (mem_insert_self v P))
  have hmain := card_le_saturatedClique_combinatorial_bound (α := Fin 10) (k := 3) (s := 2)
    (by decide) (by decide) hsat (by omega) (by omega) (by decide) (by omega)
  rw [hcl_eq, Fintype.card_fin] at hmain
  exact ⟨ℱ, K, hsat, hK_cl, hK_card, hcl_eq, hout_card, hlink_card, hmain⟩

end Witness

end Finset
