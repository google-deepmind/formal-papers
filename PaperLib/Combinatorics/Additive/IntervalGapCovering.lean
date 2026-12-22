module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.AsymmetricLevSmeliansky
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interval Gap Covering and Half-Circle Progression Covers in `ZMod p`

This module provides two reusable additive-combinatorial covering results in prime cyclic groups
`ZMod p`, proved entirely under standard Lean axioms.

## Main results

* `PaperLib.ZMod.exists_interval_cover_of_add_dense_interval`: if `U, V : Finset (ZMod p)` with
  `0 ∈ U`, `V` nonempty, `U` contained in `{0, 1, ..., L_U}` (`1 ≤ L_U < p`), small additive
  growth `#(U + V) ≤ #U + #V + R` with `R + 3 ≤ #U`, and `U + V` avoiding a density-weighted full
  cover bound, then `V` lies inside a cyclic interval `y₀ + {0, ..., L_V - 1}` of length `L_V`
  satisfying `1 ≤ L_V`, `L_V + L_U ≤ p`, and
  `L_U * L_V ≤ L_U * (#V + R + 1) + (2 * L_V + 2 * L_U) * (L_U + 1 - #U)`.
* `PaperLib.ZMod.exists_ap_cover_of_half_circle_cover`: if `A, B : Finset (ZMod p)` have equal
  cardinality `9 ≤ #A = #B`, satisfy `#(A + B) ≤ (9 / 4) * #A`, and lie inside arithmetic
  progressions of common difference `d ≠ 0` whose lengths sum to less than `p`, then `A` and `B`
  lift without wraparound to `ℤ` and, by the asymmetric Lev–Smeliansky diameter bound, lie inside
  arithmetic progressions of a common nonzero step `d'` of lengths at most `#(A + B) - #A`.

## References

* V. F. Lev and P. Y. Smeliansky, "On addition of two distinct sets of integers", *Acta Arith.*
  **70** (1995), no. 1, 85–91.
* G. A. Freiman, *Foundations of a Structural Theory of Set Addition*, Translations of Mathematical
  Monographs, vol. 37, American Mathematical Society, Providence, RI, 1973.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Pointwise

namespace PaperLib.ZMod

/-! ### Gap-start bound and greedy interval covering -/

section GapCoveringHelpers

/-- Elements of `V` followed by a gap of length `L_U` in `ZMod p`. -/
private def gapStarts {p : ℕ} (V : Finset (ZMod p)) (L_U : ℕ) : Finset (ZMod p) :=
  V.filter fun v ↦ ∀ i ∈ Icc 1 L_U, v + (i : ZMod p) ∉ V

private lemma mem_gapStarts {p : ℕ} {V : Finset (ZMod p)} {L_U : ℕ} {v : ZMod p} :
    v ∈ gapStarts V L_U ↔ v ∈ V ∧ ∀ i ∈ Icc 1 L_U, v + (i : ZMod p) ∉ V := by
  simp [gapStarts]

private lemma card_gapStarts_le_one {p : ℕ} [Fact p.Prime]
    {U V : Finset (ZMod p)} (hU0 : (0 : ZMod p) ∈ U)
    {L_U : ℕ} (hU_sub : ∀ u ∈ U, ∃ i : ℕ, i ≤ L_U ∧ u = (i : ZMod p))
    {R : ℕ} (hadd : #(U + V) ≤ #U + #V + R) (hR : R + 3 ≤ #U) :
    #(gapStarts V L_U) ≤ 1 := by
  let S : ZMod p → Finset (ZMod p) := fun v ↦ (U.erase 0).image (v + ·)
  have hS_card : ∀ v, #(S v) = #U - 1 := fun v ↦ by
    rw [card_image_of_injective _ (add_right_injective v), card_erase_of_mem hU0]
  have hS_sub : ∀ v ∈ gapStarts V L_U, S v ⊆ (U + V) \ V := by
    intro v hv x hx
    rw [mem_gapStarts] at hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨hu0, huU⟩ := mem_erase.mp hu
    obtain ⟨i, hi_le, rfl⟩ := hU_sub u huU
    have hi_pos : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact False.elim (hu0 (by simp))
      · exact hpos
    refine mem_sdiff.mpr ⟨?_, hv.2 i (mem_Icc.mpr ⟨hi_pos, hi_le⟩)⟩
    rw [add_comm v (i : ZMod p)]
    exact add_mem_add huU hv.1
  have hS_disj : Set.PairwiseDisjoint (gapStarts V L_U : Set (ZMod p)) S := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [mem_coe, mem_gapStarts] at hv₁ hv₂
    change Disjoint (S v₁) (S v₂)
    rw [disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨u₁, hu₁, rfl⟩ := mem_image.mp hx₁
    obtain ⟨u₂, hu₂, hEq⟩ := mem_image.mp hx₂
    obtain ⟨hu₁0, hu₁U⟩ := mem_erase.mp hu₁
    obtain ⟨hu₂0, hu₂U⟩ := mem_erase.mp hu₂
    obtain ⟨i, hi_le, rfl⟩ := hU_sub u₁ hu₁U
    obtain ⟨j, hj_le, rfl⟩ := hU_sub u₂ hu₂U
    have hneq_ij : i ≠ j := by
      intro hij
      subst hij
      exact hne (add_right_cancel hEq.symm)
    rcases lt_or_gt_of_ne hneq_ij with hlt | hgt
    · have hstep : v₁ = v₂ + ((j - i : ℕ) : ZMod p) := by
        have hji : (j : ZMod p) = ((j - i : ℕ) : ZMod p) + (i : ZMod p) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hlt)]
        rw [hji, ← add_assoc] at hEq
        exact add_right_cancel hEq.symm
      exact hv₂.2 (j - i) (mem_Icc.mpr ⟨by omega, by omega⟩) (hstep ▸ hv₁.1)
    · have hstep : v₂ = v₁ + ((i - j : ℕ) : ZMod p) := by
        have hij : (i : ZMod p) = ((i - j : ℕ) : ZMod p) + (j : ZMod p) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hgt)]
        rw [hij, ← add_assoc] at hEq
        exact add_right_cancel hEq
      exact hv₁.2 (i - j) (mem_Icc.mpr ⟨by omega, by omega⟩) (hstep ▸ hv₂.1)
  have hbiUnion_sub : (gapStarts V L_U).biUnion S ⊆ (U + V) \ V :=
    biUnion_subset.mpr hS_sub
  have hcard_bi : #(gapStarts V L_U) * (#U - 1) ≤ #((U + V) \ V) := by
    calc #(gapStarts V L_U) * (#U - 1)
        = ∑ _v ∈ gapStarts V L_U, (#U - 1) := by simp
      _ = ∑ v ∈ gapStarts V L_U, #(S v) := sum_congr rfl fun v _ ↦ (hS_card v).symm
      _ = #((gapStarts V L_U).biUnion S) := (card_biUnion hS_disj).symm
      _ ≤ #((U + V) \ V) := card_le_card hbiUnion_sub
  have hV_sub : V ⊆ U + V := fun v hv ↦ by
    simpa only [zero_add] using add_mem_add hU0 hv
  have hsdiff_card : #((U + V) \ V) = #(U + V) - #V := card_sdiff_of_subset hV_sub
  have hle : #(gapStarts V L_U) * (#U - 1) ≤ #U + R := by omega
  by_contra hgt
  have hge2 : 2 ≤ #(gapStarts V L_U) := by omega
  have h2 : 2 * (#U - 1) ≤ #(gapStarts V L_U) * (#U - 1) := Nat.mul_le_mul_right _ hge2
  omega

/-- Strong-induction existence of a greedy covering chain inside `S ⊆ [0, M)`. -/
private lemma exists_greedy_chain {S : Finset ℕ} {M L_U : ℕ}
    (hS_lt : ∀ s ∈ S, s < M)
    (hstep : ∀ s ∈ S, s + L_U < M → ∃ s' ∈ S, s < s' ∧ s' ≤ s + L_U) :
    ∀ k : ℕ, ∀ b ∈ S, M - b ≤ k →
      ∃ L : List ℕ, L.head? = some b ∧
        (∀ x ∈ L, x ∈ S) ∧
        (∀ i (hi : i + 1 < L.length), L[i] < L[i + 1]) ∧
        (∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + L_U) ∧
        (∀ i (hi : i + 2 < L.length), L[i] + L_U < L[i + 2]) ∧
        (∀ hne : L ≠ [], M ≤ L.getLast hne + L_U + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro b hb hbk
    by_cases hdone : M ≤ b + L_U + 1
    · refine ⟨[b], rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        exact List.mem_singleton.mp hx ▸ hb
      · intro i hi; simp at hi
      · intro i hi; simp at hi
      · intro i hi; simp at hi
      · intro _; simpa using hdone
    · have hblt : b + L_U < M := by omega
      obtain ⟨s', hs'S, hbs', hs'le⟩ := hstep b hb hblt
      set T : Finset ℕ := S.filter (· ≤ b + L_U)
      have hTne : T.Nonempty := ⟨s', mem_filter.mpr ⟨hs'S, hs'le⟩⟩
      set b₁ : ℕ := T.max' hTne
      have hb₁T : b₁ ∈ T := max'_mem T hTne
      have hb₁S : b₁ ∈ S := (mem_filter.mp hb₁T).1
      have hb₁le : b₁ ≤ b + L_U := (mem_filter.mp hb₁T).2
      have hbb₁ : b < b₁ := lt_of_lt_of_le hbs' (le_max' T s' (mem_filter.mpr ⟨hs'S, hs'le⟩))
      have hb₁ltM : b₁ < M := hS_lt b₁ hb₁S
      have hlt_k : M - b₁ < k := by omega
      obtain ⟨L', hhead', hmem', hinc', hstep', hskip', hlast'⟩ :=
        ih (M - b₁) hlt_k b₁ hb₁S le_rfl
      have hL'ne : L' ≠ [] := by
        intro hnil
        rw [hnil] at hhead'
        simp at hhead'
      have hL'0 : ∀ h0 : 0 < L'.length, L'[0] = b₁ := by
        intro h0
        cases L' with
        | nil => simp at h0
        | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead'
          simpa using hhead'
      refine ⟨b :: L', rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hb
        · exact hmem' x hx'
      · intro i hi
        cases i with
        | zero =>
          have h0 : 0 < L'.length := by simp only [List.length_cons] at hi; omega
          simpa [hL'0 h0] using hbb₁
        | succ j =>
          exact hinc' j (by simp only [List.length_cons] at hi; omega)
      · intro i hi
        cases i with
        | zero =>
          have h0 : 0 < L'.length := by simp only [List.length_cons] at hi; omega
          simpa [hL'0 h0] using hb₁le
        | succ j =>
          exact hstep' j (by simp only [List.length_cons] at hi; omega)
      · intro i hi
        cases i with
        | zero =>
          have h1 : 1 < L'.length := by simp only [List.length_cons] at hi; omega
          have h01 : L'[0] < L'[1] := hinc' 0 h1
          rw [hL'0 (by omega)] at h01
          have hL'1S : L'[1] ∈ S := hmem' L'[1] (List.getElem_mem h1)
          dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
          by_contra hle
          have hL'1T : L'[1] ∈ T := mem_filter.mpr ⟨hL'1S, by omega⟩
          have hle_b₁ : L'[1] ≤ b₁ := le_max' T L'[1] hL'1T
          omega
        | succ j =>
          exact hskip' j (by simp only [List.length_cons] at hi; omega)
      · intro _
        rw [List.getLast_cons hL'ne]
        exact hlast' hL'ne

private lemma greedy_covering_bound {S U_nat : Finset ℕ} {M L_U : ℕ}
    (h0 : 0 ∈ S) (hS_lt : ∀ s ∈ S, s < M)
    (hstep : ∀ s ∈ S, s + L_U < M → ∃ s' ∈ S, s < s' ∧ s' ≤ s + L_U)
    (hU_sub : U_nat ⊆ Icc 0 L_U) :
    ∃ B : Finset ℕ, B ⊆ S ∧
      L_U * M ≤
        L_U * #(range M ∩ B.biUnion (fun b ↦ U_nat.image (b + ·))) +
          (2 * M + 2 * L_U) * (L_U + 1 - #U_nat) := by
  obtain ⟨L, hhead, hmem, _, hstepL, hskipL, hlastL⟩ :=
    exists_greedy_chain hS_lt hstep M 0 h0 (Nat.sub_le M 0)
  have hLne : L ≠ [] := by
    intro hnil
    rw [hnil] at hhead
    simp at hhead
  set r : ℕ := L.length
  have hr_pos : 1 ≤ r := List.length_pos_of_ne_nil hLne
  have hL0 : L[0]'(by omega) = 0 := by
    cases L with
    | nil => exact False.elim (hLne rfl)
    | cons a tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simpa using hhead
  have hLlast : M ≤ L[r - 1]'(by omega) + L_U + 1 := by
    have hget : L.getLast hLne = L[r - 1]'(by omega) := List.getLast_eq_getElem hLne
    rw [← hget]
    exact hlastL hLne
  -- Step-2 growth: `t * L_U ≤ L[2 * t]` for `2 * t < r`.
  have htwo : ∀ t : ℕ, (ht : 2 * t < r) → t * L_U ≤ L[2 * t]'ht := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t iht =>
      intro ht
      have ht' : 2 * t < r := by omega
      have h1 := iht ht'
      have h2 : L[2 * t]'ht' + L_U < L[2 * t + 2]'ht := hskipL (2 * t) ht
      have hidx : L[2 * t + 2]'ht = L[2 * (t + 1)]'ht := by congr 1
      have hmul : (t + 1) * L_U = t * L_U + L_U := Nat.succ_mul t L_U
      omega
  have hrLU : r * L_U ≤ 2 * M + 2 * L_U := by
    set t : ℕ := (r - 1) / 2
    have h2t_lt : 2 * t < r := by omega
    have hr_le : r ≤ 2 * t + 2 := by omega
    have hL2t_lt : L[2 * t]'h2t_lt < M := hS_lt _ (hmem _ (List.getElem_mem h2t_lt))
    have htLU : t * L_U ≤ M := le_trans (htwo t h2t_lt) (le_of_lt hL2t_lt)
    calc r * L_U ≤ (2 * t + 2) * L_U := Nat.mul_le_mul_right L_U hr_le
      _ = 2 * (t * L_U) + 2 * L_U := by ring
      _ ≤ 2 * M + 2 * L_U := Nat.add_le_add_right (Nat.mul_le_mul_left 2 htLU) _
  set B : Finset ℕ := L.toFinset
  have hB_sub : B ⊆ S := fun x hx ↦ hmem x (List.mem_toFinset.mp hx)
  have hB_card : #B ≤ r := List.toFinset_card_le L
  -- Every `x < M` lies in `Icc L[i] (L[i] + L_U)` for some `i < r`.
  have hcover : range M ⊆ B.biUnion (fun b ↦ Icc b (b + L_U)) := by
    intro x hx
    have hxM : x < M := mem_range.mp hx
    set J : Finset (Fin r) := univ.filter fun i : Fin r ↦ L[i.val] ≤ x
    have hJne : J.Nonempty := ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, by rw [hL0]; omega⟩⟩
    set i₀ : Fin r := J.max' hJne
    have hi₀_le : L[i₀.val] ≤ x := (mem_filter.mp (max'_mem J hJne)).2
    have hx_le : x ≤ L[i₀.val] + L_U := by
      by_cases hlast : i₀.val + 1 < r
      · have hi₁_not : (⟨i₀.val + 1, hlast⟩ : Fin r) ∉ J := by
          intro hi₁J
          have hle := le_max' J ⟨i₀.val + 1, hlast⟩ hi₁J
          have hval : i₀.val + 1 ≤ i₀.val := hle
          omega
        have hgt : x < L[i₀.val + 1]'hlast := by
          have hnot : ¬ (L[i₀.val + 1]'hlast ≤ x) :=
            fun h ↦ hi₁_not (mem_filter.mpr ⟨mem_univ _, h⟩)
          omega
        have hstepi := hstepL i₀.val hlast
        omega
      · have heq : i₀.val = r - 1 := by omega
        have hLx : L[i₀.val] = L[r - 1]'(by omega) := by congr 1
        omega
    refine mem_biUnion.mpr ⟨L[i₀.val], ?_, mem_Icc.mpr ⟨hi₀_le, hx_le⟩⟩
    exact List.mem_toFinset.mpr (List.getElem_mem i₀.isLt)
  set covered : Finset ℕ := B.biUnion (fun b ↦ U_nat.image (b + ·))
  have hsdiff_sub : range M \ covered ⊆
      B.biUnion (fun b ↦ Icc b (b + L_U) \ U_nat.image (b + ·)) := by
    intro x hx
    obtain ⟨hxM, hxnot⟩ := mem_sdiff.mp hx
    obtain ⟨b, hbB, hxb⟩ := mem_biUnion.mp (hcover hxM)
    refine mem_biUnion.mpr ⟨b, hbB, mem_sdiff.mpr ⟨hxb, ?_⟩⟩
    intro hmemU
    exact hxnot (mem_biUnion.mpr ⟨b, hbB, hmemU⟩)
  have hmiss_card : #(range M \ covered) ≤ r * (L_U + 1 - #U_nat) := by
    calc #(range M \ covered)
        ≤ #(B.biUnion (fun b ↦ Icc b (b + L_U) \ U_nat.image (b + ·))) := card_le_card hsdiff_sub
      _ ≤ ∑ b ∈ B, #(Icc b (b + L_U) \ U_nat.image (b + ·)) := card_biUnion_le
      _ = ∑ _b ∈ B, (L_U + 1 - #U_nat) := by
          refine sum_congr rfl fun b _ ↦ ?_
          have hsub_b : U_nat.image (b + ·) ⊆ Icc b (b + L_U) := by
            intro y hy
            obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
            have huIcc := mem_Icc.mp (hU_sub hu)
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          rw [card_sdiff_of_subset hsub_b, Nat.card_Icc,
            card_image_of_injective _ (add_right_injective b)]
          omega
      _ = #B * (L_U + 1 - #U_nat) := by simp
      _ ≤ r * (L_U + 1 - #U_nat) := Nat.mul_le_mul_right _ hB_card
  have hM_split : M ≤ #(range M ∩ covered) + r * (L_U + 1 - #U_nat) := by
    have hEq := card_inter_add_card_sdiff (range M) covered
    rw [card_range] at hEq
    omega
  refine ⟨B, hB_sub, ?_⟩
  calc L_U * M
      ≤ L_U * (#(range M ∩ covered) + r * (L_U + 1 - #U_nat)) :=
        Nat.mul_le_mul_left L_U hM_split
    _ = L_U * #(range M ∩ covered) + (r * L_U) * (L_U + 1 - #U_nat) := by ring
    _ ≤ L_U * #(range M ∩ covered) + (2 * M + 2 * L_U) * (L_U + 1 - #U_nat) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hrLU) _

private lemma card_add_translate_eq {p : ℕ} (U V : Finset (ZMod p)) (c : ZMod p) :
    #(U + V.image (· - c)) = #(U + V) := by
  have hEq : U + V.image (· - c) = (U + V).image (· - c) := by
    ext z
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨u, hu, w, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by ring⟩
    · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨u, hu, v - c, ⟨v, hv, rfl⟩, by ring⟩
  rw [hEq, card_image_of_injective _ (sub_left_injective)]

end GapCoveringHelpers

/-! ### Theorem 1: Cyclic interval cover from dense interval sumset -/

/-- If `U, V : Finset (ZMod p)` with `0 ∈ U`, `V` nonempty, `U` contained in `{0, 1, ..., L_U}`
(`1 ≤ L_U < p`), small additive doubling `#(U + V) ≤ #U + #V + R` with `R + 3 ≤ #U`, and
`U + V` avoiding the full cyclic covering threshold, then `V` is contained in a cyclic interval
`y₀ + {0, ..., L_V - 1}` of length `L_V` satisfying `1 ≤ L_V`, `L_V + L_U ≤ p`, and the
density-weighted length bound
`L_U * L_V ≤ L_U * (#V + R + 1) + (2 * L_V + 2 * L_U) * (L_U + 1 - #U)`. -/
theorem exists_interval_cover_of_add_dense_interval {p : ℕ} [Fact p.Prime]
    {U V : Finset (ZMod p)} (hU0 : (0 : ZMod p) ∈ U) (hV : V.Nonempty)
    {L_U : ℕ} (hLU_pos : 1 ≤ L_U) (hLU_lt : L_U < p)
    (hU_sub : ∀ u ∈ U, ∃ i : ℕ, i ≤ L_U ∧ u = (i : ZMod p))
    {R : ℕ} (hadd : #(U + V) ≤ #U + #V + R)
    (hR : R + 3 ≤ #U)
    (hno_full : L_U * #(U + V) + (2 * p + 2 * L_U) * (L_U + 1 - #U) < L_U * p) :
    ∃ (y₀ : ZMod p) (L_V : ℕ), 1 ≤ L_V ∧ L_V + L_U ≤ p ∧
      (∀ v ∈ V, ∃ j : ℕ, j < L_V ∧ v = y₀ + (j : ZMod p)) ∧
      L_U * L_V ≤ L_U * (#V + R + 1) + (2 * L_V + 2 * L_U) * (L_U + 1 - #U) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨by omega⟩
  set U_nat : Finset ℕ := U.image ZMod.val
  have hU_nat_card : #U_nat = #U := card_image_of_injective U (ZMod.val_injective p)
  have hU_nat_sub : U_nat ⊆ Icc 0 L_U := by
    intro n hn
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
    obtain ⟨i, hi_le, rfl⟩ := hU_sub u hu
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt hi_le hLU_lt)]
    exact mem_Icc.mpr ⟨Nat.zero_le _, hi_le⟩
  have hU_nat_cast : ∀ n ∈ U_nat, (n : ZMod p) ∈ U := by
    intro n hn
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hn
    simpa only [ZMod.natCast_zmod_val] using hu
  have hgap_le : #(gapStarts V L_U) ≤ 1 := card_gapStarts_le_one hU0 hU_sub hadd hR
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hgap_le with hgap0 | hgap1
  · -- Case `#(gapStarts V L_U) = 0`: impossible by `hno_full`.
    exfalso
    obtain ⟨v₀, hv₀⟩ := hV
    set V' : Finset (ZMod p) := V.image (· - v₀)
    have h0V' : (0 : ZMod p) ∈ V' := mem_image.mpr ⟨v₀, hv₀, sub_self v₀⟩
    set S : Finset ℕ := V'.image ZMod.val
    have h0S : 0 ∈ S := mem_image.mpr ⟨0, h0V', ZMod.val_zero⟩
    have hS_lt : ∀ s ∈ S, s < p := by
      intro s hs
      obtain ⟨v', _, rfl⟩ := mem_image.mp hs
      exact ZMod.val_lt v'
    have hstep : ∀ s ∈ S, s + L_U < p → ∃ s' ∈ S, s < s' ∧ s' ≤ s + L_U := by
      intro s hs hslt
      obtain ⟨v', hv', rfl⟩ := mem_image.mp hs
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hv'
      have hv_not : v ∉ gapStarts V L_U := by
        rw [card_eq_zero.mp hgap0]
        exact notMem_empty v
      rw [mem_gapStarts] at hv_not
      push Not at hv_not
      obtain ⟨i, hiIcc, hviV⟩ := hv_not hv
      obtain ⟨hi1, hiLU⟩ := mem_Icc.mp hiIcc
      have hv'i : (v - v₀) + (i : ZMod p) ∈ V' :=
        mem_image.mpr ⟨v + (i : ZMod p), hviV, by ring⟩
      have hcast : ((v - v₀).val + i : ℕ) = (((v - v₀) + (i : ZMod p)).val) := by
        have hEq : (((v - v₀).val + i : ℕ) : ZMod p) = (v - v₀) + (i : ZMod p) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [← hEq, ZMod.val_natCast_of_lt (by omega)]
      refine ⟨(v - v₀).val + i, ?_, by omega, by omega⟩
      rw [hcast]
      exact mem_image.mpr ⟨(v - v₀) + (i : ZMod p), hv'i, rfl⟩
    obtain ⟨B, hB_sub, hbound⟩ := greedy_covering_bound h0S hS_lt hstep hU_nat_sub
    set covered : Finset ℕ := B.biUnion (fun b ↦ U_nat.image (b + ·))
    have himg_sub : (range p ∩ covered).image (Nat.cast : ℕ → ZMod p) ⊆ U + V' := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨b, hbB, hxb⟩ := mem_biUnion.mp (mem_inter.mp hx).2
      obtain ⟨u, huU, rfl⟩ := mem_image.mp hxb
      obtain ⟨v', hv'V', rfl⟩ := mem_image.mp (hB_sub hbB)
      rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm v' (u : ZMod p)]
      exact add_mem_add (hU_nat_cast u huU) hv'V'
    have hcard_cov : #(range p ∩ covered) ≤ #(U + V) := by
      calc #(range p ∩ covered)
          = #((range p ∩ covered).image (Nat.cast : ℕ → ZMod p)) := by
            symm
            refine card_image_of_injOn fun a ha b hb hab ↦ ?_
            have ha' : a < p := mem_range.mp (mem_inter.mp ha).1
            have hb' : b < p := mem_range.mp (mem_inter.mp hb).1
            have hval := congrArg ZMod.val hab
            rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
        _ ≤ #(U + V') := card_le_card himg_sub
        _ = #(U + V) := card_add_translate_eq U V v₀
    rw [hU_nat_card] at hbound
    have hle : L_U * p ≤ L_U * #(U + V) + (2 * p + 2 * L_U) * (L_U + 1 - #U) :=
      le_trans hbound (Nat.add_le_add_right (Nat.mul_le_mul_left L_U hcard_cov) _)
    omega
  · -- Case `#(gapStarts V L_U) = 1`.
    obtain ⟨v_star, hv_star_eq⟩ := card_eq_one.mp hgap1
    have hv_star_mem : v_star ∈ gapStarts V L_U := by
      rw [hv_star_eq]
      exact mem_singleton_self v_star
    have hv_star_V : v_star ∈ V := (mem_gapStarts.mp hv_star_mem).1
    have hv_star_gap : ∀ i ∈ Icc 1 L_U, v_star + (i : ZMod p) ∉ V :=
      (mem_gapStarts.mp hv_star_mem).2
    set V' : Finset (ZMod p) := V.image (· - v_star)
    have hV'_card : #V' = #V := card_image_of_injective V (sub_left_injective)
    have h0V' : (0 : ZMod p) ∈ V' := mem_image.mpr ⟨v_star, hv_star_V, sub_self v_star⟩
    have hV'_gap : ∀ i ∈ Icc 1 L_U, (i : ZMod p) ∉ V' := by
      intro i hi him
      obtain ⟨v, hvV, hvEq⟩ := mem_image.mp him
      have hvv : v = v_star + (i : ZMod p) := eq_add_of_sub_eq' hvEq
      exact hv_star_gap i hi (hvv ▸ hvV)
    by_cases hV1 : #V' = 1
    · -- Subcase `#V = 1`: `V = {v_star}`.
      have hVcard1 : #V = 1 := by omega
      have hV_eq : V = {v_star} := eq_singleton_iff_unique_mem.mpr ⟨hv_star_V, fun v hv ↦ by
        obtain ⟨x, hx⟩ := card_eq_one.mp hVcard1
        rw [hx] at hv hv_star_V
        rw [mem_singleton.mp hv, mem_singleton.mp hv_star_V]⟩
      refine ⟨v_star, 1, le_rfl, by omega, ?_, ?_⟩
      · intro v hv
        rw [hV_eq, mem_singleton] at hv
        exact ⟨0, Nat.zero_lt_one, by simp [hv]⟩
      · have : L_U * 1 ≤ L_U * (#V + R + 1) := Nat.mul_le_mul_left L_U (by omega)
        omega
    · -- Subcase `2 ≤ #V'`: pick the minimal nonzero residue `w` in `V'`.
      have hV'ge2 : 2 ≤ #V' := by
        have hpos : 1 ≤ #V := card_pos.mpr hV
        omega
      have herase_ne : (V'.erase 0).Nonempty := by
        rw [← card_pos, card_erase_of_mem h0V']
        omega
      set S' : Finset ℕ := (V'.erase 0).image ZMod.val
      have hS'ne : S'.Nonempty := herase_ne.image ZMod.val
      set w : ℕ := S'.min' hS'ne
      have hwS' : w ∈ S' := min'_mem S' hS'ne
      obtain ⟨v'_w, hv'_w, hval_w⟩ := mem_image.mp hwS'
      obtain ⟨hv'_w_ne0, hv'_w_V'⟩ := mem_erase.mp hv'_w
      have hw_lt_p : w < p := hval_w ▸ ZMod.val_lt v'_w
      have hw_pos : 1 ≤ w := by
        rcases Nat.eq_zero_or_pos w with hw0 | hpos
        · exfalso
          apply hv'_w_ne0
          rw [← ZMod.natCast_zmod_val v'_w, hval_w, hw0, Nat.cast_zero]
        · exact hpos
      have hLU_lt_w : L_U < w := by
        by_contra hle
        have hwIcc : w ∈ Icc 1 L_U := mem_Icc.mpr ⟨hw_pos, by omega⟩
        have hwV' : (w : ZMod p) ∈ V' := by
          rw [← hval_w, ZMod.natCast_zmod_val]
          exact hv'_w_V'
        exact hV'_gap w hwIcc hwV'
      set y₀ : ZMod p := v_star + (w : ZMod p)
      set L_V : ℕ := p - w + 1
      have hLV_pos : 1 ≤ L_V := by omega
      have hLV_add_LU : L_V + L_U ≤ p := by omega
      set V'' : Finset (ZMod p) := V.image (· - y₀)
      have hV''_val_lt : ∀ v'' ∈ V'', v''.val < L_V := by
        intro v'' hv''
        obtain ⟨v, hvV, rfl⟩ := mem_image.mp hv''
        set v' : ZMod p := v - v_star
        have hv'V' : v' ∈ V' := mem_image.mpr ⟨v, hvV, rfl⟩
        have hv''_eq : v - y₀ = v' - (w : ZMod p) := by
          simp only [v', y₀]
          ring
        rw [hv''_eq]
        by_cases hv'0 : v' = 0
        · rw [hv'0, zero_sub]
          have hneg : -(w : ZMod p) = ((p - w : ℕ) : ZMod p) := by
            apply eq_of_sub_eq_zero
            have : (-(w : ZMod p)) - ((p - w : ℕ) : ZMod p) = -(((p - w + w : ℕ) : ZMod p)) := by
              push_cast
              ring
            rw [this, Nat.sub_add_cancel (le_of_lt hw_lt_p), ZMod.natCast_self, neg_zero]
          rw [hneg, ZMod.val_natCast_of_lt (by omega)]
          omega
        · have hv'_val_mem : v'.val ∈ S' :=
            mem_image.mpr ⟨v', mem_erase.mpr ⟨hv'0, hv'V'⟩, rfl⟩
          have hw_le_val : w ≤ v'.val := min'_le S' v'.val hv'_val_mem
          have hv'_val_lt : v'.val < p := ZMod.val_lt v'
          have hsub : v' - (w : ZMod p) = ((v'.val - w : ℕ) : ZMod p) := by
            rw [Nat.cast_sub hw_le_val, ZMod.natCast_zmod_val]
          rw [hsub, ZMod.val_natCast_of_lt (by omega)]
          omega
      have hV_cov : ∀ v ∈ V, ∃ j : ℕ, j < L_V ∧ v = y₀ + (j : ZMod p) := by
        intro v hv
        refine ⟨(v - y₀).val, hV''_val_lt (v - y₀) (mem_image.mpr ⟨v, hv, rfl⟩), ?_⟩
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      have hy₀V : y₀ ∈ V := by
        have hwV' : (w : ZMod p) ∈ V' := by
          rw [← hval_w, ZMod.natCast_zmod_val]
          exact hv'_w_V'
        obtain ⟨v, hvV, hvEq⟩ := mem_image.mp hwV'
        have : v = y₀ := eq_add_of_sub_eq' hvEq
        exact this ▸ hvV
      have h0V'' : (0 : ZMod p) ∈ V'' := mem_image.mpr ⟨y₀, hy₀V, sub_self y₀⟩
      have hlast_eq : v_star - y₀ = ((L_V - 1 : ℕ) : ZMod p) := by
        have h1 : v_star - y₀ = -(w : ZMod p) := by simp only [y₀]; ring
        have h2 : L_V - 1 = p - w := by omega
        rw [h1, h2]
        apply eq_of_sub_eq_zero
        have : (-(w : ZMod p)) - ((p - w : ℕ) : ZMod p) = -(((p - w + w : ℕ) : ZMod p)) := by
          push_cast
          ring
        rw [this, Nat.sub_add_cancel (le_of_lt hw_lt_p), ZMod.natCast_self, neg_zero]
      have hlastV'' : ((L_V - 1 : ℕ) : ZMod p) ∈ V'' :=
        hlast_eq ▸ mem_image.mpr ⟨v_star, hv_star_V, rfl⟩
      set S : Finset ℕ := V''.image ZMod.val
      have h0S : 0 ∈ S := mem_image.mpr ⟨0, h0V'', ZMod.val_zero⟩
      have hS_lt : ∀ s ∈ S, s < L_V := by
        intro s hs
        obtain ⟨v'', hv'', rfl⟩ := mem_image.mp hs
        exact hV''_val_lt v'' hv''
      have hstep : ∀ s ∈ S, s + L_U < L_V → ∃ s' ∈ S, s < s' ∧ s' ≤ s + L_U := by
        intro s hs hslt
        obtain ⟨v'', hv'', rfl⟩ := mem_image.mp hs
        obtain ⟨v, hvV, rfl⟩ := mem_image.mp hv''
        have hv_ne : v ≠ v_star := by
          intro hEq
          subst hEq
          rw [hlast_eq, ZMod.val_natCast_of_lt (by omega)] at hslt
          omega
        have hv_not : v ∉ gapStarts V L_U := by
          rw [hv_star_eq, mem_singleton]
          exact hv_ne
        rw [mem_gapStarts] at hv_not
        push Not at hv_not
        obtain ⟨i, hiIcc, hviV⟩ := hv_not hvV
        obtain ⟨hi1, hiLU⟩ := mem_Icc.mp hiIcc
        have hv''i : (v - y₀) + (i : ZMod p) ∈ V'' :=
          mem_image.mpr ⟨v + (i : ZMod p), hviV, by ring⟩
        have hcast : ((v - y₀).val + i : ℕ) = ((v - y₀) + (i : ZMod p)).val := by
          have hEq : (((v - y₀).val + i : ℕ) : ZMod p) = (v - y₀) + (i : ZMod p) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
          rw [← hEq, ZMod.val_natCast_of_lt (by omega)]
        refine ⟨(v - y₀).val + i, ?_, by omega, by omega⟩
        rw [hcast]
        exact mem_image.mpr ⟨(v - y₀) + (i : ZMod p), hv''i, rfl⟩
      obtain ⟨B, hB_sub, hbound⟩ := greedy_covering_bound h0S hS_lt hstep hU_nat_sub
      set covered : Finset ℕ := B.biUnion (fun b ↦ U_nat.image (b + ·))
      set A_cov : Finset (ZMod p) := (range L_V ∩ covered).image (Nat.cast : ℕ → ZMod p)
      set A_tail : Finset (ZMod p) := (U.erase 0).image (((L_V - 1 : ℕ) : ZMod p) + ·)
      have hAcov_card : #A_cov = #(range L_V ∩ covered) := by
        refine card_image_of_injOn fun a ha b hb hab ↦ ?_
        have ha' : a < p := lt_of_lt_of_le (mem_range.mp (mem_inter.mp ha).1) (by omega)
        have hb' : b < p := lt_of_lt_of_le (mem_range.mp (mem_inter.mp hb).1) (by omega)
        have hval := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
      have hAtail_card : #A_tail = #U - 1 := by
        rw [card_image_of_injective _ (add_right_injective _), card_erase_of_mem hU0]
      have hAcov_sub : A_cov ⊆ U + V'' := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        obtain ⟨b, hbB, hxb⟩ := mem_biUnion.mp (mem_inter.mp hx).2
        obtain ⟨u, huU, rfl⟩ := mem_image.mp hxb
        obtain ⟨v'', hv''V'', rfl⟩ := mem_image.mp (hB_sub hbB)
        rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm v'' (u : ZMod p)]
        exact add_mem_add (hU_nat_cast u huU) hv''V''
      have hAtail_sub : A_tail ⊆ U + V'' := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
        rw [add_comm ((L_V - 1 : ℕ) : ZMod p) u]
        exact add_mem_add (mem_erase.mp hu).2 hlastV''
      have hdisj : Disjoint A_cov A_tail := by
        rw [disjoint_left]
        intro z hz1 hz2
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz1
        have hxLV : x < L_V := mem_range.mp (mem_inter.mp hx).1
        obtain ⟨u, hu, hEq⟩ := mem_image.mp hz2
        obtain ⟨hu0, huU⟩ := mem_erase.mp hu
        obtain ⟨i, hi_le, rfl⟩ := hU_sub u huU
        have hi_pos : 1 ≤ i := by
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · exact False.elim (hu0 (by simp))
          · exact hpos
        have hcast : ((L_V - 1 : ℕ) : ZMod p) + (i : ZMod p) = ((L_V - 1 + i : ℕ) : ZMod p) := by
          push_cast
          rfl
        rw [hcast] at hEq
        have hval := congrArg ZMod.val hEq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        omega
      have hsum_le : #A_cov + #A_tail ≤ #(U + V) := by
        calc #A_cov + #A_tail
            = #(A_cov ∪ A_tail) := (card_union_of_disjoint hdisj).symm
          _ ≤ #(U + V'') := card_le_card (union_subset hAcov_sub hAtail_sub)
          _ = #(U + V) := card_add_translate_eq U V y₀
      have hcov_le : #(range L_V ∩ covered) ≤ #V + R + 1 := by omega
      rw [hU_nat_card] at hbound
      refine ⟨y₀, L_V, hLV_pos, hLV_add_LU, hV_cov, ?_⟩
      exact le_trans hbound (Nat.add_le_add_right (Nat.mul_le_mul_left L_U hcov_le) _)

/-! ### Theorem 2: Progression cover from half-circle cover via Lev–Smeliansky -/

/-- If `A, B : Finset (ZMod p)` satisfy `9 ≤ #A = #B`, `#(A + B) ≤ (2 + 1 / 4) * #A`, and lie in
arithmetic progressions of common nonzero step `d` whose lengths satisfy `L_A + L_B < p`, then
`A` and `B` lie in arithmetic progressions of a common nonzero step `d'` with at most
`#(A + B) - #A` steps each. -/
theorem exists_ap_cover_of_half_circle_cover {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} (hA_lo : 9 ≤ #A) (hAB_eq : #A = #B)
    (hsmall : (#(A + B) : ℝ) ≤ (2 + 1 / 4 : ℝ) * (#A : ℝ))
    {x₀ y₀ d : ZMod p} (hd : d ≠ 0) {L_A L_B : ℕ} (hsum_lt : L_A + L_B < p)
    (hA_cov : ∀ a ∈ A, ∃ i : ℕ, i ≤ L_A ∧ a = x₀ + i • d)
    (hB_cov : ∀ b ∈ B, ∃ j : ℕ, j ≤ L_B ∧ b = y₀ + j • d) :
    ∃ (x₀' y₀' d' : ZMod p), d' ≠ 0 ∧
      (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + B) - #A ∧ a = x₀' + i • d') ∧
      (∀ b ∈ B, ∃ j : ℕ, j ≤ #(A + B) - #B ∧ b = y₀' + j • d') := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let fA : ZMod p → ℤ := fun a ↦ ((d⁻¹ * (a - x₀)).val : ℤ)
  let fB : ZMod p → ℤ := fun b ↦ ((d⁻¹ * (b - y₀)).val : ℤ)
  have hfA_inj : Function.Injective fA := by
    intro a₁ a₂ hEq
    have hval : (d⁻¹ * (a₁ - x₀)).val = (d⁻¹ * (a₂ - x₀)).val := Int.ofNat.inj hEq
    have hmul : d⁻¹ * (a₁ - x₀) = d⁻¹ * (a₂ - x₀) := ZMod.val_injective p hval
    have hsub : a₁ - x₀ = a₂ - x₀ := by
      have := congrArg (d * ·) hmul
      simpa [← mul_assoc, mul_inv_cancel₀ hd] using this
    exact sub_left_injective hsub
  have hfB_inj : Function.Injective fB := by
    intro b₁ b₂ hEq
    have hval : (d⁻¹ * (b₁ - y₀)).val = (d⁻¹ * (b₂ - y₀)).val := Int.ofNat.inj hEq
    have hmul : d⁻¹ * (b₁ - y₀) = d⁻¹ * (b₂ - y₀) := ZMod.val_injective p hval
    have hsub : b₁ - y₀ = b₂ - y₀ := by
      have := congrArg (d * ·) hmul
      simpa [← mul_assoc, mul_inv_cancel₀ hd] using this
    exact sub_left_injective hsub
  have hfA_prop : ∀ a ∈ A, 0 ≤ fA a ∧ fA a ≤ (L_A : ℤ) ∧ x₀ + (fA a : ZMod p) * d = a := by
    intro a ha
    obtain ⟨i, hi_le, rfl⟩ := hA_cov a ha
    have hinv : d⁻¹ * (x₀ + i • d - x₀) = (i : ZMod p) := by
      rw [add_sub_cancel_left, nsmul_eq_mul, mul_comm (i : ZMod p) d, ← mul_assoc,
        inv_mul_cancel₀ hd, one_mul]
    have hval : (d⁻¹ * (x₀ + i • d - x₀)).val = i := by
      rw [hinv, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · simp only [fA, hval]; exact Int.natCast_nonneg i
    · simp only [fA, hval]; exact Int.ofNat_le.mpr hi_le
    · dsimp only [fA]
      rw [hval, Int.cast_natCast, nsmul_eq_mul]
  have hfB_prop : ∀ b ∈ B, 0 ≤ fB b ∧ fB b ≤ (L_B : ℤ) ∧ y₀ + (fB b : ZMod p) * d = b := by
    intro b hb
    obtain ⟨j, hj_le, rfl⟩ := hB_cov b hb
    have hinv : d⁻¹ * (y₀ + j • d - y₀) = (j : ZMod p) := by
      rw [add_sub_cancel_left, nsmul_eq_mul, mul_comm (j : ZMod p) d, ← mul_assoc,
        inv_mul_cancel₀ hd, one_mul]
    have hval : (d⁻¹ * (y₀ + j • d - y₀)).val = j := by
      rw [hinv, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · simp only [fB, hval]; exact Int.natCast_nonneg j
    · simp only [fB, hval]; exact Int.ofNat_le.mpr hj_le
    · dsimp only [fB]
      rw [hval, Int.cast_natCast, nsmul_eq_mul]
  set X : Finset ℤ := A.image fA
  set Y : Finset ℤ := B.image fB
  have hX_card : #X = #A := card_image_of_injective A hfA_inj
  have hY_card : #Y = #B := card_image_of_injective B hfB_inj
  have hX_bounds : ∀ x ∈ X, 0 ≤ x ∧ x ≤ (L_A : ℤ) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact ⟨(hfA_prop a ha).1, (hfA_prop a ha).2.1⟩
  have hY_bounds : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ (L_B : ℤ) := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    exact ⟨(hfB_prop b hb).1, (hfB_prop b hb).2.1⟩
  let φ : ℤ → ZMod p := fun z ↦ (x₀ + y₀) + (z : ZMod p) * d
  have hφ_img : (X + Y).image φ = A + B := by
    ext c
    simp only [mem_image, mem_add]
    constructor
    · rintro ⟨z, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      refine ⟨a, ha, b, hb, ?_⟩
      have ha_eq := (hfA_prop a ha).2.2
      have hb_eq := (hfB_prop b hb).2.2
      calc a + b = (x₀ + (fA a : ZMod p) * d) + (y₀ + (fB b : ZMod p) * d) := by rw [ha_eq, hb_eq]
        _ = φ (fA a + fB b) := by simp only [φ, Int.cast_add]; ring
    · rintro ⟨a, ha, b, hb, rfl⟩
      refine ⟨fA a + fB b, ⟨fA a, mem_image_of_mem fA ha, fB b, mem_image_of_mem fB hb, rfl⟩, ?_⟩
      have ha_eq := (hfA_prop a ha).2.2
      have hb_eq := (hfB_prop b hb).2.2
      calc φ (fA a + fB b)
          = (x₀ + (fA a : ZMod p) * d) + (y₀ + (fB b : ZMod p) * d) := by
            simp only [φ, Int.cast_add]; ring
        _ = a + b := by rw [ha_eq, hb_eq]
  have hXY_card : #(X + Y) = #(A + B) := by
    rw [← hφ_img]
    symm
    refine card_image_of_injOn fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := mem_add.mp hz₁
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := mem_add.mp hz₂
    have h1 := hX_bounds x₁ hx₁
    have h2 := hY_bounds y₁ hy₁
    have h3 := hX_bounds x₂ hx₂
    have h4 := hY_bounds y₂ hy₂
    have hmul : ((x₁ + y₁ : ℤ) : ZMod p) * d = ((x₂ + y₂ : ℤ) : ZMod p) * d :=
      add_left_cancel hEq
    have hcast : ((x₁ + y₁ : ℤ) : ZMod p) = ((x₂ + y₂ : ℤ) : ZMod p) := mul_right_cancel₀ hd hmul
    have hnat1 : ((x₁ + y₁ : ℤ) : ZMod p) = (((x₁ + y₁).toNat : ℕ) : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have hnat2 : ((x₂ + y₂ : ℤ) : ZMod p) = (((x₂ + y₂).toNat : ℕ) : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hnat1, hnat2] at hcast
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  have hX : X.Nonempty := card_pos.mp (by omega)
  have hY : Y.Nonempty := card_pos.mp (by omega)
  have h4small : 4 * #(A + B) ≤ 9 * #A := by
    have hR : (4 * #(A + B) : ℝ) ≤ (9 * #A : ℝ) := by linarith
    exact_mod_cast hR
  have hsmall_XY : 4 * #(X + Y) < 7 * min #X #Y + 3 * max #X #Y - 8 := by omega
  have hdiam := PaperLib.Finset.max_sub_min_le_of_asymmetric_card_add_le
    hX hY (by omega) (by omega) hsmall_XY
  dsimp only at hdiam
  set a₀ : ℤ := X.min' hX
  set b₀ : ℤ := Y.min' hY
  set X₀ : Finset ℤ := X.image (· - a₀)
  set Y₀ : Finset ℤ := Y.image (· - b₀)
  set g : ℕ := Int.gcd (X₀.gcd id) (Y₀.gcd id)
  have hg_dvd_X₀ : ∀ u ∈ X₀, (g : ℤ) ∣ u := fun u hu ↦ by
    have h1 : (g : ℤ) ∣ X₀.gcd id := by
      rw [Int.coe_gcd]
      exact GCDMonoid.gcd_dvd_left _ _
    exact dvd_trans h1 (gcd_dvd hu)
  have hg_dvd_Y₀ : ∀ v ∈ Y₀, (g : ℤ) ∣ v := fun v hv ↦ by
    have h1 : (g : ℤ) ∣ Y₀.gcd id := by
      rw [Int.coe_gcd]
      exact GCDMonoid.gcd_dvd_right _ _
    exact dvd_trans h1 (gcd_dvd hv)
  -- Show `1 ≤ g < p`, hence `(g : ZMod p) ≠ 0`.
  have ha_lt_max : a₀ < X.max' hX := by
    have hX_gt1 : 1 < #X := by omega
    obtain ⟨x, hx, hxa⟩ := exists_mem_ne hX_gt1 a₀
    have hle1 : a₀ ≤ x := min'_le X x hx
    have hle2 : x ≤ X.max' hX := le_max' X x hx
    omega
  have hu₀_dvd : (g : ℤ) ∣ (X.max' hX - a₀) :=
    hg_dvd_X₀ _ (mem_image.mpr ⟨X.max' hX, max'_mem X hX, rfl⟩)
  have hg_pos : 0 < g := by
    by_contra hg0
    have hge0 : g = 0 := by omega
    rw [hge0, Nat.cast_zero, zero_dvd_iff] at hu₀_dvd
    omega
  have hg_lt_p : g < p := by
    have hgle : (g : ℤ) ≤ X.max' hX - a₀ := Int.le_of_dvd (by omega) hu₀_dvd
    have hmax_le : X.max' hX ≤ (L_A : ℤ) := (hX_bounds _ (max'_mem X hX)).2
    have hmin_nn : 0 ≤ a₀ := (hX_bounds _ (min'_mem X hX)).1
    omega
  have hg_ne0 : (g : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ g := (ZMod.natCast_eq_zero_iff g p).mp h0
    have hple : p ≤ g := Nat.le_of_dvd hg_pos hdvd
    omega
  set x₀' : ZMod p := x₀ + (a₀ : ZMod p) * d
  set y₀' : ZMod p := y₀ + (b₀ : ZMod p) * d
  set d' : ZMod p := (g : ZMod p) * d
  refine ⟨x₀', y₀', d', mul_ne_zero hg_ne0 hd, ?_, ?_⟩
  · intro a ha
    set x : ℤ := fA a
    have hxX : x ∈ X := mem_image_of_mem fA ha
    have hx_ge : a₀ ≤ x := min'_le X x hxX
    have hx_le : x ≤ X.max' hX := le_max' X x hxX
    have hdvdZ : (g : ℤ) ∣ (x - a₀) := hg_dvd_X₀ _ (mem_image.mpr ⟨x, hxX, rfl⟩)
    have hdvdN : g ∣ (x - a₀).toNat := by
      rw [← Int.ofNat_dvd, Int.toNat_of_nonneg (by omega)]
      exact hdvdZ
    set i : ℕ := (x - a₀).toNat / g
    have hi_le : i ≤ #(A + B) - #A := by
      have hdiv : i ≤ (X.max' hX - a₀).toNat / g :=
        Nat.div_le_div_right (by omega)
      have hmax_bd : (X.max' hX - a₀).toNat / g + min #X #Y ≤ #(X + Y) :=
        le_trans (Nat.add_le_add_right (le_max_left _ _) _) hdiam
      omega
    have hig : ((i * g : ℕ) : ℤ) = x - a₀ := by
      rw [Nat.div_mul_cancel hdvdN, Int.toNat_of_nonneg (by omega)]
    have hx_cast : (x : ZMod p) = (a₀ : ZMod p) + (i : ZMod p) * (g : ZMod p) := by
      have hEq : (x : ℤ) = a₀ + (i : ℤ) * (g : ℤ) := by
        rw [← Int.natCast_mul]
        omega
      have hc := congrArg (Int.cast : ℤ → ZMod p) hEq
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hc
    refine ⟨i, hi_le, ?_⟩
    calc a = x₀ + (x : ZMod p) * d := (hfA_prop a ha).2.2.symm
      _ = x₀ + ((a₀ : ZMod p) + (i : ZMod p) * (g : ZMod p)) * d := by rw [hx_cast]
      _ = x₀' + i • d' := by simp only [x₀', d', nsmul_eq_mul]; ring
  · intro b hb
    set y : ℤ := fB b
    have hyY : y ∈ Y := mem_image_of_mem fB hb
    have hy_ge : b₀ ≤ y := min'_le Y y hyY
    have hy_le : y ≤ Y.max' hY := le_max' Y y hyY
    have hdvdZ : (g : ℤ) ∣ (y - b₀) := hg_dvd_Y₀ _ (mem_image.mpr ⟨y, hyY, rfl⟩)
    have hdvdN : g ∣ (y - b₀).toNat := by
      rw [← Int.ofNat_dvd, Int.toNat_of_nonneg (by omega)]
      exact hdvdZ
    set j : ℕ := (y - b₀).toNat / g
    have hj_le : j ≤ #(A + B) - #B := by
      have hdiv : j ≤ (Y.max' hY - b₀).toNat / g :=
        Nat.div_le_div_right (by omega)
      have hmax_bd : (Y.max' hY - b₀).toNat / g + min #X #Y ≤ #(X + Y) :=
        le_trans (Nat.add_le_add_right (le_max_right _ _) _) hdiam
      omega
    have hjg : ((j * g : ℕ) : ℤ) = y - b₀ := by
      rw [Nat.div_mul_cancel hdvdN, Int.toNat_of_nonneg (by omega)]
    have hy_cast : (y : ZMod p) = (b₀ : ZMod p) + (j : ZMod p) * (g : ZMod p) := by
      have hEq : (y : ℤ) = b₀ + (j : ℤ) * (g : ℤ) := by
        rw [← Int.natCast_mul]
        omega
      have hc := congrArg (Int.cast : ℤ → ZMod p) hEq
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hc
    refine ⟨j, hj_le, ?_⟩
    calc b = y₀ + (y : ZMod p) * d := (hfB_prop b hb).2.2.symm
      _ = y₀ + ((b₀ : ZMod p) + (j : ZMod p) * (g : ZMod p)) * d := by rw [hy_cast]
      _ = y₀' + j • d' := by simp only [y₀', d', nsmul_eq_mul]; ring

/-! ### Non-vacuity examples -/

section NonVacuity

example :
    let U : Finset (ZMod 11) := {0, 1, 2, 3}
    let V : Finset (ZMod 11) := {0, 1}
    ∃ (y₀ : ZMod 11) (L_V : ℕ), 1 ≤ L_V ∧ L_V + 3 ≤ 11 ∧
      (∀ v ∈ V, ∃ j : ℕ, j < L_V ∧ v = y₀ + (j : ZMod 11)) ∧
      3 * L_V ≤ 3 * (#V + 0 + 1) + (2 * L_V + 2 * 3) * (3 + 1 - #U) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact exists_interval_cover_of_add_dense_interval (p := 11)
    (U := ({0, 1, 2, 3} : Finset (ZMod 11))) (V := ({0, 1} : Finset (ZMod 11)))
    (L_U := 3) (R := 0) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private lemma exists_ap_cover_nonvacuity_aux {p n : ℕ} [Fact p.Prime]
    (hn : 9 ≤ n) (hp : 2 * n ≤ p) :
    ∃ (A : Finset (ZMod p)) (x₀' y₀' d' : ZMod p), #A = n ∧ d' ≠ 0 ∧
      (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + A) - #A ∧ a = x₀' + i • d') ∧
      (∀ b ∈ A, ∃ j : ℕ, j ≤ #(A + A) - #A ∧ b = y₀' + j • d') := by
  have : NeZero p := ⟨by omega⟩
  set A : Finset (ZMod p) := (range n).image (Nat.cast : ℕ → ZMod p)
  have hA : #A = n := by
    rw [card_image_of_injOn]
    · exact card_range n
    · intro a ha b hb hab
      have ha' : a < p := by have := mem_range.mp ha; omega
      have hb' : b < p := by have := mem_range.mp hb; omega
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
  have hAA_le : #(A + A) ≤ 2 * n - 1 := by
    have hsub : A + A ⊆ (range (2 * n - 1)).image (Nat.cast : ℕ → ZMod p) := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      rw [mem_range] at hi hj
      exact mem_image.mpr ⟨i + j, mem_range.mpr (by omega), Nat.cast_add i j⟩
    exact le_trans (card_le_card hsub) (le_trans card_image_le (by rw [card_range]))
  have hsmall : (#(A + A) : ℝ) ≤ (2 + 1 / 4 : ℝ) * (#A : ℝ) := by
    have hAA_le2 : #(A + A) ≤ 2 * #A := by omega
    have hAA_real : (#(A + A) : ℝ) ≤ (2 * #A : ℝ) := by exact_mod_cast hAA_le2
    have hA_nn : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
    linarith
  have hcov : ∀ a ∈ A, ∃ i : ℕ, i ≤ n - 1 ∧ a = 0 + i • (1 : ZMod p) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact ⟨i, by rw [mem_range] at hi; omega, by simp⟩
  obtain ⟨x₀', y₀', d', hd', hA', hB'⟩ :=
    exists_ap_cover_of_half_circle_cover (p := p) (A := A) (B := A)
      (x₀ := 0) (y₀ := 0) (d := 1) (L_A := n - 1) (L_B := n - 1)
      (by omega) rfl hsmall one_ne_zero (by omega) hcov hcov
  exact ⟨A, x₀', y₀', d', hA, hd', hA', hB'⟩

example :
    ∃ (A : Finset (ZMod 23)) (x₀' y₀' d' : ZMod 23), #A = 9 ∧ d' ≠ 0 ∧
      (∀ a ∈ A, ∃ i : ℕ, i ≤ #(A + A) - #A ∧ a = x₀' + i • d') ∧
      (∀ b ∈ A, ∃ j : ℕ, j ≤ #(A + A) - #A ∧ b = y₀' + j • d') := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact exists_ap_cover_nonvacuity_aux (p := 23) (n := 9) (by omega) (by omega)

end NonVacuity

end PaperLib.ZMod
