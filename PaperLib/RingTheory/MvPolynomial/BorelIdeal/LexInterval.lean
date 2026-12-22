/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RingTheory.MvPolynomial.BorelIdeal.BorelHilbert

/-!
# Lexicographic Intervals, Path Costs, and Bonanzinga–Eliahou Identities

This module develops lexicographic-interval combinatorics and maximum-generator exponent
formulas for principal Borel ideals in `MvPolynomial (Fin (n + 1)) K` (following
[Bonanzinga 2003] and [Bonanzinga–Eliahou 2021]):

1. **Maximum-generator exponent (`PaperLib.MvPolynomial.maxgenExp`)**: counts occurrences of each
   last active variable index `lastVarIdx v` across a finite set `B` of exponent tuples.
2. **Lex upper segments, lex intervals, `lexPred`, and `lexCost`**: defines `lexUpperSeg u`,
   the half-open interval `lexInterval u v`, the lexicographic predecessor step `lexPred u`
   (moving upward in `toLex`), and the path cost `lexCost u v = maxgenExp (lexInterval u v)`.
3. **Gaps, cogaps, `\tilde{u}`, and Bonanzinga–Eliahou identities**: defines `gapsFinset u`,
   `tildeMonomial u`, `cogapsFinset u`, `mgMonomial u`, and `mcMonomial u`, characterizes
   `tildeMonomial u`, and proves `mgMonomial_add_single_of_lastVarIdx_le`,
   `mgMonomial_add_single_last`, and `mgMonomial_eq_prod`.

## References

* Vittoria Bonanzinga, Shalom Eliahou, *On the Gotzmann threshold of monomials*,
  arXiv:2403.09497 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open Finset

private lemma degree_eq_sum_univ_li {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]; exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

private lemma prefixSum_le_degree_li {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (m : Fin (n + 1)) :
    prefixSum u m ≤ u.degree := by
  rw [prefixSum_apply, degree_eq_sum_univ_li]; exact sum_le_sum_of_subset (subset_univ _)

private lemma prefixSum_eq_degree_of_lastVarIdx_le {n : ℕ} {u : Fin (n + 1) →₀ ℕ}
    {m : Fin (n + 1)} (hm : lastVarIdx u ≤ m) : prefixSum u m = u.degree := by
  rw [prefixSum_apply, degree_eq_sum_univ_li]
  exact sum_subset (subset_univ _) fun i _ hi ↦
    apply_eq_zero_of_lastVarIdx_lt (lt_of_le_of_lt hm (not_le.mp (mem_Iic.not.mp hi)))

private lemma lastVarIdx_le_of_degree_le_prefixSum {n : ℕ} {u : Fin (n + 1) →₀ ℕ}
    {m : Fin (n + 1)} (h : u.degree ≤ prefixSum u m) : lastVarIdx u ≤ m := by
  by_contra hlt; rw [not_le] at hlt
  have hne : u ≠ 0 := fun h0 ↦ by rw [h0, lastVarIdx_zero] at hlt; simp at hlt
  have hpos := apply_lastVarIdx_pos hne
  have hle : prefixSum u m + u (lastVarIdx u) ≤ u.degree := by
    rw [prefixSum_apply, degree_eq_sum_univ_li, add_comm,
      ← sum_insert (show lastVarIdx u ∉ Iic m by simp [hlt])]
    exact sum_le_sum_of_subset (subset_univ _)
  omega

private lemma exists_min_ne_li {n : ℕ} {a b : Fin (n + 1) →₀ ℕ} (hne : a ≠ b) :
    ∃ k : Fin (n + 1), a k ≠ b k ∧ ∀ j < k, a j = b j := by
  classical
  let S : Finset (Fin (n + 1)) := univ.filter fun i ↦ a i ≠ b i
  have hS : S.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; apply hne; ext i
    have hi : i ∉ S := hemp ▸ notMem_empty i; simpa [S] using hi
  exact ⟨S.min' hS, (mem_filter.mp (min'_mem S hS)).2, fun j hj ↦ by
    have hnot : j ∉ S := fun hm ↦ not_lt_of_ge (min'_le S j hm) hj
    simpa [S] using hnot⟩

private lemma eq_single_zero_of_lastVarIdx_eq_zero {n : ℕ} {u : Fin (n + 1) →₀ ℕ}
    (h : lastVarIdx u = 0) : u = Finsupp.single 0 u.degree := by
  have hu : u = Finsupp.single 0 (u 0) := by
    ext i; rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [Finsupp.single_eq_of_ne hi]
      exact apply_eq_zero_of_lastVarIdx_lt (h ▸ Fin.pos_iff_ne_zero.mpr hi)
  have hdeg : u.degree = u 0 := by conv_lhs => rw [hu, Finsupp.degree_single]
  rwa [← hdeg] at hu

private lemma lastVarIdx_val_pos_iff {n : ℕ} {u : Fin (n + 1) →₀ ℕ} :
    0 < (lastVarIdx u).val ↔ u ≠ Finsupp.single 0 u.degree := by
  refine ⟨fun hpos heq ↦ ?_, fun hne ↦ by_contra fun hle ↦
    hne (eq_single_zero_of_lastVarIdx_eq_zero (Fin.ext (Nat.le_zero.mp (not_lt.mp hle))))⟩
  rw [heq] at hpos
  rcases Nat.eq_zero_or_pos u.degree with h0 | h0
  · simp [h0] at hpos
  · rw [lastVarIdx_single 0 h0] at hpos; simp at hpos

private lemma le_single_zero_toLex {n : ℕ} {u : Fin (n + 1) →₀ ℕ} :
    toLex u ≤ toLex (Finsupp.single (0 : Fin (n + 1)) u.degree) := by
  by_cases heq : u = Finsupp.single 0 u.degree
  · rw [heq, Finsupp.degree_single]
  · refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), ?_⟩)
    have hle : u 0 ≤ u.degree := by
      rw [degree_eq_sum_univ_li]; exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ 0)
    have hne : u 0 ≠ u.degree := fun h0 ↦ heq (by
      have hrest : ∑ i ∈ univ.erase 0, u i = 0 := by
        have hs := degree_eq_sum_univ_li u
        rw [← add_sum_erase univ (fun i ↦ u i) (mem_univ (0 : Fin (n + 1)))] at hs; omega
      ext i; rcases eq_or_ne i 0 with rfl | hi
      · simp [h0]
      · rw [Finsupp.single_eq_of_ne hi]
        exact (sum_eq_zero_iff.mp hrest) i (mem_erase.mpr ⟨hi, mem_univ i⟩))
    simp only [ofLex_toLex, Finsupp.single_eq_same]; exact lt_of_le_of_ne hle hne

private lemma toLex_lt_of_prefixSum_le {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hle : prefixSum u ≤ prefixSum v) (hne : u ≠ v) : toLex u < toLex v := by
  obtain ⟨i, hi_ne, hprev⟩ := exists_min_ne_li hne
  have hIic : Iic i = insert i (Iio i) := by ext j; simp [le_iff_eq_or_lt]
  have hnot : i ∉ Iio i := by simp
  have hsum_eq : ∑ j ∈ Iio i, u j = ∑ j ∈ Iio i, v j :=
    sum_congr rfl fun j hj ↦ hprev j (mem_Iio.mp hj)
  have hps := hle i
  rw [prefixSum_apply, prefixSum_apply, hIic, sum_insert hnot, sum_insert hnot, hsum_eq] at hps
  exact Finsupp.Lex.lt_iff.mpr ⟨i, fun j hj ↦ hprev j hj, by simp only [ofLex_toLex]; omega⟩

private lemma first_diff_lt_of_toLex_lt {n : ℕ} {u v : Fin (n + 1) →₀ ℕ} {m : Fin (n + 1)}
    (hm : lastVarIdx u ≤ m) (hdeg : v.degree = u.degree) (huv : toLex u < toLex v) :
    ∃ i < m, (∀ j < i, u j = v j) ∧ u i < v i := by
  obtain ⟨i, hi_eq, hi_lt⟩ := Finsupp.Lex.lt_iff.mp huv
  simp only [ofLex_toLex] at hi_eq hi_lt
  refine ⟨i, by_contra fun hmi ↦ ?_, hi_eq, hi_lt⟩
  have hmi' : m ≤ i := not_lt.mp hmi
  have hIic : Iic i = insert i (Iio i) := by ext j; simp [le_iff_eq_or_lt]
  have hnot : i ∉ Iio i := by simp
  have hsum_eq : ∑ j ∈ Iio i, u j = ∑ j ∈ Iio i, v j :=
    sum_congr rfl fun j hj ↦ hi_eq j (mem_Iio.mp hj)
  have hu_ps : prefixSum u i = u.degree :=
    prefixSum_eq_degree_of_lastVarIdx_le (le_trans hm hmi')
  have hv_ps : prefixSum v i ≤ v.degree := prefixSum_le_degree_li v i
  rw [prefixSum_apply, hIic, sum_insert hnot] at hu_ps hv_ps
  rw [hsum_eq] at hu_ps
  omega

/-! ### 1. Maximum-generator exponent (`maxgenExp`) -/

/-- Maximum-generator exponent of `B`, counting occurrences of each `lastVarIdx v`. -/
noncomputable def maxgenExp {n : ℕ} (B : Finset (Fin (n + 1) →₀ ℕ)) : Fin (n + 1) →₀ ℕ :=
  ∑ v ∈ B, Finsupp.single (lastVarIdx v) 1

/-- Definitional expansion of `PaperLib.MvPolynomial.maxgenExp`. -/
theorem maxgenExp_def {n : ℕ} (B : Finset (Fin (n + 1) →₀ ℕ)) :
    maxgenExp B = ∑ v ∈ B, Finsupp.single (lastVarIdx v) 1 := by rw [maxgenExp]

/-- The maximum-generator exponent of the empty finset is `0`. -/
@[simp] theorem maxgenExp_empty {n : ℕ} : maxgenExp (∅ : Finset (Fin (n + 1) →₀ ℕ)) = 0 := by
  simp [maxgenExp_def]

/-- The maximum-generator exponent of `{v}` is `Finsupp.single (lastVarIdx v) 1`. -/
@[simp] theorem maxgenExp_singleton {n : ℕ} (v : Fin (n + 1) →₀ ℕ) :
    maxgenExp ({v} : Finset (Fin (n + 1) →₀ ℕ)) = Finsupp.single (lastVarIdx v) 1 := by
  simp [maxgenExp_def]

/-- Coordinatewise evaluation of `maxgenExp B`: counts elements of `B` with `lastVarIdx v = j`. -/
@[simp] theorem maxgenExp_apply {n : ℕ} (B : Finset (Fin (n + 1) →₀ ℕ)) (j : Fin (n + 1)) :
    maxgenExp B j = #{v ∈ B | lastVarIdx v = j} := by
  classical rw [maxgenExp_def, card_filter]; simp [Finsupp.single_apply, eq_comm]

/-- The total degree of `maxgenExp B` equals `#B`. -/
theorem degree_maxgenExp {n : ℕ} (B : Finset (Fin (n + 1) →₀ ℕ)) :
    (maxgenExp B).degree = #B := by rw [maxgenExp_def, map_sum]; simp [Finsupp.degree_single]

/-- `maxgenExp` is additive over disjoint unions. -/
theorem maxgenExp_union_disjoint {n : ℕ} {B₁ B₂ : Finset (Fin (n + 1) →₀ ℕ)}
    (h : Disjoint B₁ B₂) : maxgenExp (B₁ ∪ B₂) = maxgenExp B₁ + maxgenExp B₂ := by
  rw [maxgenExp_def, sum_union h, maxgenExp_def, maxgenExp_def]

/-- Inserting `v ∉ B` adds `Finsupp.single (lastVarIdx v) 1` to `maxgenExp B`. -/
theorem maxgenExp_insert {n : ℕ} {v : Fin (n + 1) →₀ ℕ} {B : Finset (Fin (n + 1) →₀ ℕ)}
    (hv : v ∉ B) : maxgenExp (insert v B) = Finsupp.single (lastVarIdx v) 1 + maxgenExp B := by
  rw [maxgenExp_def, sum_insert hv, maxgenExp_def]

/-- Two finsets have equal `maxgenExp` iff their `lastVarIdx` fiber counts agree. -/
theorem maxgenExp_eq_iff {n : ℕ} {B₁ B₂ : Finset (Fin (n + 1) →₀ ℕ)} :
    maxgenExp B₁ = maxgenExp B₂ ↔
      ∀ j : Fin (n + 1), #{v ∈ B₁ | lastVarIdx v = j} = #{v ∈ B₂ | lastVarIdx v = j} := by
  simp only [Finsupp.ext_iff, maxgenExp_apply]

/-! ### 2. Lex upper segments, lex intervals, `lexPred`, and `lexCost` -/

/-- Upper lexicographic segment at `u`: degree-`u.degree` vectors `≥ u` in `toLex`. -/
noncomputable def lexUpperSeg {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  {v ∈ monomialExpFinset n u.degree | toLex u ≤ toLex v}

/-- Definitional expansion of `PaperLib.MvPolynomial.lexUpperSeg`. -/
theorem lexUpperSeg_def {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    lexUpperSeg u = {v ∈ monomialExpFinset n u.degree | toLex u ≤ toLex v} := by rw [lexUpperSeg]

/-- Membership characterization for `PaperLib.MvPolynomial.lexUpperSeg`. -/
@[simp] theorem mem_lexUpperSeg {n : ℕ} {u v : Fin (n + 1) →₀ ℕ} :
    v ∈ lexUpperSeg u ↔ v.degree = u.degree ∧ toLex u ≤ toLex v := by
  simp only [lexUpperSeg_def, mem_filter, mem_monomialExpFinset]

/-- `lexUpperSeg u` is a subset of `monomialExpFinset n u.degree`. -/
theorem lexUpperSeg_subset {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    lexUpperSeg u ⊆ monomialExpFinset n u.degree := filter_subset _ _

/-- `u` always belongs to `lexUpperSeg u`. -/
theorem self_mem_lexUpperSeg {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : u ∈ lexUpperSeg u :=
  mem_lexUpperSeg.mpr ⟨rfl, le_rfl⟩

/-- Every element of `borelExpFinset u` belongs to `lexUpperSeg u`. -/
theorem borelExpFinset_subset_lexUpperSeg {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    borelExpFinset u ⊆ lexUpperSeg u := fun v hv ↦ by
  obtain ⟨hdeg, hps⟩ := mem_borelExpFinset.mp hv
  exact mem_lexUpperSeg.mpr ⟨hdeg, (eq_or_ne u v).elim (fun h ↦ h ▸ le_rfl)
    fun h ↦ le_of_lt (toLex_lt_of_prefixSum_le hps h)⟩

/-- Expresses `lexUpperSeg u` as the complement of `lexSeg`. -/
theorem lexUpperSeg_eq_sdiff_lexSeg {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    lexUpperSeg u = monomialExpFinset n u.degree \
      lexSeg n u.degree (#(monomialExpFinset n u.degree) - #(lexUpperSeg u)) := by
  set M := monomialExpFinset n u.degree; set U := lexUpperSeg u; set c := #M - #U
  have hU_sub : U ⊆ M := lexUpperSeg_subset u
  have hc : c ≤ (n + u.degree).choose u.degree := by
    rw [← card_monomialExpFinset n u.degree]; exact Nat.sub_le _ _
  obtain ⟨hL_sub, hL_card, hL_down⟩ := lexSeg_props n u.degree c hc
  set L := lexSeg n u.degree c
  have hMU_card : #(M \ U) = c := card_sdiff_of_subset hU_sub
  have hMU_down : ∀ x ∈ M, ∀ y ∈ M \ U, toLex x ≤ toLex y → x ∈ M \ U := fun x hx y hy hxy ↦ by
    have hyU := (mem_sdiff.mp hy).2; rw [mem_lexUpperSeg] at hyU
    have hy_lt : toLex y < toLex u :=
      lt_of_not_ge fun h ↦ hyU ⟨mem_monomialExpFinset.mp (mem_sdiff.mp hy).1, h⟩
    exact mem_sdiff.mpr ⟨hx, fun hxU ↦ (lt_of_le_of_lt hxy hy_lt).not_ge
      (mem_lexUpperSeg.mp hxU).2⟩
  have hL_eq : L = M \ U := by
    by_cases hsub : L ⊆ M \ U
    · exact eq_of_subset_of_card_le hsub (by omega)
    · obtain ⟨a, haL, haMU⟩ := not_subset.mp hsub
      refine (eq_of_subset_of_card_le (fun b hbMU ↦ (le_total (toLex a) (toLex b)).elim
        (fun hab ↦ (haMU (hMU_down a (hL_sub haL) b hbMU hab)).elim)
        fun hba ↦ hL_down b (sdiff_subset hbMU) a haL hba) (by omega)).symm
  change U = M \ L; rw [hL_eq, Finset.sdiff_sdiff_eq_self hU_sub]

/-- Half-open lexicographic interval `[u, v)` of degree-`u.degree` exponents. -/
noncomputable def lexInterval {n : ℕ} (u v : Fin (n + 1) →₀ ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  {z ∈ monomialExpFinset n u.degree | toLex u ≤ toLex z ∧ toLex z < toLex v}

/-- Definitional expansion of `PaperLib.MvPolynomial.lexInterval`. -/
theorem lexInterval_def {n : ℕ} (u v : Fin (n + 1) →₀ ℕ) :
    lexInterval u v =
      {z ∈ monomialExpFinset n u.degree | toLex u ≤ toLex z ∧ toLex z < toLex v} := by
  rw [lexInterval]

/-- Membership characterization for `PaperLib.MvPolynomial.lexInterval`. -/
@[simp] theorem mem_lexInterval {n : ℕ} {u v z : Fin (n + 1) →₀ ℕ} :
    z ∈ lexInterval u v ↔ z.degree = u.degree ∧ toLex u ≤ toLex z ∧ toLex z < toLex v := by
  simp only [lexInterval_def, mem_filter, mem_monomialExpFinset]

/-- The empty interval `lexInterval u u = ∅`. -/
@[simp] theorem lexInterval_self {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : lexInterval u u = ∅ := by
  ext z; simp only [mem_lexInterval, notMem_empty, iff_false]
  rintro ⟨_, h1, h2⟩; exact (lt_of_le_of_lt h1 h2).false

/-- Adjacent lexicographic intervals concatenate when endpoints are ordered of equal degree. -/
theorem lexInterval_union {n : ℕ} {u v w : Fin (n + 1) →₀ ℕ}
    (huv_deg : u.degree = v.degree) (_hvw_deg : v.degree = w.degree)
    (huv : toLex u ≤ toLex v) (hvw : toLex v ≤ toLex w) :
    lexInterval u v ∪ lexInterval v w = lexInterval u w := by
  ext z; simp only [mem_union, mem_lexInterval, huv_deg]
  exact ⟨fun h ↦ h.elim (fun ⟨hd, h1, h2⟩ ↦ ⟨hd, h1, lt_of_lt_of_le h2 hvw⟩)
      fun ⟨hd, h1, h2⟩ ↦ ⟨hd, le_trans huv h1, h2⟩,
    fun ⟨hd, h1, h2⟩ ↦ (lt_or_ge (toLex z) (toLex v)).imp (fun hzv ↦ ⟨hd, h1, hzv⟩)
      fun hvz ↦ ⟨hd, hvz, h2⟩⟩

/-- Half-open intervals `lexInterval u v` and `lexInterval v w` are disjoint. -/
theorem disjoint_lexInterval {n : ℕ} (u v w : Fin (n + 1) →₀ ℕ) :
    Disjoint (lexInterval u v) (lexInterval v w) := disjoint_left.mpr fun _ h1 h2 ↦
  (mem_lexInterval.mp h1).2.2.not_ge (mem_lexInterval.mp h2).2.1

/-- For equal-degree `u ≤_lex v`, `lexInterval u v = lexUpperSeg u \ lexUpperSeg v`. -/
theorem lexInterval_eq_sdiff {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hdeg : v.degree = u.degree) (_huv : toLex u ≤ toLex v) :
    lexInterval u v = lexUpperSeg u \ lexUpperSeg v := by
  ext z; simp only [mem_lexInterval, mem_sdiff, mem_lexUpperSeg, hdeg]
  exact ⟨fun ⟨hd, h1, h2⟩ ↦ ⟨⟨hd, h1⟩, fun h ↦ h2.not_ge h.2⟩,
    fun ⟨⟨hd, h1⟩, hnot⟩ ↦ ⟨hd, h1, lt_of_not_ge fun h2 ↦ hnot ⟨hd, h2⟩⟩⟩

/-- `lexInterval u v` is contained in `lexUpperSeg u`. -/
theorem lexInterval_subset_lexUpperSeg {n : ℕ} (u v : Fin (n + 1) →₀ ℕ) :
    lexInterval u v ⊆ lexUpperSeg u := fun _ hz ↦
  let ⟨hd, h1, _⟩ := mem_lexInterval.mp hz; mem_lexUpperSeg.mpr ⟨hd, h1⟩

/-- Lexicographic predecessor step (immediate successor in `toLex`) fixing `single 0 d`. -/
noncomputable def lexPred {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  if _ : 0 < (lastVarIdx u).val then
    let m := lastVarIdx u
    let m' : Fin (n + 1) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
    u - Finsupp.single m (u m) + Finsupp.single m' 1 + Finsupp.single (Fin.last n) (u m - 1)
  else u

/-- Definitional expansion of `PaperLib.MvPolynomial.lexPred`. -/
theorem lexPred_def {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    lexPred u =
      if _ : 0 < (lastVarIdx u).val then
        let m := lastVarIdx u
        let m' : Fin (n + 1) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
        u - Finsupp.single m (u m) + Finsupp.single m' 1 +
          Finsupp.single (Fin.last n) (u m - 1)
      else u := by rw [lexPred]

/-- Expansion of `lexPred u` when `0 < (lastVarIdx u).val`. -/
theorem lexPred_eq {n : ℕ} {u : Fin (n + 1) →₀ ℕ} (hu : 0 < (lastVarIdx u).val) :
    lexPred u =
      let m := lastVarIdx u
      let m' : Fin (n + 1) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
      u - Finsupp.single m (u m) + Finsupp.single m' 1 +
        Finsupp.single (Fin.last n) (u m - 1) := by rw [lexPred_def]; exact dite_eq_left hu

/-- `Finsupp.single 0 d` is fixed by `lexPred`. -/
@[simp] theorem lexPred_single_zero {n : ℕ} (d : ℕ) :
    lexPred (Finsupp.single (0 : Fin (n + 1)) d) = Finsupp.single 0 d := by
  rw [lexPred_def]; exact dite_eq_right (by rw [lastVarIdx_val_pos_iff]; simp)

/-- `lexPred` preserves total degree. -/
theorem degree_lexPred {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : (lexPred u).degree = u.degree := by
  by_cases hu : 0 < (lastVarIdx u).val
  · have hne : u ≠ 0 := fun h0 ↦ by rw [h0, lastVarIdx_zero] at hu; simp at hu
    rw [lexPred_eq hu]; set m := lastVarIdx u
    have hum : 1 ≤ u m := apply_lastVarIdx_pos hne
    have hsub_deg : (u - Finsupp.single m (u m)).degree + u m = u.degree := by
      have h := congrArg Finsupp.degree
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (le_refl (u m))))
      rwa [map_add, Finsupp.degree_single] at h
    rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
  · rw [lexPred_def, dite_eq_right hu]

/-- When `u ≠ Finsupp.single 0 u.degree`, `toLex u < toLex (lexPred u)`. -/
theorem lt_lexPred {n : ℕ} {u : Fin (n + 1) →₀ ℕ} (hu : u ≠ Finsupp.single 0 u.degree) :
    toLex u < toLex (lexPred u) := by
  have hpos : 0 < (lastVarIdx u).val := lastVarIdx_val_pos_iff.mpr hu
  rw [lexPred_eq hpos, Finsupp.Lex.lt_iff]
  let m := lastVarIdx u
  let m' : Fin (n + 1) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
  have hm'_lt : m' < m := Fin.lt_def.mpr (by dsimp only [m']; exact Nat.sub_lt hpos Nat.one_pos)
  have hm'_lt_last : m' < Fin.last n := lt_of_lt_of_le hm'_lt (Fin.le_last m)
  refine ⟨m', fun j hj ↦ ?_, ?_⟩
  · have hjm : j ≠ m := (lt_trans hj hm'_lt).ne
    have hjm' : j ≠ m' := hj.ne
    have hjl : j ≠ Fin.last n := (lt_trans hj hm'_lt_last).ne
    dsimp only [m, m'] at hjm hjm'
    simp only [ofLex_toLex, add_apply, Finsupp.tsub_apply,
      Finsupp.single_eq_of_ne hjm, Finsupp.single_eq_of_ne hjm',
      Finsupp.single_eq_of_ne hjl, Nat.sub_zero, add_zero]
  · have hm'm : m' ≠ m := hm'_lt.ne
    have hm'l : m' ≠ Fin.last n := hm'_lt_last.ne
    have hm_eq : m = lastVarIdx u := rfl
    have hm'_eq : m' = ⟨(lastVarIdx u).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (lastVarIdx u).isLt⟩ := rfl
    simp only [ofLex_toLex]
    rw [add_apply, add_apply, Finsupp.tsub_apply,
      ← hm_eq, ← hm'_eq, Finsupp.single_eq_of_ne hm'm, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hm'l]
    omega

private lemma toLex_le_lexPred {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : toLex u ≤ toLex (lexPred u) := by
  by_cases hu : u = Finsupp.single 0 u.degree
  · rw [hu, lexPred_single_zero]
  · exact le_of_lt (lt_lexPred hu)

/-- `lexPred u` is the immediate successor of `u` in `toLex` among degree-`u.degree` vectors. -/
theorem lexPred_le_of_lt {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u < toLex v) : toLex (lexPred u) ≤ toLex v := by
  by_cases hpos : 0 < (lastVarIdx u).val
  · set m := lastVarIdx u
    let m' : Fin (n + 1) := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) m.isLt⟩
    let p := u - Finsupp.single m (u m) + Finsupp.single m' 1 +
      Finsupp.single (Fin.last n) (u m - 1)
    have hpeq : lexPred u = p := lexPred_eq hpos
    rw [hpeq]
    have hm'_lt : m' < m := Fin.lt_def.mpr (by dsimp only [m']; exact Nat.sub_lt hpos Nat.one_pos)
    have hm'_lt_last : m' < Fin.last n := lt_of_lt_of_le hm'_lt (Fin.le_last m)
    have hp_deg : p.degree = u.degree := hpeq ▸ degree_lexPred u
    have hp_lt : ∀ j < m', p j = u j := fun j hj ↦ by
      simp only [p, add_apply, Finsupp.tsub_apply,
        Finsupp.single_eq_of_ne (lt_trans hj hm'_lt).ne,
        Finsupp.single_eq_of_ne hj.ne,
        Finsupp.single_eq_of_ne (lt_trans hj hm'_lt_last).ne,
        Nat.sub_zero, add_zero]
    have hp_m' : p m' = u m' + 1 := by
      simp only [p, add_apply, Finsupp.tsub_apply,
        Finsupp.single_eq_of_ne hm'_lt.ne, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hm'_lt_last.ne, Nat.sub_zero, add_zero]
    have hp_mid : ∀ k, m' < k → k < Fin.last n → p k = 0 := fun k hk1 hk2 ↦ by
      have hmk : m ≤ k := Fin.le_def.mpr (by
        have h1 : m'.val < k.val := hk1; dsimp only [m'] at h1; omega)
      rcases eq_or_lt_of_le hmk with rfl | hmk_lt
      · simp only [p, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_self,
          Finsupp.single_eq_of_ne hk1.ne.symm, Finsupp.single_eq_of_ne hk2.ne, add_zero]
      · simp only [p, add_apply, Finsupp.tsub_apply,
          apply_eq_zero_of_lastVarIdx_lt hmk_lt, Finsupp.single_eq_of_ne hmk_lt.ne.symm,
          Finsupp.single_eq_of_ne hk1.ne.symm, Finsupp.single_eq_of_ne hk2.ne,
          Nat.sub_zero, add_zero]
    obtain ⟨i, him, hi_eq, hi_lt⟩ := first_diff_lt_of_toLex_lt le_rfl hdeg huv
    have him' : i ≤ m' := Fin.le_def.mpr (by
      have : i.val < m.val := him; dsimp only [m']; omega)
    rcases lt_or_eq_of_le him' with hilt | rfl
    · refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨i, fun j hj ↦ ?_, ?_⟩)
      · simp only [ofLex_toLex]; rw [hp_lt j (lt_trans hj hilt), hi_eq j hj]
      · simp only [ofLex_toLex]; rw [hp_lt i hilt]; exact hi_lt
    · by_cases hlt1 : u m' + 1 < v m'
      · refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨m', fun j hj ↦ ?_, ?_⟩)
        · simp only [ofLex_toLex]; rw [hp_lt j hj, hi_eq j hj]
        · simp only [ofLex_toLex]; rw [hp_m']; exact hlt1
      · have hvm' : v m' = u m' + 1 := by omega
        by_cases hpv : p = v
        · rw [hpv]
        · obtain ⟨k, hk_ne, hk_prev⟩ := exists_min_ne_li hpv
          have hm'_lt_k : m' < k := by
            by_contra hle; rw [not_lt] at hle
            rcases lt_or_eq_of_le hle with hklt | hkeq
            · exact hk_ne ((hp_lt k hklt).trans (hi_eq k hklt))
            · rw [hkeq] at hk_ne; exact hk_ne (hp_m'.trans hvm'.symm)
          have hk_lt_last : k < Fin.last n := lt_of_le_of_ne (Fin.le_last k) fun hkl ↦ by
            have hIic : Iic k = insert k (Iio k) := by ext j; simp [le_iff_eq_or_lt]
            have hnot : k ∉ Iio k := by simp
            have hsum_eq : ∑ j ∈ Iio k, p j = ∑ j ∈ Iio k, v j :=
              sum_congr rfl fun j hj ↦ hk_prev j (mem_Iio.mp hj)
            have hps_p : prefixSum p k = p.degree :=
              prefixSum_eq_degree_of_lastVarIdx_le (hkl ▸ Fin.le_last _)
            have hps_v : prefixSum v k = v.degree :=
              prefixSum_eq_degree_of_lastVarIdx_le (hkl ▸ Fin.le_last _)
            rw [prefixSum_apply, hIic, sum_insert hnot] at hps_p hps_v
            rw [hsum_eq] at hps_p
            omega
          refine le_of_lt (Finsupp.Lex.lt_iff.mpr ⟨k, fun j hj ↦ hk_prev j hj, ?_⟩)
          simp only [ofLex_toLex]; rw [hp_mid k hm'_lt_k hk_lt_last]
          exact Nat.pos_of_ne_zero (by simpa [hp_mid k hm'_lt_k hk_lt_last] using hk_ne.symm)
  · rw [lexPred_def, dite_eq_right hpos]; exact le_of_lt huv

/-- When `u ≠ Finsupp.single 0 u.degree`, `lexInterval u (lexPred u) = {u}`. -/
theorem lexInterval_lexPred {n : ℕ} {u : Fin (n + 1) →₀ ℕ} (hu : u ≠ Finsupp.single 0 u.degree) :
    lexInterval u (lexPred u) = {u} := by
  ext z; simp only [mem_lexInterval, mem_singleton]
  refine ⟨fun ⟨hdeg, h1, h2⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
  · exact (lt_of_le_of_lt (lexPred_le_of_lt hdeg
      (lt_of_le_of_ne h1 fun h ↦ hne (ofLex.injective h).symm)) h2).false
  · subst h; exact ⟨rfl, le_rfl, lt_lexPred hu⟩

/-- Iterating `lexPred` preserves total degree. -/
theorem degree_lexPred_iterate {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (k : ℕ) :
    (lexPred^[k] u).degree = u.degree := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', degree_lexPred, ih]

/-- Iterating `lexPred` produces an exponent `≥ u` in `toLex`. -/
theorem toLex_le_lexPred_iterate {n : ℕ} (u : Fin (n + 1) →₀ ℕ) (k : ℕ) :
    toLex u ≤ toLex (lexPred^[k] u) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact le_trans ih (toLex_le_lexPred _)

/-- For `k < #(lexUpperSeg u)`, `#(lexInterval u (lexPred^[k] u)) = k`. -/
theorem card_lexInterval_lexPred_iterate {n : ℕ} {u : Fin (n + 1) →₀ ℕ} {k : ℕ}
    (hk : k < #(lexUpperSeg u)) : #(lexInterval u (lexPred^[k] u)) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.lt_of_succ_lt hk)
    set w := lexPred^[k] u
    have hw_deg : w.degree = u.degree := degree_lexPred_iterate u k
    have hw_ne : w ≠ Finsupp.single 0 w.degree := fun heq ↦ by
      have hsub : lexUpperSeg u ⊆ insert w (lexInterval u w) := fun z hz ↦ by
        obtain ⟨hz_deg, hz_le⟩ := mem_lexUpperSeg.mp hz
        have hzw : toLex z ≤ toLex w := by rw [heq, hw_deg, ← hz_deg]; exact le_single_zero_toLex
        exact (eq_or_lt_of_le hzw).elim (fun h ↦ mem_insert.mpr (Or.inl (ofLex.injective h)))
          fun h ↦ mem_insert_of_mem (mem_lexInterval.mpr ⟨hz_deg, hz_le, h⟩)
      have := card_le_card hsub; have := card_insert_le w (lexInterval u w); omega
    have hsucc : lexInterval u (lexPred^[k + 1] u) =
        lexInterval u w ∪ lexInterval w (lexPred w) := by
      rw [Function.iterate_succ_apply']
      exact (lexInterval_union hw_deg.symm (degree_lexPred w).symm
        (toLex_le_lexPred_iterate u k) (toLex_le_lexPred w)).symm
    rw [hsucc, card_union_of_disjoint (disjoint_lexInterval u w (lexPred w)), ihk,
      lexInterval_lexPred hw_ne, card_singleton]

private lemma card_lexInterval_lt_of_lt {n : ℕ} {u a b : Fin (n + 1) →₀ ℕ}
    (ha : a.degree = u.degree) (hua : toLex u ≤ toLex a) (hab : toLex a < toLex b) :
    #(lexInterval u a) < #(lexInterval u b) := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · obtain ⟨hd, h1, h2⟩ := mem_lexInterval.mp hz
    exact mem_lexInterval.mpr ⟨hd, h1, lt_trans h2 hab⟩
  · have ha_mem : a ∈ lexInterval u b := mem_lexInterval.mpr ⟨ha, hua, hab⟩
    rw [← heq, mem_lexInterval] at ha_mem
    exact ha_mem.2.2.false

/-- Equal-degree `v` with `toLex u ≤ toLex v` equals `lexPred^[#(lexInterval u v)] u`. -/
theorem exists_iterate_lexPred_eq {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u ≤ toLex v) :
    v = lexPred^[#(lexInterval u v)] u := by
  set k := #(lexInterval u v)
  have hk_lt : k < #(lexUpperSeg u) := card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨lexInterval_subset_lexUpperSeg u v, fun heq ↦ by
      have hvU : v ∈ lexUpperSeg u := mem_lexUpperSeg.mpr ⟨hdeg, huv⟩
      rw [← heq, mem_lexInterval] at hvU; exact hvU.2.2.false⟩)
  let w := lexPred^[k] u
  have hw_card : #(lexInterval u w) = k := card_lexInterval_lexPred_iterate hk_lt
  rcases lt_trichotomy (toLex v) (toLex w) with hvw | heq | hwv
  · have hlt := card_lexInterval_lt_of_lt hdeg huv hvw
    rw [hw_card] at hlt; exact absurd hlt (lt_irrefl _)
  · exact ofLex.injective heq
  · have hlt := card_lexInterval_lt_of_lt (degree_lexPred_iterate u k)
      (toLex_le_lexPred_iterate u k) hwv
    change #(lexInterval u w) < k at hlt; rw [hw_card] at hlt; exact absurd hlt (lt_irrefl _)

/-- Lexicographic path cost `lexCost u v := maxgenExp (lexInterval u v)`. -/
noncomputable def lexCost {n : ℕ} (u v : Fin (n + 1) →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  maxgenExp (lexInterval u v)

/-- Definitional expansion of `PaperLib.MvPolynomial.lexCost`. -/
theorem lexCost_def {n : ℕ} (u v : Fin (n + 1) →₀ ℕ) :
    lexCost u v = maxgenExp (lexInterval u v) := by rw [lexCost]

/-- `lexCost u u = 0`. -/
@[simp] theorem lexCost_self {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : lexCost u u = 0 := by
  rw [lexCost_def, lexInterval_self, maxgenExp_empty]

/-- The total degree of `lexCost u v` equals `#(lexInterval u v)`. -/
theorem degree_lexCost {n : ℕ} (u v : Fin (n + 1) →₀ ℕ) :
    (lexCost u v).degree = #(lexInterval u v) := by rw [lexCost_def, degree_maxgenExp]

/-- Path cost is additive along ordered triples of equal degree. -/
theorem lexCost_add_of_le {n : ℕ} {u v w : Fin (n + 1) →₀ ℕ}
    (huv_deg : u.degree = v.degree) (hvw_deg : v.degree = w.degree)
    (huv : toLex u ≤ toLex v) (hvw : toLex v ≤ toLex w) :
    lexCost u w = lexCost u v + lexCost v w := by
  rw [lexCost_def, ← lexInterval_union huv_deg hvw_deg huv hvw,
    maxgenExp_union_disjoint (disjoint_lexInterval u v w), lexCost_def, lexCost_def]

/-- Single-step path cost `lexCost u (lexPred u) = Finsupp.single (lastVarIdx u) 1`. -/
theorem lexCost_lexPred {n : ℕ} {u : Fin (n + 1) →₀ ℕ} (hu : u ≠ Finsupp.single 0 u.degree) :
    lexCost u (lexPred u) = Finsupp.single (lastVarIdx u) 1 := by
  rw [lexCost_def, lexInterval_lexPred hu, maxgenExp_singleton]

/-- For equal-degree `u ≤_lex v`, `lexCost u v = 0` iff `u = v`. -/
theorem lexCost_eq_zero_iff {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (_hdeg : v.degree = u.degree) (huv : toLex u ≤ toLex v) : lexCost u v = 0 ↔ u = v := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ lexCost_self u⟩
  have hcard : #(lexInterval u v) = 0 := by rw [← degree_lexCost, h0, map_zero]
  have hlt : toLex u < toLex v := lt_of_le_of_ne huv fun h ↦ hne (ofLex.injective h)
  have hu : u ∈ lexInterval u v := mem_lexInterval.mpr ⟨rfl, le_rfl, hlt⟩
  rw [card_eq_zero.mp hcard] at hu; exact notMem_empty u hu

/-! ### 3. Gaps, cogaps, `\tilde{u}`, `mgMonomial`, `mcMonomial`, and Bonanzinga–Eliahou -/

/-- Gap set of `u`: degree-`u.degree` vectors in `lexUpperSeg u` outside `borelExpFinset u`. -/
noncomputable def gapsFinset {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  lexUpperSeg u \ borelExpFinset u

/-- Definitional expansion of `PaperLib.MvPolynomial.gapsFinset`. -/
theorem gapsFinset_def {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    gapsFinset u = lexUpperSeg u \ borelExpFinset u := by rw [gapsFinset]

/-- The target lexsegment generator `\tilde{u} = lexPred^[#(gapsFinset u)] u`. -/
noncomputable def tildeMonomial {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  lexPred^[#(gapsFinset u)] u

/-- Definitional expansion of `PaperLib.MvPolynomial.tildeMonomial`. -/
theorem tildeMonomial_def {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    tildeMonomial u = lexPred^[#(gapsFinset u)] u := by rw [tildeMonomial]

/-- The cogap set of `u`: the lexicographic interval `[u, tildeMonomial u)`. -/
noncomputable def cogapsFinset {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  lexInterval u (tildeMonomial u)

/-- Definitional expansion of `PaperLib.MvPolynomial.cogapsFinset`. -/
theorem cogapsFinset_def {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    cogapsFinset u = lexInterval u (tildeMonomial u) := by rw [cogapsFinset]

/-- The maximum-generator gap monomial `mg(u) := maxgenExp (gapsFinset u)`. -/
noncomputable def mgMonomial {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  maxgenExp (gapsFinset u)

/-- Definitional expansion of `PaperLib.MvPolynomial.mgMonomial`. -/
theorem mgMonomial_def {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    mgMonomial u = maxgenExp (gapsFinset u) := by rw [mgMonomial]

/-- The maximum-generator cogap (cost) monomial `mc(u) := lexCost u (tildeMonomial u)`. -/
noncomputable def mcMonomial {n : ℕ} (u : Fin (n + 1) →₀ ℕ) : Fin (n + 1) →₀ ℕ :=
  lexCost u (tildeMonomial u)

/-- Definitional expansion of `PaperLib.MvPolynomial.mcMonomial`. -/
theorem mcMonomial_def {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    mcMonomial u = lexCost u (tildeMonomial u) := by rw [mcMonomial]

/-- `gapsFinset u` is a subset of `lexUpperSeg u`. -/
theorem gapsFinset_subset_lexUpperSeg {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    gapsFinset u ⊆ lexUpperSeg u := by rw [gapsFinset_def]; exact sdiff_subset

/-- `tildeMonomial u` has the same total degree as `u`. -/
theorem degree_tildeMonomial {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    (tildeMonomial u).degree = u.degree := by
  rw [tildeMonomial_def]; exact degree_lexPred_iterate u #(gapsFinset u)

/-- `toLex u ≤ toLex (tildeMonomial u)`. -/
theorem toLex_le_tildeMonomial {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    toLex u ≤ toLex (tildeMonomial u) := by
  rw [tildeMonomial_def]; exact toLex_le_lexPred_iterate u #(gapsFinset u)

private lemma card_gapsFinset_lt {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    #(gapsFinset u) < #(lexUpperSeg u) := by
  have hsub := borelExpFinset_subset_lexUpperSeg u
  have hpos : 0 < #(borelExpFinset u) := card_pos.mpr ⟨u, self_mem_borelExpFinset u⟩
  rw [gapsFinset_def, card_sdiff_of_subset hsub]
  have hle := card_le_card hsub; omega

/-- `lexUpperSeg (tildeMonomial u)` has the same cardinality as `borelExpFinset u`. -/
theorem card_lexUpperSeg_tildeMonomial {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    #(lexUpperSeg (tildeMonomial u)) = #(borelExpFinset u) := by
  have hsub_b := borelExpFinset_subset_lexUpperSeg u
  have hsub_t : lexUpperSeg (tildeMonomial u) ⊆ lexUpperSeg u := fun z hz ↦ by
    obtain ⟨hdeg, hle⟩ := mem_lexUpperSeg.mp hz
    exact mem_lexUpperSeg.mpr ⟨hdeg.trans (degree_tildeMonomial u),
      le_trans (toLex_le_tildeMonomial u) hle⟩
  have hcard_i : #(lexInterval u (tildeMonomial u)) = #(gapsFinset u) := by
    rw [tildeMonomial_def]; exact card_lexInterval_lexPred_iterate (card_gapsFinset_lt u)
  rw [lexInterval_eq_sdiff (degree_tildeMonomial u) (toLex_le_tildeMonomial u),
    card_sdiff_of_subset hsub_t, gapsFinset_def, card_sdiff_of_subset hsub_b] at hcard_i
  have hle1 := card_le_card hsub_t; have hle2 := card_le_card hsub_b; omega

/-- `lexUpperSeg (tildeMonomial u)` is the upper lex segment of size `#(borelExpFinset u)`. -/
theorem lexUpperSeg_tildeMonomial_eq {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    lexUpperSeg (tildeMonomial u) = monomialExpFinset n u.degree \
      lexSeg n u.degree (#(monomialExpFinset n u.degree) - #(borelExpFinset u)) := by
  rw [lexUpperSeg_eq_sdiff_lexSeg (tildeMonomial u), degree_tildeMonomial,
    card_lexUpperSeg_tildeMonomial]

/-- `cogapsFinset u` equals `lexUpperSeg u \ lexUpperSeg (tildeMonomial u)`. -/
theorem cogapsFinset_eq_sdiff {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    cogapsFinset u = lexUpperSeg u \ lexUpperSeg (tildeMonomial u) := by
  rw [cogapsFinset_def]
  exact lexInterval_eq_sdiff (degree_tildeMonomial u) (toLex_le_tildeMonomial u)

/-- Any degree-`u.degree` `v ≥_lex u` with `#(lexInterval u v) = #(gapsFinset u)` equals
`tildeMonomial u`. -/
theorem eq_tildeMonomial_of_card_lexInterval {n : ℕ} {u v : Fin (n + 1) →₀ ℕ}
    (hdeg : v.degree = u.degree) (huv : toLex u ≤ toLex v)
    (hcard : #(lexInterval u v) = #(gapsFinset u)) : v = tildeMonomial u := by
  rw [exists_iterate_lexPred_eq hdeg huv, hcard, tildeMonomial_def]

/-- `mcMonomial u` equals `maxgenExp (cogapsFinset u)`. -/
theorem mcMonomial_eq_maxgenExp_cogapsFinset {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    mcMonomial u = maxgenExp (cogapsFinset u) := by
  rw [mcMonomial_def, lexCost_def, cogapsFinset_def]

/-- The total degree of `mgMonomial u` is `#(gapsFinset u)`. -/
theorem degree_mgMonomial {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    (mgMonomial u).degree = #(gapsFinset u) := by rw [mgMonomial_def, degree_maxgenExp]

/-- The total degree of `mcMonomial u` is `#(gapsFinset u)`. -/
theorem degree_mcMonomial {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    (mcMonomial u).degree = #(gapsFinset u) := by
  rw [mcMonomial_def, degree_lexCost, tildeMonomial_def]
  exact card_lexInterval_lexPred_iterate (card_gapsFinset_lt u)

private lemma mem_gapsFinset_iff {n : ℕ} {u v : Fin (n + 1) →₀ ℕ} :
    v ∈ gapsFinset u ↔
      v.degree = u.degree ∧ toLex u ≤ toLex v ∧ ¬ prefixSum u ≤ prefixSum v := by
  simp only [gapsFinset_def, mem_sdiff, mem_lexUpperSeg, mem_borelExpFinset]; tauto

private lemma lastVarIdx_add_single_of_le {n : ℕ} {v : Fin (n + 1) →₀ ℕ} {k : Fin (n + 1)}
    (hv : lastVarIdx v ≤ k) : lastVarIdx (v + Finsupp.single k 1) = k := by
  refine le_antisymm ?_ (le_lastVarIdx_of_apply_pos (by simp))
  by_contra hlt; rw [not_le] at hlt
  have hne : v + Finsupp.single k 1 ≠ 0 := fun h0 ↦ by
    have hk := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f k) h0; simp at hk
  have hpos := apply_lastVarIdx_pos hne
  have hv0 := apply_eq_zero_of_lastVarIdx_lt (lt_of_le_of_lt hv hlt)
  rw [add_apply, hv0, Finsupp.single_eq_of_ne hlt.ne.symm] at hpos
  exact Nat.lt_irrefl 0 hpos

private lemma lastVarIdx_tsub_single_le {n : ℕ} {z : Fin (n + 1) →₀ ℕ} {j : Fin (n + 1)}
    (hz : lastVarIdx z = j) : lastVarIdx (z - Finsupp.single j 1) ≤ j := by
  by_contra hlt; rw [not_le] at hlt
  have hne' : z - Finsupp.single j 1 ≠ 0 := fun h0 ↦ by simp [h0] at hlt
  have hpos' := apply_lastVarIdx_pos hne'
  have hz0 : z (lastVarIdx (z - Finsupp.single j 1)) = 0 :=
    apply_eq_zero_of_lastVarIdx_lt (hz ▸ hlt)
  rw [Finsupp.tsub_apply, hz0, Nat.zero_sub] at hpos'; exact Nat.lt_irrefl 0 hpos'

private lemma tsub_single_add_single_of_lastVarIdx {n : ℕ} {z : Fin (n + 1) →₀ ℕ}
    {j : Fin (n + 1)} (hz0 : z ≠ 0) (hz : lastVarIdx z = j) :
    (z - Finsupp.single j 1) + Finsupp.single j 1 = z := by
  have hzj : 1 ≤ z j := hz ▸ apply_lastVarIdx_pos hz0
  ext i; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with hi <;> [subst hi; skip] <;> omega

private lemma lastVarIdx_le_of_mem_borel {n : ℕ} {u v' : Fin (n + 1) →₀ ℕ}
    {m : Fin (n + 1)} (hm : lastVarIdx u ≤ m) (hv' : v' ∈ borelExpFinset u) :
    lastVarIdx v' ≤ m := by
  obtain ⟨hdeg, hps⟩ := mem_borelExpFinset.mp hv'
  have h1 := hps m; rw [prefixSum_eq_degree_of_lastVarIdx_le hm, ← hdeg] at h1
  exact lastVarIdx_le_of_degree_le_prefixSum h1

private lemma add_single_toLex_of_lt {n : ℕ} {u v' : Fin (n + 1) →₀ ℕ} {m k : Fin (n + 1)}
    (hm : lastVarIdx u ≤ m) (hdeg : v'.degree = u.degree) (huv : toLex u < toLex v') :
    toLex (u + Finsupp.single m 1) < toLex (v' + Finsupp.single k 1) := by
  obtain ⟨i, him, hi_eq, hi_lt⟩ := first_diff_lt_of_toLex_lt hm hdeg huv
  rw [Finsupp.Lex.lt_iff]
  rcases le_or_gt i k with hik | hki
  · refine ⟨i, fun j hj ↦ ?_, ?_⟩
    · simp only [ofLex_toLex, add_apply,
        Finsupp.single_eq_of_ne (lt_trans hj him).ne,
        Finsupp.single_eq_of_ne (lt_of_lt_of_le hj hik).ne, hi_eq j hj, add_zero]
    · simp only [ofLex_toLex, add_apply, Finsupp.single_eq_of_ne him.ne, add_zero]; omega
  · refine ⟨k, fun j hj ↦ ?_, ?_⟩
    · simp only [ofLex_toLex, add_apply,
        Finsupp.single_eq_of_ne (lt_trans (lt_trans hj hki) him).ne,
        Finsupp.single_eq_of_ne hj.ne, hi_eq j (lt_trans hj hki), add_zero]
    · simp only [ofLex_toLex, add_apply,
        Finsupp.single_eq_of_ne (lt_trans hki him).ne, Finsupp.single_eq_same,
        hi_eq k hki, add_zero]; omega

private lemma add_single_toLex_lt_of_gt {n : ℕ} {u v' : Fin (n + 1) →₀ ℕ} {m k : Fin (n + 1)}
    (hm : lastVarIdx u ≤ m) (hdeg : v'.degree = u.degree) (hk : lastVarIdx v' ≤ k)
    (hvu : toLex v' < toLex u) :
    toLex (v' + Finsupp.single k 1) < toLex (u + Finsupp.single m 1) := by
  obtain ⟨i, hik, hi_eq, hi_lt⟩ := first_diff_lt_of_toLex_lt hk hdeg.symm hvu
  have him : i ≤ m := le_trans (le_lastVarIdx_of_apply_pos (Nat.zero_lt_of_lt hi_lt)) hm
  refine Finsupp.Lex.lt_iff.mpr ⟨i, fun j hj ↦ ?_, ?_⟩
  · simp only [ofLex_toLex, add_apply, Finsupp.single_eq_of_ne (lt_trans hj hik).ne,
      Finsupp.single_eq_of_ne (lt_of_lt_of_le hj him).ne, hi_eq j hj, add_zero]
  · simp only [ofLex_toLex, add_apply, Finsupp.single_eq_of_ne hik.ne, add_zero]; omega

private lemma add_single_mem_gapsFinset_iff {n : ℕ} {u v' : Fin (n + 1) →₀ ℕ}
    {m k : Fin (n + 1)} (hm : lastVarIdx u ≤ m) (hdeg : v'.degree = u.degree)
    (hk : lastVarIdx v' ≤ k) :
    v' + Finsupp.single k 1 ∈ gapsFinset (u + Finsupp.single m 1) ↔
      v' ∈ gapsFinset u ∨ (v' ∈ borelExpFinset u \ {u} ∧ m < k) := by
  have hdeg_add : (v' + Finsupp.single k 1).degree = (u + Finsupp.single m 1).degree := by
    simp [hdeg]
  constructor
  · intro hmem
    obtain ⟨_, hlex, hnot⟩ := mem_gapsFinset_iff.mp hmem
    by_cases hv'_eq : v' = u
    · subst hv'_eq; exfalso
      rcases le_or_gt k m with hkm | hmk
      · refine hnot fun j ↦ ?_
        simp only [prefixSum_add, add_apply, prefixSum_single]
        split_ifs with h1 h2 <;>
          [exact le_rfl; exact absurd (le_trans hkm h1) h2; omega; exact le_rfl]
      · refine hlex.not_gt (Finsupp.Lex.lt_iff.mpr ⟨m, fun j hj ↦ ?_, ?_⟩)
        · simp only [ofLex_toLex, add_apply,
            Finsupp.single_eq_of_ne (lt_trans hj hmk).ne, Finsupp.single_eq_of_ne hj.ne]
        · simp only [ofLex_toLex, add_apply, Finsupp.single_eq_of_ne hmk.ne,
            Finsupp.single_eq_same]; omega
    · have huv_lt : toLex u < toLex v' := by
        by_contra hle; rw [not_lt] at hle
        exact hlex.not_gt (add_single_toLex_lt_of_gt hm hdeg hk
          (lt_of_le_of_ne hle fun h ↦ hv'_eq (ofLex.injective h)))
      by_cases hps : prefixSum u ≤ prefixSum v'
      · right
        refine ⟨mem_sdiff.mpr ⟨mem_borelExpFinset.mpr ⟨hdeg, hps⟩, by simp [hv'_eq]⟩,
          by_contra fun hkm ↦ hnot fun j ↦ ?_⟩
        rw [not_lt] at hkm; simp only [prefixSum_add, add_apply, prefixSum_single]
        have hj := hps j
        split_ifs with h1 h2 <;> [omega; exact absurd (le_trans hkm h1) h2; omega; omega]
      · exact Or.inl (mem_gapsFinset_iff.mpr ⟨hdeg, le_of_lt huv_lt, hps⟩)
  · rintro (hv'g | ⟨hv'B, hmk⟩)
    · obtain ⟨_, h1, h2⟩ := mem_gapsFinset_iff.mp hv'g
      have huv' : toLex u < toLex v' :=
        lt_of_le_of_ne h1 fun heq ↦ h2 (by rw [ofLex.injective heq])
      refine mem_gapsFinset_iff.mpr ⟨hdeg_add, le_of_lt (add_single_toLex_of_lt hm hdeg huv'),
        fun hle ↦ h2 fun j ↦ ?_⟩
      by_cases hjk : k ≤ j
      · rw [prefixSum_eq_degree_of_lastVarIdx_le (le_trans hk hjk), hdeg]
        exact prefixSum_le_degree_li u j
      · have hj := hle j
        simp only [prefixSum_add, add_apply, prefixSum_single, hjk, ↓reduceIte,
          add_zero] at hj; omega
    · obtain ⟨hv'B, hv'_ne⟩ := mem_sdiff.mp hv'B
      have hv'u : v' ≠ u := by simpa using hv'_ne
      obtain ⟨_, hps⟩ := mem_borelExpFinset.mp hv'B
      refine mem_gapsFinset_iff.mpr ⟨hdeg_add,
        le_of_lt (add_single_toLex_of_lt hm hdeg (toLex_lt_of_prefixSum_le hps hv'u.symm)),
        fun hle ↦ ?_⟩
      have hjm := hle m
      have hvm : prefixSum v' m = u.degree := by
        rw [← hdeg]
        exact prefixSum_eq_degree_of_lastVarIdx_le (lastVarIdx_le_of_mem_borel hm hv'B)
      simp only [prefixSum_add, add_apply, prefixSum_single, le_rfl, ↓reduceIte,
        not_le.mpr hmk, add_zero, prefixSum_eq_degree_of_lastVarIdx_le hm, hvm] at hjm; omega

/-- **Bonanzinga–Eliahou recursion** for `mgMonomial (u + Finsupp.single m 1)` when
`lastVarIdx u ≤ m`. -/
theorem mgMonomial_add_single_of_lastVarIdx_le {n : ℕ} (u : Fin (n + 1) →₀ ℕ)
    {m : Fin (n + 1)} (hm : lastVarIdx u ≤ m) :
    mgMonomial (u + Finsupp.single m 1) =
      prefixSum (mgMonomial u) +
        (#(borelExpFinset u) - 1) • ∑ j ∈ Finset.Ioi m, Finsupp.single j 1 := by
  classical
  ext j; rw [mgMonomial_def, maxgenExp_apply, add_apply, prefixSum_apply]
  have hsum_mg : ∑ i ∈ Iic j, mgMonomial u i = #{v' ∈ gapsFinset u | lastVarIdx v' ≤ j} := by
    simp_rw [mgMonomial_def, maxgenExp_apply, card_filter]; rw [sum_comm]
    exact sum_congr rfl fun v' _ ↦ by rw [Finset.sum_ite_eq]; split_ifs <;> simp_all
  have hsmul : ((#(borelExpFinset u) - 1) • ∑ i ∈ Ioi m, Finsupp.single i 1) j =
      if m < j then #(borelExpFinset u) - 1 else 0 := by
    rw [smul_apply, smul_eq_mul]
    have hsum1 : (∑ i ∈ Ioi m, Finsupp.single i (1 : ℕ)) j = if m < j then 1 else 0 := by
      simp [Finsupp.single_apply, Finset.mem_Ioi]
    rw [hsum1]; split_ifs <;> simp
  rw [hsum_mg, hsmul]
  let T1 := {v' ∈ gapsFinset u | lastVarIdx v' ≤ j}
  let T2 := if m < j then borelExpFinset u \ {u} else ∅
  have hdisj : Disjoint T1 T2 := disjoint_left.mpr fun v' hv1 hv2 ↦ by
    have hv1' := (mem_filter.mp hv1).1
    dsimp only [T2] at hv2; split_ifs at hv2 with hmj
    · exact (mem_sdiff.mp hv1').2 (mem_sdiff.mp hv2).1
    · exact notMem_empty v' hv2
  have hT_card : #(T1 ∪ T2) = #T1 + if m < j then #(borelExpFinset u) - 1 else 0 := by
    rw [card_union_of_disjoint hdisj]; congr 1
    dsimp only [T2]; split_ifs with hmj
    · rw [card_sdiff_of_subset (singleton_subset_iff.mpr (self_mem_borelExpFinset u)),
        card_singleton]
    · rfl
  rw [← hT_card]
  refine card_bij (fun z _ ↦ z - Finsupp.single j 1) (fun z hz ↦ ?_)
    (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_) (fun v' hv' ↦ ?_)
  · obtain ⟨hzgap, hzj⟩ := mem_filter.mp hz
    have hz_deg : z.degree = u.degree + 1 := by simpa using (mem_gapsFinset_iff.mp hzgap).1
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_deg
    have hadd := tsub_single_add_single_of_lastVarIdx hz0 hzj
    have hdeg' : (z - Finsupp.single j 1).degree = u.degree := by
      have h := congrArg Finsupp.degree hadd
      rw [map_add, Finsupp.degree_single, hz_deg] at h; omega
    have hlv := lastVarIdx_tsub_single_le hzj
    rw [← hadd, add_single_mem_gapsFinset_iff hm hdeg' hlv] at hzgap
    rcases hzgap with hg | ⟨hb, hmj⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hg, hlv⟩)
    · exact mem_union_right _ (by simp [T2, hmj, hb])
  · obtain ⟨hg1, hj1⟩ := mem_filter.mp hz₁; obtain ⟨hg2, hj2⟩ := mem_filter.mp hz₂
    have hne1 : z₁ ≠ 0 := fun h0 ↦ by have h := (mem_gapsFinset_iff.mp hg1).1; simp [h0] at h
    have hne2 : z₂ ≠ 0 := fun h0 ↦ by have h := (mem_gapsFinset_iff.mp hg2).1; simp [h0] at h
    rw [← tsub_single_add_single_of_lastVarIdx hne1 hj1,
      ← tsub_single_add_single_of_lastVarIdx hne2 hj2, heq]
  · have hstep : v' + Finsupp.single j 1 ∈ gapsFinset (u + Finsupp.single m 1) ∧
        lastVarIdx (v' + Finsupp.single j 1) = j := by
      rcases mem_union.mp hv' with hv1 | hv2
      · obtain ⟨hvg, hvj⟩ := mem_filter.mp hv1
        exact ⟨(add_single_mem_gapsFinset_iff hm (mem_gapsFinset_iff.mp hvg).1 hvj).mpr
          (Or.inl hvg), lastVarIdx_add_single_of_le hvj⟩
      · by_cases hmj : m < j
        · simp only [T2, ite_eq_left hmj] at hv2
          have hvB := (mem_sdiff.mp hv2).1
          have hvj := le_trans (lastVarIdx_le_of_mem_borel hm hvB) hmj.le
          exact ⟨(add_single_mem_gapsFinset_iff hm (mem_borelExpFinset.mp hvB).1 hvj).mpr
            (Or.inr ⟨hv2, hmj⟩), lastVarIdx_add_single_of_le hvj⟩
        · simp [T2, hmj] at hv2
    refine ⟨v' + Finsupp.single j 1, mem_filter.mpr hstep, ?_⟩
    ext i; simp

/-- Appending the last variable `Fin.last n` applies `prefixSum` to `mgMonomial u`. -/
theorem mgMonomial_add_single_last {n : ℕ} (u : Fin (n + 1) →₀ ℕ) :
    mgMonomial (u + Finsupp.single (Fin.last n) 1) = prefixSum (mgMonomial u) := by
  rw [mgMonomial_add_single_of_lastVarIdx_le u (Fin.le_last _)]
  have hIoi : Finset.Ioi (Fin.last n) = ∅ := by ext i; simp [Fin.le_last i]
  simp [hIoi]

private lemma prefixSum_smul_li {N : ℕ} (c : ℕ) (α : Fin N →₀ ℕ) :
    prefixSum (c • α) = c • prefixSum α := by
  induction c with
  | zero => simp
  | succ c ih => rw [succ_nsmul, prefixSum_add, ih, succ_nsmul]

private lemma prefixSum_sum_li {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → Fin N →₀ ℕ) :
    prefixSum (∑ i ∈ s, f i) = ∑ i ∈ s, prefixSum (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prefixSum_add, ih, sum_insert ha]

private lemma sum_range_choose_add (t s : ℕ) :
    ∑ r ∈ Finset.range s, (t + r).choose t = (t + s).choose (t + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih, ← add_assoc, Nat.choose_succ_succ', add_comm (Nat.choose _ t)]

private lemma prefixSum_choose_Ioi {n t : ℕ} (a : Fin (n + 1)) :
    prefixSum (∑ j ∈ Finset.Ioi a, Finsupp.single j ((t + (j.val - a.val) - 1).choose t)) =
      ∑ j ∈ Finset.Ioi a, Finsupp.single j (((t + 1) + (j.val - a.val) - 1).choose (t + 1)) := by
  classical
  ext l; rw [prefixSum_apply]
  have hlhs : ∑ i ∈ Iic l, (∑ j ∈ Finset.Ioi a,
        Finsupp.single j ((t + (j.val - a.val) - 1).choose t)) i =
      ∑ j ∈ (Finset.Ioi a).filter (· ≤ l), (t + (j.val - a.val) - 1).choose t := by
    simp only [FunLike.coe_sum, Finset.sum_apply]; rw [sum_comm, sum_filter]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', mem_Iic]
  have hrhs : (∑ j ∈ Finset.Ioi a,
        Finsupp.single j (((t + 1) + (j.val - a.val) - 1).choose (t + 1))) l =
      if a < l then ((t + 1) + (l.val - a.val) - 1).choose (t + 1) else 0 := by
    simp only [FunLike.coe_sum, Finset.sum_apply]
    split_ifs with hlt
    · rw [sum_eq_single l (fun j _ hjl ↦ Finsupp.single_eq_of_ne hjl.symm)
        fun h ↦ False.elim (h (mem_Ioi.mpr hlt))]; simp
    · exact sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne fun hjl ↦ hlt (hjl ▸ mem_Ioi.mp hj)
  rw [hlhs, hrhs]; split_ifs with hal
  · have hbij : ∑ j ∈ (Finset.Ioi a).filter (· ≤ l), (t + (j.val - a.val) - 1).choose t =
        ∑ r ∈ Finset.range (l.val - a.val), (t + r).choose t := by
      refine sum_bij (fun j _ ↦ j.val - a.val - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        (fun r hr ↦ ?_) (fun j hj ↦ ?_)
      · have h1 : a.val < j.val := Fin.lt_def.mp (mem_Ioi.mp (mem_filter.mp hj).1)
        have h2 : j.val ≤ l.val := (mem_filter.mp hj).2; rw [mem_range]; omega
      · have h1 : a.val < j₁.val := Fin.lt_def.mp (mem_Ioi.mp (mem_filter.mp hj₁).1)
        have h2 : a.val < j₂.val := Fin.lt_def.mp (mem_Ioi.mp (mem_filter.mp hj₂).1)
        exact Fin.ext (by omega)
      · rw [mem_range] at hr; have := l.isLt
        refine ⟨⟨a.val + 1 + r, by omega⟩, mem_filter.mpr
          ⟨mem_Ioi.mpr (Fin.lt_def.mpr (by simp; omega)), Fin.le_def.mpr (by simp; omega)⟩,
          by simp; omega⟩
      · have h1 : a.val < j.val := Fin.lt_def.mp (mem_Ioi.mp (mem_filter.mp hj).1)
        congr 1; omega
    rw [hbij, sum_range_choose_add, show (t + 1) + (l.val - a.val) - 1 = t + (l.val - a.val)
      by omega]
  · exact sum_eq_zero fun j hj ↦
      False.elim (hal (lt_of_lt_of_le (mem_Ioi.mp (mem_filter.mp hj).1) (mem_filter.mp hj).2))

private lemma gapsFinset_zero_li {n : ℕ} : gapsFinset (0 : Fin (n + 1) →₀ ℕ) = ∅ := by
  ext v; simp only [mem_gapsFinset_iff, map_zero, notMem_empty, iff_false]
  rintro ⟨hdeg, _, hnot⟩; rw [(Finsupp.degree_eq_zero_iff v).mp hdeg] at hnot; exact hnot le_rfl

/-- **Closed-form Bonanzinga–Eliahou gap formula** for `u = ∑ i, Finsupp.single (idx i) 1` with
`idx` weakly increasing. -/
theorem mgMonomial_eq_prod {n d : ℕ} {u : Fin (n + 1) →₀ ℕ}
    (idx : Fin d → Fin (n + 1)) (hidx : Monotone idx)
    (hu : u = ∑ i : Fin d, Finsupp.single (idx i) 1) :
    mgMonomial u =
      ∑ k : Fin (d - 1),
        (#(borelExpFinset
            (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) •
          ∑ j ∈ Finset.Ioi (idx ⟨k.val + 1, by omega⟩),
            Finsupp.single j
              (((d - (k.val + 1)) + (j.val - (idx ⟨k.val + 1, by omega⟩).val) - 2).choose
                (d - (k.val + 1) - 1)) := by
  subst hu
  induction d with
  | zero => simp [mgMonomial_def, gapsFinset_zero_li]
  | succ d ih =>
    rcases d with _ | d'
    · have hborel0 : borelExpFinset (0 : Fin (n + 1) →₀ ℕ) = {0} := by
        ext v; simp only [mem_borelExpFinset, map_zero, mem_singleton]
        exact ⟨fun ⟨hd, _⟩ ↦ (Finsupp.degree_eq_zero_iff v).mp hd, fun h ↦ by subst h; simp⟩
      have hmg : mgMonomial (0 + Finsupp.single (idx 0) 1) = 0 := by
        rw [mgMonomial_add_single_of_lastVarIdx_le 0 (by simp [lastVarIdx_zero])]
        simp [mgMonomial_def, gapsFinset_zero_li, hborel0]
      simpa using hmg
    · let idx' : Fin (d' + 1) → Fin (n + 1) := fun i ↦ idx i.castSucc
      have hidx' : Monotone idx' := fun i j hij ↦ hidx (Fin.castSucc_le_castSucc_iff.mpr hij)
      let u' : Fin (n + 1) →₀ ℕ := ∑ i : Fin (d' + 1), Finsupp.single (idx' i) 1
      let m : Fin (n + 1) := idx (Fin.last (d' + 1))
      have hsplit : (∑ i : Fin (d' + 2), Finsupp.single (idx i) 1) = u' + Finsupp.single m 1 :=
        Fin.sum_univ_castSucc (fun i ↦ Finsupp.single (idx i) 1)
      have hm_le : lastVarIdx u' ≤ m := by
        by_contra hlt; rw [not_le] at hlt
        have hne : u' ≠ 0 := fun h0 ↦ by rw [h0, lastVarIdx_zero] at hlt; simp at hlt
        have hpos := apply_lastVarIdx_pos hne
        have hzero : u' (lastVarIdx u') = 0 := by
          simp only [u', FunLike.coe_sum, Finset.sum_apply]
          exact sum_eq_zero fun i _ ↦
            Finsupp.single_eq_of_ne (lt_of_le_of_lt (hidx (Fin.le_last i.castSucc)) hlt).ne.symm
        omega
      rw [hsplit, mgMonomial_add_single_of_lastVarIdx_le u' hm_le, ih idx' hidx', prefixSum_sum_li]
      have hrhs_split :
          (∑ k : Fin (d' + 1 + 1 - 1),
            (#(borelExpFinset
                (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) •
              ∑ j ∈ Finset.Ioi (idx ⟨k.val + 1, by omega⟩),
                Finsupp.single j
                  (((d' + 1 + 1 - (k.val + 1)) +
                    (j.val - (idx ⟨k.val + 1, by omega⟩).val) - 2).choose
                    (d' + 1 + 1 - (k.val + 1) - 1))) =
          (∑ k : Fin d',
            (#(borelExpFinset
                (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) •
              ∑ j ∈ Finset.Ioi (idx ⟨k.val + 1, by omega⟩),
                Finsupp.single j
                  (((d' + 2 - (k.val + 1)) +
                    (j.val - (idx ⟨k.val + 1, by omega⟩).val) - 2).choose
                    (d' + 2 - (k.val + 1) - 1))) +
          (#(borelExpFinset
              (∑ r : Fin (d' + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) •
            ∑ j ∈ Finset.Ioi (idx ⟨d' + 1, by omega⟩),
              Finsupp.single j
                (((d' + 2 - (d' + 1)) +
                  (j.val - (idx ⟨d' + 1, by omega⟩).val) - 2).choose
                  (d' + 2 - (d' + 1) - 1)) := by
        let F : Fin (d' + 1) → Fin (n + 1) →₀ ℕ := fun k ↦
          (#(borelExpFinset
              (∑ r : Fin (k.val + 1), Finsupp.single (idx ⟨r.val, by omega⟩) 1)) - 1) •
            ∑ j ∈ Finset.Ioi (idx ⟨k.val + 1, by omega⟩),
              Finsupp.single j
                (((d' + 2 - (k.val + 1)) +
                  (j.val - (idx ⟨k.val + 1, by omega⟩).val) - 2).choose
                  (d' + 2 - (k.val + 1) - 1))
        change (∑ k : Fin (d' + 1), F k) = _
        exact Fin.sum_univ_castSucc F
      rw [hrhs_split]; congr 1
      · refine sum_congr rfl fun k _ ↦ ?_
        rw [prefixSum_smul_li]; congr 1
        set t := d' + 1 - (k.val + 1) - 1
        have hstep := prefixSum_choose_Ioi (t := t) (idx' ⟨k.val + 1, by omega⟩)
        have h1 : (∑ j ∈ Finset.Ioi (idx' ⟨k.val + 1, by omega⟩),
            Finsupp.single j (((d' + 1 - (k.val + 1)) +
              (j.val - (idx' ⟨k.val + 1, by omega⟩).val) - 2).choose
              (d' + 1 - (k.val + 1) - 1))) =
            ∑ j ∈ Finset.Ioi (idx' ⟨k.val + 1, by omega⟩),
              Finsupp.single j
                ((t + (j.val - (idx' ⟨k.val + 1, by omega⟩).val) - 1).choose t) := by
          refine sum_congr rfl fun j hj ↦ ?_
          have hj_gt : (idx' ⟨k.val + 1, by omega⟩).val < j.val := Fin.lt_def.mp (mem_Ioi.mp hj)
          have hk_lt : k.val < d' := k.isLt
          congr 2; omega
        rw [h1, hstep]
        refine sum_congr rfl fun j hj ↦ ?_
        have hidx_eq : (idx' ⟨k.val + 1, by omega⟩).val = (idx ⟨k.val + 1, by omega⟩).val := rfl
        have hj_gt : (idx ⟨k.val + 1, by omega⟩).val < j.val := Fin.lt_def.mp (mem_Ioi.mp hj)
        have hk_lt : k.val < d' := k.isLt
        congr 2
        · rw [hidx_eq]; omega
        · omega
      · simp only [u', idx', m]; congr 1; refine sum_congr rfl fun j _ ↦ ?_
        rw [show d' + 2 - (d' + 1) - 1 = 0 by omega, Nat.choose_zero_right]

end PaperLib.MvPolynomial
