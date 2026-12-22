module

public import PaperLib.Combinatorics.SetFamily.SpreadApproximation

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Minimum $d$-Degrees, Harmonic Projections, and Johnson Incidence Eigenvalues

This module extends the Johnson scheme infrastructure (`JohnsonSpace`, `Wilson`, and
`SpreadApproximation`) with minimum $d$-degree double counting, orthogonal harmonic projections,
the Kneser adjacency operator, the disjointness-inclusion identity, and the exact spectral action
of the Gram inclusion operators $W_{i, k}^{\top} W_{i, k}$:

1. **Minimum $d$-degree and double counting**: `Finset.minDegreeAt` (dual to
   `Finset.maxDegreeAt`, totalized to `0` when `Fintype.card α < d`) with complete threshold,
   attainment, and double-counting bounds for $k$-uniform families.
2. **Orthogonal harmonic projections and Kneser adjacency**: `Johnson.harmonicProj` (orthogonal
   projection onto `harmonicSubspace α k i`), Parseval's identity, degree-0 norm formula, and
   `Johnson.kneserOp` with its identification with `disjPairOp k 0`, eigenvalues, quadratic form,
   and vanishing on intersecting families.
3. **Disjointness-inclusion decomposition and Gram inclusion eigenvalues**: star-cardinality
   evaluation of `inclOp d k` on `sliceIndicator`, the alternating decomposition of `disjOp d d`
   into `inclOpAdj i d ∘ inclOp i d`, and the exact eigenvalues of `inclOpAdj i k ∘ inclOp i k`
   on each harmonic subspace `harmonicSubspace α k j`, yielding the spectral formula for
   `‖inclOp i k v‖ ^ 2`.
4. **Non-vacuity witnesses on `Fin 5`**: concrete evaluations of `minDegreeAt` on stars and
   complete slices, and explicit spectral action of `kneserOp` and `inclOpAdj ∘ inclOp` on a
   nonzero vector in `harmonicSubspace (Fin 5) 2 1`.

## Main declarations

- `Finset.minDegreeAt`, `Finset.minDegreeAt_def`, `Finset.minDegreeAt_eq_zero_of_card_lt`,
  `Finset.minDegreeAt_le_card_starAt`, `Finset.le_minDegreeAt_iff`, `Finset.minDegreeAt_le_iff`,
  `Finset.exists_card_starAt_eq_minDegreeAt`, `Finset.minDegreeAt_zero`,
  `Finset.sum_card_starAt_powersetCard`, `Finset.minDegreeAt_mul_choose_le_card_mul_choose`,
  `Finset.lt_card_mul_choose_of_lt_minDegreeAt`: minimum $d$-degree API and double counting.
- `Johnson.harmonicProj`, `Johnson.harmonicProj_def`, `Johnson.harmonicProj_mem`,
  `Johnson.harmonicProj_eq_of_mem`, `Johnson.sum_harmonicProj_eq`,
  `Johnson.norm_sq_eq_sum_harmonicProj`, `Johnson.norm_sq_harmonicProj_zero`: orthogonal harmonic
  projections and Parseval identities.
- `Johnson.kneserOp`, `Johnson.kneserOp_def`, `Johnson.kneserOp_apply`,
  `Johnson.kneserOp_eq_disjPairOp_zero`, `Johnson.kneserOp_apply_of_mem_harmonicSubspace`,
  `Johnson.inner_kneserOp_eq_sum_harmonicProj`, `Johnson.inner_sliceIndicator_kneserOp_eq_zero`:
  Kneser adjacency operator and its spectral expansion.
- `Johnson.inclOp_sliceIndicator_apply`, `Johnson.disjOp_self_eq_sum_inclOpAdj_comp_inclOp`,
  `Johnson.inner_disjOp_self_eq_sum_norm_sq_inclOp`, `Johnson.inclOpAdj_comp_inclOp_eq_zero_of_lt`,
  `Johnson.inclOpAdj_comp_inclOp_apply_of_mem_harmonicSubspace`,
  `Johnson.norm_sq_inclOp_eq_sum_harmonicProj`: inclusion-disjointness decomposition and Gram
  inclusion eigenvalues.
- `Finset.minDegreeAt_witness_fin_five`, `Johnson.kneserOp_inclOpAdj_witness_fin_five`: concrete
  non-vacuity witnesses on `Fin 5` (`k = 2`, `i = 1`).

## References

* Hao Huang, Yi Zhang, *On a $d$-degree Erd\H{o}s-Ko-Rado Theorem*, arXiv:2407.14091 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Minimum `d`-degree and double counting -/

namespace Finset

private lemma powersetCard_univ_nonempty {α : Type*} [Fintype α] {d : ℕ}
    (hd : d ≤ Fintype.card α) :
    ((Finset.univ : Finset α).powersetCard d).Nonempty := by
  obtain ⟨X, -, hX⟩ :=
    exists_subset_card_eq (s := (Finset.univ : Finset α)) (by simpa using hd)
  exact ⟨X, mem_powersetCard.mpr ⟨subset_univ X, hX⟩⟩

section MinDegree

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The minimum `d`-degree `δ_d(𝒜) = min_{|X| = d} |𝒜[X]|` of a finite set family `𝒜` on a
finite ground type, totalized to `0` when `Fintype.card α < d`. -/
def minDegreeAt (𝒜 : Finset (Finset α)) (d : ℕ) : ℕ :=
  if h : ((Finset.univ : Finset α).powersetCard d).Nonempty then
    (((Finset.univ : Finset α).powersetCard d).image (fun X ↦ #(𝒜.starAt X))).min' (h.image _)
  else 0

/-- Definitional unfolding of `Finset.minDegreeAt`. -/
theorem minDegreeAt_def (𝒜 : Finset (Finset α)) (d : ℕ) :
    𝒜.minDegreeAt d =
      if h : ((Finset.univ : Finset α).powersetCard d).Nonempty then
        (((Finset.univ : Finset α).powersetCard d).image
          (fun X ↦ #(𝒜.starAt X))).min' (h.image _)
      else 0 := rfl

/-- Totalized-value guard: when `Fintype.card α < d`, `𝒜.minDegreeAt d = 0`. -/
theorem minDegreeAt_eq_zero_of_card_lt (𝒜 : Finset (Finset α)) {d : ℕ}
    (hd : Fintype.card α < d) : 𝒜.minDegreeAt d = 0 := by
  have hnot : ¬ ((Finset.univ : Finset α).powersetCard d).Nonempty := by
    rintro ⟨X, hX⟩
    have hcard := (mem_powersetCard.mp hX).2
    have hle := card_le_univ X
    omega
  rw [minDegreeAt_def, dite_eq_right hnot]

/-- For every `d`-element subset `X`, `𝒜.minDegreeAt d ≤ #(𝒜.starAt X)`. -/
theorem minDegreeAt_le_card_starAt (𝒜 : Finset (Finset α)) {X : Finset α} {d : ℕ}
    (hX : #X = d) : 𝒜.minDegreeAt d ≤ #(𝒜.starAt X) := by
  have hmem : X ∈ (Finset.univ : Finset α).powersetCard d :=
    mem_powersetCard.mpr ⟨subset_univ X, hX⟩
  have hne : ((Finset.univ : Finset α).powersetCard d).Nonempty := ⟨X, hmem⟩
  rw [minDegreeAt_def, dite_eq_left hne]
  exact min'_le _ _ (mem_image_of_mem _ hmem)

/-- Lower-bound characterization of `𝒜.minDegreeAt d` when `d ≤ Fintype.card α`. -/
theorem le_minDegreeAt_iff {𝒜 : Finset (Finset α)} {d m : ℕ} (hd : d ≤ Fintype.card α) :
    m ≤ 𝒜.minDegreeAt d ↔ ∀ X : Finset α, #X = d → m ≤ #(𝒜.starAt X) := by
  have hne := powersetCard_univ_nonempty (α := α) hd
  rw [minDegreeAt_def, dite_eq_left hne, le_min'_iff]
  constructor
  · intro h X hX
    exact h _ (mem_image_of_mem _ (mem_powersetCard.mpr ⟨subset_univ X, hX⟩))
  · rintro h _ hmem
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hmem
    exact h X (mem_powersetCard.mp hX).2

/-- Whenever `d ≤ Fintype.card α`, `𝒜.minDegreeAt d` is attained by some `d`-subset `X`. -/
theorem exists_card_starAt_eq_minDegreeAt (𝒜 : Finset (Finset α)) {d : ℕ}
    (hd : d ≤ Fintype.card α) :
    ∃ X : Finset α, #X = d ∧ #(𝒜.starAt X) = 𝒜.minDegreeAt d := by
  have hne := powersetCard_univ_nonempty (α := α) hd
  rw [minDegreeAt_def, dite_eq_left hne]
  obtain ⟨X, hX, hXeq⟩ := mem_image.mp (min'_mem _ (hne.image (fun X ↦ #(𝒜.starAt X))))
  exact ⟨X, (mem_powersetCard.mp hX).2, hXeq⟩

/-- Upper-bound characterization of `𝒜.minDegreeAt d` when `d ≤ Fintype.card α`. -/
theorem minDegreeAt_le_iff {𝒜 : Finset (Finset α)} {d m : ℕ} (hd : d ≤ Fintype.card α) :
    𝒜.minDegreeAt d ≤ m ↔ ∃ X : Finset α, #X = d ∧ #(𝒜.starAt X) ≤ m := by
  constructor
  · intro hle
    obtain ⟨X, hX, hXeq⟩ := exists_card_starAt_eq_minDegreeAt 𝒜 hd
    exact ⟨X, hX, hXeq.trans_le hle⟩
  · rintro ⟨X, hX, hle⟩
    exact (minDegreeAt_le_card_starAt 𝒜 hX).trans hle

/-- The minimum `0`-degree of `𝒜` is `#𝒜`. -/
@[simp]
theorem minDegreeAt_zero (𝒜 : Finset (Finset α)) : 𝒜.minDegreeAt 0 = #𝒜 := by
  simp [minDegreeAt_def]

/-- Double counting of `d`-degrees for a `k`-sized family `𝒜`:
`∑_{|S| = d} |𝒜[S]| = C(k, d) * |𝒜|`. -/
theorem sum_card_starAt_powersetCard {𝒜 : Finset (Finset α)} {k d : ℕ}
    (hsz : (𝒜 : Set (Finset α)).Sized k) :
    ∑ S ∈ (Finset.univ : Finset α).powersetCard d, #(𝒜.starAt S) = k.choose d * #𝒜 := by
  have hterm : ∀ S : Finset α, #(𝒜.starAt S) = ∑ A ∈ 𝒜, if S ⊆ A then 1 else 0 :=
    fun S ↦ by rw [starAt_def, card_filter]
  simp_rw [hterm]
  rw [sum_comm]
  have hinner : ∀ A ∈ 𝒜,
      ∑ S ∈ (Finset.univ : Finset α).powersetCard d, (if S ⊆ A then 1 else 0) =
        k.choose d := by
    intro A hA
    rw [← card_filter,
      show ((Finset.univ : Finset α).powersetCard d).filter (· ⊆ A) = A.powersetCard d by
        ext S; simp [mem_powersetCard, subset_univ, and_comm],
      card_powersetCard, hsz hA]
  rw [sum_congr rfl hinner, sum_const, smul_eq_mul, mul_comm]

/-- Double-counting lower bound: for a `k`-sized family `𝒜` and `d ≤ Fintype.card α`,
`δ_d(𝒜) * C(n, d) ≤ C(k, d) * |𝒜|`. -/
theorem minDegreeAt_mul_choose_le_card_mul_choose {𝒜 : Finset (Finset α)} {k d : ℕ}
    (hd : d ≤ Fintype.card α) (hsz : (𝒜 : Set (Finset α)).Sized k) :
    𝒜.minDegreeAt d * (Fintype.card α).choose d ≤ k.choose d * #𝒜 := by
  have hle := (le_minDegreeAt_iff (𝒜 := 𝒜) hd).mp le_rfl
  calc 𝒜.minDegreeAt d * (Fintype.card α).choose d
      = ∑ _S ∈ (Finset.univ : Finset α).powersetCard d, 𝒜.minDegreeAt d := by
        rw [sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_comm]
    _ ≤ ∑ S ∈ (Finset.univ : Finset α).powersetCard d, #(𝒜.starAt S) :=
        sum_le_sum fun S hS ↦ hle S (mem_powersetCard.mp hS).2
    _ = k.choose d * #𝒜 := sum_card_starAt_powersetCard hsz

/-- Strict double-counting bound: if `m < 𝒜.minDegreeAt d` with `d ≤ Fintype.card α` and
`𝒜` is `k`-sized, then `m * C(n, d) < C(k, d) * |𝒜|`. -/
theorem lt_card_mul_choose_of_lt_minDegreeAt {𝒜 : Finset (Finset α)} {k d m : ℕ}
    (hd : d ≤ Fintype.card α) (hsz : (𝒜 : Set (Finset α)).Sized k)
    (hm : m < 𝒜.minDegreeAt d) :
    m * (Fintype.card α).choose d < k.choose d * #𝒜 :=
  (Nat.mul_lt_mul_of_pos_right hm (Nat.choose_pos hd)).trans_le
    (minDegreeAt_mul_choose_le_card_mul_choose hd hsz)

end MinDegree

end Finset

/-! ### 2. Orthogonal harmonic projections and Kneser adjacency operator -/

namespace Johnson

open Finset
open scoped RealInnerProductSpace

section HarmonicProjAndKneser

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Orthogonal projection `Space α k →ₗ[ℝ] Space α k` onto the `i`-th harmonic subspace
`harmonicSubspace α k i`. -/
noncomputable def harmonicProj (k i : ℕ) : Space α k →ₗ[ℝ] Space α k :=
  (harmonicSubspace α k i).starProjection.toLinearMap

/-- Definitional unfolding of `Johnson.harmonicProj`. -/
theorem harmonicProj_def (k i : ℕ) :
    harmonicProj (α := α) k i = (harmonicSubspace α k i).starProjection.toLinearMap := rfl

/-- The image of `harmonicProj k i` lies in `harmonicSubspace α k i`. -/
theorem harmonicProj_mem (k i : ℕ) (v : Space α k) :
    harmonicProj k i v ∈ harmonicSubspace α k i :=
  Submodule.starProjection_apply_mem _ v

/-- `harmonicProj k i` acts as the identity on `harmonicSubspace α k i` and annihilates
`harmonicSubspace α k j` for `j ≠ i` (`i, j ≤ k`). -/
theorem harmonicProj_eq_of_mem {k i j : ℕ} (hik : i ≤ k) (hjk : j ≤ k) {v : Space α k}
    (hv : v ∈ harmonicSubspace α k j) :
    harmonicProj k i v = if i = j then v else 0 := by
  rw [harmonicProj_def, ContinuousLinearMap.coe_coe]
  split_ifs with hij
  · subst hij
    exact Submodule.starProjection_eq_self_iff.mpr hv
  · have hmem : (harmonicSubspace α k i).starProjection v ∈
        harmonicSubspace α k i ⊓ (harmonicSubspace α k i)ᗮ := by
      refine ⟨Submodule.starProjection_apply_mem _ v, ?_⟩
      have hv_orth : v ∈ (harmonicSubspace α k i)ᗮ := fun x hx ↦
        harmonicSubspace_orthogonal hik hjk hij hx hv
      have hsub := Submodule.sub_starProjection_mem_orthogonal (K := harmonicSubspace α k i) v
      simpa using Submodule.sub_mem _ hv_orth hsub
    rwa [Submodule.inf_orthogonal_eq_bot] at hmem

/-- Every vector in `Space α k` equals the sum of its orthogonal harmonic projections over
`0..k`. -/
theorem sum_harmonicProj_eq (k : ℕ) (v : Space α k) :
    ∑ i ∈ range (k + 1), harmonicProj k i v = v := by
  obtain ⟨f, hfV, hfsum⟩ := exists_decomp_space k v
  have hproj : ∀ i ∈ range (k + 1), harmonicProj k i v = f i := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    conv_lhs => rw [hfsum]
    rw [map_sum, sum_eq_single i]
    · rw [harmonicProj_eq_of_mem hik hik (hfV i hik), ite_eq_left rfl]
    · intro j hj hji
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [harmonicProj_eq_of_mem hik hjk (hfV j hjk), ite_eq_right (Ne.symm hji)]
    · intro h; exact absurd hi h
  rw [sum_congr rfl hproj, ← hfsum]

/-- Parseval identity for the orthogonal harmonic decomposition in `Space α k`. -/
theorem norm_sq_eq_sum_harmonicProj (k : ℕ) (v : Space α k) :
    ‖v‖ ^ 2 = ∑ i ∈ range (k + 1), ‖harmonicProj k i v‖ ^ 2 :=
  norm_sq_eq_sum_of_decomp (f := fun i ↦ harmonicProj k i v) le_rfl
    (fun i _ ↦ harmonicProj_mem k i v) (sum_harmonicProj_eq k v).symm

/-- Exact squared-norm formula for the degree-0 harmonic projection when `k ≤ Fintype.card α`. -/
theorem norm_sq_harmonicProj_zero {k : ℕ} (hkn : k ≤ Fintype.card α) (v : Space α k) :
    ‖harmonicProj k 0 v‖ ^ 2 =
      (∑ A : Slice α k, v A) ^ 2 / ((Fintype.card α).choose k : ℝ) :=
  norm_sq_harmonic_zero (f := fun i ↦ harmonicProj k i v) le_rfl hkn
    (fun i _ ↦ harmonicProj_mem k i v) (sum_harmonicProj_eq k v).symm

/-- The Kneser adjacency operator on `Space α k`:
`(kneserOp k f) A = ∑_{B ≠ A, A ∩ B = ∅} f B`. -/
noncomputable def kneserOp (k : ℕ) : Space α k →ₗ[ℝ] Space α k :=
  kernelOp fun A B ↦ if A ≠ B ∧ Disjoint A.val B.val then (1 : ℝ) else 0

/-- Definitional unfolding of `Johnson.kneserOp`. -/
theorem kneserOp_def (k : ℕ) :
    kneserOp (α := α) k =
      kernelOp fun A B ↦ if A ≠ B ∧ Disjoint A.val B.val then (1 : ℝ) else 0 := rfl

/-- Coordinatewise evaluation of `Johnson.kneserOp`. -/
@[simp]
theorem kneserOp_apply (k : ℕ) (f : Space α k) (A : Slice α k) :
    kneserOp k f A = ∑ B : Slice α k, if A ≠ B ∧ Disjoint A.val B.val then f B else 0 := by
  rw [kneserOp_def, kernelOp_apply]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- For `1 ≤ k`, the Kneser adjacency operator coincides with Wilson's operator
`disjPairOp k 0`. -/
theorem kneserOp_eq_disjPairOp_zero {k : ℕ} (hk : 1 ≤ k) :
    kneserOp (α := α) k = disjPairOp k 0 := by
  ext v A
  rw [kneserOp_apply, disjPairOp_apply]
  refine sum_congr rfl fun B _ ↦ ?_
  by_cases hd : Disjoint A.val B.val
  · have hne : A ≠ B := by
      rintro rfl
      have hemp : A.val = ∅ := disjoint_self.mp hd
      have hcard := A.property
      rw [hemp, card_empty] at hcard
      omega
    have hinter : #(A.val ∩ B.val) = 0 := by rw [disjoint_iff_inter_eq_empty.mp hd, card_empty]
    simp [hne, hd, hinter]
  · have hpos : 0 < #(A.val ∩ B.val) := by
      rw [card_pos, ← ne_empty_iff_nonempty]
      intro hemp
      exact hd (disjoint_iff_inter_eq_empty.mpr hemp)
    have hlt : k - #(A.val ∩ B.val) < k := by omega
    simp [hd, Nat.choose_eq_zero_of_lt hlt]

/-- Exact spectral action of `kneserOp k` on each harmonic subspace `harmonicSubspace α k i`
(`1 ≤ k`, `2 * k ≤ Fintype.card α`, `i ≤ k`). -/
theorem kneserOp_apply_of_mem_harmonicSubspace {k i : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Fintype.card α) (hik : i ≤ k) {v : Space α k}
    (hv : v ∈ harmonicSubspace α k i) :
    kneserOp k v =
      ((-1 : ℝ) ^ i * ((Fintype.card α - k - i).choose (k - i) : ℝ)) • v := by
  rw [kneserOp_eq_disjPairOp_zero hk,
    disjPairOp_apply_of_mem_harmonicSubspace h2k (Nat.zero_le k) hik hv]
  simp

/-- Spectral quadratic-form expansion of `⟪v, kneserOp k v⟫` in terms of `harmonicProj`. -/
theorem inner_kneserOp_eq_sum_harmonicProj {k : ℕ} (hk : 1 ≤ k)
    (h2k : 2 * k ≤ Fintype.card α) (v : Space α k) :
    ⟪v, kneserOp k v⟫ =
      ∑ i ∈ range (k + 1),
        (-1 : ℝ) ^ i * ((Fintype.card α - k - i).choose (k - i) : ℝ) *
          ‖harmonicProj k i v‖ ^ 2 := by
  conv_lhs => rw [← sum_harmonicProj_eq k v]
  rw [map_sum, sum_inner]
  refine sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [inner_sum, sum_eq_single i]
  · rw [kneserOp_apply_of_mem_harmonicSubspace hk h2k hik (harmonicProj_mem k i v),
      inner_smul_right, real_inner_self_eq_norm_sq]
  · intro j hj hji
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [kneserOp_apply_of_mem_harmonicSubspace hk h2k hjk (harmonicProj_mem k j v),
      inner_smul_right, harmonicSubspace_orthogonal hik hjk (Ne.symm hji)
        (harmonicProj_mem k i v) (harmonicProj_mem k j v), mul_zero]
  · intro h; exact absurd hi h

/-- For any intersecting family `ℱ`, the Kneser quadratic form vanishes on
`sliceIndicator k ℱ`. -/
theorem inner_sliceIndicator_kneserOp_eq_zero {k : ℕ} {ℱ : Finset (Finset α)}
    (hint : (ℱ : Set (Finset α)).Intersecting) :
    ⟪sliceIndicator k ℱ, kneserOp k (sliceIndicator k ℱ)⟫ = 0 := by
  rw [inner_space_eq]
  refine sum_eq_zero fun A _ ↦ ?_
  by_cases hA : A.val ∈ ℱ
  · rw [kneserOp_apply]
    suffices hsum : ∑ B : Slice α k,
        (if A ≠ B ∧ Disjoint A.val B.val then sliceIndicator k ℱ B else 0) = 0 by
      rw [hsum, mul_zero]
    refine sum_eq_zero fun B _ ↦ ?_
    by_cases hB : B.val ∈ ℱ
    · have hnd : ¬ Disjoint A.val B.val := hint hA hB
      simp [hnd]
    · simp [hB]
  · simp [hA]

end HarmonicProjAndKneser

/-! ### 3. Disjointness-inclusion decomposition and Gram inclusion eigenvalues -/

section DisjInclusionAndGramEigenvalues

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Applying `inclOp d k` to the slice indicator of a `k`-sized family `ℱ` counts the `d`-degree
`#(ℱ.starAt S.1)`. -/
theorem inclOp_sliceIndicator_apply {d k : ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (S : Slice α d) :
    inclOp d k (sliceIndicator k ℱ) S = (#(ℱ.starAt S.val) : ℝ) := by
  rw [inclOp_apply]
  have hterm : ∀ A : Slice α k,
      (if S.val ⊆ A.val then sliceIndicator k ℱ A else 0) =
        if A.val ∈ ℱ ∧ S.val ⊆ A.val then (1 : ℝ) else 0 := fun A ↦ by
    rw [sliceIndicator_apply]
    by_cases hSA : S.val ⊆ A.val <;> by_cases hA : A.val ∈ ℱ <;> simp [hSA, hA]
  simp_rw [hterm]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun A _ ↦ A.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro A hA
    obtain ⟨hAF, hSA⟩ := (mem_filter.mp hA).2
    exact mem_starAt.mpr ⟨hAF, hSA⟩
  · intro A hA
    obtain ⟨hAF, hSA⟩ := mem_starAt.mp hA
    exact ⟨⟨A, hsz hAF⟩, by simp [hAF, hSA], rfl⟩

/-- Alternating inclusion-exclusion decomposition of the diagonal disjointness operator `disjOp d d`
into the Gram inclusion operators `inclOpAdj i d ∘ inclOp i d`. -/
theorem disjOp_self_eq_sum_inclOpAdj_comp_inclOp (d : ℕ) (v : Space α d) :
    disjOp d d v = ∑ i ∈ range (d + 1), (-1 : ℝ) ^ i • inclOpAdj i d (inclOp i d v) := by
  ext S
  rw [disjOp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hrhs : ∀ i ∈ range (d + 1),
      ((-1 : ℝ) ^ i • inclOpAdj i d (inclOp i d v)) S =
        ∑ T : Slice α d, (-1 : ℝ) ^ i * ((#(S.val ∩ T.val)).choose i : ℝ) * v T := by
    intro i _
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, inclOpAdj_apply, inclOp_apply]
    have hinner : ∀ R : Slice α i,
        (if R.val ⊆ S.val then ∑ T : Slice α d, if R.val ⊆ T.val then v T else 0 else 0) =
          ∑ T : Slice α d, if R.val ⊆ S.val ∧ R.val ⊆ T.val then v T else 0 := fun R ↦ by
      by_cases hRS : R.val ⊆ S.val <;> simp [hRS]
    simp_rw [hinner]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard := card_slice_filter_subset (empty_subset (S.val ∩ T.val)) i
    simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, empty_subset, true_and] at hcard
    rw [show (univ.filter fun R : Slice α i ↦ R.val ⊆ S.val ∧ R.val ⊆ T.val) =
        univ.filter fun R : Slice α i ↦ R.val ⊆ S.val ∩ T.val by ext R; simp [subset_inter_iff],
      hcard]
    ring
  rw [sum_congr rfl hrhs, sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← sum_mul]
  have hle : #(S.val ∩ T.val) ≤ d := (card_le_card inter_subset_left).trans_eq S.property
  have hsub : range (#(S.val ∩ T.val) + 1) ⊆ range (d + 1) := range_mono (Nat.succ_le_succ hle)
  have halt : ∑ i ∈ range (d + 1), (-1 : ℝ) ^ i * ((#(S.val ∩ T.val)).choose i : ℝ) =
      if Disjoint S.val T.val then 1 else 0 := by
    rw [← sum_subset hsub (fun i _ hi ↦ by
      rw [mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt (by omega : #(S.val ∩ T.val) < i), Nat.cast_zero, mul_zero])]
    have hpow := add_pow (-1 : ℝ) (1 : ℝ) #(S.val ∩ T.val)
    simp only [one_pow, mul_one, neg_add_cancel] at hpow
    rw [← hpow]
    by_cases hd : Disjoint S.val T.val
    · rw [disjoint_iff_inter_eq_empty.mp hd, card_empty]; simp [hd]
    · have hne : #(S.val ∩ T.val) ≠ 0 := by
        intro h0
        exact hd (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0))
      rw [zero_pow hne]; simp [hd]
  rw [halt]
  by_cases hd : Disjoint S.val T.val <;> simp [hd]

/-- Quadratic-form form of the disjointness-inclusion identity:
`⟪v, disjOp d d v⟫ = ∑_{i ≤ d} (-1)^i ‖inclOp i d v‖^2`. -/
theorem inner_disjOp_self_eq_sum_norm_sq_inclOp (d : ℕ) (v : Space α d) :
    ⟪v, disjOp d d v⟫ = ∑ i ∈ range (d + 1), (-1 : ℝ) ^ i * ‖inclOp i d v‖ ^ 2 := by
  rw [disjOp_self_eq_sum_inclOpAdj_comp_inclOp, inner_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, ← inner_inclOp_eq_inner_inclOpAdj, real_inner_self_eq_norm_sq]

/-- For `i < j ≤ k`, `inclOpAdj i k ∘ inclOp i k` annihilates `harmonicSubspace α k j`. -/
theorem inclOpAdj_comp_inclOp_eq_zero_of_lt {k i j : ℕ} (hjk : j ≤ k) (hij : i < j)
    {v : Space α k} (hv : v ∈ harmonicSubspace α k j) :
    inclOpAdj i k (inclOp i k v) = 0 := by
  cases j with
  | zero => omega
  | succ j' =>
    have hker : inclOp j' k v = 0 := by
      have h : v ∈ (inclSubspace α k j')ᗮ := hv.2
      rwa [orthogonal_inclSubspace_eq_ker_inclOp, LinearMap.mem_ker] at h
    rw [ker_inclOp_mono (by omega) (by omega) hker, map_zero]

private lemma inclOp_comp_inclOpAdj_of_ker {k i j : ℕ} (h2k : 2 * k ≤ Fintype.card α)
    (hji : j ≤ i) (hik : i ≤ k) {y : Space α j} (hy : ∀ m < j, inclOp m j y = 0) :
    inclOp i k (inclOpAdj j k y) =
      ((Fintype.card α - i - j).choose (k - i) : ℝ) • inclOpAdj j i y := by
  ext S
  simp only [inclOp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hswap : ∀ A : Slice α k,
      (if S.val ⊆ A.val then inclOpAdj j k y A else 0) =
        ∑ T : Slice α j, if S.val ∪ T.val ⊆ A.val then y T else 0 := fun A ↦ by
    rw [inclOpAdj_apply]
    by_cases hSA : S.val ⊆ A.val <;> simp [hSA, union_subset_iff]
  simp_rw [hswap]
  rw [sum_comm]
  have hcount : ∀ T : Slice α j,
      (∑ A : Slice α k, if S.val ∪ T.val ⊆ A.val then y T else 0) =
        ∑ m ∈ range (j + 1),
          ((Fintype.card α - i - j).choose (Fintype.card α - k - m) : ℝ) *
            ((#(S.val ∩ T.val)).choose m : ℝ) * y T := fun T ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul,
      show (univ.filter fun A : Slice α k ↦ S.val ∪ T.val ⊆ A.val) =
          univ.filter fun A : Slice α k ↦ S.val ∪ T.val ⊆ A.val ∧ A.val ⊆ univ by
        ext A; simp [subset_univ],
      card_slice_filter_subset (subset_univ (S.val ∪ T.val)) k]
    have hu_le : #(S.val ∩ T.val) ≤ j := (card_le_card inter_subset_right).trans_eq T.property
    have hunion : #(S.val ∪ T.val) = i + j - #(S.val ∩ T.val) := by
      have h := card_union_add_card_inter S.val T.val
      rw [S.property, T.property] at h
      omega
    have hcoeff_nat : (if #(S.val ∪ T.val) ≤ k then
        (#(univ : Finset α) - #(S.val ∪ T.val)).choose (k - #(S.val ∪ T.val)) else 0) =
        ((Fintype.card α - i - j) + #(S.val ∩ T.val)).choose (Fintype.card α - k) := by
      rw [card_univ, hunion]
      have hsub_eq : Fintype.card α - (i + j - #(S.val ∩ T.val)) =
          Fintype.card α - i - j + #(S.val ∩ T.val) := by omega
      rw [hsub_eq]
      split_ifs with hle
      · rw [← Nat.choose_symm (by omega : Fintype.card α - k ≤
            Fintype.card α - i - j + #(S.val ∩ T.val))]
        congr 1
        omega
      · symm
        exact Nat.choose_eq_zero_of_lt (by omega)
    have hvand : (((Fintype.card α - i - j) + #(S.val ∩ T.val)).choose (Fintype.card α - k) : ℝ) =
        ∑ m ∈ range (j + 1),
          ((Fintype.card α - i - j).choose (Fintype.card α - k - m) : ℝ) *
            ((#(S.val ∩ T.val)).choose m : ℝ) := by
      have h := add_comm #(S.val ∩ T.val) (Fintype.card α - i - j) ▸
        Nat.add_choose_eq #(S.val ∩ T.val) (Fintype.card α - i - j) (Fintype.card α - k)
      rw [Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ (#(S.val ∩ T.val)).choose x * (Fintype.card α - i - j).choose y)] at h
      have hnat : ((Fintype.card α - i - j) + #(S.val ∩ T.val)).choose (Fintype.card α - k) =
          ∑ m ∈ range (j + 1),
            (Fintype.card α - i - j).choose (Fintype.card α - k - m) *
              (#(S.val ∩ T.val)).choose m := by
        rw [h, ← sum_subset (range_mono (by omega : j + 1 ≤ Fintype.card α - k + 1))
          (fun m _ hm ↦ by
            rw [mem_range] at hm
            rw [Nat.choose_eq_zero_of_lt (by omega : #(S.val ∩ T.val) < m), zero_mul])]
        exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      exact_mod_cast hnat
    rw [hcoeff_nat, hvand, sum_mul]
  simp_rw [hcount]
  rw [sum_comm]
  have hm_term : ∀ m ∈ range (j + 1),
      ∑ T : Slice α j,
        ((Fintype.card α - i - j).choose (Fintype.card α - k - m) : ℝ) *
          ((#(S.val ∩ T.val)).choose m : ℝ) * y T =
        ((Fintype.card α - i - j).choose (Fintype.card α - k - m) : ℝ) *
          ∑ Q : Slice α m, if Q.val ⊆ S.val then inclOp m j y Q else 0 := fun m _ ↦ by
    have hch : ∀ T : Slice α j,
        ((Fintype.card α - i - j).choose (Fintype.card α - k - m) : ℝ) *
          ((#(S.val ∩ T.val)).choose m : ℝ) * y T =
        ((Fintype.card α - i - j).choose (Fintype.card α - k - m) : ℝ) *
          ∑ Q : Slice α m, if Q.val ⊆ S.val ∧ Q.val ⊆ T.val then y T else 0 := fun T ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hcard := card_slice_filter_subset (empty_subset (S.val ∩ T.val)) m
      simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, empty_subset,
        true_and] at hcard
      rw [show (univ.filter fun Q : Slice α m ↦ Q.val ⊆ S.val ∧ Q.val ⊆ T.val) =
          univ.filter fun Q : Slice α m ↦ Q.val ⊆ S.val ∩ T.val by ext Q; simp [subset_inter_iff],
        hcard]
      ring
    simp_rw [hch, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun Q _ ↦ ?_
    by_cases hQS : Q.val ⊆ S.val
    · simp [hQS, inclOp_apply]
    · simp [hQS]
  rw [sum_congr rfl hm_term, sum_eq_single j]
  · rw [inclOp_self_eq_id, ← inclOpAdj_apply,
      show (Fintype.card α - i - j).choose (Fintype.card α - k - j) =
        (Fintype.card α - i - j).choose (k - i) by
        rw [← Nat.choose_symm (by omega : Fintype.card α - k - j ≤ Fintype.card α - i - j)]
        congr 1
        omega]
  · intro m hm hmj
    have hlt : m < j := by have := mem_range.mp hm; omega
    simp [hy m hlt]
  · intro hj; exact absurd (mem_range.mpr (Nat.lt_succ_self j)) hj

/-- Exact eigenvalue of the Gram inclusion operator `inclOpAdj i k ∘ inclOp i k` on
`harmonicSubspace α k j` for `2 * k ≤ Fintype.card α` and `j ≤ i ≤ k`. -/
theorem inclOpAdj_comp_inclOp_apply_of_mem_harmonicSubspace {k i j : ℕ}
    (h2k : 2 * k ≤ Fintype.card α) (hji : j ≤ i) (hik : i ≤ k) {v : Space α k}
    (hv : v ∈ harmonicSubspace α k j) :
    inclOpAdj i k (inclOp i k v) =
      (((k - j).choose (k - i) : ℝ) *
        ((Fintype.card α - i - j).choose (k - i) : ℝ)) • v := by
  have hy_exists : ∃ y : Space α j, (∀ m < j, inclOp m j y = 0) ∧ v = inclOpAdj j k y := by
    cases j with
    | zero =>
      rcases hv with ⟨y, rfl⟩
      exact ⟨y, fun m hm ↦ by omega, rfl⟩
    | succ j' =>
      obtain ⟨y, hyker, rfl⟩ := mem_harmonicSubspace_succ_exists_ker (Nat.succ_pos j') hv
      exact ⟨y, fun m hm ↦ ker_inclOp_mono (by omega) (by omega) hyker, rfl⟩
  obtain ⟨y, hyker, rfl⟩ := hy_exists
  rw [inclOp_comp_inclOpAdj_of_ker h2k hji hik hyker, map_smul, inclOpAdj_comp_inclOpAdj hji,
    smul_smul,
    show (k - j).choose (i - j) = (k - j).choose (k - i) by
      rw [← Nat.choose_symm (by omega : i - j ≤ k - j)]
      congr 1
      omega,
    mul_comm]

/-- Spectral formula for the squared norm `‖inclOp i k v‖ ^ 2` in terms of `harmonicProj`. -/
theorem norm_sq_inclOp_eq_sum_harmonicProj {k i : ℕ} (h2k : 2 * k ≤ Fintype.card α)
    (hik : i ≤ k) (v : Space α k) :
    ‖inclOp i k v‖ ^ 2 =
      ∑ j ∈ range (i + 1),
        ((k - j).choose (k - i) : ℝ) * ((Fintype.card α - i - j).choose (k - i) : ℝ) *
          ‖harmonicProj k j v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_inclOp_eq_inner_inclOpAdj]
  conv_lhs => rw [← sum_harmonicProj_eq k v]
  rw [map_sum, map_sum, sum_inner]
  have hdiag : ∀ r ∈ range (k + 1),
      ⟪harmonicProj k r v,
          ∑ j ∈ range (k + 1), inclOpAdj i k (inclOp i k (harmonicProj k j v))⟫ =
        ⟪harmonicProj k r v, inclOpAdj i k (inclOp i k (harmonicProj k r v))⟫ := fun r hr ↦ by
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [inner_sum, sum_eq_single r]
    · intro j hj hjr
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      by_cases hji : j ≤ i
      · rw [inclOpAdj_comp_inclOp_apply_of_mem_harmonicSubspace h2k hji hik
            (harmonicProj_mem k j v), inner_smul_right,
          harmonicSubspace_orthogonal hrk hjk (Ne.symm hjr)
            (harmonicProj_mem k r v) (harmonicProj_mem k j v), mul_zero]
      · rw [inclOpAdj_comp_inclOp_eq_zero_of_lt hjk (by omega) (harmonicProj_mem k j v),
          inner_zero_right]
    · intro h; exact absurd hr h
  rw [sum_congr rfl hdiag, ← sum_subset (range_mono (Nat.succ_le_succ hik))]
  · refine sum_congr rfl fun j hj ↦ ?_
    have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [inclOpAdj_comp_inclOp_apply_of_mem_harmonicSubspace h2k hji hik (harmonicProj_mem k j v),
      inner_smul_right, real_inner_self_eq_norm_sq]
  · intro j hj hji
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hlt : i < j := by have := mem_range.not.mp hji; omega
    rw [inclOpAdj_comp_inclOp_eq_zero_of_lt hjk hlt (harmonicProj_mem k j v), inner_zero_right]

end DisjInclusionAndGramEigenvalues

end Johnson

/-! ### 4. Under standard Lean axioms, non-vacuity witnesses on `Fin 5` -/

namespace Finset

/-- Concrete non-vacuity witness on `Fin 5` (`k = 2`, `d = 1`): `starFamily 0 2` has minimum
`1`-degree `1` while the complete `2`-slice `univ.powersetCard 2` has minimum `1`-degree `4`. -/
theorem minDegreeAt_witness_fin_five :
    (PaperLib.Finset.starFamily (0 : Fin 5) 2).minDegreeAt 1 = 1 ∧
      ((Finset.univ : Finset (Fin 5)).powersetCard 2).minDegreeAt 1 = 4 := by
  constructor
  · apply le_antisymm
    · exact (minDegreeAt_le_card_starAt (PaperLib.Finset.starFamily (0 : Fin 5) 2)
        (X := ({1} : Finset (Fin 5))) rfl).trans_eq (by decide)
    · rw [le_minDegreeAt_iff (by simp)]
      intro X hX
      obtain ⟨x, rfl⟩ := card_eq_one.mp hX
      fin_cases x <;> decide
  · apply le_antisymm
    · exact (minDegreeAt_le_card_starAt ((Finset.univ : Finset (Fin 5)).powersetCard 2)
        (X := ({0} : Finset (Fin 5))) rfl).trans_eq (by decide)
    · rw [le_minDegreeAt_iff (by simp)]
      intro X hX
      obtain ⟨x, rfl⟩ := card_eq_one.mp hX
      fin_cases x <;> decide

end Finset

namespace Johnson

open Finset

private def finFiveWeight (x : Fin 5) : ℝ :=
  if x = 0 then 1 else if x = 1 then -1 else 0

private noncomputable def finFiveKerVec : Space (Fin 5) 1 :=
  WithLp.toLp 2 fun S ↦ ∑ x ∈ S.val, finFiveWeight x

private lemma finFiveKerVec_mem_ker : inclOp 0 1 finFiveKerVec = 0 := by
  ext R
  rw [inclOp_apply]
  have hR : R.val = ∅ := card_eq_zero.mp R.property
  simp only [hR, empty_subset, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
  have hsum : ∑ A : Slice (Fin 5) 1, finFiveKerVec A = ∑ x : Fin 5, finFiveWeight x := by
    refine (Finset.sum_bij (fun x _ ↦ ⟨{x}, card_singleton x⟩) ?_ ?_ ?_ ?_).symm
    · intro x _; exact mem_univ _
    · intro x₁ _ x₂ _ h; exact singleton_injective (congrArg Subtype.val h)
    · intro S _
      rcases card_eq_one.mp S.property with ⟨x, hx⟩
      exact ⟨x, mem_univ x, Subtype.ext hx.symm⟩
    · intro x _; simp [finFiveKerVec]
  rw [hsum, Fin.sum_univ_five]
  norm_num [finFiveWeight]

private noncomputable def finFiveWitness : Space (Fin 5) 2 :=
  inclOpAdj 1 2 finFiveKerVec

private lemma finFiveWitness_mem : finFiveWitness ∈ harmonicSubspace (Fin 5) 2 1 :=
  inclOpAdj_mem_harmonicSubspace_of_ker le_rfl finFiveKerVec_mem_ker

private lemma finFiveWitness_eval : finFiveWitness ⟨{0, 2}, by decide⟩ = 1 := by
  rw [finFiveWitness, inclOpAdj_one_apply]
  simp [finFiveKerVec, finFiveWeight]

/-- Concrete spectral witness on `Fin 5` (`k = 2`, `i = 1`): there exists a nonzero vector
`v ∈ harmonicSubspace (Fin 5) 2 1` such that `kneserOp 2 v = (-2) • v`,
`inclOpAdj 1 2 (inclOp 1 2 v) = 3 • v`, and `inclOpAdj 0 2 (inclOp 0 2 v) = 0`. -/
theorem kneserOp_inclOpAdj_witness_fin_five :
    ∃ v : Space (Fin 5) 2, v ≠ 0 ∧ v ∈ harmonicSubspace (Fin 5) 2 1 ∧
      kneserOp 2 v = (-2 : ℝ) • v ∧
      inclOpAdj 1 2 (inclOp 1 2 v) = (3 : ℝ) • v ∧
      inclOpAdj 0 2 (inclOp 0 2 v) = 0 := by
  refine ⟨finFiveWitness, ?_, finFiveWitness_mem, ?_, ?_, ?_⟩
  · intro h0
    have h1 := finFiveWitness_eval
    rw [h0] at h1
    norm_num at h1
  · have h := kneserOp_apply_of_mem_harmonicSubspace (k := 2) (i := 1)
      (by decide) (by simp) (by decide) finFiveWitness_mem
    rw [Fintype.card_fin] at h
    norm_num [neg_smul] at h ⊢
    exact h
  · have h := inclOpAdj_comp_inclOp_apply_of_mem_harmonicSubspace (k := 2) (i := 1) (j := 1)
      (by simp) le_rfl (by decide) finFiveWitness_mem
    rw [Fintype.card_fin] at h
    norm_num at h ⊢
    exact h
  · exact inclOpAdj_comp_inclOp_eq_zero_of_lt (by decide) (by decide) finFiveWitness_mem

end Johnson
