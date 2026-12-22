/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import TauCeti.Topology.Order.DecreasingRearrangement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Compressible Signal Approximation and Restricted Isometry Energy Bounds

This module extends `PaperLib.Statistics.HighDimensional.RestrictedIsometry` with Euclidean
optimality of best $s$-term coordinate approximations, support-restricted Gram lower and
cross-support norm bounds, Needell–Tropp's shelling energy inequality for arbitrary vectors under
the Restricted Isometry Property, column norm bounds, and power-law compressible vector tail
estimates on arbitrary finite index types:

1. **Euclidean optimality of best $s$-term approximation**: top-magnitude support dominance in
   $\ell_2$ (`Matrix.vecL2Norm_le_of_isTopMagnitudeSupport`), $\ell_2$ optimality of
   `Matrix.bestSparseApprox` over $s$-sparse vectors
   (`Matrix.vecL2Norm_sub_bestSparseApprox_le_sparse`), and support-restriction identities
   for `Matrix.sparseSupport (Matrix.bestSparseApprox s v)`.
2. **Restricted Gram and shelling energy bounds**: disjoint-support restricted Gram operator bound
   (`Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_gram_le_of_disjoint`), restricted Gram lower
   bound (`Matrix.IsRestrictedIsometry.lower_bound_vecL2Norm_vecRestrict_gram`), column norm bounds
   (`Matrix.IsRestrictedIsometry.col_vecL2NormSq_bounds`), and Needell–Tropp's arbitrary-vector
   energy inequality (`Matrix.IsRestrictedIsometry.vecL2Norm_mulVec_le_shelling`).
3. **Power-law compressible vectors**: `Matrix.IsPowerLawCompressible` defined via
   `TauCeti.decreasingRearrangement` of coordinate magnitudes, monotonicity and zero-magnitude
   properties, nontrivial witnesses on `Fin 2`, and the sharp $\ell_1$ tail approximation bound
   (`Matrix.vecL1Norm_sub_bestSparseApprox_le_of_isPowerLawCompressible`).

All results are proved under standard Lean axioms.

## Main definitions

- `Matrix.IsPowerLawCompressible`: $p$-power-law compressibility of a vector via the decreasing
  rearrangement of its coordinate magnitudes.

## Main results

- `Matrix.vecL2Norm_le_of_isTopMagnitudeSupport`,
  `Matrix.vecL2Norm_sub_bestSparseApprox_le_sparse`,
  `Matrix.vecRestrict_sparseSupport_bestSparseApprox`,
  `Matrix.card_sparseSupport_bestSparseApprox_le`,
  `Matrix.vecL2Norm_vecRestrict_le_sparseSupport_bestSparseApprox`.
- `Matrix.IsRestrictedIsometry.vecL2Norm_vecRestrict_gram_le_of_disjoint`,
  `Matrix.IsRestrictedIsometry.lower_bound_vecL2Norm_vecRestrict_gram`,
  `Matrix.IsRestrictedIsometry.col_vecL2NormSq_bounds`,
  `Matrix.IsRestrictedIsometry.vecL2Norm_mulVec_le_shelling`.
- `Matrix.isPowerLawCompressible_zero`,
  `Matrix.IsPowerLawCompressible.eq_zero_of_zero`,
  `Matrix.IsPowerLawCompressible.mono`,
  `Matrix.vecL1Norm_sub_bestSparseApprox_le_of_isPowerLawCompressible`.

## References

- D. Needell and J. A. Tropp, *CoSaMP: Iterative signal recovery from incomplete and inaccurate
  samples*, Appl. Comput. Harmon. Anal. **26** (2009), no. 3, 301–321,
  doi:10.1016/j.acha.2008.07.002.
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*,
  Appl. Numer. Harmon. Anal., Birkhäuser/Springer, New York, 2013,
  doi:10.1007/978-0-8176-4948-7.
- M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*,
  Cambridge Ser. Stat. Probab. Math. **48**, Cambridge University Press, 2019,
  doi:10.1017/9781108627771.
- E. J. Candès, *The restricted isometry property and its implications for compressed sensing*,
  C. R. Math. Acad. Sci. Paris **346** (2008), no. 9–10, 589–592,
  doi:10.1016/j.crma.2008.03.014.
- M. A. Davenport and M. B. Wakin, *Analysis of Orthogonal Matching Pursuit Using the Restricted
  Isometry Property*, IEEE Trans. Inform. Theory **56** (2010), no. 9, 4395–4401,
  doi:10.1109/TIT.2010.2054653.
* Cameron R. Wolfe, Anastasios Kyrillidis, *i-SpaSP: Structured Neural Pruning via Sparse Signal
  Recovery*, arXiv:2112.04905 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Euclidean optimality of best $s$-term coordinate approximations -/

section BestSparseApproxL2

variable {n : Type*} [Fintype n]

private lemma sum_sq_le_of_isTopMagnitudeSupport {s : ℕ} {v : n → ℝ}
    {S : Finset n} (hS : IsTopMagnitudeSupport s v S) {T : Finset n} (hT : T.card ≤ s) :
    (∑ j ∈ T, v j ^ 2) ≤ ∑ i ∈ S, v i ^ 2 := by
  classical
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  have hT_le_S : T.card ≤ S.card := hScard ▸ le_min hT (Finset.card_le_univ T)
  have hcard_sdiff : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm S T] at h2
    omega
  have hsdiff_le : (∑ i' ∈ T \ S, v i' ^ 2) ≤ ∑ i ∈ S \ T, v i ^ 2 := by
    by_cases hemp : (T \ S) = ∅
    · rw [hemp, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (T \ S) (fun i' ↦ v i' ^ 2)
      (Finset.ne_empty_iff_nonempty.mp hemp)
    refine ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
      (nsmul_le_nsmul_left (sq_nonneg (v i₀)) hcard_sdiff)).trans ?_
    refine Finset.card_nsmul_le_sum (S \ T) (fun i ↦ v i ^ 2) (v i₀ ^ 2) fun i hi ↦ ?_
    have habs := hSmax i (Finset.mem_sdiff.mp hi).1 i₀ (Finset.mem_sdiff.mp hi₀).2
    rw [← sq_abs (v i₀), ← sq_abs (v i)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T S) (f := fun i ↦ v i ^ 2)).symm
  have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter S T) (f := fun i ↦ v i ^ 2)).symm
  rw [Finset.sdiff_union_inter] at h1 h2
  rw [Finset.inter_comm S T] at h2
  linarith

/-- Any coordinate subset $T$ of cardinality at most $s$ carries no more Euclidean norm of $v$
than a top-magnitude support $S$ of level $s$. -/
theorem vecL2Norm_le_of_isTopMagnitudeSupport [DecidableEq n] {s : ℕ} {v : n → ℝ}
    {S : Finset n} (hS : IsTopMagnitudeSupport s v S) {T : Finset n} (hT : T.card ≤ s) :
    vecL2Norm (vecRestrict T v) ≤ vecL2Norm (vecRestrict S v) := by
  rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict]
  exact Real.sqrt_le_sqrt (sum_sq_le_of_isTopMagnitudeSupport hS hT)

/-- Euclidean optimality of `Matrix.bestSparseApprox`: for every $s$-sparse vector $w$,
$\|v - v_s\|_2 \le \|v - w\|_2$. -/
theorem vecL2Norm_sub_bestSparseApprox_le_sparse [DecidableEq n] {s : ℕ}
    (v : n → ℝ) {w : n → ℝ} (hw : IsSparseVec s w) :
    vecL2Norm (v - bestSparseApprox s v) ≤ vecL2Norm (v - w) := by
  obtain ⟨T, hT, hw0⟩ := hw
  have hS := Classical.choose_spec (exists_isTopMagnitudeSupport s v)
  set S : Finset n := Classical.choose (exists_isTopMagnitudeSupport s v)
  have hsubS : v - bestSparseApprox s v = vecRestrict Sᶜ v := by
    rw [bestSparseApprox_def]
    ext j
    simp only [Pi.sub_apply, vecRestrict_apply, Finset.mem_compl]
    split_ifs <;> ring
  have hcompl_le : vecL2NormSq (vecRestrict Tᶜ v) ≤ vecL2NormSq (v - w) := by
    rw [vecL2NormSq_vecRestrict, vecL2NormSq_def]
    calc ∑ j ∈ Tᶜ, v j ^ 2
      _ = ∑ j ∈ Tᶜ, (v j - w j) ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hw0 j (Finset.mem_compl.mp hj), sub_zero]
      _ ≤ ∑ j : n, (v - w) j ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg ((v - w) j)
  have hS_compl : vecL2NormSq (vecRestrict Sᶜ v) ≤ vecL2NormSq (vecRestrict Tᶜ v) := by
    have h1 := vecL2NormSq_vecRestrict_add_compl S v
    have h2 := vecL2NormSq_vecRestrict_add_compl T v
    have hST := sum_sq_le_of_isTopMagnitudeSupport hS hT
    rw [← vecL2NormSq_vecRestrict, ← vecL2NormSq_vecRestrict] at hST
    linarith
  rw [hsubS, vecL2Norm_def, vecL2Norm_def]
  exact Real.sqrt_le_sqrt (hS_compl.trans hcompl_le)

/-- Restricting $v$ to the nonzero support of its best $s$-term approximation recovers
`Matrix.bestSparseApprox s v`. -/
@[simp]
theorem vecRestrict_sparseSupport_bestSparseApprox [DecidableEq n] (s : ℕ) (v : n → ℝ) :
    vecRestrict (sparseSupport (bestSparseApprox s v)) v = bestSparseApprox s v := by
  ext j
  rw [vecRestrict_apply]
  by_cases hm : j ∈ sparseSupport (bestSparseApprox s v)
  · simp only [hm, ↓reduceIte]
    have hne : bestSparseApprox s v j ≠ 0 := mem_sparseSupport_iff.mp hm
    rw [bestSparseApprox_def, vecRestrict_apply] at hne ⊢
    by_cases hj : j ∈ Classical.choose (exists_isTopMagnitudeSupport s v)
    · simp [hj]
    · simp [hj] at hne
  · simp only [hm, ↓reduceIte]
    exact (not_not.mp (mt mem_sparseSupport_iff.mpr hm)).symm

/-- The nonzero support of `Matrix.bestSparseApprox s v` has cardinality at most $s$. -/
theorem card_sparseSupport_bestSparseApprox_le [DecidableEq n] (s : ℕ) (v : n → ℝ) :
    (sparseSupport (bestSparseApprox s v)).card ≤ s :=
  isSparseVec_iff_card_sparseSupport_le.mp (isSparseVec_bestSparseApprox s v)

/-- Any coordinate subset $T$ of cardinality at most $s$ has Euclidean norm at most that on the
nonzero support of `Matrix.bestSparseApprox s v`. -/
theorem vecL2Norm_vecRestrict_le_sparseSupport_bestSparseApprox [DecidableEq n] {s : ℕ}
    (v : n → ℝ) {T : Finset n} (hT : T.card ≤ s) :
    vecL2Norm (vecRestrict T v) ≤
      vecL2Norm (vecRestrict (sparseSupport (bestSparseApprox s v)) v) := by
  rw [vecRestrict_sparseSupport_bestSparseApprox, bestSparseApprox_def]
  exact vecL2Norm_le_of_isTopMagnitudeSupport
    (Classical.choose_spec (exists_isTopMagnitudeSupport s v)) hT

end BestSparseApproxL2

/-! ### 2. Restricted Gram bounds and Needell–Tropp shelling energy inequality -/

section ShellingAndGram

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Disjoint-support restricted Gram operator bound: if $A$ satisfies RIP of order $r$ with
constant $\delta$, $I$ and $J$ are disjoint with $|I \cup J| \le r$, and $u$ vanishes outside $J$,
then $\|(A^\top A u)_I\|_2 \le \delta \|u\|_2$. -/
theorem IsRestrictedIsometry.vecL2Norm_vecRestrict_gram_le_of_disjoint [DecidableEq n]
    {A : Matrix m n ℝ} {r : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry r δ)
    {I J : Finset n} (hdisj : Disjoint I J) (hcard : (I ∪ J).card ≤ r)
    {u : n → ℝ} (hu : ∀ j ∉ J, u j = 0) :
    vecL2Norm (vecRestrict I (Aᵀ *ᵥ (A *ᵥ u))) ≤ δ * vecL2Norm u := by
  set w : n → ℝ := vecRestrict I (Aᵀ *ᵥ (A *ᵥ u))
  have hw : ∀ j ∉ I, w j = 0 := fun j hj ↦ by simp [w, hj]
  have hsq : vecL2NormSq w = dotProduct (A *ᵥ w) (A *ᵥ u) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      vecL2NormSq_eq_dotProduct, dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ I <;> simp [w, hj]
  have hineq : (vecL2Norm w) ^ 2 ≤ (δ * vecL2Norm u) * vecL2Norm w := calc
    (vecL2Norm w) ^ 2 = dotProduct (A *ᵥ w) (A *ᵥ u) := by rw [sq_vecL2Norm, hsq]
    _ ≤ |dotProduct (A *ᵥ w) (A *ᵥ u)| := le_abs_self _
    _ ≤ δ * vecL2Norm w * vecL2Norm u :=
        hA.abs_dotProduct_mulVec_le_of_disjoint hdisj hcard hw hu
    _ = (δ * vecL2Norm u) * vecL2Norm w := by ring
  rcases eq_or_lt_of_le (vecL2Norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0]
    exact mul_nonneg hA.delta_nonneg (vecL2Norm_nonneg u)
  · nlinarith

/-- Support-restricted Gram lower bound: if $A$ satisfies RIP of order $r$ with constant $\delta$,
$|J| \le r$, and $u$ vanishes outside $J$, then $(1 - \delta)\|u\|_2 \le \|(A^\top A u)_J\|_2$. -/
theorem IsRestrictedIsometry.lower_bound_vecL2Norm_vecRestrict_gram [DecidableEq n]
    {A : Matrix m n ℝ} {r : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry r δ)
    {J : Finset n} (hJ : J.card ≤ r) {u : n → ℝ} (hu : ∀ j ∉ J, u j = 0) :
    (1 - δ) * vecL2Norm u ≤ vecL2Norm (vecRestrict J (Aᵀ *ᵥ (A *ᵥ u))) := by
  have hpert := hA.vecL2Norm_vecRestrict_gram_sub_le hJ hu
  set w : n → ℝ := vecRestrict J (Aᵀ *ᵥ (A *ᵥ u))
  have htri : vecL2Norm u ≤ vecL2Norm w + vecL2Norm (w - u) := by
    have heq : u = w - (w - u) := by ext j; simp
    calc vecL2Norm u
      _ = vecL2Norm (w - (w - u)) := congrArg vecL2Norm heq
      _ ≤ vecL2Norm w + vecL2Norm (w - u) := vecL2Norm_sub_le w (w - u)
  linarith

/-- Under RIP of positive order $r \ge 1$ with constant $\delta$, every column of $A$ has squared
Euclidean norm in $[1 - \delta, 1 + \delta]$. -/
theorem IsRestrictedIsometry.col_vecL2NormSq_bounds {A : Matrix m n ℝ} {r : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry r δ) (hr : 0 < r) (j : n) :
    1 - δ ≤ vecL2NormSq (A.col j) ∧ vecL2NormSq (A.col j) ≤ 1 + δ := by
  classical
  set e : n → ℝ := Pi.single j 1
  have he_sp : IsSparseVec r e :=
    ⟨{j}, by rw [Finset.card_singleton]; exact hr,
      fun k hk ↦ Pi.single_eq_of_ne (Finset.notMem_singleton.mp hk) 1⟩
  have he_norm : vecL2NormSq e = 1 := by
    rw [vecL2NormSq_def, Finset.sum_eq_single j]
    · simp [e]
    · intro k _ hk; simp [e, Pi.single_eq_of_ne hk]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hmul : A *ᵥ e = A.col j := by
    ext i
    simp [e, mulVec, col_apply]
  have hlow := hA.lower_bound he_sp
  have hupp := hA.upper_bound he_sp
  rw [hmul, he_norm, mul_one] at hlow hupp
  exact ⟨hlow, hupp⟩

end ShellingAndGram

section ShellingEnergy

private lemma exists_top_subset_in_finset {n : Type*} [DecidableEq n] (r : ℕ) (u : n → ℝ)
    (R : Finset n) :
    ∃ B : Finset n, B ⊆ R ∧ B.card = min r R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |u j| ≤ |u i| := by
  obtain ⟨S, hS⟩ := exists_isTopMagnitudeSupport r (fun i : R ↦ u i.val)
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  refine ⟨S.map (Function.Embedding.subtype _), fun x hx ↦ ?_, ?_, fun i hi j hj ↦ ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact a.property
  · rw [Finset.card_map, hScard, Fintype.card_coe]
  · rcases Finset.mem_map.mp hi with ⟨a, haS, rfl⟩
    rcases Finset.mem_sdiff.mp hj with ⟨hjR, hjB⟩
    exact hSmax a haS ⟨j, hjR⟩ fun hm ↦ hjB (Finset.mem_map.mpr ⟨⟨j, hjR⟩, hm, rfl⟩)

private lemma vecRestrict_list_sum_apply' {n : Type*} [DecidableEq n] (u : n → ℝ) :
    ∀ L : List (Finset n), L.Pairwise Disjoint → ∀ j : n,
      (L.map (fun B ↦ vecRestrict B u)).sum j = if ∃ B ∈ L, j ∈ B then u j else 0
  | [], _, j => by simp
  | B :: rest, hpair, j => by
      rw [List.pairwise_cons] at hpair
      rw [List.map_cons, List.sum_cons, Pi.add_apply, vecRestrict_apply,
        vecRestrict_list_sum_apply' u rest hpair.2 j]
      by_cases hjB : j ∈ B
      · have hnot : ¬ ∃ B' ∈ rest, j ∈ B' := fun ⟨B', hB', hjB'⟩ ↦
          Finset.disjoint_left.mp (hpair.1 B' hB') hjB hjB'
        simp [hjB, hnot]
      · simp [hjB]

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma exists_shelling_blocks [DecidableEq n] {r : ℕ} (hr : 0 < r)
    (u : n → ℝ) (R : Finset n) :
    ∃ L : List (Finset n),
      (∀ B ∈ L, B ⊆ R ∧ B.card ≤ r) ∧
      L.Pairwise Disjoint ∧
      (∀ j ∈ R, ∃ B ∈ L, j ∈ B) ∧
      (L.tail.map fun B ↦ vecL2Norm (vecRestrict B u)).sum ≤
        vecL1NormOn R u / Real.sqrt r := by
  induction hcard : R.card using Nat.strong_induction_on generalizing R with
  | ind k ih =>
      -- Step 1: handle empty set and single-block base cases.
      by_cases hR : R = ∅
      · exact ⟨[], by simp [hR], List.Pairwise.nil, by simp [hR], by simp [hR]⟩
      by_cases hle : R.card ≤ r
      · refine ⟨[R], fun B hB ↦ ?_, List.pairwise_singleton _ _,
          fun j hj ↦ ⟨R, by simp, hj⟩,
          div_nonneg (vecL1NormOn_nonneg R u) (Real.sqrt_nonneg _)⟩
        rw [List.mem_singleton.mp hB]
        exact ⟨Finset.Subset.rfl, hle⟩
      -- Step 2: peel off a top-magnitude r-block B₁ and recurse on R \ B₁.
      have hlt : r < R.card := Nat.lt_of_not_ge hle
      obtain ⟨B₁, hB₁_sub, hB₁_card, hB₁_max⟩ := exists_top_subset_in_finset r u R
      have hB₁_eq : B₁.card = r := by rw [hB₁_card, min_eq_left hlt.le]
      set R' : Finset n := R \ B₁
      have hR'_card : R'.card < k := by
        rw [← hcard, Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega
      have hR'_ne : R'.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₁_sub, hB₁_eq]; omega)
      obtain ⟨L', hL'_sub, hL'_disj, hL'_cov, hL'_sum⟩ := ih R'.card hR'_card R' rfl
      cases L' with
      | nil =>
          obtain ⟨j₀, hj₀⟩ := hR'_ne
          rcases hL'_cov j₀ hj₀ with ⟨_, hmem, _⟩
          exact (List.not_mem_nil hmem).elim
      | cons B₂ rest =>
          -- Step 3: bound ‖u_{B₂}‖₂ by ‖u_{B₁}‖₁ / √r and telescope the tail sum.
          have hB₂_sub : B₂ ⊆ R' := (hL'_sub B₂ (List.mem_cons_self ..)).1
          have hB₂_card : B₂.card ≤ r := (hL'_sub B₂ (List.mem_cons_self ..)).2
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
          have hB₂_le : vecL2Norm (vecRestrict B₂ u) ≤ vecL1NormOn B₁ u / Real.sqrt r := by
            have hpt : ∀ j ∈ B₂, |u j| ≤ vecL1NormOn B₁ u / r := fun j hj ↦ by
              rw [le_div_iff₀ hr_pos]
              have hsum := Finset.card_nsmul_le_sum B₁ (fun i ↦ |u i|) |u j| fun i hi ↦
                hB₁_max i hi j (hB₂_sub hj)
              simp only [nsmul_eq_mul, hB₁_eq] at hsum
              rw [vecL1NormOn_def]
              linarith
            have hsq : vecL2NormSq (vecRestrict B₂ u) ≤
                (vecL1NormOn B₁ u / Real.sqrt r) ^ 2 := by
              rw [vecL2NormSq_vecRestrict, div_pow, Real.sq_sqrt hr_pos.le]
              calc ∑ j ∈ B₂, u j ^ 2
                _ ≤ ∑ _j ∈ B₂, (vecL1NormOn B₁ u / r) ^ 2 :=
                    Finset.sum_le_sum fun j hj ↦ by
                      rw [← sq_abs (u j)]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hpt j hj) 2
                _ = B₂.card * (vecL1NormOn B₁ u / r) ^ 2 := by simp
                _ ≤ r * (vecL1NormOn B₁ u / r) ^ 2 :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB₂_card) (sq_nonneg _)
                _ = (vecL1NormOn B₁ u) ^ 2 / r := by field_simp [hr_pos.ne']
            rw [vecL2Norm_def]
            exact (Real.sqrt_le_sqrt hsq).trans_eq
              (Real.sqrt_sq (div_nonneg (vecL1NormOn_nonneg B₁ u) (Real.sqrt_nonneg _)))
          refine ⟨B₁ :: B₂ :: rest, ?_, ?_, ?_, ?_⟩
          · intro B hB
            rcases List.mem_cons.mp hB with rfl | hB'
            · exact ⟨hB₁_sub, hB₁_eq.le⟩
            · exact ⟨(hL'_sub B hB').1.trans Finset.sdiff_subset, (hL'_sub B hB').2⟩
          · refine List.pairwise_cons.mpr ⟨fun B hB ↦ ?_, hL'_disj⟩
            exact Finset.disjoint_left.mpr fun j hjB₁ hjB ↦
              (Finset.mem_sdiff.mp ((hL'_sub B hB).1 hjB)).2 hjB₁
          · intro j hj
            by_cases hjB₁ : j ∈ B₁
            · exact ⟨B₁, List.mem_cons_self .., hjB₁⟩
            · obtain ⟨B, hB, hjB⟩ := hL'_cov j (Finset.mem_sdiff.mpr ⟨hj, hjB₁⟩)
              exact ⟨B, List.mem_cons_of_mem _ hB, hjB⟩
          · have hsplit : vecL1NormOn B₁ u + vecL1NormOn R' u = vecL1NormOn R u := by
              rw [vecL1NormOn_def, vecL1NormOn_def, vecL1NormOn_def,
                ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB₁_sub]
            rw [List.tail_cons, List.map_cons, List.sum_cons]
            rw [List.tail_cons] at hL'_sum
            exact (add_le_add hB₂_le hL'_sum).trans_eq (by rw [← add_div, hsplit])

private lemma vecL2Norm_mulVec_list_sum_le {A : Matrix m n ℝ} {r : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry r δ) :
    ∀ L : List (n → ℝ), (∀ x ∈ L, IsSparseVec r x) →
      vecL2Norm (A *ᵥ L.sum) ≤ Real.sqrt (1 + δ) * (L.map vecL2Norm).sum
  | [], _ => by simp
  | x :: xs, hsp => by
      rw [List.sum_cons, mulVec_add, List.map_cons, List.sum_cons, mul_add]
      refine (vecL2Norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact hA.vecL2Norm_mulVec_le (hsp x (List.mem_cons_self ..))
      · exact vecL2Norm_mulVec_list_sum_le hA xs fun y hy ↦ hsp y (List.mem_cons_of_mem _ hy)

/-- Needell–Tropp shelling energy bound: if $A \in \mathbb{R}^{m \times n}$ satisfies the
Restricted Isometry Property of positive order $r \ge 1$ with constant $\delta$, then every vector
$u \in \mathbb{R}^n$ satisfies
$\|A u\|_2 \le \sqrt{1 + \delta}\bigl(\|u\|_2 + \|u\|_1 / \sqrt{r}\bigr)$. -/
theorem IsRestrictedIsometry.vecL2Norm_mulVec_le_shelling
    {A : Matrix m n ℝ} {r : ℕ} {δ : ℝ} (hA : A.IsRestrictedIsometry r δ) (hr : 0 < r)
    (u : n → ℝ) :
    vecL2Norm (A *ᵥ u) ≤ Real.sqrt (1 + δ) * (vecL2Norm u + vecL1Norm u / Real.sqrt r) := by
  classical
  obtain ⟨L, hL_sub, hL_disj, hL_cov, hL_sum⟩ := exists_shelling_blocks hr u Finset.univ
  have hu_eq : u = (L.map fun B ↦ vecRestrict B u).sum := by
    ext j
    rw [vecRestrict_list_sum_apply' u L hL_disj j]
    simp [hL_cov j (Finset.mem_univ j)]
  have hsp : ∀ x ∈ L.map (fun B ↦ vecRestrict B u), IsSparseVec r x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨B, hB, rfl⟩
    exact (isSparseVec_vecRestrict B u).mono (hL_sub B hB).2
  have hsum_le : ((L.map fun B ↦ vecRestrict B u).map vecL2Norm).sum ≤
      vecL2Norm u + vecL1Norm u / Real.sqrt r := by
    rw [List.map_map]
    cases L with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        exact add_nonneg (vecL2Norm_nonneg u)
          (div_nonneg (vecL1Norm_nonneg u) (Real.sqrt_nonneg _))
    | cons B₀ rest =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        simp only [List.tail_cons, vecL1NormOn_univ] at hL_sum
        exact add_le_add (vecL2Norm_vecRestrict_le B₀ u) hL_sum
  calc vecL2Norm (A *ᵥ u)
    _ = vecL2Norm (A *ᵥ (L.map fun B ↦ vecRestrict B u).sum) := by rw [← hu_eq]
    _ ≤ Real.sqrt (1 + δ) * ((L.map fun B ↦ vecRestrict B u).map vecL2Norm).sum :=
        vecL2Norm_mulVec_list_sum_le hA _ hsp
    _ ≤ Real.sqrt (1 + δ) * (vecL2Norm u + vecL1Norm u / Real.sqrt r) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)

end ShellingEnergy

/-! ### 3. Power-law compressible vectors and sharp $\ell_1$ tail approximation -/

section PowerLawCompressible

private lemma bddAbove_range_abs {n : Type*} [Finite n] (v : n → ℝ) :
    BddAbove (Set.range fun j : n ↦ |v j|) :=
  (Set.finite_range _).bddAbove

private lemma rpow_term_le_antideriv_diff {q : ℝ} (hq : 1 < q) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-q) ≤
      (((m : ℝ) ^ (1 - q)) - ((m + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1) := by
  set a : ℝ := (m : ℝ)
  set b : ℝ := ((m + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a < b := by
    simp only [a, b, Nat.cast_add, Nat.cast_one]
    linarith
  have hq_pos : 0 < q - 1 := sub_pos.mpr hq
  set f : ℝ → ℝ := fun x ↦ -(x ^ (1 - q)) / (q - 1)
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (x ^ (-q)) x := fun x hx ↦ by
    have hx_pos : 0 < x := ha_pos.trans hx.1
    have hd := (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne') (p := 1 - q)).neg.div_const (q - 1)
    convert hd using 1
    have hsub : 1 - q - 1 = -q := by ring
    rw [hsub]
    field_simp [hq_pos.ne']
    ring
  have hcont : ContinuousOn f (Set.Icc a b) := by
    intro x hx
    have hx_pos : 0 < x := ha_pos.trans_le hx.1
    exact (((Real.continuousAt_rpow_const x (1 - q) (Or.inl hx_pos.ne')).neg).div_const
      (q - 1)).continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x ^ (-q)) hab hcont hderiv
  have hba : b - a = 1 := by
    simp only [a, b, Nat.cast_add, Nat.cast_one]
    ring
  rw [hba, div_one] at hslope
  have hc_pos : 0 < c := ha_pos.trans hc.1
  have hb_le_c : b ^ (-q) ≤ c ^ (-q) := by
    rw [Real.rpow_neg hc_pos.le, Real.rpow_neg (ha_pos.trans hab).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos q)
      (Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith))
  have hfdiff : f b - f a = (a ^ (1 - q) - b ^ (1 - q)) / (q - 1) := by
    simp only [f]
    ring
  linarith

private lemma sum_rpow_tail_le {q : ℝ} (hq : 1 < q) {s : ℕ} (hs : 0 < s) :
    ∀ K : ℕ, (∑ t ∈ Finset.range K, (1 : ℝ) / ((s + t + 1 : ℕ) : ℝ) ^ q) ≤
      (s : ℝ) ^ (1 - q) / (q - 1)
  | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty]
      exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _) (by linarith)
  | K + 1 => by
      have hstep : ∀ t : ℕ, (1 : ℝ) / ((s + t + 1 : ℕ) : ℝ) ^ q ≤
          (((s + t : ℕ) : ℝ) ^ (1 - q) - ((s + t + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1) := by
        intro t
        have hm : 1 ≤ s + t := by omega
        have hpos : (0 : ℝ) < ((s + t + 1 : ℕ) : ℝ) := by positivity
        rw [one_div, ← Real.rpow_neg hpos.le]
        exact rpow_term_le_antideriv_diff hq hm
      have htel : ∀ M : ℕ,
          (∑ t ∈ Finset.range M,
            (((s + t : ℕ) : ℝ) ^ (1 - q) - ((s + t + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1)) =
          ((s : ℝ) ^ (1 - q) - ((s + M : ℕ) : ℝ) ^ (1 - q)) / (q - 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ, ih]
            have hcast : ((s + (M + 1) : ℕ) : ℝ) = ((s + M + 1 : ℕ) : ℝ) := by ring_nf
            rw [hcast]
            ring
      calc ∑ t ∈ Finset.range (K + 1), (1 : ℝ) / ((s + t + 1 : ℕ) : ℝ) ^ q
        _ ≤ ∑ t ∈ Finset.range (K + 1),
              (((s + t : ℕ) : ℝ) ^ (1 - q) - ((s + t + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1) :=
            Finset.sum_le_sum fun t _ ↦ hstep t
        _ = ((s : ℝ) ^ (1 - q) - ((s + (K + 1) : ℕ) : ℝ) ^ (1 - q)) / (q - 1) := htel (K + 1)
        _ ≤ (s : ℝ) ^ (1 - q) / (q - 1) := by
            have hnonneg : 0 ≤ ((s + (K + 1) : ℕ) : ℝ) ^ (1 - q) :=
              Real.rpow_nonneg (Nat.cast_nonneg _) _
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)

private lemma sum_compl_le_sum_decreasingRearrangement {n : Type*} [Finite n] {s : ℕ}
    {v : n → ℝ} {S : Finset n} (hS_card : S.card = s)
    (hSmax : ∀ i ∈ S, ∀ j ∉ S, |v j| ≤ |v i|) :
    ∀ (U : Finset n), Disjoint S U →
      (∑ j ∈ U, |v j|) ≤
        ∑ t ∈ Finset.range U.card, TauCeti.decreasingRearrangement (fun i ↦ |v i|) (s + t) := by
  classical
  intro U
  induction hk : U.card generalizing U with
  | zero =>
      intro _
      rw [Finset.card_eq_zero.mp hk]
      simp
  | succ k ih =>
      intro hdisj
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image U (fun j ↦ |v j|) hne
      set U' : Finset n := U.erase j₀
      have hU'_card : U'.card = k := by rw [Finset.card_erase_of_mem hj₀, hk]; omega
      have hdisj' : Disjoint S U' := hdisj.mono_right (Finset.erase_subset j₀ U)
      have hj₀_bound : |v j₀| ≤ TauCeti.decreasingRearrangement (fun i ↦ |v i|) (s + k) := by
        have hcard_union : (S ∪ U).card = (s + k) + 1 := by
          rw [Finset.card_union_of_disjoint hdisj, hS_card, hk]
          omega
        refine TauCeti.le_decreasingRearrangement (bddAbove_range_abs v) hcard_union fun x hx ↦ ?_
        rcases Finset.mem_union.mp hx with hxS | hxU
        · exact hSmax x hxS j₀ (Finset.disjoint_right.mp hdisj hj₀)
        · exact hmin x hxU
      rw [← Finset.add_sum_erase U (fun j ↦ |v j|) hj₀, Finset.sum_range_succ, add_comm]
      exact add_le_add (ih U' hU'_card hdisj') hj₀_bound

variable {n : Type*} [Fintype n]

/-- A vector $v \in \mathbb{R}^n$ is $p$-power-law compressible with magnitude $R \ge 0$ if its
decreasing magnitude rearrangement satisfies $|v|_{(k+1)} \le R / (k + 1)^{1/p}$ for every
$0 \le k < |n|$. -/
def IsPowerLawCompressible (p R : ℝ) (v : n → ℝ) : Prop :=
  0 ≤ R ∧ ∀ k : ℕ, k < Fintype.card n →
    TauCeti.decreasingRearrangement (fun j ↦ |v j|) k ≤ R / ((k + 1 : ℕ) : ℝ) ^ (1 / p)

/-- Definitional unfolding of `Matrix.IsPowerLawCompressible`. -/
lemma isPowerLawCompressible_def (p R : ℝ) (v : n → ℝ) :
    IsPowerLawCompressible p R v =
      (0 ≤ R ∧ ∀ k : ℕ, k < Fintype.card n →
        TauCeti.decreasingRearrangement (fun j ↦ |v j|) k ≤
          R / ((k + 1 : ℕ) : ℝ) ^ (1 / p)) := by rfl

/-- Characterization of `Matrix.IsPowerLawCompressible`. -/
@[simp]
lemma isPowerLawCompressible_iff {p R : ℝ} {v : n → ℝ} :
    IsPowerLawCompressible p R v ↔
      0 ≤ R ∧ ∀ k : ℕ, k < Fintype.card n →
        TauCeti.decreasingRearrangement (fun j ↦ |v j|) k ≤
          R / ((k + 1 : ℕ) : ℝ) ^ (1 / p) := by rfl

/-- The magnitude parameter $R$ of a power-law compressible vector is nonnegative. -/
lemma IsPowerLawCompressible.nonneg {p R : ℝ} {v : n → ℝ}
    (h : IsPowerLawCompressible p R v) : 0 ≤ R := h.1

/-- The zero vector is $p$-power-law compressible with any nonnegative magnitude $R \ge 0$. -/
theorem isPowerLawCompressible_zero (p : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IsPowerLawCompressible p R (0 : n → ℝ) := by
  refine ⟨hR, fun k _ ↦ ?_⟩
  have hzero : (fun j : n ↦ |(0 : n → ℝ) j|) = 0 := by ext j; simp
  rw [hzero, TauCeti.decreasingRearrangement_zero]
  exact div_nonneg hR (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- If $v \in \mathbb{R}^n$ is $p$-power-law compressible with magnitude $R = 0$, then $v = 0$. -/
theorem IsPowerLawCompressible.eq_zero_of_zero {p : ℝ} {v : n → ℝ}
    (h : IsPowerLawCompressible p 0 v) : v = 0 := by
  ext j
  have hcard : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨j⟩
  have hk := h.2 0 hcard
  rw [zero_div] at hk
  have hle : |v j| ≤ TauCeti.decreasingRearrangement (fun i ↦ |v i|) 0 :=
    TauCeti.le_decreasingRearrangement (bddAbove_range_abs v) (s := {j}) (by simp)
      (fun i hi ↦ by rw [Finset.mem_singleton.mp hi])
  exact abs_nonpos_iff.mp (hle.trans hk)

/-- Monotonicity of `Matrix.IsPowerLawCompressible` in both $p > 0$ and $R$. -/
theorem IsPowerLawCompressible.mono {p₁ p₂ R₁ R₂ : ℝ} {v : n → ℝ}
    (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) (hR : R₁ ≤ R₂) (h : IsPowerLawCompressible p₁ R₁ v) :
    IsPowerLawCompressible p₂ R₂ v := by
  refine ⟨h.1.trans hR, fun k hk ↦ (h.2 k hk).trans ?_⟩
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hpow : (((k + 1 : ℕ) : ℝ)) ^ (1 / p₂) ≤ (((k + 1 : ℕ) : ℝ)) ^ (1 / p₁) :=
    Real.rpow_le_rpow_of_exponent_le hk1 (one_div_le_one_div_of_le hp₁ hp)
  have hpos₂ : 0 < (((k + 1 : ℕ) : ℝ)) ^ (1 / p₂) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hnonneg₁ : 0 ≤ (((k + 1 : ℕ) : ℝ)) ^ (1 / p₁) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc R₁ / ((k + 1 : ℕ) : ℝ) ^ (1 / p₁)
    _ ≤ R₂ / ((k + 1 : ℕ) : ℝ) ^ (1 / p₁) := div_le_div_of_nonneg_right hR hnonneg₁
    _ ≤ R₂ / ((k + 1 : ℕ) : ℝ) ^ (1 / p₂) :=
        div_le_div_of_nonneg_left (h.1.trans hR) hpos₂ hpow

/-- Non-vacuity and sharpness on `Fin 2`: $(2, 1/2)$ is $(1/2)$-compressible with $R = 2$, while
$(2, 1)$ is not $(1/2)$-compressible with $R = 2$. -/
theorem exists_isPowerLawCompressible_and_not_fin2 :
    (∃ v : Fin 2 → ℝ, IsPowerLawCompressible (1 / 2) 2 v ∧ v ≠ 0) ∧
      (∃ v : Fin 2 → ℝ, ¬ IsPowerLawCompressible (1 / 2) 2 v) := by
  constructor
  · refine ⟨![2, (1 / 2 : ℝ)], ⟨by norm_num, fun k hk ↦ ?_⟩, ?_⟩
    · simp only [Fintype.card_fin] at hk
      interval_cases k
      · have hle : TauCeti.decreasingRearrangement (fun j : Fin 2 ↦ |![2, (1 / 2 : ℝ)] j|) 0 ≤ 2 :=
          TauCeti.decreasingRearrangement_le_of_card_le (by norm_num) (s := ∅) (by simp)
            (fun i _ ↦ by fin_cases i <;> norm_num)
        linarith [show (2 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 2 by norm_num]
      · have hle : TauCeti.decreasingRearrangement
            (fun j : Fin 2 ↦ |![2, (1 / 2 : ℝ)] j|) 1 ≤ 1 / 2 :=
          TauCeti.decreasingRearrangement_le_of_card_le (by norm_num) (s := {0}) (by simp)
            (fun i hi ↦ by
              fin_cases i
              · exact (hi (Finset.mem_singleton_self 0)).elim
              · norm_num)
        linarith [show (2 : ℝ) / ((1 + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    · intro h0
      have happ := congr_fun h0 0
      norm_num at happ
  · refine ⟨![2, 1], fun h ↦ ?_⟩
    have hk := h.2 1 (by simp)
    have hlow : (1 : ℝ) ≤ TauCeti.decreasingRearrangement (fun j : Fin 2 ↦ |![2, 1] j|) 1 :=
      TauCeti.le_decreasingRearrangement (bddAbove_range_abs _) (s := Finset.univ) (by simp)
        (fun i _ ↦ by fin_cases i <;> norm_num)
    linarith [show (2 : ℝ) / ((1 + 1 : ℕ) : ℝ) ^ (1 / (1 / 2 : ℝ)) = 1 / 2 by norm_num]

/-- Sharp $\ell_1$ best $s$-term approximation bound for $p$-power-law compressible vectors
($0 < p < 1$, $s \ge 1$):
$\|v - v_s\|_1 \le R \cdot \frac{s^{1 - 1/p}}{1/p - 1}$. -/
theorem vecL1Norm_sub_bestSparseApprox_le_of_isPowerLawCompressible [DecidableEq n]
    {p R : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {s : ℕ} (hs : 0 < s) {v : n → ℝ}
    (hv : IsPowerLawCompressible p R v) :
    vecL1Norm (v - bestSparseApprox s v) ≤ R * (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1) := by
  have hq : 1 < 1 / p := by
    rw [one_lt_div hp₀]
    exact hp₁
  have hS := Classical.choose_spec (exists_isTopMagnitudeSupport s v)
  set S : Finset n := Classical.choose (exists_isTopMagnitudeSupport s v)
  obtain ⟨hScard, hSmax⟩ := isTopMagnitudeSupport_iff.mp hS
  rw [bestSparseApprox_def, vecL1Norm_sub_vecRestrict, vecL1NormCompl_eq_vecL1NormOn_compl,
    vecL1NormOn_def]
  change (∑ j ∈ Sᶜ, |v j|) ≤ R * (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)
  by_cases hle : Fintype.card n ≤ s
  · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
    rw [hSuniv, Finset.compl_univ, Finset.sum_empty]
    exact div_nonneg (mul_nonneg hv.nonneg (Real.rpow_nonneg (Nat.cast_nonneg s) _)) (by linarith)
  · have hS_eq : S.card = s := by omega
    have hcard_compl : Sᶜ.card = Fintype.card n - s := by
      rw [Finset.card_compl, hS_eq]
    have hrearr := sum_compl_le_sum_decreasingRearrangement hS_eq hSmax Sᶜ disjoint_compl_right
    calc ∑ j ∈ Sᶜ, |v j|
      _ ≤ ∑ t ∈ Finset.range Sᶜ.card,
            TauCeti.decreasingRearrangement (fun i ↦ |v i|) (s + t) := hrearr
      _ ≤ ∑ t ∈ Finset.range Sᶜ.card, R / ((s + t + 1 : ℕ) : ℝ) ^ (1 / p) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rw [Finset.mem_range, hcard_compl] at ht
          exact hv.2 (s + t) (by omega)
      _ = R * ∑ t ∈ Finset.range Sᶜ.card, (1 : ℝ) / ((s + t + 1 : ℕ) : ℝ) ^ (1 / p) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ R * ((s : ℝ) ^ (1 - 1 / p) / (1 / p - 1)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_tail_le hq hs Sᶜ.card) hv.nonneg
      _ = R * (s : ℝ) ^ (1 - 1 / p) / (1 / p - 1) := by ring

end PowerLawCompressible

end Matrix
