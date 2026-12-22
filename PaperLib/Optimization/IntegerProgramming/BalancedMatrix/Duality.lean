/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.BalancedMatrix.Bicoloring
public import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Fulkerson–Hoffman–Oppenheim Integrality and Integral Packing–Covering Duality

This module proves Fulkerson–Hoffman–Oppenheim `{0, 1}` extreme-point integrality for the
set-packing and set-covering polyhedra of a balanced zero–one integer matrix, deduces exact integer
packing–covering duality (`sSup` row packing equals `sInf` column covering, dual column packing vs.
row covering, and the symmetric square specialization), and establishes positive and negative
separation witnesses contrasting `Matrix.pathThreeNeighborhoodMatrix` with
`Matrix.oddCycleSumMatrix`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.pathThreeNeighborhoodMatrix`: the `3 × 3` symmetric closed-neighborhood matrix of the
  `3`-vertex path $P_3$.

## Main results

* `Matrix.IsBalanced.extremePoints_packingPolyhedron_subset_zeroOne`,
  `Matrix.IsBalanced.extremePoints_packingPolyhedron_subset_intPoints`,
  `Matrix.IsBalanced.integerHull_packingPolyhedron_eq`: `{0, 1}` extreme-point integrality and
  integer-hull exactness for the set-packing polyhedron $\{x \in [0, 1]^n : A x \le \mathbf{1}\}$.
* `Matrix.IsBalanced.extremePoints_coveringPolyhedron_subset_zeroOne`,
  `Matrix.IsBalanced.extremePoints_coveringPolyhedron_subset_intPoints`: `{0, 1}` extreme-point
  integrality for the set-covering polyhedron $\{y \ge 0 : \mathbf{1} \le A y\}$.
* `Matrix.IsBalanced.exists_zeroOne_rowPacking_eq_colCovering`,
  `Matrix.IsBalanced.sSup_rowPacking_eq_sInf_colCovering`,
  `Matrix.IsBalanced.exists_zeroOne_colPacking_eq_rowCovering`,
  `Matrix.IsBalanced.exists_zeroOne_symm_packing_eq_covering`: exact integral packing–covering
  duality for balanced zero–one matrices and its symmetric square specialization.
* `Matrix.isBalanced_pathThreeNeighborhoodMatrix`, `Matrix.not_isBalanced_oddCycleSumMatrix`,
  `Matrix.exists_nontrivial_isBalanced_separation`,
  `Matrix.half_mem_extremePoints_oddCycle_coveringPolyhedron`,
  `Matrix.exists_nontrivial_balanced_packing_covering_witness`: `Fin 3` positive and negative
  separation witnesses.

## References

* D. R. Fulkerson, A. J. Hoffman, and R. Oppenheim, *On balanced matrices*, Mathematical
  Programming Studies **1** (1974), 120–132, `doi:10.1007/bfb0121244`.
* C. Berge, *Balanced matrices*, Mathematical Programming **2** (1972), no. 1, 19–31,
  `doi:10.1007/bf01584535`.
* M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in
  Mathematics, vol. 271, Springer, 2014, `doi:10.1007/978-3-319-11008-0`.
* G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
* G. Ravindra, Sanghita Ghosh, Abraham V. M, *Odd sun-free Triangulated Graphs are $S$-perfect*,
  arXiv:2305.03540 (2023) (source licensed under CC BY 4.0).

## Tags

balanced matrix, set packing, set covering, integer programming, Fulkerson–Hoffman–Oppenheim,
duality
-/

public section

namespace Matrix

/-! ### Fulkerson–Hoffman–Oppenheim integrality for packing and covering polyhedra -/

section FHOIntegrality

private lemma le_mulVec_of_isZeroOne {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} (hA01 : A.IsZeroOne) {v : n → ℝ} (hv : ∀ j, 0 ≤ v j)
    {i : m} {j₀ : n} (hij₀ : A i j₀ = 1) :
    v j₀ ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v) i := by
  have hnonneg : ∀ j, 0 ≤ A.map (Int.cast : ℤ → ℝ) i j * v j := fun j ↦
    mul_nonneg (by rcases hA01 i j with h | h <;> simp [h]) (hv j)
  have hterm : (A.map (Int.cast : ℤ → ℝ) i j₀) * v j₀ ≤
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ v) i := by
    rw [mulVec, dotProduct]
    exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j₀)
  simpa [hij₀] using hterm

private lemma not_mem_extremePoints_of_coord_perturb {n : Type*} [DecidableEq n]
    {S : Set (n → ℝ)} {x : n → ℝ} (hx : x ∈ Set.extremePoints ℝ S)
    (j₀ : n) {ε : ℝ} (hε : 0 < ε)
    (hplus : x + ε • (Pi.single j₀ (1 : ℝ) : n → ℝ) ∈ S)
    (hminus : x + (-ε) • (Pi.single j₀ (1 : ℝ) : n → ℝ) ∈ S) : False := by
  have hseg : x ∈ openSegment ℝ (x + ε • (Pi.single j₀ (1 : ℝ) : n → ℝ))
      (x + (-ε) • (Pi.single j₀ (1 : ℝ) : n → ℝ)) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, ← smul_assoc, ← smul_assoc,
        ← add_smul]
      norm_num⟩
  have heq := hx.2 hplus hminus hseg
  have hε0 : ε • (Pi.single j₀ (1 : ℝ) : n → ℝ) = 0 := by
    have hsub := congrArg (· - x) heq
    simpa using hsub
  have h1 := congrFun hε0 j₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Pi.zero_apply] at h1
  exact hε.ne' h1

private lemma eq_of_mem_extremePoints_of_average {n : Type*} {S : Set (n → ℝ)}
    (hS : Convex ℝ S) {x : n → ℝ} (hx : x ∈ Set.extremePoints ℝ S)
    {D : ℕ} (hD : 0 < D) (w : Fin D → (n → ℝ)) (hw : ∀ r, w r ∈ S)
    (havg : (D : ℝ)⁻¹ • ∑ r : Fin D, w r = x) (r₀ : Fin D) :
    w r₀ = x := by
  by_cases hD1 : D = 1
  · subst hD1
    simpa [Subsingleton.elim (0 : Fin 1) r₀] using havg
  · have hD2 : 2 ≤ D := by omega
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have hDm1_pos : (0 : ℝ) < (D : ℝ) - 1 := by
      have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
      linarith
    let s : Finset (Fin D) := Finset.univ.erase r₀
    have hs_card : s.card = D - 1 := by simp [s]
    let v : n → ℝ := ((D : ℝ) - 1)⁻¹ • ∑ r ∈ s, w r
    have hv_mem : v ∈ S := by
      have hsum_eq : ∑ _r ∈ s, ((D : ℝ) - 1)⁻¹ = 1 := by
        rw [Finset.sum_const, hs_card, nsmul_eq_mul]
        have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast, mul_inv_cancel₀ hDm1_pos.ne']
      simpa only [v, Finset.smul_sum] using
        hS.sum_mem (fun _ _ ↦ inv_nonneg.mpr hDm1_pos.le) hsum_eq fun r _ ↦ hw r
    have hseg : x ∈ openSegment ℝ (w r₀) v := by
      refine ⟨(D : ℝ)⁻¹, ((D : ℝ) - 1) / (D : ℝ), inv_pos.mpr hD_pos,
        div_pos hDm1_pos hD_pos, ?_, ?_⟩
      · field_simp [hD_pos.ne']; ring
      · have hcoeff : ((D : ℝ) - 1) / (D : ℝ) * ((D : ℝ) - 1)⁻¹ = (D : ℝ)⁻¹ := by
          field_simp [hDm1_pos.ne', hD_pos.ne']
        have hsplit : ∑ r : Fin D, w r = w r₀ + ∑ r ∈ s, w r :=
          (Finset.add_sum_erase Finset.univ w (Finset.mem_univ r₀)).symm
        dsimp [v]
        rw [← havg, hsplit, smul_add, smul_smul, hcoeff]
    exact hx.2 (hw r₀) hv_mem hseg

private lemma isRationalPolyhedron_packingPolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1} ∧
    Convex ℝ
      {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1} ∧
    Bornology.IsBounded
      {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1} := by
  classical
  let M : Matrix ((n ⊕ n) ⊕ m) n ℤ := of fun r c ↦
    match r with
    | Sum.inl (Sum.inl j) => if j = c then -1 else 0
    | Sum.inl (Sum.inr j) => if j = c then 1 else 0
    | Sum.inr i => A i c
  let b : (n ⊕ n) ⊕ m → ℤ := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 1)
  have heq :
      {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1} =
      (M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun r ↦ (b r : ℝ)) := by
    ext x
    rw [mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [Set.mem_ofPred_eq, Sum.forall]
    refine ⟨fun ⟨hbox, hAx⟩ ↦ ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun i ↦ ?_⟩,
      fun ⟨⟨hlo, hhi⟩, hAx⟩ ↦ ⟨fun j ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩⟩
    · simpa [M, b, mulVec, dotProduct] using neg_nonpos.mpr (hbox j).1
    · simpa [M, b, mulVec, dotProduct] using (hbox j).2
    · simpa [M, b, mulVec, dotProduct] using hAx i
    · have h := hlo j
      simp only [M, b, mulVec, dotProduct, map_apply, of_apply, Int.cast_ite, Int.cast_neg,
        Int.cast_one, Int.cast_zero, Sum.elim_inl, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
      linarith
    · simpa [M, b, mulVec, dotProduct] using hhi j
    · simpa [M, b, mulVec, dotProduct] using hAx i
  have hsub :
      {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1} ⊆
      Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) 1 :=
    fun _ hx j _ ↦ hx.1 j
  rw [heq]
  refine ⟨isRationalPolyhedron_int_halfspacePolyhedron M b, convex_halfspacePolyhedron _ _, ?_⟩
  rw [← heq]
  exact (isCompact_univ_pi fun _ : n ↦ isCompact_Icc).isBounded.subset hsub

private lemma isRationalPolyhedron_coveringPolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ ∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i} ∧
    Convex ℝ
      {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ ∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i} := by
  classical
  let M : Matrix (n ⊕ m) n ℤ := of fun r c ↦
    match r with
    | Sum.inl j => if j = c then -1 else 0
    | Sum.inr i => -A i c
  let b : n ⊕ m → ℤ := Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)
  have heq :
      {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ ∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i} =
      (M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun r ↦ (b r : ℝ)) := by
    ext y
    rw [mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [Set.mem_ofPred_eq, Sum.forall]
    refine ⟨fun ⟨hy0, hAy⟩ ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun ⟨hlo, hAy⟩ ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
    · simpa [M, b, mulVec, dotProduct] using neg_nonpos.mpr (hy0 j)
    · have h := neg_le_neg (hAy i)
      simpa [M, b, mulVec, dotProduct, Finset.sum_neg_distrib] using h
    · have h := hlo j
      simp only [M, b, mulVec, dotProduct, map_apply, of_apply, Int.cast_ite, Int.cast_neg,
        Int.cast_one, Int.cast_zero, Sum.elim_inl, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
      linarith
    · have h := hAy i
      simp only [M, b, mulVec, dotProduct, map_apply, of_apply, Int.cast_neg, Sum.elim_inr,
        neg_mul, Finset.sum_neg_distrib, Int.cast_one, neg_le_neg_iff] at h
      simpa [mulVec, dotProduct] using h
  rw [heq]
  exact ⟨isRationalPolyhedron_int_halfspacePolyhedron M b, convex_halfspacePolyhedron _ _⟩

private lemma exists_nat_denom_of_rat_Icc {n : Type*} [Finite n] {x : n → ℝ}
    (hx_rat : x ∈ ratPoints n) (hx_box : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    ∃ (D : ℕ) (p : n → ℕ), 0 < D ∧ (∀ j, p j ≤ D) ∧ ∀ j, (p j : ℝ) = (D : ℝ) * x j := by
  let _ := Fintype.ofFinite n
  choose q hq using mem_ratPoints_iff.mp hx_rat
  let D : ℕ := ∏ j : n, (q j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (q j).den_pos
  have hD_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hq_nonneg (j : n) : 0 ≤ q j := by exact_mod_cast (hq j).symm ▸ (hx_box j).1
  let p : n → ℕ := fun j ↦ (q j).num.toNat * (D / (q j).den)
  have hp_eq (j : n) : (p j : ℝ) = (D : ℝ) * x j := by
    have hnum : ((q j).num.toNat : ℤ) = (q j).num :=
      Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq_nonneg j))
    have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hmul : (q j).den * (D / (q j).den) = D := Nat.mul_div_cancel' hdvd
    have hq_real : ((q j).num : ℝ) = (q j : ℝ) * ((q j).den : ℝ) := by
      rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (q j).den_ne_zero)]
    calc
      (p j : ℝ) = ((q j).num.toNat : ℝ) * ((D / (q j).den : ℕ) : ℝ) := by
        simp only [p, Nat.cast_mul]
      _ = (((q j).num.toNat : ℤ) : ℝ) * ((D / (q j).den : ℕ) : ℝ) := by rw [Int.cast_natCast]
      _ = ((q j).num : ℝ) * ((D / (q j).den : ℕ) : ℝ) := by rw [hnum]
      _ = (q j : ℝ) * (((q j).den * (D / (q j).den) : ℕ) : ℝ) := by
        rw [hq_real, Nat.cast_mul, mul_assoc]
      _ = (D : ℝ) * x j := by rw [hmul, hq j, mul_comm]
  refine ⟨D, p, hD_pos, fun j ↦ ?_, hp_eq⟩
  have hle : (p j : ℝ) ≤ (D : ℝ) := by
    rw [hp_eq j]
    exact mul_le_of_le_one_right hD_real.le (hx_box j).2
  exact_mod_cast hle

private lemma replicated_rowWeight_eq {m n : Type*} [Fintype n]
    {A : Matrix m n ℤ} (hA01 : A.IsZeroOne) (p : n → ℕ) (D : ℕ) {x : n → ℝ}
    (hx_eq : ∀ j, (p j : ℝ) = (D : ℝ) * x j) (i : m) :
    ((Finset.univ.filter fun u : (j : n) × Fin (p j) ↦ A i u.1 = 1).card : ℝ) =
      (D : ℝ) * ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i := by
  have hcard_eq :
      ((Finset.univ.filter fun u : (j : n) × Fin (p j) ↦ A i u.1 = 1).card : ℝ) =
        ∑ u : (j : n) × Fin (p j), (A i u.1 : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rcases hA01 i u.1 with h | h <;> simp [h]
  rw [hcard_eq, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hx_eq,
    mulVec, dotProduct, map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Fulkerson–Hoffman–Oppenheim packing integrality.** For any balanced zero–one integer matrix
`A : Matrix m n ℤ` (`[Finite m]`, `[Fintype n]`), every extreme point of the set-packing
polyhedron `{x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ ∀ i, (A *ᵥ x) i ≤ 1}` has `{0, 1}`
coordinates. -/
theorem IsBalanced.extremePoints_packingPolyhedron_subset_zeroOne
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsBalanced) :
    Set.extremePoints ℝ
      {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1} ⊆
      {x : n → ℝ | ∀ j, x j = 0 ∨ x j = 1} := by
  classical
  let _ := Fintype.ofFinite m
  intro x hx
  -- Step 1: Extract a positive common denominator `D` with `p j = D * x j` for the rational vertex.
  let P := {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1}
  obtain ⟨hP_rat, hP_conv, _⟩ := isRationalPolyhedron_packingPolyhedron A
  have hxP : x ∈ P := hx.1
  have hx_rat : x ∈ ratPoints n :=
    extremePoints_subset_ratPoints_of_isRationalPolyhedron hP_rat hx
  obtain ⟨D, p, hD_pos, -, hp_eq⟩ := exists_nat_denom_of_rat_Icc hx_rat hxP.1
  have hD_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  -- Step 2: Any all-zero column of `A` must already have binary coordinate at an extreme point.
  have hzero_col (j₀ : n) (hj₀ : ∀ i : m, A i j₀ = 0) : x j₀ = 0 ∨ x j₀ = 1 := by
    by_contra hnot
    push Not at hnot
    have hx_lo : 0 < x j₀ := lt_of_le_of_ne (hxP.1 j₀).1 hnot.1.symm
    have hx_hi : x j₀ < 1 := lt_of_le_of_ne (hxP.1 j₀).2 hnot.2
    let ε : ℝ := min (x j₀) (1 - x j₀)
    have hε : 0 < ε := lt_min hx_lo (sub_pos.mpr hx_hi)
    have hmem_pm (s : ℝ) (hs : |s| ≤ ε) :
        x + s • (Pi.single j₀ (1 : ℝ) : n → ℝ) ∈ P := by
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · by_cases hj : j = j₀
        · subst hj
          have h1 : |s| ≤ x j := hs.trans (min_le_left _ _)
          have h2 : |s| ≤ 1 - x j := hs.trans (min_le_right _ _)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
        · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero]
          exact hxP.1 j
      · have h0 : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ
            (Pi.single j₀ (1 : ℝ) : n → ℝ)) i = 0 := by
          simp [mulVec, dotProduct, Pi.single_apply, hj₀ i]
        rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero,
          add_zero]
        exact hxP.2 i
    exact not_mem_extremePoints_of_coord_perturb hx j₀ hε
      (hmem_pm ε (abs_of_pos hε).le) (hmem_pm (-ε) (by simp [abs_of_pos hε]))
  -- Step 3: Replicate each column `j` into `p j` copies and apply Berge's good `D`-coloring.
  let n' := (j : n) × Fin (p j)
  let A' : Matrix m n' ℤ := A.submatrix id Sigma.fst
  have hA' : A'.IsBalanced := hA.replicateCols Sigma.fst
  have hw_le (i : m) : (Finset.univ.filter fun u : n' ↦ A' i u = 1).card ≤ D := by
    have hflt : (Finset.univ.filter fun u : n' ↦ A' i u = 1) =
        Finset.univ.filter fun u : (j : n) × Fin (p j) ↦ A i u.1 = 1 := rfl
    have h1 : ((Finset.univ.filter fun u : n' ↦ A' i u = 1).card : ℝ) ≤ (D : ℝ) := by
      rw [hflt, replicated_rowWeight_eq hA.isZeroOne p D hp_eq i]
      exact mul_le_of_le_one_right hD_real.le (hxP.2 i)
    exact_mod_cast h1
  obtain ⟨c, hc⟩ := hA'.exists_goodColoring D hD_pos
  have hc_inj (i : m) : Set.InjOn c (Finset.univ.filter fun u : n' ↦ A' i u = 1) := by
    rw [← Finset.card_image_iff]
    rw [hc i, min_eq_right (hw_le i)]
  -- Step 4: Average `D` color-class `{0, 1}` vectors in `P` to recover `x` and force integrality.
  let S : Fin D → Finset n := fun r ↦
    Finset.univ.filter fun j ↦ (∃ s : Fin (p j), c ⟨j, s⟩ = r) ∨ (p j = D ∧ ∀ i : m, A i j = 0)
  let z : Fin D → (n → ℝ) := fun r j ↦ if j ∈ S r then 1 else 0
  have hz_mem (r : Fin D) : z r ∈ P := by
    refine ⟨fun j ↦ by dsimp [z]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    have hcard_eq :
        ((A.map (Int.cast : ℤ → ℝ)) *ᵥ z r) i =
          ((Finset.univ.filter fun j : n ↦ A i j = 1 ∧ j ∈ S r).card : ℝ) := by
      rw [Finset.card_filter]
      simp only [mulVec, dotProduct, map_apply, z]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hA.isZeroOne i j with h | h <;> split_ifs <;> simp_all
    rw [hcard_eq]
    have hle1 : (Finset.univ.filter fun j : n ↦ A i j = 1 ∧ j ∈ S r).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro j₁ hj₁ j₂ hj₂
      obtain ⟨hA1, hj1S⟩ := (Finset.mem_filter.mp hj₁).2
      obtain ⟨hA2, hj2S⟩ := (Finset.mem_filter.mp hj₂).2
      rcases (Finset.mem_filter.mp hj1S).2 with ⟨s₁, hs₁⟩ | ⟨-, hall1⟩
      · rcases (Finset.mem_filter.mp hj2S).2 with ⟨s₂, hs₂⟩ | ⟨-, hall2⟩
        · have hu1 : (⟨j₁, s₁⟩ : n') ∈ Finset.univ.filter fun u : n' ↦ A' i u = 1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA1⟩
          have hu2 : (⟨j₂, s₂⟩ : n') ∈ Finset.univ.filter fun u : n' ↦ A' i u = 1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2⟩
          have heq := hc_inj i hu1 hu2 (hs₁.trans hs₂.symm)
          exact congrArg Sigma.fst heq
        · exfalso; linarith [hall2 i]
      · exfalso; linarith [hall1 i]
    exact_mod_cast hle1
  have havg : (D : ℝ)⁻¹ • ∑ r : Fin D, z r = x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hsum_z : ∑ r : Fin D, z r j =
        ((Finset.univ.filter fun r : Fin D ↦ j ∈ S r).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun r _ ↦ rfl
    rw [hsum_z]
    by_cases hrow_ex : ∃ i : m, A i j = 1
    · obtain ⟨i, hi⟩ := hrow_ex
      have hcard_r : (Finset.univ.filter fun r : Fin D ↦ j ∈ S r).card = p j := by
        have hflt : (Finset.univ.filter fun r : Fin D ↦ j ∈ S r) =
            Finset.univ.image fun s : Fin (p j) ↦ c ⟨j, s⟩ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S]
          constructor
          · rintro (h | ⟨-, hall⟩)
            · exact h
            · exfalso; linarith [hall i]
          · intro h
            exact Or.inl h
        rw [hflt, Finset.card_image_of_injective _ (fun s₁ s₂ hs ↦ ?_), Finset.card_fin]
        have hu1 : (⟨j, s₁⟩ : n') ∈ Finset.univ.filter fun u : n' ↦ A' i u = 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hu2 : (⟨j, s₂⟩ : n') ∈ Finset.univ.filter fun u : n' ↦ A' i u = 1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have heq := hc_inj i hu1 hu2 hs
        exact eq_of_heq (Sigma.ext_iff.mp heq).2
      rw [hcard_r, hp_eq j, inv_mul_cancel_left₀ hD_real.ne']
    · push Not at hrow_ex
      have hall0 : ∀ i : m, A i j = 0 := fun i ↦
        (hA.isZeroOne i j).resolve_right (hrow_ex i)
      rcases hzero_col j hall0 with hj0 | hj1
      · have hp0 : p j = 0 := by
          have : (p j : ℝ) = 0 := by rw [hp_eq j, hj0, mul_zero]
          exact_mod_cast this
        have hflt : (Finset.univ.filter fun r : Fin D ↦ j ∈ S r) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            S, not_or, not_exists, not_and]
          refine ⟨fun s ↦ Fin.elim0 (hp0 ▸ s), fun hpD _ ↦ by omega⟩
        rw [hflt, Finset.card_empty, Nat.cast_zero, mul_zero, hj0]
      · have hpD : p j = D := by
          have : (p j : ℝ) = D := by rw [hp_eq j, hj1, mul_one]
          exact_mod_cast this
        have hflt : (Finset.univ.filter fun r : Fin D ↦ j ∈ S r) = Finset.univ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S]
          exact Or.inr ⟨hpD, hall0⟩
        rw [hflt, Finset.card_univ, Fintype.card_fin, inv_mul_cancel₀ hD_real.ne', hj1]
  have hz0 := eq_of_mem_extremePoints_of_average hP_conv hx hD_pos z hz_mem havg ⟨0, hD_pos⟩
  intro j
  rw [← hz0]
  dsimp [z]
  split_ifs <;> simp

/-- Every extreme point of the packing polyhedron `{x ∈ [0, 1]^n | A *ᵥ x ≤ 1}` of a balanced
zero–one integer matrix belongs to `intPoints n`. -/
theorem IsBalanced.extremePoints_packingPolyhedron_subset_intPoints
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsBalanced) :
    Set.extremePoints ℝ
      {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1} ⊆
      intPoints n := by
  intro x hx
  rw [mem_intPoints_iff]
  intro j
  rcases hA.extremePoints_packingPolyhedron_subset_zeroOne hx j with hj0 | hj1
  · exact ⟨0, by simp [hj0]⟩
  · exact ⟨1, by simp [hj1]⟩

/-- The integer hull of the packing polyhedron `{x ∈ [0, 1]^n | A *ᵥ x ≤ 1}` of a balanced
zero–one integer matrix coincides with the packing polyhedron itself. -/
theorem IsBalanced.integerHull_packingPolyhedron_eq
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsBalanced) :
    integerHull
      {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1} =
      {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1} := by
  let _ := Fintype.ofFinite m
  let P := {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    ∀ i, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ≤ 1}
  obtain ⟨hP_rat, hP_conv, hP_bdd⟩ := isRationalPolyhedron_packingPolyhedron A
  rcases P.eq_empty_or_nonempty with h_emp | h_ne
  · simp [P, h_emp]
  · refine Set.Subset.antisymm (integerHull_subset_of_convex hP_conv) ?_
    obtain ⟨_, hconv⟩ :=
      convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded hP_rat hP_bdd h_ne
    calc
      P = convexHull ℝ (Set.extremePoints ℝ P) := hconv.symm
      _ ⊆ convexHull ℝ (P ∩ intPoints n) :=
        convexHull_mono (Set.subset_inter extremePoints_subset
          hA.extremePoints_packingPolyhedron_subset_intPoints)
      _ = integerHull P := (integerHull_def P).symm

/-- **Fulkerson–Hoffman–Oppenheim covering integrality.** For any balanced zero–one integer matrix
`A : Matrix m n ℤ` (`[Finite m]`, `[Fintype n]`), every extreme point of the set-covering
polyhedron `{y : n → ℝ | (∀ j, 0 ≤ y j) ∧ ∀ i, 1 ≤ (A *ᵥ y) i}` has `{0, 1}` coordinates. -/
theorem IsBalanced.extremePoints_coveringPolyhedron_subset_zeroOne
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsBalanced) :
    Set.extremePoints ℝ
      {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ ∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i} ⊆
      {y : n → ℝ | ∀ j, y j = 0 ∨ y j = 1} := by
  classical
  let _ := Fintype.ofFinite m
  intro y hy
  -- Step 1: Every extreme point of the covering polyhedron satisfies `y j ≤ 1` for all `j`.
  let Q := {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ ∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i}
  obtain ⟨hQ_rat, hQ_conv⟩ := isRationalPolyhedron_coveringPolyhedron A
  have hyQ : y ∈ Q := hy.1
  have hy_le1 (j₀ : n) : y j₀ ≤ 1 := by
    by_contra! hgt
    let ε : ℝ := min (y j₀ - 1) 1
    have hε : 0 < ε := lt_min (sub_pos.mpr hgt) zero_lt_one
    have hy_sub_ge : 1 ≤ y j₀ - ε := by
      have : ε ≤ y j₀ - 1 := min_le_left _ _
      linarith
    have hmem_pm (s : ℝ) (hs : |s| ≤ ε) :
        y + s • (Pi.single j₀ (1 : ℝ) : n → ℝ) ∈ Q := by
      have hcoord (j : n) : 0 ≤ (y + s • (Pi.single j₀ (1 : ℝ) : n → ℝ)) j := by
        by_cases hj : j = j₀
        · subst hj
          have h1 : -ε ≤ s := (abs_le.mp hs).1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          linarith
        · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, add_zero]
          exact hyQ.1 j
      refine ⟨hcoord, fun i ↦ ?_⟩
      rcases hA.isZeroOne i j₀ with hA0 | hA1
      · have h0 : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ
            (Pi.single j₀ (1 : ℝ) : n → ℝ)) i = 0 := by
          simp [mulVec, dotProduct, Pi.single_apply, hA0]
        rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero,
          add_zero]
        exact hyQ.2 i
      · have hj₀_ge : 1 ≤ (y + s • (Pi.single j₀ (1 : ℝ) : n → ℝ)) j₀ := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
          linarith [(abs_le.mp hs).1]
        exact hj₀_ge.trans (le_mulVec_of_isZeroOne hA.isZeroOne hcoord hA1)
    exact not_mem_extremePoints_of_coord_perturb hy j₀ hε
      (hmem_pm ε (abs_of_pos hε).le) (hmem_pm (-ε) (by simp [abs_of_pos hε]))
  -- Step 2: Replicate columns using a common denominator `D` and apply Berge's good `D`-coloring.
  have hy_rat : y ∈ ratPoints n :=
    extremePoints_subset_ratPoints_of_isRationalPolyhedron hQ_rat hy
  obtain ⟨D, p, hD_pos, -, hp_eq⟩ :=
    exists_nat_denom_of_rat_Icc hy_rat (fun j ↦ ⟨hyQ.1 j, hy_le1 j⟩)
  have hD_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  let n' := (j : n) × Fin (p j)
  let A' : Matrix m n' ℤ := A.submatrix id Sigma.fst
  have hA' : A'.IsBalanced := hA.replicateCols Sigma.fst
  have hw_ge (i : m) : D ≤ (Finset.univ.filter fun u : n' ↦ A' i u = 1).card := by
    have hflt : (Finset.univ.filter fun u : n' ↦ A' i u = 1) =
        Finset.univ.filter fun u : (j : n) × Fin (p j) ↦ A i u.1 = 1 := rfl
    have h1 : (D : ℝ) ≤ ((Finset.univ.filter fun u : n' ↦ A' i u = 1).card : ℝ) := by
      rw [hflt, replicated_rowWeight_eq hA.isZeroOne p D hp_eq i]
      exact le_mul_of_one_le_right hD_real.le (hyQ.2 i)
    exact_mod_cast h1
  obtain ⟨c, hc⟩ := hA'.exists_goodColoring D hD_pos
  have hc_surj (i : m) :
      (Finset.univ.filter fun u : n' ↦ A' i u = 1).image c = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hc i, min_eq_left (hw_ge i), Fintype.card_fin]
  -- Step 3: Form `D` binary covers `z r ∈ Q`, shift by the nonnegative residual `δ`, and deduce
  -- `y = z 0 ∈ {0, 1}^n` by extremality.
  let T : Fin D → Finset n := fun r ↦
    Finset.univ.filter fun j ↦ ∃ s : Fin (p j), c ⟨j, s⟩ = r
  let z : Fin D → (n → ℝ) := fun r j ↦ if j ∈ T r then 1 else 0
  have hz_mem (r : Fin D) : z r ∈ Q := by
    have hz_nonneg : ∀ j, 0 ≤ z r j := fun j ↦ by dsimp [z]; split_ifs <;> norm_num
    refine ⟨hz_nonneg, fun i ↦ ?_⟩
    have hr : r ∈ (Finset.univ.filter fun u : n' ↦ A' i u = 1).image c := by
      rw [hc_surj i]; exact Finset.mem_univ r
    obtain ⟨⟨j₀, s₀⟩, hu₀, hcu₀⟩ := Finset.mem_image.mp hr
    have hj₀T : j₀ ∈ T r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s₀, hcu₀⟩
    have hAij₀ : A i j₀ = 1 := (Finset.mem_filter.mp hu₀).2
    simpa [z, hj₀T] using le_mulVec_of_isZeroOne hA.isZeroOne hz_nonneg hAij₀
  let δ : n → ℝ := y - (D : ℝ)⁻¹ • ∑ r : Fin D, z r
  have hδ_nonneg : ∀ j, 0 ≤ δ j := fun j ↦ by
    have hcard_le : (Finset.univ.filter fun r : Fin D ↦ j ∈ T r).card ≤ p j := by
      have hflt : (Finset.univ.filter fun r : Fin D ↦ j ∈ T r) =
          Finset.univ.image fun s : Fin (p j) ↦ c ⟨j, s⟩ := by
        ext r
        simp [T]
      rw [hflt]
      exact Finset.card_image_le.trans (by simp)
    have hsum_z : ∑ r : Fin D, z r j =
        ((Finset.univ.filter fun r : Fin D ↦ j ∈ T r).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun r _ ↦ rfl
    have hle_y : (D : ℝ)⁻¹ * ∑ r : Fin D, z r j ≤ y j := by
      rw [hsum_z, inv_mul_le_iff₀ hD_real, ← hp_eq j]
      exact_mod_cast hcard_le
    simp only [δ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sub_nonneg]
    exact hle_y
  have hadd_Q (v : n → ℝ) (hv : v ∈ Q) : v + δ ∈ Q := by
    refine ⟨fun j ↦ add_nonneg (hv.1 j) (hδ_nonneg j), fun i ↦ ?_⟩
    rw [mulVec_add, Pi.add_apply]
    have hAδ : 0 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ δ) i :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by
        rcases hA.isZeroOne i j with h | h <;> simp [h]) (hδ_nonneg j)
    linarith [hv.2 i]
  let w : Fin D → (n → ℝ) := fun r ↦ z r + δ
  have hw_mem (r : Fin D) : w r ∈ Q := hadd_Q (z r) (hz_mem r)
  have havg : (D : ℝ)⁻¹ • ∑ r : Fin D, w r = y := by
    have hsum_w : ∑ r : Fin D, w r = (∑ r : Fin D, z r) + (D : ℝ) • δ := by
      ext j
      simp [w, Finset.sum_add_distrib]
    rw [hsum_w, smul_add, smul_smul, inv_mul_cancel₀ hD_real.ne', one_smul]
    simp [δ]
  have hw0 := eq_of_mem_extremePoints_of_average hQ_conv hy hD_pos w hw_mem havg ⟨0, hD_pos⟩
  have hy_mid : y ∈ openSegment ℝ (z ⟨0, hD_pos⟩) (y + δ) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, by
      have : z ⟨0, hD_pos⟩ + (y + δ) = (2 : ℝ) • y := by
        have hw0' : z ⟨0, hD_pos⟩ + δ = y := hw0
        ext j
        have := congrFun hw0' j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith
      rw [← smul_add, this, smul_smul]
      norm_num⟩
  have hz0_eq : z ⟨0, hD_pos⟩ = y := hy.2 (hz_mem ⟨0, hD_pos⟩) (hadd_Q y hyQ) hy_mid
  intro j
  rw [← hz0_eq]
  dsimp [z]
  split_ifs <;> simp

/-- Every extreme point of the covering polyhedron `{y ≥ 0 | 1 ≤ A *ᵥ y}` of a balanced zero–one
integer matrix belongs to `intPoints n`. -/
theorem IsBalanced.extremePoints_coveringPolyhedron_subset_intPoints
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ} (hA : A.IsBalanced) :
    Set.extremePoints ℝ
      {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ ∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i} ⊆
      intPoints n := by
  intro y hy
  rw [mem_intPoints_iff]
  intro j
  rcases hA.extremePoints_coveringPolyhedron_subset_zeroOne hy j with hj0 | hj1
  · exact ⟨0, by simp [hj0]⟩
  · exact ⟨1, by simp [hj1]⟩

end FHOIntegrality

/-! ### Integral packing–covering duality and symmetric specialization -/

section PackingCoveringDuality

private lemma isRationalPolyhedron_boundedCoveringPolyhedron {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      {y : n → ℝ | (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
        ∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i} ∧
    Bornology.IsBounded
      {y : n → ℝ | (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
        ∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i} := by
  classical
  let M : Matrix ((n ⊕ n) ⊕ m) n ℤ := of fun r c ↦
    match r with
    | Sum.inl (Sum.inl j) => if j = c then -1 else 0
    | Sum.inl (Sum.inr j) => if j = c then 1 else 0
    | Sum.inr i => -A i c
  let b : (n ⊕ n) ⊕ m → ℤ := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ -1)
  have heq :
      {y : n → ℝ | (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
        ∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i} =
      (M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun r ↦ (b r : ℝ)) := by
    ext y
    rw [mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [Set.mem_ofPred_eq, Sum.forall]
    refine ⟨fun ⟨hbox, hAy⟩ ↦ ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun i ↦ ?_⟩,
      fun ⟨⟨hlo, hhi⟩, hAy⟩ ↦ ⟨fun j ↦ ⟨?_, ?_⟩, fun i ↦ ?_⟩⟩
    · simpa [M, b, mulVec, dotProduct] using neg_nonpos.mpr (hbox j).1
    · simpa [M, b, mulVec, dotProduct] using (hbox j).2
    · have h := neg_le_neg (hAy i)
      simpa [M, b, mulVec, dotProduct, Finset.sum_neg_distrib] using h
    · have h := hlo j
      simp only [M, b, mulVec, dotProduct, map_apply, of_apply, Int.cast_ite, Int.cast_neg,
        Int.cast_one, Int.cast_zero, Sum.elim_inl, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
      linarith
    · simpa [M, b, mulVec, dotProduct] using hhi j
    · have h := hAy i
      simp only [M, b, mulVec, dotProduct, map_apply, of_apply, Int.cast_neg, Sum.elim_inr,
        neg_mul, Finset.sum_neg_distrib, Int.cast_one, neg_le_neg_iff] at h
      simpa [mulVec, dotProduct] using h
  refine ⟨heq ▸ isRationalPolyhedron_int_halfspacePolyhedron M b, ?_⟩
  exact (isCompact_univ_pi fun _ : n ↦ isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).isBounded.subset
    fun _ hy j _ ↦ hy.1 j

private lemma isRationalPolyhedron_coveringOptimalFace {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) (optQ : ℚ) :
    TauCeti.IsRationalPolyhedron (TauCeti.Toric.isIntegralLattice_intCast_compLeft n)
      {y : n → ℝ | (∀ j, 0 ≤ y j) ∧
        (∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i) ∧
        (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ y ≤ (optQ : ℝ)} ∧
    Bornology.IsBounded
      {y : n → ℝ | (∀ j, 0 ≤ y j) ∧
        (∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i) ∧
        (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ y ≤ (optQ : ℝ)} := by
  classical
  let M : Matrix ((n ⊕ m) ⊕ Unit) n ℚ := of fun r c ↦
    match r with
    | Sum.inl (Sum.inl j) => if j = c then -1 else 0
    | Sum.inl (Sum.inr i) => -(A i c : ℚ)
    | Sum.inr () => 1
  let b : (n ⊕ m) ⊕ Unit → ℚ := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)) (fun _ ↦ optQ)
  have heq :
      {y : n → ℝ | (∀ j, 0 ≤ y j) ∧
        (∀ i, 1 ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i) ∧
        (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ y ≤ (optQ : ℝ)} =
      (M.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (fun r ↦ (b r : ℝ)) := by
    ext y
    rw [mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [Set.mem_ofPred_eq, Sum.forall, Unique.forall_iff]
    refine ⟨fun ⟨hy0, hAy, hval⟩ ↦ ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩,
      fun ⟨⟨hlo, hAy⟩, hval⟩ ↦ ⟨fun j ↦ ?_, fun i ↦ ?_, ?_⟩⟩
    · simpa [M, b, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)] using
        neg_nonpos.mpr (hy0 j)
    · have h := neg_le_neg (hAy i)
      simpa [M, b, mulVec, dotProduct, Finset.sum_neg_distrib] using h
    · simpa [M, b, mulVec, dotProduct] using hval
    · have h := hlo j
      simp only [M, b, mulVec, dotProduct, map_apply, of_apply, apply_ite (Rat.cast : ℚ → ℝ),
        Rat.cast_neg, Rat.cast_one, Rat.cast_zero, Sum.elim_inl, ite_mul, neg_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
      linarith
    · have h := hAy i
      simp only [M, b, mulVec, dotProduct, map_apply, of_apply, Rat.cast_neg,
        Rat.cast_intCast, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
        Rat.cast_one, neg_le_neg_iff] at h
      simpa [mulVec, dotProduct] using h
    · simpa [M, b, mulVec, dotProduct] using hval
  refine ⟨heq ▸ isRationalPolyhedron_rat_halfspacePolyhedron M b, ?_⟩
  refine (isCompact_univ_pi fun _ : n ↦ isCompact_Icc (a := (0 : ℝ)) (b := (optQ : ℝ)))
    |>.isBounded.subset fun y hy j _ ↦ ⟨hy.1 j, ?_⟩
  have hle : y j ≤ ∑ k : n, y k :=
    Finset.single_le_sum (fun k _ ↦ hy.1 k) (Finset.mem_univ j)
  have hsum : ∑ k : n, y k = (fun _ : n ↦ (1 : ℝ)) ⬝ᵥ y := by simp [dotProduct]
  linarith [hy.2.2]

private lemma mem_extremePoints_of_mem_extremePoints_le_min {n : Type*} [Fintype n]
    {Q : Set (n → ℝ)} {c : n → ℝ} {opt : ℝ} (hmin : ∀ y ∈ Q, opt ≤ c ⬝ᵥ y)
    {y₀ : n → ℝ} (hy₀ : y₀ ∈ Set.extremePoints ℝ {y ∈ Q | c ⬝ᵥ y ≤ opt}) :
    y₀ ∈ Set.extremePoints ℝ Q := by
  refine ⟨hy₀.1.1, fun u hu v hv hseg ↦ ?_⟩
  have hu_ge : opt ≤ c ⬝ᵥ u := hmin u hu
  have hv_ge : opt ≤ c ⬝ᵥ v := hmin v hv
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hsum_eq : a * (c ⬝ᵥ u) + b * (c ⬝ᵥ v) ≤ opt := by
    have hdot : a * (c ⬝ᵥ u) + b * (c ⬝ᵥ v) = c ⬝ᵥ y₀ := by
      rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hdot]
    exact hy₀.1.2
  have hsum_diff : a * (c ⬝ᵥ u - opt) + b * (c ⬝ᵥ v - opt) ≤ 0 := by
    have hopt_split : opt = a * opt + b * opt := by rw [← add_mul, hab, one_mul]
    linarith
  have hu_le : c ⬝ᵥ u ≤ opt := by
    by_contra! hgt
    have ha_pos : 0 < a * (c ⬝ᵥ u - opt) := mul_pos ha (sub_pos.mpr hgt)
    have hb_nonneg : 0 ≤ b * (c ⬝ᵥ v - opt) := mul_nonneg hb.le (sub_nonneg.mpr hv_ge)
    linarith
  have hv_le : c ⬝ᵥ v ≤ opt := by
    by_contra! hgt
    have ha_nonneg : 0 ≤ a * (c ⬝ᵥ u - opt) := mul_nonneg ha.le (sub_nonneg.mpr hu_ge)
    have hb_pos : 0 < b * (c ⬝ᵥ v - opt) := mul_pos hb (sub_pos.mpr hgt)
    linarith
  exact hy₀.2 ⟨hu, hu_le⟩ ⟨hv, hv_le⟩ ⟨a, b, ha, hb, hab, hcomb⟩

private lemma card_filter_eq_ones_dotProduct {α : Type*} [Fintype α]
    {x : α → ℝ} [DecidablePred fun a ↦ x a = 1] (hx : ∀ a, x a = 0 ∨ x a = 1) :
    ((Finset.univ.filter fun a ↦ x a = 1).card : ℝ) = (fun _ : α ↦ (1 : ℝ)) ⬝ᵥ x := by
  rw [Finset.card_filter]
  simp only [dotProduct, one_mul]
  push_cast
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases hx a with ha | ha <;> simp [ha]

private lemma rowPacking_card_le_colCovering_card {m n : Type*}
    {A : Matrix m n ℤ} {S : Finset m} {T : Finset n}
    (hS : ∀ j : n, (S.filter fun i ↦ A i j = 1).card ≤ 1)
    (hT : ∀ i : m, ∃ j ∈ T, A i j = 1) :
    S.card ≤ T.card := by
  calc
    S.card = ∑ _i ∈ S, 1 := Finset.card_eq_sum_ones S
    _ ≤ ∑ i ∈ S, (T.filter fun j ↦ A i j = 1).card :=
      Finset.sum_le_sum fun i _ ↦ Finset.card_pos.mpr (by
        obtain ⟨j, hjT, hij⟩ := hT i
        exact ⟨j, Finset.mem_filter.mpr ⟨hjT, hij⟩⟩)
    _ = ∑ j ∈ T, (S.filter fun i ↦ A i j = 1).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j ∈ T, 1 := Finset.sum_le_sum fun j _ ↦ hS j
    _ = T.card := (Finset.card_eq_sum_ones T).symm

/-- **Integral row-packing / column-covering duality.** For any balanced zero–one integer matrix
`A : Matrix m n ℤ` (`[Finite m]`, `[Finite n]`) with no all-zero rows, there exist a row
packing `S : Finset m` and a column covering `T : Finset n` of equal cardinality `S.card = T.card`.
-/
theorem IsBalanced.exists_zeroOne_rowPacking_eq_colCovering
    {m n : Type*} [Finite m] [Finite n] {A : Matrix m n ℤ}
    (hA : A.IsBalanced) (hrow : ∀ i : m, ∃ j : n, A i j = 1) :
    ∃ (S : Finset m) (T : Finset n),
      (∀ j : n, (S.filter fun i ↦ A i j = 1).card ≤ 1) ∧
        (∀ i : m, ∃ j ∈ T, A i j = 1) ∧ S.card = T.card := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let ones_m : m → ℝ := fun _ ↦ 1
  let ones_n : n → ℝ := fun _ ↦ 1
  -- Step 1: Establish primal and dual LP feasibility and apply strong LP duality.
  have hP_feas : ∃ y : n → ℝ, LinearProgramming.IsIneqPrimalFeasible A_ℝ ones_m y := by
    refine ⟨ones_n, fun i ↦ ?_, fun _ ↦ zero_le_one⟩
    obtain ⟨j₀, hj₀⟩ := hrow i
    simpa [A_ℝ, ones_m, ones_n] using
      le_mulVec_of_isZeroOne hA.isZeroOne (fun _ ↦ zero_le_one) hj₀
  have hD_feas : ∃ x : m → ℝ, LinearProgramming.IsIneqDualFeasible A_ℝ ones_n x :=
    ⟨0, fun j ↦ by simp [ones_n], fun _ ↦ le_rfl⟩
  obtain ⟨y_star, x_star, hy_opt, hx_opt, hval_eq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP_feas hD_feas
  -- Step 2: Extract a `{0, 1}` dual-optimal row packing `x₀` from an extreme point of `P_T`.
  let P_T := {x : m → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ j, (((Aᵀ).map (Int.cast : ℤ → ℝ)) *ᵥ x) j ≤ 1}
  have hA_T_map : (Aᵀ).map (Int.cast : ℤ → ℝ) = A_ℝᵀ := by ext j i; simp [A_ℝ]
  have hx_star_mem : x_star ∈ P_T := by
    refine ⟨fun i ↦ ⟨hx_opt.isIneqDualFeasible.nonneg i, ?_⟩, fun j ↦ ?_⟩
    · obtain ⟨j₀, hj₀⟩ := hrow i
      have h1 : x_star i ≤ (A_ℝᵀ *ᵥ x_star) j₀ := by
        rw [← hA_T_map]
        exact le_mulVec_of_isZeroOne hA.transpose.isZeroOne hx_opt.isIneqDualFeasible.nonneg hj₀
      exact h1.trans (hx_opt.isIneqDualFeasible.le j₀)
    · rw [hA_T_map]
      exact hx_opt.isIneqDualFeasible.le j
  obtain ⟨hPT_rat, _, hPT_bdd⟩ := isRationalPolyhedron_packingPolyhedron Aᵀ
  obtain ⟨x₀, hx₀_ext, -, hx₀_max⟩ :=
    exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron hPT_rat hPT_bdd
      ⟨x_star, hx_star_mem⟩ ones_m
  have hx₀_bin : ∀ i, x₀ i = 0 ∨ x₀ i = 1 :=
    hA.transpose.extremePoints_packingPolyhedron_subset_zeroOne hx₀_ext
  have hx₀_val : ones_m ⬝ᵥ x₀ = ones_m ⬝ᵥ x_star := by
    refine le_antisymm ?_ (hx₀_max hx_star_mem)
    have hx₀_feas : LinearProgramming.IsIneqDualFeasible A_ℝ ones_n x₀ :=
      ⟨fun j ↦ hA_T_map ▸ hx₀_ext.1.2 j, fun i ↦ (hx₀_ext.1.1 i).1⟩
    exact hx_opt.dotProduct_le hx₀_feas
  -- Step 3: Truncate `y_star` to `[0, 1]^n` to certify rational optimal value `optQ`, then extract
  -- a `{0, 1}` primal-optimal column covering `y₀` as an extreme point of the optimal face `F`.
  let Q := {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ ∀ i, 1 ≤ (A_ℝ *ᵥ y) i}
  let Q_bdd := {y : n → ℝ | (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ ∀ i, 1 ≤ (A_ℝ *ᵥ y) i}
  obtain ⟨hQ_bdd_rat, hQ_bdd_bdd⟩ := isRationalPolyhedron_boundedCoveringPolyhedron A
  let y' : n → ℝ := fun j ↦ min (y_star j) 1
  have hy'_nonneg : ∀ j, 0 ≤ y' j := fun j ↦
    le_min (hy_opt.isIneqPrimalFeasible.nonneg j) zero_le_one
  have hy'_mem : y' ∈ Q_bdd := by
    refine ⟨fun j ↦ ⟨hy'_nonneg j, min_le_right _ _⟩, fun i ↦ ?_⟩
    by_cases hex : ∃ j₀ : n, A i j₀ = 1 ∧ 1 ≤ y_star j₀
    · obtain ⟨j₀, hj₀, h1le⟩ := hex
      have hy'j₀ : y' j₀ = 1 := min_eq_right h1le
      simpa [A_ℝ, hy'j₀] using le_mulVec_of_isZeroOne hA.isZeroOne hy'_nonneg hj₀
    · push Not at hex
      have heq_sum : (A_ℝ *ᵥ y') i = (A_ℝ *ᵥ y_star) i := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases hA.isZeroOne i j with h0 | h1
        · simp [A_ℝ, h0]
        · have hyj : y_star j < 1 := hex j h1
          simp [y', min_eq_left hyj.le]
      rw [heq_sum]
      exact hy_opt.isIneqPrimalFeasible.le_mulVec i
  obtain ⟨y_bdd, hy_bdd_ext, hy_bdd_rat, hy_bdd_max⟩ :=
    exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron hQ_bdd_rat hQ_bdd_bdd
      ⟨y', hy'_mem⟩ (-ones_n)
  have hy_bdd_val : ones_n ⬝ᵥ y_bdd = ones_n ⬝ᵥ y_star := by
    have hle1 : ones_n ⬝ᵥ y_bdd ≤ ones_n ⬝ᵥ y' := by
      have hmax := hy_bdd_max hy'_mem
      simpa [neg_dotProduct] using hmax
    have hle2 : ones_n ⬝ᵥ y' ≤ ones_n ⬝ᵥ y_star :=
      Finset.sum_le_sum fun j _ ↦ by simp [ones_n, y']
    have hge : ones_n ⬝ᵥ y_star ≤ ones_n ⬝ᵥ y_bdd :=
      hy_opt.le_dotProduct ⟨hy_bdd_ext.1.2, fun j ↦ (hy_bdd_ext.1.1 j).1⟩
    linarith
  choose q_b hq_b using mem_ratPoints_iff.mp hy_bdd_rat
  let optQ : ℚ := ∑ j : n, q_b j
  have hoptQ : (optQ : ℝ) = ones_n ⬝ᵥ y_bdd := by
    simp only [optQ, ones_n, dotProduct, one_mul, Rat.cast_sum, hq_b]
  let F := {y : n → ℝ | (∀ j, 0 ≤ y j) ∧ (∀ i, 1 ≤ (A_ℝ *ᵥ y) i) ∧ ones_n ⬝ᵥ y ≤ (optQ : ℝ)}
  obtain ⟨hF_rat, hF_bdd⟩ := isRationalPolyhedron_coveringOptimalFace A optQ
  have hy_bdd_F : y_bdd ∈ F :=
    ⟨fun j ↦ (hy_bdd_ext.1.1 j).1, hy_bdd_ext.1.2, hoptQ.symm ▸ le_rfl⟩
  obtain ⟨y₀, hy₀_ext⟩ :=
    (convexHull_extremePoints_of_isRationalPolyhedron_of_isBounded hF_rat hF_bdd
      ⟨y_bdd, hy_bdd_F⟩).1
  have hF_eq : F = {y ∈ Q | ones_n ⬝ᵥ y ≤ (optQ : ℝ)} := by
    ext y; simp only [F, Q, Set.mem_ofPred_eq, and_assoc]
  have hy₀_F_ext : y₀ ∈ Set.extremePoints ℝ {y ∈ Q | ones_n ⬝ᵥ y ≤ (optQ : ℝ)} :=
    hF_eq ▸ (hy₀_ext : y₀ ∈ Set.extremePoints ℝ F)
  have hy₀_Q_ext : y₀ ∈ Set.extremePoints ℝ Q :=
    mem_extremePoints_of_mem_extremePoints_le_min (c := ones_n) (opt := (optQ : ℝ))
      (fun y hy ↦ by rw [hoptQ, hy_bdd_val]; exact hy_opt.le_dotProduct ⟨hy.2, hy.1⟩)
      hy₀_F_ext
  have hy₀_bin : ∀ j, y₀ j = 0 ∨ y₀ j = 1 :=
    hA.extremePoints_coveringPolyhedron_subset_zeroOne hy₀_Q_ext
  have hy₀_val : ones_n ⬝ᵥ y₀ = ones_n ⬝ᵥ y_star := by
    have hge : ones_n ⬝ᵥ y_star ≤ ones_n ⬝ᵥ y₀ :=
      hy_opt.le_dotProduct ⟨hy₀_Q_ext.1.2, hy₀_Q_ext.1.1⟩
    have hle : ones_n ⬝ᵥ y₀ ≤ ones_n ⬝ᵥ y_star := by
      linarith [hy₀_ext.1.2.2, hoptQ, hy_bdd_val]
    exact le_antisymm hle hge
  -- Step 4: Convert binary optimal vectors `x₀`, `y₀` into `S : Finset m` and `T : Finset n`.
  let S : Finset m := Finset.univ.filter fun i ↦ x₀ i = 1
  let T : Finset n := Finset.univ.filter fun j ↦ y₀ j = 1
  have hS_pack (j : n) : (S.filter fun i ↦ A i j = 1).card ≤ 1 := by
    have hcard_real : ((S.filter fun i ↦ A i j = 1).card : ℝ) = (A_ℝᵀ *ᵥ x₀) j := by
      have hflt : (S.filter fun i ↦ A i j = 1) =
          Finset.univ.filter fun i ↦ x₀ i = 1 ∧ A i j = 1 := by
        ext i; simp [S]
      rw [hflt, Finset.card_filter]
      simp only [mulVec, dotProduct, transpose_apply, A_ℝ, map_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hx₀_bin i with hi | hi <;> rcases hA.isZeroOne i j with hj | hj <;>
        simp [hi, hj]
    have hle1 : ((S.filter fun i ↦ A i j = 1).card : ℝ) ≤ 1 := by
      rw [hcard_real, ← hA_T_map]
      exact hx₀_ext.1.2 j
    exact_mod_cast hle1
  have hT_cov (i : m) : ∃ j ∈ T, A i j = 1 := by
    by_contra! hno
    have h0 : (A_ℝ *ᵥ y₀) i = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rcases hy₀_bin j with hj0 | hj1
      · simp [hj0]
      · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩
        have hne1 := hno j hjT
        have hA0 : A i j = 0 := (hA.isZeroOne i j).resolve_right hne1
        simp [A_ℝ, hA0]
    linarith [hy₀_Q_ext.1.2 i]
  have hcard_eq : S.card = T.card := by
    have hreal : (S.card : ℝ) = (T.card : ℝ) := by
      rw [card_filter_eq_ones_dotProduct hx₀_bin, card_filter_eq_ones_dotProduct hy₀_bin]
      simpa [ones_m, ones_n] using hx₀_val.trans (hval_eq.symm.trans hy₀_val.symm)
    exact_mod_cast hreal
  exact ⟨S, T, hS_pack, hT_cov, hcard_eq⟩

/-- **Min–max packing–covering equality (`sSup` = `sInf`).** For any balanced zero–one integer
matrix `A : Matrix m n ℤ` (`[Finite m]`, `[Finite n]`) with no all-zero rows, the supremum of
row-packing cardinalities equals the infimum of column-covering cardinalities. -/
theorem IsBalanced.sSup_rowPacking_eq_sInf_colCovering
    {m n : Type*} [Finite m] [Finite n] {A : Matrix m n ℤ}
    (hA : A.IsBalanced) (hrow : ∀ i : m, ∃ j : n, A i j = 1) :
    sSup ((Finset.card : Finset m → ℕ) ''
      {S : Finset m | ∀ j : n, (S.filter fun i ↦ A i j = 1).card ≤ 1}) =
    sInf ((Finset.card : Finset n → ℕ) ''
      {T : Finset n | ∀ i : m, ∃ j ∈ T, A i j = 1}) := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  let packCards : Set ℕ := (Finset.card : Finset m → ℕ) ''
    {S : Finset m | ∀ j : n, (S.filter fun i ↦ A i j = 1).card ≤ 1}
  let covCards : Set ℕ := (Finset.card : Finset n → ℕ) ''
    {T : Finset n | ∀ i : m, ∃ j ∈ T, A i j = 1}
  have hpack_ne : packCards.Nonempty :=
    ⟨0, ∅, fun j ↦ by simp, rfl⟩
  have hpack_bdd : BddAbove packCards :=
    ⟨Fintype.card m, by rintro _ ⟨S, _, rfl⟩; exact Finset.card_le_univ S⟩
  have hcov_ne : covCards.Nonempty :=
    ⟨(Finset.univ : Finset n).card, Finset.univ, fun i ↦ by
      obtain ⟨j, hj⟩ := hrow i
      exact ⟨j, Finset.mem_univ j, hj⟩, rfl⟩
  obtain ⟨S₀, T₀, hS₀, hT₀, hcard₀⟩ := hA.exists_zeroOne_rowPacking_eq_colCovering hrow
  have hle : sSup packCards ≤ sInf covCards := by
    refine csSup_le hpack_ne ?_
    rintro _ ⟨S, hS, rfl⟩
    refine le_csInf hcov_ne ?_
    rintro _ ⟨T, hT, rfl⟩
    exact rowPacking_card_le_colCovering_card hS hT
  have hge : sInf covCards ≤ sSup packCards := by
    calc
      sInf covCards ≤ T₀.card := Nat.sInf_le ⟨T₀, hT₀, rfl⟩
      _ = S₀.card := hcard₀.symm
      _ ≤ sSup packCards := le_csSup hpack_bdd ⟨S₀, hS₀, rfl⟩
  exact le_antisymm hle hge

/-- **Integral column-packing / row-covering duality.** For any balanced zero–one integer matrix
`A : Matrix m n ℤ` (`[Finite m]`, `[Finite n]`) with no all-zero columns, there exist a row
covering `S : Finset m` and a column packing `T : Finset n` of equal cardinality `T.card = S.card`.
-/
theorem IsBalanced.exists_zeroOne_colPacking_eq_rowCovering
    {m n : Type*} [Finite m] [Finite n] {A : Matrix m n ℤ}
    (hA : A.IsBalanced) (hcol : ∀ j : n, ∃ i : m, A i j = 1) :
    ∃ (S : Finset m) (T : Finset n),
      (∀ i : m, (T.filter fun j ↦ A i j = 1).card ≤ 1) ∧
        (∀ j : n, ∃ i ∈ S, A i j = 1) ∧ T.card = S.card := by
  obtain ⟨T, S, hT_pack, hS_cov, hcard⟩ :=
    hA.transpose.exists_zeroOne_rowPacking_eq_colCovering hcol
  exact ⟨S, T, hT_pack, hS_cov, hcard⟩

/-- **Symmetric square specialization of packing–covering duality.** For any symmetric balanced
zero–one matrix `A : Matrix n n ℤ` (`A.IsSymm`) with no all-zero rows, there exist subsets
`S T : Finset n` such that `S` hits every row at most once, `T` hits every row at least once, and
`S.card = T.card`. -/
theorem IsBalanced.exists_zeroOne_symm_packing_eq_covering
    {n : Type*} [Finite n] {A : Matrix n n ℤ}
    (hSymm : A.IsSymm) (hA : A.IsBalanced) (hrow : ∀ i : n, ∃ j : n, A i j = 1) :
    ∃ S T : Finset n,
      (∀ i : n, (S.filter fun j ↦ A i j = 1).card ≤ 1) ∧
        (∀ i : n, ∃ j ∈ T, A i j = 1) ∧ S.card = T.card := by
  obtain ⟨S, T, hS, hT, hcard⟩ := hA.exists_zeroOne_rowPacking_eq_colCovering hrow
  refine ⟨S, T, fun i ↦ ?_, hT, hcard⟩
  simpa [hSymm.apply] using hS i

end PackingCoveringDuality

/-! ### Positive balanced witness and odd-cycle separation on `Fin 3` -/

section Witnesses

/-- The `3 × 3` symmetric closed-neighborhood matrix of the `3`-vertex path `P_3`, with rows
`(1, 1, 0)`, `(1, 1, 1)`, and `(0, 1, 1)`. -/
@[expose] def pathThreeNeighborhoodMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `pathThreeNeighborhoodMatrix`. -/
lemma pathThreeNeighborhoodMatrix_def :
    pathThreeNeighborhoodMatrix = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 1, 2 | 2, 1 | 2, 2 => 1
      | _, _ => 0 :=
  rfl

/-- `pathThreeNeighborhoodMatrix` is symmetric. -/
theorem isSymm_pathThreeNeighborhoodMatrix : pathThreeNeighborhoodMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Positive witness on `Fin 3`: `pathThreeNeighborhoodMatrix` is a balanced zero–one matrix. -/
theorem isBalanced_pathThreeNeighborhoodMatrix : pathThreeNeighborhoodMatrix.IsBalanced := by
  rw [Matrix.isBalanced_iff_no_two_sum_odd_submatrix]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide, ?_⟩
  intro k hodd hk f g hf hg ⟨hrow, _⟩
  have hk_le : k ≤ 3 := by simpa using Fintype.card_le_of_injective f hf
  have hk3 : k = 3 := by omega
  subst hk3
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, rfl⟩
  obtain ⟨i₁, hi₁⟩ := hf_bij.2 1
  have hsum : ∑ j : Fin 3, pathThreeNeighborhoodMatrix (f i₁) (g j) =
      ∑ j : Fin 3, pathThreeNeighborhoodMatrix 1 j := by
    rw [hi₁]
    exact Fintype.sum_bijective g hg_bij _ _ fun _ ↦ rfl
  have h3 : ∑ j : Fin 3, pathThreeNeighborhoodMatrix 1 j = 3 := by decide
  linarith [hrow i₁]

/-- Negative witness on `Fin 3`: the zero–one matrix `oddCycleSumMatrix` is not balanced. -/
theorem not_isBalanced_oddCycleSumMatrix : ¬ oddCycleSumMatrix.IsBalanced := by
  intro hB
  refine hB.2 3 id id ⟨by decide, le_rfl, Function.injective_id, Function.injective_id,
    fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> decide

/-- Nontrivial positive and negative separation witness for `Matrix.IsBalanced` on `3 × 3`
zero–one integer matrices. -/
theorem exists_nontrivial_isBalanced_separation :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ,
      A.IsZeroOne ∧ A.IsBalanced ∧ B.IsZeroOne ∧ ¬ B.IsBalanced :=
  ⟨pathThreeNeighborhoodMatrix, oddCycleSumMatrix,
    isBalanced_pathThreeNeighborhoodMatrix.isZeroOne, isBalanced_pathThreeNeighborhoodMatrix,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    not_isBalanced_oddCycleSumMatrix⟩

private lemma oddCycleSumMatrix_mulVec (x : Fin 3 → ℝ) (i : Fin 3) :
    Matrix.mulVec (oddCycleSumMatrix.map (Int.cast : ℤ → ℝ)) x i =
      match i with
      | 0 => x 0 + x 1
      | 1 => x 1 + x 2
      | 2 => x 0 + x 2 := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, oddCycleSumMatrix_def]

/-- Sharpness witness on `Fin 3 → ℝ`: `(1/2, 1/2, 1/2)` is an extreme point outside `intPoints`
of the set-covering polyhedron `{y ≥ 0 | 1 ≤ oddCycleSumMatrix *ᵥ y}`. -/
theorem half_mem_extremePoints_oddCycle_coveringPolyhedron :
    (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈
      Set.extremePoints ℝ
        {y : Fin 3 → ℝ | (∀ j, 0 ≤ y j) ∧
          ∀ i, 1 ≤ Matrix.mulVec (oddCycleSumMatrix.map (Int.cast : ℤ → ℝ)) y i} \
        intPoints (Fin 3) := by
  refine ⟨⟨⟨fun _ ↦ by norm_num, fun i ↦ by
      rw [oddCycleSumMatrix_mulVec]; fin_cases i <;> norm_num⟩, ?_⟩, ?_⟩
  · intro y hy z hz hseg
    have hy01 : 1 ≤ y 0 + y 1 := by simpa [oddCycleSumMatrix_mulVec] using hy.2 0
    have hy12 : 1 ≤ y 1 + y 2 := by simpa [oddCycleSumMatrix_mulVec] using hy.2 1
    have hy02 : 1 ≤ y 0 + y 2 := by simpa [oddCycleSumMatrix_mulVec] using hy.2 2
    have hz01 : 1 ≤ z 0 + z 1 := by simpa [oddCycleSumMatrix_mulVec] using hz.2 0
    have hz12 : 1 ≤ z 1 + z 2 := by simpa [oddCycleSumMatrix_mulVec] using hz.2 1
    have hz02 : 1 ≤ z 0 + z 2 := by simpa [oddCycleSumMatrix_mulVec] using hz.2 2
    rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
    have h0 := congrFun heq 0
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
    have eq_one : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v → a * u + b * v = 1 → u = 1 := by
      intro u v hu hv huv
      by_contra hne
      have hlt : 1 < u := lt_of_le_of_ne hu (Ne.symm hne)
      have ha_lt : a * 1 < a * u := mul_lt_mul_of_pos_left hlt ha
      have hb_le : b * 1 ≤ b * v := mul_le_mul_of_nonneg_left hv hb.le
      linarith
    have hy01_eq : y 0 + y 1 = 1 := eq_one _ _ hy01 hz01 (by linarith)
    have hy12_eq : y 1 + y 2 = 1 := eq_one _ _ hy12 hz12 (by linarith)
    have hy02_eq : y 0 + y 2 = 1 := eq_one _ _ hy02 hz02 (by linarith)
    have hy0 : y 0 = 1 / 2 := by linarith
    have hy1 : y 1 = 1 / 2 := by linarith
    have hy2 : y 2 = 1 / 2 := by linarith
    ext i
    fin_cases i <;> [exact hy0; exact hy1; exact hy2]
  · intro hint
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hint 0
    have hfloor : (⌊(1 / 2 : ℝ)⌋ : ℝ) = 1 / 2 := by rw [← hz, Int.floor_intCast]
    have h0 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [h0] at hfloor
    norm_num at hfloor

private lemma oddCycle_not_packing_pair {S : Finset (Fin 3)} {i₁ i₂ j : Fin 3}
    (hS : ∀ k, (S.filter fun i ↦ oddCycleSumMatrix i k = 1).card ≤ 1)
    (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hne : i₁ ≠ i₂)
    (h1 : oddCycleSumMatrix i₁ j = 1) (h2 : oddCycleSumMatrix i₂ j = 1) : False := by
  have h0 := hS j
  have h1lt : 1 < (S.filter fun i ↦ oddCycleSumMatrix i j = 1).card :=
    Finset.one_lt_card.mpr ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, h1⟩,
      i₂, Finset.mem_filter.mpr ⟨hi₂, h2⟩, hne⟩
  omega

/-- Combined packing–covering duality witness separating balanced `pathThreeNeighborhoodMatrix`
(binary vertices and `|S| = |T| = 1`) from non-balanced `oddCycleSumMatrix` (half-integral
extreme points in both packing and covering polyhedra and strict gap `|S| ≤ 1 < 2 ≤ |T|`). -/
theorem exists_nontrivial_balanced_packing_covering_witness :
    (∃ (S T : Finset (Fin 3)),
      (∀ j, (S.filter fun i ↦ pathThreeNeighborhoodMatrix i j = 1).card ≤ 1) ∧
      (∀ i, ∃ j ∈ T, pathThreeNeighborhoodMatrix i j = 1) ∧
      S.card = T.card ∧ S.card = 1) ∧
    ((fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈
      Set.extremePoints ℝ
        {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
          ∀ i, Matrix.mulVec (oddCycleSumMatrix.map (Int.cast : ℤ → ℝ)) x i ≤ 1} \
        intPoints (Fin 3)) ∧
    ((fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈
      Set.extremePoints ℝ
        {y : Fin 3 → ℝ | (∀ j, 0 ≤ y j) ∧
          ∀ i, 1 ≤ Matrix.mulVec (oddCycleSumMatrix.map (Int.cast : ℤ → ℝ)) y i} \
        intPoints (Fin 3)) ∧
    (∀ S : Finset (Fin 3),
      (∀ j, (S.filter fun i ↦ oddCycleSumMatrix i j = 1).card ≤ 1) → S.card ≤ 1) ∧
    (∀ T : Finset (Fin 3),
      (∀ i, ∃ j ∈ T, oddCycleSumMatrix i j = 1) → 2 ≤ T.card) := by
  have hpack_eq :
      {x : Fin 3 → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        ∀ i, Matrix.mulVec (oddCycleSumMatrix.map (Int.cast : ℤ → ℝ)) x i ≤ 1} =
      oddCycleSumPolytope := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_oddCycleSumPolytope_iff, oddCycleSumMatrix_mulVec]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
    fin_cases i <;> assumption
  refine ⟨⟨{1}, {1}, fun j ↦ by fin_cases j <;> decide,
      fun i ↦ ⟨1, by simp, by fin_cases i <;> decide⟩, rfl, rfl⟩,
    hpack_eq ▸ half_mem_extremePoints_oddCycleSumPolytope,
    half_mem_extremePoints_oddCycle_coveringPolyhedron, ?_, ?_⟩
  · intro S hS
    by_contra! h2
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp h2
    fin_cases i₁ <;> fin_cases i₂ <;> simp at hne
    · exact oddCycle_not_packing_pair (j := 1) hS hi₁ hi₂ (by decide) (by decide) (by decide)
    · exact oddCycle_not_packing_pair (j := 0) hS hi₁ hi₂ (by decide) (by decide) (by decide)
    · exact oddCycle_not_packing_pair (j := 1) hS hi₁ hi₂ (by decide) (by decide) (by decide)
    · exact oddCycle_not_packing_pair (j := 2) hS hi₁ hi₂ (by decide) (by decide) (by decide)
    · exact oddCycle_not_packing_pair (j := 0) hS hi₁ hi₂ (by decide) (by decide) (by decide)
    · exact oddCycle_not_packing_pair (j := 2) hS hi₁ hi₂ (by decide) (by decide) (by decide)
  · intro T hT
    by_contra! hlt
    have hcase : T.card = 0 ∨ T.card = 1 := by omega
    rcases hcase with h0 | h1
    · obtain ⟨j, hj, _⟩ := hT 0
      rw [Finset.card_eq_zero.mp h0] at hj
      exact Finset.notMem_empty j hj
    · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp h1
      fin_cases j₀
      · obtain ⟨j, hj, hij⟩ := hT 1
        simp only [Finset.mem_singleton] at hj
        rw [hj, oddCycleSumMatrix_def] at hij
        simp at hij
      · obtain ⟨j, hj, hij⟩ := hT 2
        simp only [Finset.mem_singleton] at hj
        rw [hj, oddCycleSumMatrix_def] at hij
        simp at hij
      · obtain ⟨j, hj, hij⟩ := hT 0
        simp only [Finset.mem_singleton] at hj
        rw [hj, oddCycleSumMatrix_def] at hij
        simp at hij

end Witnesses

end Matrix
