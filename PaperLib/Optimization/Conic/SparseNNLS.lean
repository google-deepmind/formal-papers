/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.NonnegativeLeastSquares

/-!
# Conic Carathéodory Reduction and Sparse NNLS Solutions

Carathéodory-type sparsity reduction for finitely generated convex cones `{A x : x ≥ 0}` and its
consequences for Non-Negative Least Squares (NNLS), $\min_{x \in \mathbb{R}_{\ge 0}^n}
\frac{1}{2} \lVert A x - b \rVert_2^2$, over finite index types `m` and `n`:

1. **Conic Carathéodory theorem (`NNLS.exists_conicCaratheodory`)**: every vector `A x` with
   `x ∈ ProperCone.nonnegOrthant n` admits a representation `(reducedMatrix A T) *ᵥ u` on a
   column-injective subset `T : Finset n` with `T.card ≤ Fintype.card m` and strictly positive
   weights `u j > 0` for `j : T`.
2. **Sparse conic representation (`NNLS.exists_sparse_mulVec_eq`)**: every `A x` with `x ≥ 0`
   equals `A y` for some `y ≥ 0` with at most `Fintype.card m` nonzero entries.
3. **Sparse NNLS attainment (`NNLS.exists_isPrimalOptimal_card_support_le`,
   `NNLS.exists_isPrimalOptimal_eq_of_mem_cone`)**: every finite-dimensional NNLS problem `(A, b)`
   admits a global primal optimal solution supported on at most `Fintype.card m` columns; when `b`
   lies in `{A y : y ≥ 0}`, that sparse optimal solution satisfies `A x = b` exactly.

## Main declarations

- `NNLS.exists_conicCaratheodory`
- `NNLS.exists_sparse_mulVec_eq`
- `NNLS.exists_isPrimalOptimal_card_support_le`
- `NNLS.exists_isPrimalOptimal_eq_of_mem_cone`

## References

* Alvise Sommariva, Marco Vianello, *TetraFreeQ: tetrahedra-free quadrature on polyhedral
  elements*, arXiv:2211.16620 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace NNLS

section SparseCaratheodoryAndNNLS

private lemma exists_injective_support_mulVec_eq {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (hx : x ∈ ProperCone.nonnegOrthant n) :
    ∃ (T : Finset n) (u : EuclideanSpace ℝ T),
      Function.Injective (reducedMatrix A T).toEuclideanLin ∧ (∀ j : T, 0 < u j) ∧
      WithLp.toLp 2 ((reducedMatrix A T) *ᵥ u.ofLp) = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  let supp (z : EuclideanSpace ℝ n) : Finset n := Finset.univ.filter fun j ↦ z j ≠ 0
  suffices h : ∀ k : ℕ, ∀ z ∈ ProperCone.nonnegOrthant n, (supp z).card = k →
      ∃ (T : Finset n) (u : EuclideanSpace ℝ T),
        Function.Injective (reducedMatrix A T).toEuclideanLin ∧
        (∀ j : T, 0 < u j) ∧
        WithLp.toLp 2 ((reducedMatrix A T) *ᵥ u.ofLp) = WithLp.toLp 2 (A *ᵥ z.ofLp) from
    h (supp x).card x hx rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hz hcard; let S := supp z
    by_cases hinj : Function.Injective (reducedMatrix A S).toEuclideanLin
    · refine ⟨S, restrict S z, hinj, fun j ↦ ?_, ?_⟩
      · exact lt_of_le_of_ne (hz j.val) (Ne.symm (Finset.mem_filter.mp j.property).2)
      · rw [reducedMatrix_mul_eq_mul_zeroPad, zeroPad_restrict_of_eq_zero S]
        exact fun j hj ↦ by_contra fun hne ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    · rw [injective_iff_map_eq_zero] at hinj
      push Not at hinj
      obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := hinj
      obtain ⟨j₁, hj₁⟩ : ∃ j : S, w₀ j ≠ 0 :=
        by_contra fun hall ↦ hw₀_ne (by push Not at hall; ext j; exact hall j)
      let w : EuclideanSpace ℝ S := if 0 < w₀ j₁ then w₀ else -w₀
      have hw_ker : (reducedMatrix A S).toEuclideanLin w = 0 := by
        dsimp only [w]; split_ifs <;> simp [hw₀_ker]
      let P : Finset S := Finset.univ.filter fun j : S ↦ 0 < w j
      have hP_ne : P.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by
        dsimp only [w]; split_ifs with hgt
        · exact hgt
        · simpa using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hgt) hj₁)⟩⟩
      obtain ⟨j₀, hj₀_P, hj₀_min⟩ := P.exists_min_image (fun j : S ↦ z j.val / w j) hP_ne
      let t := z j₀.val / w j₀; have hwj₀ : 0 < w j₀ := (Finset.mem_filter.mp hj₀_P).2
      have ht_pos : 0 < t :=
        div_pos (lt_of_le_of_ne (hz j₀.val) (Ne.symm (Finset.mem_filter.mp j₀.property).2)) hwj₀
      let z' := z - t • zeroPad S w
      have hz'_nn : z' ∈ ProperCone.nonnegOrthant n := fun j ↦ by
        simp only [z', WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hj : j ∈ S
        · rw [zeroPad_apply_of_mem S w hj]; by_cases hwp : 0 < w ⟨j, hj⟩
          · linarith [(le_div_iff₀ hwp).mp (hj₀_min ⟨j, hj⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwp⟩))]
          · linarith [hz j, mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hwp)]
        · rw [zeroPad_apply_of_notMem S w hj, mul_zero, sub_zero]; exact hz j
      have hz'_mul : WithLp.toLp 2 (A *ᵥ z'.ofLp) = WithLp.toLp 2 (A *ᵥ z.ofLp) := by
        have hpw := (reducedMatrix_mul_eq_mul_zeroPad A S w).symm.trans hw_ker
        ext i; have hi := congrArg (fun v : EuclideanSpace ℝ m ↦ v.ofLp i) hpw
        simp only [WithLp.ofLp_zero, Pi.zero_apply] at hi
        simp [z', Matrix.mulVec_sub, Matrix.mulVec_smul, hi]
      have hsupp_sub : supp z' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ by
        by_contra hnotS
        have hzj0 : z j = 0 := by_contra fun hzj ↦
          hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩)
        exact (Finset.mem_filter.mp hj).2 (by
          change z.ofLp j - t * (zeroPad S w).ofLp j = 0
          rw [zeroPad_apply_of_notMem S w hnotS, mul_zero, sub_zero]; exact hzj0), fun heq ↦
        (Finset.mem_filter.mp (heq.symm ▸ j₀.property : j₀.val ∈ supp z')).2 (by
          change z.ofLp j₀.val - t * (zeroPad S w).ofLp j₀.val = 0
          rw [zeroPad_apply_of_mem S w j₀.property]; dsimp only [t]
          rw [div_mul_cancel₀ _ hwj₀.ne', sub_self])⟩
      obtain ⟨T, u, hT_inj, hu_pos, hT_eq⟩ :=
        ih (supp z').card (hcard ▸ Finset.card_lt_card hsupp_sub) z' hz'_nn rfl
      exact ⟨T, u, hT_inj, hu_pos, hT_eq.trans hz'_mul⟩

variable {m n : Type*} [Fintype m]

/-- **Conic Carathéodory theorem**: every vector `A x` in the finitely generated cone
`{A x : x ≥ 0}` can be represented as `A_T u` on a column-injective subset `T : Finset n` with
`T.card ≤ Fintype.card m` and strictly positive coordinates `u j > 0` on `T`. -/
theorem exists_conicCaratheodory [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (hx : x ∈ ProperCone.nonnegOrthant n) :
    ∃ (T : Finset n) (u : EuclideanSpace ℝ T),
      Function.Injective (reducedMatrix A T).toEuclideanLin ∧ T.card ≤ Fintype.card m ∧
      (∀ j : T, 0 < u j) ∧
      WithLp.toLp 2 ((reducedMatrix A T) *ᵥ u.ofLp) = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  obtain ⟨T, u, hT_inj, hu_pos, hT_eq⟩ := exists_injective_support_mulVec_eq A x hx
  have hle : T.card ≤ Fintype.card m := by
    have hrank := LinearMap.finrank_le_finrank_of_injective hT_inj
    simpa [finrank_euclideanSpace, Fintype.card_coe] using hrank
  exact ⟨T, u, hT_inj, hle, hu_pos, hT_eq⟩

/-- **Sparse conic representation**: every `A x` with `x ∈ ProperCone.nonnegOrthant n` equals
`A y` for some `y ∈ ProperCone.nonnegOrthant n` with at most `Fintype.card m` nonzero entries. -/
theorem exists_sparse_mulVec_eq [Fintype n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (hx : x ∈ ProperCone.nonnegOrthant n) :
    ∃ y ∈ ProperCone.nonnegOrthant n,
      (Finset.univ.filter fun j ↦ y j ≠ 0).card ≤ Fintype.card m ∧
      A *ᵥ y.ofLp = A *ᵥ x.ofLp := by
  classical
  obtain ⟨T, u, _, hcard, hu_pos, hT_eq⟩ := exists_conicCaratheodory A x hx
  refine ⟨zeroPad T u, (zeroPad_mem_nonnegOrthant_iff T u).mpr fun j ↦ (hu_pos j).le, ?_, ?_⟩
  · refine (Finset.card_le_card fun j hj ↦ ?_).trans hcard
    by_contra hjT
    exact (Finset.mem_filter.mp hj).2 (zeroPad_apply_of_notMem T u hjT)
  · have hmul := (reducedMatrix_mul_eq_mul_zeroPad A T u).symm.trans hT_eq
    exact congrArg WithLp.ofLp hmul

/-- **Sparse NNLS attainment**: every finite-dimensional NNLS problem `(A, b)` admits a global
primal optimal solution supported on at most `Fintype.card m` columns. -/
theorem exists_isPrimalOptimal_card_support_le [Fintype n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    ∃ x : EuclideanSpace ℝ n, IsPrimalOptimal A b x ∧
      (Finset.univ.filter fun j ↦ x j ≠ 0).card ≤ Fintype.card m := by
  classical
  let L := Finset.univ.filter fun T : Finset n ↦
    Function.Injective (reducedMatrix A T).toEuclideanLin
  let optU (T : Finset n) (hT : Function.Injective (reducedMatrix A T).toEuclideanLin) :=
    Classical.choose (existsUnique_isPrimalOptimal_of_injective hT b)
  let val (T : Finset n) : ℝ :=
    if hT : Function.Injective (reducedMatrix A T).toEuclideanLin then
      primalObj (reducedMatrix A T) b (optU T hT) else 0
  obtain ⟨T₀, hT₀_L, hT₀_min⟩ := L.exists_min_image val
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, fun u v _ ↦ Subsingleton.elim u v⟩⟩
  have hT₀_inj := (Finset.mem_filter.mp hT₀_L).2
  have hoptU (T : Finset n) (hT : Function.Injective (reducedMatrix A T).toEuclideanLin) :=
    (Classical.choose_spec (existsUnique_isPrimalOptimal_of_injective hT b)).1
  have hopt : IsPrimalOptimal A b (zeroPad T₀ (optU T₀ hT₀_inj)) := by
    refine ⟨(zeroPad_mem_nonnegOrthant_iff T₀ _).mpr (hoptU T₀ hT₀_inj).1, fun y hy ↦ ?_⟩
    obtain ⟨T, u, hT_inj, _, hu_pos, hT_eq⟩ := exists_conicCaratheodory A y hy
    have hval_le := hT₀_min T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_inj⟩)
    simp only [val, dite_eq_left hT₀_inj, dite_eq_left hT_inj] at hval_le
    calc primalObj A b (zeroPad T₀ (optU T₀ hT₀_inj))
        = primalObj (reducedMatrix A T₀) b (optU T₀ hT₀_inj) :=
          (primalObj_reducedMatrix_eq_primalObj_zeroPad A b T₀ _).symm
      _ ≤ primalObj (reducedMatrix A T) b (optU T hT_inj) := hval_le
      _ ≤ primalObj (reducedMatrix A T) b u := (hoptU T hT_inj).2 u (fun j ↦ (hu_pos j).le)
      _ = primalObj A b y := by rw [primalObj_def, primalObj_def, hT_eq]
  have hcard : T₀.card ≤ Fintype.card m := by
    have hrank := LinearMap.finrank_le_finrank_of_injective hT₀_inj
    simpa [finrank_euclideanSpace, Fintype.card_coe] using hrank
  refine ⟨zeroPad T₀ (optU T₀ hT₀_inj), hopt, (Finset.card_le_card fun j hj ↦ ?_).trans hcard⟩
  by_contra hjT
  exact (Finset.mem_filter.mp hj).2 (zeroPad_apply_of_notMem T₀ _ hjT)

/-- When `b` lies in the conic hull `{A y : y ≥ 0}`, every sparse primal optimal NNLS solution
matches `b` exactly (`A x = b`), yielding a sparse nonnegative solution of `A x = b` with at most
`Fintype.card m` nonzero entries. -/
theorem exists_isPrimalOptimal_eq_of_mem_cone [Fintype n]
    (A : Matrix m n ℝ) {b : EuclideanSpace ℝ m}
    (hb : ∃ y ∈ ProperCone.nonnegOrthant n, WithLp.toLp 2 (A *ᵥ y.ofLp) = b) :
    ∃ x : EuclideanSpace ℝ n, IsPrimalOptimal A b x ∧
      WithLp.toLp 2 (A *ᵥ x.ofLp) = b ∧
      (Finset.univ.filter fun j ↦ x j ≠ 0).card ≤ Fintype.card m := by
  classical
  obtain ⟨y, hy, hyb⟩ := hb
  obtain ⟨x, hx, hcard⟩ := exists_isPrimalOptimal_card_support_le A b
  have hle : primalObj A b x ≤ 0 := by
    simpa [primalObj_def, hyb] using hx.2 y hy
  have hzero : ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ = 0 := by
    have hsq : ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 ≤ 0 := by
      rw [primalObj_def] at hle; linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact ⟨x, hx, sub_eq_zero.mp (norm_eq_zero.mp hzero), hcard⟩

end SparseCaratheodoryAndNNLS

end NNLS

end
