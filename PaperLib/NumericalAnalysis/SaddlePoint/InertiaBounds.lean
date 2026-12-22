module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Inertia and Silvester–Wathen Spectral Bounds for Symmetric Saddle-Point Systems

Textbook spectral foundations for symmetric 2 × 2 block saddle-point matrices
`fromBlocks A Bᵀ B (-C)` over finite index spaces `n ⊕ m`:

1. **Symmetric PSD operator-square bound (`Matrix.IsSymm.dotProduct_mulVec_self_le_of_nonneg`)**:
   if `H` is symmetric and `0 ≤ u ⬝ᵥ (H *ᵥ u) ≤ c * (u ⬝ᵥ u)` for all `u`, then
   `(H *ᵥ x) ⬝ᵥ (H *ᵥ x) ≤ c * (x ⬝ᵥ (H *ᵥ x))`.
2. **Exact inertia of nonsingular symmetric saddle-point matrices
   (`Matrix.inertia_fromBlocks_saddle`)**: when `A` and `C` are positive semidefinite over `ℝ`
   and `fromBlocks A Bᵀ B (-C)` is invertible, Cauchy interlacing gives `Fintype.card n` strictly
   positive eigenvalues and `Fintype.card m` strictly negative eigenvalues.
3. **Silvester–Wathen (1994, Lemma 2.2) eigenvalue inclusion intervals
   (`Matrix.eigenvalues_fromBlocks_saddle_mem_Icc_union`,
   `Matrix.eigenvalues_fromBlocks_saddle_mem_of_posDef`)**: sharp two-interval enclosure for all
   eigenvalues of `fromBlocks A Bᵀ B (-C)` in terms of extremal Rayleigh bounds (and extremal
   eigenvalues / singular values via `Matrix.HasFullRowRank`) of `A`, `C`, and `B * Bᵀ`.
4. **Sharpness and endpoint attainment
   (`Matrix.exists_fromBlocks_saddle_inertia_bounds_fin_two`)**: concrete `Fin 2 × Fin 1`
   saddle-point system realizing both positive and negative inertia counts and eigenvalues `1` and
   `(1 ± √5) / 2`.

## Main declarations

- `Matrix.IsSymm.dotProduct_mulVec_self_le_of_nonneg`
- `Matrix.isHermitian_fromBlocks_saddle`
- `Matrix.eigenvalues_fromBlocks_saddle_ne_zero`
- `Matrix.inertia_fromBlocks_saddle`
- `Matrix.card_pos_eigenvalues_fromBlocks_saddle`
- `Matrix.card_neg_eigenvalues_fromBlocks_saddle`
- `Matrix.eigenvalues_fromBlocks_saddle_mem_Icc_of_pos`
- `Matrix.eigenvalues_fromBlocks_saddle_mem_Icc_of_neg`
- `Matrix.eigenvalues_fromBlocks_saddle_mem_Icc_union`
- `Matrix.eigenvalues_fromBlocks_saddle_mem_Icc_union_of_mulVec`
- `Matrix.eigenvalues_fromBlocks_saddle_mem_of_posDef`
- `Matrix.exists_fromBlocks_saddle_inertia_bounds_fin_two`

## References

* Susanne Bradley, Chen Greif, *Classification of Double Saddle-Point Systems*, arXiv:2605.14157
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset InnerProductSpace Matrix

namespace Matrix

private lemma dotProduct_transpose_mulVec_comm {n m R : Type*} [Fintype n] [Fintype m]
    [CommSemiring R] (B : Matrix m n R) (x : n → R) (y : m → R) :
    x ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma dotProduct_self_nonneg_real {n : Type*} [Fintype n] (u : n → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma abs_dotProduct_le_sqrt_mul_sqrt {n : Type*} [Fintype n] (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [← Real.sqrt_mul (dotProduct_self_nonneg_real u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- **Symmetric PSD operator-square bound**: if `H` is symmetric over `ℝ` and satisfies
`0 ≤ u ⬝ᵥ (H *ᵥ u) ≤ c * (u ⬝ᵥ u)` with `0 ≤ c`, then `(H *ᵥ x) ⬝ᵥ (H *ᵥ x) ≤ c * (x ⬝ᵥ (H *ᵥ x))`.
-/
theorem IsSymm.dotProduct_mulVec_self_le_of_nonneg {n : Type*} [Fintype n] {H : Matrix n n ℝ}
    (hH_symm : H.IsSymm) (hH_lo : ∀ u : n → ℝ, 0 ≤ u ⬝ᵥ (H *ᵥ u)) {c : ℝ} (hc : 0 ≤ c)
    (hH_hi : ∀ u : n → ℝ, u ⬝ᵥ (H *ᵥ u) ≤ c * (u ⬝ᵥ u)) (x : n → ℝ) :
    (H *ᵥ x) ⬝ᵥ (H *ᵥ x) ≤ c * (x ⬝ᵥ (H *ᵥ x)) := by
  set w : n → ℝ := H *ᵥ x
  have hw_nn : 0 ≤ w ⬝ᵥ w := dotProduct_self_nonneg_real w
  have hx_nn : 0 ≤ x ⬝ᵥ w := hH_lo x
  have hHw_nn : 0 ≤ w ⬝ᵥ (H *ᵥ w) := hH_lo w
  have hquad : ∀ t : ℝ, 0 ≤ x ⬝ᵥ w + 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (H *ᵥ w)) := fun t ↦ by
    have h0 := hH_lo (x + t • w)
    have hcomm : x ⬝ᵥ (H *ᵥ w) = w ⬝ᵥ w := by
      rw [← dotProduct_transpose_mulVec_comm H w x, hH_symm.eq]
    have hexp : (x + t • w) ⬝ᵥ (H *ᵥ (x + t • w)) =
        x ⬝ᵥ w + 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (H *ᵥ w)) := by
      rw [mulVec_add, mulVec_smul, show H *ᵥ x = w from rfl, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomm]
      ring
    rwa [hexp] at h0
  have hcs : (w ⬝ᵥ w) ^ 2 ≤ (x ⬝ᵥ w) * (w ⬝ᵥ (H *ᵥ w)) := by
    by_cases ha : w ⬝ᵥ (H *ᵥ w) = 0
    · by_cases hb : w ⬝ᵥ w = 0
      · simp [hb, ha]
      · have hbad := hquad (-(x ⬝ᵥ w + 1) / (2 * (w ⬝ᵥ w)))
        rw [ha, mul_zero, add_zero] at hbad
        have hcalc : 2 * (-(x ⬝ᵥ w + 1) / (2 * (w ⬝ᵥ w))) * (w ⬝ᵥ w) = -(x ⬝ᵥ w + 1) := by
          field_simp [hb]
        linarith
    · have ha_pos : 0 < w ⬝ᵥ (H *ᵥ w) := lt_of_le_of_ne hHw_nn (Ne.symm ha)
      have h0 := hquad (-(w ⬝ᵥ w) / (w ⬝ᵥ (H *ᵥ w)))
      have hmul := mul_le_mul_of_nonneg_left h0 (le_of_lt ha_pos)
      have hcalc : (w ⬝ᵥ (H *ᵥ w)) *
          (x ⬝ᵥ w + 2 * (-(w ⬝ᵥ w) / (w ⬝ᵥ (H *ᵥ w))) * (w ⬝ᵥ w) +
            (-(w ⬝ᵥ w) / (w ⬝ᵥ (H *ᵥ w))) ^ 2 * (w ⬝ᵥ (H *ᵥ w))) =
          (x ⬝ᵥ w) * (w ⬝ᵥ (H *ᵥ w)) - (w ⬝ᵥ w) ^ 2 := by
        field_simp [ha]; ring
      linarith
  have hstep : (x ⬝ᵥ w) * (w ⬝ᵥ (H *ᵥ w)) ≤ c * (x ⬝ᵥ w) * (w ⬝ᵥ w) := by
    have := mul_le_mul_of_nonneg_left (hH_hi w) hx_nn; linarith
  by_cases hw0 : w ⬝ᵥ w = 0
  · rw [hw0]; positivity
  · have hw_pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne hw_nn (Ne.symm hw0); nlinarith

/-! ### 1. Hermiticity and Inertia of Symmetric Saddle-Point Matrices -/

/-- A 2 × 2 block saddle-point matrix `fromBlocks A Bᵀ B (-C)` over `ℝ` is Hermitian
whenever `A` and `C` are Hermitian. -/
theorem isHermitian_fromBlocks_saddle {n m : Type*} {A : Matrix n n ℝ} (B : Matrix m n ℝ)
    {C : Matrix m m ℝ} (hA : A.IsHermitian) (hC : C.IsHermitian) :
    (fromBlocks A Bᵀ B (-C)).IsHermitian := by
  change (fromBlocks A Bᵀ B (-C))ᵀ = fromBlocks A Bᵀ B (-C)
  rw [fromBlocks_transpose, transpose_transpose, transpose_neg,
    (isHermitian_iff_isSymm.mp hA).eq, (isHermitian_iff_isSymm.mp hC).eq]

private lemma card_eigenvalues_eq_card_eigenvaluesInc_real {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    #{k : I | P (hM.eigenvalues k)} = #{j : Fin (Fintype.card I) | P (hM.eigenvaluesInc j)} := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h1 : #{k : I | P (hM.eigenvalues k)} =
      #{j : Fin (Fintype.card I) | P (hM.eigenvalues₀ j)} := by
    refine Finset.card_bij (fun k _ ↦ e.symm k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun j hj ↦ ⟨e j, ?_, e.symm_apply_apply j⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [IsHermitian.eigenvalues, e] using hj
  have h2 : #{j : Fin (Fintype.card I) | P (hM.eigenvalues₀ j)} =
      #{j : Fin (Fintype.card I) | P (hM.eigenvaluesInc j)} := by
    refine Finset.card_bij (fun j _ ↦ j.rev) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at hj ⊢
      exact hj
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, by simpa only [IsHermitian.eigenvaluesInc_def] using hj.2⟩
  exact h1.trans h2

/-- Every eigenvalue of a nonsingular Hermitian saddle-point matrix `fromBlocks A Bᵀ B (-C)` is
nonzero. -/
theorem eigenvalues_fromBlocks_saddle_ne_zero {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hUnit : IsUnit (fromBlocks A Bᵀ B (-C))) (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian)
    (k : n ⊕ m) : hM.eigenvalues k ≠ 0 := by
  have hdet : (fromBlocks A Bᵀ B (-C)).det ≠ 0 :=
    ((fromBlocks A Bᵀ B (-C)).isUnit_iff_isUnit_det.mp hUnit).ne_zero
  rw [hM.det_eq_prod_eigenvalues] at hdet
  intro hk0
  exact hdet (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk0]))

/-- **Inertia of nonsingular symmetric saddle-point matrices**: when `A` and `C` are positive
semidefinite over `ℝ` and `fromBlocks A Bᵀ B (-C)` is nonsingular, all eigenvalues are nonzero,
with `Fintype.card n` strictly positive eigenvalues and `Fintype.card m` strictly negative
eigenvalues. -/
theorem inertia_fromBlocks_saddle {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (hUnit : IsUnit (fromBlocks A Bᵀ B (-C)))
    (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian :=
      isHermitian_fromBlocks_saddle B hA.isHermitian hC.isHermitian) :
    (∀ k : n ⊕ m, hM.eigenvalues k ≠ 0) ∧
      #{k : n ⊕ m | 0 < hM.eigenvalues k} = Fintype.card n ∧
      #{k : n ⊕ m | hM.eigenvalues k < 0} = Fintype.card m := by
  have hne : ∀ k : n ⊕ m, hM.eigenvalues k ≠ 0 := eigenvalues_fromBlocks_saddle_ne_zero hUnit hM
  have hne_inc : ∀ j : Fin (Fintype.card (n ⊕ m)), hM.eigenvaluesInc j ≠ 0 := fun j ↦ by
    let e : Fin (Fintype.card (n ⊕ m)) ≃ n ⊕ m := Fintype.equivOfCardEq (Fintype.card_fin _)
    have hval : hM.eigenvalues (e j.rev) = hM.eigenvaluesInc j := by
      simp [e, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues]
    rw [← hval]
    exact hne (e j.rev)
  let f₁ : n ↪ n ⊕ m := ⟨Sum.inl, Sum.inl_injective⟩
  have hsub₁ : (fromBlocks A Bᵀ B (-C)).submatrix f₁ f₁ = A := by ext i j; rfl
  have hint₁ := Interlaces.submatrix hM f₁
  have heig₁ := IsHermitian.eigenvaluesInc_congr hsub₁ (hM.submatrix f₁) hA.isHermitian
  have hpos_ge : Fintype.card n ≤ #{k : n ⊕ m | 0 < hM.eigenvalues k} := by
    rw [card_eigenvalues_eq_card_eigenvaluesInc_real hM (0 < ·)]
    let g₁ : Fin (Fintype.card n) → Fin (Fintype.card (n ⊕ m)) := fun i ↦
      ⟨i.val + (Fintype.card (n ⊕ m) - Fintype.card n), by
        have := i.isLt; have := hint₁.card_le; omega⟩
    have hg₁_inj : Function.Injective g₁ := fun i₁ i₂ h ↦
      Fin.ext (by have := congr_arg Fin.val h; dsimp [g₁] at this; omega)
    have hg₁_mem : ∀ i, g₁ i ∈ Finset.univ.filter (fun j ↦ 0 < hM.eigenvaluesInc j) := fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := hint₁.eigenvaluesInc_le i
      rw [heig₁] at hle
      exact lt_of_le_of_ne ((hA.eigenvaluesInc_nonneg i).trans hle) (hne_inc (g₁ i)).symm
    have hcard_n : Fintype.card n = #(Finset.univ : Finset (Fin (Fintype.card n))) := by simp
    rw [hcard_n]
    exact Finset.card_le_card_of_injOn g₁ (fun i _ ↦ hg₁_mem i) (fun _ _ _ _ h ↦ hg₁_inj h)
  let f₂ : m ↪ n ⊕ m := ⟨Sum.inr, Sum.inr_injective⟩
  have hsub₂ : (fromBlocks A Bᵀ B (-C)).submatrix f₂ f₂ = -C := by ext i j; rfl
  have hint₂ := Interlaces.submatrix hM f₂
  have heig₂ := IsHermitian.eigenvaluesInc_congr hsub₂ (hM.submatrix f₂) hC.isHermitian.neg
  have hneg_ge : Fintype.card m ≤ #{k : n ⊕ m | hM.eigenvalues k < 0} := by
    rw [card_eigenvalues_eq_card_eigenvaluesInc_real hM (· < 0)]
    let g₂ : Fin (Fintype.card m) → Fin (Fintype.card (n ⊕ m)) := Fin.castLE hint₂.card_le
    have hg₂_mem : ∀ j, g₂ j ∈ Finset.univ.filter (fun l ↦ hM.eigenvaluesInc l < 0) := fun j ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := hint₂.le_eigenvaluesInc j
      rw [heig₂, IsHermitian.eigenvaluesInc_neg hC.isHermitian] at hle
      have hnonpos : hM.eigenvaluesInc (g₂ j) ≤ 0 :=
        hle.trans (neg_nonpos.mpr (hC.eigenvaluesInc_nonneg j.rev))
      exact lt_of_le_of_ne hnonpos (hne_inc (g₂ j))
    have hcard_m : Fintype.card m = #(Finset.univ : Finset (Fin (Fintype.card m))) := by simp
    rw [hcard_m]
    exact Finset.card_le_card_of_injOn g₂ (fun j _ ↦ hg₂_mem j)
      (fun _ _ _ _ h ↦ (Fin.castLE_injective hint₂.card_le) h)
  have hsum : #{k : n ⊕ m | 0 < hM.eigenvalues k} + #{k : n ⊕ m | hM.eigenvalues k < 0} =
      Fintype.card n + Fintype.card m := by
    have hunion : (Finset.univ.filter (fun k : n ⊕ m ↦ 0 < hM.eigenvalues k)) ∪
        (Finset.univ.filter (fun k : n ⊕ m ↦ hM.eigenvalues k < 0)) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_gt_of_ne (hne k).symm
    have hdisj : Disjoint (Finset.univ.filter (fun k : n ⊕ m ↦ 0 < hM.eigenvalues k))
        (Finset.univ.filter (fun k : n ⊕ m ↦ hM.eigenvalues k < 0)) :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ lt_asymm h₁ h₂
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_sum]
  exact ⟨hne, by omega, by omega⟩

/-- Positive inertia count `#{k | 0 < hM.eigenvalues k} = Fintype.card n` for a nonsingular
symmetric saddle-point matrix `fromBlocks A Bᵀ B (-C)` with `A.PosSemidef` and `C.PosSemidef`. -/
theorem card_pos_eigenvalues_fromBlocks_saddle {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (hUnit : IsUnit (fromBlocks A Bᵀ B (-C)))
    (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian :=
      isHermitian_fromBlocks_saddle B hA.isHermitian hC.isHermitian) :
    #{k : n ⊕ m | 0 < hM.eigenvalues k} = Fintype.card n :=
  (inertia_fromBlocks_saddle hA hC hUnit hM).2.1

/-- Negative inertia count `#{k | hM.eigenvalues k < 0} = Fintype.card m` for a nonsingular
symmetric saddle-point matrix `fromBlocks A Bᵀ B (-C)` with `A.PosSemidef` and `C.PosSemidef`. -/
theorem card_neg_eigenvalues_fromBlocks_saddle {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (hUnit : IsUnit (fromBlocks A Bᵀ B (-C)))
    (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian :=
      isHermitian_fromBlocks_saddle B hA.isHermitian hC.isHermitian) :
    #{k : n ⊕ m | hM.eigenvalues k < 0} = Fintype.card m :=
  (inertia_fromBlocks_saddle hA hC hUnit hM).2.2

/-! ### 2. Silvester–Wathen (1994) Eigenvalue Inclusion Bounds -/

private lemma dotProduct_transpose_mulVec_self_le_sq {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix q p ℝ) {σ : ℝ}
    (hM : ∀ x : p → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ σ ^ 2 * (x ⬝ᵥ x)) (y : q → ℝ) :
    (Mᵀ *ᵥ y) ⬝ᵥ (Mᵀ *ᵥ y) ≤ σ ^ 2 * (y ⬝ᵥ y) := by
  set z : p → ℝ := Mᵀ *ᵥ y
  have hz_nn : 0 ≤ z ⬝ᵥ z := dotProduct_self_nonneg_real z
  have hy_nn : 0 ≤ y ⬝ᵥ y := dotProduct_self_nonneg_real y
  have h1 : (z ⬝ᵥ z) ^ 2 = (y ⬝ᵥ (M *ᵥ z)) ^ 2 := by
    have hcomm : z ⬝ᵥ (Mᵀ *ᵥ y) = y ⬝ᵥ (M *ᵥ z) := dotProduct_transpose_mulVec_comm M z y
    rw [show z ⬝ᵥ (Mᵀ *ᵥ y) = z ⬝ᵥ z from rfl] at hcomm
    rw [hcomm]
  have h2 : (y ⬝ᵥ (M *ᵥ z)) ^ 2 ≤ (y ⬝ᵥ y) * ((M *ᵥ z) ⬝ᵥ (M *ᵥ z)) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (M *ᵥ z)
  have h3 : (y ⬝ᵥ y) * ((M *ᵥ z) ⬝ᵥ (M *ᵥ z)) ≤ (y ⬝ᵥ y) * (σ ^ 2 * (z ⬝ᵥ z)) :=
    mul_le_mul_of_nonneg_left (hM z) hy_nn
  have hsq : (z ⬝ᵥ z) ^ 2 ≤ (σ ^ 2 * (y ⬝ᵥ y)) * (z ⬝ᵥ z) := by linarith
  by_cases hz0 : z ⬝ᵥ z = 0
  · rw [hz0]; positivity
  · have hz_pos : 0 < z ⬝ᵥ z := lt_of_le_of_ne hz_nn (Ne.symm hz0); nlinarith

private lemma exists_unit_eigenvector_blocks {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian) (k : n ⊕ m) :
    ∃ (x : n → ℝ) (y : m → ℝ),
      x ⬝ᵥ x + y ⬝ᵥ y = 1 ∧
      A *ᵥ x + Bᵀ *ᵥ y = hM.eigenvalues k • x ∧
      B *ᵥ x - C *ᵥ y = hM.eigenvalues k • y ∧
      x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (B *ᵥ x) = hM.eigenvalues k * (x ⬝ᵥ x) ∧
      y ⬝ᵥ (B *ᵥ x) - y ⬝ᵥ (C *ᵥ y) = hM.eigenvalues k * (y ⬝ᵥ y) := by
  set lam := hM.eigenvalues k
  set v : n ⊕ m → ℝ := (hM.eigenvectorBasis k).ofLp
  set x : n → ℝ := fun i ↦ v (Sum.inl i)
  set y : m → ℝ := fun j ↦ v (Sum.inr j)
  have hv_sum : Sum.elim x y = v := by ext r; cases r <;> rfl
  have hv_norm : x ⬝ᵥ x + y ⬝ᵥ y = 1 := by
    have hsq : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.1 k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    have hsum : ∑ r : n ⊕ m, ‖v r‖ ^ 2 = x ⬝ᵥ x + y ⬝ᵥ y := by
      simp [Fintype.sum_sum_type, dotProduct, Real.norm_eq_abs, sq, x, y]
    linarith
  have heig : fromBlocks A Bᵀ B (-C) *ᵥ Sum.elim x y = lam • Sum.elim x y := by
    rw [hv_sum]; exact hM.mulVec_eigenvectorBasis k
  rw [fromBlocks_mulVec] at heig
  simp only [neg_mulVec, ← sub_eq_add_neg] at heig
  have eq1 : A *ᵥ x + Bᵀ *ᵥ y = lam • x := funext fun i ↦ congr_fun heig (Sum.inl i)
  have eq2 : B *ᵥ x - C *ᵥ y = lam • y := funext fun j ↦ congr_fun heig (Sum.inr j)
  have hd1 : x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (B *ᵥ x) = lam * (x ⬝ᵥ x) := by
    have := congr_arg (x ⬝ᵥ ·) eq1
    rwa [dotProduct_add, dotProduct_transpose_mulVec_comm, dotProduct_smul, smul_eq_mul] at this
  have hd2 : y ⬝ᵥ (B *ᵥ x) - y ⬝ᵥ (C *ᵥ y) = lam * (y ⬝ᵥ y) := by
    have := congr_arg (y ⬝ᵥ ·) eq2
    rwa [dotProduct_sub, dotProduct_smul, smul_eq_mul] at this
  exact ⟨x, y, hv_norm, eq1, eq2, hd1, hd2⟩

/-- **Silvester–Wathen positive-eigenvalue inclusion** (Silvester–Wathen 1994, Lemma 2.2):
under Rayleigh bounds `μAmin ≤ A ≤ μAmax`, `0 ≤ C`, and `‖Bᵀ y‖ ≤ σBmax ‖y‖`, every strictly
positive eigenvalue of `fromBlocks A Bᵀ B (-C)` lies in
`[μAmin, (μAmax + √(μAmax² + 4 σBmax²)) / 2]`. -/
theorem eigenvalues_fromBlocks_saddle_mem_Icc_of_pos {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    {μAmin μAmax σBmax : ℝ}
    (hA_lo : ∀ x : n → ℝ, μAmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hA_hi : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ μAmax * (x ⬝ᵥ x))
    (hσBmax : 0 ≤ σBmax)
    (hB_hi : ∀ y : m → ℝ, (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) ≤ σBmax ^ 2 * (y ⬝ᵥ y))
    (hC_lo : ∀ y : m → ℝ, 0 ≤ y ⬝ᵥ (C *ᵥ y))
    (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian) {k : n ⊕ m} (hpos : 0 < hM.eigenvalues k) :
    hM.eigenvalues k ∈
      Set.Icc μAmin ((μAmax + Real.sqrt (μAmax ^ 2 + 4 * σBmax ^ 2)) / 2) := by
  set lam := hM.eigenvalues k
  obtain ⟨x, y, hv_norm, _, _, hd1, hd2⟩ := exists_unit_eigenvector_blocks hM k
  have hx_nn : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg_real x
  have hy_nn : 0 ≤ y ⬝ᵥ y := dotProduct_self_nonneg_real y
  have hyBx_nn : 0 ≤ y ⬝ᵥ (B *ᵥ x) := by have := hC_lo y; nlinarith
  have hx_pos : 0 < x ⬝ᵥ x := by
    by_contra hx0
    have hxx0 : x ⬝ᵥ x = 0 := le_antisymm (not_lt.mp hx0) hx_nn
    have hBx0 : B *ᵥ x = 0 := by rw [dotProduct_self_eq_zero.mp hxx0, mulVec_zero]
    rw [hBx0, dotProduct_zero] at hd2
    have := hC_lo y; nlinarith
  have hlo : μAmin ≤ lam := by have := hA_lo x; nlinarith
  set nx := Real.sqrt (x ⬝ᵥ x); set ny := Real.sqrt (y ⬝ᵥ y)
  have hnx_nn : 0 ≤ nx := Real.sqrt_nonneg _
  have hny_nn : 0 ≤ ny := Real.sqrt_nonneg _
  have hnx_sq : nx ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hx_nn
  have hny_sq : ny ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hy_nn
  have hyBx_le : y ⬝ᵥ (B *ᵥ x) ≤ σBmax * ny * nx := by
    rw [← dotProduct_transpose_mulVec_comm, dotProduct_comm]
    calc (Bᵀ *ᵥ y) ⬝ᵥ x
      _ ≤ |(Bᵀ *ᵥ y) ⬝ᵥ x| := le_abs_self _
      _ ≤ Real.sqrt ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) * nx := abs_dotProduct_le_sqrt_mul_sqrt _ _
      _ ≤ Real.sqrt (σBmax ^ 2 * (y ⬝ᵥ y)) * nx :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB_hi y)) hnx_nn
      _ = σBmax * ny * nx := by
          rw [Real.sqrt_mul (sq_nonneg σBmax), Real.sqrt_sq hσBmax]
  have hlam_ny : lam * ny ≤ σBmax * nx := by
    have hd2' : y ⬝ᵥ (B *ᵥ x) - y ⬝ᵥ (C *ᵥ y) = lam * (ny * ny) := by
      rw [show ny * ny = y ⬝ᵥ y from by rw [← sq, hny_sq]]; exact hd2
    have h1 : lam * (ny * ny) ≤ σBmax * ny * nx := by linarith [hC_lo y, hd2', hyBx_le]
    by_cases hny0 : ny = 0
    · rw [hny0, mul_zero]; positivity
    · have hny_pos : 0 < ny := lt_of_le_of_ne hny_nn (Ne.symm hny0); nlinarith
  have hquad : lam ^ 2 - μAmax * lam - σBmax ^ 2 ≤ 0 := by
    have hmul1 : lam * (σBmax * ny * nx) ≤ σBmax ^ 2 * (x ⬝ᵥ x) := by
      have := mul_le_mul_of_nonneg_right hlam_ny (mul_nonneg hσBmax hnx_nn); nlinarith [hnx_sq]
    have hmul2 : lam * (lam * (x ⬝ᵥ x)) ≤ lam * (μAmax * (x ⬝ᵥ x) + σBmax * ny * nx) :=
      mul_le_mul_of_nonneg_left (by linarith [hA_hi x]) (le_of_lt hpos)
    nlinarith
  have hhi : lam ≤ (μAmax + Real.sqrt (μAmax ^ 2 + 4 * σBmax ^ 2)) / 2 := by
    by_cases hsign : 2 * lam - μAmax ≤ 0
    · have hrad : 0 ≤ Real.sqrt (μAmax ^ 2 + 4 * σBmax ^ 2) := Real.sqrt_nonneg _; linarith
    · push Not at hsign
      have hle_sqrt : 2 * lam - μAmax ≤ Real.sqrt (μAmax ^ 2 + 4 * σBmax ^ 2) :=
        Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
  exact ⟨hlo, hhi⟩

/-- **Silvester–Wathen negative-eigenvalue inclusion** (Silvester–Wathen 1994, Lemma 2.2):
under Rayleigh bounds `0 < μAmin ≤ A ≤ μAmax`, `0 ≤ C ≤ μCmax`, and
`0 < σBmin ≤ ‖Bᵀ y‖ / ‖y‖ ≤ σBmax`, every strictly negative eigenvalue of
`fromBlocks A Bᵀ B (-C)` lies in
`[(μAmin - μCmax - √((μAmin + μCmax)² + 4 σBmax²)) / 2, (μAmax - √(μAmax² + 4 σBmin²)) / 2]`. -/
theorem eigenvalues_fromBlocks_saddle_mem_Icc_of_neg {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    {μAmin μAmax σBmin σBmax μCmax : ℝ} (hμAmin : 0 < μAmin)
    (hA_lo : ∀ x : n → ℝ, μAmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hA_hi : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ μAmax * (x ⬝ᵥ x))
    (hσBmin : 0 < σBmin) (hσBmax : 0 ≤ σBmax)
    (hB_lo : ∀ y : m → ℝ, σBmin ^ 2 * (y ⬝ᵥ y) ≤ (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y))
    (hB_hi : ∀ y : m → ℝ, (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) ≤ σBmax ^ 2 * (y ⬝ᵥ y))
    (hC_lo : ∀ y : m → ℝ, 0 ≤ y ⬝ᵥ (C *ᵥ y))
    (hC_hi : ∀ y : m → ℝ, y ⬝ᵥ (C *ᵥ y) ≤ μCmax * (y ⬝ᵥ y))
    (hA_symm : A.IsHermitian) (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian) {k : n ⊕ m}
    (hneg : hM.eigenvalues k < 0) :
    hM.eigenvalues k ∈
      Set.Icc ((μAmin - μCmax - Real.sqrt ((μAmin + μCmax) ^ 2 + 4 * σBmax ^ 2)) / 2)
        ((μAmax - Real.sqrt (μAmax ^ 2 + 4 * σBmin ^ 2)) / 2) := by
  set lam := hM.eigenvalues k
  obtain ⟨x, y, hv_norm, eq1, _, hd1, hd2⟩ := exists_unit_eigenvector_blocks hM k
  have hx_nn : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg_real x
  have hy_nn : 0 ≤ y ⬝ᵥ y := dotProduct_self_nonneg_real y
  have hy_pos : 0 < y ⬝ᵥ y := by
    by_contra hy0
    have hyy0 : y ⬝ᵥ y = 0 := le_antisymm (not_lt.mp hy0) hy_nn
    have hBy0 : Bᵀ *ᵥ y = 0 := by rw [dotProduct_self_eq_zero.mp hyy0, mulVec_zero]
    have hd1' : x ⬝ᵥ (A *ᵥ x) = lam * (x ⬝ᵥ x) := by
      have := congr_arg (x ⬝ᵥ ·) eq1
      rwa [hBy0, add_zero, dotProduct_smul, smul_eq_mul] at this
    have := hA_lo x; nlinarith
  have hμCmax_nn : 0 ≤ μCmax := by have h1 := hC_lo y; have h2 := hC_hi y; nlinarith
  have hμAmax_pos : 0 < μAmax := by
    have hBy_pos : 0 < (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := lt_of_lt_of_le (by positivity) (hB_lo y)
    have h1 := hA_lo (Bᵀ *ᵥ y); have h2 := hA_hi (Bᵀ *ᵥ y); nlinarith
  have hhi : lam ≤ (μAmax - Real.sqrt (μAmax ^ 2 + 4 * σBmin ^ 2)) / 2 := by
    set H : Matrix n n ℝ := A - lam • 1
    have hH_symm : H.IsSymm :=
      (isHermitian_iff_isSymm.mp hA_symm).sub (isSymm_one.smul lam)
    have hH_lo : ∀ u : n → ℝ, 0 ≤ u ⬝ᵥ (H *ᵥ u) := fun u ↦ by
      have hu_nn : 0 ≤ u ⬝ᵥ u := dotProduct_self_nonneg_real u
      have hAu := hA_lo u
      have hexp : u ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (A *ᵥ u) - lam * (u ⬝ᵥ u) := by
        simp [H, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hexp]; nlinarith
    have hH_hi : ∀ u : n → ℝ, u ⬝ᵥ (H *ᵥ u) ≤ (μAmax - lam) * (u ⬝ᵥ u) := fun u ↦ by
      have hAu := hA_hi u
      have hexp : u ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (A *ᵥ u) - lam * (u ⬝ᵥ u) := by
        simp [H, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [hexp]; linarith
    have hHx : H *ᵥ x = -(Bᵀ *ᵥ y) := by
      simp only [H, sub_mulVec, smul_mulVec, one_mulVec]
      ext i; have := congr_fun eq1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]; linarith
    have hHx_norm : (H *ᵥ x) ⬝ᵥ (H *ᵥ x) = (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) := by
      rw [hHx, neg_dotProduct, dotProduct_neg, neg_neg]
    have hxHx : x ⬝ᵥ (H *ᵥ x) ≤ (-lam) * (y ⬝ᵥ y) := by
      rw [hHx, dotProduct_neg, dotProduct_transpose_mulVec_comm]
      have := hC_lo y; linarith
    have hineq := hH_symm.dotProduct_mulVec_self_le_of_nonneg hH_lo (by linarith) hH_hi x
    have hcomb : σBmin ^ 2 * (y ⬝ᵥ y) ≤ (μAmax - lam) * ((-lam) * (y ⬝ᵥ y)) := by
      have hstep : (μAmax - lam) * (x ⬝ᵥ (H *ᵥ x)) ≤ (μAmax - lam) * ((-lam) * (y ⬝ᵥ y)) :=
        mul_le_mul_of_nonneg_left hxHx (by linarith)
      linarith [hB_lo y]
    have hquad : 0 ≤ lam ^ 2 - μAmax * lam - σBmin ^ 2 := by nlinarith
    have hsq : μAmax ^ 2 + 4 * σBmin ^ 2 ≤ (μAmax - 2 * lam) ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt (μAmax ^ 2 + 4 * σBmin ^ 2) ≤ μAmax - 2 * lam :=
      Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
    linarith
  have hlo : (μAmin - μCmax - Real.sqrt ((μAmin + μCmax) ^ 2 + 4 * σBmax ^ 2)) / 2 ≤ lam := by
    set nx := Real.sqrt (x ⬝ᵥ x); set ny := Real.sqrt (y ⬝ᵥ y)
    have hnx_nn : 0 ≤ nx := Real.sqrt_nonneg _; have hny_nn : 0 ≤ ny := Real.sqrt_nonneg _
    have hnx_sq : nx ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hx_nn
    have hny_sq : ny ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hy_nn
    have hyBx_ge : -σBmax * nx * ny ≤ y ⬝ᵥ (B *ᵥ x) := by
      rw [← dotProduct_transpose_mulVec_comm, dotProduct_comm]
      have habs : |(Bᵀ *ᵥ y) ⬝ᵥ x| ≤ σBmax * ny * nx := by
        calc |(Bᵀ *ᵥ y) ⬝ᵥ x|
          _ ≤ Real.sqrt ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) * nx := abs_dotProduct_le_sqrt_mul_sqrt _ _
          _ ≤ Real.sqrt (σBmax ^ 2 * (y ⬝ᵥ y)) * nx :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB_hi y)) hnx_nn
          _ = σBmax * ny * nx := by
              rw [Real.sqrt_mul (sq_nonneg σBmax), Real.sqrt_sq hσBmax]
      nlinarith [neg_abs_le ((Bᵀ *ᵥ y) ⬝ᵥ x)]
    have htot : lam = x ⬝ᵥ (A *ᵥ x) + 2 * (y ⬝ᵥ (B *ᵥ x)) - y ⬝ᵥ (C *ᵥ y) := by
      nlinarith [hd1, hd2, hv_norm]
    have hray : μAmin * nx ^ 2 - 2 * σBmax * nx * ny - μCmax * ny ^ 2 ≤ lam := by
      nlinarith [hA_lo x, hC_hi y, hnx_sq, hny_sq, hyBx_ge, htot]
    set S := Real.sqrt ((μAmin + μCmax) ^ 2 + 4 * σBmax ^ 2)
    set r := (μAmin - μCmax - S) / 2
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_sq : S ^ 2 = (μAmin + μCmax) ^ 2 + 4 * σBmax ^ 2 := Real.sq_sqrt (by positivity)
    have hmr_pos : 0 < μAmin - r := by
      change 0 < μAmin - (μAmin - μCmax - S) / 2; linarith
    have hdisc : (μAmin - r) * (-μCmax - r) = σBmax ^ 2 := by
      change (μAmin - (μAmin - μCmax - S) / 2) * (-μCmax - (μAmin - μCmax - S) / 2) = σBmax ^ 2
      linear_combination hS_sq / 4
    have hsq_id : (μAmin - r) *
        (μAmin * nx ^ 2 - 2 * σBmax * nx * ny - μCmax * ny ^ 2 - r * (nx ^ 2 + ny ^ 2)) =
        ((μAmin - r) * nx - σBmax * ny) ^ 2 := by
      linear_combination (ny ^ 2) * hdisc
    have hsq_nn : 0 ≤ ((μAmin - r) * nx - σBmax * ny) ^ 2 := sq_nonneg _
    have hdiff_nn :
        0 ≤ μAmin * nx ^ 2 - 2 * σBmax * nx * ny - μCmax * ny ^ 2 - r * (nx ^ 2 + ny ^ 2) := by
      nlinarith
    have hsum1 : nx ^ 2 + ny ^ 2 = 1 := by linarith [hnx_sq, hny_sq, hv_norm]
    rw [hsum1, mul_one] at hdiff_nn; linarith
  exact ⟨hlo, hhi⟩

/-- **Silvester–Wathen (1994, Lemma 2.2) eigenvalue inclusion theorem (Rayleigh form)**:
every eigenvalue of `fromBlocks A Bᵀ B (-C)` is nonzero and lies in the union of the negative
and positive Silvester–Wathen intervals. -/
theorem eigenvalues_fromBlocks_saddle_mem_Icc_union {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    {μAmin μAmax σBmin σBmax μCmax : ℝ} (hμAmin : 0 < μAmin)
    (hA_lo : ∀ x : n → ℝ, μAmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hA_hi : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ μAmax * (x ⬝ᵥ x))
    (hσBmin : 0 < σBmin) (hσBmax : 0 ≤ σBmax)
    (hB_lo : ∀ y : m → ℝ, σBmin ^ 2 * (y ⬝ᵥ y) ≤ (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y))
    (hB_hi : ∀ y : m → ℝ, (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) ≤ σBmax ^ 2 * (y ⬝ᵥ y))
    (hC_lo : ∀ y : m → ℝ, 0 ≤ y ⬝ᵥ (C *ᵥ y))
    (hC_hi : ∀ y : m → ℝ, y ⬝ᵥ (C *ᵥ y) ≤ μCmax * (y ⬝ᵥ y))
    (hA_symm : A.IsHermitian) (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian) (k : n ⊕ m) :
    hM.eigenvalues k ∈
      Set.Icc ((μAmin - μCmax - Real.sqrt ((μAmin + μCmax) ^ 2 + 4 * σBmax ^ 2)) / 2)
        ((μAmax - Real.sqrt (μAmax ^ 2 + 4 * σBmin ^ 2)) / 2) ∪
      Set.Icc μAmin ((μAmax + Real.sqrt (μAmax ^ 2 + 4 * σBmax ^ 2)) / 2) := by
  have hne : hM.eigenvalues k ≠ 0 := by
    intro h0
    obtain ⟨x, y, hv_norm, eq1, _, hd1, hd2⟩ := exists_unit_eigenvector_blocks hM k
    rw [h0, zero_smul] at eq1; rw [h0, zero_mul] at hd1 hd2
    have hx_nn : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg_real x
    have hy_nn : 0 ≤ y ⬝ᵥ y := dotProduct_self_nonneg_real y
    have hxx0 : x ⬝ᵥ x = 0 := by have := hA_lo x; have := hC_lo y; nlinarith
    have hBy0 : Bᵀ *ᵥ y = 0 := by simpa [dotProduct_self_eq_zero.mp hxx0] using eq1
    have hyy0 : y ⬝ᵥ y = 0 := by
      have hb := hB_lo y; rw [hBy0, dotProduct_zero] at hb; nlinarith
    linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inl (eigenvalues_fromBlocks_saddle_mem_Icc_of_neg hμAmin hA_lo hA_hi hσBmin hσBmax
      hB_lo hB_hi hC_lo hC_hi hA_symm hM hneg)
  · exact Or.inr (eigenvalues_fromBlocks_saddle_mem_Icc_of_pos hA_lo hA_hi hσBmax hB_hi
      hC_lo hM hpos)

/-- **Silvester–Wathen eigenvalue inclusion (primal operator-norm variant)**: variant of
`eigenvalues_fromBlocks_saddle_mem_Icc_union` assuming
`(B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ σBmax ^ 2 * (x ⬝ᵥ x)` on `x : n → ℝ`. -/
theorem eigenvalues_fromBlocks_saddle_mem_Icc_union_of_mulVec {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    {μAmin μAmax σBmin σBmax μCmax : ℝ} (hμAmin : 0 < μAmin)
    (hA_lo : ∀ x : n → ℝ, μAmin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hA_hi : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ μAmax * (x ⬝ᵥ x))
    (hσBmin : 0 < σBmin) (hσBmax : 0 ≤ σBmax)
    (hB_lo : ∀ y : m → ℝ, σBmin ^ 2 * (y ⬝ᵥ y) ≤ (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y))
    (hB_hi : ∀ x : n → ℝ, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ σBmax ^ 2 * (x ⬝ᵥ x))
    (hC_lo : ∀ y : m → ℝ, 0 ≤ y ⬝ᵥ (C *ᵥ y))
    (hC_hi : ∀ y : m → ℝ, y ⬝ᵥ (C *ᵥ y) ≤ μCmax * (y ⬝ᵥ y))
    (hA_symm : A.IsHermitian) (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian) (k : n ⊕ m) :
    hM.eigenvalues k ∈
      Set.Icc ((μAmin - μCmax - Real.sqrt ((μAmin + μCmax) ^ 2 + 4 * σBmax ^ 2)) / 2)
        ((μAmax - Real.sqrt (μAmax ^ 2 + 4 * σBmin ^ 2)) / 2) ∪
      Set.Icc μAmin ((μAmax + Real.sqrt (μAmax ^ 2 + 4 * σBmax ^ 2)) / 2) :=
  eigenvalues_fromBlocks_saddle_mem_Icc_union hμAmin hA_lo hA_hi hσBmin hσBmax hB_lo
    (dotProduct_transpose_mulVec_self_le_sq B hB_hi) hC_lo hC_hi hA_symm hM k

/-- **Silvester–Wathen eigenvalue inclusion in terms of extremal eigenvalues and singular values**:
for nonempty `n` and `m`, `A.PosDef`, `C.PosSemidef`, and `B.HasFullRowRank`, every eigenvalue
of `fromBlocks A Bᵀ B (-C)` lies in the Silvester–Wathen intervals defined from
`eigenvaluesInc ⟨0, _⟩` and `eigenvalues₀ ⟨0, _⟩` of `A`, `C`, and `B * Bᵀ`. -/
theorem eigenvalues_fromBlocks_saddle_mem_of_posDef {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hA : A.PosDef) (hC : C.PosSemidef) (hB : B.HasFullRowRank)
    (hAh : A.IsHermitian := hA.isHermitian) (hCh : C.IsHermitian := hC.isHermitian)
    (hBB : (B * Bᵀ).IsHermitian := (hB.posDef_mul_transpose).isHermitian)
    (hM : (fromBlocks A Bᵀ B (-C)).IsHermitian :=
      isHermitian_fromBlocks_saddle B hA.isHermitian hC.isHermitian)
    (k : n ⊕ m) :
    let μAmin := hAh.eigenvaluesInc ⟨0, Fintype.card_pos⟩
    let μAmax := hAh.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let μCmax := hCh.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let σBmin := Real.sqrt (hBB.eigenvaluesInc ⟨0, Fintype.card_pos⟩)
    let σBmax := Real.sqrt (hBB.eigenvalues₀ ⟨0, Fintype.card_pos⟩)
    hM.eigenvalues k ∈
      Set.Icc ((μAmin - μCmax - Real.sqrt ((μAmin + μCmax) ^ 2 + 4 * σBmax ^ 2)) / 2)
        ((μAmax - Real.sqrt (μAmax ^ 2 + 4 * σBmin ^ 2)) / 2) ∪
      Set.Icc μAmin ((μAmax + Real.sqrt (μAmax ^ 2 + 4 * σBmax ^ 2)) / 2) := by
  dsimp only
  rw [← hAh.minEigenvalue_def, ← hAh.maxEigenvalue_def, ← hCh.maxEigenvalue_def,
    ← hBB.minEigenvalue_def, ← hBB.maxEigenvalue_def]
  have hBB_pd : (B * Bᵀ).PosDef := hB.posDef_mul_transpose
  have hBBmin_pos : 0 < hBB.minEigenvalue := hBB_pd.minEigenvalue_pos
  have hBBmax_nn : 0 ≤ hBB.maxEigenvalue :=
    le_trans (le_of_lt hBBmin_pos) hBB.minEigenvalue_le_maxEigenvalue
  have hquad_BB : ∀ y : m → ℝ, (Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := fun y ↦ by
    rw [← mulVec_mulVec, ← dotProduct_transpose_mulVec_comm, transpose_transpose]
  refine eigenvalues_fromBlocks_saddle_mem_Icc_union hA.minEigenvalue_pos
    (fun x ↦ hAh.minEigenvalue_mul_dotProduct_le x)
    (fun x ↦ hAh.dotProduct_le_maxEigenvalue_mul x)
    (Real.sqrt_pos.mpr hBBmin_pos) (Real.sqrt_nonneg _)
    (fun y ↦ ?_) (fun y ↦ ?_)
    (fun y ↦ by simpa [star_trivial] using hC.dotProduct_mulVec_nonneg y)
    (fun y ↦ hCh.dotProduct_le_maxEigenvalue_mul y) hAh hM k
  · rw [Real.sq_sqrt (le_of_lt hBBmin_pos), hquad_BB]
    exact hBB.minEigenvalue_mul_dotProduct_le y
  · rw [Real.sq_sqrt hBBmax_nn, hquad_BB]
    exact hBB.dotProduct_le_maxEigenvalue_mul y

/-! ### 3. Sharpness and Endpoint Attainment -/

private lemma mem_range_eigenvalues_of_mulVec_eq_smul {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.IsHermitian) {lam : ℝ} {v : I → ℝ} (hv : v ≠ 0)
    (heig : M *ᵥ v = lam • v) : lam ∈ Set.range hM.eigenvalues := by
  let w : EuclideanSpace ℝ I := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (by simpa [w] using congr_arg WithLp.ofLp h0)
  have hex : ∃ k : I, ⟪hM.eigenvectorBasis k, w⟫_ℝ ≠ 0 := by
    by_contra! hall; apply hw_ne; apply hM.eigenvectorBasis.repr.injective
    ext k; simp [hM.eigenvectorBasis.repr_apply_apply, hall k]
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, ?_⟩
  set uk : I → ℝ := (hM.eigenvectorBasis k).ofLp
  have huk_v : uk ⬝ᵥ v ≠ 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, uk, w, dotProduct_comm] using hk
  have h1 : uk ⬝ᵥ (M *ᵥ v) = lam * (uk ⬝ᵥ v) := by rw [heig, dotProduct_smul, smul_eq_mul]
  have h2 : uk ⬝ᵥ (M *ᵥ v) = hM.eigenvalues k * (uk ⬝ᵥ v) := by
    rw [← dotProduct_transpose_mulVec_comm, (isHermitian_iff_isSymm.mp hM).eq]
    rw [hM.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  exact mul_right_cancel₀ huk_v (h2.symm.trans h1)

/-- **Concrete `Fin 2 × Fin 1` inertia and Silvester–Wathen sharpness example**: for `A = 1`,
`B = Matrix.of ![![1, 0]]`, and `C = 0`, the saddle-point matrix `fromBlocks A Bᵀ B (-C)` is
invertible with inertia `(2, 1)` and attains all three extremal Silvester–Wathen eigenvalues
`(1 - √5) / 2`, `1`, and `(1 + √5) / 2`. -/
theorem exists_fromBlocks_saddle_inertia_bounds_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.PosDef) (hC : C.PosSemidef),
      B.HasFullRowRank ∧ IsUnit (fromBlocks A Bᵀ B (-C)) ∧
      let hM := isHermitian_fromBlocks_saddle B hA.isHermitian hC.isHermitian
      #{k : Fin 2 ⊕ Fin 1 | 0 < hM.eigenvalues k} = 2 ∧
      #{k : Fin 2 ⊕ Fin 1 | hM.eigenvalues k < 0} = 1 ∧
      (1 - Real.sqrt 5) / 2 ∈ Set.range hM.eigenvalues ∧
      (1 : ℝ) ∈ Set.range hM.eigenvalues ∧
      (1 + Real.sqrt 5) / 2 ∈ Set.range hM.eigenvalues := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  let C : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hA : A.PosDef := PosDef.one
  have hC : C.PosSemidef := PosSemidef.zero
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_iff_transpose_mulVec_injective]
    intro y₁ y₂ hEq; ext j; fin_cases j
    simpa [B, mulVec, dotProduct] using congr_fun hEq 0
  have hBB : B * Bᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hUnit : IsUnit (fromBlocks A Bᵀ B (-C)) := by
    refine isUnit_iff_exists_inv.mpr ⟨fromBlocks (1 - Bᵀ * B) Bᵀ B (-1), ?_⟩
    rw [fromBlocks_multiply]
    have h21 : B * (1 - Bᵀ * B) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hBB, Matrix.one_mul, sub_self]
    simp [A, C, h21, hBB, fromBlocks_one]
  let hM := isHermitian_fromBlocks_saddle B hA.isHermitian hC.isHermitian
  obtain ⟨_, hpos, hneg⟩ := inertia_fromBlocks_saddle hA.posSemidef hC hUnit hM
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have heig_gold : ∀ μ : ℝ, μ ^ 2 = μ + 1 → μ ∈ Set.range hM.eigenvalues := fun μ hμ ↦ by
    let v : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![μ, 0] ![1]
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := congr_fun h0 (Sum.inr 0); norm_num [v] at this
    refine mem_range_eigenvalues_of_mulVec_eq_smul hM hv_ne ?_
    dsimp only [v]
    rw [fromBlocks_mulVec]
    ext r; rcases r with i | j
    · fin_cases i
      · change (A *ᵥ ![μ, 0] + Bᵀ *ᵥ ![1]) 0 = μ * μ
        simp [A, B]; linarith
      · change (A *ᵥ ![μ, 0] + Bᵀ *ᵥ ![1]) 1 = μ * 0
        simp [A, B]
    · fin_cases j
      change (B *ᵥ ![μ, 0] + (-C) *ᵥ ![1]) 0 = μ * 1
      simp [B, C]
  have heig1 : (1 : ℝ) ∈ Set.range hM.eigenvalues := by
    let v : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![0, 1] (0 : Fin 1 → ℝ)
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := congr_fun h0 (Sum.inl 1); norm_num [v] at this
    refine mem_range_eigenvalues_of_mulVec_eq_smul hM hv_ne ?_
    dsimp only [v]
    rw [fromBlocks_mulVec]
    ext r; rcases r with i | j
    · fin_cases i <;> simp [A]
    · fin_cases j; simp [B, C]
  exact ⟨A, B, C, hA, hC, hB, hUnit, hpos, hneg,
    heig_gold _ (by linear_combination hsq5 / 4),
    heig1,
    heig_gold _ (by linear_combination hsq5 / 4)⟩

end Matrix
