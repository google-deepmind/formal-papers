/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.CopositiveCone

/-!
# Bordered Block Matrices and Scalar-Bordered Copositive Schur Complements

This module develops bordered block matrices `Matrix.borderBlock a b X` on `Unit ⊕ n`, their
positive-semidefinite rank-one Schur complements, and the Ping–Yu (1993) scalar-bordered
copositive Schur-complement characterizations for both general copositive (`Matrix.IsCopositive`)
and symmetric copositive (`Matrix.IsSymmCopositive`) matrices, proved unconditionally under standard
Lean axioms:

1. **Bordered block matrices**: `Matrix.borderBlock a b X` on `Unit ⊕ n`, together with its
   evaluation, symmetry, algebraic, quadratic-form, and positive-semidefinite Schur-complement API
   (`Matrix.posSemidef_borderBlock_of_pos_iff`, `Matrix.posSemidef_borderBlock_one_iff`,
   `Matrix.posSemidef_borderBlock_zero_iff`, `Matrix.posSemidef_borderBlock_mono`).
2. **Ping–Yu (1993) scalar-bordered copositive Schur complements**: exact characterizations
   `Matrix.isCopositive_borderBlock_iff` and `Matrix.isSymmCopositive_borderBlock_iff` in terms of
   `0 ≤ a`, copositivity of `X`, and `(b ⬝ᵥ d) ^ 2 ≤ a * (d ⬝ᵥ (X *ᵥ d))` over nonnegative obtuse
   directions `d ≥ 0`, `b ⬝ᵥ d ≤ 0`, together with `a = 0` specializations, monotonicity,
   `min`-corner decompositions, and truncated-corner positive-semidefinite specializations.

## Main definitions

- `Matrix.borderBlock`: the `(Unit ⊕ n) × (Unit ⊕ n)` scalar-bordered block matrix
  `[[a, bᵀ], [b, X]]`.

## Main results

- `Matrix.isSymm_borderBlock_iff`, `Matrix.eq_borderBlock_of_isSymm`,
  `Matrix.dotProduct_borderBlock_mulVec`: symmetry, canonical block decomposition of symmetric
  matrices on `Unit ⊕ n`, and quadratic-form expansion.
- `Matrix.posSemidef_borderBlock_of_pos_iff`, `Matrix.posSemidef_borderBlock_one_iff`,
  `Matrix.posSemidef_borderBlock_zero_iff`, `Matrix.posSemidef_borderBlock_mono`:
  positive-semidefinite rank-one Schur complements and top-left monotonicity.
- `Matrix.isCopositive_borderBlock_iff`, `Matrix.isCopositive_borderBlock_zero_iff`,
  `Matrix.isCopositive_borderBlock_mono`, `Matrix.isCopositive_borderBlock_min_iff`,
  `Matrix.isCopositive_borderBlock_min_one_iff`: Ping–Yu scalar-bordered copositive Schur
  complement, `a = 0` specialization, monotonicity, `min`-corner decomposition, and truncated-corner
  PSD specialization.
- `Matrix.isSymmCopositive_borderBlock_iff`, `Matrix.isSymmCopositive_borderBlock_zero_iff`,
  `Matrix.isSymmCopositive_borderBlock_mono`, `Matrix.isSymmCopositive_borderBlock_min_iff`,
  `Matrix.isSymmCopositive_borderBlock_min_one_iff`: symmetric copositive counterparts.

## References

- L. Ping and F. Y. Yu, *Criteria for copositive matrices of order four*, Linear Algebra Appl. 194
  (1993), 109–124, `doi:10.1016/0024-3795(93)90116-6`.
- K. P. Hadeler, *On copositive matrices*, Linear Algebra Appl. 49 (1983), 79–89,
  `doi:10.1016/0024-3795(83)90095-2`.
- A. Berman and N. Shaked-Monderer, *Completely Positive Matrices*, World Scientific, 2003,
  `doi:10.1142/9789812795212`.
- J.-B. Hiriart-Urruty and A. Seeger, *A variational approach to copositive matrices*, SIAM Rev.
  52(4) (2010), 593–629, `doi:10.1137/090750391`.
- N. Shaked-Monderer and A. Berman, *Copositive and Completely Positive Matrices*, World Scientific,
  2019, `doi:10.1142/11386`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
* Soobin Choi, Valentina Cepeda, Andres Gomez, Shaoning Han, *Rank-one convexification for
  quadratic optimization problems with step function penalties*, arXiv:2504.16330 (2025) (source
  licensed under CC BY 4.0).

## Tags

copositive matrix, Schur complement, bordered matrix, positive semidefinite, quadratic form
-/

public section

namespace Matrix

/-! ### Bordered block matrices and positive semidefinite Schur complements -/

section BorderBlock
variable {n : Type*}

/-- Bordered block matrix `[[a, bᵀ], [b, X]]` on `Unit ⊕ n` built from a scalar `a : ℝ`, vector
`b : n → ℝ`, and `n × n` matrix `X : Matrix n n ℝ`. -/
@[expose] def borderBlock (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ j ↦ b j)
    (Matrix.of fun i _ ↦ b i) X

/-- Definitional formula for `Matrix.borderBlock`. -/
lemma borderBlock_def (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ) :
    borderBlock a b X =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ a) (Matrix.of fun _ j ↦ b j)
        (Matrix.of fun i _ ↦ b i) X := rfl

/-- Top-left corner evaluation of `Matrix.borderBlock`. -/
@[simp, grind =] lemma borderBlock_inl_inl (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ)
    (u₁ u₂ : Unit) :
    borderBlock a b X (Sum.inl u₁) (Sum.inl u₂) = a := rfl

/-- Top-right border row evaluation of `Matrix.borderBlock`. -/
@[simp, grind =] lemma borderBlock_inl_inr (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ)
    (u : Unit) (j : n) :
    borderBlock a b X (Sum.inl u) (Sum.inr j) = b j := rfl

/-- Bottom-left border column evaluation of `Matrix.borderBlock`. -/
@[simp, grind =] lemma borderBlock_inr_inl (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ)
    (i : n) (u : Unit) :
    borderBlock a b X (Sum.inr i) (Sum.inl u) = b i := rfl

/-- Bottom-right principal block evaluation of `Matrix.borderBlock`. -/
@[simp, grind =] lemma borderBlock_inr_inr (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ) (i j : n) :
    borderBlock a b X (Sum.inr i) (Sum.inr j) = X i j := rfl

/-- Symmetry of `Matrix.borderBlock a b X` is equivalent to symmetry of `X`. -/
@[simp] theorem isSymm_borderBlock_iff (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ) :
    (borderBlock a b X).IsSymm ↔ X.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    simpa [Matrix.transpose_apply] using congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  · ext c d
    rcases c with _ | i <;> rcases d with _ | j
    · simp [Matrix.transpose_apply]
    · simp [Matrix.transpose_apply]
    · simp [Matrix.transpose_apply]
    · simpa [Matrix.transpose_apply] using congrFun (congrFun h i) j

/-- Every symmetric matrix `M` on `Unit ⊕ n` decomposes as `Matrix.borderBlock` of its top-left
entry, left border vector, and `Sum.inr`-principal submatrix. -/
theorem eq_borderBlock_of_isSymm {M : Matrix (Unit ⊕ n) (Unit ⊕ n) ℝ} (hM : M.IsSymm) :
    M = borderBlock (M (.inl ()) (.inl ())) (fun i ↦ M (.inr i) (.inl ()))
      (M.submatrix Sum.inr Sum.inr) := by
  ext c d
  rcases c with ⟨⟨⟩⟩ | i <;> rcases d with ⟨⟨⟩⟩ | j
  · rfl
  · simpa [Matrix.transpose_apply] using (congrFun (congrFun hM (.inl ())) (.inr j)).symm
  · rfl
  · rfl

/-- The bordered block matrix built from zero components is the zero matrix. -/
@[simp] lemma borderBlock_zero :
    borderBlock (0 : ℝ) (0 : n → ℝ) (0 : Matrix n n ℝ) = 0 := by
  ext c d
  rcases c with _ | _ <;> rcases d with _ | _ <;> simp

/-- Additivity of `Matrix.borderBlock`. -/
theorem borderBlock_add (a₁ a₂ : ℝ) (b₁ b₂ : n → ℝ) (X₁ X₂ : Matrix n n ℝ) :
    borderBlock (a₁ + a₂) (b₁ + b₂) (X₁ + X₂) =
      borderBlock a₁ b₁ X₁ + borderBlock a₂ b₂ X₂ := by
  ext c d
  rcases c with _ | _ <;> rcases d with _ | _ <;> simp

/-- Negation compatibility of `Matrix.borderBlock`. -/
theorem borderBlock_neg (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ) :
    borderBlock (-a) (-b) (-X) = -borderBlock a b X := by
  ext c d
  rcases c with _ | _ <;> rcases d with _ | _ <;> simp

/-- Subtraction compatibility of `Matrix.borderBlock`. -/
theorem borderBlock_sub (a₁ a₂ : ℝ) (b₁ b₂ : n → ℝ) (X₁ X₂ : Matrix n n ℝ) :
    borderBlock (a₁ - a₂) (b₁ - b₂) (X₁ - X₂) =
      borderBlock a₁ b₁ X₁ - borderBlock a₂ b₂ X₂ := by
  ext c d
  rcases c with _ | _ <;> rcases d with _ | _ <;> simp

/-- Scalar-multiplication compatibility of `Matrix.borderBlock`. -/
theorem borderBlock_smul (c a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ) :
    borderBlock (c * a) (c • b) (c • X) = c • borderBlock a b X := by
  ext d e
  rcases d with _ | _ <;> rcases e with _ | _ <;> simp

/-- Extracting the `Sum.inr`-principal submatrix of `Matrix.borderBlock a b X` recovers `X`. -/
@[simp] lemma borderBlock_submatrix_inr (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ) :
    (borderBlock a b X).submatrix Sum.inr Sum.inr = X := by
  ext i j
  simp

end BorderBlock

section BorderBlockQuad
variable {n : Type*}

/-- Quadratic-form expansion of `Matrix.borderBlock a b X` on `w : Unit ⊕ n → ℝ`. -/
theorem dotProduct_borderBlock_mulVec [Fintype n] (a : ℝ) (b : n → ℝ) (X : Matrix n n ℝ)
    (w : Unit ⊕ n → ℝ) :
    dotProduct w (borderBlock a b X *ᵥ w) =
      w (.inl ()) ^ 2 * a + 2 * w (.inl ()) * dotProduct b (w ∘ Sum.inr) +
        dotProduct (w ∘ Sum.inr) (X *ᵥ (w ∘ Sum.inr)) := by
  set t : ℝ := w (.inl ())
  set d : n → ℝ := w ∘ Sum.inr
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
    PUnit.default_eq_unit, Finset.sum_singleton, borderBlock_inl_inl, borderBlock_inl_inr,
    borderBlock_inr_inl, borderBlock_inr_inr]
  have h1 : t * (a * t + ∑ j : n, b j * d j) = t ^ 2 * a + t * ∑ j : n, b j * d j := by ring
  have h2 : ∑ i : n, d i * (b i * t + ∑ j : n, X i j * d j) =
      t * (∑ i : n, b i * d i) + ∑ i : n, d i * ∑ j : n, X i j * d j := by
    calc ∑ i : n, d i * (b i * t + ∑ j : n, X i j * d j)
      _ = ∑ i : n, (t * (b i * d i) + d i * ∑ j : n, X i j * d j) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : n, t * (b i * d i)) + ∑ i : n, d i * ∑ j : n, X i j * d j :=
          Finset.sum_add_distrib
      _ = t * (∑ i : n, b i * d i) + ∑ i : n, d i * ∑ j : n, X i j * d j := by
          rw [← Finset.mul_sum]
  change t * (a * t + ∑ j : n, b j * d j) +
      ∑ i : n, d i * (b i * t + ∑ j : n, X i j * d j) =
    t ^ 2 * a + 2 * t * (∑ i : n, b i * d i) + ∑ i : n, d i * ∑ j : n, X i j * d j
  rw [h1, h2]
  ring

private lemma dotProduct_borderBlock_mulVec_elim [Fintype n] (a : ℝ) (b : n → ℝ)
    (X : Matrix n n ℝ) (t : ℝ) (d : n → ℝ) :
    dotProduct (Sum.elim (fun _ ↦ t) d) (borderBlock a b X *ᵥ Sum.elim (fun _ ↦ t) d) =
      t ^ 2 * a + 2 * t * dotProduct b d + dotProduct d (X *ᵥ d) :=
  dotProduct_borderBlock_mulVec a b X (Sum.elim (fun _ ↦ t) d)

private lemma dotProduct_sub_smul_vecMulVec [Fintype n] (c : ℝ) (b : n → ℝ) (X : Matrix n n ℝ)
    (d : n → ℝ) :
    dotProduct d ((X - c • Matrix.vecMulVec b b) *ᵥ d) =
      dotProduct d (X *ᵥ d) - c * (dotProduct b d) ^ 2 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm d b, sq]

/-- Positive-semidefinite rank-one Schur complement for `a > 0`: `Matrix.borderBlock a b X` is
positive semidefinite if and only if `X - a⁻¹ • (b bᵀ)` is positive semidefinite. -/
theorem posSemidef_borderBlock_of_pos_iff [Finite n] {a : ℝ} (ha : 0 < a) (b : n → ℝ)
    (X : Matrix n n ℝ) :
    (borderBlock a b X).PosSemidef ↔ (X - a⁻¹ • Matrix.vecMulVec b b).PosSemidef := by
  let : Fintype n := Fintype.ofFinite n
  have hsymm_vec : (a⁻¹ • Matrix.vecMulVec b b).IsSymm := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (borderBlock a b X).IsHermitian ↔
      (X - a⁻¹ • Matrix.vecMulVec b b).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.isHermitian_iff_isSymm, isSymm_borderBlock_iff]
    refine ⟨fun hX ↦ hX.sub hsymm_vec, fun hsub ↦ ?_⟩
    have hX : X = (X - a⁻¹ • Matrix.vecMulVec b b) + a⁻¹ • Matrix.vecMulVec b b := by abel
    rw [hX]
    exact hsub.add hsymm_vec
  refine ⟨fun ⟨hH, hquad⟩ ↦ ⟨hHerm.mp hH, fun d ↦ ?_⟩,
      fun ⟨hH, hquad⟩ ↦ ⟨hHerm.mpr hH, fun w ↦ ?_⟩⟩
  · have hw := hquad (Sum.elim (fun _ ↦ -(a⁻¹ * dotProduct b d)) d)
    rw [star_trivial, dotProduct_borderBlock_mulVec_elim] at hw
    rw [star_trivial, dotProduct_sub_smul_vecMulVec]
    have hcalc : (-(a⁻¹ * dotProduct b d)) ^ 2 * a +
        2 * -(a⁻¹ * dotProduct b d) * dotProduct b d + dotProduct d (X *ᵥ d) =
        dotProduct d (X *ᵥ d) - a⁻¹ * (dotProduct b d) ^ 2 := by
      field_simp [ha.ne']
      ring
    linarith
  · rw [star_trivial, dotProduct_borderBlock_mulVec]
    set t : ℝ := w (.inl ())
    set d : n → ℝ := w ∘ Sum.inr
    have hd := hquad d
    rw [star_trivial, dotProduct_sub_smul_vecMulVec] at hd
    have hsq : 0 ≤ a * (t + a⁻¹ * dotProduct b d) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have hident : t ^ 2 * a + 2 * t * dotProduct b d + dotProduct d (X *ᵥ d) =
        a * (t + a⁻¹ * dotProduct b d) ^ 2 +
          (dotProduct d (X *ᵥ d) - a⁻¹ * (dotProduct b d) ^ 2) := by
      field_simp [ha.ne']
      ring
    linarith

/-- Positive-semidefinite rank-one Schur complement for `a = 1`: `Matrix.borderBlock 1 b X` is
positive semidefinite if and only if `X - b bᵀ` is positive semidefinite. -/
theorem posSemidef_borderBlock_one_iff [Finite n] (b : n → ℝ) (X : Matrix n n ℝ) :
    (borderBlock 1 b X).PosSemidef ↔ (X - Matrix.vecMulVec b b).PosSemidef := by
  simpa using posSemidef_borderBlock_of_pos_iff zero_lt_one b X

/-- Positive-semidefinite rank-one Schur complement for `a = 0`: `Matrix.borderBlock 0 b X` is
positive semidefinite if and only if `b = 0` and `X` is positive semidefinite. -/
theorem posSemidef_borderBlock_zero_iff [Finite n] (b : n → ℝ) (X : Matrix n n ℝ) :
    (borderBlock 0 b X).PosSemidef ↔ b = 0 ∧ X.PosSemidef := by
  classical
  let : Fintype n := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hH, hquad⟩ ↦ ?_, fun ⟨hb, hH, hquad⟩ ↦ ?_⟩
  · have hXH : X.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm] at hH ⊢
      exact (isSymm_borderBlock_iff 0 b X).mp hH
    have hXquad : ∀ d : n → ℝ, 0 ≤ star d ⬝ᵥ (X *ᵥ d) := fun d ↦ by
      have hw := hquad (Sum.elim (fun _ ↦ 0) d)
      rw [star_trivial, dotProduct_borderBlock_mulVec_elim] at hw
      simpa using hw
    have hb0 : b = 0 := by
      funext i
      by_contra hbi
      have hbi' : b i ≠ 0 := hbi
      set d : n → ℝ := Pi.single i 1
      have hbd : dotProduct b d = b i := by simp [dotProduct, d, Pi.single_apply]
      set q : ℝ := dotProduct d (X *ᵥ d)
      set t : ℝ := -(q + 1) / (2 * b i)
      have hw := hquad (Sum.elim (fun _ ↦ t) d)
      rw [star_trivial, dotProduct_borderBlock_mulVec_elim, hbd] at hw
      have hval : t ^ 2 * 0 + 2 * t * b i + q = -1 := by
        dsimp only [t]
        field_simp [hbi']
        ring
      linarith
    exact ⟨hb0, hXH, hXquad⟩
  · subst hb
    refine ⟨?_, fun w ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm] at hH ⊢
      exact (isSymm_borderBlock_iff 0 0 X).mpr hH
    · rw [star_trivial, dotProduct_borderBlock_mulVec]
      have hd := hquad (w ∘ Sum.inr)
      rw [star_trivial] at hd
      simpa using hd

/-- Monotonicity of positive semidefiniteness of `Matrix.borderBlock a b X` in the top-left
scalar `a`. -/
theorem posSemidef_borderBlock_mono [Finite n] {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) {b : n → ℝ}
    {X : Matrix n n ℝ} (hpos : (borderBlock a₁ b X).PosSemidef) :
    (borderBlock a₂ b X).PosSemidef := by
  let : Fintype n := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpos ⊢
  refine ⟨?_, fun w ↦ ?_⟩
  · have hH := hpos.1
    rw [Matrix.isHermitian_iff_isSymm, isSymm_borderBlock_iff] at hH ⊢
    exact hH
  · have hw := hpos.2 w
    rw [star_trivial, dotProduct_borderBlock_mulVec] at hw ⊢
    have hdiff : 0 ≤ w (.inl ()) ^ 2 * (a₂ - a₁) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha)
    linarith

end BorderBlockQuad

/-! ### Ping–Yu (1993) scalar-bordered copositive Schur complement -/

section CopositiveSchur
variable {n : Type*} [Fintype n]

private lemma isCopositive_borderBlock_schur_of_copositive {a : ℝ} {b : n → ℝ}
    {X : Matrix n n ℝ} (hM : (borderBlock a b X).IsCopositive) (ha : 0 ≤ a)
    (hXcop : X.IsCopositive) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hbd : dotProduct b d ≤ 0) :
    (dotProduct b d) ^ 2 ≤ a * dotProduct d (X *ᵥ d) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hdX : 0 ≤ dotProduct d (X *ᵥ d) := hXcop.dotProduct_mulVec_nonneg hd
    have hbd_nn : 0 ≤ dotProduct b d := by
      by_contra hlt
      push Not at hlt
      set t : ℝ := (dotProduct d (X *ᵥ d) + 1) / (-(2 * dotProduct b d))
      have ht_nn : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have hw := hM.dotProduct_mulVec_nonneg (v := Sum.elim (fun _ ↦ t) d)
        (fun c ↦ by rcases c with _ | i <;> [exact ht_nn; exact hd i])
      rw [dotProduct_borderBlock_mulVec_elim] at hw
      have hcalc : t ^ 2 * 0 + 2 * t * dotProduct b d + dotProduct d (X *ᵥ d) = -1 := by
        dsimp only [t]
        field_simp [hlt.ne]
        ring
      linarith
    have hbd0 : dotProduct b d = 0 := le_antisymm hbd hbd_nn
    rw [hbd0]
    norm_num
  · set t : ℝ := -(dotProduct b d) / a
    have ht_nn : 0 ≤ t := div_nonneg (neg_nonneg.mpr hbd) ha_pos.le
    have hw := hM.dotProduct_mulVec_nonneg (v := Sum.elim (fun _ ↦ t) d)
      (fun c ↦ by rcases c with _ | i <;> [exact ht_nn; exact hd i])
    rw [dotProduct_borderBlock_mulVec_elim] at hw
    have hmul : 0 ≤ a * (t ^ 2 * a + 2 * t * dotProduct b d + dotProduct d (X *ᵥ d)) :=
      mul_nonneg ha_pos.le hw
    have hcalc : a * (t ^ 2 * a + 2 * t * dotProduct b d + dotProduct d (X *ᵥ d)) =
        a * dotProduct d (X *ᵥ d) - (dotProduct b d) ^ 2 := by
      dsimp only [t]
      field_simp [ha_pos.ne']
      ring
    linarith

/-- **Ping–Yu (1993) scalar-bordered copositive Schur complement**: for any `X : Matrix n n ℝ`,
`Matrix.borderBlock a b X` is copositive if and only if `0 ≤ a`, `X` is copositive, and
`(b ⬝ᵥ d) ^ 2 ≤ a * (d ⬝ᵥ (X *ᵥ d))` for every `d ≥ 0` satisfying `b ⬝ᵥ d ≤ 0`. -/
theorem isCopositive_borderBlock_iff {a : ℝ} {b : n → ℝ} {X : Matrix n n ℝ} :
    (borderBlock a b X).IsCopositive ↔
      0 ≤ a ∧ X.IsCopositive ∧
        ∀ d : n → ℝ, (∀ i, 0 ≤ d i) → dotProduct b d ≤ 0 →
          (dotProduct b d) ^ 2 ≤ a * dotProduct d (X *ᵥ d) := by
  refine ⟨fun hM ↦ ?_, fun ⟨ha, hXcop, hschur⟩ w hw ↦ ?_⟩
  · have ha : 0 ≤ a := by
      have hw := hM.dotProduct_mulVec_nonneg (v := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0))
        (fun c ↦ by rcases c with _ | _ <;> simp)
      rw [dotProduct_borderBlock_mulVec_elim] at hw
      simpa using hw
    have hXcop : X.IsCopositive := fun d hd ↦ by
      have hw := hM.dotProduct_mulVec_nonneg (v := Sum.elim (fun _ ↦ (0 : ℝ)) d)
        (fun c ↦ by rcases c with _ | i <;> [exact le_rfl; exact hd i])
      rw [dotProduct_borderBlock_mulVec_elim] at hw
      simpa using hw
    exact ⟨ha, hXcop, fun d hd hbd ↦
      isCopositive_borderBlock_schur_of_copositive hM ha hXcop hd hbd⟩
  · rw [dotProduct_borderBlock_mulVec]
    set t : ℝ := w (.inl ())
    set d : n → ℝ := w ∘ Sum.inr
    have ht : 0 ≤ t := hw (.inl ())
    have hd : ∀ i, 0 ≤ d i := fun i ↦ hw (.inr i)
    have hdX : 0 ≤ dotProduct d (X *ᵥ d) := hXcop.dotProduct_mulVec_nonneg hd
    rcases le_total 0 (dotProduct b d) with hbd | hbd
    · have h1 : 0 ≤ t ^ 2 * a := mul_nonneg (sq_nonneg t) ha
      have h2 : 0 ≤ 2 * t * dotProduct b d := mul_nonneg (mul_nonneg zero_le_two ht) hbd
      linarith
    · have hsch := hschur d hd hbd
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hbd0 : dotProduct b d = 0 := by nlinarith [sq_nonneg (dotProduct b d)]
        rw [hbd0]
        linarith
      · have hcomp : 0 ≤ (t * a + dotProduct b d) ^ 2 +
            (a * dotProduct d (X *ᵥ d) - (dotProduct b d) ^ 2) :=
          add_nonneg (sq_nonneg _) (sub_nonneg.mpr hsch)
        have hmul : 0 ≤ a * (t ^ 2 * a + 2 * t * dotProduct b d + dotProduct d (X *ᵥ d)) := by
          linarith
        exact nonneg_of_mul_nonneg_right hmul ha_pos

/-- Zero-corner specialization (`a = 0`) of the copositive Schur complement:
`Matrix.borderBlock 0 b X` is copositive if and only if `X` is copositive and `b` is
entrywise nonnegative. -/
theorem isCopositive_borderBlock_zero_iff {b : n → ℝ} {X : Matrix n n ℝ} :
    (borderBlock 0 b X).IsCopositive ↔ X.IsCopositive ∧ ∀ i, 0 ≤ b i := by
  classical
  refine ⟨fun hM ↦ ?_, fun ⟨hXcop, hb⟩ ↦ ?_⟩
  · obtain ⟨-, hXcop, hschur⟩ := isCopositive_borderBlock_iff.mp hM
    refine ⟨hXcop, fun i ↦ ?_⟩
    by_contra hbi
    push Not at hbi
    set e : n → ℝ := Pi.single i 1
    have he : ∀ k, 0 ≤ e k := fun k ↦ by
      rcases eq_or_ne k i with rfl | hki <;> simp [e, *]
    have hbe : dotProduct b e = b i := by simp [dotProduct, e, Pi.single_apply]
    have hsch := hschur e he (by linarith)
    rw [hbe, zero_mul] at hsch
    nlinarith [sq_pos_of_neg hbi]
  · refine isCopositive_borderBlock_iff.mpr ⟨le_rfl, hXcop, fun d hd hbd ↦ ?_⟩
    have hbd_nn : 0 ≤ dotProduct b d :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (hd i)
    have hbd0 : dotProduct b d = 0 := le_antisymm hbd hbd_nn
    rw [hbd0]
    norm_num

/-- Monotonicity of copositivity of `Matrix.borderBlock a b X` in the top-left scalar `a`. -/
theorem isCopositive_borderBlock_mono {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) {b : n → ℝ}
    {X : Matrix n n ℝ} (hM : (borderBlock a₁ b X).IsCopositive) :
    (borderBlock a₂ b X).IsCopositive := fun w hw ↦ by
  have h1 := hM.dotProduct_mulVec_nonneg hw
  rw [dotProduct_borderBlock_mulVec] at h1 ⊢
  have hdiff : 0 ≤ w (.inl ()) ^ 2 * (a₂ - a₁) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha)
  linarith

/-- Minimum-corner decomposition: `Matrix.borderBlock (min a₁ a₂) b X` is copositive if and
only if both `Matrix.borderBlock a₁ b X` and `Matrix.borderBlock a₂ b X` are copositive. -/
theorem isCopositive_borderBlock_min_iff {a₁ a₂ : ℝ} {b : n → ℝ} {X : Matrix n n ℝ} :
    (borderBlock (min a₁ a₂) b X).IsCopositive ↔
      (borderBlock a₁ b X).IsCopositive ∧ (borderBlock a₂ b X).IsCopositive := by
  rcases min_cases a₁ a₂ with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
  · rw [hmin]
    exact ⟨fun h ↦ ⟨h, isCopositive_borderBlock_mono hle h⟩, And.left⟩
  · rw [hmin]
    exact ⟨fun h ↦ ⟨isCopositive_borderBlock_mono hle.le h, h⟩, And.right⟩

/-- Truncated-corner PSD specialization: for `0 ≤ s` and positive semidefinite `X`,
`Matrix.borderBlock (min 1 s) b X` is copositive if and only if every `d ≥ 0` with `b ⬝ᵥ d ≤ 0`
satisfies both `(b ⬝ᵥ d) ^ 2 ≤ d ⬝ᵥ (X *ᵥ d)` and `(b ⬝ᵥ d) ^ 2 ≤ s * (d ⬝ᵥ (X *ᵥ d))`. -/
theorem isCopositive_borderBlock_min_one_iff {s : ℝ} (hs : 0 ≤ s) {b : n → ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (borderBlock (min 1 s) b X).IsCopositive ↔
      ∀ d : n → ℝ, (∀ i, 0 ≤ d i) → dotProduct b d ≤ 0 →
        (dotProduct b d) ^ 2 ≤ dotProduct d (X *ᵥ d) ∧
          (dotProduct b d) ^ 2 ≤ s * dotProduct d (X *ᵥ d) := by
  have hXcop : X.IsCopositive := hX.isCopositive
  rw [isCopositive_borderBlock_min_iff, isCopositive_borderBlock_iff, isCopositive_borderBlock_iff]
  refine ⟨fun ⟨⟨_, _, h1⟩, ⟨_, _, hs'⟩⟩ d hd hbd ↦ ⟨by simpa using h1 d hd hbd, hs' d hd hbd⟩,
    fun h ↦ ⟨⟨zero_le_one, hXcop, fun d hd hbd ↦ by simpa using (h d hd hbd).1⟩,
      ⟨hs, hXcop, fun d hd hbd ↦ (h d hd hbd).2⟩⟩⟩

/-- **Symmetric copositive Schur complement**: `Matrix.borderBlock a b X` is symmetric copositive
(`IsSymmCopositive`) if and only if `0 ≤ a`, `X` is symmetric copositive, and
`(b ⬝ᵥ d) ^ 2 ≤ a * (d ⬝ᵥ (X *ᵥ d))` for every `d ≥ 0` satisfying `b ⬝ᵥ d ≤ 0`. -/
theorem isSymmCopositive_borderBlock_iff {a : ℝ} {b : n → ℝ} {X : Matrix n n ℝ} :
    (borderBlock a b X).IsSymmCopositive ↔
      0 ≤ a ∧ X.IsSymmCopositive ∧
        ∀ d : n → ℝ, (∀ i, 0 ≤ d i) → dotProduct b d ≤ 0 →
          (dotProduct b d) ^ 2 ≤ a * dotProduct d (X *ᵥ d) := by
  rw [isSymmCopositive_iff, isSymmCopositive_iff, isSymm_borderBlock_iff,
    isCopositive_borderBlock_iff]
  tauto

/-- Zero-corner specialization (`a = 0`) for symmetric copositivity:
`Matrix.borderBlock 0 b X` is symmetric copositive if and only if `X` is symmetric copositive and
`b` is entrywise nonnegative. -/
theorem isSymmCopositive_borderBlock_zero_iff {b : n → ℝ} {X : Matrix n n ℝ} :
    (borderBlock 0 b X).IsSymmCopositive ↔ X.IsSymmCopositive ∧ ∀ i, 0 ≤ b i := by
  rw [isSymmCopositive_iff, isSymmCopositive_iff, isSymm_borderBlock_iff,
    isCopositive_borderBlock_zero_iff]
  tauto

/-- Monotonicity of symmetric copositivity of `Matrix.borderBlock a b X` in the top-left scalar
`a`. -/
theorem isSymmCopositive_borderBlock_mono {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) {b : n → ℝ}
    {X : Matrix n n ℝ} (hM : (borderBlock a₁ b X).IsSymmCopositive) :
    (borderBlock a₂ b X).IsSymmCopositive :=
  ⟨(isSymm_borderBlock_iff a₂ b X).mpr ((isSymm_borderBlock_iff a₁ b X).mp hM.1),
    isCopositive_borderBlock_mono ha hM.2⟩

/-- Minimum-corner decomposition for symmetric copositivity: `Matrix.borderBlock (min a₁ a₂) b X`
is symmetric copositive if and only if both `Matrix.borderBlock a₁ b X` and
`Matrix.borderBlock a₂ b X` are symmetric copositive. -/
theorem isSymmCopositive_borderBlock_min_iff {a₁ a₂ : ℝ} {b : n → ℝ} {X : Matrix n n ℝ} :
    (borderBlock (min a₁ a₂) b X).IsSymmCopositive ↔
      (borderBlock a₁ b X).IsSymmCopositive ∧ (borderBlock a₂ b X).IsSymmCopositive := by
  rcases min_cases a₁ a₂ with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
  · rw [hmin]
    exact ⟨fun h ↦ ⟨h, isSymmCopositive_borderBlock_mono hle h⟩, And.left⟩
  · rw [hmin]
    exact ⟨fun h ↦ ⟨isSymmCopositive_borderBlock_mono hle.le h, h⟩, And.right⟩

/-- Truncated-corner PSD specialization for symmetric copositivity: for `0 ≤ s` and positive
semidefinite `X`, `Matrix.borderBlock (min 1 s) b X` is symmetric copositive if and only if every
`d ≥ 0` with `b ⬝ᵥ d ≤ 0` satisfies both `(b ⬝ᵥ d) ^ 2 ≤ d ⬝ᵥ (X *ᵥ d)` and
`(b ⬝ᵥ d) ^ 2 ≤ s * (d ⬝ᵥ (X *ᵥ d))`. -/
theorem isSymmCopositive_borderBlock_min_one_iff {s : ℝ} (hs : 0 ≤ s) {b : n → ℝ}
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (borderBlock (min 1 s) b X).IsSymmCopositive ↔
      ∀ d : n → ℝ, (∀ i, 0 ≤ d i) → dotProduct b d ≤ 0 →
        (dotProduct b d) ^ 2 ≤ dotProduct d (X *ᵥ d) ∧
          (dotProduct b d) ^ 2 ≤ s * dotProduct d (X *ᵥ d) := by
  rw [isSymmCopositive_iff, isSymm_borderBlock_iff, isCopositive_borderBlock_min_one_iff hs hX]
  exact ⟨And.right, fun h ↦ ⟨Matrix.isHermitian_iff_isSymm.mp hX.isHermitian, h⟩⟩

end CopositiveSchur

/-! ### Non-vacuity and sharpness sanity check -/

example :
    let b : Fin 2 → ℝ := ![1, 1]
    let X : Matrix (Fin 2) (Fin 2) ℝ := 1
    (borderBlock 1 b X).IsSymmCopositive ∧ ¬ (borderBlock 1 b X).PosSemidef := by
  intro b X
  refine ⟨?_, ?_⟩
  · refine isSymmCopositive_borderBlock_iff.mpr ⟨zero_le_one, ?_, fun d hd hbd ↦ ?_⟩
    · exact Matrix.PosSemidef.one.isSymmCopositive
    · have hbd0 : dotProduct b d = 0 := by
        have hnn : 0 ≤ dotProduct b d := by
          simp only [dotProduct, Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one,
            one_mul]
          exact add_nonneg (hd 0) (hd 1)
        exact le_antisymm hbd hnn
      rw [hbd0]
      norm_num [one_mul, Matrix.one_mulVec]
      exact add_nonneg (mul_self_nonneg (d 0)) (mul_self_nonneg (d 1))
  · intro hpsd
    have hw := hpsd.dotProduct_mulVec_nonneg (Sum.elim (fun _ ↦ (1 : ℝ)) (![-1, -1]))
    rw [star_trivial, dotProduct_borderBlock_mulVec_elim] at hw
    have hval : (1 : ℝ) ^ 2 * 1 + 2 * 1 * dotProduct b ![-1, -1] +
        dotProduct ![-1, -1] (X *ᵥ ![-1, -1]) = -1 := by
      simp [b, X, dotProduct, Fin.sum_univ_two]
      norm_num
    linarith

end Matrix
