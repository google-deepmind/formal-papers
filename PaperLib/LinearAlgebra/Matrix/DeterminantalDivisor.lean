module

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import PaperLib.LinearAlgebra.Matrix.Adjugate

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Determinantal Divisors and Uniqueness of Rectangular Smith Normal Form

This module develops the `k`-th determinantal divisor `Matrix.detDivisor` of an integer
rectangular matrix `A : Matrix (Fin n) (Fin m) ℤ` as the nonnegative greatest common divisor of all
`k × k` minor determinants of `A`, together with its fundamental divisibility chain, two-sided
`GL`-invariance, multiplicative divisibility via Cauchy–Binet, exact evaluation on rectangular
diagonal matrices, and the uniqueness and `GL`-equivalence classification of rectangular integer
Smith normal form.

## Main declarations

* `Matrix.detDivisor`, `Matrix.detDivisor_def`, `Matrix.normalize_detDivisor`,
  `Matrix.detDivisor_nonneg`, `Matrix.detDivisor_zero`, `Matrix.detDivisor_eq_zero_of_lt`,
  `Matrix.detDivisor_dvd`, `Matrix.dvd_detDivisor_iff`, `Matrix.detDivisor_eq_zero_iff`,
  `Matrix.detDivisor_dvd_det_submatrix`, `Matrix.detDivisor_one_eq_gcd_entries`,
  `Matrix.detDivisor_self_eq_abs_det`, `Matrix.detDivisor_transpose`: definition and basic
  divisibility, boundary, and transpose properties of `k`-th determinantal divisors.
* `Matrix.detDivisor_dvd_detDivisor_succ`, `Matrix.detDivisor_dvd_of_le`,
  `Matrix.detDivisor_succ_eq_zero_of_eq_zero`, `Matrix.detDivisor_eq_zero_of_le_of_eq_zero`:
  the determinantal divisibility chain `detDivisor A k ∣ detDivisor A (k + 1)` and propagation
  of vanishing.
* `Matrix.detDivisor_gl_eq_one`, `Matrix.detDivisor_mul_dvd_detDivisor_mul`,
  `Matrix.detDivisor_mul_eq_zero_of_left`, `Matrix.detDivisor_mul_eq_zero_of_right`,
  `Matrix.detDivisor_unit_mul`, `Matrix.detDivisor_mul_unit`, `Matrix.detDivisor_unit_mul_unit`:
  unit determinantal divisors of `GL` matrices, multiplicative divisibility via Cauchy–Binet, and
  left, right, and two-sided `GL`-invariance.
* `Matrix.detDivisor_rectDiagonal_of_le`, `Matrix.detDivisor_rectDiagonal_of_lt`,
  `Matrix.rect_smith_normal_form_unique`, `Matrix.rect_smith_normal_form_unique_heq`,
  `Matrix.exists_gl_mul_mul_eq_iff_detDivisor_eq`: evaluation on `Matrix.rectDiagonal` for chained
  positive diagonals, uniqueness of rectangular integer Smith normal form invariant factors and
  rank, and full `GL_n(ℤ) × GL_m(ℤ)` equivalence characterization.
* `Matrix.detDivisor_nonmultiplicative_witness`, `Matrix.detDivisor_rect_witness_two_by_three`:
  concrete non-multiplicativity (`1 * 1 ∣ 2` with strict divisibility) and rectangular `2 × 3`
  non-vacuity witnesses.

## References

* Juliana Coelho, *Type of homomorphisms of complex tori*, arXiv:2608.28655 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Definition and basic properties of determinantal divisors -/

section Basic

/-- The `k`-th determinantal divisor of `A : Matrix (Fin n) (Fin m) ℤ`: the nonnegative greatest
common divisor of all `k × k` minor determinants `(A.submatrix p.1 p.2).det` over embeddings
`p.1 : Fin k ↪ Fin n` and `p.2 : Fin k ↪ Fin m`. It equals `1` when `k = 0` and `0` when
`min n m < k` or every `k × k` minor vanishes. -/
noncomputable def detDivisor {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) : ℤ :=
  Finset.univ.gcd fun p : (Fin k ↪ Fin n) × (Fin k ↪ Fin m) ↦ (A.submatrix p.1 p.2).det

/-- Definitional equation for `Matrix.detDivisor`. -/
theorem detDivisor_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) :
    A.detDivisor k =
      Finset.univ.gcd fun p : (Fin k ↪ Fin n) × (Fin k ↪ Fin m) ↦ (A.submatrix p.1 p.2).det :=
  rfl

/-- Determinantal divisors are normalized in `ℤ`. -/
@[simp]
theorem normalize_detDivisor {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) :
    normalize (A.detDivisor k) = A.detDivisor k :=
  Finset.normalize_gcd

/-- Every determinantal divisor is nonnegative. -/
theorem detDivisor_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) :
    0 ≤ A.detDivisor k :=
  Int.nonneg_of_normalize_eq_self (normalize_detDivisor A k)

/-- The `k`-th determinantal divisor divides every `k × k` minor determinant. -/
theorem detDivisor_dvd {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin m) :
    A.detDivisor k ∣ (A.submatrix r c).det :=
  Finset.gcd_dvd (Finset.mem_univ (r, c))

/-- An integer divides `A.detDivisor k` if and only if it divides every `k × k` minor determinant
of `A`. -/
theorem dvd_detDivisor_iff {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℤ} {d : ℤ} :
    d ∣ A.detDivisor k ↔ ∀ (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin m), d ∣ (A.submatrix r c).det := by
  simp only [detDivisor_def, Finset.dvd_gcd_iff, Finset.mem_univ, Prod.forall, forall_true_left]

/-- `A.detDivisor k = 0` if and only if every `k × k` minor determinant of `A` vanishes. -/
theorem detDivisor_eq_zero_iff {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℤ} :
    A.detDivisor k = 0 ↔
      ∀ (r : Fin k ↪ Fin n) (c : Fin k ↪ Fin m), (A.submatrix r c).det = 0 := by
  simp only [detDivisor_def, Finset.gcd_eq_zero_iff, Finset.mem_univ, Prod.forall,
    forall_true_left]

/-- `A.detDivisor k` divides `(A.submatrix f g).det` for arbitrary (not necessarily injective)
row and column maps `f : Fin k → Fin n` and `g : Fin k → Fin m`. -/
theorem detDivisor_dvd_det_submatrix {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (f : Fin k → Fin n) (g : Fin k → Fin m) :
    A.detDivisor k ∣ (A.submatrix f g).det := by
  by_cases hf : Function.Injective f
  · by_cases hg : Function.Injective g
    · exact detDivisor_dvd A ⟨f, hf⟩ ⟨g, hg⟩
    · obtain ⟨j₁, j₂, hgeq, hne⟩ := Function.not_injective_iff.mp hg
      rw [det_zero_of_column_eq hne (fun i ↦ by simp [hgeq])]
      exact dvd_zero _
  · obtain ⟨i₁, i₂, hfeq, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext j; simp [hfeq])]
    exact dvd_zero _

/-- The `0`-th determinantal divisor of any matrix is `1`. -/
@[simp]
theorem detDivisor_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    A.detDivisor 0 = 1 := by
  refine Int.eq_one_of_dvd_one (detDivisor_nonneg A 0) ?_
  let r : Fin 0 ↪ Fin n := Function.Embedding.ofIsEmpty
  let c : Fin 0 ↪ Fin m := Function.Embedding.ofIsEmpty
  have hdet : (A.submatrix r c).det = 1 := det_isEmpty
  exact hdet ▸ detDivisor_dvd A r c

/-- If `min n m < k`, there are no `k × k` submatrices of `A`, so `A.detDivisor k = 0`. -/
theorem detDivisor_eq_zero_of_lt {n m k : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (hk : min n m < k) :
    A.detDivisor k = 0 := by
  rw [detDivisor_eq_zero_iff]
  intro r c
  rcases min_lt_iff.mp hk with hnk | hmk
  · have hle : k ≤ n := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_embedding r
    exact False.elim (Nat.not_le_of_gt hnk hle)
  · have hle : k ≤ m := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_embedding c
    exact False.elim (Nat.not_le_of_gt hmk hle)

/-- The `1`-st determinantal divisor equals the nonnegative gcd of all matrix entries. -/
theorem detDivisor_one_eq_gcd_entries {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) :
    A.detDivisor 1 = Finset.univ.gcd fun p : Fin n × Fin m ↦ A p.1 p.2 := by
  refine dvd_antisymm_of_normalize_eq (normalize_detDivisor A 1) Finset.normalize_gcd ?_ ?_
  · rw [Finset.dvd_gcd_iff]
    rintro ⟨i, j⟩ -
    let r : Fin 1 ↪ Fin n := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let c : Fin 1 ↪ Fin m := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hdet : (A.submatrix r c).det = A i j := by
      rw [det_unique]
      rfl
    exact hdet ▸ detDivisor_dvd A r c
  · rw [dvd_detDivisor_iff]
    intro r c
    have hdet : (A.submatrix r c).det = A (r 0) (c 0) := by
      rw [det_unique]
      rfl
    rw [hdet]
    exact Finset.gcd_dvd (Finset.mem_univ (r 0, c 0))

/-- For a square `n × n` matrix, the `n`-th determinantal divisor equals `|A.det|`. -/
theorem detDivisor_self_eq_abs_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.detDivisor n = |A.det| := by
  refine Int.dvd_antisymm (detDivisor_nonneg A n) (abs_nonneg A.det) ?_ ?_
  · have h0 := detDivisor_dvd A (Function.Embedding.refl (Fin n)) (Function.Embedding.refl (Fin n))
    have hsub : A.submatrix (Function.Embedding.refl (Fin n)) (Function.Embedding.refl (Fin n)) =
        A := by
      ext i j
      rfl
    rw [hsub] at h0
    rcases abs_choice A.det with h | h <;> rw [h]
    · exact h0
    · exact h0.neg_right
  · rw [dvd_detDivisor_iff]
    intro r c
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective r (Finite.injective_iff_bijective.mp r.injective)
    let τ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
    have hsub : A.submatrix r c = (A.submatrix id τ).submatrix σ id := by
      ext i j
      rfl
    rw [hsub, det_permute, ← det_transpose (A.submatrix id τ), transpose_submatrix, det_permute,
      det_transpose]
    exact (abs_dvd_self A.det).mul_left _ |>.mul_left _

/-- Transposing a matrix preserves all of its determinantal divisors. -/
@[simp]
theorem detDivisor_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) :
    Aᵀ.detDivisor k = A.detDivisor k := by
  refine Int.dvd_antisymm (detDivisor_nonneg Aᵀ k) (detDivisor_nonneg A k) ?_ ?_
  · rw [dvd_detDivisor_iff]
    intro r c
    rw [← det_transpose (A.submatrix r c), transpose_submatrix]
    exact detDivisor_dvd Aᵀ c r
  · rw [dvd_detDivisor_iff]
    intro r c
    rw [← det_transpose (Aᵀ.submatrix r c), transpose_submatrix, transpose_transpose]
    exact detDivisor_dvd A c r

end Basic

/-! ### Divisibility chain and propagation of vanishing -/

section DivisibilityChain

/-- **Determinantal divisibility chain.** For every `k : ℕ`, `A.detDivisor k ∣ A.detDivisor (k + 1)`
by Laplace cofactor expansion along row `0` of every `(k + 1) × (k + 1)` submatrix. -/
theorem detDivisor_dvd_detDivisor_succ {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (k : ℕ) :
    A.detDivisor k ∣ A.detDivisor (k + 1) := by
  rw [dvd_detDivisor_iff]
  intro r c
  rw [det_succ_row_zero]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rw [submatrix_submatrix]
  have hr' : Function.Injective (r ∘ Fin.succ) := r.injective.comp (Fin.succ_injective k)
  have hc' : Function.Injective (c ∘ j.succAbove) :=
    c.injective.comp (Fin.strictMono_succAbove j).injective
  exact (detDivisor_dvd A ⟨r ∘ Fin.succ, hr'⟩ ⟨c ∘ j.succAbove, hc'⟩).mul_left _

/-- For any `k₁ ≤ k₂`, `A.detDivisor k₁ ∣ A.detDivisor k₂`. -/
theorem detDivisor_dvd_of_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    A.detDivisor k₁ ∣ A.detDivisor k₂ := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t with
  | zero => simp
  | succ t ih => exact ih.trans (detDivisor_dvd_detDivisor_succ A (k₁ + t))

/-- If the `k`-th determinantal divisor vanishes, then the `(k + 1)`-th determinantal divisor
also vanishes. -/
theorem detDivisor_succ_eq_zero_of_eq_zero {n m k : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (h : A.detDivisor k = 0) :
    A.detDivisor (k + 1) = 0 := by
  have hdvd := detDivisor_dvd_detDivisor_succ A k
  rw [h, zero_dvd_iff] at hdvd
  exact hdvd

/-- If `k₁ ≤ k₂` and `A.detDivisor k₁ = 0`, then `A.detDivisor k₂ = 0`. -/
theorem detDivisor_eq_zero_of_le_of_eq_zero {n m k₁ k₂ : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (hk : k₁ ≤ k₂) (h : A.detDivisor k₁ = 0) :
    A.detDivisor k₂ = 0 := by
  have hdvd := detDivisor_dvd_of_le A hk
  rw [h, zero_dvd_iff] at hdvd
  exact hdvd

end DivisibilityChain

/-! ### Multiplicativity via Cauchy–Binet and `GL`-invariance -/

section MultiplicativityAndGL

/-- Every `k`-th determinantal divisor (`k ≤ n`) of an invertible integer matrix `U : GL (Fin n) ℤ`
equals `1`. -/
theorem detDivisor_gl_eq_one {n k : ℕ} (U : GL (Fin n) ℤ) (hk : k ≤ n) :
    detDivisor (U : Matrix (Fin n) (Fin n) ℤ) k = 1 := by
  have hU_abs : |(U : Matrix (Fin n) (Fin n) ℤ).det| = 1 := by
    have hunit : IsUnit (U : Matrix (Fin n) (Fin n) ℤ).det :=
      ⟨U.det, rfl⟩
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
  have hdvd : detDivisor (U : Matrix (Fin n) (Fin n) ℤ) k ∣ 1 := by
    have hle := detDivisor_dvd_of_le (U : Matrix (Fin n) (Fin n) ℤ) hk
    rwa [detDivisor_self_eq_abs_det, hU_abs] at hle
  exact Int.eq_one_of_dvd_one (detDivisor_nonneg (U : Matrix (Fin n) (Fin n) ℤ) k) hdvd

/-- **Cauchy–Binet divisibility for determinantal divisors.** For any conformable integer matrices
`A` and `B`, `A.detDivisor k * B.detDivisor k ∣ (A * B).detDivisor k`. -/
theorem detDivisor_mul_dvd_detDivisor_mul {n m p : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (B : Matrix (Fin m) (Fin p) ℤ) (k : ℕ) :
    A.detDivisor k * B.detDivisor k ∣ (A * B).detDivisor k := by
  rw [dvd_detDivisor_iff]
  intro r c
  have hsub : (A * B).submatrix r c = A.submatrix r id * B.submatrix id c := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hsub, Matrix.det_mul_eq_sum_fin_orderEmb]
  refine Finset.dvd_sum fun e _ ↦ ?_
  rw [submatrix_submatrix, submatrix_submatrix]
  exact mul_dvd_mul (detDivisor_dvd_det_submatrix A _ _) (detDivisor_dvd_det_submatrix B _ _)

/-- If `A.detDivisor k = 0`, then `(A * B).detDivisor k = 0`. -/
theorem detDivisor_mul_eq_zero_of_left {n m p k : ℕ} {A : Matrix (Fin n) (Fin m) ℤ}
    (B : Matrix (Fin m) (Fin p) ℤ) (h : A.detDivisor k = 0) :
    (A * B).detDivisor k = 0 := by
  have hdvd := detDivisor_mul_dvd_detDivisor_mul A B k
  rw [h, zero_mul, zero_dvd_iff] at hdvd
  exact hdvd

/-- If `B.detDivisor k = 0`, then `(A * B).detDivisor k = 0`. -/
theorem detDivisor_mul_eq_zero_of_right {n m p k : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    {B : Matrix (Fin m) (Fin p) ℤ} (h : B.detDivisor k = 0) :
    (A * B).detDivisor k = 0 := by
  have hdvd := detDivisor_mul_dvd_detDivisor_mul A B k
  rw [h, mul_zero, zero_dvd_iff] at hdvd
  exact hdvd

/-- Left multiplication by `U : GL (Fin n) ℤ` preserves every determinantal divisor. -/
theorem detDivisor_unit_mul {n m : ℕ} (U : GL (Fin n) ℤ) (A : Matrix (Fin n) (Fin m) ℤ)
    (k : ℕ) :
    detDivisor ((U : Matrix (Fin n) (Fin n) ℤ) * A) k = A.detDivisor k := by
  by_cases hkn : k ≤ n
  · have h1 : A.detDivisor k ∣ detDivisor ((U : Matrix (Fin n) (Fin n) ℤ) * A) k := by
      have h := detDivisor_mul_dvd_detDivisor_mul (U : Matrix (Fin n) (Fin n) ℤ) A k
      rwa [detDivisor_gl_eq_one U hkn, one_mul] at h
    have h2 : detDivisor ((U : Matrix (Fin n) (Fin n) ℤ) * A) k ∣ A.detDivisor k := by
      have h := detDivisor_mul_dvd_detDivisor_mul (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)
        ((U : Matrix (Fin n) (Fin n) ℤ) * A) k
      rw [detDivisor_gl_eq_one U⁻¹ hkn, one_mul, ← Matrix.mul_assoc] at h
      simpa using h
    exact Int.dvd_antisymm (detDivisor_nonneg _ k) (detDivisor_nonneg A k) h2 h1
  · have hklt : min n m < k := lt_of_le_of_lt (min_le_left n m) (Nat.lt_of_not_le hkn)
    rw [detDivisor_eq_zero_of_lt _ hklt, detDivisor_eq_zero_of_lt _ hklt]

/-- Right multiplication by `V : GL (Fin m) ℤ` preserves every determinantal divisor. -/
theorem detDivisor_mul_unit {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (V : GL (Fin m) ℤ)
    (k : ℕ) :
    detDivisor (A * (V : Matrix (Fin m) (Fin m) ℤ)) k = A.detDivisor k := by
  by_cases hkm : k ≤ m
  · have h1 : A.detDivisor k ∣ detDivisor (A * (V : Matrix (Fin m) (Fin m) ℤ)) k := by
      have h := detDivisor_mul_dvd_detDivisor_mul A (V : Matrix (Fin m) (Fin m) ℤ) k
      rwa [detDivisor_gl_eq_one V hkm, mul_one] at h
    have h2 : detDivisor (A * (V : Matrix (Fin m) (Fin m) ℤ)) k ∣ A.detDivisor k := by
      have h := detDivisor_mul_dvd_detDivisor_mul
        (A * (V : Matrix (Fin m) (Fin m) ℤ)) (↑V⁻¹ : Matrix (Fin m) (Fin m) ℤ) k
      rw [detDivisor_gl_eq_one V⁻¹ hkm, mul_one, Matrix.mul_assoc] at h
      simpa using h
    exact Int.dvd_antisymm (detDivisor_nonneg _ k) (detDivisor_nonneg A k) h2 h1
  · have hklt : min n m < k := lt_of_le_of_lt (min_le_right n m) (Nat.lt_of_not_le hkm)
    rw [detDivisor_eq_zero_of_lt _ hklt, detDivisor_eq_zero_of_lt _ hklt]

/-- Two-sided multiplication by `U : GL (Fin n) ℤ` and `V : GL (Fin m) ℤ` preserves every
determinantal divisor. -/
theorem detDivisor_unit_mul_unit {n m : ℕ} (U : GL (Fin n) ℤ) (A : Matrix (Fin n) (Fin m) ℤ)
    (V : GL (Fin m) ℤ) (k : ℕ) :
    detDivisor ((U : Matrix (Fin n) (Fin n) ℤ) * A * (V : Matrix (Fin m) (Fin m) ℤ)) k =
      A.detDivisor k := by
  rw [detDivisor_mul_unit, detDivisor_unit_mul]

end MultiplicativityAndGL

/-! ### Evaluation on `rectDiagonal` and uniqueness of rectangular Smith normal form -/

section RectangularSNF

/-- For a rectangular diagonal matrix `rectDiagonal n m d` whose diagonal entries `d : Fin r → ℤ`
are positive and form a divisibility chain `i ≤ j → d i ∣ d j`, the `k`-th determinantal divisor
for `k ≤ r ≤ min n m` equals the leading prefix product `∏ i : Fin k, d ⟨i, _⟩`. -/
theorem detDivisor_rectDiagonal_of_le {n m r k : ℕ} (hrn : r ≤ n) (hrm : r ≤ m)
    {d : Fin r → ℤ} (hd_pos : ∀ i : Fin r, 0 < d i)
    (hd_dvd : ∀ i j : Fin r, i ≤ j → d i ∣ d j) (hk : k ≤ r) :
    detDivisor (rectDiagonal n m d) k = ∏ i : Fin k, d ⟨i, lt_of_lt_of_le i.isLt hk⟩ := by
  have hprod_nonneg : 0 ≤ ∏ i : Fin k, d ⟨i, lt_of_lt_of_le i.isLt hk⟩ :=
    Finset.prod_nonneg fun i _ ↦ (hd_pos _).le
  refine Int.dvd_antisymm (detDivisor_nonneg _ k) hprod_nonneg ?_ ?_
  · let embN : Fin k ↪ Fin n := Fin.castLEEmb (hk.trans hrn)
    let embM : Fin k ↪ Fin m := Fin.castLEEmb (hk.trans hrm)
    have hsub : (rectDiagonal n m d).submatrix embN embM =
        diagonal (fun i : Fin k ↦ d ⟨i, lt_of_lt_of_le i.isLt hk⟩) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [submatrix_apply, diagonal_apply_eq, embN, embM, Fin.castLEEmb_apply]
        exact rectDiagonal_apply_same n m d _ _ rfl (lt_of_lt_of_le i.isLt hk)
      · have hne : ((embN i : Fin n) : ℕ) ≠ ((embM j : Fin m) : ℕ) :=
          fun heq ↦ hij (Fin.ext heq)
        simp only [submatrix_apply, diagonal_apply_ne _ hij]
        exact rectDiagonal_apply_ne n m d hne
    have hdvd := detDivisor_dvd (rectDiagonal n m d) embN embM
    rwa [hsub, det_diagonal] at hdvd
  · rw [dvd_detDivisor_iff]
    intro rEmb cEmb
    by_cases hlt : ∀ i : Fin k, (rEmb i : ℕ) < r
    · by_cases hrange : ∀ i : Fin k, ∃ j : Fin k, (rEmb i : ℕ) = (cEmb j : ℕ)
      · choose σ hσ using hrange
        have hσ_inj : Function.Injective σ := by
          intro i₁ i₂ heq
          apply rEmb.injective
          ext
          rw [hσ i₁, hσ i₂, heq]
        let π : Equiv.Perm (Fin k) :=
          Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
        let f : Fin k → Fin r := fun i ↦ ⟨rEmb i, hlt i⟩
        have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦
          rEmb.injective (Fin.ext (by simpa [f, Fin.ext_iff] using heq))
        have hsub : (rectDiagonal n m d).submatrix rEmb cEmb =
            (diagonal (fun i : Fin k ↦ d (f i))).submatrix id π.symm := by
          ext i j
          simp only [submatrix_apply, id_eq]
          by_cases hj : i = π.symm j
          · subst hj
            have hπ : π (π.symm j) = j := π.apply_symm_apply j
            have hval : (rEmb (π.symm j) : ℕ) = (cEmb j : ℕ) := by
              have hσj := hσ (π.symm j)
              change (rEmb (π.symm j) : ℕ) = (cEmb (π (π.symm j)) : ℕ) at hσj
              rwa [hπ] at hσj
            rw [rectDiagonal_apply_same n m d _ _ hval (hlt _), diagonal_apply_eq]
          · have hne : (rEmb i : ℕ) ≠ (cEmb j : ℕ) := by
              intro heq
              apply hj
              rw [← π.symm_apply_apply i]
              congr 1
              apply cEmb.injective
              ext
              have hσi : (rEmb i : ℕ) = (cEmb (π i) : ℕ) := hσ i
              omega
            rw [rectDiagonal_apply_ne n m d hne, diagonal_apply_ne _ hj]
        rw [hsub, ← det_transpose, transpose_submatrix, diagonal_transpose, det_permute,
          det_diagonal]
        refine dvd_mul_of_dvd_right ?_ _
        have hchain : ∀ ⦃a b : Fin r⦄, a ≤ b → d a ∣ d b := fun a b hab ↦ hd_dvd a b hab
        simpa [Fin.castLE] using Fin.prod_castLE_dvd_prod_of_injective hchain hk hf_inj
      · push Not at hrange
        obtain ⟨i₀, hi₀⟩ := hrange
        have hrow : ∀ j : Fin k, ((rectDiagonal n m d).submatrix rEmb cEmb) i₀ j = 0 := fun j ↦ by
          simp only [submatrix_apply]
          exact rectDiagonal_apply_ne n m d (hi₀ j)
        rw [det_eq_zero_of_row_eq_zero i₀ hrow]
        exact dvd_zero _
    · push Not at hlt
      obtain ⟨i₀, hi₀⟩ := hlt
      have hrow : ∀ j : Fin k, ((rectDiagonal n m d).submatrix rEmb cEmb) i₀ j = 0 := fun j ↦ by
        simp only [submatrix_apply]
        exact rectDiagonal_apply_of_ge n m d hi₀
      rw [det_eq_zero_of_row_eq_zero i₀ hrow]
      exact dvd_zero _

/-- When `r < k`, the trailing rows of `rectDiagonal n m d` vanish, so its `k`-th determinantal
divisor is `0`. -/
theorem detDivisor_rectDiagonal_of_lt {n m r k : ℕ} (hrk : r < k) (d : Fin r → ℤ) :
    detDivisor (rectDiagonal n m d) k = 0 := by
  rw [detDivisor_eq_zero_iff]
  intro rEmb cEmb
  by_cases hlt : ∀ i : Fin k, (rEmb i : ℕ) < r
  · have hle : k ≤ r := by
      let f : Fin k → Fin r := fun i ↦ ⟨rEmb i, hlt i⟩
      have hf : Function.Injective f := fun i₁ i₂ heq ↦
        rEmb.injective (Fin.ext (by simpa [f, Fin.ext_iff] using heq))
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    omega
  · push Not at hlt
    obtain ⟨i₀, hi₀⟩ := hlt
    exact det_eq_zero_of_row_eq_zero i₀ fun j ↦ rectDiagonal_apply_of_ge n m d hi₀

private lemma rectDiagonal_unique_of_detDivisor_eq {n m r₁ r₂ : ℕ}
    (hr₁n : r₁ ≤ n) (hr₁m : r₁ ≤ m) (hr₂n : r₂ ≤ n) (hr₂m : r₂ ≤ m)
    {d₁ : Fin r₁ → ℤ} {d₂ : Fin r₂ → ℤ}
    (hd₁_pos : ∀ i : Fin r₁, 0 < d₁ i) (hd₂_pos : ∀ i : Fin r₂, 0 < d₂ i)
    (hd₁_dvd : ∀ i j : Fin r₁, i ≤ j → d₁ i ∣ d₁ j)
    (hd₂_dvd : ∀ i j : Fin r₂, i ≤ j → d₂ i ∣ d₂ j)
    (hdiv : ∀ k : ℕ, detDivisor (rectDiagonal n m d₁) k = detDivisor (rectDiagonal n m d₂) k) :
    r₁ = r₂ ∧ ∀ (k : ℕ) (hk₁ : k < r₁) (hk₂ : k < r₂), d₁ ⟨k, hk₁⟩ = d₂ ⟨k, hk₂⟩ := by
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : detDivisor (rectDiagonal n m d₁) r₂ = 0 := detDivisor_rectDiagonal_of_lt hlt d₁
      have hpos : 0 < detDivisor (rectDiagonal n m d₂) r₂ := by
        rw [detDivisor_rectDiagonal_of_le hr₂n hr₂m hd₂_pos hd₂_dvd le_rfl]
        exact Finset.prod_pos fun i _ ↦ hd₂_pos _
      rw [hdiv r₂] at h0
      omega
    · have h0 : detDivisor (rectDiagonal n m d₂) r₁ = 0 := detDivisor_rectDiagonal_of_lt hgt d₂
      have hpos : 0 < detDivisor (rectDiagonal n m d₁) r₁ := by
        rw [detDivisor_rectDiagonal_of_le hr₁n hr₁m hd₁_pos hd₁_dvd le_rfl]
        exact Finset.prod_pos fun i _ ↦ hd₁_pos _
      rw [← hdiv r₁] at h0
      omega
  refine ⟨hr_eq, fun k hk₁ hk₂ ↦ ?_⟩
  have hk_eq : detDivisor (rectDiagonal n m d₁) k = detDivisor (rectDiagonal n m d₂) k := hdiv k
  have hk1_eq :
      detDivisor (rectDiagonal n m d₁) (k + 1) = detDivisor (rectDiagonal n m d₂) (k + 1) :=
    hdiv (k + 1)
  rw [detDivisor_rectDiagonal_of_le hr₁n hr₁m hd₁_pos hd₁_dvd hk₁.le,
    detDivisor_rectDiagonal_of_le hr₂n hr₂m hd₂_pos hd₂_dvd hk₂.le] at hk_eq
  rw [detDivisor_rectDiagonal_of_le hr₁n hr₁m hd₁_pos hd₁_dvd hk₁,
    detDivisor_rectDiagonal_of_le hr₂n hr₂m hd₂_pos hd₂_dvd hk₂,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc] at hk1_eq
  have hpre : (∏ i : Fin k, d₁ ⟨i, lt_of_lt_of_le i.isLt hk₁.le⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd₁_pos _).ne'
  have hcast :
      (∏ x : Fin k, d₁ ⟨(x.castSucc : ℕ), lt_of_lt_of_le x.castSucc.isLt hk₁⟩) =
        ∏ x : Fin k, d₂ ⟨(x.castSucc : ℕ), lt_of_lt_of_le x.castSucc.isLt hk₂⟩ := by
    simpa only [Fin.val_castSucc] using hk_eq
  rw [hcast] at hk1_eq
  have hpre2 : (∏ x : Fin k, d₂ ⟨(x.castSucc : ℕ), lt_of_lt_of_le x.castSucc.isLt hk₂⟩) ≠ 0 := by
    rw [← hcast]
    simpa only [Fin.val_castSucc] using hpre
  exact mul_left_cancel₀ hpre2 hk1_eq

/-- **Uniqueness of rectangular integer Smith normal form.** Any two rectangular Smith normal
forms `U₁ * A * V₁ = rectDiagonal n m d₁` and `U₂ * A * V₂ = rectDiagonal n m d₂` of the same
`n × m` integer matrix `A` (with positive divisibility-chain entries) have equal rank `r₁ = r₂`
and identical invariant factors `d₁ ⟨k, hk₁⟩ = d₂ ⟨k, hk₂⟩` at every index `k`. -/
theorem rect_smith_normal_form_unique {n m r₁ r₂ : ℕ}
    (hr₁n : r₁ ≤ n) (hr₁m : r₁ ≤ m) (hr₂n : r₂ ≤ n) (hr₂m : r₂ ≤ m)
    (A : Matrix (Fin n) (Fin m) ℤ)
    (U₁ U₂ : GL (Fin n) ℤ) (V₁ V₂ : GL (Fin m) ℤ)
    {d₁ : Fin r₁ → ℤ} {d₂ : Fin r₂ → ℤ}
    (hd₁_pos : ∀ i : Fin r₁, 0 < d₁ i) (hd₂_pos : ∀ i : Fin r₂, 0 < d₂ i)
    (hd₁_dvd : ∀ i j : Fin r₁, i ≤ j → d₁ i ∣ d₁ j)
    (hd₂_dvd : ∀ i j : Fin r₂, i ≤ j → d₂ i ∣ d₂ j)
    (h₁ : (U₁ : Matrix (Fin n) (Fin n) ℤ) * A * (V₁ : Matrix (Fin m) (Fin m) ℤ) =
      rectDiagonal n m d₁)
    (h₂ : (U₂ : Matrix (Fin n) (Fin n) ℤ) * A * (V₂ : Matrix (Fin m) (Fin m) ℤ) =
      rectDiagonal n m d₂) :
    r₁ = r₂ ∧ ∀ (k : ℕ) (hk₁ : k < r₁) (hk₂ : k < r₂), d₁ ⟨k, hk₁⟩ = d₂ ⟨k, hk₂⟩ := by
  refine rectDiagonal_unique_of_detDivisor_eq hr₁n hr₁m hr₂n hr₂m hd₁_pos hd₂_pos hd₁_dvd hd₂_dvd
    fun k ↦ ?_
  rw [← h₁, ← h₂, detDivisor_unit_mul_unit, detDivisor_unit_mul_unit]

/-- Heterogeneous-equality corollary of `Matrix.rect_smith_normal_form_unique`: two rectangular
Smith normal forms of the same matrix have equal rank and `HEq d₁ d₂`. -/
theorem rect_smith_normal_form_unique_heq {n m r₁ r₂ : ℕ}
    (hr₁n : r₁ ≤ n) (hr₁m : r₁ ≤ m) (hr₂n : r₂ ≤ n) (hr₂m : r₂ ≤ m)
    (A : Matrix (Fin n) (Fin m) ℤ)
    (U₁ U₂ : GL (Fin n) ℤ) (V₁ V₂ : GL (Fin m) ℤ)
    {d₁ : Fin r₁ → ℤ} {d₂ : Fin r₂ → ℤ}
    (hd₁_pos : ∀ i : Fin r₁, 0 < d₁ i) (hd₂_pos : ∀ i : Fin r₂, 0 < d₂ i)
    (hd₁_dvd : ∀ i j : Fin r₁, i ≤ j → d₁ i ∣ d₁ j)
    (hd₂_dvd : ∀ i j : Fin r₂, i ≤ j → d₂ i ∣ d₂ j)
    (h₁ : (U₁ : Matrix (Fin n) (Fin n) ℤ) * A * (V₁ : Matrix (Fin m) (Fin m) ℤ) =
      rectDiagonal n m d₁)
    (h₂ : (U₂ : Matrix (Fin n) (Fin n) ℤ) * A * (V₂ : Matrix (Fin m) (Fin m) ℤ) =
      rectDiagonal n m d₂) :
    r₁ = r₂ ∧ HEq d₁ d₂ := by
  obtain ⟨hr_eq, hd_eq⟩ := rect_smith_normal_form_unique hr₁n hr₁m hr₂n hr₂m A U₁ U₂ V₁ V₂
    hd₁_pos hd₂_pos hd₁_dvd hd₂_dvd h₁ h₂
  refine ⟨hr_eq, ?_⟩
  subst hr_eq
  refine heq_of_eq ?_
  funext i
  exact hd_eq i.val i.isLt i.isLt

/-- **Full `GL_n(ℤ) × GL_m(ℤ)` equivalence characterization.** Two `n × m` integer matrices `A`
and `B` satisfy `U * A * V = B` for some `U : GL (Fin n) ℤ` and `V : GL (Fin m) ℤ` if and only if
all of their determinantal divisors agree (`∀ k, A.detDivisor k = B.detDivisor k`). -/
theorem exists_gl_mul_mul_eq_iff_detDivisor_eq {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℤ) :
    (∃ (U : GL (Fin n) ℤ) (V : GL (Fin m) ℤ),
      (U : Matrix (Fin n) (Fin n) ℤ) * A * (V : Matrix (Fin m) (Fin m) ℤ) = B) ↔
      ∀ k : ℕ, A.detDivisor k = B.detDivisor k := by
  constructor
  · rintro ⟨U, V, rfl⟩ k
    exact (detDivisor_unit_mul_unit U A V k).symm
  · intro hdiv
    obtain ⟨r₁, hr₁n, hr₁m, U₁, V₁, d₁, hd₁_pos, hd₁_dvd, hSNF₁⟩ :=
      exists_rect_smith_normal_form A
    obtain ⟨r₂, hr₂n, hr₂m, U₂, V₂, d₂, hd₂_pos, hd₂_dvd, hSNF₂⟩ :=
      exists_rect_smith_normal_form B
    have hdiag_div : ∀ k : ℕ,
        detDivisor (rectDiagonal n m d₁) k = detDivisor (rectDiagonal n m d₂) k := by
      intro k
      rw [← hSNF₁, ← hSNF₂, detDivisor_unit_mul_unit, detDivisor_unit_mul_unit, hdiv k]
    obtain ⟨hr_eq, hd_eq⟩ := rectDiagonal_unique_of_detDivisor_eq hr₁n hr₁m hr₂n hr₂m
      hd₁_pos hd₂_pos hd₁_dvd hd₂_dvd hdiag_div
    have hrect : rectDiagonal n m d₁ = rectDiagonal n m d₂ := by
      subst hr_eq
      congr 1
      funext i
      exact hd_eq i.val i.isLt i.isLt
    refine ⟨U₂⁻¹ * U₁, V₁ * V₂⁻¹, ?_⟩
    have hB : B = (↑U₂⁻¹ : Matrix (Fin n) (Fin n) ℤ) * rectDiagonal n m d₂ *
        (↑V₂⁻¹ : Matrix (Fin m) (Fin m) ℤ) :=
      ((U₂.inv_mul_mul_inv_eq_iff_mul_mul_eq V₂).mpr hSNF₂).symm
    calc
      ((U₂⁻¹ * U₁ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) * A *
          ((V₁ * V₂⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ)
          = (↑U₂⁻¹ : Matrix (Fin n) (Fin n) ℤ) *
              ((U₁ : Matrix (Fin n) (Fin n) ℤ) * A * (V₁ : Matrix (Fin m) (Fin m) ℤ)) *
              (↑V₂⁻¹ : Matrix (Fin m) (Fin m) ℤ) := by
            simp only [Units.val_mul, Matrix.mul_assoc]
      _ = (↑U₂⁻¹ : Matrix (Fin n) (Fin n) ℤ) * rectDiagonal n m d₁ *
            (↑V₂⁻¹ : Matrix (Fin m) (Fin m) ℤ) := by rw [hSNF₁]
      _ = (↑U₂⁻¹ : Matrix (Fin n) (Fin n) ℤ) * rectDiagonal n m d₂ *
            (↑V₂⁻¹ : Matrix (Fin m) (Fin m) ℤ) := by rw [hrect]
      _ = B := hB.symm

end RectangularSNF

/-! ### Concrete non-multiplicativity and rectangular witnesses -/

section Witnesses

/-- **Strict non-multiplicativity of `detDivisor`.** For `A = diagonal ![1, 2]` and
`B = diagonal ![2, 1]`, we have `A.detDivisor 1 = 1`, `B.detDivisor 1 = 1`, and
`(A * B).detDivisor 1 = 2`, illustrating that
`A.detDivisor k * B.detDivisor k ∣ (A * B).detDivisor k` can be strict. -/
theorem detDivisor_nonmultiplicative_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℤ := diagonal ![2, 1]
    A.detDivisor 1 = 1 ∧ B.detDivisor 1 = 1 ∧ (A * B).detDivisor 1 = 2 := by
  intro A B
  have hA : A.detDivisor 1 = 1 := by
    refine Int.eq_one_of_dvd_one (detDivisor_nonneg A 1) ?_
    let e : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hdet : (A.submatrix e e).det = 1 := by
      rw [det_unique]
      rfl
    exact hdet ▸ detDivisor_dvd A e e
  have hB : B.detDivisor 1 = 1 := by
    refine Int.eq_one_of_dvd_one (detDivisor_nonneg B 1) ?_
    let e : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hdet : (B.submatrix e e).det = 1 := by
      rw [det_unique]
      rfl
    exact hdet ▸ detDivisor_dvd B e e
  have hAB : (A * B).detDivisor 1 = 2 := by
    have hmul : A * B = diagonal ![2, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, detDivisor_one_eq_gcd_entries]
    refine Int.dvd_antisymm (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) (by decide) ?_ ?_
    · exact Finset.gcd_dvd (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2)))
    · rw [Finset.dvd_gcd_iff]
      rintro ⟨i, j⟩ -
      fin_cases i <;> fin_cases j <;> decide
  exact ⟨hA, hB, hAB⟩

/-- **Rectangular `2 × 3` witness across all minor sizes.** For
`A = rectDiagonal 2 3 ![2, 6]`, the determinantal divisors are `1, 2, 12, 0` at `k = 0, 1, 2, 3`. -/
theorem detDivisor_rect_witness_two_by_three :
    let A : Matrix (Fin 2) (Fin 3) ℤ := rectDiagonal 2 3 ![2, 6]
    A.detDivisor 0 = 1 ∧ A.detDivisor 1 = 2 ∧ A.detDivisor 2 = 12 ∧ A.detDivisor 3 = 0 := by
  intro A
  have hd_pos : ∀ i : Fin 2, 0 < (![(2 : ℤ), 6]) i := fun i ↦ by fin_cases i <;> decide
  have hd_dvd : ∀ i j : Fin 2, i ≤ j → (![(2 : ℤ), 6]) i ∣ (![(2 : ℤ), 6]) j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact dvd_rfl
    · decide
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
    · exact dvd_rfl
  refine ⟨detDivisor_zero A, ?_, ?_, detDivisor_eq_zero_of_lt A (by decide)⟩
  · simpa using detDivisor_rectDiagonal_of_le (n := 2) (m := 3) (r := 2) (k := 1)
      (by decide) (by decide) hd_pos hd_dvd (by decide)
  · simpa [Fin.prod_univ_two] using
      detDivisor_rectDiagonal_of_le (n := 2) (m := 3) (r := 2) (k := 2)
        (by decide) (by decide) hd_pos hd_dvd (by decide)

end Witnesses

end Matrix
