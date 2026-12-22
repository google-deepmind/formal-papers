module

public import PaperLib.Analysis.SignRegularity.Density
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Determinant.Condensation

/-!
# Order-Bounded Sign-Regularity, Karlin's Criterion, Order-k Density, and Singular Constructions

Order-bounded sign-regular (`Matrix.IsSignRegularOfOrderWith`, `Matrix.IsSignRegularOfOrder`) and
strictly sign-regular (`Matrix.IsStrictlySignRegularOfOrderWith`,
`Matrix.IsStrictlySignRegularOfOrder`) matrices over ordered commutative rings, Cauchy–Binet
product preservation, Karlin's contiguous-minor criterion via Desnanot–Jacobi condensation, the
order-`k` Gantmacher–Krein density theorem, existence of strictly sign-regular matrices for every
sign pattern, singular rank-`(n - 1)` `SSR_{n - 1}` Gaussian-smoothed zero-padding constructions,
adjugate checkerboard sign bounds, and nontrivial `Fin 3` witnesses.

## Main declarations

* Order-bounded predicates & API: `Matrix.IsSignRegularOfOrderWith`,
  `Matrix.IsSignRegularOfOrder`, `Matrix.IsStrictlySignRegularOfOrderWith`,
  `Matrix.IsStrictlySignRegularOfOrder` (`_def`, `.mono`, `.ofOrder`, `.congr_pattern`,
  `.submatrix`, `.transpose`, `*_transpose_iff`, `*_zero`, `*_iff_ofOrder`,
  `isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder`,
  `isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder`, `.entry_sign`, `.det_sign`,
  `.det_ne_zero`).
* Cauchy–Binet closure: `Matrix.IsSignRegularOfOrderWith.mul`,
  `Matrix.IsStrictlySignRegularOfOrderWith.mul`, `.mul_isTotallyNonnegOfOrder`,
  `.mul_isTotallyPositive`, `.mul_isTotallyPositiveOfOrder`, and left-multiplication counterparts.
* **Karlin's contiguous-minor theorem**: `Matrix.HasSignedContiguousMinorsOfOrderWith`,
  `Matrix.HasSignedContiguousMinorsOfOrder`, `Matrix.HasSignedContiguousMinorsWith`,
  `Matrix.HasSignedContiguousMinors`,
  `Matrix.isStrictlySignRegularOfOrderWith_iff_hasSignedContiguousMinorsOfOrderWith`,
  `Matrix.isStrictlySignRegularOfOrder_iff_hasSignedContiguousMinorsOfOrder`,
  `Matrix.isStrictlySignRegularWith_iff_hasSignedContiguousMinorsWith`,
  `Matrix.isStrictlySignRegular_iff_hasSignedContiguousMinors`.
* **Order-`k` Gantmacher–Krein density theorem**:
  `Matrix.isStrictlySignRegularOfOrderWith_gaussKernel_mul`,
  `Matrix.exists_isStrictlySignRegularOfOrderWith_abs_sub_lt`,
  `Matrix.exists_tendsto_isStrictlySignRegularOfOrderWith`,
  `Matrix.isClosed_isSignRegularOfOrderWith`,
  `Matrix.closure_isStrictlySignRegularOfOrderWith`,
  `Matrix.dense_isStrictlySignRegularOfOrderWith`,
  `Matrix.exists_isStrictlySignRegularOfOrder_abs_sub_lt`,
  `Matrix.exists_tendsto_isStrictlySignRegularOfOrder`.
* Singular `SSR_{n - 1}` & adjugate signs: `Matrix.exists_isStrictlySignRegularWith`,
  `Matrix.isStrictlySignRegularOfOrderWith_gaussKernel_padZero`,
  `Matrix.exists_isStrictlySignRegularOfOrderWith_pred_det_eq_zero`,
  `Matrix.IsStrictlySignRegularOfOrderWith.adjugate_sign`,
  `Matrix.IsSignRegularOfOrderWith.adjugate_sign`,
  `Matrix.IsStrictlySignRegularOfOrderWith.adjugate_ne_zero`.
* `Fin 3` witnesses: `Matrix.exists_isStrictlySignRegularOfOrderWith_two_det_zero_finThree`,
  `Matrix.exists_isSignRegularOfOrderWith_two_one_det_neg_finThree`.

## References

* Projesh Nath Choudhury, Shivangi Yadav, *Sign regular matrices and variation diminution:
  single-vector tests and characterizations, following Schoenberg, Gantmacher-Krein, and
  Motzkin*, arXiv:2307.11822 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Order-bounded sign-regularity predicates and Cauchy–Binet closure -/

section OrderPredicates

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

/-- `A : Matrix ι κ R` is **sign-regular of order `k` with sign pattern `ε : ℕ → ℤˣ`** if for
every `1 ≤ r ≤ k`, every `r × r` minor with strictly increasing row and column indices satisfies
`0 ≤ (ε r : R) * det`. -/
def IsSignRegularOfOrderWith (k : ℕ) (ε : ℕ → ℤˣ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → ι⦄ ⦃cols : Fin r → κ⦄,
    StrictMono rows → StrictMono cols → 0 ≤ (ε r : R) * (A.submatrix rows cols).det

theorem isSignRegularOfOrderWith_def (k : ℕ) (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    A.IsSignRegularOfOrderWith k ε ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → ι⦄ ⦃cols : Fin r → κ⦄,
        StrictMono rows → StrictMono cols → 0 ≤ (ε r : R) * (A.submatrix rows cols).det :=
  Iff.rfl

/-- `A : Matrix ι κ R` is **sign-regular of order `k`** if it is sign-regular of order `k` with
respect to some sign pattern `ε : ℕ → ℤˣ`. -/
def IsSignRegularOfOrder (k : ℕ) (A : Matrix ι κ R) : Prop :=
  ∃ ε : ℕ → ℤˣ, A.IsSignRegularOfOrderWith k ε

theorem isSignRegularOfOrder_def (k : ℕ) (A : Matrix ι κ R) :
    A.IsSignRegularOfOrder k ↔ ∃ ε : ℕ → ℤˣ, A.IsSignRegularOfOrderWith k ε := Iff.rfl

/-- `A : Matrix ι κ R` is **strictly sign-regular of order `k` with sign pattern `ε : ℕ → ℤˣ`** if
for every `1 ≤ r ≤ k`, every `r × r` minor with strictly increasing row and column indices
satisfies `0 < (ε r : R) * det`. -/
def IsStrictlySignRegularOfOrderWith (k : ℕ) (ε : ℕ → ℤˣ) (A : Matrix ι κ R) : Prop :=
  ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → ι⦄ ⦃cols : Fin r → κ⦄,
    StrictMono rows → StrictMono cols → 0 < (ε r : R) * (A.submatrix rows cols).det

theorem isStrictlySignRegularOfOrderWith_def (k : ℕ) (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    A.IsStrictlySignRegularOfOrderWith k ε ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃rows : Fin r → ι⦄ ⦃cols : Fin r → κ⦄,
        StrictMono rows → StrictMono cols → 0 < (ε r : R) * (A.submatrix rows cols).det :=
  Iff.rfl

/-- `A : Matrix ι κ R` is **strictly sign-regular of order `k`** if it is strictly sign-regular of
order `k` with respect to some sign pattern `ε : ℕ → ℤˣ`. -/
def IsStrictlySignRegularOfOrder (k : ℕ) (A : Matrix ι κ R) : Prop :=
  ∃ ε : ℕ → ℤˣ, A.IsStrictlySignRegularOfOrderWith k ε

theorem isStrictlySignRegularOfOrder_def (k : ℕ) (A : Matrix ι κ R) :
    A.IsStrictlySignRegularOfOrder k ↔ ∃ ε : ℕ → ℤˣ, A.IsStrictlySignRegularOfOrderWith k ε :=
  Iff.rfl

theorem IsSignRegularOfOrderWith.mono {k₁ k₂ : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith k₂ ε) (hk : k₁ ≤ k₂) : A.IsSignRegularOfOrderWith k₁ ε :=
  fun _ hr1 hrk _ _ hr hc ↦ hA hr1 (hrk.trans hk) hr hc

theorem IsSignRegularOfOrder.mono {k₁ k₂ : ℕ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrder k₂) (hk : k₁ ≤ k₂) : A.IsSignRegularOfOrder k₁ :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.mono hk⟩

theorem IsStrictlySignRegularOfOrderWith.mono {k₁ k₂ : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrderWith k₂ ε) (hk : k₁ ≤ k₂) :
    A.IsStrictlySignRegularOfOrderWith k₁ ε :=
  fun _ hr1 hrk _ _ hr hc ↦ hA hr1 (hrk.trans hk) hr hc

theorem IsStrictlySignRegularOfOrder.mono {k₁ k₂ : ℕ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrder k₂) (hk : k₁ ≤ k₂) : A.IsStrictlySignRegularOfOrder k₁ :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.mono hk⟩

theorem IsSignRegularWith.ofOrder {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularWith ε) (k : ℕ) : A.IsSignRegularOfOrderWith k ε :=
  fun _ hr1 _ _ _ hr hc ↦ hA hr1 hr hc

theorem IsSignRegular.ofOrder {A : Matrix ι κ R} (hA : A.IsSignRegular) (k : ℕ) :
    A.IsSignRegularOfOrder k := let ⟨ε, hε⟩ := hA; ⟨ε, hε.ofOrder k⟩

theorem IsStrictlySignRegularWith.ofOrder {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularWith ε) (k : ℕ) : A.IsStrictlySignRegularOfOrderWith k ε :=
  fun _ hr1 _ _ _ hr hc ↦ hA hr1 hr hc

theorem IsStrictlySignRegular.ofOrder {A : Matrix ι κ R} (hA : A.IsStrictlySignRegular) (k : ℕ) :
    A.IsStrictlySignRegularOfOrder k := let ⟨ε, hε⟩ := hA; ⟨ε, hε.ofOrder k⟩

theorem IsStrictlySignRegularOfOrderWith.isSignRegularOfOrderWith {k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι κ R} (hA : A.IsStrictlySignRegularOfOrderWith k ε) :
    A.IsSignRegularOfOrderWith k ε := fun _ hr1 hrk _ _ hr hc ↦ (hA hr1 hrk hr hc).le

theorem IsSignRegularOfOrderWith.isSignRegularOfOrder {k : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith k ε) : A.IsSignRegularOfOrder k := ⟨ε, hA⟩

theorem IsStrictlySignRegularOfOrderWith.isStrictlySignRegularOfOrder {k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι κ R} (hA : A.IsStrictlySignRegularOfOrderWith k ε) :
    A.IsStrictlySignRegularOfOrder k := ⟨ε, hA⟩

theorem IsStrictlySignRegularOfOrderWith.isSignRegularOfOrder {k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι κ R} (hA : A.IsStrictlySignRegularOfOrderWith k ε) :
    A.IsSignRegularOfOrder k := hA.isSignRegularOfOrderWith.isSignRegularOfOrder

theorem IsStrictlySignRegularOfOrder.isSignRegularOfOrder {k : ℕ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrder k) : A.IsSignRegularOfOrder k :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.isSignRegularOfOrderWith⟩

/-- Congruence of `IsSignRegularOfOrderWith` under agreement of sign patterns on `1 ≤ r ≤ k`. -/
theorem IsSignRegularOfOrderWith.congr_pattern {k : ℕ} {ε ε' : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hε : ∀ r, 1 ≤ r → r ≤ k → ε r = ε' r) (hA : A.IsSignRegularOfOrderWith k ε) :
    A.IsSignRegularOfOrderWith k ε' := fun r hr1 hrk _ _ hr hc ↦ hε r hr1 hrk ▸ hA hr1 hrk hr hc

/-- Congruence of `IsStrictlySignRegularOfOrderWith` under agreement of sign patterns on
`1 ≤ r ≤ k`. -/
theorem IsStrictlySignRegularOfOrderWith.congr_pattern {k : ℕ} {ε ε' : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hε : ∀ r, 1 ≤ r → r ≤ k → ε r = ε' r) (hA : A.IsStrictlySignRegularOfOrderWith k ε) :
    A.IsStrictlySignRegularOfOrderWith k ε' :=
  fun r hr1 hrk _ _ hr hc ↦ hε r hr1 hrk ▸ hA hr1 hrk hr hc

protected theorem IsSignRegularOfOrderWith.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {k : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith k ε) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) : (A.submatrix f g).IsSignRegularOfOrderWith k ε :=
  fun _ hr1 hrk _ _ hr hc ↦ by
    simpa [submatrix_submatrix] using hA hr1 hrk (hf.comp hr) (hg.comp hc)

protected theorem IsSignRegularOfOrder.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {k : ℕ} {A : Matrix ι κ R} (hA : A.IsSignRegularOfOrder k)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).IsSignRegularOfOrder k := let ⟨ε, hε⟩ := hA; ⟨ε, hε.submatrix hf hg⟩

protected theorem IsStrictlySignRegularOfOrderWith.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {k : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrderWith k ε) {f : ι' → ι} {g : κ' → κ}
    (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).IsStrictlySignRegularOfOrderWith k ε :=
  fun _ hr1 hrk _ _ hr hc ↦ by
    simpa [submatrix_submatrix] using hA hr1 hrk (hf.comp hr) (hg.comp hc)

protected theorem IsStrictlySignRegularOfOrder.submatrix {ι' κ' : Type*} [PartialOrder ι']
    [PartialOrder κ'] {k : ℕ} {A : Matrix ι κ R} (hA : A.IsStrictlySignRegularOfOrder k)
    {f : ι' → ι} {g : κ' → κ} (hf : StrictMono f) (hg : StrictMono g) :
    (A.submatrix f g).IsStrictlySignRegularOfOrder k := let ⟨ε, hε⟩ := hA; ⟨ε, hε.submatrix hf hg⟩

protected theorem IsSignRegularOfOrderWith.transpose {k : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith k ε) : Aᵀ.IsSignRegularOfOrderWith k ε :=
  fun _ hr1 hrk _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hr1 hrk hc hr

@[simp, grind =] theorem isSignRegularOfOrderWith_transpose_iff (k : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix ι κ R) : Aᵀ.IsSignRegularOfOrderWith k ε ↔ A.IsSignRegularOfOrderWith k ε :=
  ⟨fun h ↦ by simpa using h.transpose, IsSignRegularOfOrderWith.transpose⟩

protected theorem IsSignRegularOfOrder.transpose {k : ℕ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrder k) : Aᵀ.IsSignRegularOfOrder k :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.transpose⟩

@[simp, grind =] theorem isSignRegularOfOrder_transpose_iff (k : ℕ) (A : Matrix ι κ R) :
    Aᵀ.IsSignRegularOfOrder k ↔ A.IsSignRegularOfOrder k :=
  ⟨fun h ↦ by simpa using h.transpose, IsSignRegularOfOrder.transpose⟩

protected theorem IsStrictlySignRegularOfOrderWith.transpose {k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι κ R} (hA : A.IsStrictlySignRegularOfOrderWith k ε) :
    Aᵀ.IsStrictlySignRegularOfOrderWith k ε :=
  fun _ hr1 hrk _ _ hr hc ↦ by simpa [← transpose_submatrix, det_transpose] using hA hr1 hrk hc hr

@[simp, grind =] theorem isStrictlySignRegularOfOrderWith_transpose_iff (k : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix ι κ R) :
    Aᵀ.IsStrictlySignRegularOfOrderWith k ε ↔ A.IsStrictlySignRegularOfOrderWith k ε :=
  ⟨fun h ↦ by simpa using h.transpose, IsStrictlySignRegularOfOrderWith.transpose⟩

protected theorem IsStrictlySignRegularOfOrder.transpose {k : ℕ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrder k) : Aᵀ.IsStrictlySignRegularOfOrder k :=
  let ⟨ε, hε⟩ := hA; ⟨ε, hε.transpose⟩

@[simp, grind =] theorem isStrictlySignRegularOfOrder_transpose_iff (k : ℕ) (A : Matrix ι κ R) :
    Aᵀ.IsStrictlySignRegularOfOrder k ↔ A.IsStrictlySignRegularOfOrder k :=
  ⟨fun h ↦ by simpa using h.transpose, IsStrictlySignRegularOfOrder.transpose⟩

@[simp] theorem isSignRegularOfOrderWith_zero (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    A.IsSignRegularOfOrderWith 0 ε := fun _ hr1 hr0 _ _ _ _ ↦ absurd (hr1.trans hr0) (by decide)

@[simp] theorem isStrictlySignRegularOfOrderWith_zero (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    A.IsStrictlySignRegularOfOrderWith 0 ε :=
  fun _ hr1 hr0 _ _ _ _ ↦ absurd (hr1.trans hr0) (by decide)

@[simp] theorem isSignRegularOfOrder_zero (A : Matrix ι κ R) : A.IsSignRegularOfOrder 0 :=
  ⟨1, isSignRegularOfOrderWith_zero 1 A⟩

@[simp] theorem isStrictlySignRegularOfOrder_zero (A : Matrix ι κ R) :
    A.IsStrictlySignRegularOfOrder 0 := ⟨1, isStrictlySignRegularOfOrderWith_zero 1 A⟩

private lemma card_le_min_of_strictMono_fin {m n r : ℕ} {rows : Fin r → Fin m}
    {cols : Fin r → Fin n} (hr : StrictMono rows) (hc : StrictMono cols) : r ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hr.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hc.injective)

/-- On `Fin m × Fin n` matrices, `IsSignRegularWith ε` agrees with
`IsSignRegularOfOrderWith k ε` whenever `min m n ≤ k`. -/
theorem isSignRegularWith_iff_ofOrder {m n k : ℕ} (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R)
    (hk : min m n ≤ k) : A.IsSignRegularWith ε ↔ A.IsSignRegularOfOrderWith k ε :=
  ⟨fun h ↦ h.ofOrder k, fun h _ hr1 _ _ hr hc ↦
    h hr1 ((card_le_min_of_strictMono_fin hr hc).trans hk) hr hc⟩

/-- On `Fin m × Fin n` matrices, `IsStrictlySignRegularWith ε` agrees with
`IsStrictlySignRegularOfOrderWith k ε` whenever `min m n ≤ k`. -/
theorem isStrictlySignRegularWith_iff_ofOrder {m n k : ℕ} (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) (hk : min m n ≤ k) :
    A.IsStrictlySignRegularWith ε ↔ A.IsStrictlySignRegularOfOrderWith k ε :=
  ⟨fun h ↦ h.ofOrder k, fun h _ hr1 _ _ hr hc ↦
    h hr1 ((card_le_min_of_strictMono_fin hr hc).trans hk) hr hc⟩

/-- On `Fin m × Fin n` matrices, `IsSignRegular` agrees with `IsSignRegularOfOrder k` whenever
`min m n ≤ k`. -/
theorem isSignRegular_iff_ofOrder {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R) (hk : min m n ≤ k) :
    A.IsSignRegular ↔ A.IsSignRegularOfOrder k :=
  exists_congr fun ε ↦ isSignRegularWith_iff_ofOrder ε A hk

/-- On `Fin m × Fin n` matrices, `IsStrictlySignRegular` agrees with
`IsStrictlySignRegularOfOrder k` whenever `min m n ≤ k`. -/
theorem isStrictlySignRegular_iff_ofOrder {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (hk : min m n ≤ k) : A.IsStrictlySignRegular ↔ A.IsStrictlySignRegularOfOrder k :=
  exists_congr fun ε ↦ isStrictlySignRegularWith_iff_ofOrder ε A hk

/-- Order-`k` total nonnegativity agrees with order-`k` sign-regularity for the constant-`1`
pattern. -/
theorem isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder [ZeroLEOneClass R] (k : ℕ)
    (A : Matrix ι κ R) : A.IsSignRegularOfOrderWith k 1 ↔ A.IsTotallyNonnegOfOrder k := by
  refine ⟨fun hA r hrk _ _ hr hc ↦ ?_, fun hA _ _ hrk _ _ hr hc ↦ by simpa using hA hrk hr hc⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp [det_isEmpty, zero_le_one]
  · simpa using hA hr1 hrk hr hc

/-- Order-`k` total positivity agrees with order-`k` strict sign-regularity for the constant-`1`
pattern. -/
theorem isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder [ZeroLEOneClass R]
    [NeZero (1 : R)] (k : ℕ) (A : Matrix ι κ R) :
    A.IsStrictlySignRegularOfOrderWith k 1 ↔ A.IsTotallyPositiveOfOrder k := by
  refine ⟨fun hA r hrk _ _ hr hc ↦ ?_, fun hA _ _ hrk _ _ hr hc ↦ by simpa using hA hrk hr hc⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp [det_isEmpty, zero_lt_one]
  · simpa using hA hr1 hrk hr hc

theorem IsTotallyNonnegOfOrder.isSignRegularOfOrder {k : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyNonnegOfOrder k) : A.IsSignRegularOfOrder k :=
  ⟨1, fun _ _ hrk _ _ hr hc ↦ by simpa using hA hrk hr hc⟩

theorem IsTotallyPositiveOfOrder.isStrictlySignRegularOfOrder {k : ℕ} {A : Matrix ι κ R}
    (hA : A.IsTotallyPositiveOfOrder k) : A.IsStrictlySignRegularOfOrder k :=
  ⟨1, fun _ _ hrk _ _ hr hc ↦ by simpa using hA hrk hr hc⟩

private lemma strictMono_finOne_const {α : Type*} [Preorder α] (a : α) :
    StrictMono (fun _ : Fin 1 ↦ a) := fun i j hij ↦ absurd hij (by omega)

/-- Entry sign bound for an order-`k` sign-regular matrix (`1 ≤ k`). -/
theorem IsSignRegularOfOrderWith.entry_sign {k : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith k ε) (hk : 1 ≤ k) (i : ι) (j : κ) :
    0 ≤ (ε 1 : R) * A i j := by
  simpa [det_fin_one] using hA (r := 1) le_rfl hk (strictMono_finOne_const i)
    (strictMono_finOne_const j)

/-- Entry strict sign bound for an order-`k` strictly sign-regular matrix (`1 ≤ k`). -/
theorem IsStrictlySignRegularOfOrderWith.entry_sign {k : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrderWith k ε) (hk : 1 ≤ k) (i : ι) (j : κ) :
    0 < (ε 1 : R) * A i j := by
  simpa [det_fin_one] using hA (r := 1) le_rfl hk (strictMono_finOne_const i)
    (strictMono_finOne_const j)

theorem IsStrictlySignRegularOfOrderWith.entry_ne_zero {k : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrderWith k ε) (hk : 1 ≤ k) (i : ι) (j : κ) : A i j ≠ 0 := by
  intro h0; have hpos := hA.entry_sign hk i j; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Full-determinant sign bound for a square `Fin n` order-`k` sign-regular matrix (`1 ≤ n ≤ k`). -/
theorem IsSignRegularOfOrderWith.det_sign {n k : ℕ} {ε : ℕ → ℤˣ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSignRegularOfOrderWith k ε) (hn : 1 ≤ n) (hnk : n ≤ k) : 0 ≤ (ε n : R) * A.det := by
  simpa [submatrix_id_id] using hA (rows := id) (cols := id) hn hnk strictMono_id strictMono_id

/-- Full-determinant strict sign bound for a square `Fin n` order-`k` strictly sign-regular matrix
(`1 ≤ n ≤ k`). -/
theorem IsStrictlySignRegularOfOrderWith.det_sign {n k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsStrictlySignRegularOfOrderWith k ε)
    (hn : 1 ≤ n) (hnk : n ≤ k) : 0 < (ε n : R) * A.det := by
  simpa [submatrix_id_id] using hA (rows := id) (cols := id) hn hnk strictMono_id strictMono_id

theorem IsStrictlySignRegularOfOrderWith.det_ne_zero {n k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsStrictlySignRegularOfOrderWith k ε)
    (hn : 1 ≤ n) (hnk : n ≤ k) : A.det ≠ 0 := by
  intro h0; have hpos := hA.det_sign hn hnk; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

theorem IsStrictlySignRegularOfOrder.det_ne_zero {n k : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsStrictlySignRegularOfOrder k) (hn : 1 ≤ n) (hnk : n ≤ k) : A.det ≠ 0 :=
  let ⟨_, hε⟩ := hA; hε.det_ne_zero hn hnk

end OrderPredicates

section CauchyBinetOrder

private lemma sign_mul_det_mul {R : Type*} [CommRing R] (e₁ e₂ : ℤˣ) (a b : R) :
    (((e₁ * e₂ : ℤˣ) : ℤ) : R) * (a * b) = ((e₁ : R) * a) * ((e₂ : R) * b) := by
  simp only [Units.val_mul, Int.cast_mul]; ring

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R]
  [LinearOrder R] [IsStrictOrderedRing R]

/-- **Cauchy–Binet product closure for order-`k` sign-regularity**: multiplying an order-`k`
`SR_k(ε₁)` matrix with an order-`k` `SR_k(ε₂)` matrix produces an order-`k` `SR_k(ε₁ · ε₂)`
matrix. -/
theorem IsSignRegularOfOrderWith.mul {p k : ℕ} {ε₁ ε₂ : ℕ → ℤˣ} {A : Matrix ι (Fin p) R}
    {B : Matrix (Fin p) κ R} (hA : A.IsSignRegularOfOrderWith k ε₁)
    (hB : B.IsSignRegularOfOrderWith k ε₂) :
    (A * B).IsSignRegularOfOrderWith k (fun r ↦ ε₁ r * ε₂ r) := by
  intro r hr1 hrk rows cols hrows hcols
  rw [det_submatrix_mul_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [sign_mul_det_mul]
  exact mul_nonneg (hA hr1 hrk hrows (s.val.orderEmbOfFin s.property).strictMono)
    (hB hr1 hrk (s.val.orderEmbOfFin s.property).strictMono hcols)

/-- **Cauchy–Binet product closure for order-`k` strict sign-regularity**: when `k ≤ p`,
multiplying an order-`k` `SSR_k(ε₁)` matrix (`ι × Fin p`) with an order-`k` `SSR_k(ε₂)` matrix
(`Fin p × κ`) produces an order-`k` `SSR_k(ε₁ · ε₂)` matrix. -/
theorem IsStrictlySignRegularOfOrderWith.mul {p k : ℕ} {ε₁ ε₂ : ℕ → ℤˣ} {A : Matrix ι (Fin p) R}
    {B : Matrix (Fin p) κ R} (hkp : k ≤ p) (hA : A.IsStrictlySignRegularOfOrderWith k ε₁)
    (hB : B.IsStrictlySignRegularOfOrderWith k ε₂) :
    (A * B).IsStrictlySignRegularOfOrderWith k (fun r ↦ ε₁ r * ε₂ r) := by
  intro r hr1 hrk rows cols hrows hcols
  rw [det_submatrix_mul_eq_sum_powersetCard, Finset.mul_sum]
  have hrp : r ≤ p := hrk.trans hkp
  let s₀ : Finset (Fin p) := (Finset.univ : Finset (Fin r)).map
    ⟨Fin.castLE hrp, Fin.castLE_injective hrp⟩
  refine Finset.sum_pos (fun s _ ↦ ?_) ⟨⟨s₀, by simp [s₀]⟩, Finset.mem_univ _⟩
  rw [sign_mul_det_mul]
  exact mul_pos (hA hr1 hrk hrows (s.val.orderEmbOfFin s.property).strictMono)
    (hB hr1 hrk (s.val.orderEmbOfFin s.property).strictMono hcols)

/-- Right multiplication by a `TN_k` matrix preserves `IsSignRegularOfOrderWith k ε`. -/
theorem IsSignRegularOfOrderWith.mul_isTotallyNonnegOfOrder {p k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsSignRegularOfOrderWith k ε) (hB : B.IsTotallyNonnegOfOrder k) :
    (A * B).IsSignRegularOfOrderWith k ε :=
  (hA.mul ((isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder k B).mpr hB)).congr_pattern
    fun _ _ _ ↦ mul_one _

/-- Left multiplication by a `TN_k` matrix preserves `IsSignRegularOfOrderWith k ε`. -/
theorem IsTotallyNonnegOfOrder.mul_isSignRegularOfOrderWith {p k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsTotallyNonnegOfOrder k) (hB : B.IsSignRegularOfOrderWith k ε) :
    (A * B).IsSignRegularOfOrderWith k ε :=
  (((isSignRegularOfOrderWith_one_iff_isTotallyNonnegOfOrder k A).mpr hA).mul hB).congr_pattern
    fun _ _ _ ↦ one_mul _

/-- Right multiplication by a totally positive matrix preserves `IsSignRegularOfOrderWith k ε`. -/
theorem IsSignRegularOfOrderWith.mul_isTotallyPositive {p k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsSignRegularOfOrderWith k ε) (hB : B.IsTotallyPositive) :
    (A * B).IsSignRegularOfOrderWith k ε :=
  hA.mul_isTotallyNonnegOfOrder (hB.isTotallyNonnegRect.ofOrder k)

/-- Left multiplication by a totally positive matrix preserves `IsSignRegularOfOrderWith k ε`. -/
theorem IsTotallyPositive.mul_isSignRegularOfOrderWith {p k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R}
    (hA : A.IsTotallyPositive) (hB : B.IsSignRegularOfOrderWith k ε) :
    (A * B).IsSignRegularOfOrderWith k ε :=
  (hA.isTotallyNonnegRect.ofOrder k).mul_isSignRegularOfOrderWith hB

/-- When `k ≤ p`, right multiplication by a `TP_k` matrix preserves
`IsStrictlySignRegularOfOrderWith k ε`. -/
theorem IsStrictlySignRegularOfOrderWith.mul_isTotallyPositiveOfOrder {p k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R} (hkp : k ≤ p)
    (hA : A.IsStrictlySignRegularOfOrderWith k ε) (hB : B.IsTotallyPositiveOfOrder k) :
    (A * B).IsStrictlySignRegularOfOrderWith k ε :=
  (hA.mul hkp ((isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder k B).mpr
    hB)).congr_pattern fun _ _ _ ↦ mul_one _

/-- When `k ≤ p`, left multiplication by a `TP_k` matrix preserves
`IsStrictlySignRegularOfOrderWith k ε`. -/
theorem IsTotallyPositiveOfOrder.mul_isStrictlySignRegularOfOrderWith {p k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R} (hkp : k ≤ p)
    (hA : A.IsTotallyPositiveOfOrder k) (hB : B.IsStrictlySignRegularOfOrderWith k ε) :
    (A * B).IsStrictlySignRegularOfOrderWith k ε :=
  (((isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder k A).mpr hA).mul hkp
    hB).congr_pattern fun _ _ _ ↦ one_mul _

/-- When `k ≤ p`, right multiplication by a totally positive matrix preserves
`IsStrictlySignRegularOfOrderWith k ε`. -/
theorem IsStrictlySignRegularOfOrderWith.mul_isTotallyPositive {p k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R} (hkp : k ≤ p)
    (hA : A.IsStrictlySignRegularOfOrderWith k ε) (hB : B.IsTotallyPositive) :
    (A * B).IsStrictlySignRegularOfOrderWith k ε :=
  hA.mul_isTotallyPositiveOfOrder hkp (hB.ofOrder k)

/-- When `k ≤ p`, left multiplication by a totally positive matrix preserves
`IsStrictlySignRegularOfOrderWith k ε`. -/
theorem IsTotallyPositive.mul_isStrictlySignRegularOfOrderWith {p k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι (Fin p) R} {B : Matrix (Fin p) κ R} (hkp : k ≤ p)
    (hA : A.IsTotallyPositive) (hB : B.IsStrictlySignRegularOfOrderWith k ε) :
    (A * B).IsStrictlySignRegularOfOrderWith k ε :=
  (hA.ofOrder k).mul_isStrictlySignRegularOfOrderWith hkp hB

end CauchyBinetOrder

/-! ### 2. Karlin's contiguous-minor theorem for `SSR_k` -/

section KarlinDefs

variable {m n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]

/-- Every contiguous `r × r` minor of `A` of order `1 ≤ r ≤ k` has strict sign `ε r`. -/
def HasSignedContiguousMinorsOfOrderWith (k : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
    0 < (ε r : R) * (A.contiguousSubmatrix r hi hj).det

theorem hasSignedContiguousMinorsOfOrderWith_def (k : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    A.HasSignedContiguousMinorsOfOrderWith k ε ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → r ≤ k → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        0 < (ε r : R) * (A.contiguousSubmatrix r hi hj).det := Iff.rfl

/-- Every contiguous `r × r` minor of `A` of order `1 ≤ r ≤ k` has strict sign matching some
pattern `ε : ℕ → ℤˣ`. -/
def HasSignedContiguousMinorsOfOrder (k : ℕ) (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ ε : ℕ → ℤˣ, A.HasSignedContiguousMinorsOfOrderWith k ε

theorem hasSignedContiguousMinorsOfOrder_def (k : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    A.HasSignedContiguousMinorsOfOrder k ↔
      ∃ ε : ℕ → ℤˣ, A.HasSignedContiguousMinorsOfOrderWith k ε := Iff.rfl

theorem HasSignedContiguousMinorsOfOrderWith.mono {k₁ k₂ : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) R} (hA : A.HasSignedContiguousMinorsOfOrderWith k₂ ε)
    (hk : k₁ ≤ k₂) : A.HasSignedContiguousMinorsOfOrderWith k₁ ε :=
  fun _ hr1 hrk _ _ hi hj ↦ hA hr1 (hrk.trans hk) hi hj

theorem HasSignedContiguousMinorsOfOrder.mono {k₁ k₂ : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (hA : A.HasSignedContiguousMinorsOfOrder k₂) (hk : k₁ ≤ k₂) :
    A.HasSignedContiguousMinorsOfOrder k₁ := let ⟨ε, hε⟩ := hA; ⟨ε, hε.mono hk⟩

/-- Every nonempty contiguous minor of `A` has strict sign `ε r`. -/
def HasSignedContiguousMinorsWith (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃r : ℕ⦄, 1 ≤ r → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
    0 < (ε r : R) * (A.contiguousSubmatrix r hi hj).det

theorem hasSignedContiguousMinorsWith_def (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) :
    A.HasSignedContiguousMinorsWith ε ↔
      ∀ ⦃r : ℕ⦄, 1 ≤ r → ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + r ≤ m) (hj : j₀ + r ≤ n),
        0 < (ε r : R) * (A.contiguousSubmatrix r hi hj).det := Iff.rfl

/-- Every nonempty contiguous minor of `A` has strict sign matching some pattern `ε : ℕ → ℤˣ`. -/
def HasSignedContiguousMinors (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ ε : ℕ → ℤˣ, A.HasSignedContiguousMinorsWith ε

theorem hasSignedContiguousMinors_def (A : Matrix (Fin m) (Fin n) R) :
    A.HasSignedContiguousMinors ↔ ∃ ε : ℕ → ℤˣ, A.HasSignedContiguousMinorsWith ε := Iff.rfl

end KarlinDefs

section KarlinProof

private lemma det_appendSingleLastCol_order {R : Type*} [CommRing R] {t : ℕ}
    (C : Matrix (Fin (t + 1)) (Fin t) R) (p : Fin (t + 1)) :
    (Matrix.of fun i : Fin (t + 1) ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)).det =
      (-1 : R) ^ (p.val + t) * (C.submatrix p.succAbove id).det := by
  let M : Matrix (Fin (t + 1)) (Fin (t + 1)) R :=
    Matrix.of fun i ↦ Fin.snoc (C i) (if i = p then (1 : R) else 0)
  change M.det = _
  rw [Matrix.det_succ_column M (Fin.last t), Finset.sum_eq_single p]
  · have hsub : M.submatrix p.succAbove (Fin.last t).succAbove = C.submatrix p.succAbove id := by
      ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
    rw [hsub]; simp [M, Fin.snoc_last]
  · intro i _ hip; simp [M, Fin.snoc_last, hip]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma submatrix_appendSingle_dropFirstCol_order {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (p : Fin (s + 3))
    (f : Fin (s + 2) → Fin (s + 3)) (q' : Fin (s + 2)) (hiff : ∀ i, f i = p ↔ i = q') :
    (Matrix.of fun i : Fin (s + 3) ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)).submatrix
        f (0 : Fin (s + 3)).succAbove =
      Matrix.of fun i : Fin (s + 2) ↦
        Fin.snoc ((B.submatrix f Fin.succ) i) (if i = q' then (1 : R) else 0) := by
  ext i j; simp only [submatrix_apply, Fin.zero_succAbove, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · change Fin.snoc (α := fun _ ↦ R) (B (f i)) _ (Fin.last (s + 2)) = _
    rw [Fin.snoc_last, Fin.snoc_last]; simp [hiff]
  · have hcast : j'.castSucc.succ = j'.succ.castSucc := (Fin.succ_castSucc j').symm
    change Fin.snoc (α := fun _ ↦ R) (B (f i)) _ j'.castSucc.succ =
      Fin.snoc (α := fun _ ↦ R) (B.submatrix f Fin.succ i) _ j'.castSucc
    rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

private lemma karlin_three_term_identity {R : Type*} [CommRing R] {s : ℕ}
    (B : Matrix (Fin (s + 3)) (Fin (s + 2)) R) (q : Fin (s + 1)) :
    (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix q.castSucc.succ.succAbove id).det =
      (B.submatrix Fin.castSucc id).det *
          ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
        (B.submatrix Fin.succ id).det *
          ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
  let p : Fin (s + 3) := q.castSucc.succ
  let M : Matrix (Fin (s + 3)) (Fin (s + 3)) R :=
    Matrix.of fun i ↦ Fin.snoc (B i) (if i = p then (1 : R) else 0)
  have hDJ := Matrix.det_interiorCore_mul_det M
  have hcore : interiorCore M = B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ := by
    ext i j; simp only [interiorCore_apply, M, Matrix.of_apply, submatrix_apply]
    have hcast : j.castSucc.succ = j.succ.castSucc := (Fin.succ_castSucc j).symm
    change Fin.snoc (α := fun _ ↦ R) (B i.castSucc.succ) _ j.castSucc.succ = _
    rw [hcast, Fin.snoc_castSucc]
  have hdetM : M.det = (-1 : R) ^ (q.val + 1 + (s + 2)) * (B.submatrix p.succAbove id).det := by
    simpa [M, p] using det_appendSingleLastCol_order B p
  have hTL : M.submatrix (Fin.last (s + 2)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.castSucc id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBL : M.submatrix (0 : Fin (s + 3)).succAbove (Fin.last (s + 2)).succAbove =
      B.submatrix Fin.succ id := by ext i j; simp [M, Fin.succAbove_last, Fin.snoc_castSucc]
  have hBR : (M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.val + (s + 1)) *
        ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det := by
    rw [show M.submatrix (0 : Fin (s + 3)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.succ (0 : Fin (s + 3)).succAbove from rfl,
      submatrix_appendSingle_dropFirstCol_order B p Fin.succ q.castSucc (fun _ ↦ by simp [p])]
    simpa using det_appendSingleLastCol_order (B.submatrix Fin.succ Fin.succ) q.castSucc
  have hTR : (M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove).det =
      (-1 : R) ^ (q.val + 1 + (s + 1)) *
        ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det := by
    rw [show M.submatrix (Fin.last (s + 2)).succAbove (0 : Fin (s + 3)).succAbove =
        M.submatrix Fin.castSucc (0 : Fin (s + 3)).succAbove by
        ext i j; simp [Fin.succAbove_last],
      submatrix_appendSingle_dropFirstCol_order B p Fin.castSucc q.succ
        (fun _ ↦ by simp [p, Fin.ext_iff])]
    simpa using det_appendSingleLastCol_order (B.submatrix Fin.castSucc Fin.succ) q.succ
  rw [hcore, hdetM, hTL, hBL, hBR, hTR] at hDJ
  set σ : R := (-1 : R) ^ (q.val + (s + 1))
  have hσ_sq : σ * σ = 1 := by
    dsimp [σ]; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h1 : (-1 : R) ^ (q.val + 1 + (s + 2)) = σ := by
    dsimp [σ]
    rw [show q.val + 1 + (s + 2) = q.val + (s + 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  have h2 : (-1 : R) ^ (q.val + 1 + (s + 1)) = -σ := by
    dsimp [σ]
    rw [show q.val + 1 + (s + 1) = q.val + (s + 1) + 1 by omega, pow_add, pow_one, mul_neg_one]
  rw [h1, h2] at hDJ
  have hmul := congrArg (σ * ·) hDJ
  calc (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
        (B.submatrix p.succAbove id).det
      = (σ * σ) * _ := by rw [hσ_sq, one_mul]
    _ = σ * ((B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det *
          (σ * (B.submatrix p.succAbove id).det)) := by ring
    _ = σ * ((B.submatrix Fin.castSucc id).det *
          (σ * ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det) -
        (-σ * ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) *
          (B.submatrix Fin.succ id).det) := hmul
    _ = (σ * σ) * ((B.submatrix Fin.castSucc id).det *
            ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det +
          (B.submatrix Fin.succ id).det *
            ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) := by ring
    _ = _ := by rw [hσ_sq, one_mul]

private lemma strictMono_fin_step_le_order {m k : ℕ} {f : Fin (k + 1) → Fin m}
    (hf : StrictMono f) {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) :
    (f ⟨a, by omega⟩).val + (b - a) ≤ (f ⟨b, by omega⟩).val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt := hf (show (⟨a + d, by omega⟩ : Fin (k + 1)) < ⟨a + (d + 1), by omega⟩ by
      change a + d < a + (d + 1); omega)
    exact Nat.le_trans (Nat.succ_le_succ (ih (by omega) (by omega))) hlt

private lemma exists_insert_strictMono_order {m s : ℕ} {rows : Fin (s + 2) → Fin m}
    (hrows : StrictMono rows) (hspan : s + 1 < (rows (Fin.last (s + 1))).val - (rows 0).val) :
    ∃ (rows' : Fin (s + 3) → Fin m) (q : Fin (s + 1)),
      StrictMono rows' ∧ rows' 0 = rows 0 ∧
      rows' (Fin.last (s + 2)) = rows (Fin.last (s + 1)) ∧
      rows' ∘ q.castSucc.succ.succAbove = rows := by
  have hgap : ∃ a : Fin (s + 1), (rows a.castSucc).val + 1 < (rows a.succ).val := by
    by_contra hall; push Not at hall
    have hle : ∀ t : ℕ, (ht : t ≤ s + 1) → (rows ⟨t, by omega⟩).val ≤ (rows 0).val + t := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        have hstep := hall ⟨t, by omega⟩; have hprev := ih (by omega)
        change (rows ⟨t + 1, by omega⟩).val ≤ (rows ⟨t, by omega⟩).val + 1 at hstep; omega
    have hlast := hle (s + 1) le_rfl
    change (rows (Fin.last (s + 1))).val ≤ (rows 0).val + (s + 1) at hlast; omega
  obtain ⟨q, hq⟩ := hgap
  let rows' : Fin (s + 3) → Fin m := fun i ↦
    if hlt : i.val < q.val + 1 then rows ⟨i.val, by omega⟩
    else if heq : i.val = q.val + 1 then ⟨(rows q.castSucc).val + 1, by omega⟩
    else rows ⟨i.val - 1, by omega⟩
  have hmono : StrictMono rows' := fun i j hij ↦ by
    have hval : i.val < j.val := hij
    simp only [rows']; split_ifs with hi1 hj1 hj2 hi2 hj3 hj4
    · exact hrows (show (⟨i.val, _⟩ : Fin (s + 2)) < ⟨j.val, _⟩ from hval)
    · have := hrows.monotone (show (⟨i.val, by omega⟩ : Fin (s + 2)) ≤ q.castSucc by
        change i.val ≤ q.val; omega)
      change (rows ⟨i.val, by omega⟩).val < (rows q.castSucc).val + 1; omega
    · exact hrows (show (⟨i.val, _⟩ : Fin (s +
        2)) < ⟨j.val - 1, _⟩ by change i.val < j.val - 1; omega)
    · omega
    · omega
    · have := hrows.monotone (show q.succ ≤ (⟨j.val - 1, by omega⟩ : Fin (s + 2)) by
        change q.val + 1 ≤ j.val - 1; omega)
      change (rows q.castSucc).val + 1 < (rows ⟨j.val - 1, by omega⟩).val; omega
    · omega
    · omega
    · exact hrows (show (⟨i.val - 1, _⟩ : Fin (s + 2)) < ⟨j.val - 1, _⟩ by
        change i.val - 1 < j.val - 1; omega)
  refine ⟨rows', q, hmono, by simp [rows'], ?_, ?_⟩
  · simp only [rows', Fin.val_last]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]; rfl
  · ext i; simp only [Function.comp_apply, rows']
    by_cases hlt : i.castSucc < q.castSucc.succ
    · have hval : i.val < q.val + 1 := hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp [hval]
    · have hge : q.castSucc.succ ≤ i.castSucc := not_lt.mp hlt
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      have hval : q.val + 1 ≤ i.val := hge
      rw [dite_eq_right (by simp; omega), dite_eq_right (by simp; omega)]; simp

private lemma karlin_rows_step {m n s : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {c₁ c₂ : R} {A : Matrix (Fin m) (Fin n) R}
    (hsmall : ∀ ⦃rows : Fin (s + 1) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 1) ≤ n),
      StrictMono rows →
        0 < c₁ * (A.submatrix rows (fun b : Fin (s + 1) ↦ ⟨j₀ + b.val, by omega⟩)).det)
    (hcontig : ∀ ⦃i₀ j₀ : ℕ⦄ (hi : i₀ + (s + 2) ≤ m) (hj : j₀ + (s + 2) ≤ n),
      0 < c₂ * (A.contiguousSubmatrix (s + 2) hi hj).det) :
    ∀ ⦃rows : Fin (s + 2) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n),
      StrictMono rows →
        0 < c₂ * (A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩)).det := by
  have haux : ∀ (d : ℕ) ⦃rows : Fin (s + 2) → Fin m⦄ ⦃j₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n),
      StrictMono rows → (rows (Fin.last (s + 1))).val - (rows 0).val = d →
      0 < c₂ * (A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩)).det := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro rows j₀ hj hrows hspan
      have hge : s + 1 ≤ (rows (Fin.last (s + 1))).val - (rows 0).val := by
        have hstep := strictMono_fin_step_le_order hrows (Nat.zero_le (s + 1)) le_rfl
        change (rows 0).val + (s + 1 - 0) ≤ (rows (Fin.last (s + 1))).val at hstep; omega
      by_cases hgt : s + 1 < (rows (Fin.last (s + 1))).val - (rows 0).val
      · obtain ⟨rows', q, hrows', h0', hlast', hcomp⟩ := exists_insert_strictMono_order hrows hgt
        let cols : Fin (s + 2) → Fin n := fun b ↦ ⟨j₀ + b.val, by omega⟩
        let B : Matrix (Fin (s + 3)) (Fin (s + 2)) R := A.submatrix rows' cols
        have hid := karlin_three_term_identity B q
        have hLHS2 : B.submatrix q.castSucc.succ.succAbove id = A.submatrix rows cols := by
          ext i j; simp only [B, submatrix_apply, id_eq]
          rw [← Function.comp_apply (f := rows'), hcomp]
        have hsmall_B (f : Fin (s + 1) → Fin (s + 3)) (hf : StrictMono f) :
            0 < c₁ * (B.submatrix f Fin.succ).det := by
          have hsub : B.submatrix f Fin.succ =
              A.submatrix (rows' ∘ f) (fun b : Fin (s + 1) ↦ ⟨(j₀ + 1) + b.val, by omega⟩) := by
            ext i j; simp only [B, submatrix_apply, Function.comp_apply, cols]
            congr 1; ext; simp; omega
          rw [hsub]; exact hsmall (by omega) (hrows'.comp hf)
        have hcore_pos := hsmall_B _ (Fin.strictMono_succ.comp Fin.strictMono_castSucc)
        have hBR_pos := hsmall_B _ (Fin.strictMono_succ.comp q.castSucc.strictMono_succAbove)
        have hTR_pos := hsmall_B _ (Fin.strictMono_castSucc.comp q.succ.strictMono_succAbove)
        have hTL_pos : 0 < c₂ * (B.submatrix Fin.castSucc id).det := by
          have hlt_last : (rows' (Fin.last (s + 1)).castSucc).val < (rows (Fin.last (s +
              1))).val := by
            rw [← hlast']; exact hrows' (show (Fin.last (s + 1)).castSucc < Fin.last (s + 2) by
              change s + 1 < s + 2; omega)
          have hle0 : (rows 0).val ≤ (rows' (Fin.last (s + 1)).castSucc).val := by
            rw [← h0']; exact hrows'.monotone (Fin.zero_le _)
          exact ih _ (by change (rows' (Fin.last (s + 1)).castSucc).val - (rows' 0).val < d
                         rw [h0']; omega) hj (hrows'.comp Fin.strictMono_castSucc) rfl
        have hBL_pos : 0 < c₂ * (B.submatrix Fin.succ id).det := by
          have hgt0 : (rows 0).val < (rows' (0 : Fin (s + 2)).succ).val := by
            rw [← h0']; exact hrows' (Fin.succ_pos 0)
          have hle_last : (rows' (0 : Fin (s + 2)).succ).val ≤ (rows (Fin.last (s + 1))).val := by
            rw [← hlast']; exact hrows'.monotone (Fin.le_last _)
          exact ih _ (by change (rows' (Fin.last (s + 2))).val - (rows' (0 : Fin (s +
              2)).succ).val < d
                         rw [hlast']; omega) hj (hrows'.comp Fin.strictMono_succ) rfl
        rw [hLHS2] at hid
        have hscaled : (c₁ * (B.submatrix (fun i : Fin (s + 1) ↦ i.castSucc.succ) Fin.succ).det) *
              (c₂ * (A.submatrix rows cols).det) =
            (c₂ * (B.submatrix Fin.castSucc id).det) *
                (c₁ * ((B.submatrix Fin.succ Fin.succ).submatrix q.castSucc.succAbove id).det) +
              (c₂ * (B.submatrix Fin.succ id).det) *
                (c₁ * ((B.submatrix Fin.castSucc Fin.succ).submatrix q.succ.succAbove id).det) := by
          have := congrArg (c₁ * c₂ * ·) hid; ring_nf at this ⊢; exact this
        exact pos_of_mul_pos_right
          (hscaled ▸ add_pos (mul_pos hTL_pos hBR_pos) (mul_pos hBL_pos hTR_pos)) hcore_pos.le
      · have hrows_eq : ∀ a : Fin (s + 2), (rows a).val = (rows 0).val + a.val := fun a ↦ by
          have h1 := strictMono_fin_step_le_order hrows (Nat.zero_le a.val) (by omega)
          have h2 := strictMono_fin_step_le_order hrows (show a.val ≤ s + 1 by omega) le_rfl
          change (rows 0).val + (a.val - 0) ≤ (rows a).val at h1
          change (rows a).val + (s + 1 - a.val) ≤ (rows (Fin.last (s + 1))).val at h2; omega
        have hi : (rows 0).val + (s + 2) ≤ m := by
          have := hrows_eq (Fin.last (s + 1)); have hlt := (rows (Fin.last (s + 1))).isLt
          simp only [Fin.val_last] at this; omega
        have hmat : A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩) =
            A.contiguousSubmatrix (s + 2) hi hj := by
          ext a b; simp only [submatrix_apply, contiguousSubmatrix_apply]
          congr 1; ext; exact hrows_eq a
        rw [hmat]; exact hcontig hi hj
  exact fun _ _ hj hrows ↦ haux _ hj hrows rfl

variable {m n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Karlin's contiguous-minor theorem (order-bounded form, 1968)**: over any linearly strictly
ordered commutative ring `R`, an `m × n` matrix is strictly sign-regular of order `k` with pattern
`ε` if and only if all of its contiguous `r × r` minors of order `1 ≤ r ≤ k` have strict sign
`ε r`. -/
theorem isStrictlySignRegularOfOrderWith_iff_hasSignedContiguousMinorsOfOrderWith (k : ℕ)
    (ε : ℕ → ℤˣ) (A : Matrix (Fin m) (Fin n) R) :
    A.IsStrictlySignRegularOfOrderWith k ε ↔ A.HasSignedContiguousMinorsOfOrderWith k ε := by
  constructor
  · intro hA r hr1 hrk i₀ j₀ hi hj; rw [contiguousSubmatrix_def]
    exact hA hr1 hrk (fun a b hab ↦ by change i₀ + a.val < i₀ + b.val; omega)
      (fun a b hab ↦ by change j₀ + a.val < j₀ + b.val; omega)
  · intro hcontig
    induction k with
    | zero => exact isStrictlySignRegularOfOrderWith_zero ε A
    | succ k ih =>
      have hprev : A.IsStrictlySignRegularOfOrderWith k ε := ih (hcontig.mono (Nat.le_succ k))
      intro r hr1 hrk rows cols hrows hcols
      rcases lt_or_eq_of_le hrk with hlt | rfl
      · exact hprev hr1 (Nat.lt_succ_iff.mp hlt) hrows hcols
      · match k with
        | 0 =>
          have hi : (rows 0).val + 1 ≤ m := by omega
          have hj : (cols 0).val + 1 ≤ n := by omega
          have hmat : A.submatrix rows cols = A.contiguousSubmatrix 1 hi hj := by
            ext a b; fin_cases a; fin_cases b; simp [contiguousSubmatrix_apply]
          rw [hmat]; exact hcontig le_rfl le_rfl hi hj
        | s + 1 =>
          have hstep1 := karlin_rows_step (c₁ := (ε (s + 1) : R)) (c₂ := (ε (s + 2) : R))
            (fun _ j₀ _ hr' ↦ hprev (Nat.succ_pos s) le_rfl hr'
              (fun a b hab ↦ by change j₀ + a.val < j₀ + b.val; omega))
            (fun _ _ hi hj ↦ hcontig (by omega) le_rfl hi hj)
          let B : Matrix (Fin n) (Fin (s + 2)) R := (A.submatrix rows id)ᵀ
          have hB_small : ∀ ⦃c' : Fin (s + 1) → Fin n⦄ ⦃i₀ : ℕ⦄ (hi : i₀ + (s + 1) ≤ s + 2),
              StrictMono c' →
              0 < (ε (s + 1) : R) *
                (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.val, by omega⟩)).det := by
            intro c' i₀ hi hc'; rw [← det_transpose]
            have hsub : (B.submatrix c' (fun b : Fin (s + 1) ↦ ⟨i₀ + b.val, by omega⟩))ᵀ =
                A.submatrix (fun b : Fin (s + 1) ↦ rows ⟨i₀ + b.val, by omega⟩) c' := by
              ext a b; simp [B]
            rw [hsub]
            exact hprev (Nat.succ_pos s) le_rfl (hrows.comp fun a b hab ↦ by
              change i₀ + a.val < i₀ + b.val; omega) hc'
          have hB_contig : ∀ ⦃j₀ i₀ : ℕ⦄ (hj : j₀ + (s + 2) ≤ n) (hi : i₀ + (s + 2) ≤ s + 2),
              0 < (ε (s + 2) : R) * (B.contiguousSubmatrix (s + 2) hj hi).det := by
            intro j₀ i₀ hj hi; have hi0 : i₀ = 0 := by omega
            subst hi0; rw [← det_transpose]
            have hsub : (B.contiguousSubmatrix (s + 2) hj hi)ᵀ =
                A.submatrix rows (fun b : Fin (s + 2) ↦ ⟨j₀ + b.val, by omega⟩) := by
              ext a b; simp [B, contiguousSubmatrix_apply]
            rw [hsub]; exact hstep1 hj hrows
          have hres := karlin_rows_step hB_small hB_contig (rows := cols) (j₀ := 0)
            (by omega) hcols
          rw [← det_transpose] at hres
          have hsub : (B.submatrix cols (fun b : Fin (s + 2) ↦ ⟨0 + b.val, by omega⟩))ᵀ =
              A.submatrix rows cols := by ext a b; simp [B]
          rwa [hsub] at hres

/-- **Karlin's contiguous-minor theorem (pattern-free order-bounded form)**: an `m × n` matrix is
strictly sign-regular of order `k` if and only if its contiguous minors of orders `1 ≤ r ≤ k` have
consistent strict signs. -/
theorem isStrictlySignRegularOfOrder_iff_hasSignedContiguousMinorsOfOrder (k : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsStrictlySignRegularOfOrder k ↔ A.HasSignedContiguousMinorsOfOrder k :=
  exists_congr fun ε ↦
    isStrictlySignRegularOfOrderWith_iff_hasSignedContiguousMinorsOfOrderWith k ε A

/-- **Karlin's contiguous-minor theorem (full form)**: an `m × n` matrix is strictly sign-regular
with pattern `ε` if and only if all of its nonempty contiguous minors have strict sign `ε r`. -/
theorem isStrictlySignRegularWith_iff_hasSignedContiguousMinorsWith (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsStrictlySignRegularWith ε ↔ A.HasSignedContiguousMinorsWith ε := by
  rw [isStrictlySignRegularWith_iff_ofOrder ε A le_rfl,
    isStrictlySignRegularOfOrderWith_iff_hasSignedContiguousMinorsOfOrderWith]
  exact ⟨fun h r hr1 i₀ j₀ hi hj ↦ h hr1 (by omega) hi hj,
    fun h r hr1 _ i₀ j₀ hi hj ↦ h hr1 hi hj⟩

/-- **Karlin's contiguous-minor theorem (pattern-free full form)**: an `m × n` matrix is strictly
sign-regular if and only if all of its nonempty contiguous minors have consistent strict signs. -/
theorem isStrictlySignRegular_iff_hasSignedContiguousMinors (A : Matrix (Fin m) (Fin n) R) :
    A.IsStrictlySignRegular ↔ A.HasSignedContiguousMinors :=
  exists_congr fun ε ↦ isStrictlySignRegularWith_iff_hasSignedContiguousMinorsWith ε A

end KarlinProof

/-! ### 3. Order-`k` Gantmacher–Krein density theorem -/

section OrderDensity

private lemma tendsto_matrix_of_entrywise_order {X m n R : Type*} [TopologicalSpace R]
    {F : Filter X} {f : X → Matrix m n R} {A : Matrix m n R}
    (h : ∀ i j, Filter.Tendsto (fun x ↦ f x i j) F (nhds (A i j))) :
    Filter.Tendsto f F (nhds A) :=
  (continuous_matrix fun i j ↦ continuous_apply_apply i j).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j)

private lemma det_submatrix_gaussKernel_mul_order {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t : ℝ) (rows : Fin r → Fin m) (cols : Fin r → Fin n) :
    ((gaussKernel m t * A * gaussKernel n t).submatrix rows cols).det =
      ∑ s : {s : Finset (Fin n) // s.card = r},
        ∑ u : {u : Finset (Fin m) // u.card = r},
          ((gaussKernel m t).submatrix rows (u.val.orderEmbOfFin u.property)).det *
            (A.submatrix (u.val.orderEmbOfFin u.property) (s.val.orderEmbOfFin s.property)).det *
            ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det := by
  rw [det_submatrix_mul_eq_sum_powersetCard (gaussKernel m t * A) (gaussKernel n t) rows cols]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [det_submatrix_mul_eq_sum_powersetCard (gaussKernel m t) A rows
      (s.val.orderEmbOfFin s.property),
    Finset.sum_mul]

private lemma strictMono_orderEmb_eq_order {m r : ℕ} {f : Fin r → Fin m} (hf : StrictMono f) :
    ⇑((Finset.univ.image f).orderEmbOfFin
      (by rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin])) =
      f := by
  have hcard : (Finset.univ.image f).card = r := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  refine ((Finset.univ.image f).orderEmbOfFin hcard).strictMono.eq_of_range_eq hf ?_
  ext x; simp [Finset.range_orderEmbOfFin]

/-- Two-sided Gaussian smoothing promotes an order-`k` sign-regular real matrix that admits a
nonzero `k × k` minor (when `1 ≤ k`) to an order-`k` strictly sign-regular matrix for every
`t > 0`. -/
theorem isStrictlySignRegularOfOrderWith_gaussKernel_mul {m n k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularOfOrderWith k ε)
    (hA_nz : 1 ≤ k → ∃ (rows : Fin k → Fin m) (cols : Fin k → Fin n),
      StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    (gaussKernel m t * A * gaussKernel n t).IsStrictlySignRegularOfOrderWith k ε := by
  have hGm := isTotallyPositive_gaussKernel m ht
  have hGn := isTotallyPositive_gaussKernel n ht
  intro r hr1 hrk rows cols hrows hcols
  rw [det_submatrix_gaussKernel_mul_order, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  have hnn : ∀ (s : {s : Finset (Fin n) // s.card = r})
      (u : {u : Finset (Fin m) // u.card = r}),
      0 ≤ (ε r : ℝ) * (((gaussKernel m t).submatrix rows (u.val.orderEmbOfFin u.property)).det *
        (A.submatrix (u.val.orderEmbOfFin u.property) (s.val.orderEmbOfFin s.property)).det *
        ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det) := fun s u ↦ by
    have hm := (hGm hrows (u.val.orderEmbOfFin u.property).strictMono).le
    have hn := (hGn (s.val.orderEmbOfFin s.property).strictMono hcols).le
    have ha := hA hr1 hrk (u.val.orderEmbOfFin u.property).strictMono
        (s.val.orderEmbOfFin s.property).strictMono
    have : (ε r : ℝ) * (((gaussKernel m t).submatrix rows (u.val.orderEmbOfFin u.property)).det *
          (A.submatrix (u.val.orderEmbOfFin u.property) (s.val.orderEmbOfFin s.property)).det *
          ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det) =
        ((gaussKernel m t).submatrix rows (u.val.orderEmbOfFin u.property)).det *
          ((ε r : ℝ) * (A.submatrix (u.val.orderEmbOfFin u.property)
              (s.val.orderEmbOfFin s.property)).det) *
          ((gaussKernel n t).submatrix (s.val.orderEmbOfFin s.property) cols).det := by ring
    rw [this]; exact mul_nonneg (mul_nonneg hm ha) hn
  obtain ⟨u₀, s₀, hu₀, hs₀, hdet₀⟩ := exists_nonzero_minor_of_le hrk (hA_nz (hr1.trans hrk))
  let u₀' : {u : Finset (Fin m) // u.card = r} :=
    ⟨Finset.univ.image u₀, by rw [Finset.card_image_of_injective _ hu₀.injective]; simp⟩
  let s₀' : {s : Finset (Fin n) // s.card = r} :=
    ⟨Finset.univ.image s₀, by rw [Finset.card_image_of_injective _ hs₀.injective]; simp⟩
  have hpos : 0 < (ε r : ℝ) *
      (((gaussKernel m t).submatrix rows (u₀'.val.orderEmbOfFin u₀'.property)).det *
        (A.submatrix (u₀'.val.orderEmbOfFin u₀'.property)
            (s₀'.val.orderEmbOfFin s₀'.property)).det *
        ((gaussKernel n t).submatrix (s₀'.val.orderEmbOfFin s₀'.property) cols).det) := by
    rw [strictMono_orderEmb_eq_order hu₀, strictMono_orderEmb_eq_order hs₀]
    have ha_pos : 0 < (ε r : ℝ) * (A.submatrix u₀ s₀).det :=
      lt_of_le_of_ne (hA hr1 hrk hu₀ hs₀)
        (mul_ne_zero (by exact_mod_cast (ε r).ne_zero) hdet₀).symm
    have : (ε r : ℝ) * (((gaussKernel m t).submatrix rows u₀).det *
          (A.submatrix u₀ s₀).det * ((gaussKernel n t).submatrix s₀ cols).det) =
        ((gaussKernel m t).submatrix rows u₀).det *
          ((ε r : ℝ) * (A.submatrix u₀ s₀).det) * ((gaussKernel n t).submatrix s₀ cols).det := by
      ring
    rw [this]; exact mul_pos (mul_pos (hGm hrows hu₀) ha_pos) (hGn hs₀ hcols)
  exact Finset.sum_pos' (fun s _ ↦ Finset.sum_nonneg fun u _ ↦ hnn s u)
    ⟨s₀', Finset.mem_univ _, Finset.sum_pos' (fun u _ ↦ hnn s₀' u) ⟨u₀', Finset.mem_univ _, hpos⟩⟩

/-- **Order-`k` Gantmacher–Krein density theorem**: every real matrix that is sign-regular of
order `k` with pattern `ε` can be approximated arbitrarily closely entrywise by a matrix that is
strictly sign-regular of order `k` with the same pattern `ε`. -/
theorem exists_isStrictlySignRegularOfOrderWith_abs_sub_lt {m n k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularOfOrderWith k ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.IsStrictlySignRegularOfOrderWith k ε ∧ ∀ i j, |B i j - A i j| < δ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨A, isStrictlySignRegularOfOrderWith_zero ε A, fun i j ↦ by simpa using hδ⟩
  · by_cases hnz : ∃ (rows : Fin k → Fin m) (cols : Fin k → Fin n),
        StrictMono rows ∧ StrictMono cols ∧ (A.submatrix rows cols).det ≠ 0
    · let f : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t ↦ gaussKernel m t * A * gaussKernel n t
      have hf_tend : Filter.Tendsto f Filter.atTop (nhds A) := by
        have hcont : Continuous fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
            p.1 * A * p.2 :=
          (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
        have hlim := (hcont.tendsto (1, 1)).comp
          ((tendsto_gaussKernel_atTop m).prodMk_nhds (tendsto_gaussKernel_atTop n))
        have hlim' : Filter.Tendsto f Filter.atTop
            (nhds ((1 : Matrix (Fin m) (Fin m) ℝ) * A * (1 : Matrix (Fin n) (Fin n) ℝ))) := hlim
        simpa using hlim'
      have hev_dist : ∀ p : Fin m × Fin n, ∀ᶠ t in Filter.atTop,
          |f t p.1 p.2 - A p.1 p.2| < δ := by
        intro ⟨i, j⟩
        have hcont : Continuous fun X : Matrix (Fin m) (Fin n) ℝ ↦ |X i j - A i j| :=
          ((continuous_apply_apply i j).sub continuous_const).abs
        exact (hcont.continuousAt.tendsto.comp hf_tend).eventually
          (eventually_lt_nhds (by simpa using hδ))
      have hev_all : ∀ᶠ t : ℝ in Filter.atTop,
          0 < t ∧ ∀ p : Fin m × Fin n, |f t p.1 p.2 - A p.1 p.2| < δ :=
        (Filter.eventually_gt_atTop 0).and (Filter.eventually_all.mpr hev_dist)
      obtain ⟨t, ht, hdist⟩ := hev_all.exists
      exact ⟨f t, isStrictlySignRegularOfOrderWith_gaussKernel_mul hA (fun _ ↦ hnz) ht,
        fun i j ↦ hdist (i, j)⟩
    · have hA_full : A.IsSignRegularWith ε := by
        intro r hr1 rows cols hrows hcols
        by_cases hrk : r ≤ k
        · exact hA hr1 hrk hrows hcols
        · have hzero : (A.submatrix rows cols).det = 0 := by
            by_contra hne
            exact hnz (exists_nonzero_minor_of_le (Nat.le_of_not_ge hrk)
              ⟨rows, cols, hrows, hcols, hne⟩)
          rw [hzero, mul_zero]
      obtain ⟨B, hB, hdist⟩ := exists_isStrictlySignRegularWith_abs_sub_lt hA_full hδ
      exact ⟨B, hB.ofOrder k, hdist⟩

/-- **Order-`k` Gantmacher–Krein density theorem (sequential form)**: every real order-`k`
sign-regular matrix with pattern `ε` is the limit of a sequence of order-`k` strictly sign-regular
matrices with the same pattern `ε`. -/
theorem exists_tendsto_isStrictlySignRegularOfOrderWith {m n k : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularOfOrderWith k ε) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ j, (B j).IsStrictlySignRegularOfOrderWith k ε) ∧
      Filter.Tendsto B Filter.atTop (nhds A) := by
  choose B hB_ssr hB_dist using fun j : ℕ ↦
    exists_isStrictlySignRegularOfOrderWith_abs_sub_lt hA (δ := 1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨B, hB_ssr, tendsto_matrix_of_entrywise_order fun a b ↦ Metric.tendsto_nhds.mpr ?_⟩
  intro δ hδ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
  exact (hB_dist j a b).trans (hle.trans_lt hN)

/-- The set of real `m × n` matrices sign-regular of order `k` with pattern `ε` is closed. -/
theorem isClosed_isSignRegularOfOrderWith (m n k : ℕ) (ε : ℕ → ℤˣ) :
    IsClosed {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith k ε} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith k ε} =
      ⋂ (r : {r : ℕ // 1 ≤ r ∧ r ≤ k}) (rows : {rows : Fin r.val → Fin m // StrictMono rows})
        (cols : {cols : Fin r.val → Fin n // StrictMono cols}),
        (fun A : Matrix (Fin m) (Fin n) ℝ ↦ (ε r.val : ℝ) * (A.submatrix rows.val cols.val).det) ⁻¹'
          Set.Ici 0 := by
    ext A
    simp only [Set.mem_ofPred_eq, isSignRegularOfOrderWith_def, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Ici, Subtype.forall]
    exact ⟨fun h r hr rows hrows cols hcols ↦ h hr.1 hr.2 hrows hcols,
      fun h r hr1 hrk rows cols hrows hcols ↦ h r ⟨hr1, hrk⟩ rows hrows cols hcols⟩
  rw [heq]
  refine isClosed_iInter fun r ↦ isClosed_iInter fun rows ↦ isClosed_iInter fun cols ↦
    isClosed_Ici.preimage ?_
  exact continuous_const.mul (Continuous.matrix_det
      (continuous_id.matrix_submatrix rows.val cols.val))

/-- The closure of the set of real order-`k` strictly sign-regular matrices with pattern `ε` equals
the set of real order-`k` sign-regular matrices with pattern `ε`. -/
theorem closure_isStrictlySignRegularOfOrderWith (m n k : ℕ) (ε : ℕ → ℤˣ) :
    closure {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrderWith k ε} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith k ε} := by
  refine Set.Subset.antisymm ((isClosed_isSignRegularOfOrderWith m n k ε).closure_subset_iff.mpr
    fun _ hA ↦ hA.isSignRegularOfOrderWith) fun A hA ↦ ?_
  obtain ⟨B, hB_ssr, hB_tend⟩ := exists_tendsto_isStrictlySignRegularOfOrderWith hA
  exact mem_closure_of_tendsto hB_tend (Filter.Eventually.of_forall hB_ssr)

/-- **Order-`k` Gantmacher–Krein density theorem (topological form)**: real order-`k` strictly
sign-regular matrices with pattern `ε` form a dense subset of all real order-`k` sign-regular
matrices with pattern `ε`. -/
theorem dense_isStrictlySignRegularOfOrderWith (m n k : ℕ) (ε : ℕ → ℤˣ) :
    Dense {B : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith k ε} |
      B.val.IsStrictlySignRegularOfOrderWith k ε} := by
  rw [dense_iff_closure_eq]; ext ⟨A, hA⟩
  simp only [Set.mem_univ, iff_true]
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have himg : Subtype.val ''
      {B : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith k ε} |
        B.val.IsStrictlySignRegularOfOrderWith k ε} =
      {B : Matrix (Fin m) (Fin n) ℝ | B.IsStrictlySignRegularOfOrderWith k ε} := by
    ext B
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.isSignRegularOfOrderWith, h⟩⟩
  rw [himg, closure_isStrictlySignRegularOfOrderWith]; exact hA

/-- Pattern-free entrywise approximation corollary of the order-`k` Gantmacher–Krein density
theorem. -/
theorem exists_isStrictlySignRegularOfOrder_abs_sub_lt {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSignRegularOfOrder k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.IsStrictlySignRegularOfOrder k ∧ ∀ i j, |B i j - A i j| < δ := by
  obtain ⟨ε, hε⟩ := hA
  obtain ⟨B, hB, hdist⟩ := exists_isStrictlySignRegularOfOrderWith_abs_sub_lt hε hδ
  exact ⟨B, hB.isStrictlySignRegularOfOrder, hdist⟩

/-- Pattern-free sequential approximation corollary of the order-`k` Gantmacher–Krein density
theorem. -/
theorem exists_tendsto_isStrictlySignRegularOfOrder {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsSignRegularOfOrder k) :
    ∃ B : ℕ → Matrix (Fin m) (Fin n) ℝ,
      (∀ j, (B j).IsStrictlySignRegularOfOrder k) ∧ Filter.Tendsto B Filter.atTop (nhds A) := by
  obtain ⟨ε, hε⟩ := hA
  obtain ⟨B, hB, htend⟩ := exists_tendsto_isStrictlySignRegularOfOrderWith hε
  exact ⟨B, fun j ↦ (hB j).isStrictlySignRegularOfOrder, htend⟩

end OrderDensity

/-! ### 4. Existence of `SSR(ε)`, singular `SSR_{n - 1}` construction, and adjugate signs -/

section SingularAndAdjugate

/-- For any dimensions `m, n : ℕ` and any sign pattern `ε : ℕ → ℤˣ`, there exists a real `m × n`
strictly sign-regular matrix with sign pattern `ε`. -/
theorem exists_isStrictlySignRegularWith (m n : ℕ) (ε : ℕ → ℤˣ) :
    ∃ A : Matrix (Fin m) (Fin n) ℝ, A.IsStrictlySignRegularWith ε := by
  have hzero : (0 : Matrix (Fin m) (Fin n) ℝ).IsSignRegularWith ε := by
    intro r hr rows cols _ _
    have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hsub : (0 : Matrix (Fin m) (Fin n) ℝ).submatrix rows cols = 0 := rfl
    rw [hsub, det_zero, mul_zero]
  obtain ⟨A, hA, _⟩ := exists_isStrictlySignRegularWith_abs_sub_lt hzero zero_lt_one
  exact ⟨A, hA⟩

/-- Given a square `m × m` strictly sign-regular matrix `B` with pattern `ε` and `σ > 0`, the
Gaussian-smoothed zero-padded `(m + 1) × (m + 1)` matrix
`gaussKernel (m + 1) σ * B.padZero 1 1 * gaussKernel (m + 1) σ` is strictly sign-regular of order
`m` with pattern `ε`, singular (`det = 0`), and has rank `m`. -/
theorem isStrictlySignRegularOfOrderWith_gaussKernel_padZero {m : ℕ} {ε : ℕ → ℤˣ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsStrictlySignRegularWith ε) {σ : ℝ} (hσ : 0 < σ) :
    (gaussKernel (m + 1) σ * B.padZero 1 1 * gaussKernel (m + 1) σ).IsStrictlySignRegularOfOrderWith
      m ε ∧
    (gaussKernel (m + 1) σ * B.padZero 1 1 * gaussKernel (m + 1) σ).det = 0 ∧
    (gaussKernel (m + 1) σ * B.padZero 1 1 * gaussKernel (m + 1) σ).rank = m := by
  have hpad_sr : (B.padZero 1 1).IsSignRegularOfOrderWith m ε :=
    ((isSignRegularWith_padZero_iff ε 1 1 B).mpr hB.isSignRegularWith).ofOrder m
  have hpad_nz : 1 ≤ m → ∃ (rows : Fin m → Fin (m + 1)) (cols : Fin m → Fin (m + 1)),
      StrictMono rows ∧ StrictMono cols ∧ ((B.padZero 1 1).submatrix rows cols).det ≠ 0 := by
    intro hm
    refine ⟨Fin.castAdd 1, Fin.castAdd 1, Fin.strictMono_castAdd 1, Fin.strictMono_castAdd 1, ?_⟩
    rw [padZero_submatrix_castAdd]; exact hB.det_ne_zero hm
  have hpad_det : (B.padZero 1 1).det = 0 :=
    det_eq_zero_of_row_eq_zero (Fin.last m) fun _ ↦ by simp [padZero_apply]
  have hG_det : (gaussKernel (m + 1) σ).det ≠ 0 :=
    ((isTotallyPositive_gaussKernel (m + 1) hσ).det_pos).ne'
  refine ⟨isStrictlySignRegularOfOrderWith_gaussKernel_mul hpad_sr hpad_nz hσ,
    by rw [det_mul, det_mul, hpad_det, mul_zero, zero_mul], ?_⟩
  rw [rank_mul_eq_left_of_det_ne_zero _ _ hG_det, rank_mul_eq_right_of_det_ne_zero _ _ hG_det]
  refine le_antisymm ?_ ?_
  · let s : Finset (Fin (m + 1)) := Finset.univ.image (Fin.castAdd 1)
    have hsupp : Function.support (B.padZero 1 1).row ⊆ s := by
      intro i hi
      have hlt : i.val < m := by
        by_contra hge; apply hi; ext j
        simp only [row_apply, Pi.zero_apply, padZero_apply, dite_eq_right_iff]
        intro h; exact absurd h hge
      exact Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hcard : s.card = m := by
      rw [Finset.card_image_of_injective _ (Fin.strictMono_castAdd 1).injective,
        Finset.card_univ, Fintype.card_fin]
    exact (rank_le_card_of_support_subset (B.padZero 1 1) s hsupp).trans_eq hcard
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Nat.zero_le _
    · have hBrank : B.rank = m := by
        simpa [Fintype.card_fin] using rank_of_det_ne_zero (hB.det_ne_zero hm)
      calc m = B.rank := hBrank.symm
        _ = ((B.padZero 1 1).submatrix (Fin.castAdd 1) (Fin.castAdd 1)).rank := by
            rw [padZero_submatrix_castAdd]
        _ ≤ (B.padZero 1 1).rank := rank_submatrix_le _ _ _

/-- For every `n ≥ 1` and every sign pattern `ε : ℕ → ℤˣ`, there exists a singular `n × n` real
matrix of rank `n - 1` that is strictly sign-regular of order `n - 1` with sign pattern `ε`. -/
theorem exists_isStrictlySignRegularOfOrderWith_pred_det_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (ε : ℕ → ℤˣ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A.IsStrictlySignRegularOfOrderWith (n - 1) ε ∧ A.det = 0 ∧ A.rank = n - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨B, hB⟩ := exists_isStrictlySignRegularWith m m ε
  exact ⟨gaussKernel (m + 1) 1 * B.padZero 1 1 * gaussKernel (m + 1) 1,
    by simpa using isStrictlySignRegularOfOrderWith_gaussKernel_padZero hB zero_lt_one⟩

section AdjugateSigns

private lemma adjugate_checkerboard_eq {R : Type*} [CommRing R] {s : ℕ} (ε : ℕ → ℤˣ)
    (A : Matrix (Fin (s + 1)) (Fin (s + 1)) R) (i j : Fin (s + 1)) :
    (-1 : R) ^ (i.val + j.val) * (ε s : R) * A.adjugate i j =
      (ε s : R) * (A.submatrix j.succAbove i.succAbove).det := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  have hsq : (-1 : R) ^ (i.val + j.val) * (-1 : R) ^ (j.val + i.val) = 1 := by
    rw [Nat.add_comm j.val i.val, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ (i.val + j.val) * (ε s : R) *
        ((-1 : R) ^ (j.val + i.val) * (A.submatrix j.succAbove i.succAbove).det)
        = ((-1 : R) ^ (i.val + j.val) * (-1 : R) ^ (j.val + i.val)) *
            ((ε s : R) * (A.submatrix j.succAbove i.succAbove).det) := by ring
    _ = (ε s : R) * (A.submatrix j.succAbove i.succAbove).det := by rw [hsq, one_mul]

variable {R : Type*} [CommRing R] [PartialOrder R]

/-- **Adjugate checkerboard sign lemma (strict form)**: for `r ≥ 2`, if
`A : Matrix (Fin r) (Fin r) R` is strictly sign-regular of order `r - 1` with pattern `ε`, then
every entry of `A.adjugate` has strict checkerboard sign `(-1)^(i + j) * ε (r - 1)`. -/
theorem IsStrictlySignRegularOfOrderWith.adjugate_sign {r : ℕ} (hr : 2 ≤ r) {ε : ℕ → ℤˣ}
    {A : Matrix (Fin r) (Fin r) R} (hA : A.IsStrictlySignRegularOfOrderWith (r - 1) ε)
    (i j : Fin r) :
    0 < (-1 : R) ^ (i.val + j.val) * (ε (r - 1) : R) * A.adjugate i j := by
  rcases r with _ | s
  · omega
  · rw [Nat.add_sub_cancel, adjugate_checkerboard_eq]
    exact hA (by omega) le_rfl j.strictMono_succAbove i.strictMono_succAbove

/-- **Adjugate checkerboard sign lemma (non-strict form)**: for `r ≥ 2`, if
`A : Matrix (Fin r) (Fin r) R` is sign-regular of order `r - 1` with pattern `ε`, then every entry
of `A.adjugate` satisfies `0 ≤ (-1)^(i + j) * ε (r - 1) * A.adjugate i j`. -/
theorem IsSignRegularOfOrderWith.adjugate_sign {r : ℕ} (hr : 2 ≤ r) {ε : ℕ → ℤˣ}
    {A : Matrix (Fin r) (Fin r) R} (hA : A.IsSignRegularOfOrderWith (r - 1) ε)
    (i j : Fin r) :
    0 ≤ (-1 : R) ^ (i.val + j.val) * (ε (r - 1) : R) * A.adjugate i j := by
  rcases r with _ | s
  · omega
  · rw [Nat.add_sub_cancel, adjugate_checkerboard_eq]
    exact hA (by omega) le_rfl j.strictMono_succAbove i.strictMono_succAbove

/-- Every entry of the adjugate of an `r × r` (`r ≥ 2`) order-`(r - 1)` strictly sign-regular
matrix is nonzero. -/
theorem IsStrictlySignRegularOfOrderWith.adjugate_ne_zero {r : ℕ} (hr : 2 ≤ r) {ε : ℕ → ℤˣ}
    {A : Matrix (Fin r) (Fin r) R} (hA : A.IsStrictlySignRegularOfOrderWith (r - 1) ε)
    (i j : Fin r) : A.adjugate i j ≠ 0 := by
  intro h0; have hpos := hA.adjugate_sign hr i j; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

end AdjugateSigns

end SingularAndAdjugate

/-! ### 5. Nontrivial `Fin 3` witnesses -/

section OrderWitnesses

private lemma strictMono_finThree_pair_order (f : Fin 2 → Fin 3) (hf : StrictMono f) :
    (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 2) := by
  have hlt : (f 0).val < (f 1).val := hf (by decide)
  have h0 : (f 0).val < 3 := (f 0).isLt
  have h1 : (f 1).val < 3 := (f 1).isLt
  omega

/-- Concrete `Fin 3` witness: a real `3 × 3` matrix that is strictly sign-regular of order `2` with
alternating sign pattern `(1, -1)` (`(-1) ^ (k - 1)`), yet has `det = 0` and is therefore not
strictly sign-regular. -/
theorem exists_isStrictlySignRegularOfOrderWith_two_det_zero_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsStrictlySignRegularOfOrderWith 2 (fun k ↦ (-1) ^ (k - 1)) ∧
      A.det = 0 ∧ ¬ A.IsStrictlySignRegular := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
    | 1, 0 => 2 | 1, 1 => 2 | 1, 2 => 2
    | 2, 0 => 3 | 2, 1 => 2 | _, _ => 1
  have hdet : A.det = 0 := by rw [det_fin_three]; norm_num [A]
  have hSSR2 : A.IsStrictlySignRegularOfOrderWith 2 (fun k ↦ (-1) ^ (k - 1)) := by
    rw [isStrictlySignRegularOfOrderWith_iff_hasSignedContiguousMinorsOfOrderWith]
    intro r hr1 hr2 i₀ j₀ hi hj
    interval_cases r
    · rw [contiguousSubmatrix_def, det_fin_one]
      have : i₀ < 3 := by omega
      have : j₀ < 3 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
    · rw [contiguousSubmatrix_def, det_fin_two]
      have : i₀ < 2 := by omega
      have : j₀ < 2 := by omega
      interval_cases i₀ <;> interval_cases j₀ <;> norm_num [A]
  refine ⟨A, hSSR2, hdet, fun hSSR ↦ hSSR.det_ne_zero (by decide) hdet⟩

/-- Concrete `Fin 3` witness: a real `3 × 3` matrix that is sign-regular of order `2` with pattern
`1` (`TN_2`), yet has strictly negative determinant and is therefore not sign-regular with pattern
`1`. -/
theorem exists_isSignRegularOfOrderWith_two_one_det_neg_finThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSignRegularOfOrderWith 2 1 ∧ A.det < 0 ∧ ¬ A.IsSignRegularWith 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 0 else 1
  have hdet : A.det = -1 := by rw [det_fin_three]; norm_num [A]
  have hSR2 : A.IsSignRegularOfOrderWith 2 1 := by
    intro r hr1 hr2 rows cols hrows hcols
    interval_cases r
    · rw [det_fin_one]
      simp only [A, submatrix_apply, of_apply, Pi.one_apply, Units.val_one, Int.cast_one, one_mul]
      split_ifs <;> norm_num
    · rw [det_fin_two]
      rcases strictMono_finThree_pair_order rows hrows with ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ <;>
        rcases strictMono_finThree_pair_order cols hcols with ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ <;>
        norm_num [A, r0, r1, c0, c1]
  refine ⟨A, hSR2, by linarith, fun hSR ↦ ?_⟩
  have hnn := hSR.det_sign (by decide)
  rw [hdet] at hnn; norm_num at hnn

end OrderWitnesses

end Matrix
