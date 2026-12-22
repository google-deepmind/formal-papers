module

public import PaperLib.Analysis.SignRegularity.Order

/-!
# Order-Bounded Sign Regularity: Low-Order Characterizations, Symmetries, and Pattern-Free Closures

Complementary API on top of `PaperLib.Analysis.SignRegularity.Order` for order-bounded
sign-regular (`Matrix.IsSignRegularOfOrderWith`, `Matrix.IsSignRegularOfOrder`) and strictly
sign-regular (`Matrix.IsStrictlySignRegularOfOrderWith`, `Matrix.IsStrictlySignRegularOfOrder`)
matrices over ordered commutative rings:

* Stabilization past `min m n` (`isSignRegularOfOrder*_min_iff`, `*_of_min_le`), entrywise/2x2
  minor sign extractors, order-`1` characterizations, and square top-order equivalence (including
  the `2 × 2` identity `SR = SR₁`).
* Symmetries and zero-padding invariance: negation, two-sided positive diagonal scaling, order
  reversal and exchange-matrix actions, and trailing zero-padding.
* Pattern-free topological closedness, closure, and density identities (`SR_r = closure SSR_r`,
  `SR = closure SSR`) via finite unions over sign patterns, together with explicit `Fin 3 × Fin 4`
  and `Fin 4 × Fin 4` separation witnesses for `SR ⊂ SR₂`.

## Main declarations

* Stabilization & extractors: `Matrix.isSignRegularOfOrderWith_iff_isSignRegularWith_of_min_le`,
  `Matrix.isSignRegularOfOrder_iff_isSignRegular_of_min_le`,
  `Matrix.isStrictlySignRegularOfOrderWith_iff_isStrictlySignRegularWith_of_min_le`,
  `Matrix.isStrictlySignRegularOfOrder_iff_isStrictlySignRegular_of_min_le`,
  `Matrix.isSignRegularOfOrderWith_min_iff`, `Matrix.isSignRegularOfOrder_min_iff`,
  `Matrix.isStrictlySignRegularOfOrderWith_min_iff`,
  `Matrix.isStrictlySignRegularOfOrder_min_iff`, `Matrix.IsSignRegularOfOrderWith.entry_nonneg`,
  `Matrix.IsSignRegularOfOrderWith.entry_nonpos`,
  `Matrix.IsStrictlySignRegularOfOrderWith.entry_pos`,
  `Matrix.IsStrictlySignRegularOfOrderWith.entry_neg`,
  `Matrix.IsStrictlySignRegularOfOrder.entry_ne_zero`,
  `Matrix.IsSignRegularOfOrderWith.pairMinor_sign`,
  `Matrix.IsStrictlySignRegularOfOrderWith.pairMinor_sign`,
  `Matrix.isSignRegularOfOrderWith_one_iff`, `Matrix.isStrictlySignRegularOfOrderWith_one_iff`,
  `Matrix.isSignRegularOfOrder_one_iff`, `Matrix.isStrictlySignRegularOfOrder_one_iff`,
  `Matrix.isSignRegularOfOrder_one_iff_nonneg_or_nonpos`,
  `Matrix.isStrictlySignRegularOfOrder_one_iff_pos_or_neg`,
  `Matrix.isSignRegular_iff_isSignRegularOfOrder_pred`,
  `Matrix.isSignRegular_finTwo_iff_isSignRegularOfOrder_one`.
* Symmetries & zero-padding: `.neg`, `is*OfOrder*_neg_iff`,
  `is*OfOrder*_diagonal_mul_mul_diagonal_iff`, `is*OfOrder*_submatrix_id_rev_iff`,
  `is*OfOrder*_submatrix_rev_id_iff`, `is*OfOrder*_mul_exchangeMatrix_iff`,
  `is*OfOrder*_exchangeMatrix_mul_iff`, `is*OfOrder*_rev_iff`,
  `Matrix.isSignRegularOfOrderWith_padZero_iff`, `Matrix.isSignRegularOfOrder_padZero_iff`.
* Pattern-free closures & witnesses: `Matrix.isClosed_isSignRegularOfOrder`,
  `Matrix.isClosed_isSignRegular`, `Matrix.closure_isStrictlySignRegularOfOrder`,
  `Matrix.closure_isStrictlySignRegular`, `Matrix.dense_isStrictlySignRegularOfOrder`,
  `Matrix.dense_isStrictlySignRegular`,
  `Matrix.exists_isSignRegularOfOrder_two_not_isSignRegular_finThree_finFour`,
  `Matrix.exists_isSignRegularOfOrder_two_not_isSignRegular_finFour`.

## References

* Projesh Nath Choudhury, Shivangi Yadav, *Sign regularity preserving linear operators*,
  arXiv:2408.02428 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Stabilization, extractors, and low-order characterizations -/

section Predicates

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

private lemma card_le_min_of_strictMono_fin {m n k : ℕ} {rows : Fin k → Fin m}
    {cols : Fin k → Fin n} (hr : StrictMono rows) (hc : StrictMono cols) : k ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hr.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hc.injective)

/-- On `Fin m × Fin n` matrices, `IsSignRegularOfOrderWith r ε` agrees with `IsSignRegularWith ε`
whenever `min m n ≤ r`. -/
theorem isSignRegularOfOrderWith_iff_isSignRegularWith_of_min_le {m n r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) R} (hr : min m n ≤ r) :
    A.IsSignRegularOfOrderWith r ε ↔ A.IsSignRegularWith ε :=
  ⟨fun h _ hk1 _ _ hr' hc' ↦ h hk1 ((card_le_min_of_strictMono_fin hr' hc').trans hr) hr' hc',
   fun h ↦ h.ofOrder r⟩

/-- On `Fin m × Fin n` matrices, `IsSignRegularOfOrder r` agrees with `IsSignRegular` whenever
`min m n ≤ r`. -/
theorem isSignRegularOfOrder_iff_isSignRegular_of_min_le {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : min m n ≤ r) :
    A.IsSignRegularOfOrder r ↔ A.IsSignRegular :=
  exists_congr fun _ ↦ isSignRegularOfOrderWith_iff_isSignRegularWith_of_min_le hr

/-- On `Fin m × Fin n` matrices, `IsStrictlySignRegularOfOrderWith r ε` agrees with
`IsStrictlySignRegularWith ε` whenever `min m n ≤ r`. -/
theorem isStrictlySignRegularOfOrderWith_iff_isStrictlySignRegularWith_of_min_le {m n r : ℕ}
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) R} (hr : min m n ≤ r) :
    A.IsStrictlySignRegularOfOrderWith r ε ↔ A.IsStrictlySignRegularWith ε :=
  ⟨fun h _ hk1 _ _ hr' hc' ↦ h hk1 ((card_le_min_of_strictMono_fin hr' hc').trans hr) hr' hc',
   fun h ↦ h.ofOrder r⟩

/-- On `Fin m × Fin n` matrices, `IsStrictlySignRegularOfOrder r` agrees with
`IsStrictlySignRegular` whenever `min m n ≤ r`. -/
theorem isStrictlySignRegularOfOrder_iff_isStrictlySignRegular_of_min_le {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) R} (hr : min m n ≤ r) :
    A.IsStrictlySignRegularOfOrder r ↔ A.IsStrictlySignRegular :=
  exists_congr fun _ ↦ isStrictlySignRegularOfOrderWith_iff_isStrictlySignRegularWith_of_min_le hr

@[simp] theorem isSignRegularOfOrderWith_min_iff {m n : ℕ} (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsSignRegularOfOrderWith (min m n) ε ↔ A.IsSignRegularWith ε :=
  isSignRegularOfOrderWith_iff_isSignRegularWith_of_min_le le_rfl

@[simp] theorem isSignRegularOfOrder_min_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    A.IsSignRegularOfOrder (min m n) ↔ A.IsSignRegular :=
  isSignRegularOfOrder_iff_isSignRegular_of_min_le le_rfl

@[simp] theorem isStrictlySignRegularOfOrderWith_min_iff {m n : ℕ} (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsStrictlySignRegularOfOrderWith (min m n) ε ↔ A.IsStrictlySignRegularWith ε :=
  isStrictlySignRegularOfOrderWith_iff_isStrictlySignRegularWith_of_min_le le_rfl

@[simp] theorem isStrictlySignRegularOfOrder_min_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    A.IsStrictlySignRegularOfOrder (min m n) ↔ A.IsStrictlySignRegular :=
  isStrictlySignRegularOfOrder_iff_isStrictlySignRegular_of_min_le le_rfl

private lemma strictMono_finTwo_of_lt {α : Type*} [PartialOrder α] {a b : α} (hab : a < b) :
    StrictMono (fun u : Fin 2 ↦ if u = 0 then a else b) := fun u v huv ↦ by
  fin_cases u <;> fin_cases v <;> simp_all

theorem IsSignRegularOfOrderWith.entry_nonneg {r : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith r ε) (hr : 1 ≤ r) (hε : ε 1 = 1) (i : ι) (j : κ) :
    0 ≤ A i j := by
  simpa [hε] using hA.entry_sign hr i j

theorem IsSignRegularOfOrderWith.entry_nonpos [IsOrderedAddMonoid R] {r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι κ R} (hA : A.IsSignRegularOfOrderWith r ε) (hr : 1 ≤ r) (hε : ε 1 = -1)
    (i : ι) (j : κ) : A i j ≤ 0 := by
  have h := hA.entry_sign hr i j
  rw [hε] at h
  simpa using h

theorem IsStrictlySignRegularOfOrderWith.entry_pos {r : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) (hr : 1 ≤ r) (hε : ε 1 = 1) (i : ι) (j : κ) :
    0 < A i j := by
  simpa [hε] using hA.entry_sign hr i j

theorem IsStrictlySignRegularOfOrderWith.entry_neg [IsOrderedAddMonoid R] {r : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix ι κ R} (hA : A.IsStrictlySignRegularOfOrderWith r ε) (hr : 1 ≤ r) (hε : ε 1 = -1)
    (i : ι) (j : κ) : A i j < 0 := by
  have h := hA.entry_sign hr i j
  rw [hε] at h
  simpa using h

theorem IsStrictlySignRegularOfOrder.entry_ne_zero {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrder r) (hr : 1 ≤ r) (i : ι) (j : κ) : A i j ≠ 0 :=
  let ⟨_, hε⟩ := hA; hε.entry_ne_zero hr i j

/-- Two-by-two minor sign bound for an order-`r` sign-regular matrix (`2 ≤ r`). -/
theorem IsSignRegularOfOrderWith.pairMinor_sign {r : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith r ε) (hr : 2 ≤ r) {i₁ i₂ : ι} {j₁ j₂ : κ}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    0 ≤ (ε 2 : R) * (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁) := by
  have h2 := hA (r := 2) (by decide) hr (strictMono_finTwo_of_lt hi) (strictMono_finTwo_of_lt hj)
  rwa [det_fin_two] at h2

/-- Two-by-two minor strict sign bound for an order-`r` strictly sign-regular matrix (`2 ≤ r`). -/
theorem IsStrictlySignRegularOfOrderWith.pairMinor_sign {r : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) (hr : 2 ≤ r) {i₁ i₂ : ι} {j₁ j₂ : κ}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    0 < (ε 2 : R) * (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁) := by
  have h2 := hA (r := 2) (by decide) hr (strictMono_finTwo_of_lt hi) (strictMono_finTwo_of_lt hj)
  rwa [det_fin_two] at h2

/-- Order-`1` sign regularity with pattern `ε` reduces to the uniform entry bound
`0 ≤ (ε 1 : R) * A i j`. -/
theorem isSignRegularOfOrderWith_one_iff (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    A.IsSignRegularOfOrderWith 1 ε ↔ ∀ i j, 0 ≤ (ε 1 : R) * A i j := by
  refine ⟨fun h i j ↦ h.entry_sign le_rfl i j, fun h k hk1 hkr rows cols _ _ ↦ ?_⟩
  obtain rfl : k = 1 := le_antisymm hkr hk1
  simpa [det_fin_one] using h (rows 0) (cols 0)

/-- Order-`1` strict sign regularity with pattern `ε` reduces to the uniform strict entry bound
`0 < (ε 1 : R) * A i j`. -/
theorem isStrictlySignRegularOfOrderWith_one_iff (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    A.IsStrictlySignRegularOfOrderWith 1 ε ↔ ∀ i j, 0 < (ε 1 : R) * A i j := by
  refine ⟨fun h i j ↦ h.entry_sign le_rfl i j, fun h k hk1 hkr rows cols _ _ ↦ ?_⟩
  obtain rfl : k = 1 := le_antisymm hkr hk1
  simpa [det_fin_one] using h (rows 0) (cols 0)

/-- `A` is sign-regular of order `1` iff there exists a unit sign `ε₁ : ℤˣ` with
`0 ≤ (ε₁ : R) * A i j` for all `i, j`. -/
theorem isSignRegularOfOrder_one_iff (A : Matrix ι κ R) :
    A.IsSignRegularOfOrder 1 ↔ ∃ ε₁ : ℤˣ, ∀ i j, 0 ≤ (ε₁ : R) * A i j :=
  ⟨fun ⟨ε, hε⟩ ↦ ⟨ε 1, (isSignRegularOfOrderWith_one_iff ε A).mp hε⟩,
   fun ⟨ε₁, h⟩ ↦ ⟨fun _ ↦ ε₁, (isSignRegularOfOrderWith_one_iff _ A).mpr h⟩⟩

/-- `A` is strictly sign-regular of order `1` iff there exists a unit sign `ε₁ : ℤˣ` with
`0 < (ε₁ : R) * A i j` for all `i, j`. -/
theorem isStrictlySignRegularOfOrder_one_iff (A : Matrix ι κ R) :
    A.IsStrictlySignRegularOfOrder 1 ↔ ∃ ε₁ : ℤˣ, ∀ i j, 0 < (ε₁ : R) * A i j :=
  ⟨fun ⟨ε, hε⟩ ↦ ⟨ε 1, (isStrictlySignRegularOfOrderWith_one_iff ε A).mp hε⟩,
   fun ⟨ε₁, h⟩ ↦ ⟨fun _ ↦ ε₁, (isStrictlySignRegularOfOrderWith_one_iff _ A).mpr h⟩⟩

/-- Over an ordered additive group, `IsSignRegularOfOrder 1` holds iff all entries are nonnegative
or all entries are nonpositive. -/
theorem isSignRegularOfOrder_one_iff_nonneg_or_nonpos [IsOrderedAddMonoid R] (A : Matrix ι κ R) :
    A.IsSignRegularOfOrder 1 ↔ (∀ i j, 0 ≤ A i j) ∨ (∀ i j, A i j ≤ 0) := by
  rw [isSignRegularOfOrder_one_iff]
  constructor
  · rintro ⟨ε₁, h⟩
    rcases Int.units_eq_one_or ε₁ with rfl | rfl
    · exact Or.inl fun i j ↦ by simpa using h i j
    · exact Or.inr fun i j ↦ by simpa using h i j
  · rintro (h | h)
    · exact ⟨1, fun i j ↦ by simpa using h i j⟩
    · exact ⟨-1, fun i j ↦ by simpa using h i j⟩

/-- Over an ordered additive group, `IsStrictlySignRegularOfOrder 1` holds iff all entries are
strictly positive or all entries are strictly negative. -/
theorem isStrictlySignRegularOfOrder_one_iff_pos_or_neg [IsOrderedAddMonoid R] (A : Matrix ι κ R) :
    A.IsStrictlySignRegularOfOrder 1 ↔ (∀ i j, 0 < A i j) ∨ (∀ i j, A i j < 0) := by
  rw [isStrictlySignRegularOfOrder_one_iff]
  constructor
  · rintro ⟨ε₁, h⟩
    rcases Int.units_eq_one_or ε₁ with rfl | rfl
    · exact Or.inl fun i j ↦ by simpa using h i j
    · exact Or.inr fun i j ↦ by simpa using h i j
  · rintro (h | h)
    · exact ⟨1, fun i j ↦ by simpa using h i j⟩
    · exact ⟨-1, fun i j ↦ by simpa using h i j⟩

end Predicates

section SquareTopOrder

private lemma strictMono_fin_id_le {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ i : Fin n, i.val ≤ (f i).val
  | ⟨0, _⟩ => Nat.zero_le _
  | ⟨i + 1, hi⟩ => Nat.succ_le_of_lt (lt_of_le_of_lt
      (strictMono_fin_id_le hf ⟨i, Nat.lt_of_succ_lt hi⟩)
      (hf (show (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)))

private lemma strictMono_fin_eq_id {n : ℕ} (f : Fin n → Fin n) (hf : StrictMono f) : f = id := by
  have hrev : StrictMono (Fin.rev ∘ f ∘ Fin.rev) := fun _ _ hab ↦
    Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))
  ext i
  have h1 : i.val ≤ (f i).val := strictMono_fin_id_le hf i
  have h2 := strictMono_fin_id_le hrev (Fin.rev i)
  simp only [Function.comp_apply, Fin.rev_rev, Fin.val_rev, id_eq] at h2 ⊢
  omega

/-- Over a linearly ordered commutative ring (with translation-invariant order), an
`(n + 1) × (n + 1)` matrix is sign-regular iff it is sign-regular of order `n`. -/
theorem isSignRegular_iff_isSignRegularOfOrder_pred {n : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsOrderedAddMonoid R] (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.IsSignRegular ↔ A.IsSignRegularOfOrder n := by
  refine ⟨fun h ↦ h.ofOrder n, fun ⟨ε, hε⟩ ↦ ?_⟩
  classical
  let s : ℤˣ := if 0 ≤ A.det then 1 else -1
  have hs : 0 ≤ (s : R) * A.det := by
    by_cases hd : 0 ≤ A.det
    · simp [s, hd]
    · have hle : A.det ≤ 0 := le_of_not_ge hd
      simpa [s, hd] using hle
  refine ⟨fun k ↦ if k ≤ n then ε k else s, fun k hk1 rows cols hrows hcols ↦ ?_⟩
  have hkle : k ≤ n + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
  by_cases hkn : k ≤ n
  · simpa [hkn] using hε hk1 hkn hrows hcols
  · obtain rfl : k = n + 1 := by omega
    rw [strictMono_fin_eq_id rows hrows, strictMono_fin_eq_id cols hcols, submatrix_id_id]
    simpa [hkn] using hs

/-- Over a linearly ordered commutative ring (with translation-invariant order), `2 × 2` sign
regularity coincides with order-`1` sign regularity (`SR = SR₁`). -/
theorem isSignRegular_finTwo_iff_isSignRegularOfOrder_one {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedAddMonoid R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.IsSignRegular ↔ A.IsSignRegularOfOrder 1 :=
  isSignRegular_iff_isSignRegularOfOrder_pred A

end SquareTopOrder

/-! ### 2. Symmetries and zero-padding invariance -/

section Negation

variable {ι κ R : Type*} [PartialOrder ι] [PartialOrder κ] [CommRing R] [PartialOrder R]

omit [PartialOrder R] in
private lemma neg_signPattern_det_mul {k : ℕ} (ε : ℕ → ℤˣ) (M : Matrix (Fin k) (Fin k) R) :
    (((-1 : ℤˣ) ^ k * ε k : ℤˣ) : R) * (-M).det = (ε k : R) * M.det := by
  rw [det_neg, Fintype.card_fin]
  push_cast
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ k * ((ε k : ℤ) : R) * ((-1 : R) ^ k * M.det)
        = ((-1 : R) ^ k * (-1 : R) ^ k) * (((ε k : ℤ) : R) * M.det) := by ring
    _ = ((ε k : ℤ) : R) * M.det := by rw [hsq, one_mul]

/-- Negating a matrix flips the `k`-th sign in `IsSignRegularOfOrderWith` by `(-1) ^ k`. -/
protected theorem IsSignRegularOfOrderWith.neg {r : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrderWith r ε) :
    (-A).IsSignRegularOfOrderWith r (fun k ↦ (-1) ^ k * ε k) :=
  fun k hk1 hkr rows cols hr hc ↦ by
    have hsub : (-A).submatrix rows cols = -(A.submatrix rows cols) := rfl
    dsimp only
    rw [hsub, neg_signPattern_det_mul]
    exact hA hk1 hkr hr hc

/-- Negating a matrix flips the `k`-th sign in `IsStrictlySignRegularOfOrderWith` by `(-1) ^ k`. -/
protected theorem IsStrictlySignRegularOfOrderWith.neg {r : ℕ} {ε : ℕ → ℤˣ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrderWith r ε) :
    (-A).IsStrictlySignRegularOfOrderWith r (fun k ↦ (-1) ^ k * ε k) :=
  fun k hk1 hkr rows cols hr hc ↦ by
    have hsub : (-A).submatrix rows cols = -(A.submatrix rows cols) := rfl
    dsimp only
    rw [hsub, neg_signPattern_det_mul]
    exact hA hk1 hkr hr hc

theorem isSignRegularOfOrderWith_neg_iff (r : ℕ) (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    (-A).IsSignRegularOfOrderWith r (fun k ↦ (-1) ^ k * ε k) ↔ A.IsSignRegularOfOrderWith r ε := by
  refine ⟨fun h ↦ ?_, IsSignRegularOfOrderWith.neg⟩
  have h' := h.neg
  rw [neg_neg] at h'
  refine h'.congr_pattern fun k _ _ ↦ ?_
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem isStrictlySignRegularOfOrderWith_neg_iff (r : ℕ) (ε : ℕ → ℤˣ) (A : Matrix ι κ R) :
    (-A).IsStrictlySignRegularOfOrderWith r (fun k ↦ (-1) ^ k * ε k) ↔
      A.IsStrictlySignRegularOfOrderWith r ε := by
  refine ⟨fun h ↦ ?_, IsStrictlySignRegularOfOrderWith.neg⟩
  have h' := h.neg
  rw [neg_neg] at h'
  refine h'.congr_pattern fun k _ _ ↦ ?_
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

protected theorem IsSignRegularOfOrder.neg {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsSignRegularOfOrder r) : (-A).IsSignRegularOfOrder r :=
  let ⟨_, hε⟩ := hA; ⟨_, hε.neg⟩

@[simp, grind =] theorem isSignRegularOfOrder_neg_iff (r : ℕ) (A : Matrix ι κ R) :
    (-A).IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r :=
  ⟨fun h ↦ by simpa using h.neg, IsSignRegularOfOrder.neg⟩

protected theorem IsStrictlySignRegularOfOrder.neg {r : ℕ} {A : Matrix ι κ R}
    (hA : A.IsStrictlySignRegularOfOrder r) : (-A).IsStrictlySignRegularOfOrder r :=
  let ⟨_, hε⟩ := hA; ⟨_, hε.neg⟩

@[simp, grind =] theorem isStrictlySignRegularOfOrder_neg_iff (r : ℕ) (A : Matrix ι κ R) :
    (-A).IsStrictlySignRegularOfOrder r ↔ A.IsStrictlySignRegularOfOrder r :=
  ⟨fun h ↦ by simpa using h.neg, IsStrictlySignRegularOfOrder.neg⟩

end Negation

section DiagonalScaling

variable {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma det_submatrix_diagonal_sign_nonneg_iff (A : Matrix ι κ R) (ε : ℕ → ℤˣ)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j)
    {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    0 ≤ (ε k : R) * ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det ↔
      0 ≤ (ε k : R) * (A.submatrix rows cols).det := by
  rw [det_submatrix_diagonal_mul_mul_diagonal]
  have hp1 : 0 < ∏ a, d₁ (rows a) := Finset.prod_pos fun a _ ↦ hd₁ (rows a)
  have hp2 : 0 < ∏ b, d₂ (cols b) := Finset.prod_pos fun b _ ↦ hd₂ (cols b)
  have hmul : (ε k : R) * ((∏ a, d₁ (rows a)) * (A.submatrix rows cols).det * ∏ b, d₂ (cols b)) =
      (∏ a, d₁ (rows a)) * ((ε k : R) * (A.submatrix rows cols).det) * ∏ b, d₂ (cols b) := by ring
  rw [hmul]
  exact ⟨fun h ↦ nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h hp2) hp1,
    fun h ↦ mul_nonneg (mul_nonneg hp1.le h) hp2.le⟩

private lemma det_submatrix_diagonal_sign_pos_iff (A : Matrix ι κ R) (ε : ℕ → ℤˣ)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j)
    {k : ℕ} (rows : Fin k → ι) (cols : Fin k → κ) :
    0 < (ε k : R) * ((diagonal d₁ * A * diagonal d₂).submatrix rows cols).det ↔
      0 < (ε k : R) * (A.submatrix rows cols).det := by
  rw [det_submatrix_diagonal_mul_mul_diagonal]
  have hp1 : 0 < ∏ a, d₁ (rows a) := Finset.prod_pos fun a _ ↦ hd₁ (rows a)
  have hp2 : 0 < ∏ b, d₂ (cols b) := Finset.prod_pos fun b _ ↦ hd₂ (cols b)
  have hmul : (ε k : R) * ((∏ a, d₁ (rows a)) * (A.submatrix rows cols).det * ∏ b, d₂ (cols b)) =
      (∏ a, d₁ (rows a)) * ((ε k : R) * (A.submatrix rows cols).det) * ∏ b, d₂ (cols b) := by ring
  rw [hmul]
  exact ⟨fun h ↦ pos_of_mul_pos_right (pos_of_mul_pos_left h hp2.le) hp1.le,
    fun h ↦ mul_pos (mul_pos hp1 h) hp2⟩

variable [PartialOrder ι] [PartialOrder κ]

/-- Two-sided positive diagonal scaling preserves `IsSignRegularOfOrderWith r ε`. -/
theorem isSignRegularOfOrderWith_diagonal_mul_mul_diagonal_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix ι κ R) {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsSignRegularOfOrderWith r ε ↔
      A.IsSignRegularOfOrderWith r ε :=
  ⟨fun h _ hk1 hkr s c hr hc ↦
      (det_submatrix_diagonal_sign_nonneg_iff A ε hd₁ hd₂ s c).mp (h hk1 hkr hr hc),
   fun h _ hk1 hkr s c hr hc ↦
      (det_submatrix_diagonal_sign_nonneg_iff A ε hd₁ hd₂ s c).mpr (h hk1 hkr hr hc)⟩

/-- Two-sided positive diagonal scaling preserves `IsStrictlySignRegularOfOrderWith r ε`. -/
theorem isStrictlySignRegularOfOrderWith_diagonal_mul_mul_diagonal_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix ι κ R) {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsStrictlySignRegularOfOrderWith r ε ↔
      A.IsStrictlySignRegularOfOrderWith r ε :=
  ⟨fun h _ hk1 hkr s c hr hc ↦
      (det_submatrix_diagonal_sign_pos_iff A ε hd₁ hd₂ s c).mp (h hk1 hkr hr hc),
   fun h _ hk1 hkr s c hr hc ↦
      (det_submatrix_diagonal_sign_pos_iff A ε hd₁ hd₂ s c).mpr (h hk1 hkr hr hc)⟩

theorem isSignRegularOfOrder_diagonal_mul_mul_diagonal_iff (r : ℕ) (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r :=
  exists_congr fun ε ↦ isSignRegularOfOrderWith_diagonal_mul_mul_diagonal_iff r ε A hd₁ hd₂

theorem isStrictlySignRegularOfOrder_diagonal_mul_mul_diagonal_iff (r : ℕ) (A : Matrix ι κ R)
    {d₁ : ι → R} {d₂ : κ → R} (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    (diagonal d₁ * A * diagonal d₂).IsStrictlySignRegularOfOrder r ↔
      A.IsStrictlySignRegularOfOrder r :=
  exists_congr fun ε ↦ isStrictlySignRegularOfOrderWith_diagonal_mul_mul_diagonal_iff r ε A hd₁ hd₂

end DiagonalScaling

section OrderReversal

variable {m n : ℕ} {R : Type*} [CommRing R]

private lemma strictMono_rev_comp_rev {p k : ℕ} {f : Fin k → Fin p} (hf : StrictMono f) :
    StrictMono (Fin.rev ∘ f ∘ Fin.rev) := fun _ _ hab ↦
  Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hab))

private lemma rev_sign_mul {k : ℕ} (ε : ℕ → ℤˣ) (d : R) :
    ((revSignPattern ε k : ℤ) : R) * ((-1 : R) ^ (k / 2) * d) = ((ε k : ℤ) : R) * d := by
  rw [revSignPattern_apply]
  push_cast
  have hsq : (-1 : R) ^ (k / 2) * (-1 : R) ^ (k / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : R) ^ (k / 2) * ((ε k : ℤ) : R) * ((-1 : R) ^ (k / 2) * d)
        = ((-1 : R) ^ (k / 2) * (-1 : R) ^ (k / 2)) * (((ε k : ℤ) : R) * d) := by ring
    _ = ((ε k : ℤ) : R) * d := by rw [hsq, one_mul]

private lemma id_rev_order_minor_iff {P : R → Prop} (r : ℕ) (A : Matrix (Fin m) (Fin n) R)
    (ε : ℕ → ℤˣ) :
    (∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
        StrictMono rows → StrictMono cols →
        P (((ε k : ℤ) : R) * ((A.submatrix id Fin.rev).submatrix rows cols).det)) ↔
      (∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
        StrictMono rows → StrictMono cols →
        P (((revSignPattern ε k : ℤ) : R) * (A.submatrix rows cols).det)) := by
  have fwd : ∀ (B : Matrix (Fin m) (Fin n) R) (η : ℕ → ℤˣ),
      (∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
        StrictMono rows → StrictMono cols → P (((η k : ℤ) : R) * (B.submatrix rows cols).det)) →
      (∀ ⦃k : ℕ⦄, 1 ≤ k → k ≤ r → ∀ ⦃rows : Fin k → Fin m⦄ ⦃cols : Fin k → Fin n⦄,
        StrictMono rows → StrictMono cols →
        P (((revSignPattern η k : ℤ) : R) * ((B.submatrix id Fin.rev).submatrix rows cols).det)) :=
    fun B η hB k hk1 hkr rows cols hr hc ↦ by
      rw [det_submatrix_id_rev, rev_sign_mul]
      exact hB hk1 hkr hr (strictMono_rev_comp_rev hc)
  constructor
  · intro h
    have h1 := fwd (A.submatrix id Fin.rev) ε h
    have hsub : (A.submatrix id Fin.rev).submatrix id Fin.rev = A := by ext i j; simp
    simpa only [hsub] using h1
  · intro h
    have h1 := fwd A (revSignPattern ε) h
    rwa [revSignPattern_revSignPattern] at h1

variable [PartialOrder R]

/-- Reversing columns transforms `IsSignRegularOfOrderWith r ε` by `revSignPattern`. -/
theorem isSignRegularOfOrderWith_submatrix_id_rev_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsSignRegularOfOrderWith r ε ↔
      A.IsSignRegularOfOrderWith r (revSignPattern ε) :=
  id_rev_order_minor_iff (P := (0 ≤ ·)) r A ε

/-- Reversing columns transforms `IsStrictlySignRegularOfOrderWith r ε` by `revSignPattern`. -/
theorem isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsStrictlySignRegularOfOrderWith r ε ↔
      A.IsStrictlySignRegularOfOrderWith r (revSignPattern ε) :=
  id_rev_order_minor_iff (P := (0 < ·)) r A ε

/-- Reversing rows transforms `IsSignRegularOfOrderWith r ε` by `revSignPattern`. -/
theorem isSignRegularOfOrderWith_submatrix_rev_id_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsSignRegularOfOrderWith r ε ↔
      A.IsSignRegularOfOrderWith r (revSignPattern ε) := by
  rw [show A.submatrix Fin.rev id = (Aᵀ.submatrix id Fin.rev)ᵀ from rfl,
    isSignRegularOfOrderWith_transpose_iff, isSignRegularOfOrderWith_submatrix_id_rev_iff,
    isSignRegularOfOrderWith_transpose_iff]

/-- Reversing rows transforms `IsStrictlySignRegularOfOrderWith r ε` by `revSignPattern`. -/
theorem isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsStrictlySignRegularOfOrderWith r ε ↔
      A.IsStrictlySignRegularOfOrderWith r (revSignPattern ε) := by
  rw [show A.submatrix Fin.rev id = (Aᵀ.submatrix id Fin.rev)ᵀ from rfl,
    isStrictlySignRegularOfOrderWith_transpose_iff,
    isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff,
    isStrictlySignRegularOfOrderWith_transpose_iff]

/-- Right multiplication by `exchangeMatrix` transforms `IsSignRegularOfOrderWith r ε` by
`revSignPattern`. -/
theorem isSignRegularOfOrderWith_mul_exchangeMatrix_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A * exchangeMatrix n R).IsSignRegularOfOrderWith r ε ↔
      A.IsSignRegularOfOrderWith r (revSignPattern ε) := by
  rw [mul_exchangeMatrix, isSignRegularOfOrderWith_submatrix_id_rev_iff]

/-- Right multiplication by `exchangeMatrix` transforms `IsStrictlySignRegularOfOrderWith r ε` by
`revSignPattern`. -/
theorem isStrictlySignRegularOfOrderWith_mul_exchangeMatrix_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A * exchangeMatrix n R).IsStrictlySignRegularOfOrderWith r ε ↔
      A.IsStrictlySignRegularOfOrderWith r (revSignPattern ε) := by
  rw [mul_exchangeMatrix, isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff]

/-- Left multiplication by `exchangeMatrix` transforms `IsSignRegularOfOrderWith r ε` by
`revSignPattern`. -/
theorem isSignRegularOfOrderWith_exchangeMatrix_mul_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (exchangeMatrix m R * A).IsSignRegularOfOrderWith r ε ↔
      A.IsSignRegularOfOrderWith r (revSignPattern ε) := by
  rw [exchangeMatrix_mul, isSignRegularOfOrderWith_submatrix_rev_id_iff]

/-- Left multiplication by `exchangeMatrix` transforms `IsStrictlySignRegularOfOrderWith r ε` by
`revSignPattern`. -/
theorem isStrictlySignRegularOfOrderWith_exchangeMatrix_mul_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (exchangeMatrix m R * A).IsStrictlySignRegularOfOrderWith r ε ↔
      A.IsStrictlySignRegularOfOrderWith r (revSignPattern ε) := by
  rw [exchangeMatrix_mul, isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff]

@[simp] theorem isSignRegularOfOrderWith_rev_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsSignRegularOfOrderWith r ε ↔
      A.IsSignRegularOfOrderWith r ε := by
  have h : A.submatrix Fin.rev Fin.rev = (A.submatrix id Fin.rev).submatrix Fin.rev id := by
    ext i j; simp
  rw [h, isSignRegularOfOrderWith_submatrix_rev_id_iff,
    isSignRegularOfOrderWith_submatrix_id_rev_iff, revSignPattern_revSignPattern]

@[simp] theorem isStrictlySignRegularOfOrderWith_rev_iff (r : ℕ) (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsStrictlySignRegularOfOrderWith r ε ↔
      A.IsStrictlySignRegularOfOrderWith r ε := by
  have h : A.submatrix Fin.rev Fin.rev = (A.submatrix id Fin.rev).submatrix Fin.rev id := by
    ext i j; simp
  rw [h, isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff,
    isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff, revSignPattern_revSignPattern]

@[simp] theorem isSignRegularOfOrder_submatrix_id_rev_iff (r : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r := by
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isSignRegularOfOrderWith_submatrix_id_rev_iff r ε A).mp hε⟩,
    fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isSignRegularOfOrderWith_submatrix_id_rev_iff r (revSignPattern ε) A).mpr
        (by simpa using hε)⟩⟩

@[simp] theorem isStrictlySignRegularOfOrder_submatrix_id_rev_iff (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix id Fin.rev).IsStrictlySignRegularOfOrder r ↔ A.IsStrictlySignRegularOfOrder r := by
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff r ε A).mp hε⟩,
    fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isStrictlySignRegularOfOrderWith_submatrix_id_rev_iff r (revSignPattern ε) A).mpr
        (by simpa using hε)⟩⟩

@[simp] theorem isSignRegularOfOrder_submatrix_rev_id_iff (r : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r := by
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isSignRegularOfOrderWith_submatrix_rev_id_iff r ε A).mp hε⟩,
    fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isSignRegularOfOrderWith_submatrix_rev_id_iff r (revSignPattern ε) A).mpr
        (by simpa using hε)⟩⟩

@[simp] theorem isStrictlySignRegularOfOrder_submatrix_rev_id_iff (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev id).IsStrictlySignRegularOfOrder r ↔ A.IsStrictlySignRegularOfOrder r := by
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff r ε A).mp hε⟩,
    fun ⟨ε, hε⟩ ↦ ⟨revSignPattern ε,
      (isStrictlySignRegularOfOrderWith_submatrix_rev_id_iff r (revSignPattern ε) A).mpr
        (by simpa using hε)⟩⟩

@[simp] theorem isSignRegularOfOrder_mul_exchangeMatrix_iff (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A * exchangeMatrix n R).IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r := by
  rw [mul_exchangeMatrix, isSignRegularOfOrder_submatrix_id_rev_iff]

@[simp] theorem isStrictlySignRegularOfOrder_mul_exchangeMatrix_iff (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A * exchangeMatrix n R).IsStrictlySignRegularOfOrder r ↔ A.IsStrictlySignRegularOfOrder r := by
  rw [mul_exchangeMatrix, isStrictlySignRegularOfOrder_submatrix_id_rev_iff]

@[simp] theorem isSignRegularOfOrder_exchangeMatrix_mul_iff (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (exchangeMatrix m R * A).IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r := by
  rw [exchangeMatrix_mul, isSignRegularOfOrder_submatrix_rev_id_iff]

@[simp] theorem isStrictlySignRegularOfOrder_exchangeMatrix_mul_iff (r : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (exchangeMatrix m R * A).IsStrictlySignRegularOfOrder r ↔ A.IsStrictlySignRegularOfOrder r := by
  rw [exchangeMatrix_mul, isStrictlySignRegularOfOrder_submatrix_rev_id_iff]

@[simp] theorem isSignRegularOfOrder_rev_iff (r : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r :=
  exists_congr fun ε ↦ isSignRegularOfOrderWith_rev_iff r ε A

@[simp] theorem isStrictlySignRegularOfOrder_rev_iff (r : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).IsStrictlySignRegularOfOrder r ↔
      A.IsStrictlySignRegularOfOrder r :=
  exists_congr fun ε ↦ isStrictlySignRegularOfOrderWith_rev_iff r ε A

end OrderReversal

section ZeroPadding

variable {m n : ℕ} {R : Type*} [CommRing R] [PartialOrder R]

/-- Padding a matrix with trailing zero rows and columns preserves
`IsSignRegularOfOrderWith r ε`. -/
theorem isSignRegularOfOrderWith_padZero_iff (r : ℕ) (ε : ℕ → ℤˣ) (p q : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.padZero p q).IsSignRegularOfOrderWith r ε ↔ A.IsSignRegularOfOrderWith r ε := by
  constructor
  · intro hA
    have hsub := hA.submatrix (Fin.strictMono_castAdd p) (Fin.strictMono_castAdd q)
    rwa [padZero_submatrix_castAdd] at hsub
  · intro hA k hk1 hkr rows cols hrows hcols
    by_cases hm : ∀ a, (rows a).val < m
    · by_cases hn : ∀ b, (cols b).val < n
      · let rows' : Fin k → Fin m := fun a ↦ ⟨(rows a).val, hm a⟩
        let cols' : Fin k → Fin n := fun b ↦ ⟨(cols b).val, hn b⟩
        have hsub : (A.padZero p q).submatrix rows cols = A.submatrix rows' cols' := by
          ext a b; simp [rows', cols', hm a, hn b]
        rw [hsub]
        exact hA hk1 hkr (fun _ _ hab ↦ hrows hab) (fun _ _ hab ↦ hcols hab)
      · push Not at hn
        obtain ⟨b, hb⟩ := hn
        have hzero : ∀ a, ((A.padZero p q).submatrix rows cols) a b = 0 := fun a ↦ by
          simp only [submatrix_apply, padZero_apply, dite_eq_right_iff]
          intro _ hlt; omega
        rw [det_eq_zero_of_column_eq_zero b hzero, mul_zero]
    · push Not at hm
      obtain ⟨a, ha⟩ := hm
      have hzero : ∀ b, ((A.padZero p q).submatrix rows cols) a b = 0 := fun b ↦ by
        simp only [submatrix_apply, padZero_apply, dite_eq_right_iff]
        intro hlt; omega
      rw [det_eq_zero_of_row_eq_zero a hzero, mul_zero]

/-- Padding a matrix with trailing zero rows and columns preserves `IsSignRegularOfOrder r`. -/
theorem isSignRegularOfOrder_padZero_iff (r p q : ℕ) (A : Matrix (Fin m) (Fin n) R) :
    (A.padZero p q).IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r :=
  exists_congr fun ε ↦ isSignRegularOfOrderWith_padZero_iff r ε p q A

end ZeroPadding

/-! ### 3. Pattern-free topological closures and separation witnesses -/

section OrderDensity

private lemma dense_subtype_of_closure_eq {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hPQ : ∀ x, P x → Q x) (hclos : closure {x | P x} = {x | Q x}) :
    Dense {y : {x : X | Q x} | P y.val} := by
  rw [dense_iff_closure_eq]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true]
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have himg : Subtype.val '' {y : {x : X | Q x} | P y.val} = {x : X | P x} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hPQ y h, h⟩⟩
  rwa [himg, hclos]

private def extendFinPattern {r : ℕ} (p : Fin r → ℤˣ) (k : ℕ) : ℤˣ :=
  if hk : 1 ≤ k ∧ k ≤ r then p ⟨k - 1, by omega⟩ else 1

private lemma finite_units_int : Finite ℤˣ :=
  Finite.of_surjective (fun b : Bool ↦ if b then (1 : ℤˣ) else -1) fun u ↦
    (Int.units_eq_one_or u).elim (fun h ↦ ⟨true, h.symm⟩) (fun h ↦ ⟨false, h.symm⟩)

private lemma setOf_isSignRegularOfOrder_eq_iUnion (m n r : ℕ) :
    {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} =
      ⋃ p : Fin r → ℤˣ,
        {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r (extendFinPattern p)} := by
  ext A
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨fun i ↦ ε (i.val + 1), hε.congr_pattern fun k hk1 hkr ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ h.isSignRegularOfOrder⟩
  have hk : 1 ≤ k ∧ k ≤ r := ⟨hk1, hkr⟩
  simp only [extendFinPattern, hk]
  exact congrArg ε (Nat.sub_add_cancel hk1).symm

/-- The set of real `m × n` matrices sign-regular of order `r` (over all sign patterns) is
closed. -/
theorem isClosed_isSignRegularOfOrder (m n r : ℕ) :
    IsClosed {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} := by
  have _ : Finite ℤˣ := finite_units_int
  rw [setOf_isSignRegularOfOrder_eq_iUnion]
  exact isClosed_iUnion_of_finite fun p ↦
    isClosed_isSignRegularOfOrderWith m n r (extendFinPattern p)

/-- The set of real `m × n` sign-regular matrices (over all sign patterns) is closed. -/
theorem isClosed_isSignRegular (m n : ℕ) :
    IsClosed {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder (min m n)} := by ext A; simp
  rw [heq]
  exact isClosed_isSignRegularOfOrder m n (min m n)

/-- The closure of `IsStrictlySignRegularOfOrder r` equals `IsSignRegularOfOrder r`. -/
theorem closure_isStrictlySignRegularOfOrder (m n r : ℕ) :
    closure {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder r} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (isClosed_isSignRegularOfOrder m n r).closure_subset_iff.mpr fun _ hA ↦
      hA.isSignRegularOfOrder
  · intro A hA
    obtain ⟨B, hB_ssr, hB_tend⟩ := exists_tendsto_isStrictlySignRegularOfOrder hA
    exact mem_closure_of_tendsto hB_tend (Filter.Eventually.of_forall hB_ssr)

/-- The closure of the set of real `m × n` strictly sign-regular matrices equals the set of
sign-regular matrices. -/
theorem closure_isStrictlySignRegular (m n : ℕ) :
    closure {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegular} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} := by
  have h1 : {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegular} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsStrictlySignRegularOfOrder (min m n)} := by ext A; simp
  have h2 : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder (min m n)} := by ext A; simp
  rw [h1, h2]
  exact closure_isStrictlySignRegularOfOrder m n (min m n)

/-- Pattern-free topological density of `IsStrictlySignRegularOfOrder r` inside
`IsSignRegularOfOrder r`. -/
theorem dense_isStrictlySignRegularOfOrder (m n r : ℕ) :
    Dense {B : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrder r} |
      B.val.IsStrictlySignRegularOfOrder r} :=
  dense_subtype_of_closure_eq (fun _ h ↦ h.isSignRegularOfOrder)
    (closure_isStrictlySignRegularOfOrder m n r)

/-- Pattern-free topological density of `IsStrictlySignRegular` inside `IsSignRegular`. -/
theorem dense_isStrictlySignRegular (m n : ℕ) :
    Dense {B : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} | B.val.IsStrictlySignRegular} :=
  dense_subtype_of_closure_eq (fun _ h ↦ h.isSignRegular) (closure_isStrictlySignRegular m n)

end OrderDensity

section SeparationWitnesses

private lemma strictMono_finThree_pair (f : Fin 2 → Fin 3) (hf : StrictMono f) :
    (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 2) := by
  have hlt : (f 0).val < (f 1).val := hf (by decide)
  have h0 : (f 0).val < 3 := (f 0).isLt
  have h1 : (f 1).val < 3 := (f 1).isLt
  omega

private lemma strictMono_finFour_pair (f : Fin 2 → Fin 4) (hf : StrictMono f) :
    (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 0 ∧ f 1 = 3) ∨
      (f 0 = 1 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 3) ∨ (f 0 = 2 ∧ f 1 = 3) := by
  have hlt : (f 0).val < (f 1).val := hf (by decide)
  have h0 : (f 0).val < 4 := (f 0).isLt
  have h1 : (f 1).val < 4 := (f 1).isLt
  omega

/-- Separation witness on `Fin 3 × Fin 4`: a concrete real matrix that is sign-regular of order `2`
(in fact totally nonnegative of order `2`) yet not sign-regular, because two of its `3 × 3` minors
have strictly opposite signs (`-1` and `+1`). -/
theorem exists_isSignRegularOfOrder_two_not_isSignRegular_finThree_finFour :
    ∃ W : Matrix (Fin 3) (Fin 4) ℝ, W.IsSignRegularOfOrder 2 ∧ ¬ W.IsSignRegular := by
  let W : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 0, _ => 0
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, _ => 1
    | _, 0 => 0 | _, 1 => 1 | _, 2 => 1 | _, _ => 2
  have hSR2 : W.IsSignRegularOfOrderWith 2 1 := by
    intro k hk1 hkr rows cols hrows hcols
    interval_cases k
    · rw [det_fin_one]
      have hi : (rows 0).val < 3 := (rows 0).isLt
      have hj : (cols 0).val < 4 := (cols 0).isLt
      interval_cases hri : (rows 0).val <;> interval_cases hcj : (cols 0).val <;>
        norm_num [W, hri, hcj]
    · rw [det_fin_two]
      rcases strictMono_finThree_pair rows hrows with ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ <;>
        rcases strictMono_finFour_pair cols hcols with
          ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ | ⟨c0, c1⟩ <;>
        norm_num [W, r0, r1, c0, c1]
  refine ⟨W, hSR2.isSignRegularOfOrder, fun ⟨ε, hε⟩ ↦ ?_⟩
  let cols₁ : Fin 3 → Fin 4 := Fin.castSucc
  let cols₂ : Fin 3 → Fin 4 := fun j ↦
    match j.val with
    | 0 => 0
    | 1 => 2
    | _ => 3
  have hc₂ : StrictMono cols₂ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [cols₂]
  have hm₁ := hε (k := 3) (by decide) strictMono_id Fin.strictMono_castSucc
  have hm₂ := hε (k := 3) (by decide) strictMono_id hc₂
  rw [det_fin_three] at hm₁ hm₂
  rcases Int.units_eq_one_or (ε 3) with h3 | h3
  · norm_num [W, h3] at hm₁
  · norm_num [W, cols₂, h3] at hm₂

/-- Square separation witness on `Fin 4 × Fin 4`: a concrete real `4 × 4` matrix that belongs to
`IsSignRegularOfOrder 2` yet not to `IsSignRegular`. -/
theorem exists_isSignRegularOfOrder_two_not_isSignRegular_finFour :
    ∃ W : Matrix (Fin 4) (Fin 4) ℝ, W.IsSignRegularOfOrder 2 ∧ ¬ W.IsSignRegular := by
  obtain ⟨W₀, hSR2, hnotSR⟩ := exists_isSignRegularOfOrder_two_not_isSignRegular_finThree_finFour
  refine ⟨W₀.padZero 1 0, (isSignRegularOfOrder_padZero_iff 2 1 0 W₀).mpr hSR2, ?_⟩
  rwa [isSignRegular_padZero_iff]

end SeparationWitnesses

end Matrix
