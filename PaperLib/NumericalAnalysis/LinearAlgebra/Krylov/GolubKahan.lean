module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal

/-!
# Golub–Kahan Lower Bidiagonalization and Craig's Method

Algebraic foundations for Golub–Kahan lower bidiagonalization and Craig's method for rectangular and
square linear systems:

1. **Square lower bidiagonal matrices (`Matrix.lowerBidiag`)**: entrywise constructor with main
   diagonal `α : Fin k → R` and first subdiagonal `β : Fin (k - 1) → R`, transpose duality with
   `Matrix.upperBidiag`, lower bidiagonality (`Matrix.IsLowerBidiagonal`), determinant and unit
   characterizations, and eigenaction of `lowerBidiag α β` and `(lowerBidiag α β)⁻¹` on the last
   standard basis vector `Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1`.
2. **Craig's forward-substitution coefficients (`Matrix.craigCoeff`)**: recursive solver for
   `lowerBidiag α β *ᵥ z = β₁ • Pi.single ⟨0, hk⟩ 1` over a field, nonvanishing under nonzero
   inputs, restriction compatibility across leading prefixes, and unique solution characterization.
3. **Golub–Kahan lower bidiagonalization (`Matrix.IsGolubKahanBidiag`)**: canonical `Prop` predicate
   for `k`-step orthonormal lower bidiagonalization of `A : Matrix (Fin m) (Fin n) ℝ` starting from
   `r₀`, together with projection lemmas and restriction to any leading `j ≤ k` steps.
4. **Craig's method iterates, residual factorization, and projected normal-equation step
   (`Matrix.craigIterate`)**: rank-1 iterate recurrence, exact residual factorization
   `b - A *ᵥ x_k = -(ζ_{k-1} * βNext) • uNext`, Petrov–Galerkin residual orthogonality
   `Uᵀ *ᵥ (b - A *ᵥ x_k) = 0`, Gram matrix factorization and invertibility, equivalence of the Craig
   rank-1 step with the `U`-projected minimum-error normal-equation update from the `(k - 1)`-th
   residual, basis-scaling invariance under nonsingular `S = U * D`, and `Fin 2` witnesses.

## Main declarations

* `Matrix.lowerBidiag`, `Matrix.lowerBidiag_transpose`, `Matrix.isLowerBidiagonal_lowerBidiag`,
  `Matrix.det_lowerBidiag`, `Matrix.isUnit_lowerBidiag_iff`,
  `Matrix.lowerBidiag_mulVec_single_last`, `Matrix.lowerBidiag_inv_mulVec_single_last`.
* `Matrix.craigCoeff`, `Matrix.craigCoeff_zero`, `Matrix.craigCoeff_succ`,
  `Matrix.craigCoeff_ne_zero`, `Matrix.craigCoeff_prefix`, `Matrix.lowerBidiag_mulVec_craigCoeff`,
  `Matrix.eq_craigCoeff_iff_lowerBidiag_mulVec`.
* `Matrix.IsGolubKahanBidiag`, `Matrix.IsGolubKahanBidiag.prefix`,
  `Matrix.exists_isGolubKahanBidiag_and_not_fin_two`.
* `Matrix.craigIterate`, `Matrix.craigIterate_succ_prefix`, `Matrix.craigIterate_residual`,
  `Matrix.transpose_U_mulVec_craigIterate_residual`, `Matrix.IsGolubKahanBidiag.gram_eq`,
  `Matrix.IsGolubKahanBidiag.isUnit_gram`, `Matrix.craigIterate_prefix_residual_pred`,
  `Matrix.craigStep_eq_projected_update`, `Matrix.projected_update_mul_right_of_isUnit`.

## References

* Johannes J. Brust, Michael A. Saunders, *PLSS: A Projected Linear Systems Solver*,
  arXiv:2207.07615 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Matrix

/-! ### 1. Square lower bidiagonal matrices -/

section LowerBidiagZero
variable {R : Type*} [Zero R] {k : ℕ} (α : Fin k → R) (β : Fin (k - 1) → R)

/-- Explicit square `k × k` lower bidiagonal matrix with main diagonal `α` and first subdiagonal
`β`. -/
def lowerBidiag : Matrix (Fin k) (Fin k) R :=
  of fun (i j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then α i
    else if h : (i : ℕ) = (j : ℕ) + 1 then β ⟨(j : ℕ), by omega⟩ else 0

/-- Definitional expansion of `Matrix.lowerBidiag`. -/
theorem lowerBidiag_def : lowerBidiag α β = of fun (i j : Fin k) ↦
    if (i : ℕ) = (j : ℕ) then α i
    else if h : (i : ℕ) = (j : ℕ) + 1 then β ⟨(j : ℕ), by omega⟩ else 0 := rfl

@[simp, grind =] theorem lowerBidiag_apply_self (i : Fin k) : lowerBidiag α β i i = α i := by
  simp [lowerBidiag]

@[simp, grind =] theorem lowerBidiag_apply_subdiag (j : Fin (k - 1)) :
    lowerBidiag α β ⟨(j : ℕ) + 1, by omega⟩ ⟨(j : ℕ), by omega⟩ = β j := by simp [lowerBidiag]

/-- Subdiagonal entry `(i, j)` of `Matrix.lowerBidiag α β` when `i = j + 1`. -/
theorem lowerBidiag_apply_of_eq_add_one {i j : Fin k} (hij : (i : ℕ) = (j : ℕ) + 1) :
    lowerBidiag α β i j = β ⟨(j : ℕ), by omega⟩ := by simp [lowerBidiag, hij]

/-- Off-band entries of `Matrix.lowerBidiag α β` vanish. -/
theorem lowerBidiag_apply_ne {i j : Fin k} (hij : (i : ℕ) ≠ (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + 1) :
    lowerBidiag α β i j = 0 := by simp [lowerBidiag, hij.1, hij.2]

/-- The transpose of `Matrix.lowerBidiag α β` is `Matrix.upperBidiag α β`. -/
@[simp, grind =] theorem lowerBidiag_transpose : (lowerBidiag α β)ᵀ = upperBidiag α β := by
  ext i j; rw [transpose_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rcases Fin.ext hij with rfl; simp
  · by_cases hsub : (j : ℕ) = (i : ℕ) + 1
    · rw [lowerBidiag_apply_of_eq_add_one α β hsub, upperBidiag_apply_of_eq_add_one α β hsub]
    · rw [lowerBidiag_apply_ne α β ⟨Ne.symm hij, hsub⟩,
        upperBidiag_apply_of_ne α β ⟨Ne.symm hij, hsub⟩]

/-- `Matrix.lowerBidiag α β` is lower bidiagonal. -/
theorem isLowerBidiagonal_lowerBidiag : (lowerBidiag α β).IsLowerBidiagonal :=
  fun _ _ hij ↦ lowerBidiag_apply_ne α β hij
end LowerBidiagZero

section LowerBidiagAlg
/-- The determinant of `Matrix.lowerBidiag α β` over a commutative ring is `∏ i, α i`. -/
@[simp, grind =] theorem det_lowerBidiag {R : Type*} [CommRing R] {k : ℕ}
    (α : Fin k → R) (β : Fin (k - 1) → R) : (lowerBidiag α β).det = ∏ i, α i := by
  rw [← det_transpose, lowerBidiag_transpose, det_upperBidiag]

/-- Over a commutative ring, `Matrix.lowerBidiag α β` is a unit iff every `α i` is a unit. -/
@[simp, grind =] theorem isUnit_lowerBidiag_iff {R : Type*} [CommRing R] {k : ℕ}
    {α : Fin k → R} {β : Fin (k - 1) → R} : IsUnit (lowerBidiag α β) ↔ ∀ i, IsUnit (α i) := by
  rw [isUnit_iff_isUnit_det, det_lowerBidiag, IsUnit.prod_univ_iff]

/-- Acting on the last standard basis vector `Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1`,
`Matrix.lowerBidiag α β` scales it by `α ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩`. -/
theorem lowerBidiag_mulVec_single_last {R : Type*} [Semiring R] {k : ℕ} (hk : 0 < k)
    (α : Fin k → R) (β : Fin (k - 1) → R) :
    let idx : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    lowerBidiag α β *ᵥ Pi.single idx 1 = α idx • Pi.single idx 1 := by
  intro idx; ext i; rw [mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = idx
  · subst hi; simp
  · have hval : (i : ℕ) ≠ k - 1 := fun h ↦ hi (Fin.ext h)
    rw [lowerBidiag_apply_ne α β ⟨hval, by dsimp [idx]; omega⟩, Pi.single_eq_of_ne hi, mul_zero]

/-- Over a field, when every diagonal entry `α i` is nonzero, `(lowerBidiag α β)⁻¹` scales the last
standard basis vector `Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1` by
`(α ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩)⁻¹`. -/
theorem lowerBidiag_inv_mulVec_single_last {K : Type*} [Field K] {k : ℕ} (hk : 0 < k)
    (α : Fin k → K) (β : Fin (k - 1) → K) (hα : ∀ i, α i ≠ 0) :
    let idx : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    (lowerBidiag α β)⁻¹ *ᵥ Pi.single idx 1 = (α idx)⁻¹ • Pi.single idx 1 := by
  intro idx
  have hdet : IsUnit (lowerBidiag α β).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_lowerBidiag_iff.mpr fun i ↦ (hα i).isUnit)
  have hlast : lowerBidiag α β *ᵥ ((α idx)⁻¹ • Pi.single idx 1) = Pi.single idx 1 := by
    rw [mulVec_smul, lowerBidiag_mulVec_single_last hk, smul_smul, inv_mul_cancel₀ (hα idx),
      one_smul]
  calc (lowerBidiag α β)⁻¹ *ᵥ Pi.single idx 1
      = (lowerBidiag α β)⁻¹ *ᵥ (lowerBidiag α β *ᵥ ((α idx)⁻¹ • Pi.single idx 1)) := by rw [hlast]
    _ = (α idx)⁻¹ • Pi.single idx 1 := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
end LowerBidiagAlg

/-! ### 2. Craig's forward-substitution coefficient sequence -/

section CraigCoeff
variable {K : Type*} [Field K]

/-- Craig's forward-substitution coefficient vector solving
`lowerBidiag α β *ᵥ z = β₁ • Pi.single ⟨0, hk⟩ 1`. -/
def craigCoeff {k : ℕ} (β₁ : K) (α : Fin k → K) (β : Fin (k - 1) → K) : Fin k → K :=
  fun i ↦ (Nat.rec (motive := fun m ↦ m < k → K) (fun hm ↦ β₁ / α ⟨0, hm⟩)
    (fun m ih hm ↦ -(β ⟨m, by omega⟩ / α ⟨m + 1, hm⟩) * ih (by omega)) i.val) i.isLt

/-- Definitional formula for `Matrix.craigCoeff` by cases on `i : Fin k`. -/
theorem craigCoeff_def {k : ℕ} (β₁ : K) (α : Fin k → K) (β : Fin (k - 1) → K) :
    ∀ i : Fin k, craigCoeff β₁ α β i = match i with
      | ⟨0, hi⟩ => β₁ / α ⟨0, hi⟩
      | ⟨m + 1, hi⟩ => -(β ⟨m, by omega⟩ / α ⟨m + 1, hi⟩) * craigCoeff β₁ α β ⟨m, by omega⟩
  | ⟨0, _⟩ => rfl
  | ⟨_ + 1, _⟩ => rfl

@[simp, grind =] theorem craigCoeff_zero {k : ℕ} (hk : 0 < k) (β₁ : K)
    (α : Fin k → K) (β : Fin (k - 1) → K) :
    craigCoeff β₁ α β ⟨0, hk⟩ = β₁ / α ⟨0, hk⟩ := rfl

@[simp, grind =] theorem craigCoeff_succ {k : ℕ} {i : ℕ} (hi : i + 1 < k) (β₁ : K)
    (α : Fin k → K) (β : Fin (k - 1) → K) :
    craigCoeff β₁ α β ⟨i + 1, hi⟩ =
      -(β ⟨i, by omega⟩ / α ⟨i + 1, hi⟩) * craigCoeff β₁ α β ⟨i, by omega⟩ := rfl

/-- When `β₁ ≠ 0`, every `α i ≠ 0`, and every `β i ≠ 0`, every entry of `Matrix.craigCoeff β₁ α β`
is nonzero. -/
theorem craigCoeff_ne_zero {k : ℕ} {β₁ : K} {α : Fin k → K} {β : Fin (k - 1) → K}
    (hβ₁ : β₁ ≠ 0) (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0) (i : Fin k) :
    craigCoeff β₁ α β i ≠ 0 := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => rw [craigCoeff_zero hn]; exact div_ne_zero hβ₁ (hα ⟨0, hn⟩)
  | succ m ih =>
    rw [craigCoeff_succ hn]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hβ ⟨m, by omega⟩) (hα ⟨m + 1, hn⟩)))
      (ih (by omega))

/-- Prefix compatibility: forming `Matrix.craigCoeff` on the leading `j ≤ k` entries of `α` and `β`
agrees with restricting `craigCoeff β₁ α β` to `Fin j`. -/
@[simp] theorem craigCoeff_prefix {j k : ℕ} (hjk : j ≤ k) (β₁ : K)
    (α : Fin k → K) (β : Fin (k - 1) → K) (i : Fin j) :
    craigCoeff β₁ (fun r : Fin j ↦ α (Fin.castLE hjk r))
        (fun r : Fin (j - 1) ↦ β (Fin.castLE (by omega) r)) i =
      craigCoeff β₁ α β (Fin.castLE hjk i) := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero => simp [Fin.castLE]
  | succ m ih =>
    have hc : Fin.castLE hjk ⟨m + 1, hn⟩ = ⟨m + 1, by omega⟩ := rfl
    rw [craigCoeff_succ hn, hc, craigCoeff_succ (by omega), ih (by omega)]; rfl

/-- Forward-substitution solve: if `∀ i, α i ≠ 0`, then `lowerBidiag α β *ᵥ craigCoeff β₁ α β`
equals `β₁ • Pi.single ⟨0, hk⟩ 1` when `0 < k` and `0` when `k = 0`. -/
theorem lowerBidiag_mulVec_craigCoeff {k : ℕ} (β₁ : K) (α : Fin k → K) (β : Fin (k - 1) → K)
    (hα : ∀ i, α i ≠ 0) :
    lowerBidiag α β *ᵥ craigCoeff β₁ α β =
      if hk : 0 < k then β₁ • Pi.single ⟨0, hk⟩ 1 else 0 := by
  split_ifs with hk
  · ext ⟨r, hr⟩; rw [mulVec_apply_eq_sum]
    cases r with
    | zero =>
      rw [Finset.sum_eq_single ⟨0, hk⟩ (fun j _ hj ↦ by
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
        rw [lowerBidiag_apply_ne α β ⟨hj0.symm, by dsimp; omega⟩, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [mul_div_cancel₀ _ (hα ⟨0, hk⟩)]
    | succ m =>
      have hm1 : ⟨m + 1, hr⟩ ≠ (⟨0, hk⟩ : Fin k) := fun h ↦ by simpa using congrArg Fin.val h
      rw [Pi.smul_apply, Pi.single_eq_of_ne hm1, smul_zero]
      have hpair : (Finset.univ : Finset (Fin k)).filter
          (fun j : Fin k ↦ j = ⟨m, by omega⟩ ∨ j = ⟨m + 1, hr⟩) =
          {⟨m, by omega⟩, ⟨m + 1, hr⟩} := by ext j; simp
      rw [← Finset.sum_filter_of_ne (p := fun j : Fin k ↦ j = ⟨m, by omega⟩ ∨ j = ⟨m + 1, hr⟩)
        fun j _ hj ↦ by
          by_contra hmem; push Not at hmem
          have hj1 : (j : ℕ) ≠ m := fun h ↦ hmem.1 (Fin.ext h)
          have hj2 : (j : ℕ) ≠ m + 1 := fun h ↦ hmem.2 (Fin.ext h)
          exact hj (by rw [lowerBidiag_apply_ne α β ⟨hj2.symm, by dsimp; omega⟩, zero_mul])]
      rw [hpair, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
        lowerBidiag_apply_subdiag α β ⟨m, by omega⟩, lowerBidiag_apply_self, craigCoeff_succ hr]
      have hαm := hα ⟨m + 1, hr⟩
      field_simp; ring
  · obtain rfl : k = 0 := by omega
    ext i; exact Fin.elim0 i

/-- Over a field, for `0 < k` and `∀ i, α i ≠ 0`, `Matrix.craigCoeff β₁ α β` is the unique solution
to `lowerBidiag α β *ᵥ z = β₁ • Pi.single ⟨0, hk⟩ 1`. -/
theorem eq_craigCoeff_iff_lowerBidiag_mulVec {k : ℕ} (hk : 0 < k) (β₁ : K)
    (α : Fin k → K) (β : Fin (k - 1) → K) (hα : ∀ i, α i ≠ 0) (z : Fin k → K) :
    z = craigCoeff β₁ α β ↔ lowerBidiag α β *ᵥ z = β₁ • Pi.single ⟨0, hk⟩ 1 := by
  have hsol : lowerBidiag α β *ᵥ craigCoeff β₁ α β = β₁ • Pi.single ⟨0, hk⟩ 1 := by
    simpa [hk] using lowerBidiag_mulVec_craigCoeff β₁ α β hα
  refine ⟨fun hz ↦ hz ▸ hsol, fun hz ↦ ?_⟩
  have hdet : IsUnit (lowerBidiag α β).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_lowerBidiag_iff.mpr fun i ↦ (hα i).isUnit)
  have heq : (lowerBidiag α β)⁻¹ *ᵥ (lowerBidiag α β *ᵥ z) =
      (lowerBidiag α β)⁻¹ *ᵥ (lowerBidiag α β *ᵥ craigCoeff β₁ α β) := by rw [hz, hsol]
  simpa [mulVec_mulVec, nonsing_inv_mul _ hdet] using heq
end CraigCoeff

/-! ### 3. Golub–Kahan lower bidiagonalization predicate and prefix restriction -/

section GolubKahanBidiag

/-- `k`-step Golub–Kahan lower bidiagonalization relations for `A : Matrix (Fin m) (Fin n) ℝ`
starting from initial vector `r₀ : Fin m → ℝ`: orthonormal left and right basis matrices `U` and
`V`, initial alignment `β₁ • U.col 0 = r₀` (when `0 < k`), orthogonal continuation
`Uᵀ *ᵥ uNext = 0`, and coupled bidiagonal recurrences
`A * V = U * lowerBidiag α β + βNext • vecMulVec uNext e_{k-1}` and
`Aᵀ * U = V * (lowerBidiag α β)ᵀ`. -/
def IsGolubKahanBidiag {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r₀ : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (α : Fin k → ℝ) (β₁ : ℝ) (β : Fin (k - 1) → ℝ)
    (βNext : ℝ) (uNext : Fin m → ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ h : 0 < k, β₁ • (U.col ⟨0, h⟩) = r₀) ∧ Uᵀ *ᵥ uNext = 0 ∧
  A * V = U * lowerBidiag α β +
    (if h : 0 < k then
      βNext • vecMulVec uNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt h⟩ 1) else 0) ∧
  Aᵀ * U = V * (lowerBidiag α β)ᵀ

/-- Definitional expansion of `Matrix.IsGolubKahanBidiag`. -/
theorem isGolubKahanBidiag_def {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (r₀ : Fin m → ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (α : Fin k → ℝ) (β₁ : ℝ) (β : Fin (k - 1) → ℝ) (βNext : ℝ) (uNext : Fin m → ℝ) :
    IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ h : 0 < k, β₁ • (U.col ⟨0, h⟩) = r₀) ∧ Uᵀ *ᵥ uNext = 0 ∧
      A * V = U * lowerBidiag α β +
        (if h : 0 < k then
          βNext • vecMulVec uNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt h⟩ 1) else 0) ∧
      Aᵀ * U = V * (lowerBidiag α β)ᵀ := Iff.rfl

@[simp, grind =] theorem isGolubKahanBidiag_iff {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {r₀ : Fin m → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ} :
    IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ h : 0 < k, β₁ • (U.col ⟨0, h⟩) = r₀) ∧ Uᵀ *ᵥ uNext = 0 ∧
      A * V = U * lowerBidiag α β +
        (if h : 0 < k then
          βNext • vecMulVec uNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt h⟩ 1) else 0) ∧
      Aᵀ * U = V * (lowerBidiag α β)ᵀ := Iff.rfl

private theorem lowerBidiag_prefix_apply {R : Type*} [Zero R] {j k : ℕ} (hjk : j ≤ k)
    (α : Fin k → R) (β : Fin (k - 1) → R) (r c : Fin j) :
    lowerBidiag α β (Fin.castLE hjk r) (Fin.castLE hjk c) =
      lowerBidiag (fun s : Fin j ↦ α (Fin.castLE hjk s))
        (fun s : Fin (j - 1) ↦ β (Fin.castLE (by omega) s)) r c := by
  by_cases hrc : (r : ℕ) = (c : ℕ)
  · rcases Fin.ext hrc with rfl; simp
  · by_cases hsub : (r : ℕ) = (c : ℕ) + 1
    · rw [lowerBidiag_apply_of_eq_add_one α β (by simpa using hsub),
        lowerBidiag_apply_of_eq_add_one _ _ hsub]; rfl
    · rw [lowerBidiag_apply_ne α β ⟨by simpa using hrc, by simpa using hsub⟩,
        lowerBidiag_apply_ne _ _ ⟨hrc, hsub⟩]

namespace IsGolubKahanBidiag

section Projections

variable {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {r₀ : Fin m → ℝ}
  {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
  {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}

/-- Left basis columns are orthonormal (`Uᵀ * U = 1`). -/
theorem transpose_U_mul_self (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) : Uᵀ * U = 1 :=
  h.1

/-- Right basis columns are orthonormal (`Vᵀ * V = 1`). -/
theorem transpose_V_mul_self (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) : Vᵀ * V = 1 :=
  h.2.1

/-- Initial vector alignment (`β₁ • U.col ⟨0, hk⟩ = r₀`) when `0 < k`. -/
theorem smul_col_zero (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) (hk : 0 < k) :
    β₁ • U.col ⟨0, hk⟩ = r₀ := h.2.2.1 hk

/-- Continuation vector orthogonality (`Uᵀ *ᵥ uNext = 0`). -/
theorem transpose_U_mulVec_uNext (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) :
    Uᵀ *ᵥ uNext = 0 := h.2.2.2.1

/-- Forward Golub–Kahan recurrence for `A * V`. -/
theorem mul_V_eq (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) :
    A * V = U * lowerBidiag α β +
      (if hk : 0 < k then
        βNext • vecMulVec uNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) else 0) :=
  h.2.2.2.2.1

/-- Forward Golub–Kahan recurrence for `A * V` when `0 < k`. -/
theorem mul_V_eq_of_pos (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) (hk : 0 < k) :
    A * V = U * lowerBidiag α β +
      βNext • vecMulVec uNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1) := by
  simpa [hk] using h.mul_V_eq

/-- Adjoint Golub–Kahan recurrence `Aᵀ * U = V * (lowerBidiag α β)ᵀ`. -/
theorem transpose_A_mul_U (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) :
    Aᵀ * U = V * (lowerBidiag α β)ᵀ := h.2.2.2.2.2

/-- Transposed adjoint recurrence `Uᵀ * A = lowerBidiag α β * Vᵀ`. -/
theorem transpose_U_mul_A (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) :
    Uᵀ * A = lowerBidiag α β * Vᵀ := by
  have hAtU := congrArg Matrix.transpose h.transpose_A_mul_U
  rwa [transpose_mul, transpose_transpose, transpose_mul, transpose_transpose] at hAtU

/-- Normal-equation Gram compression: `Uᵀ * A * Aᵀ * U = lowerBidiag α β * (lowerBidiag α β)ᵀ`. -/
theorem gram_eq (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) :
    Uᵀ * A * Aᵀ * U = lowerBidiag α β * (lowerBidiag α β)ᵀ := by
  calc Uᵀ * A * Aᵀ * U = (Uᵀ * A) * (Aᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = (lowerBidiag α β * Vᵀ) * (V * (lowerBidiag α β)ᵀ) := by
        rw [h.transpose_U_mul_A, h.transpose_A_mul_U]
    _ = lowerBidiag α β * (Vᵀ * V) * (lowerBidiag α β)ᵀ := by simp only [Matrix.mul_assoc]
    _ = lowerBidiag α β * (lowerBidiag α β)ᵀ := by rw [h.transpose_V_mul_self, Matrix.mul_one]

/-- When all diagonal entries `α i` are nonzero, `Uᵀ * A * Aᵀ * U` is nonsingular. -/
theorem isUnit_gram (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext)
    (hα : ∀ i, α i ≠ 0) : IsUnit (Uᵀ * A * Aᵀ * U) := by
  have hL : IsUnit (lowerBidiag α β) := isUnit_lowerBidiag_iff.mpr fun i ↦ (hα i).isUnit
  have hLt : IsUnit (lowerBidiag α β)ᵀ := by
    rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  rw [h.gram_eq]; exact hL.mul hLt

end Projections

/-- Prefix restriction: if `IsGolubKahanBidiag` holds at step `k` and `j ≤ k`, then restricting
`U`, `V`, `α`, and `β` to their leading `j` (and `j - 1`) indices satisfies `IsGolubKahanBidiag` at
step `j`, with continuation data `(β ⟨j - 1, _⟩, U.col ⟨j, _⟩)` when `0 < j < k` and
`(βNext, uNext)` otherwise. -/
theorem «prefix» {m n j k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {r₀ : Fin m → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (h : IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) (hjk : j ≤ k) :
    IsGolubKahanBidiag A r₀ (U.submatrix id (Fin.castLE hjk)) (V.submatrix id (Fin.castLE hjk))
      (fun r : Fin j ↦ α (Fin.castLE hjk r)) β₁ (fun r : Fin (j - 1) ↦ β (Fin.castLE (by omega) r))
      (if hj : 0 < j ∧ j < k then β ⟨j - 1, by omega⟩ else βNext)
      (if hj : 0 < j ∧ j < k then U.col ⟨j, hj.2⟩ else uNext) := by
  set Uj := U.submatrix id (Fin.castLE hjk); set Vj := V.submatrix id (Fin.castLE hjk)
  set αj : Fin j → ℝ := fun r ↦ α (Fin.castLE hjk r)
  set βj : Fin (j - 1) → ℝ := fun r ↦ β (Fin.castLE (by omega) r)
  have hUjU : Ujᵀ * Uj = 1 := ext fun r s ↦ by
    simpa [Uj, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      Matrix.ext_iff.mpr h.transpose_U_mul_self (Fin.castLE hjk r) (Fin.castLE hjk s)
  have hVjV : Vjᵀ * Vj = 1 := ext fun r s ↦ by
    simpa [Vj, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
      Matrix.ext_iff.mpr h.transpose_V_mul_self (Fin.castLE hjk r) (Fin.castLE hjk s)
  have hcol0 : ∀ hj0 : 0 < j, β₁ • Uj.col ⟨0, hj0⟩ = r₀ := fun hj0 ↦ h.smul_col_zero (by omega)
  have horth : Ujᵀ *ᵥ (if hj : 0 < j ∧ j < k then U.col ⟨j, hj.2⟩ else uNext) = 0 := by
    split_ifs with hj
    · ext r
      have hne : Fin.castLE hjk r ≠ ⟨j, hj.2⟩ := fun e ↦ by
        have := congrArg Fin.val e; dsimp at this; omega
      simpa [Uj, mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hne] using
        Matrix.ext_iff.mpr h.transpose_U_mul_self (Fin.castLE hjk r) ⟨j, hj.2⟩
    · ext r; simpa [Uj, mulVec, dotProduct] using
        congrFun h.transpose_U_mulVec_uNext (Fin.castLE hjk r)
  have hAtUj : Aᵀ * Uj = Vj * (lowerBidiag αj βj)ᵀ := ext fun p c ↦ by
    have hlhs : (Aᵀ * Uj) p c = (Aᵀ * U) p (Fin.castLE hjk c) := by simp [Uj, Matrix.mul_apply]
    rw [hlhs, Matrix.ext_iff.mpr h.transpose_A_mul_U p (Fin.castLE hjk c), Matrix.mul_apply,
      Matrix.mul_apply]
    have hfilter : (Finset.univ : Finset (Fin k)).filter (fun x : Fin k ↦ (x : ℕ) < j) =
        Finset.univ.image (Fin.castLE hjk) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by subst hr; exact r.isLt⟩
    rw [← Finset.sum_filter_of_ne (p := fun x : Fin k ↦ (x : ℕ) < j) (fun x _ hx ↦ by
      by_contra hltj
      exact hx (by rw [transpose_apply, lowerBidiag_apply_ne α β ⟨by dsimp; omega, by dsimp; omega⟩,
        mul_zero])), hfilter, Finset.sum_image (fun _ _ _ _ e ↦ Fin.castLE_inj.mp e)]
    exact Finset.sum_congr rfl fun x _ ↦
      congrArg (V p (Fin.castLE hjk x) * ·) (lowerBidiag_prefix_apply hjk α β c x)
  have hAVj : A * Vj = Uj * lowerBidiag αj βj +
      (if hj0 : 0 < j then (if hj : 0 < j ∧ j < k then β ⟨j - 1, by omega⟩ else βNext) •
        vecMulVec (if hj : 0 < j ∧ j < k then U.col ⟨j, hj.2⟩ else uNext)
          (Pi.single ⟨j - 1, Nat.sub_one_lt_of_lt hj0⟩ 1) else 0) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · ext p c; exact Fin.elim0 c
    · rw [dite_eq_left_of_eq_true (eq_true hj0)]
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · have hnot : ¬ (0 < j ∧ j < j) := by omega
        rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_right_of_eq_false (eq_false hnot)]
        ext p c
        have hlhs : (A * Vj) p c = (A * V) p c := by simp [Vj, Matrix.mul_apply]
        have hrhs : (Uj * lowerBidiag αj βj) p c = (U * lowerBidiag α β) p c := by
          simp only [Uj, αj, βj, Matrix.mul_apply, submatrix_apply, id_eq, Fin.castLE_refl]
        simpa [hlhs, hrhs] using Matrix.ext_iff.mpr (h.mul_V_eq_of_pos hj0) p c
      · have hj : 0 < j ∧ j < k := ⟨hj0, hlt⟩; have hk0 : 0 < k := by omega
        rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj)]
        ext p c
        have hlhs : (A * Vj) p c = (A * V) p (Fin.castLE hjk c) := by simp [Vj, Matrix.mul_apply]
        have hrem0 : (βNext • vecMulVec uNext
            (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk0⟩ 1)) p (Fin.castLE hjk c) = 0 := by
          have hcne : Fin.castLE hjk c ≠ ⟨k - 1, Nat.sub_one_lt_of_lt hk0⟩ := fun e ↦ by
            have := congrArg Fin.val e; dsimp at this; omega
          simp [vecMulVec_apply, Pi.single_eq_of_ne hcne]
        rw [hlhs, Matrix.ext_iff.mpr (h.mul_V_eq_of_pos hk0) p (Fin.castLE hjk c),
          Matrix.add_apply, hrem0, add_zero, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        have hfilter : (Finset.univ : Finset (Fin k)).filter (fun r : Fin k ↦ (r : ℕ) ≤ j) =
            Finset.univ.image (Fin.castLE hjk) ∪ {⟨j, hlt⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun hr ↦ (eq_or_lt_of_le hr).elim (fun e ↦ Or.inr (Fin.ext e))
              (fun h' ↦ Or.inl ⟨⟨r, h'⟩, rfl⟩),
            fun h' ↦ by rcases h' with ⟨x, rfl⟩ | rfl <;> dsimp <;> omega⟩
        rw [← Finset.sum_filter_of_ne (p := fun r : Fin k ↦ (r : ℕ) ≤ j) (fun r _ hr ↦ by
          by_contra hle
          exact hr (by rw [lowerBidiag_apply_ne α β ⟨by dsimp; omega, by dsimp; omega⟩, mul_zero])),
          hfilter, Finset.sum_union (by
            simp only [Finset.disjoint_singleton_right, Finset.mem_image, Finset.mem_univ,
              true_and, not_exists]
            intro x e; have := congrArg Fin.val e; dsimp at this; omega),
          Finset.sum_image (fun _ _ _ _ e ↦ Fin.castLE_inj.mp e), Finset.sum_singleton]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦
          congrArg (U p (Fin.castLE hjk r) * ·) (lowerBidiag_prefix_apply hjk α β r c)) ?_
        by_cases hcj : (c : ℕ) = j - 1
        · obtain rfl : c = ⟨j - 1, Nat.sub_one_lt_of_lt hj0⟩ := Fin.ext hcj
          rw [lowerBidiag_apply_of_eq_add_one α β (by dsimp; omega)]
          simp [vecMulVec_apply, col_apply, mul_comm]
        · have hcne : c ≠ ⟨j - 1, Nat.sub_one_lt_of_lt hj0⟩ := fun e ↦ hcj (congrArg Fin.val e)
          rw [lowerBidiag_apply_ne α β ⟨by dsimp; omega, by dsimp; omega⟩, mul_zero]
          simp [vecMulVec_apply, Pi.single_eq_of_ne hcne]
  exact ⟨hUjU, hVjV, hcol0, horth, hAVj, hAtUj⟩

end IsGolubKahanBidiag

end GolubKahanBidiag

/-! ### 4. Craig's method iterates, residuals, orthogonality, and projected update -/

section CraigMethod

/-- The `k`-th Craig iterate `x₀ + V *ᵥ craigCoeff β₁ α β`. -/
noncomputable def craigIterate {n k : ℕ} (x₀ : Fin n → ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (β₁ : ℝ) (α : Fin k → ℝ) (β : Fin (k - 1) → ℝ) : Fin n → ℝ :=
  x₀ + V *ᵥ craigCoeff β₁ α β

/-- Definitional expansion of `Matrix.craigIterate`. -/
theorem craigIterate_def {n k : ℕ} (x₀ : Fin n → ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (β₁ : ℝ) (α : Fin k → ℝ) (β : Fin (k - 1) → ℝ) :
    craigIterate x₀ V β₁ α β = x₀ + V *ᵥ craigCoeff β₁ α β := rfl

/-- At `k = 0`, `Matrix.craigIterate` equals the initial guess `x₀`. -/
@[simp, grind =] theorem craigIterate_zero {n : ℕ} (x₀ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin 0) ℝ) (β₁ : ℝ) (α : Fin 0 → ℝ) (β : Fin (0 - 1) → ℝ) :
    craigIterate x₀ V β₁ α β = x₀ := by ext i; simp [craigIterate]

/-- Rank-1 recurrence for `Matrix.craigIterate` across leading prefixes `j` and `j + 1` (`j < k`):
the `(j + 1)`-th Craig iterate equals the `j`-th Craig iterate plus
`craigCoeff β₁ α β ⟨j, hj⟩ • V.col ⟨j, hj⟩`. -/
theorem craigIterate_succ_prefix {n j k : ℕ} (hj : j < k) (x₀ : Fin n → ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) (β₁ : ℝ) (α : Fin k → ℝ) (β : Fin (k - 1) → ℝ) :
    craigIterate x₀ (V.submatrix id (Fin.castLE hj)) β₁
        (fun r : Fin (j + 1) ↦ α (Fin.castLE hj r)) (fun r : Fin j ↦ β (Fin.castLE (by omega) r)) =
      craigIterate x₀ (V.submatrix id (Fin.castLE (Nat.le_of_lt hj))) β₁
        (fun r : Fin j ↦ α (Fin.castLE (Nat.le_of_lt hj) r))
        (fun r : Fin (j - 1) ↦ β (Fin.castLE (by omega) r)) +
      craigCoeff β₁ α β ⟨j, hj⟩ • V.col ⟨j, hj⟩ := by
  ext i
  have hc1 : ∀ s : Fin (j + 1), craigCoeff β₁ (fun r : Fin (j + 1) ↦ α (Fin.castLE hj r))
      (fun r : Fin j ↦ β (Fin.castLE (by omega) r)) s = craigCoeff β₁ α β (Fin.castLE hj s) :=
    craigCoeff_prefix (j := j + 1) (k := k) hj β₁ α β
  have hc0 : ∀ s : Fin j, craigCoeff β₁ (fun r : Fin j ↦ α (Fin.castLE (Nat.le_of_lt hj) r))
      (fun r : Fin (j - 1) ↦ β (Fin.castLE (by omega) r)) s =
        craigCoeff β₁ α β (Fin.castLE (Nat.le_of_lt hj) s) :=
    craigCoeff_prefix (j := j) (k := k) (Nat.le_of_lt hj) β₁ α β
  simp only [craigIterate_def, Pi.add_apply, Pi.smul_apply, col_apply, smul_eq_mul,
    mulVec_apply_eq_sum, submatrix_apply, id_eq, hc1, hc0]
  rw [Fin.sum_univ_castSucc, add_assoc]
  exact congrArg (x₀ i + ·) (congrArg₂ (· + ·) rfl (mul_comm _ _))

/-- Exact residual factorization for Craig's method: under a `k`-step Golub–Kahan lower
bidiagonalization (`0 < k`) starting at `b - A *ᵥ x₀` with `∀ i, α i ≠ 0`,
`b - A *ᵥ craigIterate x₀ V β₁ α β` equals
`-(craigCoeff β₁ α β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ * βNext) • uNext`. -/
theorem craigIterate_residual {m n k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ : Fin n → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A (b - A *ᵥ x₀) U V α β₁ β βNext uNext) (hα : ∀ i, α i ≠ 0) :
    b - A *ᵥ craigIterate x₀ V β₁ α β =
      -(craigCoeff β₁ α β ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ * βNext) • uNext := by
  set z := craigCoeff β₁ α β; set idx : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
  have hLz : lowerBidiag α β *ᵥ z = β₁ • Pi.single ⟨0, hk⟩ 1 := by
    simpa [z, hk] using lowerBidiag_mulVec_craigCoeff β₁ α β hα
  have hrem : (βNext • vecMulVec uNext (Pi.single idx 1)) *ᵥ z = (z idx * βNext) • uNext := by
    ext i
    rw [smul_mulVec, Pi.smul_apply, Pi.smul_apply, mulVec_apply_eq_sum,
      Finset.sum_eq_single idx
        (fun j _ hj ↦ by rw [vecMulVec_apply, Pi.single_eq_of_ne hj, mul_zero, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      vecMulVec_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul]; ring
  have hAVz : A *ᵥ (V *ᵥ z) = (b - A *ᵥ x₀) + (z idx * βNext) • uNext := by
    rw [mulVec_mulVec, hGK.mul_V_eq_of_pos hk, add_mulVec, ← mulVec_mulVec, hLz,
      mulVec_smul, mulVec_single_one, hGK.smul_col_zero hk, hrem]
  ext i; have hi := congrFun hAVz i
  simp only [craigIterate_def, mulVec_add, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hi ⊢
  linarith

/-- Petrov–Galerkin orthogonality for Craig's method: `Uᵀ *ᵥ (b - A *ᵥ craigIterate ...) = 0`. -/
theorem transpose_U_mulVec_craigIterate_residual {m n k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ : Fin n → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A (b - A *ᵥ x₀) U V α β₁ β βNext uNext) (hα : ∀ i, α i ≠ 0) :
    Uᵀ *ᵥ (b - A *ᵥ craigIterate x₀ V β₁ α β) = 0 := by
  rw [craigIterate_residual hk hGK hα, mulVec_smul, hGK.transpose_U_mulVec_uNext, smul_zero]

/-- Explicit formula for the `(k - 1)`-th Craig residual via prefix restriction (`0 < k`): it equals
`b - A *ᵥ x₀` when `k = 1`, and
`-(craigCoeff β₁ α β ⟨k - 2, _⟩ * β ⟨k - 2, _⟩) • U.col ⟨k - 1, _⟩` when `2 ≤ k`. -/
theorem craigIterate_prefix_residual_pred {m n k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ : Fin n → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A (b - A *ᵥ x₀) U V α β₁ β βNext uNext) (hα : ∀ i, α i ≠ 0) :
    b - A *ᵥ craigIterate x₀ (V.submatrix id (Fin.castLE (by omega : k - 1 ≤ k))) β₁
        (fun r : Fin (k - 1) ↦ α (Fin.castLE (by omega) r))
        (fun r : Fin (k - 1 - 1) ↦ β (Fin.castLE (by omega) r)) =
      if hk2 : 2 ≤ k then
        -(craigCoeff β₁ α β ⟨k - 2, by omega⟩ * β ⟨k - 2, by omega⟩) •
          U.col ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ else b - A *ᵥ x₀ := by
  split_ifs with hk2
  · have hk1 : 0 < k - 1 := by omega
    have hpre := hGK.prefix (by omega : k - 1 ≤ k)
    have hcond : 0 < k - 1 ∧ k - 1 < k := ⟨hk1, by omega⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hcond)] at hpre
    rw [craigIterate_residual hk1 hpre (fun r ↦ hα _), craigCoeff_prefix,
      show Fin.castLE (by omega : k - 1 ≤ k) ⟨k - 1 - 1, Nat.sub_one_lt_of_lt hk1⟩ =
        ⟨k - 2, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨k - 1 - 1, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ from Fin.ext (by dsimp; omega)]
  · obtain rfl : k = 1 := by omega
    simp

/-- Equivalence between Craig's rank-1 step and the `U`-projected normal-equation update from the
`(k - 1)`-th residual `rPrev`:
`(Aᵀ * U * (Uᵀ * A * Aᵀ * U)⁻¹) *ᵥ (Uᵀ *ᵥ rPrev)` equals
`craigCoeff β₁ α β ⟨k - 1, _⟩ • V.col ⟨k - 1, _⟩`. -/
theorem craigStep_eq_projected_update {m n k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {x₀ : Fin n → ℝ}
    {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α : Fin k → ℝ} {β₁ : ℝ} {β : Fin (k - 1) → ℝ} {βNext : ℝ} {uNext : Fin m → ℝ}
    (hGK : IsGolubKahanBidiag A (b - A *ᵥ x₀) U V α β₁ β βNext uNext) (hα : ∀ i, α i ≠ 0) :
    let idx : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    let rPrev : Fin m → ℝ :=
      if hk2 : 2 ≤ k then -(craigCoeff β₁ α β ⟨k - 2, by omega⟩ * β ⟨k - 2, by omega⟩) • U.col idx
      else b - A *ᵥ x₀
    (Aᵀ * U * (Uᵀ * A * Aᵀ * U)⁻¹) *ᵥ (Uᵀ *ᵥ rPrev) = craigCoeff β₁ α β idx • V.col idx := by
  intro idx rPrev; set L := lowerBidiag α β; set ζ := craigCoeff β₁ α β
  have hUtr : Uᵀ *ᵥ rPrev = (α idx * ζ idx) • Pi.single idx 1 := by
    dsimp only [rPrev]; split_ifs with hk2
    · rw [mulVec_smul, ← mulVec_single_one U idx, mulVec_mulVec, hGK.transpose_U_mul_self,
        one_mulVec]
      have hsucc : ζ idx = -(β ⟨k - 2, by omega⟩ / α idx) * ζ ⟨k - 2, by omega⟩ := by
        dsimp only [ζ]
        rw [show idx = ⟨(k - 2) + 1, by omega⟩ from Fin.ext (by dsimp [idx]; omega),
          craigCoeff_succ (by omega)]
      have hαlast := hα idx
      rw [show -(ζ ⟨k - 2, by omega⟩ * β ⟨k - 2, by omega⟩) = α idx * ζ idx by
        rw [hsucc]; field_simp]
    · obtain rfl : k = 1 := by omega
      rw [show idx = ⟨0, hk⟩ from rfl, ← hGK.smul_col_zero hk, mulVec_smul,
        ← mulVec_single_one U ⟨0, hk⟩, mulVec_mulVec, hGK.transpose_U_mul_self, one_mulVec,
        show β₁ = α ⟨0, hk⟩ * ζ ⟨0, hk⟩ by
          dsimp only [ζ]; rw [craigCoeff_zero hk, mul_div_cancel₀ _ (hα ⟨0, hk⟩)]]
  have hLt_det : IsUnit Lᵀ.det := by
    rw [det_transpose, ← isUnit_iff_isUnit_det]
    exact isUnit_lowerBidiag_iff.mpr fun i ↦ (hα i).isUnit
  have hmat : Aᵀ * U * (Uᵀ * A * Aᵀ * U)⁻¹ = V * L⁻¹ := by
    rw [show Aᵀ * U = V * Lᵀ from hGK.transpose_A_mul_U, hGK.gram_eq,
      show (lowerBidiag α β * (lowerBidiag α β)ᵀ)⁻¹ = Lᵀ⁻¹ * L⁻¹ from mul_inv_rev L Lᵀ]
    calc V * Lᵀ * (Lᵀ⁻¹ * L⁻¹) = V * (Lᵀ * Lᵀ⁻¹) * L⁻¹ := by simp only [Matrix.mul_assoc]
      _ = V * L⁻¹ := by rw [mul_nonsing_inv _ hLt_det, Matrix.mul_one]
  rw [hUtr, hmat, mulVec_smul, ← mulVec_mulVec,
    lowerBidiag_inv_mulVec_single_last hk α β hα, mulVec_smul, mulVec_single_one, smul_smul]
  have hαlast := hα idx
  rw [show α idx * ζ idx * (α idx)⁻¹ = ζ idx by field_simp]

/-- Invertible right-scaling invariance of the projected normal-equation update: if `IsUnit D` and
`IsUnit (Uᵀ * A * Aᵀ * U)`, then for `S = U * D` we have `IsUnit (Sᵀ * A * Aᵀ * S)` and
`(Aᵀ * S * (Sᵀ * A * Aᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ r) = (Aᵀ * U * (Uᵀ * A * Aᵀ * U)⁻¹) *ᵥ (Uᵀ *ᵥ r)`. -/
theorem projected_update_mul_right_of_isUnit {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (D : Matrix (Fin k) (Fin k) ℝ) (hD : IsUnit D) (hG : IsUnit (Uᵀ * A * Aᵀ * U)) :
    let S := U * D
    IsUnit (Sᵀ * A * Aᵀ * S) ∧ ∀ r : Fin m → ℝ,
      (Aᵀ * S * (Sᵀ * A * Aᵀ * S)⁻¹) *ᵥ (Sᵀ *ᵥ r) =
        (Aᵀ * U * (Uᵀ * A * Aᵀ * U)⁻¹) *ᵥ (Uᵀ *ᵥ r) := by
  intro S; set G := Uᵀ * A * Aᵀ * U
  have hSG : Sᵀ * A * Aᵀ * S = Dᵀ * G * D := by
    dsimp only [S, G]; rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have hDt : IsUnit Dᵀ := by
    rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  refine ⟨hSG ▸ (hDt.mul hG).mul hD, fun r ↦ ?_⟩
  have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det _).mp hD
  have hDtdet : IsUnit Dᵀ.det := (isUnit_iff_isUnit_det _).mp hDt
  have hSinv : (Sᵀ * A * Aᵀ * S)⁻¹ = D⁻¹ * G⁻¹ * Dᵀ⁻¹ := by
    rw [hSG, mul_inv_rev (Dᵀ * G) D, mul_inv_rev Dᵀ G, Matrix.mul_assoc]
  have hcancel : Aᵀ * S * (Sᵀ * A * Aᵀ * S)⁻¹ * Sᵀ = Aᵀ * U * G⁻¹ * Uᵀ := by
    rw [hSinv]; dsimp only [S]; rw [transpose_mul]
    calc Aᵀ * (U * D) * (D⁻¹ * G⁻¹ * Dᵀ⁻¹) * (Dᵀ * Uᵀ)
        = Aᵀ * U * (D * D⁻¹) * G⁻¹ * (Dᵀ⁻¹ * Dᵀ) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * U * G⁻¹ * Uᵀ := by
          rw [mul_nonsing_inv _ hDdet, nonsing_inv_mul _ hDtdet, Matrix.mul_one, Matrix.mul_one]
  rw [mulVec_mulVec, mulVec_mulVec, hcancel]

end CraigMethod

/-! ### 5. Concrete two-dimensional positive and negative witnesses -/

section Witnesses

/-- Explicit `2 × 2` positive and negative witnesses for `Matrix.IsGolubKahanBidiag`:
(1) a nontrivial `2 × 2` lower bidiagonal system with nonzero subdiagonal and nonzero diagonal
entries satisfying `IsGolubKahanBidiag` whose Craig iterate solves `A *ᵥ x = r₀` with nontrivial
coefficients, and (2) a `2 × 2` tuple violating `IsGolubKahanBidiag`. -/
theorem exists_isGolubKahanBidiag_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (r₀ : Fin 2 → ℝ) (U V : Matrix (Fin 2) (Fin 2) ℝ)
        (α : Fin 2 → ℝ) (β₁ : ℝ) (β : Fin (2 - 1) → ℝ) (βNext : ℝ) (uNext : Fin 2 → ℝ),
      IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext ∧
      (∀ i, α i ≠ 0) ∧ β 0 ≠ 0 ∧ craigCoeff β₁ α β 1 ≠ 0 ∧ A *ᵥ craigIterate 0 V β₁ α β = r₀) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (r₀ : Fin 2 → ℝ) (U V : Matrix (Fin 2) (Fin 2) ℝ)
        (α : Fin 2 → ℝ) (β₁ : ℝ) (β : Fin (2 - 1) → ℝ) (βNext : ℝ) (uNext : Fin 2 → ℝ),
      ¬ IsGolubKahanBidiag A r₀ U V α β₁ β βNext uNext) := by
  let α : Fin 2 → ℝ := ![1, 2]; let β : Fin (2 - 1) → ℝ := ![1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := lowerBidiag α β; let r₀ : Fin 2 → ℝ := ![2, 0]
  have hα : ∀ i : Fin 2, α i ≠ 0 := fun i ↦ by fin_cases i <;> simp [α]
  have hGK : IsGolubKahanBidiag A r₀ 1 1 α 2 β 0 0 :=
    ⟨by simp, by simp, fun _ ↦ by ext i; fin_cases i <;> simp [r₀], by simp, by simp [A],
      by simp [A]⟩
  refine ⟨⟨A, r₀, 1, 1, α, 2, β, 0, 0, hGK, hα, by simp [β], ?_, ?_⟩,
    ⟨A, r₀, 0, 1, α, 2, β, 0, 0, fun h ↦ ?_⟩⟩
  · rw [show (1 : Fin 2) = ⟨0 + 1, by decide⟩ from rfl, craigCoeff_succ (by decide),
      craigCoeff_zero (by decide)]; simp [α, β]
  · have hGK0 : IsGolubKahanBidiag A (r₀ - A *ᵥ 0) 1 1 α 2 β 0 0 := by
      simpa only [mulVec_zero, sub_zero] using hGK
    have hres := craigIterate_residual (by decide : 0 < 2) hGK0 hα
    rwa [mul_zero, neg_zero, zero_smul, sub_eq_zero, eq_comm] at hres
  · have h0 := Matrix.ext_iff.mpr h.transpose_U_mul_self 0 0; norm_num at h0

end Witnesses

end Matrix
