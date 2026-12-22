module

public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Delta-Regular Matrices and Scaled Lattice Integrality

This module develops the theory of rational and integral $\Delta$-regular matrices (Appa and
Kotnyek, 2004) and minimal $\Delta$-regularity:

- **$\Delta$-regularity and minimal $\Delta$-regularity**: `Matrix.IsDeltaRegular Δ A` states that
  `0 < Δ` and for every non-singular square submatrix `R` of `A : Matrix m n ℚ`, the scaled inverse
  `Δ • R⁻¹` has integer entries. `Matrix.IsMinimalDeltaRegular Δ A` characterizes the least
  positive integer `Δ` for which `A` is `Δ`-regular (`Matrix.minDeltaRegular A`).
- **Algebraic closure operations**: positive integer scaling `s * Δ`, submatrices, transposition,
  negation, negated row stacking, integer-matrix identity row extensions, scalar multiplication by
  `c > 0`, and dividing a row or column by `d > 0`.
- **Total unimodularity equivalence**: a rational totally unimodular matrix is `1`-regular, and
  an integer matrix `A : Matrix m n ℤ` satisfies `(A.map Int.cast).IsDeltaRegular 1` if and only
  if `A.IsTotallyUnimodular`.
- **Scaled lattice $\frac{1}{\Delta}\mathbb{Z}^n$ and extreme points**: for a $\Delta$-regular
  integer matrix `A : Matrix m n ℤ` and integer right-hand side `b : m → ℤ`, every extreme point
  of `{x : n → ℝ | b ≤ A *ᵥ x ∧ 0 ≤ x}` lies in `scaledIntPoints Δ n`, and split-cut inequalities
  `u ⬝ᵥ x > γ` round sharply to `u ⬝ᵥ x ≥ (⌊Δ * γ⌋ + 1) / Δ`.
- **Determinantal lower and upper bounds**: lower bound by the least common multiple of the
  nonzero entries of `A`, upper bound by any multiple of all non-singular submatrix determinants,
  Hadamard row-norm bound `Matrix.hadamardDeltaBound A`, and non-square row-norm power bound.

## Main declarations

- `Matrix.IsDeltaRegular`, `Matrix.IsMinimalDeltaRegular`, `Matrix.minDeltaRegular`:
  $\Delta$-regular and minimal $\Delta$-regular matrices.
- `Matrix.IsDeltaRegular.mul`, `Matrix.IsDeltaRegular.submatrix`,
  `Matrix.transpose_isDeltaRegular_iff`, `Matrix.neg_isDeltaRegular_iff`,
  `Matrix.IsDeltaRegular.fromRows_neg_one_int`, `Matrix.IsDeltaRegular.fromRows_one_int`,
  `Matrix.IsDeltaRegular.smul_nat`, `Matrix.IsDeltaRegular.div_row_nat`,
  `Matrix.IsDeltaRegular.div_col_nat`: closure operations.
- `Matrix.int_isDeltaRegular_one_iff_isTotallyUnimodular`: equivalence between `1`-regularity and
  total unimodularity for integer matrices.
- `Pi.scaledIntPoints`, `Pi.scaledIntPoints_dotProduct_gt_iff`,
  `Pi.scaledIntPoints_dotProduct_ge_iff`, `Pi.scaledIntPoints_dotProduct_lt_iff`: scaled integer
  grid $\frac{1}{\Delta}\mathbb{Z}^n$ and split-cut rounding equivalences.
- `Matrix.IsDeltaRegular.extremePoints_nonnegHalfspace_subset_scaledIntPoints`: extreme points of
  `{x | b ≤ A *ᵥ x ∧ 0 ≤ x}` belong to `Pi.scaledIntPoints Δ n`.
- `Matrix.lcmNonzeroNatAbs`, `Matrix.lcmNonzeroNatAbs_le_of_isDeltaRegular`,
  `Matrix.isDeltaRegular_of_submatrix_det_dvd`, `Matrix.hadamardDeltaBound`,
  `Matrix.isDeltaRegular_hadamardDeltaBound`: lower and upper bounds on minimal $\Delta$-regularity.

## References

* Katrin Halbig, Timm Oertel, Dieter Weninger, *Exact Decomposition Branching exploiting Lattice
  Structures*, arXiv:2410.22147 (2024) (source licensed under CC BY 4.0).
-/

public section

open Matrix

namespace Matrix

/-- A rational matrix `A : Matrix m n ℚ` is `Δ`-regular (`Δ : ℕ`) if `0 < Δ` and for every
non-singular square submatrix `R` of `A`, every entry of `Δ • R⁻¹` is an integer. -/
def IsDeltaRegular {m n : Type*} (Δ : ℕ) (A : Matrix m n ℚ) : Prop :=
  0 < Δ ∧ ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
    IsUnit (A.submatrix r c).det →
    ∀ i j : Fin k, ∃ z : ℤ, (z : ℚ) = (Δ : ℚ) * (A.submatrix r c)⁻¹ i j

lemma isDeltaRegular_def {m n : Type*} (Δ : ℕ) (A : Matrix m n ℚ) :
    A.IsDeltaRegular Δ = (0 < Δ ∧ ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
      IsUnit (A.submatrix r c).det →
      ∀ i j : Fin k, ∃ z : ℤ, (z : ℚ) = (Δ : ℚ) * (A.submatrix r c)⁻¹ i j) := by
  rfl

lemma isDeltaRegular_iff {m n : Type*} {Δ : ℕ} {A : Matrix m n ℚ} :
    A.IsDeltaRegular Δ ↔ 0 < Δ ∧ ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
      IsUnit (A.submatrix r c).det →
      ∀ i j : Fin k, ∃ z : ℤ, (z : ℚ) = (Δ : ℚ) * (A.submatrix r c)⁻¹ i j :=
  Iff.rfl

/-- Positivity of `Δ` for any `Δ`-regular matrix. -/
theorem IsDeltaRegular.pos {m n : Type*} {Δ : ℕ} {A : Matrix m n ℚ}
    (hA : A.IsDeltaRegular Δ) : 0 < Δ :=
  hA.1

/-- Positive integer multiples of `Δ` preserve `Δ`-regularity. -/
theorem IsDeltaRegular.mul {m n : Type*} {Δ s : ℕ} {A : Matrix m n ℚ}
    (hA : A.IsDeltaRegular Δ) (hs : 0 < s) : A.IsDeltaRegular (s * Δ) := by
  refine ⟨Nat.mul_pos hs hA.1, fun k r c hdet i j ↦ ?_⟩
  obtain ⟨z, hz⟩ := hA.2 k r c hdet i j
  refine ⟨(s : ℤ) * z, ?_⟩
  push_cast
  rw [hz]
  ring

/-- Submatrices of a `Δ`-regular matrix are `Δ`-regular. -/
theorem IsDeltaRegular.submatrix {m n m' n' : Type*} {Δ : ℕ} {A : Matrix m n ℚ}
    (hA : A.IsDeltaRegular Δ) (f : m' → m) (g : n' → n) :
    (A.submatrix f g).IsDeltaRegular Δ := by
  refine ⟨hA.1, fun k r c hdet i j ↦ ?_⟩
  have hsub : (A.submatrix f g).submatrix r c = A.submatrix (f ∘ r) (g ∘ c) := by
    ext a b
    rfl
  rw [hsub] at hdet ⊢
  exact hA.2 k (f ∘ r) (g ∘ c) hdet i j

/-- A rational matrix `A` is minimal `Δ`-regular if it is `Δ`-regular and there is no `s < Δ`
for which `A` is `s`-regular. -/
def IsMinimalDeltaRegular {m n : Type*} (Δ : ℕ) (A : Matrix m n ℚ) : Prop :=
  A.IsDeltaRegular Δ ∧ ∀ s : ℕ, s < Δ → ¬ A.IsDeltaRegular s

lemma isMinimalDeltaRegular_def {m n : Type*} (Δ : ℕ) (A : Matrix m n ℚ) :
    A.IsMinimalDeltaRegular Δ = (A.IsDeltaRegular Δ ∧ ∀ s : ℕ, s < Δ → ¬ A.IsDeltaRegular s) := by
  rfl

lemma isMinimalDeltaRegular_iff {m n : Type*} {Δ : ℕ} {A : Matrix m n ℚ} :
    A.IsMinimalDeltaRegular Δ ↔ A.IsDeltaRegular Δ ∧ ∀ s : ℕ, s < Δ → ¬ A.IsDeltaRegular s :=
  Iff.rfl

/-- Uniqueness of minimal `Δ`-regularity. -/
theorem IsMinimalDeltaRegular.unique {m n : Type*} {Δ₁ Δ₂ : ℕ} {A : Matrix m n ℚ}
    (h₁ : A.IsMinimalDeltaRegular Δ₁) (h₂ : A.IsMinimalDeltaRegular Δ₂) : Δ₁ = Δ₂ := by
  rcases lt_trichotomy Δ₁ Δ₂ with hlt | heq | hgt
  · exact False.elim (h₂.2 Δ₁ hlt h₁.1)
  · exact heq
  · exact False.elim (h₁.2 Δ₂ hgt h₂.1)

/-- Minimal `Δ`-regularity is a lower bound on every `Δ'` for which `A` is `Δ'`-regular. -/
theorem IsMinimalDeltaRegular.le_of_isDeltaRegular {m n : Type*} {Δ Δ' : ℕ} {A : Matrix m n ℚ}
    (hmin : A.IsMinimalDeltaRegular Δ) (hΔ' : A.IsDeltaRegular Δ') : Δ ≤ Δ' := by
  by_contra hlt
  exact hmin.2 Δ' (Nat.lt_of_not_ge hlt) hΔ'

/-- The minimal `Δ`-regularity of a rational matrix `A`, defined via `Nat.find` when `A` is
`Δ`-regular for at least one `Δ : ℕ`, and `0` otherwise. -/
noncomputable def minDeltaRegular {m n : Type*} (A : Matrix m n ℚ) : ℕ := by
  classical
  exact if h : ∃ Δ : ℕ, A.IsDeltaRegular Δ then Nat.find h else 0

/-- `minDeltaRegular A` satisfies `IsMinimalDeltaRegular` whenever `A` admits a `Δ`-regularity. -/
theorem isMinimalDeltaRegular_minDeltaRegular {m n : Type*} {A : Matrix m n ℚ}
    (h : ∃ Δ : ℕ, A.IsDeltaRegular Δ) : A.IsMinimalDeltaRegular A.minDeltaRegular := by
  classical
  unfold minDeltaRegular
  split_ifs
  exact ⟨Nat.find_spec h, fun s hs ↦ Nat.find_min h hs⟩

/-- `minDeltaRegular A` is at most any `Δ` for which `A` is `Δ`-regular. -/
theorem minDeltaRegular_le {m n : Type*} {Δ : ℕ} {A : Matrix m n ℚ}
    (hΔ : A.IsDeltaRegular Δ) : A.minDeltaRegular ≤ Δ :=
  (isMinimalDeltaRegular_minDeltaRegular ⟨Δ, hΔ⟩).le_of_isDeltaRegular hΔ

/-- Transposition preserves `Δ`-regularity. -/
theorem IsDeltaRegular.transpose {m n : Type*} {Δ : ℕ} {A : Matrix m n ℚ}
    (hA : A.IsDeltaRegular Δ) : Aᵀ.IsDeltaRegular Δ := by
  refine ⟨hA.1, fun k r c hdet i j ↦ ?_⟩
  have hsub : Aᵀ.submatrix r c = (A.submatrix c r)ᵀ := by
    ext a b
    rfl
  rw [hsub, det_transpose] at hdet
  rw [hsub, ← transpose_nonsing_inv, transpose_apply]
  exact hA.2 k c r hdet j i

/-- A rational matrix is `Δ`-regular if and only if its transpose is `Δ`-regular. -/
@[simp]
theorem transpose_isDeltaRegular_iff {m n : Type*} {Δ : ℕ} (A : Matrix m n ℚ) :
    Aᵀ.IsDeltaRegular Δ ↔ A.IsDeltaRegular Δ :=
  ⟨fun h ↦ by simpa using h.transpose, IsDeltaRegular.transpose⟩

/-- Reindexing rows and columns preserves `Δ`-regularity. -/
theorem IsDeltaRegular.reindex {m n m' n' : Type*} {Δ : ℕ} {A : Matrix m n ℚ}
    (em : m ≃ m') (en : n ≃ n') (hA : A.IsDeltaRegular Δ) :
    (A.reindex em en).IsDeltaRegular Δ := by
  have hsub : A.reindex em en = A.submatrix em.symm en.symm := by
    ext i j
    rfl
  rw [hsub]
  exact hA.submatrix em.symm en.symm

/-- Reindexing rows and columns by equivalences preserves `Δ`-regularity in both directions. -/
theorem reindex_isDeltaRegular_iff {m n m' n' : Type*} {Δ : ℕ} (A : Matrix m n ℚ)
    (em : m ≃ m') (en : n ≃ n') :
    (A.reindex em en).IsDeltaRegular Δ ↔ A.IsDeltaRegular Δ :=
  ⟨fun h ↦ by simpa using h.reindex em.symm en.symm, IsDeltaRegular.reindex em en⟩

/-- Matrix negation preserves `Δ`-regularity. -/
theorem IsDeltaRegular.neg {m n : Type*} {Δ : ℕ} {A : Matrix m n ℚ}
    (hA : A.IsDeltaRegular Δ) : (-A).IsDeltaRegular Δ := by
  refine ⟨hA.1, fun k r c hdet i j ↦ ?_⟩
  let R := A.submatrix r c
  have hsub : (-A).submatrix r c = -R := by
    ext a b
    rfl
  rw [hsub, det_neg] at hdet
  have hdet' : IsUnit R.det :=
    IsUnit.mk0 _ (right_ne_zero_of_mul hdet.ne_zero)
  have hinv : ((-A).submatrix r c)⁻¹ i j = -(R⁻¹ i j) := by
    have h1 : (-R)⁻¹ = -R⁻¹ := by
      apply inv_eq_right_inv
      rw [neg_mul_neg, mul_nonsing_inv _ hdet']
    rw [hsub, h1]
    rfl
  rw [hinv, mul_neg]
  obtain ⟨z, hz⟩ := hA.2 k r c hdet' i j
  exact ⟨-z, by push_cast; rw [hz]⟩

/-- A rational matrix is `Δ`-regular if and only if its negation is `Δ`-regular. -/
@[simp]
theorem neg_isDeltaRegular_iff {m n : Type*} {Δ : ℕ} (A : Matrix m n ℚ) :
    (-A).IsDeltaRegular Δ ↔ A.IsDeltaRegular Δ :=
  ⟨fun h ↦ by simpa using h.neg, IsDeltaRegular.neg⟩

/-- Any matrix with an empty row index type is `Δ`-regular for `0 < Δ`. -/
theorem emptyRows_isDeltaRegular {m n : Type*} [IsEmpty m] {Δ : ℕ} (hΔ : 0 < Δ)
    (A : Matrix m n ℚ) : A.IsDeltaRegular Δ :=
  ⟨hΔ, fun _ r _ _ i _ ↦ False.elim (IsEmpty.false (r i))⟩

/-- Any matrix with an empty column index type is `Δ`-regular for `0 < Δ`. -/
theorem emptyCols_isDeltaRegular {m n : Type*} [IsEmpty n] {Δ : ℕ} (hΔ : 0 < Δ)
    (A : Matrix m n ℚ) : A.IsDeltaRegular Δ :=
  ⟨hΔ, fun _ _ c _ _ j ↦ False.elim (IsEmpty.false (c j))⟩

/-- The zero matrix is `Δ`-regular for every `0 < Δ`. -/
theorem zero_isDeltaRegular {m n : Type*} {Δ : ℕ} (hΔ : 0 < Δ) :
    (0 : Matrix m n ℚ).IsDeltaRegular Δ := by
  refine ⟨hΔ, fun k r c hdet i _ ↦ ?_⟩
  cases k with
  | zero => exact Fin.elim0 i
  | succ k' =>
    have hsub : (0 : Matrix m n ℚ).submatrix r c = 0 := by ext a b; rfl
    rw [hsub, det_zero] at hdet
    exact False.elim (not_isUnit_zero hdet)

/-- A totally unimodular rational matrix is `1`-regular. -/
theorem IsTotallyUnimodular.isDeltaRegular_one {m n : Type*} {A : Matrix m n ℚ}
    (hA : A.IsTotallyUnimodular) : A.IsDeltaRegular 1 := by
  refine ⟨Nat.one_pos, fun k r c hdet i j ↦ ?_⟩
  let R := A.submatrix r c
  have hR_tu : R.IsTotallyUnimodular := hA.submatrix r c
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype R).mp hR_tu (Fin k) id id
  rw [submatrix_id_id] at hs
  have hdet_ne : R.det ≠ 0 := hdet.ne_zero
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, SignType.coe_zero] at hs
    exact hdet_ne hs.symm
  have hR_int : ∀ a b : Fin k, ∃ z : ℤ, (z : ℚ) = R a b := by
    intro a b
    obtain ⟨sab, hsab⟩ := hR_tu.apply a b
    refine ⟨sab.cast, ?_⟩
    simpa using hsab
  choose Z hZ using hR_int
  let R_ℤ : Matrix (Fin k) (Fin k) ℤ := of Z
  have hR_eq : R = (Int.castRingHom ℚ).mapMatrix R_ℤ := by
    ext a b
    exact (hZ a b).symm
  have hadj : R * (Int.castRingHom ℚ).mapMatrix R_ℤ.adjugate =
      R.det • (1 : Matrix (Fin k) (Fin k) ℚ) := by
    rw [hR_eq, RingHom.map_adjugate, mul_adjugate]
  have hR_inv : R⁻¹ = (s.cast : ℚ) • (Int.castRingHom ℚ).mapMatrix R_ℤ.adjugate := by
    apply inv_eq_right_inv
    rw [Matrix.mul_smul, hadj, smul_smul, ← hs]
    have hss : (s.cast : ℚ) * (s.cast : ℚ) = 1 := by
      cases s with
      | zero => exact False.elim (hs_ne rfl)
      | pos => simp
      | neg => simp
    rw [hss, one_smul]
  refine ⟨s.cast * R_ℤ.adjugate i j, ?_⟩
  have hij := congrFun (congrFun hR_inv i) j
  change (↑(s.cast * R_ℤ.adjugate i j) : ℚ) = (1 : ℚ) * R⁻¹ i j
  rw [one_mul, hij]
  simp

/-- An integer matrix `A : Matrix m n ℤ` is `1`-regular if and only if `A` is totally
unimodular. -/
theorem int_isDeltaRegular_one_iff_isTotallyUnimodular {m n : Type*} (A : Matrix m n ℤ) :
    (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 1 ↔ A.IsTotallyUnimodular := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.map (Int.castRingHom ℚ)).isDeltaRegular_one⟩
  rw [isTotallyUnimodular_iff]
  intro k r c
  let R_ℤ : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
  let R_ℚ : Matrix (Fin k) (Fin k) ℚ := (A.map (Int.cast : ℤ → ℚ)).submatrix r c
  have hR_eq : R_ℚ = (Int.castRingHom ℚ).mapMatrix R_ℤ := by
    ext i j
    rfl
  by_cases hdet : R_ℤ.det = 0
  · exact ⟨0, by simpa using hdet.symm⟩
  · have hdet_ℚ : IsUnit R_ℚ.det := by
      have hdet_cast : R_ℚ.det = (R_ℤ.det : ℚ) := by
        rw [hR_eq, ← RingHom.map_det]
        rfl
      rw [hdet_cast]
      exact IsUnit.mk0 _ (Int.cast_ne_zero.mpr hdet)
    choose Z hZ using h.2 k r c hdet_ℚ
    let Z_mat : Matrix (Fin k) (Fin k) ℤ := of Z
    have hinv_eq : R_ℚ⁻¹ = (Int.castRingHom ℚ).mapMatrix Z_mat := by
      ext i j
      simpa [Z_mat] using (hZ i j).symm
    have hmul_ℚ : (Int.castRingHom ℚ).mapMatrix (R_ℤ * Z_mat) = 1 := by
      rw [map_mul, ← hR_eq, ← hinv_eq]
      exact mul_nonsing_inv R_ℚ hdet_ℚ
    have hmul : R_ℤ * Z_mat = 1 := by
      ext i j
      have hij := congrFun (congrFun hmul_ℚ i) j
      change (((R_ℤ * Z_mat) i j : ℤ) : ℚ) = if i = j then 1 else 0 at hij
      change (R_ℤ * Z_mat) i j = if i = j then 1 else 0
      split_ifs at hij ⊢ <;> exact_mod_cast hij
    have hdet_mul : R_ℤ.det * Z_mat.det = 1 := by
      rw [← det_mul, hmul, det_one]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨1, by simpa using h1.symm⟩
    · exact ⟨-1, by simpa using h1.symm⟩

/-- The identity matrix is `Δ`-regular for every `0 < Δ`. -/
theorem one_isDeltaRegular {n : Type*} [DecidableEq n] {Δ : ℕ} (hΔ : 0 < Δ) :
    (1 : Matrix n n ℚ).IsDeltaRegular Δ := by
  simpa using (one_isTotallyUnimodular (n := n) (R := ℚ)).isDeltaRegular_one.mul hΔ

/-- Multiplying a `Δ`-regular matrix by a positive integer `c` yields a `(c * Δ)`-regular
matrix. -/
theorem IsDeltaRegular.smul_nat {m n : Type*} {Δ c : ℕ} {A : Matrix m n ℚ}
    (hA : A.IsDeltaRegular Δ) (hc : 0 < c) :
    ((c : ℚ) • A).IsDeltaRegular (c * Δ) := by
  refine ⟨Nat.mul_pos hc hA.1, fun k r c' hdet i j ↦ ?_⟩
  have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  let R := A.submatrix r c'
  have hsub : ((c : ℚ) • A).submatrix r c' = (c : ℚ) • R := by
    ext a b
    rfl
  rw [hsub, det_smul] at hdet
  have hdet' : IsUnit R.det := by
    have hne : (c : ℚ) ^ Fintype.card (Fin k) * R.det ≠ 0 := hdet.ne_zero
    exact IsUnit.mk0 _ (right_ne_zero_of_mul hne)
  have hinv : (((c : ℚ) • A).submatrix r c')⁻¹ i j = (c : ℚ)⁻¹ * R⁻¹ i j := by
    have h1 : ((c : ℚ) • R)⁻¹ = (c : ℚ)⁻¹ • R⁻¹ := by
      apply inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul,
        mul_nonsing_inv _ hdet']
    rw [hsub, h1]
    rfl
  obtain ⟨z, hz⟩ := hA.2 k r c' hdet' i j
  refine ⟨z, ?_⟩
  rw [hinv, Nat.cast_mul, hz]
  have hcalc : (c : ℚ) * (Δ : ℚ) * ((c : ℚ)⁻¹ * R⁻¹ i j) =
      ((c : ℚ) * (c : ℚ)⁻¹) * ((Δ : ℚ) * R⁻¹ i j) := by ring
  rw [hcalc, mul_inv_cancel₀ hc_ne, one_mul]

/-- Dividing row `i₀` of a `Δ`-regular matrix `B` by a positive integer `d` preserves
`Δ`-regularity. -/
theorem IsDeltaRegular.div_row_nat {m n : Type*} {Δ d : ℕ} {A B : Matrix m n ℚ}
    (hB : B.IsDeltaRegular Δ) (hd : 0 < d) (i₀ : m)
    (hrow : ∀ i j, (i = i₀ → (d : ℚ) * A i j = B i j) ∧ (i ≠ i₀ → A i j = B i j)) :
    A.IsDeltaRegular Δ := by
  classical
  refine ⟨hB.1, fun k r c hdet i j ↦ ?_⟩
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  by_cases hi₀ : ∃ p : Fin k, r p = i₀
  · obtain ⟨p, hp⟩ := hi₀
    have hp_uniq : ∀ q : Fin k, r q = i₀ → q = p := by
      intro q hq
      by_contra hne
      apply hdet.ne_zero
      apply det_zero_of_row_eq hne
      ext col
      have h1 := (hrow (r q) (c col)).1 hq
      have h2 := (hrow (r p) (c col)).1 hp
      have hbq : B (r q) (c col) = B (r p) (c col) := by rw [hq, hp]
      exact mul_left_cancel₀ hd_ne ((h1.trans hbq).trans h2.symm)
    let w : Fin k → ℚ := Function.update 1 p (d : ℚ)
    have hRB_eq : B.submatrix r c = diagonal w * A.submatrix r c := by
      ext a b
      rw [submatrix_apply, diagonal_mul]
      by_cases hap : a = p
      · subst hap
        have h1 := (hrow (r a) (c b)).1 hp
        simpa [w] using h1.symm
      · have hra : r a ≠ i₀ := fun h ↦ hap (hp_uniq a h)
        have h1 := (hrow (r a) (c b)).2 hra
        simpa [w, hap] using h1.symm
    have hdetB : IsUnit (B.submatrix r c).det := by
      rw [hRB_eq, det_mul, det_diagonal]
      refine IsUnit.mul ?_ hdet
      rw [Finset.prod_eq_single p]
      · simpa [w] using IsUnit.mk0 (d : ℚ) hd_ne
      · intro q _ hqp
        simp [w, hqp]
      · intro hp_mem
        exact False.elim (hp_mem (Finset.mem_univ p))
    have hw_diag : diagonal w⁻¹ * diagonal w = (1 : Matrix (Fin k) (Fin k) ℚ) := by
      rw [diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab
        by_cases hap : a = p
        · subst hap
          simp [w, inv_mul_cancel₀ hd_ne]
        · simp [w, hap]
      · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
    have hinv_eq : (A.submatrix r c)⁻¹ = (B.submatrix r c)⁻¹ * diagonal w := by
      apply inv_eq_right_inv
      calc
        A.submatrix r c * ((B.submatrix r c)⁻¹ * diagonal w)
            = (1 : Matrix (Fin k) (Fin k) ℚ) * A.submatrix r c * (B.submatrix r c)⁻¹ *
                diagonal w := by simp [Matrix.mul_assoc]
        _ = diagonal w⁻¹ * diagonal w * A.submatrix r c * (B.submatrix r c)⁻¹ * diagonal w := by
          rw [hw_diag]
        _ = diagonal w⁻¹ * (B.submatrix r c * (B.submatrix r c)⁻¹) * diagonal w := by
          rw [Matrix.mul_assoc (diagonal w⁻¹) (diagonal w), ← hRB_eq,
            Matrix.mul_assoc (diagonal w⁻¹)]
        _ = diagonal w⁻¹ * diagonal w := by
          rw [mul_nonsing_inv _ hdetB, Matrix.mul_one]
        _ = 1 := hw_diag
    obtain ⟨z, hz⟩ := hB.2 k r c hdetB i j
    rw [hinv_eq, mul_diagonal]
    by_cases hjp : j = p
    · subst hjp
      refine ⟨z * d, ?_⟩
      simp only [w, Function.update_self]
      push_cast
      rw [hz]
      ring
    · refine ⟨z, ?_⟩
      simp only [w, Function.update_of_ne hjp, Pi.one_apply, mul_one, hz]
  · push Not at hi₀
    have hsub_eq : A.submatrix r c = B.submatrix r c := by
      ext a b
      exact (hrow (r a) (c b)).2 (hi₀ a)
    rw [hsub_eq] at hdet ⊢
    exact hB.2 k r c hdet i j

/-- Dividing column `j₀` of a `Δ`-regular matrix `B` by a positive integer `d` preserves
`Δ`-regularity. -/
theorem IsDeltaRegular.div_col_nat {m n : Type*} {Δ d : ℕ} {A B : Matrix m n ℚ}
    (hB : B.IsDeltaRegular Δ) (hd : 0 < d) (j₀ : n)
    (hcol : ∀ i j, (j = j₀ → (d : ℚ) * A i j = B i j) ∧ (j ≠ j₀ → A i j = B i j)) :
    A.IsDeltaRegular Δ := by
  rw [← transpose_isDeltaRegular_iff]
  exact hB.transpose.div_row_nat hd j₀ fun j i ↦ hcol i j

/-- Stacking a rational matrix with its own negation preserves `Δ`-regularity. -/
theorem IsDeltaRegular.fromRows_neg_self {m n : Type*} {Δ : ℕ} {A : Matrix m n ℚ}
    (hA : A.IsDeltaRegular Δ) : (fromRows A (-A)).IsDeltaRegular Δ := by
  refine ⟨hA.1, fun k r c hdet i j ↦ ?_⟩
  let r' : Fin k → m := fun a ↦ match r a with | Sum.inl idx => idx | Sum.inr idx => idx
  let s : Fin k → ℚ := fun a ↦ match r a with | Sum.inl _ => 1 | Sum.inr _ => -1
  have hsub : (fromRows A (-A)).submatrix r c = diagonal s * A.submatrix r' c := by
    ext a b
    rw [submatrix_apply, diagonal_mul]
    cases hr : r a with
    | inl idx => simp [r', s, hr]
    | inr idx => simp [r', s, hr]
  have hdet' : IsUnit (A.submatrix r' c).det := by
    rw [hsub, det_mul] at hdet
    exact IsUnit.mk0 _ (right_ne_zero_of_mul hdet.ne_zero)
  have hs_sq : diagonal s * diagonal s = (1 : Matrix (Fin k) (Fin k) ℚ) := by
    rw [diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      cases hr : r a <;> simp [s, hr]
    · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
  have hinv : ((fromRows A (-A)).submatrix r c)⁻¹ = (A.submatrix r' c)⁻¹ * diagonal s := by
    apply inv_eq_right_inv
    rw [hsub, Matrix.mul_assoc, ← Matrix.mul_assoc (A.submatrix r' c),
      mul_nonsing_inv _ hdet', Matrix.one_mul, hs_sq]
  obtain ⟨z, hz⟩ := hA.2 k r' c hdet' i j
  rw [hinv, mul_diagonal]
  cases hr : r j with
  | inl idx => exact ⟨z, by simp [s, hr, hz]⟩
  | inr idx => exact ⟨-z, by simp [s, hr, hz]⟩

/-- Stacking an integer matrix `A : Matrix m n ℤ` with `-1 : Matrix n n ℤ` preserves
`Δ`-regularity. -/
theorem IsDeltaRegular.fromRows_neg_one_int {m n : Type*} [DecidableEq n] {Δ : ℕ}
    {A : Matrix m n ℤ} (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) :
    ((fromRows A (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ := by
  classical
  have h_ind : ∀ k : ℕ, ∀ (r : Fin k → m ⊕ n) (c : Fin k → n),
      IsUnit (((fromRows A (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℚ)).submatrix r c).det →
      ∀ i j : Fin k, ∃ z : ℤ, (z : ℚ) = (Δ : ℚ) *
        (((fromRows A (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℚ)).submatrix r c)⁻¹ i j := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ i _
      exact Fin.elim0 i
    | succ k ih =>
      intro r c hdet i j
      let M : Matrix (m ⊕ n) n ℚ := (fromRows A (-(1 : Matrix n n ℤ))).map Int.cast
      let R : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := M.submatrix r c
      change IsUnit R.det at hdet
      by_cases hex : ∃ (a : Fin (k + 1)) (u : n), r a = Sum.inr u
      · obtain ⟨a, u, ha⟩ := hex
        have hu_col : ∃ b : Fin (k + 1), c b = u := by
          by_contra hno
          push Not at hno
          apply hdet.ne_zero
          apply det_eq_zero_of_row_eq_zero a
          intro b
          have hne : u ≠ c b := (hno b).symm
          simp [R, M, ha, hne]
        obtain ⟨b, hb⟩ := hu_col
        have hb_uniq : ∀ b' : Fin (k + 1), b' ≠ b → c b' ≠ u := by
          intro b' hb' hcu
          apply hdet.ne_zero
          apply det_zero_of_column_eq hb'
          intro a'
          simp [R, M, hcu, hb]
        let σ_r : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 a
        let σ_c : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 b
        let P_r : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
          (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ).submatrix σ_r id
        let P_c : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
          (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ).submatrix id σ_c
        have hPr_sq : P_r * P_r = 1 := by
          ext x y
          change ∑ z, P_r x z * P_r z y = if x = y then 1 else 0
          rw [Fintype.sum_eq_single (σ_r x)]
          · have h1 : P_r x (σ_r x) = 1 := by
              change (if σ_r x = σ_r x then (1 : ℚ) else 0) = 1
              simp
            have h2 : P_r (σ_r x) y = if x = y then 1 else 0 := by
              change (if σ_r (σ_r x) = y then (1 : ℚ) else 0) = if x = y then 1 else 0
              simp [σ_r]
            rw [h1, one_mul, h2]
          · intro z hz
            have hne : σ_r x ≠ z := hz.symm
            have h0 : P_r x z = 0 := by
              change (if σ_r x = z then (1 : ℚ) else 0) = 0
              simp [hne]
            rw [h0, zero_mul]
        have hPc_sq : P_c * P_c = 1 := by
          ext x y
          change ∑ z, P_c x z * P_c z y = if x = y then 1 else 0
          rw [Fintype.sum_eq_single (σ_c y)]
          · have h1 : P_c (σ_c y) y = 1 := by
              change (if σ_c y = σ_c y then (1 : ℚ) else 0) = 1
              simp
            have h2 : P_c x (σ_c y) = if x = y then 1 else 0 := by
              change (if x = σ_c (σ_c y) then (1 : ℚ) else 0) = if x = y then 1 else 0
              simp [σ_c]
            rw [h1, mul_one, h2]
          · intro z hz
            have h0 : P_c z y = 0 := by
              change (if z = σ_c y then (1 : ℚ) else 0) = 0
              simp [hz]
            rw [h0, mul_zero]
        let R_perm : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := P_r * R * P_c
        have hR_perm_apply (x y : Fin (k + 1)) : R_perm x y = R (σ_r x) (σ_c y) := by
          change ∑ z, (∑ w, P_r x w * R w z) * P_c z y = R (σ_r x) (σ_c y)
          rw [Finset.sum_eq_single (σ_c y)]
          · have hpc : P_c (σ_c y) y = 1 := by
              change (if σ_c y = σ_c y then (1 : ℚ) else 0) = 1
              simp
            rw [hpc, mul_one, Finset.sum_eq_single (σ_r x)]
            · have hpr : P_r x (σ_r x) = 1 := by
                change (if σ_r x = σ_r x then (1 : ℚ) else 0) = 1
                simp
              rw [hpr, one_mul]
            · intro z _ hz
              have hne : σ_r x ≠ z := hz.symm
              have h0 : P_r x z = 0 := by
                change (if σ_r x = z then (1 : ℚ) else 0) = 0
                simp [hne]
              rw [h0, zero_mul]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          · intro z _ hz
            have h0 : P_c z y = 0 := by
              change (if z = σ_c y then (1 : ℚ) else 0) = 0
              simp [hz]
            rw [h0, mul_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        have hR_perm_det : IsUnit R_perm.det := by
          have h1 : IsUnit P_r.det := by
            have hd : P_r.det * P_r.det = 1 := by rw [← det_mul, hPr_sq, det_one]
            exact IsUnit.mk0 _ (left_ne_zero_of_mul_eq_one hd)
          have h2 : IsUnit P_c.det := by
            have hd : P_c.det * P_c.det = 1 := by rw [← det_mul, hPc_sq, det_one]
            exact IsUnit.mk0 _ (left_ne_zero_of_mul_eq_one hd)
          rw [det_mul, det_mul]
          exact (h1.mul hdet).mul h2
        let e_split : Unit ⊕ Fin k ≃ Fin (k + 1) :=
          { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
            invFun := Fin.cases (Sum.inl ()) Sum.inr
            left_inv := fun x ↦ by rcases x with ⟨⟩ | x <;> simp
            right_inv := fun x ↦ by refine Fin.cases ?_ ?_ x <;> simp }
        let r' : Fin k → m ⊕ n := fun x ↦ r (σ_r x.succ)
        let c' : Fin k → n := fun y ↦ c (σ_c y.succ)
        let R₀ : Matrix (Fin k) (Fin k) ℚ := M.submatrix r' c'
        let v_col : Matrix (Fin k) Unit ℚ := of fun x _ ↦ R (σ_r x.succ) b
        have hR_perm_row0 (y : Fin k) : R_perm 0 y.succ = 0 := by
          rw [hR_perm_apply]
          have hσr0 : σ_r 0 = a := Equiv.swap_apply_left 0 a
          have hσcy_ne : σ_c y.succ ≠ b := by
            intro heq
            have h1 : σ_c (σ_c y.succ) = σ_c b := congrArg σ_c heq
            simp only [σ_c, Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
            exact Fin.succ_ne_zero y h1
          have hcy_ne : u ≠ c (σ_c y.succ) := (hb_uniq _ hσcy_ne).symm
          simp [R, M, hσr0, ha, hcy_ne]
        have hR_perm_00 : R_perm 0 0 = -1 := by
          rw [hR_perm_apply]
          have hσr0 : σ_r 0 = a := Equiv.swap_apply_left 0 a
          have hσc0 : σ_c 0 = b := Equiv.swap_apply_left 0 b
          simp [R, M, hσr0, hσc0, ha, hb]
        let B_blk : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℚ :=
          fromBlocks (-1) 0 v_col R₀
        have hB_eq : R_perm.reindex e_split.symm e_split.symm = B_blk := by
          ext (⟨⟩ | x) (⟨⟩ | y)
          · simpa [e_split, B_blk] using hR_perm_00
          · simpa [e_split, B_blk] using hR_perm_row0 y
          · simp [e_split, B_blk, v_col, hR_perm_apply, σ_c]
          · simp [e_split, B_blk, R₀, R, r', c', hR_perm_apply]
        have hR₀_det : IsUnit R₀.det := by
          have hB_det : IsUnit B_blk.det := by
            rw [← hB_eq, det_reindex_self]
            exact hR_perm_det
          have hB_det_eq : B_blk.det = (-1 : Matrix Unit Unit ℚ).det * R₀.det :=
            det_fromBlocks_zero₁₂ (-1) v_col R₀
          rw [hB_det_eq] at hB_det
          exact IsUnit.mk0 _ (right_ne_zero_of_mul hB_det.ne_zero)
        have hB_inv : B_blk⁻¹ = fromBlocks (-1) 0 (R₀⁻¹ * v_col) R₀⁻¹ := by
          apply inv_eq_right_inv
          simp only [B_blk, fromBlocks_multiply]
          have h12 : (-1 : Matrix Unit Unit ℚ) * (0 : Matrix Unit (Fin k) ℚ) +
              (0 : Matrix Unit (Fin k) ℚ) * R₀⁻¹ = 0 := by simp
          have h21 : v_col * (-1 : Matrix Unit Unit ℚ) + R₀ * (R₀⁻¹ * v_col) = 0 := by
            rw [← Matrix.mul_assoc, mul_nonsing_inv _ hR₀_det, Matrix.one_mul,
              Matrix.mul_neg, Matrix.mul_one, neg_add_cancel]
          have h11 : (-1 : Matrix Unit Unit ℚ) * (-1 : Matrix Unit Unit ℚ) +
              (0 : Matrix Unit (Fin k) ℚ) * (R₀⁻¹ * v_col) = 1 := by simp
          have h22 : v_col * (0 : Matrix Unit (Fin k) ℚ) + R₀ * R₀⁻¹ = 1 := by
            rw [Matrix.mul_zero, zero_add, mul_nonsing_inv _ hR₀_det]
          rw [h11, h12, h21, h22, fromBlocks_one]
        have hR₀_inv_int := ih r' c' hR₀_det
        have hv_int : ∀ x : Fin k, ∃ z : ℤ, (z : ℚ) = v_col x () := by
          intro x
          refine ⟨fromRows A (-(1 : Matrix n n ℤ)) (r (σ_r x.succ)) (c b), ?_⟩
          simp [v_col, R, M]
        choose zv hzv using hv_int
        have hB_inv_int : ∀ p q : Unit ⊕ Fin k, ∃ z : ℤ, (z : ℚ) = (Δ : ℚ) * B_blk⁻¹ p q := by
          intro p q
          rw [hB_inv]
          rcases p with ⟨⟩ | x <;> rcases q with ⟨⟩ | y
          · exact ⟨-(Δ : ℤ), by simp⟩
          · exact ⟨0, by simp⟩
          · choose Z₀ hZ₀ using hR₀_inv_int
            refine ⟨∑ l : Fin k, Z₀ x l * zv l, ?_⟩
            change (↑(∑ l : Fin k, Z₀ x l * zv l) : ℚ) =
              (Δ : ℚ) * ∑ l : Fin k, R₀⁻¹ x l * v_col l ()
            rw [Finset.mul_sum]
            push_cast
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hZ₀ x l, hzv l]
            ring
          · exact hR₀_inv_int x y
        have hR_perm_inv : R_perm⁻¹ = B_blk⁻¹.reindex e_split e_split := by
          apply inv_eq_right_inv
          have hRe : R_perm = B_blk.reindex e_split e_split := by
            rw [← hB_eq]
            ext x y
            simp
          have hB_det : IsUnit B_blk.det := by
            rw [← hB_eq, det_reindex_self]
            exact hR_perm_det
          rw [hRe]
          ext x y
          have hmul := congrFun (congrFun (mul_nonsing_inv B_blk hB_det)
            (e_split.symm x)) (e_split.symm y)
          change ∑ l : Fin (k + 1), B_blk (e_split.symm x) (e_split.symm l) *
            B_blk⁻¹ (e_split.symm l) (e_split.symm y) = if x = y then 1 else 0
          have hsum : ∑ l : Fin (k + 1), B_blk (e_split.symm x) (e_split.symm l) *
              B_blk⁻¹ (e_split.symm l) (e_split.symm y) =
              ∑ l' : Unit ⊕ Fin k, B_blk (e_split.symm x) l' * B_blk⁻¹ l' (e_split.symm y) :=
            Fintype.sum_equiv e_split.symm _ _ fun _ ↦ rfl
          change ∑ l' : Unit ⊕ Fin k, B_blk (e_split.symm x) l' *
            B_blk⁻¹ l' (e_split.symm y) = if e_split.symm x = e_split.symm y then 1 else 0
            at hmul
          rw [hsum, hmul]
          simp [e_split.symm.injective.eq_iff]
        have hR_inv : R⁻¹ = P_c * R_perm⁻¹ * P_r := by
          apply inv_eq_right_inv
          calc
            R * (P_c * R_perm⁻¹ * P_r)
                = P_r * P_r * R * P_c * R_perm⁻¹ * P_r := by
                  rw [hPr_sq, Matrix.one_mul]
                  simp only [Matrix.mul_assoc]
            _ = P_r * (P_r * R * P_c * R_perm⁻¹) * P_r := by simp only [Matrix.mul_assoc]
            _ = P_r * 1 * P_r := by
                  change P_r * (R_perm * R_perm⁻¹) * P_r
                      = P_r * 1 * P_r
                  rw [mul_nonsing_inv _ hR_perm_det]
            _ = 1 := by rw [Matrix.mul_one, hPr_sq]
        have hR_inv_apply : R⁻¹ i j = R_perm⁻¹ (σ_c i) (σ_r j) := by
          have hinv1 := congrFun (congrFun hR_inv i) j
          rw [hinv1]
          change ∑ z, (∑ w, P_c i w * R_perm⁻¹ w z) * P_r z j = R_perm⁻¹ (σ_c i) (σ_r j)
          rw [Finset.sum_eq_single (σ_r j)]
          · have hpr : P_r (σ_r j) j = 1 := by
              change (if σ_r (σ_r j) = j then (1 : ℚ) else 0) = 1
              simp [σ_r]
            rw [hpr, mul_one, Finset.sum_eq_single (σ_c i)]
            · have hpc : P_c i (σ_c i) = 1 := by
                change (if i = σ_c (σ_c i) then (1 : ℚ) else 0) = 1
                simp [σ_c]
              rw [hpc, one_mul]
            · intro z _ hz
              have hne : i ≠ σ_c z := by
                intro heq
                apply hz
                have h1 := congrArg σ_c heq
                simpa [σ_c] using h1.symm
              have hpc0 : P_c i z = 0 := by
                change (if i = σ_c z then (1 : ℚ) else 0) = 0
                simp [hne]
              rw [hpc0, zero_mul]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          · intro z _ hz
            have hne : σ_r z ≠ j := by
              intro heq
              apply hz
              have h1 := congrArg σ_r heq
              simpa [σ_r] using h1
            have hpr0 : P_r z j = 0 := by
              change (if σ_r z = j then (1 : ℚ) else 0) = 0
              simp [hne]
            rw [hpr0, mul_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        change ∃ z : ℤ, (z : ℚ) = (Δ : ℚ) * R⁻¹ i j
        rw [hR_inv_apply, hR_perm_inv, reindex_apply]
        exact hB_inv_int (e_split.symm (σ_c i)) (e_split.symm (σ_r j))
      · push Not at hex
        have hex_inl : ∀ a : Fin (k + 1), ∃ idx : m, r a = Sum.inl idx := by
          intro a
          cases hr : r a with
          | inl idx => exact ⟨idx, rfl⟩
          | inr u => exact False.elim (hex a u hr)
        choose r₀ hr₀_spec using hex_inl
        have hr₀ : R = (A.map Int.cast).submatrix r₀ c := by
          ext a b
          simp [R, M, hr₀_spec a]
        rw [hr₀] at hdet
        have hinv_eq : R⁻¹ = ((A.map Int.cast).submatrix r₀ c)⁻¹ := by rw [hr₀]
        change ∃ z : ℤ, (z : ℚ) = (Δ : ℚ) * R⁻¹ i j
        rw [hinv_eq]
        exact hA.2 (k + 1) r₀ c hdet i j
  exact ⟨hA.1, h_ind⟩

/-- Stacking `1 : Matrix n n ℤ` below an integer matrix `A : Matrix m n ℤ` preserves
`Δ`-regularity. -/
theorem IsDeltaRegular.fromRows_one_int {m n : Type*} [DecidableEq n] {Δ : ℕ}
    {A : Matrix m n ℤ} (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) :
    ((fromRows A (1 : Matrix n n ℤ)).map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ := by
  have hneg := hA.fromRows_neg_one_int
  refine ⟨hneg.1, fun k r c hdet i j ↦ ?_⟩
  let s : Fin k → ℚ := fun a ↦ match r a with | Sum.inl _ => 1 | Sum.inr _ => -1
  let M_pos := (fromRows A (1 : Matrix n n ℤ)).map (Int.cast : ℤ → ℚ)
  let M_neg := (fromRows A (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℚ)
  have hsub : M_pos.submatrix r c = diagonal s * M_neg.submatrix r c := by
    ext a b
    rw [submatrix_apply, diagonal_mul]
    cases hr : r a with
    | inl idx => simp [M_pos, M_neg, s, hr]
    | inr idx => simp [M_pos, M_neg, s, hr]
  have hdet' : IsUnit (M_neg.submatrix r c).det := by
    change IsUnit (M_pos.submatrix r c).det at hdet
    rw [hsub, det_mul] at hdet
    exact IsUnit.mk0 _ (right_ne_zero_of_mul hdet.ne_zero)
  have hs_sq : diagonal s * diagonal s = (1 : Matrix (Fin k) (Fin k) ℚ) := by
    rw [diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab
      cases hr : r a <;> simp [s, hr]
    · simp [diagonal_apply_ne _ hab, one_apply_ne hab]
  have hinv : (M_pos.submatrix r c)⁻¹ = (M_neg.submatrix r c)⁻¹ * diagonal s := by
    apply inv_eq_right_inv
    rw [hsub, Matrix.mul_assoc, ← Matrix.mul_assoc (M_neg.submatrix r c),
      mul_nonsing_inv _ hdet', Matrix.one_mul, hs_sq]
  obtain ⟨z, hz⟩ := hneg.2 k r c hdet' i j
  change (z : ℚ) = (Δ : ℚ) * (M_neg.submatrix r c)⁻¹ i j at hz
  change ∃ z : ℤ, (z : ℚ) = (Δ : ℚ) * (M_pos.submatrix r c)⁻¹ i j
  rw [hinv, mul_diagonal]
  cases hr : r j with
  | inl idx => exact ⟨z, by simp [s, hr, hz]⟩
  | inr idx => exact ⟨-z, by simp [s, hr, hz]⟩

end Matrix

namespace Pi

/-- The scaled integer grid $\Lambda_\Delta = \frac{1}{\Delta} \mathbb{Z}^n \subseteq \mathbb{R}^n$
consisting of vectors `x` such that `(Δ : ℝ) * x i` is an integer for every coordinate `i`. -/
def scaledIntPoints (Δ : ℕ) (n : Type*) : Set (n → ℝ) :=
  {x | ∀ i, ∃ z : ℤ, (z : ℝ) = (Δ : ℝ) * x i}

lemma scaledIntPoints_def (Δ : ℕ) (n : Type*) :
    scaledIntPoints Δ n = {x | ∀ i, ∃ z : ℤ, (z : ℝ) = (Δ : ℝ) * x i} := by
  rfl

@[simp]
lemma mem_scaledIntPoints_iff {Δ : ℕ} {n : Type*} {x : n → ℝ} :
    x ∈ scaledIntPoints Δ n ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = (Δ : ℝ) * x i :=
  Iff.rfl

/-- For `Δ = 1`, the scaled lattice `scaledIntPoints 1 n` equals `intPoints n`. -/
@[simp]
theorem scaledIntPoints_one_eq_intPoints (n : Type*) :
    scaledIntPoints 1 n = intPoints n := by
  ext x
  rw [mem_scaledIntPoints_iff, mem_intPoints_iff]
  simp

/-- Every integer vector belongs to the scaled lattice `scaledIntPoints Δ n`. -/
theorem intPoints_subset_scaledIntPoints (Δ : ℕ) (n : Type*) :
    intPoints n ⊆ scaledIntPoints Δ n := by
  intro x hx i
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hx i
  refine ⟨(Δ : ℤ) * z, ?_⟩
  push_cast
  rw [hz]

/-- Any integer linear functional takes values in $\frac{1}{\Delta}\mathbb{Z}$ on
`scaledIntPoints Δ n`. -/
theorem scaledIntPoints_dotProduct_mem_int {Δ : ℕ} {n : Type*} [Fintype n]
    {x : n → ℝ} (hx : x ∈ scaledIntPoints Δ n) (u : n → ℤ) :
    ∃ z : ℤ, (z : ℝ) = (Δ : ℝ) * ((fun i ↦ (u i : ℝ)) ⬝ᵥ x) := by
  choose f hf using hx
  refine ⟨∑ i : n, u i * f i, ?_⟩
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hf i]
  ring

/-- Split-cut rounding for non-strict lower bounds on $\Lambda_\Delta$: if `0 < Δ` and
`x ∈ scaledIntPoints Δ n`, then `u ⬝ᵥ x ≥ γ` is equivalent to `u ⬝ᵥ x ≥ ⌈Δ * γ⌉ / Δ`. -/
theorem scaledIntPoints_dotProduct_ge_iff {Δ : ℕ} (hΔ : 0 < Δ) {n : Type*} [Fintype n]
    {x : n → ℝ} (hx : x ∈ scaledIntPoints Δ n) (u : n → ℤ) (γ : ℝ) :
    γ ≤ (fun i ↦ (u i : ℝ)) ⬝ᵥ x ↔ (⌈(Δ : ℝ) * γ⌉ : ℝ) / (Δ : ℝ) ≤ (fun i ↦ (u i : ℝ)) ⬝ᵥ x := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  obtain ⟨z, hz⟩ := scaledIntPoints_dotProduct_mem_int hx u
  rw [div_le_iff₀ hΔ_pos, mul_comm _ (Δ : ℝ), ← hz, Int.cast_le, Int.ceil_le, hz]
  exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hΔ_pos.le,
    fun h ↦ le_of_mul_le_mul_left h hΔ_pos⟩

/-- Split-cut rounding for strict lower bounds on $\Lambda_\Delta$: if `0 < Δ` and
`x ∈ scaledIntPoints Δ n`, then `u ⬝ᵥ x > γ` is equivalent to `u ⬝ᵥ x ≥ (⌊Δ * γ⌋ + 1) / Δ`. -/
theorem scaledIntPoints_dotProduct_gt_iff {Δ : ℕ} (hΔ : 0 < Δ) {n : Type*} [Fintype n]
    {x : n → ℝ} (hx : x ∈ scaledIntPoints Δ n) (u : n → ℤ) (γ : ℝ) :
    γ < (fun i ↦ (u i : ℝ)) ⬝ᵥ x ↔
      ((⌊(Δ : ℝ) * γ⌋ + 1 : ℤ) : ℝ) / (Δ : ℝ) ≤ (fun i ↦ (u i : ℝ)) ⬝ᵥ x := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  obtain ⟨z, hz⟩ := scaledIntPoints_dotProduct_mem_int hx u
  rw [div_le_iff₀ hΔ_pos, mul_comm _ (Δ : ℝ), ← hz, Int.cast_le, Int.add_one_le_iff,
    Int.floor_lt, hz]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hΔ_pos,
    fun h ↦ lt_of_mul_lt_mul_left h hΔ_pos.le⟩

/-- Split-cut rounding for strict upper bounds on $\Lambda_\Delta$: if `0 < Δ` and
`x ∈ scaledIntPoints Δ n`, then `u ⬝ᵥ x < γ` is equivalent to `u ⬝ᵥ x ≤ (⌈Δ * γ⌉ - 1) / Δ`. -/
theorem scaledIntPoints_dotProduct_lt_iff {Δ : ℕ} (hΔ : 0 < Δ) {n : Type*} [Fintype n]
    {x : n → ℝ} (hx : x ∈ scaledIntPoints Δ n) (u : n → ℤ) (γ : ℝ) :
    (fun i ↦ (u i : ℝ)) ⬝ᵥ x < γ ↔
      (fun i ↦ (u i : ℝ)) ⬝ᵥ x ≤ ((⌈(Δ : ℝ) * γ⌉ - 1 : ℤ) : ℝ) / (Δ : ℝ) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  obtain ⟨z, hz⟩ := scaledIntPoints_dotProduct_mem_int hx u
  rw [le_div_iff₀ hΔ_pos, mul_comm _ (Δ : ℝ), ← hz, Int.cast_le, Int.le_sub_one_iff,
    Int.lt_ceil, hz]
  exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hΔ_pos,
    fun h ↦ lt_of_mul_lt_mul_left h hΔ_pos.le⟩

end Pi

namespace Matrix

/-- **Appa–Kotnyek extreme-point lattice containment.** If `A : Matrix m n ℤ` is `Δ`-regular
over finite index types `m` and `n`, then for every integer vector `b : m → ℤ`, every extreme
point of `{x : n → ℝ | (∀ i, (b i : ℝ) ≤ (A.map Int.cast *ᵥ x) i) ∧ ∀ j, 0 ≤ x j}` lies in
`Pi.scaledIntPoints Δ n`. -/
theorem IsDeltaRegular.extremePoints_nonnegHalfspace_subset_scaledIntPoints
    {m n : Type*} [Finite m] [Fintype n] {Δ : ℕ} {A : Matrix m n ℤ}
    (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) (b : m → ℤ) :
    Set.extremePoints ℝ
      {x : n → ℝ | (∀ i, (b i : ℝ) ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i) ∧ ∀ j, 0 ≤ x j} ⊆
      Pi.scaledIntPoints Δ n := by
  intro x hx
  classical
  let M : Matrix (m ⊕ n) n ℤ := fromRows (-A) (-(1 : Matrix n n ℤ))
  let rhs : m ⊕ n → ℤ := Sum.elim (-b) 0
  have hM_reg : (M.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ := by
    have hneg : ((-A).map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ := by
      have hcast : (-A).map (Int.cast : ℤ → ℚ) = -(A.map (Int.cast : ℤ → ℚ)) := by
        ext i j
        simp
      rw [hcast]
      exact hA.neg
    exact hneg.fromRows_neg_one_int
  have hP_eq :
      {x : n → ℝ | (∀ i, (b i : ℝ) ≤ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) i) ∧ ∀ j, 0 ≤ x j} =
      (M.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun k ↦ (rhs k : ℝ)) := by
    ext y
    rw [Set.mem_ofPred_eq, mem_halfspacePolyhedron_iff, Pi.le_def]
    have hmul_inl (i : m) : ((M.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inl i) =
        -((A.map (Int.cast : ℤ → ℝ)) *ᵥ y) i := by
      simp [M, mulVec, dotProduct]
    have hmul_inr (j : n) : ((M.map (Int.cast : ℤ → ℝ)) *ᵥ y) (Sum.inr j) = -y j := by
      simp [M, mulVec, dotProduct, Matrix.one_apply, apply_ite]
    constructor
    · rintro ⟨h1, h2⟩ (i | j)
      · rw [hmul_inl]
        have hrhs : (rhs (Sum.inl i) : ℝ) = -(b i : ℝ) := by simp [rhs]
        rw [hrhs]
        exact neg_le_neg (h1 i)
      · rw [hmul_inr]
        have hrhs : (rhs (Sum.inr j) : ℝ) = 0 := by simp [rhs]
        rw [hrhs]
        exact neg_nonpos.mpr (h2 j)
    · intro h
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := h (Sum.inl i)
        have hrhs : (rhs (Sum.inl i) : ℝ) = -(b i : ℝ) := by simp [rhs]
        rw [hmul_inl, hrhs] at hi
        exact neg_le_neg_iff.mp hi
      · have hj := h (Sum.inr j)
        have hrhs : (rhs (Sum.inr j) : ℝ) = 0 := by simp [rhs]
        rw [hmul_inr, hrhs] at hj
        exact neg_nonpos.mp hj
  rw [hP_eq] at hx
  let M_ℝ : Matrix (m ⊕ n) n ℝ := M.map (Int.cast : ℤ → ℝ)
  let rhs_ℝ : m ⊕ n → ℝ := fun k ↦ (rhs k : ℝ)
  obtain ⟨-, hker⟩ := mem_extremePoints_halfspacePolyhedron_iff.mp hx
  let I := {k : m ⊕ n // (M_ℝ *ᵥ x) k = rhs_ℝ k}
  let v : I → (n → ℝ) := fun k ↦ M_ℝ k.val
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_contra hlt
    obtain ⟨φ, hφ_ne, hφ_bot⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hlt) inferInstance
    let w : n → ℝ := fun j ↦ φ (Pi.single j 1)
    have hdot (u : n → ℝ) : u ⬝ᵥ w = φ u := by
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp only [dotProduct, w, map_sum, map_smul, smul_eq_mul]
    have hw_zero : w = 0 := hker w fun k hk ↦ by
      change M_ℝ k ⬝ᵥ w = 0
      rw [hdot (M_ℝ k)]
      have hmem : v ⟨k, hk⟩ ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      exact (Submodule.mem_bot ℝ).mp (hφ_bot ▸ Submodule.mem_map_of_mem hmem)
    refine hφ_ne (LinearMap.ext fun u ↦ ?_)
    rw [LinearMap.zero_apply, ← hdot u, hw_zero, dotProduct_zero]
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ v
  rw [hspan_v] at hspan_a
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  let b_κ : Module.Basis κ ℝ (n → ℝ) := Module.Basis.mk hli_a hspan_a.ge
  have hcard : Fintype.card n = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis (Pi.basisFun ℝ n), Module.finrank_eq_card_basis b_κ]
  let e : n ≃ κ := Fintype.equivOfCardEq hcard
  let b_n : Module.Basis n ℝ (n → ℝ) := b_κ.reindex e.symm
  let f : n → m ⊕ n := fun k ↦ (a (e k)).val
  have hf_act (k : n) : (M_ℝ *ᵥ x) (f k) = (rhs (f k) : ℝ) := (a (e k)).property
  have hb_n_apply (k : n) : b_n k = M_ℝ (f k) := by
    simp [b_n, b_κ, v, f]
  let B : Matrix n n ℤ := M.submatrix f id
  let B_ℝ : Matrix n n ℝ := B.map (Int.cast : ℤ → ℝ)
  let C : Matrix n n ℝ := of fun r k ↦ b_n.repr (Pi.single r 1) k
  have hCB : C * B_ℝ = 1 := by
    refine Matrix.ext fun r j ↦ ?_
    have hsum := congrFun (b_n.sum_repr (Pi.single r 1)) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_n_apply, M_ℝ, map_apply,
      Pi.single_apply] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [C, B_ℝ, B, of_apply, map_apply, submatrix_apply, id_eq, eq_comm] using hsum
  have hdet_ne : B.det ≠ 0 := by
    intro hdet0
    have hdet_real : B_ℝ.det = (B.det : ℝ) := by
      simpa [B_ℝ] using ((Int.castRingHom ℝ).map_det B).symm
    have h1 : (1 : ℝ) = C.det * B_ℝ.det := by
      rw [← det_one (n := n), ← hCB, det_mul]
    rw [hdet_real, hdet0, Int.cast_zero, mul_zero] at h1
    exact one_ne_zero h1
  let e_fin : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let B_ℚ : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℚ :=
    (M.map (Int.cast : ℤ → ℚ)).submatrix (f ∘ e_fin) e_fin
  have hB_ℚ_eq : B_ℚ = ((Int.castRingHom ℚ).mapMatrix B).reindex e_fin.symm e_fin.symm := by
    ext i j
    rfl
  have hB_ℚ_det : IsUnit B_ℚ.det := by
    rw [hB_ℚ_eq, det_reindex_self, ← RingHom.map_det]
    exact IsUnit.mk0 _ (Int.cast_ne_zero.mpr hdet_ne)
  choose Z_fin hZ_fin using hM_reg.2 (Fintype.card n) (f ∘ e_fin) e_fin hB_ℚ_det
  let Z : Matrix n n ℤ := of fun r k ↦ Z_fin (e_fin.symm r) (e_fin.symm k)
  have hZB_ℤ : Z * B = (Δ : ℤ) • (1 : Matrix n n ℤ) := by
    ext r j
    change ∑ k : n, Z r k * B k j = (Δ : ℤ) * (if r = j then 1 else 0)
    have hmul_fin := congrFun (congrFun (nonsing_inv_mul B_ℚ hB_ℚ_det) (e_fin.symm r))
      (e_fin.symm j)
    change ∑ l : Fin (Fintype.card n), B_ℚ⁻¹ (e_fin.symm r) l * B_ℚ l (e_fin.symm j) =
      if e_fin.symm r = e_fin.symm j then 1 else 0 at hmul_fin
    have hsum_ℚ : ((∑ k : n, Z r k * B k j : ℤ) : ℚ) =
        (Δ : ℚ) * ∑ l : Fin (Fintype.card n), B_ℚ⁻¹ (e_fin.symm r) l * B_ℚ l (e_fin.symm j) := by
      push_cast
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv e_fin.symm _ _ fun k ↦ ?_
      simp only [Z, of_apply]
      rw [hZ_fin (e_fin.symm r) (e_fin.symm k)]
      have hBkj : (B k j : ℚ) = B_ℚ (e_fin.symm k) (e_fin.symm j) := by
        simp [B_ℚ, B]
      rw [hBkj]
      ring
    rw [hmul_fin] at hsum_ℚ
    by_cases hrj : r = j
    · subst hrj
      simp only [↓reduceIte, mul_one] at hsum_ℚ ⊢
      exact_mod_cast hsum_ℚ
    · have hne : e_fin.symm r ≠ e_fin.symm j := fun h ↦ hrj (e_fin.symm.injective h)
      simp only [hne, hrj, ↓reduceIte, mul_zero] at hsum_ℚ ⊢
      exact_mod_cast hsum_ℚ
  let z : n → ℤ := Z *ᵥ fun k ↦ rhs (f k)
  have hZ_ℝ : (Z.map (Int.cast : ℤ → ℝ)) * B_ℝ = (Δ : ℝ) • (1 : Matrix n n ℝ) := by
    ext r j
    have hrj := congrFun (congrFun hZB_ℤ r) j
    change ∑ k : n, (Z r k : ℝ) * (B k j : ℝ) = (Δ : ℝ) * (if r = j then 1 else 0)
    change ∑ k : n, Z r k * B k j = (Δ : ℤ) * (if r = j then 1 else 0) at hrj
    split_ifs at hrj ⊢ <;> exact_mod_cast hrj
  have hBx_eq : B_ℝ *ᵥ x = fun k ↦ (rhs (f k) : ℝ) := by
    ext k
    have hk := hf_act k
    simpa [B_ℝ, B, M_ℝ, mulVec, dotProduct] using hk
  have hmul_vec : (Z.map (Int.cast : ℤ → ℝ)) *ᵥ (B_ℝ *ᵥ x) = (Δ : ℝ) • x := by
    rw [mulVec_mulVec, hZ_ℝ, smul_mulVec, one_mulVec]
  rw [hBx_eq] at hmul_vec
  intro j
  refine ⟨z j, ?_⟩
  have hj := congrFun hmul_vec j
  simpa [z, mulVec, dotProduct] using hj

/-- **Lower bound on `Δ`-regularity.** For an integer matrix `A : Matrix m n ℤ`, the absolute
value `(A i j).natAbs` of every nonzero entry divides every `Δ` for which `A` is `Δ`-regular. -/
theorem natAbs_entry_dvd_of_isDeltaRegular {m n : Type*} {Δ : ℕ} {A : Matrix m n ℤ}
    (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) {i : m} {j : n} (hij : A i j ≠ 0) :
    (A i j).natAbs ∣ Δ := by
  let r : Fin 1 → m := fun _ ↦ i
  let c : Fin 1 → n := fun _ ↦ j
  let R : Matrix (Fin 1) (Fin 1) ℚ := (A.map (Int.cast : ℤ → ℚ)).submatrix r c
  have hdet : IsUnit R.det := by
    rw [det_fin_one]
    exact IsUnit.mk0 _ (Int.cast_ne_zero.mpr hij)
  obtain ⟨z, hz⟩ := hA.2 1 r c hdet 0 0
  have hinv : R⁻¹ 0 0 = ((A i j : ℚ))⁻¹ := by
    have hmul : (R * R⁻¹) 0 0 = 1 := by
      rw [mul_nonsing_inv _ hdet, one_apply_eq]
    change ∑ l : Fin 1, R 0 l * R⁻¹ l 0 = 1 at hmul
    rw [Finset.univ_unique, Finset.sum_singleton] at hmul
    have hdefault : (default : Fin 1) = 0 := rfl
    rw [hdefault] at hmul
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  change (z : ℚ) = (Δ : ℚ) * R⁻¹ 0 0 at hz
  rw [hinv] at hz
  have hzd : (z : ℚ) * (A i j : ℚ) = (Δ : ℚ) := by
    rw [hz, mul_assoc, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hij), mul_one]
  have hzd_int : z * A i j = (Δ : ℤ) := by
    exact_mod_cast hzd
  have hdvd_int : A i j ∣ (Δ : ℤ) := ⟨z, by linarith⟩
  exact Int.natAbs_dvd_natAbs.mpr hdvd_int

/-- Least common multiple of the absolute values of all nonzero entries of an integer matrix
(equal to `1` when all entries vanish). -/
def lcmNonzeroNatAbs {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) : ℕ :=
  Finset.univ.lcm fun p : m × n ↦ if A p.1 p.2 = 0 then 1 else (A p.1 p.2).natAbs

lemma lcmNonzeroNatAbs_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    A.lcmNonzeroNatAbs =
      Finset.univ.lcm fun p : m × n ↦ if A p.1 p.2 = 0 then 1 else (A p.1 p.2).natAbs := by
  rfl

/-- `lcmNonzeroNatAbs A` is strictly positive for any integer matrix. -/
theorem lcmNonzeroNatAbs_pos {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    0 < A.lcmNonzeroNatAbs := by
  rw [lcmNonzeroNatAbs_def, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro p _
  split_ifs with h
  · exact Nat.one_ne_zero
  · exact Int.natAbs_ne_zero.mpr h

/-- Every nonzero entry of `A` divides `A.lcmNonzeroNatAbs`. -/
theorem natAbs_entry_dvd_lcmNonzeroNatAbs {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) {i : m} {j : n} (hij : A i j ≠ 0) :
    (A i j).natAbs ∣ A.lcmNonzeroNatAbs := by
  have hdvd := Finset.dvd_lcm
    (f := fun p : m × n ↦ if A p.1 p.2 = 0 then 1 else (A p.1 p.2).natAbs)
    (Finset.mem_univ (i, j))
  simpa [lcmNonzeroNatAbs_def, hij] using hdvd

/-- `lcmNonzeroNatAbs A` divides every `Δ` for which `A` is `Δ`-regular. -/
theorem lcmNonzeroNatAbs_dvd_of_isDeltaRegular {m n : Type*} [Fintype m] [Fintype n]
    {Δ : ℕ} {A : Matrix m n ℤ} (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) :
    A.lcmNonzeroNatAbs ∣ Δ := by
  rw [lcmNonzeroNatAbs_def, Finset.lcm_dvd_iff]
  intro p _
  split_ifs with h
  · exact one_dvd Δ
  · exact natAbs_entry_dvd_of_isDeltaRegular hA h

/-- **Lower bound on minimal `Δ`-regularity.** For any integer matrix `A`, `A.lcmNonzeroNatAbs`
is at most every `Δ` for which `A` is `Δ`-regular. -/
theorem lcmNonzeroNatAbs_le_of_isDeltaRegular {m n : Type*} [Fintype m] [Fintype n]
    {Δ : ℕ} {A : Matrix m n ℤ} (hA : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular Δ) :
    A.lcmNonzeroNatAbs ≤ Δ :=
  Nat.le_of_dvd hA.pos (lcmNonzeroNatAbs_dvd_of_isDeltaRegular hA)

/-- Any integer matrix `A : Matrix m n ℤ` is `D`-regular whenever `0 < D` and the determinant
of every non-singular square submatrix of `A` divides `D`. -/
theorem isDeltaRegular_of_submatrix_det_dvd {m n : Type*} {D : ℕ} (hD : 0 < D)
    (A : Matrix m n ℤ)
    (hdvd : ∀ (k : ℕ) (r : Fin k → m) (c : Fin k → n),
      (A.submatrix r c).det ≠ 0 → (A.submatrix r c).det.natAbs ∣ D) :
    (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular D := by
  refine ⟨hD, fun k r c hdet i j ↦ ?_⟩
  let R_ℤ : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
  let R_ℚ : Matrix (Fin k) (Fin k) ℚ := (A.map (Int.cast : ℤ → ℚ)).submatrix r c
  have hR_eq : R_ℚ = (Int.castRingHom ℚ).mapMatrix R_ℤ := by
    ext a b
    rfl
  have hdet_ne : R_ℤ.det ≠ 0 := by
    intro h0
    apply hdet.ne_zero
    change R_ℚ.det = 0
    rw [hR_eq, ← RingHom.map_det, h0, map_zero]
  have hdvd_int : (R_ℤ.det.natAbs : ℤ) ∣ (D : ℤ) :=
    Int.natCast_dvd_natCast.mpr (hdvd k r c hdet_ne)
  obtain ⟨q, hq⟩ := Int.natAbs_dvd.mp hdvd_int
  have hadj : R_ℚ * (Int.castRingHom ℚ).mapMatrix R_ℤ.adjugate =
      (R_ℤ.det : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ) := by
    have hdet_cast : R_ℚ.det = (R_ℤ.det : ℚ) := by
      rw [hR_eq, ← RingHom.map_det]
      rfl
    rw [← hdet_cast, hR_eq, RingHom.map_adjugate, mul_adjugate]
  have hinv_eq : (D : ℚ) • R_ℚ⁻¹ = (Int.castRingHom ℚ).mapMatrix (q • R_ℤ.adjugate) := by
    have h1 : R_ℚ * (Int.castRingHom ℚ).mapMatrix (q • R_ℤ.adjugate) =
        (D : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ) := by
      have hq_ℚ : (D : ℚ) = (R_ℤ.det : ℚ) * (q : ℚ) := by exact_mod_cast hq
      have hmap_smul : (Int.castRingHom ℚ).mapMatrix (q • R_ℤ.adjugate) =
          (q : ℚ) • (Int.castRingHom ℚ).mapMatrix R_ℤ.adjugate := by
        ext a b
        change ((q * R_ℤ.adjugate a b : ℤ) : ℚ) = (q : ℚ) * (R_ℤ.adjugate a b : ℚ)
        push_cast
        rfl
      rw [hmap_smul, Matrix.mul_smul, hadj, smul_smul, mul_comm (q : ℚ), ← hq_ℚ]
    have h2 := congrArg (R_ℚ⁻¹ * ·) h1
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at h2
    exact h2.symm
  refine ⟨q * R_ℤ.adjugate i j, ?_⟩
  have hij := congrFun (congrFun hinv_eq i) j
  change (↑(q * R_ℤ.adjugate i j) : ℚ) = (D : ℚ) * R_ℚ⁻¹ i j
  exact hij.symm

/-- **Hadamard upper bound on `Δ`-regularity.** For an integer matrix `A : Matrix m n ℤ` with
row Euclidean norms `‖a_i‖₂ = √(∑_j A_{i,j}^2)`, `A` is `A.hadamardDeltaBound`-regular, where
`hadamardDeltaBound A = lcm {1, …, ⌊∏_i max 1 ‖a_i‖₂⌋}`. -/
noncomputable def hadamardDeltaBound {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) : ℕ :=
  Finset.lcm (Finset.Icc 1 ⌊∏ i : m, max (1 : ℝ) (Real.sqrt (∑ j : n, ((A i j : ℝ)) ^ 2))⌋₊) id

/-- Positivity of `hadamardDeltaBound A`. -/
theorem hadamardDeltaBound_pos {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℤ) :
    0 < A.hadamardDeltaBound := by
  rw [hadamardDeltaBound, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro k hk
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hk).1

/-- Product monotonicity for non-negative real functions over a finite set. -/
private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga ih' hfs (hfa.trans hfga)

/-- A finite product of real numbers each at least `1` is at least `1`. -/
private lemma real_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using real_prod_le_prod s (f := fun _ ↦ 1) (g := f) (fun _ _ ↦ zero_le_one) hf

/-- Hadamard inequality for a square real matrix in terms of row Euclidean norms. -/
theorem abs_det_le_prod_row_euclideanNorm {k : ℕ} (R : Matrix (Fin k) (Fin k) ℝ) :
    |R.det| ≤ ∏ i : Fin k, Real.sqrt (∑ j : Fin k, (R i j) ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ (WithLp.equiv 2 (Fin k → ℝ)).symm (R i)
  have hmat : b.toBasis.toMatrix v = Rᵀ := by
    ext j i
    change ((EuclideanSpace.basisFun (Fin k) ℝ).repr (v i)).ofLp j = R i j
    rw [EuclideanSpace.basisFun_repr]
    rfl
  have hdet : b.toBasis.det v = R.det := by
    rw [Module.Basis.det_apply, hmat, det_transpose]
  have hnorm (i : Fin k) : ‖v i‖ = Real.sqrt (∑ j : Fin k, (R i j) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [v]
  have hhad := b.norm_det_le_prod_norm v
  rw [hdet, Real.norm_eq_abs] at hhad
  simpa only [hnorm] using hhad

/-- **Non-square Hadamard subdeterminant bound.** For a `w × w` submatrix `R` of `A : Matrix m n ℝ`
with `w ≤ n` and `1 ≤ M` where `M` bounds the Euclidean norms of the selected rows of `A`,
`|det R| ≤ M ^ n`. -/
theorem abs_submatrix_det_le_max_row_norm_pow {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    {w : ℕ} (hw : w ≤ Fintype.card n) (r : Fin w → m) (c : Fin w → n) (hc : Function.Injective c)
    {M : ℝ} (hM1 : 1 ≤ M)
    (hM : ∀ i : Fin w, Real.sqrt (∑ j : n, (A (r i) j) ^ 2) ≤ M) :
    |(A.submatrix r c).det| ≤ M ^ Fintype.card n := by
  classical
  have h1 := abs_det_le_prod_row_euclideanNorm (A.submatrix r c)
  have h2 : ∏ i : Fin w, Real.sqrt (∑ j : Fin w, ((A.submatrix r c) i j) ^ 2) ≤
      ∏ i : Fin w, Real.sqrt (∑ j : n, (A (r i) j) ^ 2) := by
    refine real_prod_le_prod Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ ?_
    apply Real.sqrt_le_sqrt
    have hsum_img : ∑ j : Fin w, (A (r i) (c j)) ^ 2 =
        ∑ col ∈ Finset.univ.image c, (A (r i) col) ^ 2 :=
      (Finset.sum_image (f := fun col ↦ (A (r i) col) ^ 2) (s := Finset.univ)
        fun _ _ _ _ hab ↦ hc hab).symm
    simpa only [submatrix_apply, hsum_img] using
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have h3 : ∏ i : Fin w, Real.sqrt (∑ j : n, (A (r i) j) ^ 2) ≤ M ^ w := by
    calc
      ∏ i : Fin w, Real.sqrt (∑ j : n, (A (r i) j) ^ 2)
          ≤ ∏ _i : Fin w, M :=
            real_prod_le_prod Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ hM i
      _ = M ^ w := by simp
  exact h1.trans (h2.trans (h3.trans (pow_le_pow_right₀ hM1 hw)))

/-- Every integer matrix `A` is `A.hadamardDeltaBound`-regular. -/
theorem isDeltaRegular_hadamardDeltaBound {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular A.hadamardDeltaBound := by
  classical
  apply isDeltaRegular_of_submatrix_det_dvd (hadamardDeltaBound_pos A) A
  intro k r c hdet_ne
  let R_ℤ : Matrix (Fin k) (Fin k) ℤ := A.submatrix r c
  let R_ℝ : Matrix (Fin k) (Fin k) ℝ := R_ℤ.map Int.cast
  have hr_inj : Function.Injective r := by
    intro a b hab
    by_contra hne
    apply hdet_ne
    apply det_zero_of_row_eq hne
    ext j
    simp [hab]
  have hc_inj : Function.Injective c := by
    intro a b hab
    by_contra hne
    apply hdet_ne
    apply det_zero_of_column_eq hne
    intro i
    simp [hab]
  have h1 := abs_det_le_prod_row_euclideanNorm R_ℝ
  have h2 : ∏ i : Fin k, Real.sqrt (∑ j : Fin k, (R_ℝ i j) ^ 2) ≤
      ∏ i : Fin k, Real.sqrt (∑ j : n, ((A (r i) j : ℝ)) ^ 2) := by
    refine real_prod_le_prod Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ ?_
    apply Real.sqrt_le_sqrt
    have hsum_img : ∑ j : Fin k, ((A (r i) (c j) : ℝ)) ^ 2 =
        ∑ col ∈ Finset.univ.image c, ((A (r i) col : ℝ)) ^ 2 :=
      (Finset.sum_image (f := fun col ↦ ((A (r i) col : ℝ)) ^ 2) (s := Finset.univ)
        fun _ _ _ _ hab ↦ hc_inj hab).symm
    simpa only [R_ℝ, R_ℤ, map_apply, submatrix_apply, hsum_img] using
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  let w : m → ℝ := fun i ↦ max (1 : ℝ) (Real.sqrt (∑ j : n, ((A i j : ℝ)) ^ 2))
  have hw_ge1 : ∀ i : m, 1 ≤ w i := fun i ↦ le_max_left _ _
  have hprod_sub : ∀ s : Finset m, ∏ idx ∈ s, w idx ≤ ∏ idx : m, w idx := by
    intro s
    have hsdiff := Finset.prod_sdiff (f := w) (Finset.subset_univ s)
    have hge1 : 1 ≤ ∏ idx ∈ Finset.univ \ s, w idx :=
      real_one_le_prod (Finset.univ \ s) fun idx _ ↦ hw_ge1 idx
    have hnonneg : 0 ≤ ∏ idx ∈ s, w idx :=
      Finset.prod_nonneg fun idx _ ↦ zero_le_one.trans (hw_ge1 idx)
    nlinarith
  have h3 : ∏ i : Fin k, Real.sqrt (∑ j : n, ((A (r i) j : ℝ)) ^ 2) ≤ ∏ i : m, w i := by
    calc
      ∏ i : Fin k, Real.sqrt (∑ j : n, ((A (r i) j : ℝ)) ^ 2)
          ≤ ∏ i : Fin k, w (r i) :=
            real_prod_le_prod Finset.univ (fun _ _ ↦ Real.sqrt_nonneg _)
              fun _ _ ↦ le_max_right _ _
      _ = ∏ idx ∈ Finset.univ.image r, w idx :=
        (Finset.prod_image fun _ _ _ _ hab ↦ hr_inj hab).symm
      _ ≤ ∏ idx : m, w idx := hprod_sub _
  have hle_prod : (R_ℤ.det.natAbs : ℝ) ≤ ∏ i : m, w i := by
    have hdet_int : R_ℝ.det = (R_ℤ.det : ℝ) := by
      simpa [R_ℝ] using ((Int.castRingHom ℝ).map_det R_ℤ).symm
    have habs_cast : (R_ℤ.det.natAbs : ℝ) = |R_ℝ.det| := by
      rw [hdet_int, ← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    rw [habs_cast]
    exact h1.trans (h2.trans h3)
  have hle_floor : R_ℤ.det.natAbs ≤ ⌊∏ i : m, w i⌋₊ :=
    Nat.le_floor hle_prod
  have hpos_det : 1 ≤ R_ℤ.det.natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hdet_ne)
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hpos_det, hle_floor⟩)

/-! ### Sharpness and minimal $\Delta$-regularity witnesses -/

/-- `diag(5, 5, 1)` is `5`-regular. -/
theorem isDeltaRegular_diag_five_five_one :
    ((diagonal ![(5 : ℤ), 5, 1]).map (Int.cast : ℤ → ℚ)).IsDeltaRegular 5 := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℚ).IsDeltaRegular 1 :=
    one_isDeltaRegular (n := Fin 3) Nat.one_pos
  have h5 : ((5 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)).IsDeltaRegular 5 := by
    simpa using h1.smul_nat (by decide : 0 < 5)
  refine h5.div_row_nat (by decide : 0 < 5) 2 fun i j ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · subst hi
    fin_cases j <;> simp [diagonal]
  · fin_cases i <;> fin_cases j <;> simp [diagonal] at hi ⊢

/-- `diag(5, 5, 1)` is minimal `5`-regular. -/
theorem isMinimalDeltaRegular_diag_five_five_one :
    ((diagonal ![(5 : ℤ), 5, 1]).map (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 5 := by
  refine ⟨isDeltaRegular_diag_five_five_one, fun s hs hreg ↦ ?_⟩
  have hdvd := natAbs_entry_dvd_of_isDeltaRegular hreg (i := 0) (j := 0) (by decide)
  have hdvd5 : 5 ∣ s := by simpa using hdvd
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd5)

/-- `![![1, 1], ![0, 2]]` is minimal `2`-regular. -/
theorem isMinimalDeltaRegular_one_one_zero_two :
    ((of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 : ℤ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2).map
      (Int.cast : ℤ → ℚ)).IsMinimalDeltaRegular 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (1 : ℤ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 2
  have hreg2 : (A.map (Int.cast : ℤ → ℚ)).IsDeltaRegular 2 := by
    apply isDeltaRegular_of_submatrix_det_dvd (by decide : 0 < 2) A
    intro k
    match k with
    | 0 =>
      intro r c _
      simp
    | 1 =>
      intro r c hdet_ne
      have hdet1 : (A.submatrix r c).det = A (r 0) (c 0) := det_fin_one _
      rw [hdet1] at hdet_ne ⊢
      revert hdet_ne
      generalize r 0 = i₀
      generalize c 0 = j₀
      fin_cases i₀ <;> fin_cases j₀ <;> decide
    | 2 =>
      intro r c hdet_ne
      have hdet2 : (A.submatrix r c).det = A (r 0) (c 0) * A (r 1) (c 1) -
          A (r 0) (c 1) * A (r 1) (c 0) := det_fin_two _
      rw [hdet2] at hdet_ne ⊢
      revert hdet_ne
      generalize r 0 = i₀
      generalize r 1 = i₁
      generalize c 0 = j₀
      generalize c 1 = j₁
      fin_cases i₀ <;> fin_cases i₁ <;> fin_cases j₀ <;> fin_cases j₁ <;> decide
    | k' + 3 =>
      intro r c hdet_ne
      exfalso
      apply hdet_ne
      obtain ⟨a, b, hab, hr_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
      exact det_zero_of_row_eq hab (by ext j; simp [hr_eq])
  refine ⟨hreg2, fun s hs hreg ↦ ?_⟩
  have hdvd := natAbs_entry_dvd_of_isDeltaRegular hreg (i := 1) (j := 1) (by decide)
  have hdvd2 : 2 ∣ s := by simpa [A] using hdvd
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd hreg.pos hdvd2)

end Matrix
