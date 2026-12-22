module

public import PaperLib.Combinatorics.Riordan.QuasiRiordan

import TauCeti.RingTheory.PowerSeries.Subst.Inv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Almost-Riordan Arrays, the Almost-Riordan Group, and Production Sequences

This module develops the algebraic theory of almost-Riordan matrices `(d | g, f)`, the First
Fundamental Theorem and group structure of proper quasi-Riordan arrays `QuasiRiordanArray R`,
proper almost-Riordan arrays `AlmostRiordanArray R` and their group and normal-subgroup structure
over arbitrary commutative rings, semidirect matrix factorizations, and the `(A, Z, W)`-sequence
production-matrix characterization. All results are proved under standard Lean axioms.

## Main declarations

- **Raw Riordan and almost-Riordan matrices (`Combinatorics`)**:
  `Combinatorics.riordanMatrix`, `Combinatorics.almostRiordanMatrix`,
  `Combinatorics.almostRiordanMatrix_zero_zero`, `Combinatorics.almostRiordanMatrix_zero_succ`,
  `Combinatorics.almostRiordanMatrix_succ_zero`, `Combinatorics.almostRiordanMatrix_succ_succ`,
  `Combinatorics.almostRiordanMatrix_one_left`,
  `Combinatorics.almostRiordanMatrix_eq_quasiRiordanMatrix_X`,
  `Combinatorics.quasiRiordanMatrix_eq_almostRiordanMatrix`,
  `Combinatorics.almostRiordanMatrix_self_X`,
  `Combinatorics.isLowerTriangular_almostRiordanMatrix`,
  `Combinatorics.almostRiordanMatrix_eq_quasiRiordanMatrix_ltMul_one`,
  `Combinatorics.leadPrincipal_almostRiordanMatrix_eq_mul`,
  `Combinatorics.almostRiordanMatrix_ltMulVec_mk`.
- **Quasi-Riordan group and FFTQRA (`Combinatorics.QuasiRiordanArray`)**:
  `Combinatorics.quasiRiordanMatrix_ltMulVec_mk`,
  `Combinatorics.QuasiRiordanArray.instMul`, `Combinatorics.QuasiRiordanArray.instInv`,
  `Combinatorics.QuasiRiordanArray.instGroup`, `Combinatorics.QuasiRiordanArray.toMatrix_mul`,
  `Combinatorics.QuasiRiordanArray.normalizedSubgroup`.
- **Almost-Riordan arrays, group, and normal quasi-Riordan subgroup (`Combinatorics`)**:
  `Combinatorics.AlmostRiordanArray`, `Combinatorics.AlmostRiordanArray.IsUnitFirst`,
  `Combinatorics.AlmostRiordanArray.IsNormalized`, `Combinatorics.AlmostRiordanArray.toMatrix`,
  `Combinatorics.AlmostRiordanArray.toRiordanArray`,
  `Combinatorics.AlmostRiordanArray.instGroup`, `Combinatorics.AlmostRiordanArray.toMatrix_mul`,
  `Combinatorics.AlmostRiordanArray.mul_d_of_constantCoeff_eq_one`,
  `Combinatorics.AlmostRiordanArray.unitFirstSubgroup`,
  `Combinatorics.AlmostRiordanArray.normalizedSubgroup`,
  `Combinatorics.AlmostRiordanArray.mem_normalizedSubgroup_iff`,
  `Combinatorics.AlmostRiordanArray.ofQuasiRiordanHom`,
  `Combinatorics.AlmostRiordanArray.ofQuasiRiordanHom_d`,
  `Combinatorics.AlmostRiordanArray.ofQuasiRiordanHom_g`,
  `Combinatorics.AlmostRiordanArray.ofQuasiRiordanHom_f`,
  `Combinatorics.AlmostRiordanArray.quasiRiordanSubgroup`,
  `Combinatorics.AlmostRiordanArray.quasiRiordanSubgroup_normal`.
- **`(A, Z, W)`-sequence characterization and production matrices (`Combinatorics`)**:
  `Combinatorics.almostRiordanMatrix_ltMul_productionMatrix_eq_shiftRow`,
  `Combinatorics.leadPrincipal_almostRiordanMatrix_mul_productionMatrix_eq_shiftRow`,
  `Combinatorics.AlmostRiordanArray.aSeries`, `Combinatorics.AlmostRiordanArray.zSeries`,
  `Combinatorics.AlmostRiordanArray.wSeries`, `Combinatorics.AlmostRiordanArray.aSeq`,
  `Combinatorics.AlmostRiordanArray.zSeq`, `Combinatorics.AlmostRiordanArray.wSeq`,
  `Combinatorics.AlmostRiordanArray.toMatrix_ltMul_productionMatrix`,
  `Combinatorics.AlmostRiordanArray.pascal_almost_witness`.

## References

* Tian-Xiao He, Roksana Słowik, *Total Positivity of Almost-Riordan Arrays*, arXiv:2406.03774
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

open scoped PowerSeries BigOperators

/-! ### 1. Raw Riordan and Almost-Riordan Matrices -/

section RawMatrices

section Semiring

variable {R : Type*} [Semiring R]

/-- The infinite Riordan-type matrix `(g, f)` associated with arbitrary formal power series
`g, f ∈ R⟦X⟧`, with `(n, k)`-entry `coeff n (g * f ^ k)`. -/
noncomputable def riordanMatrix (g f : R⟦X⟧) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ PowerSeries.coeff n (g * f ^ k)

/-- Definitional unfolding of `Combinatorics.riordanMatrix`. -/
theorem riordanMatrix_def (g f : R⟦X⟧) :
    riordanMatrix g f = Matrix.of fun n k ↦ PowerSeries.coeff n (g * f ^ k) := by
  rfl

/-- Entrywise evaluation of `Combinatorics.riordanMatrix`. -/
@[simp, grind =]
theorem riordanMatrix_apply (g f : R⟦X⟧) (n k : ℕ) :
    riordanMatrix g f n k = PowerSeries.coeff n (g * f ^ k) := by
  rfl

/-- `(0, 0)`-entry of `Combinatorics.riordanMatrix`. -/
theorem riordanMatrix_zero_zero (g f : R⟦X⟧) :
    riordanMatrix g f 0 0 = PowerSeries.constantCoeff g := by
  simp [riordanMatrix_apply]

/-- The infinite almost-Riordan matrix `(d | g, f)` associated with `d, g, f ∈ R⟦X⟧`: column `0`
has generating series `d`, and column `k + 1` has generating series `X * g * f ^ k`. -/
noncomputable def almostRiordanMatrix (d g f : R⟦X⟧) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    match k with
    | 0 => PowerSeries.coeff n d
    | k + 1 => PowerSeries.coeff n (PowerSeries.X * g * f ^ k)

/-- Definitional unfolding of `Combinatorics.almostRiordanMatrix`. -/
theorem almostRiordanMatrix_def (d g f : R⟦X⟧) :
    almostRiordanMatrix d g f = Matrix.of fun n k ↦
      match k with
      | 0 => PowerSeries.coeff n d
      | k + 1 => PowerSeries.coeff n (PowerSeries.X * g * f ^ k) := by
  rfl

/-- Column-`0` entry evaluation of `Combinatorics.almostRiordanMatrix`. -/
@[simp, grind =]
theorem almostRiordanMatrix_apply_zero (d g f : R⟦X⟧) (n : ℕ) :
    almostRiordanMatrix d g f n 0 = PowerSeries.coeff n d := by
  rfl

/-- Column-`(k + 1)` entry evaluation of `Combinatorics.almostRiordanMatrix`. -/
@[simp, grind =]
theorem almostRiordanMatrix_apply_succ (d g f : R⟦X⟧) (n k : ℕ) :
    almostRiordanMatrix d g f n (k + 1) = PowerSeries.coeff n (PowerSeries.X * g * f ^ k) := by
  rfl

/-- `(0, 0)`-entry of `Combinatorics.almostRiordanMatrix`. -/
theorem almostRiordanMatrix_zero_zero (d g f : R⟦X⟧) :
    almostRiordanMatrix d g f 0 0 = PowerSeries.constantCoeff d := by
  simp [almostRiordanMatrix_apply_zero]

/-- `(0, k + 1)`-entry of `Combinatorics.almostRiordanMatrix` vanishes unconditionally. -/
@[grind =]
theorem almostRiordanMatrix_zero_succ (d g f : R⟦X⟧) (k : ℕ) :
    almostRiordanMatrix d g f 0 (k + 1) = 0 := by
  rw [almostRiordanMatrix_apply_succ, mul_assoc, PowerSeries.coeff_zero_X_mul]

/-- `(n + 1, 0)`-entry of `Combinatorics.almostRiordanMatrix` equals `coeff n (shift d)`. -/
theorem almostRiordanMatrix_succ_zero (d g f : R⟦X⟧) (n : ℕ) :
    almostRiordanMatrix d g f (n + 1) 0 = PowerSeries.coeff n (PowerSeries.shift d) := by
  rw [almostRiordanMatrix_apply_zero, PowerSeries.coeff_shift]

/-- Deleting row `0` and column `0` of `(d | g, f)` yields `(g, f)` unconditionally. -/
theorem almostRiordanMatrix_succ_succ (d g f : R⟦X⟧) (i j : ℕ) :
    almostRiordanMatrix d g f (i + 1) (j + 1) = riordanMatrix g f i j := by
  rw [almostRiordanMatrix_apply_succ, mul_assoc, PowerSeries.coeff_succ_X_mul, riordanMatrix_apply]

/-- When `d = 1`, `(1 | g, f)` equals the block direct sum `[1] ⊕ (g, f)`. -/
theorem almostRiordanMatrix_one_left (g f : R⟦X⟧) :
    almostRiordanMatrix 1 g f = blockOneMatrix (riordanMatrix g f) := by
  ext i j
  cases i with
  | zero => cases j <;> simp
  | succ i =>
    cases j with
    | zero => simp
    | succ j => rw [almostRiordanMatrix_succ_succ, blockOneMatrix_succ_succ]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Agreement of `riordanMatrix D.g D.f` with `D.toMatrix` for a proper Riordan array `D`. -/
@[simp]
theorem riordanMatrix_eq_toMatrix (D : RiordanArray R) :
    riordanMatrix D.g D.f = D.toMatrix := by
  rfl

/-- Entries strictly above the main diagonal of `riordanMatrix g f` vanish when `f(0) = 0`. -/
theorem riordanMatrix_eq_zero_of_lt (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {n k : ℕ} (h : n < k) :
    riordanMatrix g f n k = 0 := by
  rw [riordanMatrix_apply]
  refine PowerSeries.coeff_mul_of_lt_order ?_
  exact lt_of_lt_of_le (Nat.cast_lt.mpr h)
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hf)

/-- `riordanMatrix g f` is lower triangular whenever `f(0) = 0`. -/
theorem isLowerTriangular_riordanMatrix (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    (riordanMatrix g f).IsLowerTriangular :=
  fun _ _ hij ↦ riordanMatrix_eq_zero_of_lt g hf (OrderDual.toDual_lt_toDual.mp hij)

/-- Entries strictly above the main diagonal of `(d | g, f)` vanish when `f(0) = 0`. -/
theorem almostRiordanMatrix_eq_zero_of_lt (d g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {n k : ℕ} (h : n < k) :
    almostRiordanMatrix d g f n k = 0 := by
  cases k with
  | zero => omega
  | succ j =>
    cases n with
    | zero => exact almostRiordanMatrix_zero_succ d g f j
    | succ i =>
      rw [almostRiordanMatrix_succ_succ]
      exact riordanMatrix_eq_zero_of_lt g hf (Nat.lt_of_succ_lt_succ h)

/-- `(d | g, f)` is lower triangular whenever `f(0) = 0`. -/
theorem isLowerTriangular_almostRiordanMatrix (d g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    (almostRiordanMatrix d g f).IsLowerTriangular :=
  fun _ _ hij ↦ almostRiordanMatrix_eq_zero_of_lt d g hf (OrderDual.toDual_lt_toDual.mp hij)

/-- Setting `f = X` in `(d | g, X)` gives the quasi-Riordan matrix `[d, X * g]`. -/
theorem almostRiordanMatrix_eq_quasiRiordanMatrix_X (d g : R⟦X⟧) :
    almostRiordanMatrix d g PowerSeries.X = quasiRiordanMatrix d (PowerSeries.X * g) := by
  ext n k
  cases k with
  | zero => simp
  | succ k =>
    simp only [almostRiordanMatrix_apply_succ, quasiRiordanMatrix_apply_succ]
    congr 1
    ring

/-- Every quasi-Riordan matrix `[g, f]` with `f(0) = 0` equals `(g | shift f, X)`. -/
theorem quasiRiordanMatrix_eq_almostRiordanMatrix (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    quasiRiordanMatrix g f = almostRiordanMatrix g (PowerSeries.shift f) PowerSeries.X := by
  rw [almostRiordanMatrix_eq_quasiRiordanMatrix_X,
    PowerSeries.X_mul_shift_of_constantCoeff_zero hf]

/-- Appell specialization: `(g | g, X)` coincides with the Appell Riordan matrix `(g, X)`. -/
theorem almostRiordanMatrix_self_X (g : R⟦X⟧) :
    almostRiordanMatrix g g PowerSeries.X = riordanMatrix g PowerSeries.X := by
  ext n k
  cases k with
  | zero => simp [almostRiordanMatrix_apply_zero, riordanMatrix_apply]
  | succ k =>
    simp only [almostRiordanMatrix_apply_succ, riordanMatrix_apply]
    congr 1
    rw [pow_succ']
    ring

/-- **Semidirect factorization of almost-Riordan matrices.** For any `d, g, f ∈ R⟦X⟧`,
`(d | g, f) = [d, X * g].ltMul (1 | 1, f)`. -/
theorem almostRiordanMatrix_eq_quasiRiordanMatrix_ltMul_one (d g f : R⟦X⟧) :
    almostRiordanMatrix d g f =
      (quasiRiordanMatrix d (PowerSeries.X * g)).ltMul (almostRiordanMatrix 1 1 f) := by
  ext n k
  rw [Matrix.ltMul_apply]
  cases k with
  | zero =>
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      simp
    · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ n))).elim
  | succ m =>
    cases n with
    | zero =>
      rw [Finset.sum_range_one]
      simp
    | succ i =>
      rw [Finset.sum_range_succ', almostRiordanMatrix_zero_succ, mul_zero, add_zero,
        almostRiordanMatrix_succ_succ, riordanMatrix_apply]
      have hconv :
          ∑ r ∈ Finset.range (i + 1),
            quasiRiordanMatrix d (PowerSeries.X * g) (i + 1) (r + 1) *
              almostRiordanMatrix 1 1 f (r + 1) (m + 1) =
          ∑ r ∈ Finset.range (i + 1),
            PowerSeries.coeff (i - r) g * PowerSeries.coeff r (f ^ m) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [quasiRiordanMatrix_apply_succ, almostRiordanMatrix_succ_succ, riordanMatrix_apply,
          one_mul]
        have hX : PowerSeries.X ^ r * (PowerSeries.X * g) =
            PowerSeries.X * (PowerSeries.X ^ r * g) := by ring
        rw [hX, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hri]
      have hanti :
          ∑ r ∈ Finset.range (i + 1),
            PowerSeries.coeff (i - r) g * PowerSeries.coeff r (f ^ m) =
          PowerSeries.coeff i (g * f ^ m) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hsub : i + 1 - 1 - r = i - r := by omega
        have hsub2 : i - (i - r) = r := by omega
        rw [hsub, hsub2]
      rw [hconv, hanti]

/-- Finite leading-principal form of `almostRiordanMatrix_eq_quasiRiordanMatrix_ltMul_one`. -/
theorem leadPrincipal_almostRiordanMatrix_eq_mul (d g f : R⟦X⟧) (n : ℕ) :
    (almostRiordanMatrix d g f).leadPrincipal n =
      (quasiRiordanMatrix d (PowerSeries.X * g)).leadPrincipal n *
        (almostRiordanMatrix 1 1 f).leadPrincipal n := by
  conv_lhs => rw [almostRiordanMatrix_eq_quasiRiordanMatrix_ltMul_one d g f]
  have hlt : (quasiRiordanMatrix d (PowerSeries.X * g)).IsLowerTriangular :=
    isLowerTriangular_quasiRiordanMatrix d (by simp)
  exact hlt.leadPrincipal_ltMul n

private theorem coeff_subst_sum_le {φ f : R⟦X⟧} (hf : PowerSeries.constantCoeff f = 0)
    {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (φ.subst f) =
      ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff k φ * PowerSeries.coeff m (f ^ k) := by
  rw [PowerSeries.coeff_subst_eq_sum_range φ hf m]
  refine (Finset.sum_subset (s₂ := Finset.range (N + 1)) (fun k hk ↦ ?_) fun k _ hk2 ↦ ?_).trans ?_
  · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hm))
  · simp only [Finset.mem_range, not_lt] at hk2
    have hord : (m : ℕ∞) < (f ^ k).order :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk2))
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hf)
    rw [PowerSeries.coeff_of_lt_order m hord, smul_zero]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp

private theorem riordanMatrix_ltMulVec_apply (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (φ : R⟦X⟧) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), riordanMatrix g f i k * PowerSeries.coeff k φ =
      PowerSeries.coeff i (g * φ.subst f) := by
  rw [PowerSeries.coeff_mul]
  have hcalc :
      ∑ p ∈ Finset.antidiagonal i,
        PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 (φ.subst f) =
      ∑ p ∈ Finset.antidiagonal i,
        PowerSeries.coeff p.1 g *
          ∑ k ∈ Finset.range (i + 1), PowerSeries.coeff k φ * PowerSeries.coeff p.2 (f ^ k) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ i := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [coeff_subst_sum_le hf hp2]
  rw [hcalc]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [riordanMatrix_apply, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

/-- **Fundamental Theorem of Almost-Riordan Arrays.** For `d, g, f, u ∈ R⟦X⟧` with `f(0) = 0`,
`PowerSeries.mk ((almostRiordanMatrix d g f).ltMulVec (coeff · u)) =
u(0) • d + X * g * (shift u)(f)`. -/
theorem almostRiordanMatrix_ltMulVec_mk (d g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (u : R⟦X⟧) :
    PowerSeries.mk ((almostRiordanMatrix d g f).ltMulVec (fun k ↦ PowerSeries.coeff k u)) =
      PowerSeries.constantCoeff u • d +
        PowerSeries.X * g * (PowerSeries.shift u).subst f := by
  ext n
  rw [PowerSeries.coeff_mk, Matrix.ltMulVec_apply, map_add, PowerSeries.coeff_smul, smul_eq_mul]
  cases n with
  | zero =>
    rw [Finset.sum_range_one, mul_assoc, PowerSeries.coeff_zero_X_mul, add_zero,
      almostRiordanMatrix_zero_zero, PowerSeries.coeff_zero_eq_constantCoeff, mul_comm]
  | succ i =>
    rw [Finset.sum_range_succ', almostRiordanMatrix_apply_zero,
      PowerSeries.coeff_zero_eq_constantCoeff, mul_comm (PowerSeries.coeff (i + 1) d), add_comm]
    congr 1
    have hsum :
        ∑ k ∈ Finset.range (i + 1),
          almostRiordanMatrix d g f (i + 1) (k + 1) * PowerSeries.coeff (k + 1) u =
        ∑ k ∈ Finset.range (i + 1),
          riordanMatrix g f i k * PowerSeries.coeff k (PowerSeries.shift u) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [almostRiordanMatrix_succ_succ, PowerSeries.coeff_shift]
    rw [hsum, riordanMatrix_ltMulVec_apply g hf (PowerSeries.shift u) i, mul_assoc,
      PowerSeries.coeff_succ_X_mul]

end CommRing

end RawMatrices

/-! ### 2. First Fundamental Theorem and Group Structure of Quasi-Riordan Arrays -/

section QuasiRiordanGroup

variable {R : Type*} [CommRing R]

/-- **First Fundamental Theorem for Quasi-Riordan Arrays (FFTQRA).** For `g, f, u ∈ R⟦X⟧` with
`f(0) = 0`, applying `(quasiRiordanMatrix g f).ltMulVec` to the coefficients of `u` generates
`u(0) • g + shift f * (u - C(u(0)))`. -/
theorem quasiRiordanMatrix_ltMulVec_mk (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) (u : R⟦X⟧) :
    PowerSeries.mk ((quasiRiordanMatrix g f).ltMulVec (fun k ↦ PowerSeries.coeff k u)) =
      PowerSeries.constantCoeff u • g +
        PowerSeries.shift f * (u - PowerSeries.C (PowerSeries.constantCoeff u)) := by
  rw [quasiRiordanMatrix_eq_almostRiordanMatrix g hf,
    almostRiordanMatrix_ltMulVec_mk g (PowerSeries.shift f) PowerSeries.constantCoeff_X u,
    PowerSeries.X_subst]
  have hu : u - PowerSeries.C (PowerSeries.constantCoeff u) =
      PowerSeries.X * PowerSeries.shift u := by
    linear_combination -(PowerSeries.X_mul_shift_add_C u)
  rw [hu]
  ring

private theorem coeff_one_X_mul_eq (φ : R⟦X⟧) :
    PowerSeries.coeff 1 (PowerSeries.X * φ) = PowerSeries.constantCoeff φ := by
  simp

private theorem constantCoeff_X_mul_eq (φ : R⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.X * φ) = 0 := by
  simp [map_mul]

namespace QuasiRiordanArray

/-- Multiplication on `QuasiRiordanArray R`:
`[g, f] * [d, h] = [d(0) • g + shift f * (d - C(d(0))), shift f * h]`. -/
noncomputable instance instMul : Mul (QuasiRiordanArray R) where
  mul Q₁ Q₂ :=
    { g := PowerSeries.constantCoeff Q₂.g • Q₁.g +
        PowerSeries.shift Q₁.f * (Q₂.g - PowerSeries.C (PowerSeries.constantCoeff Q₂.g))
      f := PowerSeries.shift Q₁.f * Q₂.f
      isUnit_constantCoeff_g := by
        rw [map_add, PowerSeries.constantCoeff_smul, smul_eq_mul, map_mul, map_sub,
          PowerSeries.constantCoeff_C, sub_self, mul_zero, add_zero, mul_comm]
        exact Q₁.isUnit_constantCoeff_g.mul Q₂.isUnit_constantCoeff_g
      constantCoeff_f := by
        rw [map_mul, Q₂.constantCoeff_f, mul_zero]
      isUnit_coeff_one_f := by
        have h1 : PowerSeries.coeff 1 (PowerSeries.shift Q₁.f * Q₂.f) =
            PowerSeries.coeff 1 Q₁.f * PowerSeries.coeff 1 Q₂.f := by
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_range_succ, Finset.sum_range_one]
          simp [Q₂.constantCoeff_f, PowerSeries.coeff_shift]
        rw [h1]
        exact Q₁.isUnit_coeff_one_f.mul Q₂.isUnit_coeff_one_f }

/-- First generating series of `Q₁ * Q₂` in `QuasiRiordanArray R`. -/
@[simp]
theorem mul_g (Q₁ Q₂ : QuasiRiordanArray R) :
    (Q₁ * Q₂).g = PowerSeries.constantCoeff Q₂.g • Q₁.g +
      PowerSeries.shift Q₁.f * (Q₂.g - PowerSeries.C (PowerSeries.constantCoeff Q₂.g)) := by
  rfl

/-- Normalized first-series multiplication formula `[g, f][d, h] = [g + shift f * (d - 1), ...]`
when `d(0) = 1`. -/
theorem mul_g_of_isNormalized (Q₁ : QuasiRiordanArray R) {Q₂ : QuasiRiordanArray R}
    (h₂ : Q₂.IsNormalized) :
    (Q₁ * Q₂).g = Q₁.g + PowerSeries.shift Q₁.f * (Q₂.g - 1) := by
  rw [mul_g, isNormalized_iff.mp h₂, one_smul, map_one]

/-- Second generating series of `Q₁ * Q₂` in `QuasiRiordanArray R`. -/
@[simp]
theorem mul_f (Q₁ Q₂ : QuasiRiordanArray R) :
    (Q₁ * Q₂).f = PowerSeries.shift Q₁.f * Q₂.f := by
  rfl

/-- Quasi-Riordan multiplication corresponds to `Matrix.ltMul` on infinite matrices. -/
@[simp]
theorem toMatrix_mul (Q₁ Q₂ : QuasiRiordanArray R) :
    (Q₁ * Q₂).toMatrix = Q₁.toMatrix.ltMul Q₂.toMatrix := by
  ext n k
  have hcol (u : R⟦X⟧) :
      (Q₁.toMatrix.ltMulVec (fun m ↦ PowerSeries.coeff m u)) n =
        PowerSeries.coeff n (PowerSeries.constantCoeff u • Q₁.g +
          PowerSeries.shift Q₁.f * (u - PowerSeries.C (PowerSeries.constantCoeff u))) := by
    have hmk := congrArg (PowerSeries.coeff n)
      (quasiRiordanMatrix_ltMulVec_mk Q₁.g Q₁.constantCoeff_f u)
    simpa [toMatrix_def] using hmk
  rw [Matrix.ltMul_apply]
  cases k with
  | zero =>
    simpa [toMatrix_apply, quasiRiordanMatrix_apply_zero, Matrix.ltMulVec_apply] using
      (hcol Q₂.g).symm
  | succ m =>
    have hm := hcol (PowerSeries.X ^ m * Q₂.f)
    have hc0 : PowerSeries.constantCoeff (PowerSeries.X ^ m * Q₂.f) = 0 := by
      rw [map_mul, Q₂.constantCoeff_f, mul_zero]
    rw [hc0, zero_smul, zero_add, map_zero, sub_zero] at hm
    simpa only [toMatrix_apply, quasiRiordanMatrix_apply_succ, Matrix.ltMulVec_apply, mul_f,
      show PowerSeries.shift Q₁.f * (PowerSeries.X ^ m * Q₂.f) =
        PowerSeries.X ^ m * (PowerSeries.shift Q₁.f * Q₂.f) by ring] using hm.symm

/-- Inverse on `QuasiRiordanArray R`. -/
noncomputable instance instInv : Inv (QuasiRiordanArray R) where
  inv Q :=
    let sfInv := PowerSeries.invOfUnit (PowerSeries.shift Q.f)
      (PowerSeries.isUnit_iff_constantCoeff.mp Q.isUnit_shift_f).unit
    { g := (Q.isUnit_constantCoeff_g.unit⁻¹ : Rˣ).val •
        (1 - sfInv * (Q.g - PowerSeries.C (PowerSeries.constantCoeff Q.g)))
      f := PowerSeries.X * sfInv
      isUnit_constantCoeff_g := by
        rw [PowerSeries.constantCoeff_smul, smul_eq_mul, map_sub, map_one, map_mul, map_sub,
          PowerSeries.constantCoeff_C, sub_self, mul_zero, sub_zero, mul_one]
        exact Units.isUnit _
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [coeff_one_X_mul_eq, PowerSeries.constantCoeff_invOfUnit]
        exact Units.isUnit _ }

/-- Group structure on `QuasiRiordanArray R` with identity `[1, X]`. -/
noncomputable instance instGroup : Group (QuasiRiordanArray R) where
  one_mul Q := by
    apply toMatrix_injective
    rw [toMatrix_mul, toMatrix_one, Matrix.IsLowerTriangular.one_ltMul]
  mul_one Q := by
    apply toMatrix_injective
    rw [toMatrix_mul, toMatrix_one, Q.isLowerTriangular_toMatrix.ltMul_one]
  mul_assoc Q₁ Q₂ Q₃ := by
    apply toMatrix_injective
    rw [toMatrix_mul, toMatrix_mul, toMatrix_mul, toMatrix_mul,
      Q₂.isLowerTriangular_toMatrix.ltMul_assoc]
  inv_mul_cancel Q := by
    let u := (PowerSeries.isUnit_iff_constantCoeff.mp Q.isUnit_shift_f).unit
    let sfInv := PowerSeries.invOfUnit (PowerSeries.shift Q.f) u
    have hshift_inv : PowerSeries.shift (Q⁻¹).f = sfInv := by
      dsimp only [Inv.inv]
      exact PowerSeries.shift_X_mul sfInv
    have hmul_sf : sfInv * PowerSeries.shift Q.f = 1 :=
      PowerSeries.invOfUnit_mul (PowerSeries.shift Q.f) u (IsUnit.unit_spec _).symm
    have hmul_g0 : PowerSeries.constantCoeff Q.g * (Q.isUnit_constantCoeff_g.unit⁻¹ : Rˣ).val = 1 :=
      Q.isUnit_constantCoeff_g.mul_val_inv
    ext : 1
    · rw [mul_g, one_g, hshift_inv]
      change PowerSeries.constantCoeff Q.g •
          ((Q.isUnit_constantCoeff_g.unit⁻¹ : Rˣ).val •
            (1 - sfInv * (Q.g - PowerSeries.C (PowerSeries.constantCoeff Q.g)))) +
          sfInv * (Q.g - PowerSeries.C (PowerSeries.constantCoeff Q.g)) = 1
      rw [smul_smul, hmul_g0, one_smul, sub_add_cancel]
    · rw [mul_f, hshift_inv, one_f]
      conv_lhs => rw [← PowerSeries.X_mul_shift_of_constantCoeff_zero Q.constantCoeff_f]
      calc
        sfInv * (PowerSeries.X * PowerSeries.shift Q.f) =
            PowerSeries.X * (sfInv * PowerSeries.shift Q.f) := by ring
        _ = PowerSeries.X := by rw [hmul_sf, mul_one]

end QuasiRiordanArray

end QuasiRiordanGroup

namespace QuasiRiordanArray

/-- The normalized quasi-Riordan subgroup `qℛ(R) = {[g, f] ∈ QuasiRiordanArray R | g(0) = 1}`. -/
noncomputable def normalizedSubgroup (R : Type*) [CommRing R] : Subgroup (QuasiRiordanArray R) where
  carrier := {Q | Q.IsNormalized}
  one_mem' := isNormalized_one
  mul_mem' {Q₁ Q₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, isNormalized_iff, mul_g_of_isNormalized Q₁ h₂, map_add,
      isNormalized_iff.mp h₁, map_mul, map_sub, isNormalized_iff.mp h₂, map_one, sub_self,
      mul_zero, add_zero]
  inv_mem' {Q} h := by
    rw [Set.mem_ofPred_eq, isNormalized_iff]
    have h1 := congrArg (fun M : QuasiRiordanArray R ↦ PowerSeries.constantCoeff M.g)
      (inv_mul_cancel Q)
    rw [mul_g_of_isNormalized Q⁻¹ h, map_add, map_mul, map_sub, isNormalized_iff.mp h, map_one,
      sub_self, mul_zero, add_zero, one_g, PowerSeries.constantCoeff_one] at h1
    exact h1

/-- Membership in `QuasiRiordanArray.normalizedSubgroup R`. -/
@[simp, grind =]
theorem mem_normalizedSubgroup_iff {R : Type*} [CommRing R] {Q : QuasiRiordanArray R} :
    Q ∈ normalizedSubgroup R ↔ Q.IsNormalized := by
  rfl

end QuasiRiordanArray

/-! ### 3. Proper Almost-Riordan Arrays, Group Structure, and Normal Quasi-Riordan Subgroup -/

/-- A proper almost-Riordan array `(d | g, f)` over a commutative ring `R`, consisting of
`d, g, f ∈ R⟦X⟧` with `d(0) ∈ Rˣ`, `g(0) ∈ Rˣ`, `f(0) = 0`, and `[X¹] f ∈ Rˣ`. -/
@[ext]
structure AlmostRiordanArray (R : Type*) [CommRing R] where
  /-- Column-`0` generating series `d`. -/
  d : R⟦X⟧
  /-- Riordan column-`1` base series `g` (`X * g * f ^ k` generates column `k + 1`). -/
  g : R⟦X⟧
  /-- Riordan multiplier series `f` with `f(0) = 0`. -/
  f : R⟦X⟧
  /-- Invertibility of `d(0)` in `R`. -/
  isUnit_constantCoeff_d : IsUnit (PowerSeries.constantCoeff d)
  /-- Invertibility of `g(0)` in `R`. -/
  isUnit_constantCoeff_g : IsUnit (PowerSeries.constantCoeff g)
  /-- Vanishing of `f(0)`. -/
  constantCoeff_f : PowerSeries.constantCoeff f = 0
  /-- Invertibility of `[X¹] f` in `R`. -/
  isUnit_coeff_one_f : IsUnit (PowerSeries.coeff 1 f)

namespace AlmostRiordanArray

section GroupAndSubgroups

variable {R : Type*} [CommRing R]

/-- `A = (d | g, f)` has unit-normalized first column when `d(0) = 1`. -/
def IsUnitFirst (A : AlmostRiordanArray R) : Prop :=
  PowerSeries.constantCoeff A.d = 1

/-- Definitional unfolding of `AlmostRiordanArray.IsUnitFirst`. -/
theorem isUnitFirst_def (A : AlmostRiordanArray R) :
    A.IsUnitFirst = (PowerSeries.constantCoeff A.d = 1) := by
  rfl

/-- Characterization of `AlmostRiordanArray.IsUnitFirst`. -/
@[simp, grind =]
theorem isUnitFirst_iff {A : AlmostRiordanArray R} :
    A.IsUnitFirst ↔ PowerSeries.constantCoeff A.d = 1 := by
  rfl

/-- `A = (d | g, f)` is fully normalized when `d(0) = 1`, `g(0) = 1`, and `[X¹] f = 1`. -/
def IsNormalized (A : AlmostRiordanArray R) : Prop :=
  PowerSeries.constantCoeff A.d = 1 ∧
    PowerSeries.constantCoeff A.g = 1 ∧
    PowerSeries.coeff 1 A.f = 1

/-- Definitional unfolding of `AlmostRiordanArray.IsNormalized`. -/
theorem isNormalized_def (A : AlmostRiordanArray R) :
    A.IsNormalized =
      (PowerSeries.constantCoeff A.d = 1 ∧
        PowerSeries.constantCoeff A.g = 1 ∧
        PowerSeries.coeff 1 A.f = 1) := by
  rfl

/-- Characterization of `AlmostRiordanArray.IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {A : AlmostRiordanArray R} :
    A.IsNormalized ↔
      PowerSeries.constantCoeff A.d = 1 ∧
        PowerSeries.constantCoeff A.g = 1 ∧
        PowerSeries.coeff 1 A.f = 1 := by
  rfl

/-- The underlying proper Riordan array `(A.g, A.f)` of `A = (d | g, f)`. -/
def toRiordanArray (A : AlmostRiordanArray R) : RiordanArray R where
  g := A.g
  f := A.f
  isUnit_constantCoeff_g := A.isUnit_constantCoeff_g
  constantCoeff_f := A.constantCoeff_f
  isUnit_coeff_one_f := A.isUnit_coeff_one_f

/-- First generating series of `A.toRiordanArray`. -/
@[simp, grind =]
theorem toRiordanArray_g (A : AlmostRiordanArray R) : A.toRiordanArray.g = A.g := by
  rfl

/-- Second generating series of `A.toRiordanArray`. -/
@[simp, grind =]
theorem toRiordanArray_f (A : AlmostRiordanArray R) : A.toRiordanArray.f = A.f := by
  rfl

/-- Infinite `ℕ × ℕ` matrix representation `almostRiordanMatrix A.d A.g A.f`. -/
noncomputable def toMatrix (A : AlmostRiordanArray R) : Matrix ℕ ℕ R :=
  almostRiordanMatrix A.d A.g A.f

/-- Definitional unfolding of `AlmostRiordanArray.toMatrix`. -/
theorem toMatrix_def (A : AlmostRiordanArray R) :
    A.toMatrix = almostRiordanMatrix A.d A.g A.f := by
  rfl

/-- Entrywise evaluation of `AlmostRiordanArray.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply (A : AlmostRiordanArray R) (n k : ℕ) :
    A.toMatrix n k = almostRiordanMatrix A.d A.g A.f n k := by
  rfl

/-- The `(n + 1) × (n + 1)` leading principal submatrix of `A`. -/
noncomputable def leadPrincipal (A : AlmostRiordanArray R) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  A.toMatrix.leadPrincipal n

/-- Definitional unfolding of `AlmostRiordanArray.leadPrincipal`. -/
theorem leadPrincipal_def (A : AlmostRiordanArray R) (n : ℕ) :
    A.leadPrincipal n = A.toMatrix.leadPrincipal n := by
  rfl

/-- `A.toMatrix` is lower triangular. -/
theorem isLowerTriangular_toMatrix (A : AlmostRiordanArray R) :
    A.toMatrix.IsLowerTriangular :=
  isLowerTriangular_almostRiordanMatrix A.d A.g A.constantCoeff_f

/-- Every proper almost-Riordan array is uniquely determined by its infinite matrix. -/
theorem toMatrix_injective : Function.Injective (AlmostRiordanArray.toMatrix (R := R)) := by
  intro A₁ A₂ h
  have hd : A₁.d = A₂.d := by
    ext n
    simpa [toMatrix_apply] using congrArg (fun M : Matrix ℕ ℕ R ↦ M n 0) h
  have hriord : A₁.toRiordanArray.toMatrix = A₂.toRiordanArray.toMatrix := by
    ext i j
    have hij := congrArg (fun M : Matrix ℕ ℕ R ↦ M (i + 1) (j + 1)) h
    rw [toMatrix_apply, toMatrix_apply, almostRiordanMatrix_succ_succ,
      almostRiordanMatrix_succ_succ, riordanMatrix_apply, riordanMatrix_apply] at hij
    simpa [RiordanArray.entry_def] using hij
  have hR := RiordanArray.toMatrix_injective hriord
  exact AlmostRiordanArray.ext hd (congrArg RiordanArray.g hR) (congrArg RiordanArray.f hR)

/-- Identity almost-Riordan array `(1 | 1, X)`. -/
noncomputable instance instOne : One (AlmostRiordanArray R) where
  one :=
    { d := 1
      g := 1
      f := PowerSeries.X
      isUnit_constantCoeff_d := by simp
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := PowerSeries.constantCoeff_X
      isUnit_coeff_one_f := by simp }

/-- Inhabited instance on `AlmostRiordanArray R`. -/
noncomputable instance instInhabited : Inhabited (AlmostRiordanArray R) := ⟨1⟩

@[simp] theorem one_d : (1 : AlmostRiordanArray R).d = 1 := by rfl

@[simp] theorem one_g : (1 : AlmostRiordanArray R).g = 1 := by rfl

@[simp] theorem one_f : (1 : AlmostRiordanArray R).f = PowerSeries.X := by rfl

/-- The matrix representation of `1 : AlmostRiordanArray R` is `1`. -/
@[simp]
theorem toMatrix_one : (1 : AlmostRiordanArray R).toMatrix = 1 := by
  rw [toMatrix_def, one_d, one_g, one_f, almostRiordanMatrix_one_left,
    show riordanMatrix (1 : R⟦X⟧) PowerSeries.X = (1 : RiordanArray R).toMatrix from rfl,
    RiordanArray.toMatrix_one, blockOneMatrix_one]

/-- Multiplication on `AlmostRiordanArray R`:
`(a | g, f) * (b | d, h) = (b(0) • a + X * g * (shift b)(f) | g * d(f), h(f))`. -/
noncomputable instance instMul : Mul (AlmostRiordanArray R) where
  mul A₁ A₂ :=
    let Rprod := A₁.toRiordanArray * A₂.toRiordanArray
    { d := PowerSeries.constantCoeff A₂.d • A₁.d +
        PowerSeries.X * A₁.g * (PowerSeries.shift A₂.d).subst A₁.f
      g := Rprod.g
      f := Rprod.f
      isUnit_constantCoeff_d := by
        rw [map_add, PowerSeries.constantCoeff_smul, smul_eq_mul, mul_assoc, map_mul,
          PowerSeries.constantCoeff_X, zero_mul, add_zero, mul_comm]
        exact A₁.isUnit_constantCoeff_d.mul A₂.isUnit_constantCoeff_d
      isUnit_constantCoeff_g := Rprod.isUnit_constantCoeff_g
      constantCoeff_f := Rprod.constantCoeff_f
      isUnit_coeff_one_f := Rprod.isUnit_coeff_one_f }

@[simp]
theorem mul_d (A₁ A₂ : AlmostRiordanArray R) :
    (A₁ * A₂).d = PowerSeries.constantCoeff A₂.d • A₁.d +
      PowerSeries.X * A₁.g * (PowerSeries.shift A₂.d).subst A₁.f := by
  rfl

@[simp]
theorem mul_g (A₁ A₂ : AlmostRiordanArray R) :
    (A₁ * A₂).g = A₁.g * A₂.g.subst A₁.f := by
  rfl

@[simp]
theorem mul_f (A₁ A₂ : AlmostRiordanArray R) :
    (A₁ * A₂).f = A₂.f.subst A₁.f := by
  rfl

@[simp]
theorem toRiordanArray_mul (A₁ A₂ : AlmostRiordanArray R) :
    (A₁ * A₂).toRiordanArray = A₁.toRiordanArray * A₂.toRiordanArray := by
  rfl

/-- Explicit normalized product formula `(a | g, f)(b | d, h) =
(a + g * (shift f)⁻¹ * (b(f) - 1) | g * d(f), h(f))` whenever `b(0) = 1`. -/
theorem mul_d_of_constantCoeff_eq_one (A₁ : AlmostRiordanArray R) {A₂ : AlmostRiordanArray R}
    (hb : PowerSeries.constantCoeff A₂.d = 1) :
    (A₁ * A₂).d = A₁.d + A₁.g *
      PowerSeries.invOfUnit (PowerSeries.shift A₁.f)
        (PowerSeries.isUnit_iff_constantCoeff.mp A₁.toRiordanArray.isUnit_shift_f).unit *
      (A₂.d.subst A₁.f - 1) := by
  rw [mul_d, hb, one_smul]
  congr 1
  let u := (PowerSeries.isUnit_iff_constantCoeff.mp A₁.toRiordanArray.isUnit_shift_f).unit
  have hsf : PowerSeries.invOfUnit (PowerSeries.shift A₁.f) u * PowerSeries.shift A₁.f = 1 :=
    PowerSeries.invOfUnit_mul (PowerSeries.shift A₁.f) u (IsUnit.unit_spec _).symm
  have hbd : A₂.d = PowerSeries.X * PowerSeries.shift A₂.d + 1 := by
    have h := (PowerSeries.X_mul_shift_add_C A₂.d).symm
    rwa [hb, map_one] at h
  have hsub : A₂.d.subst A₁.f - 1 = A₁.f * (PowerSeries.shift A₂.d).subst A₁.f := by
    conv_lhs => rw [hbd]
    have hs : PowerSeries.HasSubst A₁.f := .of_constantCoeff_zero' A₁.constantCoeff_f
    rw [← PowerSeries.coe_substAlgHom hs, map_add, map_mul, map_one]
    simp only [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs, add_sub_cancel_right]
  have hfX : PowerSeries.X * PowerSeries.shift A₁.f = A₁.f :=
    PowerSeries.X_mul_shift_of_constantCoeff_zero A₁.constantCoeff_f
  rw [hsub]
  calc
    PowerSeries.X * A₁.g * (PowerSeries.shift A₂.d).subst A₁.f =
        A₁.g * (PowerSeries.invOfUnit (PowerSeries.shift A₁.f) u * PowerSeries.shift A₁.f) *
          (PowerSeries.X * (PowerSeries.shift A₂.d).subst A₁.f) := by
          rw [hsf, mul_one]
          ring
    _ = A₁.g * PowerSeries.invOfUnit (PowerSeries.shift A₁.f) u *
          ((PowerSeries.X * PowerSeries.shift A₁.f) * (PowerSeries.shift A₂.d).subst A₁.f) := by
          ring
    _ = A₁.g * PowerSeries.invOfUnit (PowerSeries.shift A₁.f) u *
          (A₁.f * (PowerSeries.shift A₂.d).subst A₁.f) := by
          rw [hfX]

/-- Multiplication on `AlmostRiordanArray R` corresponds to `Matrix.ltMul` on infinite matrices. -/
@[simp]
theorem toMatrix_mul (A₁ A₂ : AlmostRiordanArray R) :
    (A₁ * A₂).toMatrix = A₁.toMatrix.ltMul A₂.toMatrix := by
  ext n k
  have hcol (u : R⟦X⟧) :
      (A₁.toMatrix.ltMulVec (fun m ↦ PowerSeries.coeff m u)) n =
        PowerSeries.coeff n (PowerSeries.constantCoeff u • A₁.d +
          PowerSeries.X * A₁.g * (PowerSeries.shift u).subst A₁.f) := by
    have hmk := congrArg (PowerSeries.coeff n)
      (almostRiordanMatrix_ltMulVec_mk A₁.d A₁.g A₁.constantCoeff_f u)
    simpa [toMatrix_def] using hmk
  rw [Matrix.ltMul_apply]
  cases k with
  | zero =>
    simpa [toMatrix_apply, Matrix.ltMulVec_apply] using (hcol A₂.d).symm
  | succ m =>
    have hm := hcol (PowerSeries.X * A₂.g * A₂.f ^ m)
    have hc0 : PowerSeries.constantCoeff (PowerSeries.X * A₂.g * A₂.f ^ m) = 0 := by
      rw [mul_assoc, constantCoeff_X_mul_eq]
    have hsh : PowerSeries.shift (PowerSeries.X * A₂.g * A₂.f ^ m) = A₂.g * A₂.f ^ m := by
      rw [mul_assoc]
      exact PowerSeries.shift_X_mul _
    rw [hc0, zero_smul, zero_add, hsh] at hm
    have hs : PowerSeries.HasSubst A₁.f := .of_constantCoeff_zero' A₁.constantCoeff_f
    rw [PowerSeries.subst_mul hs, PowerSeries.subst_pow hs] at hm
    simpa only [toMatrix_apply, almostRiordanMatrix_apply_succ, Matrix.ltMulVec_apply, mul_g,
      mul_f, mul_assoc] using hm.symm

/-- Inverse on `AlmostRiordanArray R`. -/
noncomputable instance instInv : Inv (AlmostRiordanArray R) where
  inv A :=
    let Rinv := (A.toRiordanArray)⁻¹
    { d := (A.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val •
        (1 - PowerSeries.X * Rinv.g * (PowerSeries.shift A.d).subst Rinv.f)
      g := Rinv.g
      f := Rinv.f
      isUnit_constantCoeff_d := by
        rw [PowerSeries.constantCoeff_smul, smul_eq_mul, map_sub, map_one, mul_assoc,
          constantCoeff_X_mul_eq, sub_zero, mul_one]
        exact Units.isUnit _
      isUnit_constantCoeff_g := Rinv.isUnit_constantCoeff_g
      constantCoeff_f := Rinv.constantCoeff_f
      isUnit_coeff_one_f := Rinv.isUnit_coeff_one_f }

/-- Group structure on `AlmostRiordanArray R` with identity `(1 | 1, X)`. -/
noncomputable instance instGroup : Group (AlmostRiordanArray R) where
  one_mul A := by
    apply toMatrix_injective
    rw [toMatrix_mul, toMatrix_one, Matrix.IsLowerTriangular.one_ltMul]
  mul_one A := by
    apply toMatrix_injective
    rw [toMatrix_mul, toMatrix_one, A.isLowerTriangular_toMatrix.ltMul_one]
  mul_assoc A₁ A₂ A₃ := by
    apply toMatrix_injective
    rw [toMatrix_mul, toMatrix_mul, toMatrix_mul, toMatrix_mul,
      A₂.isLowerTriangular_toMatrix.ltMul_assoc]
  inv_mul_cancel A := by
    have hR : (A⁻¹).toRiordanArray * A.toRiordanArray = 1 := inv_mul_cancel A.toRiordanArray
    have hmul_d0 : PowerSeries.constantCoeff A.d * (A.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val = 1 :=
      A.isUnit_constantCoeff_d.mul_val_inv
    ext : 1
    · change PowerSeries.constantCoeff A.d •
          ((A.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val •
            (1 - PowerSeries.X * (A.toRiordanArray⁻¹).g *
              (PowerSeries.shift A.d).subst (A.toRiordanArray⁻¹).f)) +
          PowerSeries.X * (A.toRiordanArray⁻¹).g *
            (PowerSeries.shift A.d).subst (A.toRiordanArray⁻¹).f = 1
      rw [smul_smul, hmul_d0, one_smul, sub_add_cancel]
    · exact congrArg RiordanArray.g hR
    · exact congrArg RiordanArray.f hR

end GroupAndSubgroups

/-- Subgroup `{A ∈ AlmostRiordanArray R | A.d(0) = 1}` of `d(0) = 1` almost-Riordan arrays. -/
noncomputable def unitFirstSubgroup (R : Type*) [CommRing R] : Subgroup (AlmostRiordanArray R) where
  carrier := {A | A.IsUnitFirst}
  one_mem' := by simp [IsUnitFirst]
  mul_mem' {A₁ A₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, isUnitFirst_iff, mul_d, isUnitFirst_iff.mp h₂, one_smul, map_add,
      isUnitFirst_iff.mp h₁, mul_assoc, constantCoeff_X_mul_eq, add_zero]
  inv_mem' {A} h := by
    rw [Set.mem_ofPred_eq, isUnitFirst_iff]
    have h1 := congrArg (fun M : AlmostRiordanArray R ↦ PowerSeries.constantCoeff M.d)
      (inv_mul_cancel A)
    rw [mul_d, isUnitFirst_iff.mp h, one_smul, map_add, mul_assoc,
      constantCoeff_X_mul_eq, add_zero, one_d, PowerSeries.constantCoeff_one] at h1
    exact h1

/-- Fully normalized almost-Riordan subgroup `aℛ(R) = {(d | g, f) | d(0) = g(0) = [X¹] f = 1}`. -/
noncomputable def normalizedSubgroup (R : Type*) [CommRing R] :
    Subgroup (AlmostRiordanArray R) where
  carrier := {A | A.IsNormalized}
  one_mem' := by simp [IsNormalized]
  mul_mem' {A₁ A₂} h₁ h₂ := by
    rcases isNormalized_iff.mp h₁ with ⟨hd₁, hg₁, hf₁⟩
    rcases isNormalized_iff.mp h₂ with ⟨hd₂, hg₂, hf₂⟩
    rw [Set.mem_ofPred_eq, isNormalized_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_d, hd₂, one_smul, map_add, hd₁, mul_assoc, constantCoeff_X_mul_eq, add_zero]
    · rw [mul_g, map_mul, hg₁, one_mul]
      have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero A₁.constantCoeff_f A₂.g
      simpa [PowerSeries.constantCoeff_eq, hg₂] using h
    · rw [mul_f, PowerSeries.coeff_one_subst A₁.constantCoeff_f A₂.f, Algebra.algebraMap_self,
        RingHom.id_apply, hf₂, hf₁, mul_one]
  inv_mem' {A} h := by
    rcases isNormalized_iff.mp h with ⟨hd, hg, hf⟩
    rw [Set.mem_ofPred_eq, isNormalized_iff]
    have hd_inv : PowerSeries.constantCoeff (A⁻¹).d = 1 :=
      (unitFirstSubgroup R).inv_mem hd
    have hR := inv_mul_cancel A.toRiordanArray
    have hg_inv : PowerSeries.constantCoeff (A⁻¹).g = 1 := by
      have h1 := congrArg (fun M : RiordanArray R ↦ PowerSeries.constantCoeff M.g) hR
      have hsub := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (A.toRiordanArray⁻¹).constantCoeff_f A.g
      simp only [RiordanArray.mul_g, map_mul, RiordanArray.one_g,
        PowerSeries.constantCoeff_one, toRiordanArray_g] at h1
      have hsub' : PowerSeries.constantCoeff (A.g.subst (A.toRiordanArray⁻¹).f) = 1 := by
        simpa [PowerSeries.constantCoeff_eq, hg] using hsub
      change PowerSeries.constantCoeff (A.toRiordanArray⁻¹).g = 1
      rwa [hsub', mul_one] at h1
    have hf_inv : PowerSeries.coeff 1 (A⁻¹).f = 1 := by
      have h1 := congrArg (fun M : RiordanArray R ↦ PowerSeries.coeff 1 M.f) hR
      rw [RiordanArray.mul_f, toRiordanArray_f,
        PowerSeries.coeff_one_subst (A.toRiordanArray⁻¹).constantCoeff_f A.f,
        Algebra.algebraMap_self, RingHom.id_apply, hf, one_mul, RiordanArray.one_f,
        PowerSeries.coeff_one_X] at h1
      exact h1
    exact ⟨hd_inv, hg_inv, hf_inv⟩

/-- Membership in `AlmostRiordanArray.normalizedSubgroup R`. -/
@[simp, grind =]
theorem mem_normalizedSubgroup_iff {R : Type*} [CommRing R] {A : AlmostRiordanArray R} :
    A ∈ normalizedSubgroup R ↔ A.IsNormalized := by
  rfl

section QuasiEmbedding

variable {R : Type*} [CommRing R]

/-- Canonical injective group homomorphism `[g, f] ↦ (g | shift f, X)` embedding
`QuasiRiordanArray R` into `AlmostRiordanArray R`. -/
noncomputable def ofQuasiRiordanHom : QuasiRiordanArray R →* AlmostRiordanArray R where
  toFun Q :=
    { d := Q.g
      g := PowerSeries.shift Q.f
      f := PowerSeries.X
      isUnit_constantCoeff_d := Q.isUnit_constantCoeff_g
      isUnit_constantCoeff_g := PowerSeries.isUnit_iff_constantCoeff.mp Q.isUnit_shift_f
      constantCoeff_f := PowerSeries.constantCoeff_X
      isUnit_coeff_one_f := by simp }
  map_one' := by
    ext : 1
    · simp
    · simp
    · simp
  map_mul' Q₁ Q₂ := by
    apply toMatrix_injective
    have hmat : ∀ Q : QuasiRiordanArray R,
        almostRiordanMatrix Q.g (PowerSeries.shift Q.f) PowerSeries.X = Q.toMatrix := by
      intro Q
      rw [QuasiRiordanArray.toMatrix_def]
      exact (quasiRiordanMatrix_eq_almostRiordanMatrix Q.g Q.constantCoeff_f).symm
    rw [toMatrix_mul, toMatrix_def, toMatrix_def, toMatrix_def,
      hmat (Q₁ * Q₂), hmat Q₁, hmat Q₂, QuasiRiordanArray.toMatrix_mul]

/-- Column-`0` series of `ofQuasiRiordanHom Q`. -/
@[simp, grind =]
theorem ofQuasiRiordanHom_d (Q : QuasiRiordanArray R) :
    (ofQuasiRiordanHom Q).d = Q.g := by
  rfl

/-- Riordan `g`-series of `ofQuasiRiordanHom Q`. -/
@[simp, grind =]
theorem ofQuasiRiordanHom_g (Q : QuasiRiordanArray R) :
    (ofQuasiRiordanHom Q).g = PowerSeries.shift Q.f := by
  rfl

/-- Riordan `f`-series of `ofQuasiRiordanHom Q`. -/
@[simp, grind =]
theorem ofQuasiRiordanHom_f (Q : QuasiRiordanArray R) :
    (ofQuasiRiordanHom Q).f = PowerSeries.X := by
  rfl

/-- Injectivity of `AlmostRiordanArray.ofQuasiRiordanHom`. -/
theorem ofQuasiRiordanHom_injective :
    Function.Injective (ofQuasiRiordanHom (R := R)) := by
  intro Q₁ Q₂ h
  have hd : Q₁.g = Q₂.g := congrArg AlmostRiordanArray.d h
  have hsf : PowerSeries.shift Q₁.f = PowerSeries.shift Q₂.f := congrArg AlmostRiordanArray.g h
  have hf : Q₁.f = Q₂.f := by
    rw [← PowerSeries.X_mul_shift_of_constantCoeff_zero Q₁.constantCoeff_f,
      ← PowerSeries.X_mul_shift_of_constantCoeff_zero Q₂.constantCoeff_f, hsf]
  exact QuasiRiordanArray.ext hd hf

end QuasiEmbedding

/-- The quasi-Riordan subgroup `{(d | g, f) ∈ AlmostRiordanArray R | f = X}` of
`AlmostRiordanArray R`, equal to the range of `ofQuasiRiordanHom`. -/
noncomputable def quasiRiordanSubgroup (R : Type*) [CommRing R] :
    Subgroup (AlmostRiordanArray R) :=
  (ofQuasiRiordanHom (R := R)).range

/-- An almost-Riordan array `A` belongs to `quasiRiordanSubgroup R` iff `A.f = X`. -/
@[simp, grind =]
theorem mem_quasiRiordanSubgroup_iff {R : Type*} [CommRing R] {A : AlmostRiordanArray R} :
    A ∈ quasiRiordanSubgroup R ↔ A.f = PowerSeries.X := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨Q, rfl⟩
    rfl
  · refine ⟨{ g := A.d
              f := PowerSeries.X * A.g
              isUnit_constantCoeff_g := A.isUnit_constantCoeff_d
              constantCoeff_f := by simp
              isUnit_coeff_one_f := by
                rw [coeff_one_X_mul_eq]
                exact A.isUnit_constantCoeff_g }, ?_⟩
    ext : 1
    · rfl
    · exact PowerSeries.shift_X_mul A.g
    · exact hf.symm

/-- **Normality of the quasi-Riordan subgroup.** `quasiRiordanSubgroup R` is a normal subgroup of
`AlmostRiordanArray R`. -/
instance quasiRiordanSubgroup_normal {R : Type*} [CommRing R] :
    (quasiRiordanSubgroup R).Normal where
  conj_mem N hN M := by
    rw [mem_quasiRiordanSubgroup_iff] at hN ⊢
    have hinv : (M * N * M⁻¹).toRiordanArray =
        M.toRiordanArray * N.toRiordanArray * (M.toRiordanArray)⁻¹ := rfl
    have hf := congrArg RiordanArray.f hinv
    change (M * N * M⁻¹).f = _ at hf
    rw [hf, RiordanArray.mul_f, RiordanArray.mul_f, toRiordanArray_f, toRiordanArray_f, hN,
      PowerSeries.subst_X (.of_constantCoeff_zero' M.constantCoeff_f), RiordanArray.inv_f]
    exact PowerSeries.subst_substInvOfIsUnit_left M.f M.constantCoeff_f M.isUnit_coeff_one_f

end AlmostRiordanArray

/-! ### 4. `(A, Z, W)`-Sequence Characterization and Production Matrices -/

section ProductionCharacterization

variable {R : Type*} [CommRing R]

/-- **General almost-Riordan production-matrix identity.** If `f(0) = 0` and sequences
`w, z, a : ℕ → R` satisfy
- `w 0 • d + X * g * (shift (mk w))(f) = shift d`,
- `z 0 • d + X * g * (shift (mk z))(f) = g`, and
- `X * (mk a)(f) = f`,
then `(almostRiordanMatrix d g f).ltMul (quasiRiordanProductionMatrix w z a) =
shiftRowMatrix (almostRiordanMatrix d g f)`. -/
theorem almostRiordanMatrix_ltMul_productionMatrix_eq_shiftRow {d g f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {w z a : ℕ → R}
    (hw : w 0 • d + PowerSeries.X * g * (PowerSeries.shift (PowerSeries.mk w)).subst f =
      PowerSeries.shift d)
    (hz : z 0 • d + PowerSeries.X * g * (PowerSeries.shift (PowerSeries.mk z)).subst f = g)
    (ha : PowerSeries.X * (PowerSeries.mk a).subst f = f) :
    (almostRiordanMatrix d g f).ltMul (quasiRiordanProductionMatrix w z a) =
      shiftRowMatrix (almostRiordanMatrix d g f) := by
  ext i j
  have hcol (u : ℕ → R) :
      ((almostRiordanMatrix d g f).ltMulVec u) i =
        PowerSeries.coeff i (u 0 • d +
          PowerSeries.X * g * (PowerSeries.shift (PowerSeries.mk u)).subst f) := by
    have hmk := congrArg (PowerSeries.coeff i)
      (almostRiordanMatrix_ltMulVec_mk d g hf (PowerSeries.mk u))
    have hvec : (almostRiordanMatrix d g f).ltMulVec
        (fun k ↦ PowerSeries.coeff k (PowerSeries.mk u)) =
        (almostRiordanMatrix d g f).ltMulVec u := by
      ext m; simp [Matrix.ltMulVec_apply]
    simpa [hvec] using hmk
  rw [Matrix.ltMul_apply, shiftRowMatrix_apply]
  cases j with
  | zero =>
    simp only [quasiRiordanProductionMatrix_apply_zero, ← Matrix.ltMulVec_apply]
    rw [hcol w, hw, almostRiordanMatrix_succ_zero]
  | succ j' =>
    cases j' with
    | zero =>
      have hz_col : (fun k ↦ quasiRiordanProductionMatrix w z a k (0 + 1)) = z := by
        ext k; exact quasiRiordanProductionMatrix_apply_one w z a k
      simp only [← Matrix.ltMulVec_apply, hz_col]
      rw [hcol z, hz, almostRiordanMatrix_succ_succ, riordanMatrix_apply, pow_zero, mul_one]
    | succ k =>
      let u : ℕ → R := fun m ↦ quasiRiordanProductionMatrix w z a m (k + 2)
      have hlhs : (∑ j ∈ Finset.range (i + 1),
          almostRiordanMatrix d g f i j * quasiRiordanProductionMatrix w z a j (k + 2)) =
          ((almostRiordanMatrix d g f).ltMulVec u) i := by
        rw [Matrix.ltMulVec_apply]
      rw [hlhs]
      have hu0 : u 0 = 0 := by simp [u]
      have hshift_u : PowerSeries.shift (PowerSeries.mk u) =
          PowerSeries.X ^ k * PowerSeries.mk a := by
        ext m
        rw [PowerSeries.coeff_shift, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
        dsimp [u]
        rw [quasiRiordanProductionMatrix_apply_add_two]
        by_cases hkm : k ≤ m
        · have h1 : k + 1 ≤ m + 1 := Nat.succ_le_succ hkm
          have hsub : m + 1 - (k + 1) = m - k := by omega
          rw [ite_eq_left h1, ite_eq_left hkm, hsub, PowerSeries.coeff_mk]
        · have h1 : ¬ (k + 1 ≤ m + 1) := by omega
          rw [ite_eq_right h1, ite_eq_right hkm]
      have hs : PowerSeries.HasSubst f := .of_constantCoeff_zero' hf
      rw [hcol u, hu0, zero_smul, zero_add, hshift_u, PowerSeries.subst_mul hs,
        PowerSeries.subst_pow hs, PowerSeries.subst_X hs,
        almostRiordanMatrix_succ_succ, riordanMatrix_apply]
      congr 1
      calc
        PowerSeries.X * g * (f ^ k * (PowerSeries.mk a).subst f) =
            g * f ^ k * (PowerSeries.X * (PowerSeries.mk a).subst f) := by ring
        _ = g * f ^ (k + 1) := by rw [ha, pow_succ, mul_assoc]

/-- Finite leading-principal form of `almostRiordanMatrix_ltMul_productionMatrix_eq_shiftRow`. -/
theorem leadPrincipal_almostRiordanMatrix_mul_productionMatrix_eq_shiftRow {d g f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {w z a : ℕ → R}
    (hw : w 0 • d + PowerSeries.X * g * (PowerSeries.shift (PowerSeries.mk w)).subst f =
      PowerSeries.shift d)
    (hz : z 0 • d + PowerSeries.X * g * (PowerSeries.shift (PowerSeries.mk z)).subst f = g)
    (ha : PowerSeries.X * (PowerSeries.mk a).subst f = f) (n : ℕ) :
    (almostRiordanMatrix d g f).leadPrincipal n *
        (quasiRiordanProductionMatrix w z a).leadPrincipal n =
      (shiftRowMatrix (almostRiordanMatrix d g f)).leadPrincipal n := by
  rw [← (isLowerTriangular_almostRiordanMatrix d g hf).leadPrincipal_ltMul n,
    almostRiordanMatrix_ltMul_productionMatrix_eq_shiftRow hf hw hz ha]

namespace AlmostRiordanArray

/-- Generating series `A(t) = (shift f̄)⁻¹` (`= t / f̄(t)`) of the `A`-sequence of `M`. -/
noncomputable def aSeries (M : AlmostRiordanArray R) : R⟦X⟧ :=
  M.toRiordanArray.aSeries

/-- Definitional unfolding of `AlmostRiordanArray.aSeries`. -/
theorem aSeries_def (M : AlmostRiordanArray R) : M.aSeries = M.toRiordanArray.aSeries := by
  rfl

/-- Generating series `Z(t)` of the `Z`-sequence of `M = (d | g, f)`:
`Z(t) = z₀ + X * shift ((g(f̄) - z₀ • d(f̄)) * (shift f̄ * g(f̄))⁻¹)`, where
`z₀ = g(0) * d(0)⁻¹`. -/
noncomputable def zSeries (M : AlmostRiordanArray R) : R⟦X⟧ :=
  let fbar := (M.toRiordanArray⁻¹).f
  let gInv := (M.toRiordanArray⁻¹).g
  let sfbarInv := M.aSeries
  let z₀ : R := PowerSeries.constantCoeff M.g * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val
  PowerSeries.C z₀ +
    PowerSeries.shift (M.g.subst fbar - z₀ • M.d.subst fbar) * PowerSeries.X * sfbarInv * gInv

/-- Definitional unfolding of `AlmostRiordanArray.zSeries`. -/
theorem zSeries_def (M : AlmostRiordanArray R) :
    M.zSeries =
      let fbar := (M.toRiordanArray⁻¹).f
      let gInv := (M.toRiordanArray⁻¹).g
      let sfbarInv := M.aSeries
      let z₀ : R := PowerSeries.constantCoeff M.g * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val
      PowerSeries.C z₀ +
        PowerSeries.shift (M.g.subst fbar - z₀ • M.d.subst fbar) * PowerSeries.X *
          sfbarInv * gInv := by
  rfl

/-- Generating series `W(t)` of the `W`-sequence of `M = (d | g, f)`:
`W(t) = w₀ + X * shift (shift d(f̄) - w₀ • d(f̄)) * (shift f̄)⁻¹ * g(f̄)⁻¹`, where
`w₀ = [X¹] d * d(0)⁻¹`. -/
noncomputable def wSeries (M : AlmostRiordanArray R) : R⟦X⟧ :=
  let fbar := (M.toRiordanArray⁻¹).f
  let gInv := (M.toRiordanArray⁻¹).g
  let sfbarInv := M.aSeries
  let w₀ : R := PowerSeries.coeff 1 M.d * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val
  PowerSeries.C w₀ +
    PowerSeries.shift ((PowerSeries.shift M.d).subst fbar - w₀ • M.d.subst fbar) *
      PowerSeries.X * sfbarInv * gInv

/-- Definitional unfolding of `AlmostRiordanArray.wSeries`. -/
theorem wSeries_def (M : AlmostRiordanArray R) :
    M.wSeries =
      let fbar := (M.toRiordanArray⁻¹).f
      let gInv := (M.toRiordanArray⁻¹).g
      let sfbarInv := M.aSeries
      let w₀ : R := PowerSeries.coeff 1 M.d * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val
      PowerSeries.C w₀ +
        PowerSeries.shift ((PowerSeries.shift M.d).subst fbar - w₀ • M.d.subst fbar) *
          PowerSeries.X * sfbarInv * gInv := by
  rfl

/-- `A`-sequence `a_j = coeff j M.aSeries`. -/
noncomputable def aSeq (M : AlmostRiordanArray R) (j : ℕ) : R :=
  PowerSeries.coeff j M.aSeries

theorem aSeq_def (M : AlmostRiordanArray R) (j : ℕ) :
    M.aSeq j = PowerSeries.coeff j M.aSeries := by rfl

/-- `Z`-sequence `z_j = coeff j M.zSeries`. -/
noncomputable def zSeq (M : AlmostRiordanArray R) (j : ℕ) : R :=
  PowerSeries.coeff j M.zSeries

theorem zSeq_def (M : AlmostRiordanArray R) (j : ℕ) :
    M.zSeq j = PowerSeries.coeff j M.zSeries := by rfl

/-- `W`-sequence `w_j = coeff j M.wSeries`. -/
noncomputable def wSeq (M : AlmostRiordanArray R) (j : ℕ) : R :=
  PowerSeries.coeff j M.wSeries

theorem wSeq_def (M : AlmostRiordanArray R) (j : ℕ) :
    M.wSeq j = PowerSeries.coeff j M.wSeries := by rfl

/-- Initial term `z₀ = g(0) * d(0)⁻¹` (`= g(0)` when `d(0) = 1`). -/
@[simp]
theorem zSeq_zero (M : AlmostRiordanArray R) :
    M.zSeq 0 = PowerSeries.constantCoeff M.g * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val := by
  rw [zSeq_def, zSeries_def, PowerSeries.coeff_zero_eq_constantCoeff, map_add,
    PowerSeries.constantCoeff_C]
  have hX : PowerSeries.constantCoeff
      (PowerSeries.shift (M.g.subst (M.toRiordanArray⁻¹).f -
        (PowerSeries.constantCoeff M.g * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val) •
          M.d.subst (M.toRiordanArray⁻¹).f) * PowerSeries.X * M.aSeries *
        (M.toRiordanArray⁻¹).g) = 0 := by
    simp [map_mul]
  rw [hX, add_zero]

/-- Initial term `w₀ = [X¹] d * d(0)⁻¹` (`= [X¹] d` when `d(0) = 1`). -/
@[simp]
theorem wSeq_zero (M : AlmostRiordanArray R) :
    M.wSeq 0 = PowerSeries.coeff 1 M.d * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val := by
  rw [wSeq_def, wSeries_def, PowerSeries.coeff_zero_eq_constantCoeff, map_add,
    PowerSeries.constantCoeff_C]
  have hX : PowerSeries.constantCoeff
      (PowerSeries.shift ((PowerSeries.shift M.d).subst (M.toRiordanArray⁻¹).f -
        (PowerSeries.coeff 1 M.d * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val) •
          M.d.subst (M.toRiordanArray⁻¹).f) * PowerSeries.X * M.aSeries *
        (M.toRiordanArray⁻¹).g) = 0 := by
    simp [map_mul]
  rw [hX, add_zero]

/-- **Universal production-matrix equation for proper almost-Riordan arrays.** Every proper
almost-Riordan array `M` over a commutative ring `R` satisfies
`M.toMatrix.ltMul (quasiRiordanProductionMatrix M.wSeq M.zSeq M.aSeq) =
shiftRowMatrix M.toMatrix`. -/
theorem toMatrix_ltMul_productionMatrix (M : AlmostRiordanArray R) :
    M.toMatrix.ltMul (quasiRiordanProductionMatrix M.wSeq M.zSeq M.aSeq) =
      shiftRowMatrix M.toMatrix := by
  let fbar := (M.toRiordanArray⁻¹).f
  let gInv := (M.toRiordanArray⁻¹).g
  have hfbar0 : PowerSeries.constantCoeff fbar = 0 := (M.toRiordanArray⁻¹).constantCoeff_f
  have hsf : PowerSeries.HasSubst M.f := .of_constantCoeff_zero' M.constantCoeff_f
  have hsfbar : PowerSeries.HasSubst fbar := .of_constantCoeff_zero' hfbar0
  have hfbar_f : fbar.subst M.f = PowerSeries.X := by
    change ((M.toRiordanArray * M.toRiordanArray⁻¹).f) = PowerSeries.X
    rw [mul_inv_cancel, RiordanArray.one_f]
  have hgInv_g : (gInv.subst M.f) * M.g = 1 := by
    have h1 := congrArg RiordanArray.g (mul_inv_cancel M.toRiordanArray)
    simp only [RiordanArray.mul_g, RiordanArray.one_g, toRiordanArray_g, toRiordanArray_f] at h1
    rw [mul_comm]
    exact h1
  have ha_id : PowerSeries.X * M.aSeries.subst M.f = M.f := by
    simpa [aSeries_def, toRiordanArray_f] using
      (M.toRiordanArray.f_eq_X_mul_subst_aSeries).symm
  have hmk_a : PowerSeries.mk M.aSeq = M.aSeries := by ext n; simp [aSeq_def]
  have hmk_z : PowerSeries.mk M.zSeq = M.zSeries := by ext n; simp [zSeq_def]
  have hmk_w : PowerSeries.mk M.wSeq = M.wSeries := by ext n; simp [wSeq_def]
  have hcancel (c : R) (φ : R⟦X⟧) (hφ0 : PowerSeries.constantCoeff φ = 0) :
      PowerSeries.X * M.g *
        (PowerSeries.shift (PowerSeries.C c +
          PowerSeries.shift φ * PowerSeries.X * M.aSeries * gInv)).subst M.f =
      φ.subst M.f := by
    have hrew : PowerSeries.C c + PowerSeries.shift φ * PowerSeries.X * M.aSeries * gInv =
        PowerSeries.X * (PowerSeries.shift φ * M.aSeries * gInv) + PowerSeries.C c := by
      ring
    have hsh : PowerSeries.shift (PowerSeries.X * (PowerSeries.shift φ * M.aSeries * gInv) +
        PowerSeries.C c) = PowerSeries.shift φ * M.aSeries * gInv := by
      rw [PowerSeries.shift_add, PowerSeries.shift_X_mul, PowerSeries.shift_C, add_zero]
    rw [hrew, hsh, PowerSeries.subst_mul hsf, PowerSeries.subst_mul hsf]
    have hXφ : φ = PowerSeries.X * PowerSeries.shift φ :=
      (PowerSeries.X_mul_shift_of_constantCoeff_zero hφ0).symm
    conv_rhs => rw [hXφ, PowerSeries.subst_mul hsf, PowerSeries.subst_X hsf]
    calc
      PowerSeries.X * M.g *
          ((PowerSeries.shift φ).subst M.f * M.aSeries.subst M.f * gInv.subst M.f) =
        (PowerSeries.X * M.aSeries.subst M.f) * (gInv.subst M.f * M.g) *
          (PowerSeries.shift φ).subst M.f := by ring
      _ = M.f * (PowerSeries.shift φ).subst M.f := by rw [ha_id, hgInv_g, mul_one]
  let z₀ : R := PowerSeries.constantCoeff M.g * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val
  let w₀ : R := PowerSeries.coeff 1 M.d * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val
  let φz : R⟦X⟧ := M.g.subst fbar - z₀ • M.d.subst fbar
  let φw : R⟦X⟧ := (PowerSeries.shift M.d).subst fbar - w₀ • M.d.subst fbar
  have hconst_sub (ψ : R⟦X⟧) : PowerSeries.constantCoeff (ψ.subst fbar) =
      PowerSeries.constantCoeff ψ := by
    have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hfbar0 ψ
    simpa [PowerSeries.constantCoeff_eq] using h
  have hcomp_f (ψ : R⟦X⟧) : PowerSeries.subst M.f (PowerSeries.subst fbar ψ) = ψ := by
    rw [PowerSeries.subst_comp_subst_apply hsfbar hsf ψ, hfbar_f, PowerSeries.X_subst]
  have hd_unit : (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).val * PowerSeries.constantCoeff M.d = 1 :=
    M.isUnit_constantCoeff_d.val_inv_mul
  have hφz0 : PowerSeries.constantCoeff φz = 0 := by
    dsimp [φz, z₀]
    rw [map_sub, PowerSeries.constantCoeff_smul, smul_eq_mul, hconst_sub, hconst_sub,
      mul_assoc, hd_unit, mul_one, sub_self]
  have hφw0 : PowerSeries.constantCoeff φw = 0 := by
    dsimp [φw, w₀]
    rw [map_sub, PowerSeries.constantCoeff_smul, smul_eq_mul, hconst_sub, hconst_sub,
       ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.shift M.d),
      PowerSeries.coeff_shift, mul_assoc, hd_unit, mul_one, sub_self]
  have hφz_f : φz.subst M.f = M.g - z₀ • M.d := by
    dsimp [φz]
    rw [← PowerSeries.coe_substAlgHom hsf, map_sub, map_smul]
    simp only [PowerSeries.coe_substAlgHom, hcomp_f]
  have hφw_f : φw.subst M.f = PowerSeries.shift M.d - w₀ • M.d := by
    dsimp [φw]
    rw [← PowerSeries.coe_substAlgHom hsf, map_sub, map_smul]
    simp only [PowerSeries.coe_substAlgHom, hcomp_f]
  rw [toMatrix_def]
  refine almostRiordanMatrix_ltMul_productionMatrix_eq_shiftRow M.constantCoeff_f ?_ ?_ ?_
  · rw [hmk_w, wSeq_zero, wSeries_def, hcancel w₀ φw hφw0, hφw_f]
    exact add_sub_cancel _ _
  · rw [hmk_z, zSeq_zero, zSeries_def, hcancel z₀ φz hφz0, hφz_f]
    exact add_sub_cancel _ _
  · rw [hmk_a]
    exact ha_id

/-- Finite leading-principal form of `AlmostRiordanArray.toMatrix_ltMul_productionMatrix`. -/
theorem leadPrincipal_mul_productionMatrix (M : AlmostRiordanArray R) (n : ℕ) :
    M.leadPrincipal n *
        (quasiRiordanProductionMatrix M.wSeq M.zSeq M.aSeq).leadPrincipal n =
      (shiftRowMatrix M.toMatrix).leadPrincipal n := by
  rw [leadPrincipal_def, ← M.isLowerTriangular_toMatrix.leadPrincipal_ltMul n,
    M.toMatrix_ltMul_productionMatrix]

/-- Concrete witness over `ℤ`: the almost-Riordan image of `[1 / (1 - X), X / (1 - X)]` has
`A(X) = Z(X) = W(X) = 1`. -/
theorem pascal_almost_witness :
    ∃ M : AlmostRiordanArray ℤ,
      M.d = invOneSubX ℤ ∧ M.g = invOneSubX ℤ ∧ M.f = PowerSeries.X ∧
      M.aSeries = 1 ∧ M.zSeries = 1 ∧ M.wSeries = 1 := by
  let M : AlmostRiordanArray ℤ :=
    { d := invOneSubX ℤ
      g := invOneSubX ℤ
      f := PowerSeries.X
      isUnit_constantCoeff_d := by simp
      isUnit_constantCoeff_g := by simp
      constantCoeff_f := PowerSeries.constantCoeff_X
      isUnit_coeff_one_f := by simp }
  have hfbar : (M.toRiordanArray⁻¹).f = PowerSeries.X := by
    have h1 := congrArg RiordanArray.f (mul_inv_cancel M.toRiordanArray)
    rw [RiordanArray.mul_f, RiordanArray.one_f, toRiordanArray_f, PowerSeries.X_subst] at h1
    exact h1
  have ha : M.aSeries = 1 := by
    have ha_id : PowerSeries.X * M.aSeries.subst M.f = M.f :=
      (M.toRiordanArray.f_eq_X_mul_subst_aSeries).symm
    have hsh := congrArg PowerSeries.shift ha_id
    rw [PowerSeries.shift_X_mul, show M.f = PowerSeries.X from rfl,
      PowerSeries.X_subst, PowerSeries.shift_X] at hsh
    exact hsh
  have hz0 : PowerSeries.constantCoeff M.g * (M.isUnit_constantCoeff_d.unit⁻¹ : ℤˣ).val = 1 :=
    M.isUnit_constantCoeff_d.mul_val_inv
  have hw0 : PowerSeries.coeff 1 M.d * (M.isUnit_constantCoeff_d.unit⁻¹ : ℤˣ).val = 1 := by
    have hce : PowerSeries.coeff 1 M.d = PowerSeries.constantCoeff M.d := by simp [M]
    rw [hce]
    exact M.isUnit_constantCoeff_d.mul_val_inv
  have hsh_inv : PowerSeries.shift (invOneSubX ℤ) = invOneSubX ℤ := by
    ext n
    simp [PowerSeries.coeff_shift]
  refine ⟨M, rfl, rfl, rfl, ha, ?_, ?_⟩
  · rw [zSeries_def]
    dsimp only
    rw [hz0, hfbar, show M.g = invOneSubX ℤ from rfl, show M.d = invOneSubX ℤ from rfl,
      PowerSeries.X_subst, Algebra.smul_def, map_one, map_one, one_mul, sub_self,
      PowerSeries.shift_zero, zero_mul, zero_mul, zero_mul, add_zero]
  · rw [wSeries_def]
    dsimp only
    rw [hw0, hfbar, show M.d = invOneSubX ℤ from rfl, hsh_inv, PowerSeries.X_subst,
      Algebra.smul_def, map_one, map_one, one_mul, sub_self, PowerSeries.shift_zero, zero_mul,
      zero_mul, zero_mul, add_zero]

end AlmostRiordanArray

end ProductionCharacterization

end Combinatorics
